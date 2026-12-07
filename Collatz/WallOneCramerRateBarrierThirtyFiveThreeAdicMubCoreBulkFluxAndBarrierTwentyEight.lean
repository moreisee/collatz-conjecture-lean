module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Zify

/-!
# Phase 25 Pillar 1 Wave 22: Exact `1D` Cramér–Ballot Rate Function & Formal Barrier #35 (`[LJ1]`),
# Exact All-`N ≥ 2` `3`-Adic Jacobi–Gauss MUB Theorem & `2`-Cycle Splitting (`[KZ1B]`),
# Exact `2×2` Fourier Core `↔` Bulk `L^2` Energy Flux, Non-Wrapping Trichotomy & Dressed Lyapunov
# Phase Transition (`[LK1]` + `[LL1]`), and Formal Barrier #28 (`[LD1A]`)

100% pure deep Wall-1 theory on Tao's `3`-adic Syracuse transfer operator `ℒ_{v_min} = E_{v_min} ∘ F`:
1. **Section 1 (`[LJ1C]` + `[LI1B]`)**: Exact Cramér cumulant generating function `Λ_{v_min}(t)`,
   exact Legendre–Fenchel rate function `I(u) = (1 + u) log 2 + u log u - (1 + u) log(1 + u)`,
   exact two-sided all-`N`, all-`k` negative-binomial Cramér sandwich
   `N / (k + N)^2 * exp(-N * I(k / N)) ≤ C(k + N - 1, N - 1) 2^{-(k + N)} ≤ N / (k + N) * exp(-N * I(k / N))`,
   exact `3`-regime phase-wall trichotomy (`SHIFT` zero rate, `TRUE` sharp rate
   `500/10000 < α_Cramér(TRUE) < 501/10000`, `V ≥ 2` supercritical empty coherent cone),
   and **Formal Barrier #35** (pointwise `ℓ^∞` decay `O(3^{-α N})` for any `α < 1/2` cannot imply `L^2 = O(1)`).
2. **Section 2 (`[KZ1B]`)**: Exact all-`N ≥ 1` `E_{v_min}` isometry and lag-1 affine-permutation
   reduction `C_1(E_{v_min} v) = (2/5) ⟨v, v ∘ Π_{v_min}⟩ / ‖v‖^2`, exact all-`N ≥ 1` `3`-adic
   Gauss and Jacobi sum norm theorems (`|G(χ_k)|^2 = 3^{N+1}`, `|J(χ_{k₁}, χ_{k₂})| = √(3^{N+1})`),
   **exact all-`N ≥ 2` `3`-adic MUB theorem**
   `|⟨ψ_ℓ, Π_{v_min} ψ_k⟩| = 3^{-(N - 1)/2} · 1_{3 ∣ (k + ℓ)}` for all `v_min ∈ {0, 1, 2}`,
   and exact all-`N ≥ 2` fixed-point / `2`-cycle splitting (`fix(Π) = 1`, `fix(Π_1^2) = 3` vs `fix(Π_0^2) = fix(Π_2^2) = 9`).
3. **Section 3 (`[LK1]` + `[LL1]`)**: Exact all-`N` orthogonal Core/Bulk `2×2` `L^2` energy flux
   and interference decomposition, exact `L^2` total-energy sandwich `(3/5, 5/3)`, exact all-`N`
   non-wrapping (`2^{v_min + s} ∣ k`) vs wrapping bulk-to-core inward-pull trichotomy
   (`SHIFT`: `s ∈ {0, 1}`, weight `3/4`; `TRUE`: `s = 0` only, `0` for odd `k`; `V ≥ 2`: exact `0`
   for all `s ≥ 0`) with near-`+1` coherent phase bound, and exact `2×2` Perron–Frobenius
   dressed-interference Lyapunov phase transition (`χ < χ_crit` contractive vs `χ > χ_crit` supercritical).
4. **Section 4 (`[LD1A]`)**: **Exact Formal Barrier #28** (`k = 2` worst-case shell `C_1(N + 2)`
   complete reversal on `V_2 ⊖ V_1`): `sup C_1(ℒ_0^2) < 17/100 < 25/100 < sup C_1(ℒ_1^2) < 27/100 < 31/100 < sup C_1(ℒ_2^2)`.
5. **Section 5**: Unified Wave 22 Master Capstone.
-/

@[expose] public section

namespace WallOneCramerRateMubCoreBulkFluxAndBarrierTwentyEight

open scoped BigOperators

/-!
## Section 0: Shared `3`-Adic Ring, `T_4`-Orbit, `3`-Adic DFT, and Transfer Operator Primitives
-/

private lemma three_pow_pos (N : ℕ) : 0 < 3 ^ N := pow_pos (by decide : 0 < 3) N

private instance instNeZeroThreePow (N : ℕ) : NeZero (3 ^ N) :=
  ⟨Nat.ne_of_gt (three_pow_pos N)⟩

private lemma three_pow_ne_zero_C (N : ℕ) : (3 ^ N : ℂ) ≠ 0 :=
  pow_ne_zero N (by norm_num : (3 : ℂ) ≠ 0)

/-- The `3`-adic affine `T_4` map `y ↦ 4 y + 1` on `ZMod (3 ^ N)`. -/
def t4Map (N : ℕ) (y : ZMod (3 ^ N)) : ZMod (3 ^ N) := 4 * y + 1

/-- The three `3`-adic affine lag-1 permutations `Π_0(8y + 3)`, `Π_1(2y + 1)`, `Π_2(8y + 5)` on `ZMod (3 ^ N)`. -/
def piMap (v_min N : ℕ) (y : ZMod (3 ^ N)) : ZMod (3 ^ N) :=
  if v_min = 0 then 8 * y + 3
  else if v_min = 1 then 2 * y + 1
  else 8 * y + 5

/-- Modular inverse `2⁻¹` in `ZMod (3 ^ N)`. -/
noncomputable def inv2Z (N : ℕ) : ZMod (3 ^ N) :=
  (show IsUnit (2 : ZMod (3 ^ N)) by
    simpa using (ZMod.isUnit_iff_coprime 2 (3 ^ N)).mpr ((by decide : Nat.Coprime 2 3).pow_right N)).unit.inv

/-- Real-valued isometry lift `E_{v_min}` on `ZMod (3 ^ N)` (`3/2` on branch `v_min`, `3/4` on `v_min + 1`). -/
noncomputable def liftER (v_min N : ℕ) (f : ZMod (3 ^ N) → ℝ) (y : ZMod (3 ^ (N + 1))) : ℝ :=
  if y.val % 3 = 0 then 0
  else if (2 ^ v_min * y.val) % 3 = 1 then
    (3 / 2 : ℝ) * f ((((2 : ZMod (3 ^ (N + 1))) ^ v_min * y - 1).val / 3 : ℕ) : ZMod (3 ^ N))
  else
    (3 / 4 : ℝ) * f ((((2 : ZMod (3 ^ (N + 1))) ^ (v_min + 1) * y - 1).val / 3 : ℕ) : ZMod (3 ^ N))

/-- Exact real-valued resolvent `F_N = (I - (1/4) T_4)^{-1}` on `ZMod (3 ^ N)`. -/
noncomputable def resolventFR (N : ℕ) (f : ZMod (3 ^ N) → ℝ) (x : ZMod (3 ^ N)) : ℝ :=
  (1 - (1 / 4 : ℝ) ^ (3 ^ N))⁻¹ * ∑ r ∈ Finset.range (3 ^ N), (1 / 4 : ℝ) ^ r * f ((t4Map N)^[r] x)

/-- Exact real-valued `1`-step Syracuse transfer operator `ℒ_{v_min} = E_{v_min} ∘ F_N`. -/
noncomputable def syrStepLR (v_min N : ℕ) (f : ZMod (3 ^ N) → ℝ) : ZMod (3 ^ (N + 1)) → ℝ :=
  liftER v_min N (resolventFR N f)

/-- Real-valued pure-shell membership `f ∈ V_N ⊖ V_{N - 1}` (zero on every mod-`3^{N - 1}` fiber). -/
def isShellZeroR (N : ℕ) (f : ZMod (3 ^ N) → ℝ) : Prop :=
  ∀ z : Fin (3 ^ (N - 1)),
    f ((z.val : ℕ) : ZMod (3 ^ N)) +
    f (((z.val + 3 ^ (N - 1) : ℕ) : ZMod (3 ^ N))) +
    f (((z.val + 2 * 3 ^ (N - 1) : ℕ) : ZMod (3 ^ N))) = 0

/-- Additive `3`-adic Pontryagin character `e_N(m) = exp(2π i m / 3^N)` on `ZMod (3 ^ N)`. -/
noncomputable def char3 (N : ℕ) (m : ZMod (3 ^ N)) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (m.val : ℂ) / (3 ^ N : ℂ))

/-- Normalized `3`-adic DFT `dft3 N f k = 3^{-N} ∑_x f(x) e_N(-k x)` on `ZMod (3 ^ N)`. -/
noncomputable def dft3 (N : ℕ) (f : ZMod (3 ^ N) → ℂ) (k : ZMod (3 ^ N)) : ℂ :=
  (3 ^ N : ℂ)⁻¹ * ∑ x : ZMod (3 ^ N), f x * char3 N (-(k * x))

/-- Inverse `3`-adic DFT `idft3 N F x = ∑_k F(k) e_N(k x)` on `ZMod (3 ^ N)`. -/
noncomputable def idft3 (N : ℕ) (F : ZMod (3 ^ N) → ℂ) (x : ZMod (3 ^ N)) : ℂ :=
  ∑ k : ZMod (3 ^ N), F k * char3 N (k * x)

/-- Complex-valued isometry lift `E_{v_min}` on `ZMod (3 ^ N)`. -/
noncomputable def liftEC (v_min N : ℕ) (f : ZMod (3 ^ N) → ℂ) (y : ZMod (3 ^ (N + 1))) : ℂ :=
  if y.val % 3 = 0 then 0
  else if (2 ^ v_min * y.val) % 3 = 1 then
    (3 / 2 : ℂ) * f ((((2 : ZMod (3 ^ (N + 1))) ^ v_min * y - 1).val / 3 : ℕ) : ZMod (3 ^ N))
  else
    (3 / 4 : ℂ) * f ((((2 : ZMod (3 ^ (N + 1))) ^ (v_min + 1) * y - 1).val / 3 : ℕ) : ZMod (3 ^ N))

/-- Complex-valued resolvent `F_N = (I - (1/4) T_4)^{-1}` on `ZMod (3 ^ N)`. -/
noncomputable def resolventFC (N : ℕ) (f : ZMod (3 ^ N) → ℂ) (x : ZMod (3 ^ N)) : ℂ :=
  (1 - (1 / 4 : ℂ) ^ (3 ^ N))⁻¹ * ∑ r ∈ Finset.range (3 ^ N), (1 / 4 : ℂ) ^ r * f ((t4Map N)^[r] x)

/-- Complex-valued `1`-step Syracuse transfer operator `ℒ_{v_min} = E_{v_min} ∘ F_N`. -/
noncomputable def syrStepLC (v_min N : ℕ) (f : ZMod (3 ^ N) → ℂ) : ZMod (3 ^ (N + 1)) → ℂ :=
  liftEC v_min N (resolventFC N f)

/-- Complex-valued pure-shell membership `f ∈ V_N ⊖ V_{N - 1}`. -/
def isShellZeroC (N : ℕ) (f : ZMod (3 ^ N) → ℂ) : Prop :=
  ∀ z : Fin (3 ^ (N - 1)),
    f ((z.val : ℕ) : ZMod (3 ^ N)) +
    f (((z.val + 3 ^ (N - 1) : ℕ) : ZMod (3 ^ N))) +
    f (((z.val + 2 * 3 ^ (N - 1) : ℕ) : ZMod (3 ^ N))) = 0

/-- Lag-1 `T_4`-autocorrelation `C_1(g) = (∑ y, g(y) g(4 y + 1)) / (∑ y, g(y)^2)` on `ZMod (3 ^ N)`. -/
noncomputable def lag1Corr (N : ℕ) (g : ZMod (3 ^ N) → ℝ) : ℝ :=
  (∑ y : ZMod (3 ^ N), g y * g (t4Map N y)) / (∑ y : ZMod (3 ^ N), (g y) ^ 2)

private lemma isUnit_two_zmod (N : ℕ) : IsUnit (2 : ZMod (3 ^ N)) := by
  simpa using (ZMod.isUnit_iff_coprime 2 (3 ^ N)).mpr ((by decide : Nat.Coprime 2 3).pow_right N)

private lemma two_mul_inv2Z (N : ℕ) : (2 : ZMod (3 ^ N)) * inv2Z N = 1 := by
  change (2 : ZMod (3 ^ N)) * (isUnit_two_zmod N).unit.inv = 1
  have h := (isUnit_two_zmod N).unit.val_inv
  rwa [(isUnit_two_zmod N).unit_spec] at h

private lemma inv2Z_mul_two (N : ℕ) : inv2Z N * (2 : ZMod (3 ^ N)) = 1 := by
  rw [mul_comm]; exact two_mul_inv2Z N

private lemma t4Map_bijective (N : ℕ) : Function.Bijective (t4Map N) := by
  have h4 : IsUnit (4 : ZMod (3 ^ N)) := by
    simpa using (ZMod.isUnit_iff_coprime 4 (3 ^ N)).mpr ((by decide : Nat.Coprime 4 3).pow_right N)
  have hinv_l : h4.unit.inv * (4 : ZMod (3 ^ N)) = 1 := by
    have h := h4.unit.inv_val; rwa [h4.unit_spec] at h
  have hinv_r : (4 : ZMod (3 ^ N)) * h4.unit.inv = 1 := by
    have h := h4.unit.val_inv; rwa [h4.unit_spec] at h
  refine Function.bijective_iff_has_inverse.mpr ⟨fun y => h4.unit.inv * (y - 1), ?_, ?_⟩
  · intro x; unfold t4Map
    calc h4.unit.inv * (4 * x + 1 - 1) = (h4.unit.inv * 4) * x := by ring
      _ = x := by rw [hinv_l, one_mul]
  · intro y; unfold t4Map
    calc 4 * (h4.unit.inv * (y - 1)) + 1 = (4 * h4.unit.inv) * (y - 1) + 1 := by ring
      _ = y := by rw [hinv_r, one_mul]; ring

/-- Exact elementary `3`-adic LTE: `3^{N + 1} ∣ 4^{3^N} - 1` AND `¬ (3^{N + 2} ∣ 4^{3^N} - 1)` `∀ N`. -/
private lemma four_pow_three_pow_sub_one_exact (N : ℕ) :
    3 ^ (N + 1) ∣ 4 ^ (3 ^ N) - 1 ∧ ¬ (3 ^ (N + 2) ∣ 4 ^ (3 ^ N) - 1) := by
  induction N with
  | zero => decide
  | succ N ih =>
    rcases ih with ⟨⟨k, hk⟩, hnd⟩
    have hge : 1 ≤ 4 ^ (3 ^ N) := Nat.one_le_pow _ _ (by decide)
    have hpow : 4 ^ (3 ^ (N + 1)) = (4 ^ (3 ^ N)) ^ 3 := by rw [pow_succ, pow_mul]
    have hfac : (4 ^ (3 ^ N)) ^ 3 - 1 = (4 ^ (3 ^ N) - 1) * ((4 ^ (3 ^ N)) ^ 2 + 4 ^ (3 ^ N) + 1) := by
      zify [hge, Nat.one_le_pow 3 (4 ^ (3 ^ N)) hge]; ring
    have h3_nd_k : ¬ (3 ∣ k) := by
      rintro ⟨q, rfl⟩; apply hnd; refine ⟨q, ?_⟩; rw [hk, pow_succ]; ring
    have hq_eq : (4 ^ (3 ^ N)) ^ 2 + 4 ^ (3 ^ N) + 1 =
        3 * (1 + 3 ^ (N + 1) * k + 3 ^ (2 * N + 1) * k ^ 2) := by
      have h4 : 4 ^ (3 ^ N) = 1 + 3 ^ (N + 1) * k := by omega
      rw [h4]
      have hpow2 : 3 ^ (N + 1) * 3 ^ (N + 1) = 3 * 3 ^ (2 * N + 1) := by
        rw [← pow_add, ← pow_succ']; congr 1; omega
      calc
        (1 + 3 ^ (N + 1) * k) ^ 2 + (1 + 3 ^ (N + 1) * k) + 1
            = 3 + 3 * (3 ^ (N + 1) * k) + (3 ^ (N + 1) * 3 ^ (N + 1)) * k ^ 2 := by ring
        _ = 3 + 3 * (3 ^ (N + 1) * k) + (3 * 3 ^ (2 * N + 1)) * k ^ 2 := by rw [hpow2]
        _ = 3 * (1 + 3 ^ (N + 1) * k + 3 ^ (2 * N + 1) * k ^ 2) := by ring
    constructor
    · refine ⟨k * (1 + 3 ^ (N + 1) * k + 3 ^ (2 * N + 1) * k ^ 2), ?_⟩
      rw [hpow, hfac, hk, hq_eq, pow_succ]; ring
    · rw [hpow, hfac, hk, hq_eq]
      rintro ⟨q, hq⟩
      have hcancel : 3 * q = k * (1 + 3 ^ (N + 1) * k + 3 ^ (2 * N + 1) * k ^ 2) := by
        have h1 : 3 ^ (N + 1) * k * (3 * (1 + 3 ^ (N + 1) * k + 3 ^ (2 * N + 1) * k ^ 2)) =
            3 ^ (N + 2) * (k * (1 + 3 ^ (N + 1) * k + 3 ^ (2 * N + 1) * k ^ 2)) := by
          rw [pow_succ]; ring
        have h2 : 3 ^ (N + 3) * q = 3 ^ (N + 2) * (3 * q) := by rw [pow_succ]; ring
        have hmul : 3 ^ (N + 2) * (3 * q) =
            3 ^ (N + 2) * (k * (1 + 3 ^ (N + 1) * k + 3 ^ (2 * N + 1) * k ^ 2)) := by
          rw [← h2, ← hq, h1]
        exact Nat.eq_of_mul_eq_mul_left (three_pow_pos (N + 2)) hmul
      have h3m : (1 + 3 ^ (N + 1) * k + 3 ^ (2 * N + 1) * k ^ 2) % 3 = 1 := by
        rcases dvd_pow_self 3 (Nat.succ_ne_zero N) with ⟨a, ha⟩
        rcases dvd_pow_self 3 (by omega : 2 * N + 1 ≠ 0) with ⟨b, hb⟩
        rw [ha, hb, show 1 + 3 * a * k + 3 * b * k ^ 2 = 1 + 3 * (a * k + b * k ^ 2) by ring]
        omega
      have h3_dvd : 3 ∣ k * (1 + 3 ^ (N + 1) * k + 3 ^ (2 * N + 1) * k ^ 2) := ⟨q, hcancel.symm⟩
      rcases Nat.prime_three.dvd_mul.mp h3_dvd with hk3 | hf3
      · exact h3_nd_k hk3
      · omega

/-- Exact `3`-adic order of `4`: `∀ N ≥ 1, ∀ t, 3 ^ N ∣ 4 ^ t - 1 ↔ 3 ^ (N - 1) ∣ t`. -/
private lemma three_pow_dvd_four_pow_sub_one_iff (N : ℕ) (hN : 1 ≤ N) :
    ∀ t : ℕ, 3 ^ N ∣ 4 ^ t - 1 ↔ 3 ^ (N - 1) ∣ t := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  clear hN; simp only [Nat.add_sub_cancel]
  induction m with
  | zero =>
    intro t; simp only [zero_add, pow_one, pow_zero, one_dvd, iff_true]
    have h4m : 4 ^ t % 3 = 1 := by rw [Nat.pow_mod]; simp
    have hge : 1 ≤ 4 ^ t := Nat.one_le_pow _ _ (by decide)
    omega
  | succ m ih =>
    intro t
    constructor
    · intro hdvd
      have hdvd_prev : 3 ^ (m + 1) ∣ 4 ^ t - 1 :=
        dvd_trans (by rw [pow_succ]; exact dvd_mul_right (3 ^ (m + 1)) 3) hdvd
      rcases (ih t).mp hdvd_prev with ⟨q, rfl⟩
      rcases four_pow_three_pow_sub_one_exact m with ⟨⟨u, hu⟩, hnd⟩
      have h3_nd_u : ¬ (3 ∣ u) := by
        rintro ⟨v, rfl⟩; apply hnd; refine ⟨v, ?_⟩; rw [hu, pow_succ]; ring
      have hge4 : 1 ≤ 4 ^ (3 ^ m) := Nat.one_le_pow _ _ (by decide)
      have h4eq : 4 ^ (3 ^ m) = 1 + 3 ^ (m + 1) * u := by omega
      have hbin : ∀ r : ℕ, ((1 + 3 ^ (m + 1) * u : ℕ) : ZMod (3 ^ (m + 2))) ^ r =
          1 + ((r : ℕ) : ZMod (3 ^ (m + 2))) * ((3 ^ (m + 1) * u : ℕ) : ZMod (3 ^ (m + 2))) := by
        intro r
        induction r with
        | zero => simp
        | succ r ihr =>
          rw [pow_succ ((1 + 3 ^ (m + 1) * u : ℕ) : ZMod (3 ^ (m + 2))) r, ihr]
          have hsq0 : ((3 ^ (m + 1) : ℕ) : ZMod (3 ^ (m + 2))) * ((3 ^ (m + 1) : ℕ) : ZMod (3 ^ (m + 2))) = 0 := by
            have hd : 3 ^ (m + 2) ∣ 3 ^ (m + 1) * 3 ^ (m + 1) := by
              rw [← pow_add]; exact Nat.pow_dvd_pow 3 (by omega)
            rw [← Nat.cast_mul]; exact (ZMod.natCast_eq_zero_iff _ _).mpr hd
          push_cast
          calc
            (1 + (r : ZMod (3 ^ (m + 2))) * ((3 ^ (m + 1) : ZMod (3 ^ (m + 2))) * (u : ZMod (3 ^ (m + 2))))) *
                (1 + (3 ^ (m + 1) : ZMod (3 ^ (m + 2))) * (u : ZMod (3 ^ (m + 2))))
                = 1 + ((r : ZMod (3 ^ (m + 2))) + 1) * ((3 ^ (m + 1) : ZMod (3 ^ (m + 2))) * (u : ZMod (3 ^ (m + 2)))) +
                  (r : ZMod (3 ^ (m + 2))) * (u : ZMod (3 ^ (m + 2))) ^ 2 *
                    (((3 ^ (m + 1) : ℕ) : ZMod (3 ^ (m + 2))) * ((3 ^ (m + 1) : ℕ) : ZMod (3 ^ (m + 2)))) := by
                  push_cast; ring
            _ = _ := by rw [hsq0, mul_zero, add_zero]
      have hz : ((4 ^ (3 ^ m * q) - 1 : ℕ) : ZMod (3 ^ (m + 2))) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
      have hge_t : 1 ≤ 4 ^ (3 ^ m * q) := Nat.one_le_pow _ _ (by decide)
      rw [Nat.cast_sub hge_t, Nat.cast_one, pow_mul, h4eq, Nat.cast_pow, hbin q] at hz
      have hprod0 : ((3 ^ (m + 1) * (q * u) : ℕ) : ZMod (3 ^ (m + 2))) = 0 := by
        push_cast at hz ⊢; linear_combination hz
      have hd_qu : 3 ^ (m + 2) ∣ 3 ^ (m + 1) * (q * u) := (ZMod.natCast_eq_zero_iff _ _).mp hprod0
      have h3_qu : 3 ∣ q * u := by
        rw [pow_succ] at hd_qu
        exact (Nat.mul_dvd_mul_iff_left (three_pow_pos (m + 1))).mp hd_qu
      rcases Nat.prime_three.dvd_mul.mp h3_qu with ⟨r, rfl⟩ | hu3
      · refine ⟨r, ?_⟩; rw [pow_succ]; ring
      · exact False.elim (h3_nd_u hu3)
    · rintro ⟨q, rfl⟩
      rcases (four_pow_three_pow_sub_one_exact (m + 1)).1 with ⟨u, hu⟩
      have h1 : 4 ^ (3 ^ (m + 1) * q) = (4 ^ (3 ^ (m + 1))) ^ q := pow_mul 4 (3 ^ (m + 1)) q
      have hd : 4 ^ (3 ^ (m + 1)) - 1 ∣ (4 ^ (3 ^ (m + 1))) ^ q - 1 := by
        have hsub : ∀ (a : ℕ), 1 ≤ a → ∀ (r : ℕ), a - 1 ∣ a ^ r - 1 := by
          intro a ha r
          induction r with
          | zero => simp
          | succ r ihr =>
            have hge' : 1 ≤ a ^ r := Nat.one_le_pow r a ha
            have hstep : a ^ (r + 1) - 1 = a * (a ^ r - 1) + (a - 1) := by
              zify [ha, hge', Nat.one_le_pow (r + 1) a ha]; rw [pow_succ']; ring
            rw [hstep]
            exact dvd_add (dvd_mul_of_dvd_right ihr a) (dvd_refl _)
        exact hsub _ (Nat.one_le_pow _ _ (by decide)) q
      rw [h1]
      exact dvd_trans ⟨u, hu⟩ hd

private lemma t4Map_iterate_closed (N t : ℕ) (x : ZMod (3 ^ N)) :
    (t4Map N)^[t] x = (4 : ZMod (3 ^ N)) ^ t * x + (((4 ^ t - 1) / 3 : ℕ) : ZMod (3 ^ N)) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih]; unfold t4Map
    have hdiv : ∀ k : ℕ, 3 ∣ 4 ^ k - 1 := fun k => by
      have h4m : 4 ^ k % 3 = 1 := by rw [Nat.pow_mod]; simp
      have hge : 1 ≤ 4 ^ k := Nat.one_le_pow _ _ (by decide)
      omega
    have hstep : 4 * ((4 ^ t - 1) / 3) + 1 = (4 ^ (t + 1) - 1) / 3 := by
      have h1 := Nat.mul_div_cancel' (hdiv t)
      have h2 := Nat.mul_div_cancel' (hdiv (t + 1))
      have hge1 : 1 ≤ 4 ^ t := Nat.one_le_pow _ _ (by decide)
      have hge2 : 1 ≤ 4 ^ (t + 1) := Nat.one_le_pow _ _ (by decide)
      rw [pow_succ'] at h2
      omega
    rw [← hstep]; push_cast; rw [pow_succ']; ring

private lemma t4Map_iterate_three_pow (N : ℕ) (x : ZMod (3 ^ N)) :
    (t4Map N)^[3 ^ N] x = x := by
  rw [t4Map_iterate_closed]
  have hd : 3 ^ (N + 1) ∣ 4 ^ (3 ^ N) - 1 := (four_pow_three_pow_sub_one_exact N).1
  have hd_div : 3 ^ N ∣ (4 ^ (3 ^ N) - 1) / 3 := by
    rcases hd with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [hk, show 3 ^ (N + 1) * k = 3 * (3 ^ N * k) by rw [pow_succ']; ring,
      Nat.mul_div_right _ (by decide)]
  have h4_one : (4 : ZMod (3 ^ N)) ^ (3 ^ N) = 1 := by
    have hdN : 3 ^ N ∣ 4 ^ (3 ^ N) - 1 := dvd_trans (by rw [pow_succ]; exact dvd_mul_right _ _) hd
    have hge : 1 ≤ 4 ^ (3 ^ N) := Nat.one_le_pow _ _ (by decide)
    have h0 : ((4 ^ (3 ^ N) - 1 : ℕ) : ZMod (3 ^ N)) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdN
    rw [Nat.cast_sub hge, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at h0
    exact sub_eq_zero.mp h0
  have h0_div : (((4 ^ (3 ^ N) - 1) / 3 : ℕ) : ZMod (3 ^ N)) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr hd_div
  rw [h4_one, one_mul, h0_div, add_zero]

/-- Single full-cycle bijection `t ↦ T_4^t(0)` from `Fin (3 ^ N)` onto `ZMod (3 ^ N)` for ALL `N`. -/
lemma t4Map_orbit_bijective (N : ℕ) :
    Function.Bijective (fun t : Fin (3 ^ N) => (t4Map N)^[t.val] 0) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, by rw [Fintype.card_fin, ZMod.card]⟩
  intro t₁ t₂ heq
  have hle_eq : ∀ a b : Fin (3 ^ N), a.val ≤ b.val →
      (t4Map N)^[a.val] 0 = (t4Map N)^[b.val] 0 → a = b := by
    intro a b hab h
    have hshift : (t4Map N)^[b.val - a.val] 0 = 0 := by
      have hbi : Function.Injective ((t4Map N)^[a.val]) := (t4Map_bijective N).1.iterate a.val
      apply hbi
      rw [← Function.iterate_add_apply, Nat.add_sub_of_le hab, ← h]
    rw [t4Map_iterate_closed, mul_zero, zero_add] at hshift
    have hd_div : 3 ^ N ∣ (4 ^ (b.val - a.val) - 1) / 3 := (ZMod.natCast_eq_zero_iff _ _).mp hshift
    have h3d : 3 ∣ 4 ^ (b.val - a.val) - 1 := by
      have h4m : 4 ^ (b.val - a.val) % 3 = 1 := by rw [Nat.pow_mod]; simp
      have hge : 1 ≤ 4 ^ (b.val - a.val) := Nat.one_le_pow _ _ (by decide)
      omega
    have hd1 : 3 ^ (N + 1) ∣ 4 ^ (b.val - a.val) - 1 := by
      rcases hd_div with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      have hmul := Nat.mul_div_cancel' h3d
      rw [hk] at hmul
      rw [← hmul, pow_succ']; ring
    have hd_diff : 3 ^ N ∣ b.val - a.val := by
      simpa using (three_pow_dvd_four_pow_sub_one_iff (N + 1) (by omega) (b.val - a.val)).mp hd1
    have hlt : b.val - a.val < 3 ^ N := by have := b.isLt; omega
    have hz : b.val - a.val = 0 := by
      by_contra hne
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hd_diff; omega
    exact Fin.ext (by omega)
  rcases le_total t₁.val t₂.val with h | h
  · exact hle_eq t₁ t₂ h heq
  · exact (hle_eq t₂ t₁ h heq.symm).symm

/-- Exact `3`-adic character helper lemmas. -/
private lemma char3_natCast (N n : ℕ) :
    char3 N (n : ZMod (3 ^ N)) = Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) / (3 ^ N : ℂ)) := by
  unfold char3
  rw [ZMod.val_natCast]
  have hdiv : n = 3 ^ N * (n / 3 ^ N) + n % 3 ^ N := (Nat.div_add_mod n (3 ^ N)).symm
  have h3ne : (3 ^ N : ℂ) ≠ 0 := three_pow_ne_zero_C N
  have hsplit : 2 * Real.pi * Complex.I * (n : ℂ) / (3 ^ N : ℂ) =
      ((n / 3 ^ N : ℕ) : ℂ) * (2 * Real.pi * Complex.I) +
      2 * Real.pi * Complex.I * ((n % 3 ^ N : ℕ) : ℂ) / (3 ^ N : ℂ) := by
    conv_lhs => rw [hdiv]
    push_cast; field_simp [h3ne]
  rw [hsplit, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, one_mul]

private lemma char3_zero (N : ℕ) : char3 N 0 = 1 := by unfold char3; simp

private lemma char3_add (N : ℕ) (a b : ZMod (3 ^ N)) :
    char3 N (a + b) = char3 N a * char3 N b := by
  have ha : a = (a.val : ZMod (3 ^ N)) := (ZMod.natCast_zmod_val a).symm
  have hb : b = (b.val : ZMod (3 ^ N)) := (ZMod.natCast_zmod_val b).symm
  calc
    char3 N (a + b) = char3 N (((a.val + b.val : ℕ) : ZMod (3 ^ N))) := by
      conv_lhs => rw [ha, hb]; rw [← Nat.cast_add]
    _ = Complex.exp (2 * Real.pi * Complex.I * ((a.val + b.val : ℕ) : ℂ) / (3 ^ N : ℂ)) :=
      char3_natCast N (a.val + b.val)
    _ = Complex.exp (2 * Real.pi * Complex.I * (a.val : ℂ) / (3 ^ N : ℂ) +
        2 * Real.pi * Complex.I * (b.val : ℂ) / (3 ^ N : ℂ)) := by push_cast; ring_nf
    _ = char3 N a * char3 N b := by rw [Complex.exp_add]; rfl

private lemma char3_neg (N : ℕ) (a : ZMod (3 ^ N)) : char3 N (-a) = (char3 N a)⁻¹ := by
  have h := char3_add N a (-a)
  rw [add_neg_cancel, char3_zero] at h
  exact eq_inv_of_mul_eq_one_right h.symm

private lemma char3_star (N : ℕ) (a : ZMod (3 ^ N)) :
    starRingEnd ℂ (char3 N a) = char3 N (-a) := by
  unfold char3
  rw [← Complex.exp_conj]
  have hconj : starRingEnd ℂ (2 * Real.pi * Complex.I * (a.val : ℂ) / (3 ^ N : ℂ)) =
      -(2 * Real.pi * Complex.I * (a.val : ℂ) / (3 ^ N : ℂ)) := by
    simp only [map_div₀, map_mul, map_pow, Complex.conj_ofReal, Complex.conj_I, map_natCast, map_ofNat]; ring
  rw [hconj, Complex.exp_neg]; exact (char3_neg N a).symm

private lemma norm_char3 (N : ℕ) (a : ZMod (3 ^ N)) : ‖char3 N a‖ = 1 := by
  unfold char3
  have h : 2 * Real.pi * Complex.I * (a.val : ℂ) / (3 ^ N : ℂ) =
      (((2 * Real.pi * (a.val : ℝ) / (3 ^ N : ℝ) : ℝ) : ℂ)) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma char3_eq_one_iff (N : ℕ) (a : ZMod (3 ^ N)) : char3 N a = 1 ↔ a = 0 := by
  constructor
  · intro h; unfold char3 at h
    rw [Complex.exp_eq_one_iff] at h
    rcases h with ⟨k, hk⟩
    have h2pi_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr (ne_of_gt Real.pi_pos)))
        Complex.I_ne_zero
    have h3ne : (3 ^ N : ℂ) ≠ 0 := three_pow_ne_zero_C N
    have heqC : (a.val : ℂ) = (k : ℂ) * (3 ^ N : ℂ) := by
      have h1 : (2 * Real.pi * Complex.I : ℂ) * ((a.val : ℂ) / (3 ^ N : ℂ)) =
          (2 * Real.pi * Complex.I : ℂ) * (k : ℂ) := by
        calc (2 * Real.pi * Complex.I : ℂ) * ((a.val : ℂ) / (3 ^ N : ℂ))
            = 2 * Real.pi * Complex.I * (a.val : ℂ) / (3 ^ N : ℂ) := by ring
          _ = (k : ℂ) * (2 * Real.pi * Complex.I) := hk
          _ = _ := by ring
      exact (div_eq_iff h3ne).mp (mul_left_cancel₀ h2pi_ne h1)
    have heqR : (a.val : ℝ) = (k : ℝ) * (3 ^ N : ℝ) := by exact_mod_cast heqC
    have hlt : (a.val : ℝ) < (3 ^ N : ℝ) := by exact_mod_cast a.val_lt
    have hk0 : k = 0 := by
      have hge0 : (0 : ℝ) ≤ (a.val : ℝ) := Nat.cast_nonneg _
      have h3p : (0 : ℝ) < (3 ^ N : ℝ) := by positivity
      have hk1 : (0 : ℤ) ≤ k := by exact_mod_cast (by nlinarith : (0 : ℝ) ≤ (k : ℝ))
      have hk2 : k < 1 := by exact_mod_cast (by nlinarith : (k : ℝ) < 1)
      omega
    subst hk0
    have ha0 : a.val = 0 := by simp only [Int.cast_zero, zero_mul, Nat.cast_eq_zero] at heqR; exact heqR
    exact (ZMod.val_eq_zero a).mp ha0
  · rintro rfl; exact char3_zero N

private lemma sum_char3_eq (N : ℕ) (k : ZMod (3 ^ N)) :
    ∑ x : ZMod (3 ^ N), char3 N (k * x) = if k = 0 then (3 ^ N : ℂ) else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp only [zero_mul, char3_zero, ↓reduceIte, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
      mul_one, Nat.cast_pow, Nat.cast_ofNat]
  · simp only [hk, ↓reduceIte]
    have hshift : char3 N k * ∑ x : ZMod (3 ^ N), char3 N (k * x) =
        ∑ x : ZMod (3 ^ N), char3 N (k * x) := by
      rw [Finset.mul_sum]
      have hrew : ∀ x : ZMod (3 ^ N), char3 N k * char3 N (k * x) = char3 N (k * (x + 1)) := by
        intro x; rw [mul_add, mul_one, add_comm (k * x) k, char3_add]
      simp_rw [hrew]
      exact Equiv.sum_comp (Equiv.addRight (1 : ZMod (3 ^ N))) (fun x => char3 N (k * x))
    have hne : char3 N k - 1 ≠ 0 := sub_ne_zero.mpr (fun h => hk ((char3_eq_one_iff N k).mp h))
    have hprod : (char3 N k - 1) * ∑ x : ZMod (3 ^ N), char3 N (k * x) = 0 := by linear_combination hshift
    exact (mul_eq_zero.mp hprod).resolve_left hne

private lemma dft3_idft3 (N : ℕ) (F : ZMod (3 ^ N) → ℂ) (m : ZMod (3 ^ N)) :
    dft3 N (idft3 N F) m = F m := by
  unfold dft3 idft3
  have hswap : ∑ x : ZMod (3 ^ N), (∑ k : ZMod (3 ^ N), F k * char3 N (k * x)) * char3 N (-(m * x)) =
      ∑ k : ZMod (3 ^ N), F k * ∑ x : ZMod (3 ^ N), char3 N ((k - m) * x) := by
    simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro k _
    apply Finset.sum_congr rfl; intro x _
    rw [mul_assoc, ← char3_add, show k * x + -(m * x) = (k - m) * x by ring]
  rw [hswap]; simp_rw [sum_char3_eq, sub_eq_zero]
  rw [Finset.sum_eq_single m]
  · simp only [↓reduceIte]; field_simp [three_pow_ne_zero_C N]
  · intro k _ hkm; simp [hkm]
  · intro h; exact absurd (Finset.mem_univ m) h

private lemma idft3_dft3 (N : ℕ) (f : ZMod (3 ^ N) → ℂ) (x : ZMod (3 ^ N)) :
    idft3 N (dft3 N f) x = f x := by
  unfold idft3 dft3
  have hswap : ∑ k : ZMod (3 ^ N),
        ((3 ^ N : ℂ)⁻¹ * ∑ y : ZMod (3 ^ N), f y * char3 N (-(k * y))) * char3 N (k * x) =
      (3 ^ N : ℂ)⁻¹ * ∑ y : ZMod (3 ^ N), f y * ∑ k : ZMod (3 ^ N), char3 N ((x - y) * k) := by
    simp_rw [mul_assoc, ← Finset.mul_sum]; congr 1
    simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro y _
    apply Finset.sum_congr rfl; intro k _
    rw [mul_assoc, ← char3_add, show -(k * y) + k * x = (x - y) * k by ring]
  rw [hswap]; simp_rw [sum_char3_eq, sub_eq_zero]
  rw [Finset.sum_eq_single x]
  · simp only [↓reduceIte]; field_simp [three_pow_ne_zero_C N]
  · intro y _ hyx; simp [Ne.symm hyx]
  · intro h; exact absurd (Finset.mem_univ x) h

private lemma parseval_dft3 (N : ℕ) (f : ZMod (3 ^ N) → ℂ) :
    ∑ k : ZMod (3 ^ N), ‖dft3 N f k‖ ^ 2 = (3 ^ N : ℝ)⁻¹ * ∑ x : ZMod (3 ^ N), ‖f x‖ ^ 2 := by
  have hC : ∑ k : ZMod (3 ^ N), (‖dft3 N f k‖ ^ 2 : ℂ) =
      ((3 ^ N : ℝ)⁻¹ : ℂ) * ∑ x : ZMod (3 ^ N), (‖f x‖ ^ 2 : ℂ) := by
    have hnormC : ∀ z : ℂ, (‖z‖ ^ 2 : ℂ) = z * starRingEnd ℂ z := by
      intro z; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
    simp_rw [hnormC]
    have h1 : ∀ k : ZMod (3 ^ N),
        dft3 N f k * starRingEnd ℂ (dft3 N f k) =
          (3 ^ N : ℂ)⁻¹ * (3 ^ N : ℂ)⁻¹ *
            ∑ x : ZMod (3 ^ N), ∑ y : ZMod (3 ^ N),
              f x * starRingEnd ℂ (f y) * char3 N ((y - x) * k) := by
      intro k; unfold dft3
      rw [map_mul, map_inv₀, map_pow, map_ofNat, map_sum]
      have hterm : ∀ y : ZMod (3 ^ N),
          starRingEnd ℂ (f y * char3 N (-(k * y))) = starRingEnd ℂ (f y) * char3 N (k * y) := by
        intro y; rw [map_mul, char3_star, neg_neg]
      simp_rw [hterm]
      calc
        ((3 ^ N : ℂ)⁻¹ * ∑ x, f x * char3 N (-(k * x))) *
            ((3 ^ N : ℂ)⁻¹ * ∑ y, starRingEnd ℂ (f y) * char3 N (k * y))
            = (3 ^ N : ℂ)⁻¹ * (3 ^ N : ℂ)⁻¹ *
                ((∑ x, f x * char3 N (-(k * x))) * (∑ y, starRingEnd ℂ (f y) * char3 N (k * y))) := by ring
        _ = (3 ^ N : ℂ)⁻¹ * (3 ^ N : ℂ)⁻¹ *
              ∑ x, ∑ y, f x * starRingEnd ℂ (f y) * char3 N ((y - x) * k) := by
              congr 1; rw [Finset.sum_mul]
              apply Finset.sum_congr rfl; intro x _; rw [Finset.mul_sum]
              apply Finset.sum_congr rfl; intro y _
              rw [show (y - x) * k = -(k * x) + k * y by ring, char3_add]; ring
    simp_rw [h1, ← Finset.mul_sum]
    have hswap : ∑ k : ZMod (3 ^ N), ∑ x : ZMod (3 ^ N), ∑ y : ZMod (3 ^ N),
          f x * starRingEnd ℂ (f y) * char3 N ((y - x) * k) =
        ∑ x : ZMod (3 ^ N), ∑ y : ZMod (3 ^ N),
          f x * starRingEnd ℂ (f y) * ∑ k : ZMod (3 ^ N), char3 N ((y - x) * k) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro x _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro y _
      rw [Finset.mul_sum]
    rw [hswap]
    simp_rw [sum_char3_eq, sub_eq_zero]
    have hdiag : ∀ x : ZMod (3 ^ N),
        ∑ y : ZMod (3 ^ N), f x * starRingEnd ℂ (f y) * (if y = x then (3 ^ N : ℂ) else 0) =
          (3 ^ N : ℂ) * (f x * starRingEnd ℂ (f x)) := by
      intro x; rw [Finset.sum_eq_single x]
      · simp; ring
      · intro y _ hyx; simp [hyx]
      · intro h; exact absurd (Finset.mem_univ x) h
    simp_rw [hdiag, ← Finset.mul_sum]
    have h3ne : (3 ^ N : ℂ) ≠ 0 := three_pow_ne_zero_C N
    push_cast; field_simp [h3ne]
  have hL : (∑ k : ZMod (3 ^ N), ((‖dft3 N f k‖ : ℂ) ^ 2)) =
      ((∑ k : ZMod (3 ^ N), ‖dft3 N f k‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  have hR : ((3 ^ N : ℝ)⁻¹ : ℂ) * ∑ x : ZMod (3 ^ N), ((‖f x‖ : ℂ) ^ 2) =
      (((3 ^ N : ℝ)⁻¹ * ∑ x : ZMod (3 ^ N), ‖f x‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [hL, hR] at hC
  exact Complex.ofReal_injective hC

private lemma card_zmod_not_dvd_three (N : ℕ) (hN : 1 ≤ N) :
    (Finset.univ.filter (fun m : ZMod (3 ^ N) => m.val % 3 ≠ 0)).card = 2 * 3 ^ (N - 1) := by
  have hpow : 3 ^ N = 3 * 3 ^ (N - 1) := by
    conv_lhs => rw [show N = (N - 1) + 1 by omega, pow_succ']
  have hdiv3 : (Finset.univ.filter (fun m : ZMod (3 ^ N) => m.val % 3 = 0)).card = 3 ^ (N - 1) := by
    have hcard : (Finset.univ.filter (fun m : ZMod (3 ^ N) => m.val % 3 = 0)).card =
        (Finset.univ : Finset (Fin (3 ^ (N - 1)))).card := by
      refine Finset.card_bij (fun m hm => ⟨m.val / 3, by have := m.val_lt; omega⟩) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro m₁ h1 m₂ h2 heq
        have hm1 : m₁.val % 3 = 0 := (Finset.mem_filter.mp h1).2
        have hm2 : m₂.val % 3 = 0 := (Finset.mem_filter.mp h2).2
        have hq := congrArg Fin.val heq; dsimp only at hq
        exact ZMod.val_injective (3 ^ N) (by omega)
      · intro k _
        have hlt : 3 * k.val < 3 ^ N := by have := k.isLt; omega
        refine ⟨((3 * k.val : ℕ) : ZMod (3 ^ N)), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.ext ?_⟩
        · rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]; omega
        · dsimp only; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.mul_div_right _ (by decide)]
    rw [hcard, Finset.card_univ, Fintype.card_fin]
  have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (ZMod (3 ^ N))))
    (p := fun m : ZMod (3 ^ N) => m.val % 3 = 0)
  rw [Finset.card_univ, ZMod.card, hdiv3] at htot
  change 3 ^ (N - 1) + (Finset.univ.filter (fun m : ZMod (3 ^ N) => m.val % 3 ≠ 0)).card = 3 ^ N at htot
  omega

private lemma isShellZeroC_iff_dft3_div_three (N : ℕ) (hN : 1 ≤ N) (f : ZMod (3 ^ N) → ℂ) :
    isShellZeroC N f ↔ ∀ m : ZMod (3 ^ N), m.val % 3 = 0 → dft3 N f m = 0 := by
  let K := 3 ^ (N - 1)
  have hpow : 3 ^ N = 3 * K := by
    dsimp only [K]; conv_lhs => rw [show N = (N - 1) + 1 by omega, pow_succ']
  have hcharK : ∀ m : ZMod (3 ^ N),
      1 + char3 N (m * ((K : ℕ) : ZMod (3 ^ N))) + char3 N (m * ((2 * K : ℕ) : ZMod (3 ^ N))) =
        if m.val % 3 = 0 then 3 else 0 := by
    intro m
    let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
    have hω3 : ω ^ 3 = 1 := by
      dsimp only [ω]
      rw [← Complex.exp_nat_mul, show ((3 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / 3) = 2 * Real.pi * Complex.I by
        push_cast; ring, Complex.exp_two_pi_mul_I]
    have hω_ne1 : ω ≠ 1 := by
      intro h1; dsimp only [ω] at h1
      rw [Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨k, hk⟩
      have h2pi_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr (ne_of_gt Real.pi_pos)))
          Complex.I_ne_zero
      have h13 : (1 / 3 : ℂ) = (k : ℂ) := mul_left_cancel₀ h2pi_ne (by linear_combination hk)
      have h13R : (1 / 3 : ℝ) = (k : ℝ) := by simpa using congrArg Complex.re h13
      have h3k : (3 : ℤ) * k = 1 := by
        have : (3 : ℝ) * (k : ℝ) = 1 := by linarith
        exact_mod_cast this
      omega
    have hω_sum : 1 + ω + ω ^ 2 = 0 := by
      have hfac : (ω - 1) * (1 + ω + ω ^ 2) = 0 := by linear_combination hω3
      exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hω_ne1)
    have hm1 : char3 N (m * ((K : ℕ) : ZMod (3 ^ N))) = ω ^ (m.val % 3) := by
      have h1 : m * ((K : ℕ) : ZMod (3 ^ N)) = ((m.val * K : ℕ) : ZMod (3 ^ N)) := by
        conv_lhs => rw [← ZMod.natCast_zmod_val m]; rw [← Nat.cast_mul]
      rw [h1, char3_natCast]
      have hfrac : 2 * Real.pi * Complex.I * ((m.val * K : ℕ) : ℂ) / (3 ^ N : ℂ) =
          (m.val : ℂ) * (2 * Real.pi * Complex.I / 3) := by
        have h3C : (3 ^ N : ℂ) = 3 * (K : ℂ) := by exact_mod_cast hpow
        rw [h3C]; push_cast
        have hKne : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (three_pow_pos (N - 1)))
        field_simp [hKne]
      rw [hfrac, Complex.exp_nat_mul]
      have hdiv : m.val = 3 * (m.val / 3) + m.val % 3 := (Nat.div_add_mod m.val 3).symm
      conv_lhs => rw [hdiv, pow_add, pow_mul, hω3, one_pow, one_mul]
    have hm2 : char3 N (m * ((2 * K : ℕ) : ZMod (3 ^ N))) = (ω ^ (m.val % 3)) ^ 2 := by
      have h2 : m * ((2 * K : ℕ) : ZMod (3 ^ N)) = m * ((K : ℕ) : ZMod (3 ^ N)) + m * ((K : ℕ) : ZMod (3 ^ N)) := by
        push_cast; ring
      rw [h2, char3_add, hm1, sq]
    rw [hm1, hm2]
    have hm_cases : m.val % 3 = 0 ∨ m.val % 3 = 1 ∨ m.val % 3 = 2 := by omega
    rcases hm_cases with h0 | h1 | h2
    · rw [h0]; simp; norm_num
    · rw [h1]; simp only [one_ne_zero, ↓reduceIte, pow_one]; exact hω_sum
    · rw [h2]; simp only [show (2 : ℕ) ≠ 0 by decide, ↓reduceIte]
      have hω4 : (ω ^ 2) ^ 2 = ω := by
        calc (ω ^ 2) ^ 2 = ω ^ 3 * ω := by ring
          _ = ω := by rw [hω3, one_mul]
      rw [hω4]; linear_combination hω_sum
  constructor
  · intro hsh m hm0
    unfold dft3
    have hsum_fib : ∑ x : ZMod (3 ^ N), f x * char3 N (-(m * x)) =
        ∑ z : Fin K, (f ((z.val : ℕ) : ZMod (3 ^ N)) * char3 N (-(m * ((z.val : ℕ) : ZMod (3 ^ N)))) +
          f (((z.val + K : ℕ) : ZMod (3 ^ N))) * char3 N (-(m * (((z.val + K : ℕ) : ZMod (3 ^ N))))) +
          f (((z.val + 2 * K : ℕ) : ZMod (3 ^ N))) * char3 N (-(m * (((z.val + 2 * K : ℕ) : ZMod (3 ^ N)))))) := by
      have heq : ∑ x : ZMod (3 ^ N), f x * char3 N (-(m * x)) =
          ∑ p : Fin 3 × Fin K,
            f (((p.2.val + p.1.val * K : ℕ) : ZMod (3 ^ N))) *
              char3 N (-(m * (((p.2.val + p.1.val * K : ℕ) : ZMod (3 ^ N))))) := by
        refine (Fintype.sum_bijective (fun p : Fin 3 × Fin K => (((p.2.val + p.1.val * K : ℕ) : ZMod (3 ^ N))))
          ?_ _ _ (fun _ => rfl)).symm
        refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, by
          rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, ZMod.card, hpow]⟩
        intro p₁ p₂ h
        have hlt1 : p₁.2.val + p₁.1.val * K < 3 ^ N := by have := p₁.1.isLt; have := p₁.2.isLt; nlinarith
        have hlt2 : p₂.2.val + p₂.1.val * K < 3 ^ N := by have := p₂.1.isLt; have := p₂.2.isLt; nlinarith
        have hv := congrArg ZMod.val h
        rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hv
        have h2 : p₁.2.val = p₂.2.val := by
          have := congrArg (· % K) hv
          rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
            Nat.mod_eq_of_lt p₁.2.isLt, Nat.mod_eq_of_lt p₂.2.isLt] at this
          exact this
        have h1 : p₁.1.val = p₂.1.val := by
          have hK0 : 0 < K := three_pow_pos (N - 1)
          have : p₁.1.val * K = p₂.1.val * K := by omega
          exact Nat.eq_of_mul_eq_mul_right hK0 this
        exact Prod.ext (Fin.ext h1) (Fin.ext h2)
      rw [heq, Fintype.sum_prod_type_right]
      apply Finset.sum_congr rfl; intro z _
      rw [Fin.sum_univ_three]
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two, zero_mul, add_zero, one_mul]
    rw [hsum_fib]
    have h0K : char3 N (-(m * ((K : ℕ) : ZMod (3 ^ N)))) = 1 := by
      rw [char3_neg]
      have h1 : char3 N (m * ((K : ℕ) : ZMod (3 ^ N))) = 1 := by
        have hm1 : m * ((K : ℕ) : ZMod (3 ^ N)) = 0 := by
          have h2 : m * ((K : ℕ) : ZMod (3 ^ N)) = ((m.val * K : ℕ) : ZMod (3 ^ N)) := by
            conv_lhs => rw [← ZMod.natCast_zmod_val m]; rw [← Nat.cast_mul]
          rw [h2, ZMod.natCast_eq_zero_iff]
          have hd : ∀ (a b c : ℕ), a = 3 * b → 3 ∣ c → a ∣ c * b := by
            rintro _ b c rfl hc; exact Nat.mul_dvd_mul_right hc b
          exact hd (3 ^ N) K m.val hpow (Nat.dvd_of_mod_eq_zero hm0)
        rw [hm1, char3_zero]
      rw [h1, inv_one]
    have hsum0 : ∀ z : Fin K,
        f ((z.val : ℕ) : ZMod (3 ^ N)) * char3 N (-(m * ((z.val : ℕ) : ZMod (3 ^ N)))) +
        f (((z.val + K : ℕ) : ZMod (3 ^ N))) * char3 N (-(m * (((z.val + K : ℕ) : ZMod (3 ^ N))))) +
        f (((z.val + 2 * K : ℕ) : ZMod (3 ^ N))) * char3 N (-(m * (((z.val + 2 * K : ℕ) : ZMod (3 ^ N))))) = 0 := by
      intro z
      have hc1 : char3 N (-(m * (((z.val + K : ℕ) : ZMod (3 ^ N))))) =
          char3 N (-(m * ((z.val : ℕ) : ZMod (3 ^ N)))) := by
        rw [Nat.cast_add, mul_add, neg_add, char3_add, h0K, mul_one]
      have hc2 : char3 N (-(m * (((z.val + 2 * K : ℕ) : ZMod (3 ^ N))))) =
          char3 N (-(m * ((z.val : ℕ) : ZMod (3 ^ N)))) := by
        have : -(m * (((z.val + 2 * K : ℕ) : ZMod (3 ^ N)))) =
            -(m * ((z.val : ℕ) : ZMod (3 ^ N))) + -(m * ((K : ℕ) : ZMod (3 ^ N))) +
            -(m * ((K : ℕ) : ZMod (3 ^ N))) := by push_cast; ring
        rw [this, char3_add, char3_add, h0K, mul_one, mul_one]
      rw [hc1, hc2, ← add_mul, ← add_mul, hsh z, zero_mul]
    simp_rw [hsum0, Finset.sum_const_zero, mul_zero]
  · intro hF z
    have hinv : ∀ x : ZMod (3 ^ N), f x = idft3 N (dft3 N f) x := fun x => (idft3_dft3 N f x).symm
    rw [hinv, hinv, hinv]
    unfold idft3
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero; intro m _
    have hfac :
        dft3 N f m * char3 N (m * ((z.val : ℕ) : ZMod (3 ^ N))) +
        dft3 N f m * char3 N (m * (((z.val + K : ℕ) : ZMod (3 ^ N)))) +
        dft3 N f m * char3 N (m * (((z.val + 2 * K : ℕ) : ZMod (3 ^ N)))) =
        dft3 N f m * char3 N (m * ((z.val : ℕ) : ZMod (3 ^ N))) *
          (1 + char3 N (m * ((K : ℕ) : ZMod (3 ^ N))) + char3 N (m * ((2 * K : ℕ) : ZMod (3 ^ N)))) := by
      have h1 : char3 N (m * (((z.val + K : ℕ) : ZMod (3 ^ N)))) =
          char3 N (m * ((z.val : ℕ) : ZMod (3 ^ N))) * char3 N (m * ((K : ℕ) : ZMod (3 ^ N))) := by
        rw [Nat.cast_add, mul_add, char3_add]
      have h2 : char3 N (m * (((z.val + 2 * K : ℕ) : ZMod (3 ^ N)))) =
          char3 N (m * ((z.val : ℕ) : ZMod (3 ^ N))) * char3 N (m * ((2 * K : ℕ) : ZMod (3 ^ N))) := by
        rw [Nat.cast_add, mul_add, char3_add]
      rw [h1, h2]; ring
    rw [hfac, hcharK m]
    by_cases hm0 : m.val % 3 = 0
    · rw [hF m hm0, zero_mul, zero_mul]
    · simp [hm0]

/-!
## Section 1: `[LJ1C]` + `[LI1B]` Exact `1D` Cramér–Ballot Rate Function, Two-Sided All-`N`
## Negative-Binomial Sandwich, Three-Regime Phase-Wall Trichotomy, & Formal Barrier #35
-/

/-- Cramér cumulant generating function `Λ_{v_min}(t) = t v_min - log(2 - e^t)` for `V = v_min + Geom_0(1/2)`. -/
noncomputable def cramerCGF (v_min : ℕ) (t : ℝ) : ℝ :=
  t * (v_min : ℝ) - Real.log (2 - Real.exp t)

/-- Exact Cramér Legendre–Fenchel rate function `I(u) = (1 + u) log 2 + u log u - (1 + u) log(1 + u)` (`u > 0`). -/
noncomputable def cramerRateI (u : ℝ) : ℝ :=
  (1 + u) * Real.log 2 + u * Real.log u - (1 + u) * Real.log (1 + u)

/-- Exact base-`3` Cramér decay exponent `α_Cramér(TRUE) = I(log_2 3 - 1) / log 3 ≈ 0.050044`. -/
noncomputable def alphaCramerTrue : ℝ :=
  cramerRateI (Real.log 3 / Real.log 2 - 1) / Real.log 3

/-- Exact `N`-step `1D` coherent phase-wall probability mass `C(k + N - 1, N - 1) 2^{-(k + N)}`. -/
noncomputable def phaseWallMass (N k : ℕ) : ℝ :=
  (Nat.choose (k + N - 1) (N - 1) : ℝ) * (1 / 2 : ℝ) ^ (k + N)

/-- Exact elementary derivative of `cramerRateI u`: `I'(u) = log(2 u / (1 + u))` (`u > 0`). -/
private lemma hasDerivAt_cramerRateI (u : ℝ) (hu : 0 < u) :
    HasDerivAt cramerRateI (Real.log (2 * u / (1 + u))) u := by
  have h1u : 0 < 1 + u := by linarith
  have hfun : cramerRateI =
      fun x : ℝ => (1 + x) * Real.log 2 + x * Real.log x - (1 + x) * Real.log (1 + x) := rfl
  rw [hfun]
  have hd1 : HasDerivAt (fun x : ℝ => (1 + x) * Real.log 2) (Real.log 2) u :=
    (((hasDerivAt_const u (1 : ℝ)).add (hasDerivAt_id u)).mul_const (Real.log 2)).congr_deriv (by ring)
  have hd2 : HasDerivAt (fun x : ℝ => x * Real.log x) (Real.log u + 1) u := by
    have h := (hasDerivAt_id u).mul (Real.hasDerivAt_log (ne_of_gt hu))
    refine h.congr_deriv ?_
    simp only [id_eq]; field_simp [ne_of_gt hu]
  have hd3 : HasDerivAt (fun x : ℝ => (1 + x) * Real.log (1 + x)) (Real.log (1 + u) + 1) u := by
    have h1x : HasDerivAt (fun x : ℝ => 1 + x) 1 u :=
      ((hasDerivAt_const u (1 : ℝ)).add (hasDerivAt_id u)).congr_deriv (by ring)
    have hlog : HasDerivAt (fun x : ℝ => Real.log (1 + x)) ((1 + u)⁻¹ * 1) u :=
      (Real.hasDerivAt_log (ne_of_gt h1u)).comp u h1x
    have h := h1x.mul hlog
    refine h.congr_deriv ?_
    field_simp [ne_of_gt h1u]
  refine ((hd1.add hd2).sub hd3).congr_deriv ?_
  rw [Real.log_div (by positivity) (ne_of_gt h1u), Real.log_mul (by norm_num) (ne_of_gt hu)]
  ring

/-- Exact `atanh` Taylor lower and upper bounds for `Real.log ((1 + x) / (1 - x))` (`0 < x < 1`, `∀ K : ℕ`). -/
private lemma log_one_add_div_one_sub_bounds (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) (K : ℕ) :
    (∑ j ∈ Finset.range K, (2 / ((2 * j + 1 : ℕ) : ℝ)) * x ^ (2 * j + 1)) ≤
      Real.log ((1 + x) / (1 - x)) ∧
    Real.log ((1 + x) / (1 - x)) ≤
      (∑ j ∈ Finset.range K, (2 / ((2 * j + 1 : ℕ) : ℝ)) * x ^ (2 * j + 1)) +
        (2 / (((2 * K + 1 : ℕ) : ℝ) * (1 - x ^ 2))) * x ^ (2 * K + 1) := by
  let S : ℝ → ℝ := fun t => ∑ j ∈ Finset.range K, (2 / ((2 * j + 1 : ℕ) : ℝ)) * t ^ (2 * j + 1)
  let f : ℝ → ℝ := fun t => Real.log ((1 + t) / (1 - t)) - S t
  have hgeom : ∀ t : ℝ, (∑ j ∈ Finset.range K, (t ^ 2) ^ j) * (1 - t ^ 2) = 1 - t ^ (2 * K) := by
    intro t
    have hg := geom_sum_mul (t ^ 2) K
    rw [← pow_mul] at hg
    linarith
  have hd_log : ∀ t ∈ Set.Icc (0 : ℝ) x,
      HasDerivAt (fun s : ℝ => Real.log ((1 + s) / (1 - s))) (2 / (1 - t ^ 2)) t := by
    intro t ht
    have h1pt : 0 < 1 + t := by linarith [ht.1]
    have h1mt : 0 < 1 - t := by linarith [ht.2]
    have hd_num : HasDerivAt (fun s : ℝ => 1 + s) 1 t :=
      ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).congr_deriv (by ring)
    have hd_den : HasDerivAt (fun s : ℝ => 1 - s) (-1) t :=
      ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).congr_deriv (by ring)
    have hd_div := hd_num.div hd_den (ne_of_gt h1mt)
    have hpos_q : (1 + t) / (1 - t) ≠ 0 := ne_of_gt (div_pos h1pt h1mt)
    refine ((Real.hasDerivAt_log hpos_q).comp t hd_div).congr_deriv ?_
    have h1mt2 : 1 - t ^ 2 ≠ 0 := by nlinarith
    field_simp [ne_of_gt h1pt, ne_of_gt h1mt, h1mt2]; ring
  have hd_S : ∀ t : ℝ, HasDerivAt S (2 * ∑ j ∈ Finset.range K, (t ^ 2) ^ j) t := by
    intro t
    have hterm : ∀ j ∈ Finset.range K,
        HasDerivAt (fun s : ℝ => (2 / ((2 * j + 1 : ℕ) : ℝ)) * s ^ (2 * j + 1)) (2 * (t ^ 2) ^ j) t := by
      intro j _
      have hp : HasDerivAt (fun s : ℝ => s ^ (2 * j + 1)) (((2 * j + 1 : ℕ) : ℝ) * t ^ (2 * j)) t := by
        simpa using (hasDerivAt_pow (2 * j + 1) t)
      refine (hp.const_mul (2 / ((2 * j + 1 : ℕ) : ℝ))).congr_deriv ?_
      have hne : ((2 * j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      rw [← pow_mul]; field_simp [hne]
    have hS_eq : S = ∑ j ∈ Finset.range K, (fun s : ℝ => (2 / ((2 * j + 1 : ℕ) : ℝ)) * s ^ (2 * j + 1)) := by
      funext s; simp [S]
    rw [hS_eq]
    have hsum := HasDerivAt.sum hterm
    refine hsum.congr_deriv ?_
    rw [Finset.mul_sum]
  have hd_f : ∀ t ∈ Set.Icc (0 : ℝ) x, HasDerivAt f (2 * t ^ (2 * K) / (1 - t ^ 2)) t := by
    intro t ht
    have h1mt2 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    refine ((hd_log t ht).sub (hd_S t)).congr_deriv ?_
    have hgt := hgeom t
    field_simp [ne_of_gt h1mt2]; linarith
  have hf0 : f 0 = 0 := by
    dsimp only [f, S]
    simp only [add_zero, sub_zero, div_one, Real.log_one, zero_sub, neg_eq_zero]
    apply Finset.sum_eq_zero; intro j _
    rw [zero_pow (by omega : 2 * j + 1 ≠ 0), mul_zero]
  constructor
  · -- Lower bound: f(0) = 0 and f'(t) ≥ 0 on [0, x] ⇒ 0 ≤ f(x)!
    have hmono : f 0 ≤ f x := by
      have hcont : ContinuousOn f (Set.Icc 0 x) := fun t ht => (hd_f t ht).continuousAt.continuousWithinAt
      have hdiff : ∀ t ∈ Set.Ioo 0 x, HasDerivAt f (2 * t ^ (2 * K) / (1 - t ^ 2)) t :=
        fun t ht => hd_f t ⟨ht.1.le, ht.2.le⟩
      rcases exists_hasDerivAt_eq_slope f _ hx0 hcont hdiff with ⟨c, hc, hslope⟩
      have hnonneg : 0 ≤ 2 * c ^ (2 * K) / (1 - c ^ 2) := by
        have : 0 < 1 - c ^ 2 := by nlinarith [hc.1, hc.2]
        have : 0 ≤ c ^ (2 * K) := pow_nonneg hc.1.le _
        positivity
      rw [hslope, sub_zero] at hnonneg
      have := (div_nonneg_iff.mp hnonneg).resolve_right (fun h => by linarith [h.2])
      linarith [this.1]
    rw [hf0] at hmono; dsimp only [f] at hmono; linarith
  · -- Upper bound: g(t) = f(t) - C * t^{2K+1} has g(0) = 0 and g'(t) ≤ 0 on [0, x]!
    let C : ℝ := 2 / (((2 * K + 1 : ℕ) : ℝ) * (1 - x ^ 2))
    let g : ℝ → ℝ := fun t => f t - C * t ^ (2 * K + 1)
    have hg0 : g 0 = 0 := by
      dsimp only [g]; rw [hf0, zero_pow (by omega : 2 * K + 1 ≠ 0), mul_zero, sub_zero]
    have hd_g : ∀ t ∈ Set.Icc (0 : ℝ) x,
        HasDerivAt g (2 * t ^ (2 * K) / (1 - t ^ 2) - 2 * t ^ (2 * K) / (1 - x ^ 2)) t := by
      intro t ht
      have h1mx2 : 0 < 1 - x ^ 2 := by nlinarith
      have hp : HasDerivAt (fun s : ℝ => s ^ (2 * K + 1)) (((2 * K + 1 : ℕ) : ℝ) * t ^ (2 * K)) t := by
        simpa using (hasDerivAt_pow (2 * K + 1) t)
      have hc : HasDerivAt (fun s : ℝ => C * s ^ (2 * K + 1)) (2 * t ^ (2 * K) / (1 - x ^ 2)) t := by
        refine (hp.const_mul C).congr_deriv ?_
        dsimp only [C]
        have hne : ((2 * K + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [hne, ne_of_gt h1mx2]
      exact (hd_f t ht).sub hc
    have hanti : g x ≤ g 0 := by
      have hcont : ContinuousOn g (Set.Icc 0 x) := fun t ht => (hd_g t ht).continuousAt.continuousWithinAt
      have hdiff : ∀ t ∈ Set.Ioo 0 x,
          HasDerivAt g (2 * t ^ (2 * K) / (1 - t ^ 2) - 2 * t ^ (2 * K) / (1 - x ^ 2)) t :=
        fun t ht => hd_g t ⟨ht.1.le, ht.2.le⟩
      rcases exists_hasDerivAt_eq_slope g _ hx0 hcont hdiff with ⟨c, hc, hslope⟩
      have hle0 : 2 * c ^ (2 * K) / (1 - c ^ 2) - 2 * c ^ (2 * K) / (1 - x ^ 2) ≤ 0 := by
        have h1mc2 : 0 < 1 - c ^ 2 := by nlinarith [hc.1, hc.2]
        have h1mx2 : 0 < 1 - x ^ 2 := by nlinarith
        have hle_den : 1 - x ^ 2 ≤ 1 - c ^ 2 := by nlinarith [hc.1, hc.2]
        have hnn : 0 ≤ 2 * c ^ (2 * K) := mul_nonneg (by norm_num) (pow_nonneg hc.1.le _)
        have hdiv := div_le_div_of_nonneg_left hnn h1mx2 hle_den
        linarith
      rw [hslope, sub_zero] at hle0
      have hmul := (div_le_iff₀ hx0).mp hle0
      linarith
    rw [hg0] at hanti; dsimp only [g, f, C] at hanti; linarith

private lemma log_rat_bounds (r : ℝ) (hr : 1 < r) (K : ℕ) :
    let x := (r - 1) / (r + 1)
    (∑ j ∈ Finset.range K, (2 / ((2 * j + 1 : ℕ) : ℝ)) * x ^ (2 * j + 1)) ≤ Real.log r ∧
    Real.log r ≤
      (∑ j ∈ Finset.range K, (2 / ((2 * j + 1 : ℕ) : ℝ)) * x ^ (2 * j + 1)) +
        (2 / (((2 * K + 1 : ℕ) : ℝ) * (1 - x ^ 2))) * x ^ (2 * K + 1) := by
  intro x
  have hx0 : 0 < x := div_pos (by linarith) (by linarith)
  have hx1 : x < 1 := by dsimp only [x]; rw [div_lt_one (by linarith)]; linarith
  have hreq : (1 + x) / (1 - x) = r := by
    dsimp only [x]; field_simp [show r + 1 ≠ 0 by linarith]; ring
  simpa only [hreq] using log_one_add_div_one_sub_bounds x hx0 hx1 K

private lemma alphaCramerTrue_bounds
    (hstrict_dec : ∀ {u₁ u₂ : ℝ}, 0 < u₁ → u₁ < u₂ → u₂ ≤ 1 → cramerRateI u₂ < cramerRateI u₁) :
    (15849 / 10000 : ℝ) < Real.log 3 / Real.log 2 ∧ Real.log 3 / Real.log 2 < (15850 / 10000 : ℝ) ∧
    (500 / 10000 : ℝ) < alphaCramerTrue ∧ alphaCramerTrue < (501 / 10000 : ℝ) := by
  have hl2 : (693146 / 1000000 : ℝ) < Real.log 2 ∧ Real.log 2 < (693148 / 1000000 : ℝ) := by
    have h := log_rat_bounds 2 (by norm_num) 5
    have hlo : (693146 / 1000000 : ℝ) < ∑ j ∈ Finset.range 5, (2 / ((2 * j + 1 : ℕ) : ℝ)) * (((2 : ℝ) - 1) / ((2 : ℝ) + 1)) ^ (2 * j + 1) := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]; norm_num
    have hhi : (∑ j ∈ Finset.range 5, (2 / ((2 * j + 1 : ℕ) : ℝ)) * (((2 : ℝ) - 1) / ((2 : ℝ) + 1)) ^ (2 * j + 1)) +
        (2 / (((2 * 5 + 1 : ℕ) : ℝ) * (1 - (((2 : ℝ) - 1) / ((2 : ℝ) + 1)) ^ 2))) * (((2 : ℝ) - 1) / ((2 : ℝ) + 1)) ^ (2 * 5 + 1) <
        (693148 / 1000000 : ℝ) := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]; norm_num
    exact ⟨lt_of_lt_of_le hlo h.1, lt_of_le_of_lt h.2 hhi⟩
  have hl32 : (405464 / 1000000 : ℝ) < Real.log (3 / 2) ∧ Real.log (3 / 2) < (405466 / 1000000 : ℝ) := by
    have h := log_rat_bounds (3 / 2) (by norm_num) 4
    have hlo : (405464 / 1000000 : ℝ) < ∑ j ∈ Finset.range 4, (2 / ((2 * j + 1 : ℕ) : ℝ)) * (((3 / 2 : ℝ) - 1) / ((3 / 2 : ℝ) + 1)) ^ (2 * j + 1) := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]; norm_num
    have hhi : (∑ j ∈ Finset.range 4, (2 / ((2 * j + 1 : ℕ) : ℝ)) * (((3 / 2 : ℝ) - 1) / ((3 / 2 : ℝ) + 1)) ^ (2 * j + 1)) +
        (2 / (((2 * 4 + 1 : ℕ) : ℝ) * (1 - (((3 / 2 : ℝ) - 1) / ((3 / 2 : ℝ) + 1)) ^ 2))) * (((3 / 2 : ℝ) - 1) / ((3 / 2 : ℝ) + 1)) ^ (2 * 4 + 1) <
        (405466 / 1000000 : ℝ) := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]; norm_num
    exact ⟨lt_of_lt_of_le hlo h.1, lt_of_le_of_lt h.2 hhi⟩
  have hl3 : (1098610 / 1000000 : ℝ) < Real.log 3 ∧ Real.log 3 < (1098614 / 1000000 : ℝ) := by
    have h3 : Real.log 3 = Real.log 2 + Real.log (3 / 2) := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    rw [h3]; constructor <;> linarith [hl2.1, hl2.2, hl32.1, hl32.2]
  have hL_lo : (15849 / 10000 : ℝ) < Real.log 3 / Real.log 2 := by
    rw [lt_div_iff₀ (by linarith [hl2.1])]; linarith [hl2.2, hl3.1]
  have hL_hi : Real.log 3 / Real.log 2 < (15850 / 10000 : ℝ) := by
    rw [div_lt_iff₀ (by linarith [hl2.1])]; linarith [hl2.1, hl3.2]
  unfold alphaCramerTrue
  set u0 := Real.log 3 / Real.log 2 - 1
  have hu0_lo : (5849 / 10000 : ℝ) < u0 := by dsimp only [u0]; linarith
  have hu0_hi : u0 < (5850 / 10000 : ℝ) := by dsimp only [u0]; linarith
  have hI_lb : cramerRateI (5850 / 10000) < cramerRateI u0 :=
    hstrict_dec (by linarith) hu0_hi (by norm_num)
  have hI_ub : cramerRateI u0 < cramerRateI (5849 / 10000) :=
    hstrict_dec (by norm_num) hu0_lo (by linarith)
  have hI_5850 : (5496 / 100000 : ℝ) < cramerRateI (5850 / 10000) := by
    unfold cramerRateI
    have hlog_inv : Real.log (5850 / 10000 : ℝ) = -Real.log (200 / 117 : ℝ) := by
      rw [← Real.log_inv]; norm_num
    have h1p : (1 + 5850 / 10000 : ℝ) = 317 / 200 := by norm_num
    have hb1 : Real.log (200 / 117 : ℝ) < (536144 / 1000000 : ℝ) := by
      have h := (log_rat_bounds (200 / 117) (by norm_num) 3).2
      have hnum : (∑ j ∈ Finset.range 3, (2 / ((2 * j + 1 : ℕ) : ℝ)) * (((200 / 117 : ℝ) - 1) / ((200 / 117 : ℝ) + 1)) ^ (2 * j + 1)) +
          (2 / (((2 * 3 + 1 : ℕ) : ℝ) * (1 - (((200 / 117 : ℝ) - 1) / ((200 / 117 : ℝ) + 1)) ^ 2))) *
            (((200 / 117 : ℝ) - 1) / ((200 / 117 : ℝ) + 1)) ^ (2 * 3 + 1) < (536144 / 1000000 : ℝ) := by
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]; norm_num
      exact lt_of_le_of_lt h hnum
    have hb2 : Real.log (317 / 200 : ℝ) < (460585 / 1000000 : ℝ) := by
      have h := (log_rat_bounds (317 / 200) (by norm_num) 3).2
      have hnum : (∑ j ∈ Finset.range 3, (2 / ((2 * j + 1 : ℕ) : ℝ)) * (((317 / 200 : ℝ) - 1) / ((317 / 200 : ℝ) + 1)) ^ (2 * j + 1)) +
          (2 / (((2 * 3 + 1 : ℕ) : ℝ) * (1 - (((317 / 200 : ℝ) - 1) / ((317 / 200 : ℝ) + 1)) ^ 2))) *
            (((317 / 200 : ℝ) - 1) / ((317 / 200 : ℝ) + 1)) ^ (2 * 3 + 1) < (460585 / 1000000 : ℝ) := by
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]; norm_num
      exact lt_of_le_of_lt h hnum
    rw [hlog_inv, h1p]; linarith [hl2.1]
  have hI_5849 : cramerRateI (5849 / 10000) < (5503 / 100000 : ℝ) := by
    unfold cramerRateI
    have hlog_inv : Real.log (5849 / 10000 : ℝ) = -Real.log (10000 / 5849 : ℝ) := by
      rw [← Real.log_inv]; norm_num
    have h1p : (1 + 5849 / 10000 : ℝ) = 15849 / 10000 := by norm_num
    have hb1 : (536288 / 1000000 : ℝ) < Real.log (10000 / 5849 : ℝ) := by
      have h := (log_rat_bounds (10000 / 5849) (by norm_num) 3).1
      have hnum : (536288 / 1000000 : ℝ) <
          ∑ j ∈ Finset.range 3, (2 / ((2 * j + 1 : ℕ) : ℝ)) * (((10000 / 5849 : ℝ) - 1) / ((10000 / 5849 : ℝ) + 1)) ^ (2 * j + 1) := by
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]; norm_num
      exact lt_of_lt_of_le hnum h
    have hb2 : (460512 / 1000000 : ℝ) < Real.log (15849 / 10000 : ℝ) := by
      have h := (log_rat_bounds (15849 / 10000) (by norm_num) 3).1
      have hnum : (460512 / 1000000 : ℝ) <
          ∑ j ∈ Finset.range 3, (2 / ((2 * j + 1 : ℕ) : ℝ)) * (((15849 / 10000 : ℝ) - 1) / ((15849 / 10000 : ℝ) + 1)) ^ (2 * j + 1) := by
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]; norm_num
      exact lt_of_lt_of_le hnum h
    rw [hlog_inv, h1p]; linarith [hl2.2]
  have hl3_pos : 0 < Real.log 3 := by linarith [hl3.1]
  refine ⟨hL_lo, hL_hi, ?_, ?_⟩
  · rw [lt_div_iff₀ hl3_pos]; linarith [hl3.2]
  · rw [div_lt_iff₀ hl3_pos]; linarith [hl3.1]

private lemma cramer_neg_binom_sandwich (N k : ℕ) (hN : 1 ≤ N) (hk : 1 ≤ k) :
    ((N : ℝ) / ((k + N : ℕ) : ℝ) ^ 2) * Real.exp (-(N : ℝ) * cramerRateI ((k : ℝ) / (N : ℝ))) ≤
      phaseWallMass N k ∧
    phaseWallMass N k ≤
      ((N : ℝ) / ((k + N : ℕ) : ℝ)) * Real.exp (-(N : ℝ) * cramerRateI ((k : ℝ) / (N : ℝ))) := by
  let n : ℕ := k + N - 1
  let p : ℝ := (k : ℝ) / ((k + N : ℕ) : ℝ)
  let q : ℝ := (N : ℝ) / ((k + N : ℕ) : ℝ)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hkN_pos : (0 : ℝ) < ((k + N : ℕ) : ℝ) := by positivity
  have hp_pos : 0 < p := div_pos hk_pos hkN_pos
  have hq_pos : 0 < q := div_pos hN_pos hkN_pos
  have hpq : p + q = 1 := by dsimp only [p, q]; push_cast; field_simp [show (k : ℝ) + (N : ℝ) ≠ 0 by positivity]
  have hsum1 : ∑ j ∈ Finset.range (n + 1), (Nat.choose n j : ℝ) * p ^ j * q ^ (n - j) = 1 := by
    have h := add_pow p q n
    rw [hpq, one_pow] at h
    rw [h]; apply Finset.sum_congr rfl; intro j _; ring
  have hkn : k ≤ n := by dsimp only [n]; omega
  have hnk : n - k = N - 1 := by dsimp only [n]; omega
  have hchoose_symm : Nat.choose n k = Nat.choose n (N - 1) := by
    rw [← hnk]; exact (Nat.choose_symm hkn).symm
  let T : ℕ → ℝ := fun j => (Nat.choose n j : ℝ) * p ^ j * q ^ (n - j)
  have hT_nn : ∀ j : ℕ, 0 ≤ T j := fun j => by dsimp only [T]; positivity
  have hT_le1 : T k ≤ 1 := by
    rw [← hsum1]
    exact Finset.single_le_sum (fun j _ => hT_nn j) (Finset.mem_range.mpr (by omega))
  have hT_max : ∀ j ∈ Finset.range (n + 1), T j ≤ T k := by
    have hstep : ∀ j < n,
        (T j ≤ T (j + 1) ↔ j < k) ∧ (T (j + 1) ≤ T j ↔ k ≤ j + 1) := by
      intro j hj
      have hch : ((Nat.choose n (j + 1) : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) =
          ((Nat.choose n j : ℕ) : ℝ) * ((n - j : ℕ) : ℝ) := by
        have hnat : (j + 1) * Nat.choose n (j + 1) = (n - j) * Nat.choose n j := by
          have := Nat.choose_succ_right_eq n j; linarith
        have hcast : ((j + 1 : ℕ) : ℝ) * (Nat.choose n (j + 1) : ℝ) =
            ((n - j : ℕ) : ℝ) * (Nat.choose n j : ℝ) := by exact_mod_cast hnat
        linarith
      have hpow_q : q ^ (n - j) = q * q ^ (n - (j + 1)) := by
        rw [show n - j = (n - (j + 1)) + 1 by omega, pow_succ']
      have hrel : T (j + 1) * (((j + 1 : ℕ) : ℝ) * (N : ℝ)) =
          T j * (((n - j : ℕ) : ℝ) * (k : ℝ)) := by
        dsimp only [T]
        rw [pow_succ p j, hpow_q]
        have hpq_rat : p * (N : ℝ) = q * (k : ℝ) := by dsimp only [p, q]; field_simp [ne_of_gt hkN_pos]
        calc
          (Nat.choose n (j + 1) : ℝ) * (p ^ j * p) * q ^ (n - (j + 1)) * (((j + 1 : ℕ) : ℝ) * (N : ℝ))
              = ((Nat.choose n (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ)) * (p * (N : ℝ)) * (p ^ j * q ^ (n - (j + 1))) := by ring
          _ = ((Nat.choose n j : ℝ) * ((n - j : ℕ) : ℝ)) * (q * (k : ℝ)) * (p ^ j * q ^ (n - (j + 1))) := by
                rw [hch, hpq_rat]
          _ = (Nat.choose n j : ℝ) * p ^ j * (q * q ^ (n - (j + 1))) * (((n - j : ℕ) : ℝ) * (k : ℝ)) := by ring
      have hT_pos : 0 < T j := by
        dsimp only [T]
        have hcp : 0 < Nat.choose n j := Nat.choose_pos (by omega)
        positivity
      have hden_pos : 0 < ((j + 1 : ℕ) : ℝ) * (N : ℝ) := by positivity
      have hcmp_nat : ((j + 1 : ℕ) : ℝ) * (N : ℝ) ≤ ((n - j : ℕ) : ℝ) * (k : ℝ) ↔ j < k := by
        have h1 : (j + 1) * N ≤ (n - j) * k ↔ j < k := by
          constructor
          · intro h; by_contra hge; have hkj : k ≤ j := by omega
            have : n - j ≤ N - 1 := by omega
            have h1' : (n - j) * k ≤ (N - 1) * k := Nat.mul_le_mul_right k this
            have h2' : (k + 1) * N ≤ (j + 1) * N := Nat.mul_le_mul_right N (by omega)
            have h3' : (N - 1) * k + k = N * k := by zify [hN]; ring
            nlinarith
          · intro hlt
            have h1' : N ≤ n - j := by omega
            have h2' : j + 1 ≤ k := by omega
            nlinarith
        constructor
        · intro hR; exact h1.mp (by exact_mod_cast hR)
        · intro hlt; exact_mod_cast h1.mpr hlt
      have hcmp_nat2 : ((n - j : ℕ) : ℝ) * (k : ℝ) ≤ ((j + 1 : ℕ) : ℝ) * (N : ℝ) ↔ k ≤ j + 1 := by
        have h1 : (n - j) * k ≤ (j + 1) * N ↔ k ≤ j + 1 := by
          constructor
          · intro h; by_contra hlt; have hjk : j + 1 < k := by omega
            have h1' : N + 1 ≤ n - j := by omega
            have h2' : j + 2 ≤ k := by omega
            nlinarith
          · intro hle
            have h1' : n - j ≤ N := by omega
            nlinarith
        constructor
        · intro hR; exact h1.mp (by exact_mod_cast hR)
        · intro hle; exact_mod_cast h1.mpr hle
      constructor
      · constructor
        · intro hle; exact hcmp_nat.mp (by nlinarith)
        · intro hlt; have := hcmp_nat.mpr hlt; nlinarith
      · constructor
        · intro hle; exact hcmp_nat2.mp (by nlinarith)
        · intro hle; have := hcmp_nat2.mpr hle; nlinarith
    intro j hj
    have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rcases le_total j k with hjk | hkj
    · have hasc : ∀ d : ℕ, j + d ≤ k → T j ≤ T (j + d) := by
        intro d; induction d with
        | zero => intro _; simp
        | succ d ihd =>
          intro hd
          have h1 := ihd (by omega)
          have h2 := (hstep (j + d) (by omega)).1.mpr (by omega)
          rw [← add_assoc]; exact le_trans h1 h2
      simpa [Nat.add_sub_of_le hjk] using hasc (k - j) (by omega)
    · have hdesc : ∀ d : ℕ, k + d ≤ n → T (k + d) ≤ T k := by
        intro d; induction d with
        | zero => intro _; simp
        | succ d ihd =>
          intro hd
          have h1 := ihd (by omega)
          have h2 := (hstep (k + d) (by omega)).2.mpr (by omega)
          rw [← add_assoc]; exact le_trans h2 h1
      simpa [Nat.add_sub_of_le hkj] using hdesc (j - k) (by omega)
  have hT_ge : (1 : ℝ) / ((k + N : ℕ) : ℝ) ≤ T k := by
    have hle : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * T k := by
      calc
        (1 : ℝ) = ∑ j ∈ Finset.range (n + 1), T j := hsum1.symm
        _ ≤ ∑ _j ∈ Finset.range (n + 1), T k := Finset.sum_le_sum hT_max
        _ = ((n + 1 : ℕ) : ℝ) * T k := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hn1 : n + 1 = k + N := by dsimp only [n]; omega
    rw [hn1] at hle
    rw [div_le_iff₀ hkN_pos]; linarith
  have hexp_eq : Real.exp (-(N : ℝ) * cramerRateI ((k : ℝ) / (N : ℝ))) =
      (1 / 2 : ℝ) ^ (k + N) / (p ^ k * q ^ N) := by
    have h1pu : 1 + (k : ℝ) / (N : ℝ) = ((k + N : ℕ) : ℝ) / (N : ℝ) := by
      push_cast; field_simp [ne_of_gt hN_pos]; ring
    have hN_rate : -(N : ℝ) * cramerRateI ((k : ℝ) / (N : ℝ)) =
        -((k + N : ℕ) : ℝ) * Real.log 2 - (k : ℝ) * Real.log p - (N : ℝ) * Real.log q := by
      unfold cramerRateI
      rw [h1pu, Real.log_div (ne_of_gt hk_pos) (ne_of_gt hN_pos),
        Real.log_div (ne_of_gt hkN_pos) (ne_of_gt hN_pos)]
      dsimp only [p, q]
      rw [Real.log_div (ne_of_gt hk_pos) (ne_of_gt hkN_pos),
        Real.log_div (ne_of_gt hN_pos) (ne_of_gt hkN_pos)]
      push_cast; field_simp [ne_of_gt hN_pos]; ring
    rw [hN_rate, neg_mul, Real.exp_sub, Real.exp_sub, Real.exp_neg]
    have hlog_pow : ∀ (a : ℝ) (m : ℕ), 0 < a → Real.exp ((m : ℝ) * Real.log a) = a ^ m := by
      intro a m ha; rw [mul_comm, Real.exp_mul, Real.exp_log ha, Real.rpow_natCast]
    rw [hlog_pow 2 (k + N) (by norm_num), hlog_pow p k hp_pos, hlog_pow q N hq_pos]
    rw [one_div, inv_pow, div_div, div_eq_mul_inv]
  have hmass_eq : phaseWallMass N k =
      T k * q * Real.exp (-(N : ℝ) * cramerRateI ((k : ℝ) / (N : ℝ))) := by
    unfold phaseWallMass; rw [hexp_eq]
    dsimp only [T]; rw [hchoose_symm, hnk]
    dsimp only [n]
    have hqN : q ^ N = q ^ (N - 1) * q := by
      conv_lhs => rw [show N = (N - 1) + 1 by omega, pow_succ]
    rw [hqN]
    have hpne : p ^ k ≠ 0 := pow_ne_zero k (ne_of_gt hp_pos)
    have hqne : q ^ (N - 1) ≠ 0 := pow_ne_zero (N - 1) (ne_of_gt hq_pos)
    have hq1 : q ≠ 0 := ne_of_gt hq_pos
    field_simp [hpne, hqne, hq1]
  rw [hmass_eq]
  have hexp_pos : 0 < Real.exp (-(N : ℝ) * cramerRateI ((k : ℝ) / (N : ℝ))) := Real.exp_pos _
  constructor
  · have h1 : (N : ℝ) / ((k + N : ℕ) : ℝ) ^ 2 = (1 / ((k + N : ℕ) : ℝ)) * q := by
      dsimp only [q]; ring
    rw [h1]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hT_ge hq_pos.le) hexp_pos.le
  · have h1 : T k * q ≤ q := by nlinarith
    exact mul_le_mul_of_nonneg_right h1 hexp_pos.le

private lemma formal_barrier_thirty_five_ell_infty_vs_l2 {α C B : ℝ} (hα : α < 1 / 2) (hC : 0 < C) (_hB : 0 < B) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∃ f : ZMod (3 ^ N) → ℂ,
        isShellZeroC N f ∧
        (∀ k : ZMod (3 ^ N), ‖dft3 N f k‖ ≤ C * (3 : ℝ) ^ (-α * (N : ℝ))) ∧
        B < (3 ^ N : ℝ)⁻¹ * ∑ x : ZMod (3 ^ N), ‖f x‖ ^ 2 := by
  have hgap : 0 < 1 - 2 * α := by linarith
  have h3g : 1 < (3 : ℝ) ^ (1 - 2 * α) := Real.one_lt_rpow (by norm_num) hgap
  obtain ⟨M0, hM0⟩ := exists_nat_gt ((3 * B / (2 * C ^ 2)) / ((3 : ℝ) ^ (1 - 2 * α) - 1))
  refine ⟨max 1 (M0 + 1), ?_⟩
  intro N hN
  have hN1 : 1 ≤ N := le_trans (le_max_left _ _) hN
  have hN_ge : M0 + 1 ≤ N := le_trans (le_max_right _ _) hN
  let amp : ℝ := C * (3 : ℝ) ^ (-α * (N : ℝ))
  have hamp_pos : 0 < amp := mul_pos hC (Real.rpow_pos_of_pos (by norm_num) _)
  let F : ZMod (3 ^ N) → ℂ := fun k => if k.val % 3 = 0 then 0 else (amp : ℂ)
  let f : ZMod (3 ^ N) → ℂ := idft3 N F
  have hdft_f : ∀ k : ZMod (3 ^ N), dft3 N f k = F k := fun k => dft3_idft3 N F k
  have hf_sh : isShellZeroC N f := by
    rw [isShellZeroC_iff_dft3_div_three N hN1]
    intro m hm; rw [hdft_f m]; dsimp only [F]; simp [hm]
  refine ⟨f, hf_sh, ?_, ?_⟩
  · intro k; rw [hdft_f k]; dsimp only [F]
    split_ifs
    · rw [norm_zero]; exact hamp_pos.le
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hamp_pos]
  · rw [← parseval_dft3 N f]
    have hterm : ∀ k : ZMod (3 ^ N), ‖dft3 N f k‖ ^ 2 = if k.val % 3 ≠ 0 then amp ^ 2 else 0 := by
      intro k; rw [hdft_f k]; dsimp only [F]
      by_cases hk : k.val % 3 = 0
      · simp [hk]
      · simp only [hk, ↓reduceIte, ne_eq, not_false_eq_true, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hamp_pos]
    simp_rw [hterm]
    have hsum_eq : ∑ k : ZMod (3 ^ N), (if k.val % 3 ≠ 0 then amp ^ 2 else 0) =
        ((2 * 3 ^ (N - 1) : ℕ) : ℝ) * amp ^ 2 := by
      rw [← Finset.sum_filter, Finset.sum_const, card_zmod_not_dvd_three N hN1, nsmul_eq_mul]
    rw [hsum_eq]
    have hamp_sq : ((2 * 3 ^ (N - 1) : ℕ) : ℝ) * amp ^ 2 =
        (2 / 3 : ℝ) * C ^ 2 * ((3 : ℝ) ^ (1 - 2 * α)) ^ N := by
      dsimp only [amp]
      have h3N : ((3 ^ (N - 1) : ℕ) : ℝ) = (3 : ℝ) ^ N / 3 := by
        have hnat : 3 ^ N = 3 * 3 ^ (N - 1) := by
          conv_lhs => rw [show N = (N - 1) + 1 by omega, pow_succ']
        have hR : (3 : ℝ) ^ N = 3 * ((3 ^ (N - 1) : ℕ) : ℝ) := by exact_mod_cast hnat
        linarith
      have hpow_combine : (3 : ℝ) ^ N * ((3 : ℝ) ^ (-α * (N : ℝ))) ^ 2 = ((3 : ℝ) ^ (1 - 2 * α)) ^ N := by
        rw [← Real.rpow_natCast (3 : ℝ) N, ← Real.rpow_natCast ((3 : ℝ) ^ (-α * (N : ℝ))) 2,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3), ← Real.rpow_add (by norm_num : (0 : ℝ) < 3),
          ← Real.rpow_natCast ((3 : ℝ) ^ (1 - 2 * α)) N, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
        congr 1; push_cast; ring
      rw [Nat.cast_mul, Nat.cast_ofNat, h3N]
      calc
        2 * ((3 : ℝ) ^ N / 3) * (C * (3 : ℝ) ^ (-α * (N : ℝ))) ^ 2
            = (2 / 3 : ℝ) * C ^ 2 * ((3 : ℝ) ^ N * ((3 : ℝ) ^ (-α * (N : ℝ))) ^ 2) := by ring
        _ = (2 / 3 : ℝ) * C ^ 2 * ((3 : ℝ) ^ (1 - 2 * α)) ^ N := by rw [hpow_combine]
    rw [hamp_sq]
    have hbern : 1 + (N : ℝ) * ((3 : ℝ) ^ (1 - 2 * α) - 1) ≤ ((3 : ℝ) ^ (1 - 2 * α)) ^ N := by
      have hstep : ∀ n : ℕ, 1 + (n : ℝ) * ((3 : ℝ) ^ (1 - 2 * α) - 1) ≤ ((3 : ℝ) ^ (1 - 2 * α)) ^ n := by
        intro n; induction n with
        | zero => simp
        | succ n ihn =>
          rw [Nat.cast_succ, pow_succ]
          have hnn : 0 ≤ (3 : ℝ) ^ (1 - 2 * α) - 1 := by linarith
          have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
          have h1 : (1 + (n : ℝ) * ((3 : ℝ) ^ (1 - 2 * α) - 1)) * (3 : ℝ) ^ (1 - 2 * α) ≤
              ((3 : ℝ) ^ (1 - 2 * α)) ^ n * (3 : ℝ) ^ (1 - 2 * α) :=
            mul_le_mul_of_nonneg_right ihn (by linarith)
          have h2 : 0 ≤ (n : ℝ) * ((3 : ℝ) ^ (1 - 2 * α) - 1) ^ 2 := mul_nonneg hn_nn (sq_nonneg _)
          linarith
      exact hstep N
    have hM0_lt : (M0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : M0 < N)
    have hmul := (div_lt_iff₀ (by linarith : 0 < (3 : ℝ) ^ (1 - 2 * α) - 1)).mp (lt_trans hM0 hM0_lt)
    have hpow_gt : 3 * B / (2 * C ^ 2) < ((3 : ℝ) ^ (1 - 2 * α)) ^ N := by linarith
    have hC2_pos : 0 < 2 * C ^ 2 := by positivity
    have hfin := (div_lt_iff₀ hC2_pos).mp hpow_gt
    linarith

/-- **Theorem 1.1 (`[LJ1C]` + `[LI1B]`): Exact `1D` Cramér–Ballot Rate Function, Two-Sided All-`N`
Negative-Binomial Sandwich, Three-Regime Phase-Wall Trichotomy, & Formal Barrier #35**:
1. **Exact Legendre–Fenchel Duality (`∀ v_min, ∀ x > v_min`)**: `∀ t < log 2`,
   `t x - Λ_{v_min}(t) ≤ I(x - v_min)`, with unique maximizer `t^* = log(2 u / (1 + u)) < log 2`;
2. **Exact Positivity, Unique Zero, Strict Monotonicity, & Derivative**: `I(u) ≥ 0`, `I(u) = 0 ↔ u = 1`,
   `HasDerivAt I (log(2 u / (1 + u))) u`, strictly decreasing on `(0, 1)`, strictly increasing on `(1, ∞)`;
3. **Exact Two-Sided All-`N`, All-`k` Negative-Binomial Cramér Sandwich**:
   `N / (k + N)^2 * exp(-N * I(k / N)) ≤ phaseWallMass N k ≤ N / (k + N) * exp(-N * I(k / N))`
   (`∀ N ≥ 1, ∀ k ≥ 1`), and `SHIFT` zero-rate `1 / (4 N) ≤ phaseWallMass N N ≤ 1 / 2`;
4. **Exact Three-Regime Phase-Wall Trichotomy & Sharp `3`-Digit Enclosure of `α_Cramér(TRUE)`**:
   - `SHIFT`: `1 < log 3 / log 2` (`I(1) = 0`);
   - `TRUE`: `1 < log 3 / log 2 < 2` AND **`500 / 10000 < alphaCramerTrue < 501 / 10000`** (`≪ 1 / 2`!);
   - `V ≥ 2`: `∀ v_min ≥ 2, ∀ N ≥ 1, (log 3 / log 2) * N < v_min * N`;
5. **Formal Barrier #35 (Pointwise `ℓ^∞` Sub-Criticality)**: for EVERY `α < 1 / 2` (and explicitly
   `α = alphaCramerTrue`), EVERY `C > 0`, `B > 0`, `∃ N₀, ∀ N ≥ N₀`, there exists a shell function
   `f ∈ V_N ⊖ V_{N - 1}` with `∀ k, ‖dft3 N f k‖ ≤ C * 3^{-α N}` YET `3^{-N} ∑_x ‖f x‖^2 > B`! -/
theorem exact_cramer_rate_legendre_sandwich_and_barrier_thirty_five :
    (∀ (v_min : ℕ) {x : ℝ}, (v_min : ℝ) < x →
      let u := x - (v_min : ℝ)
      let tStar := Real.log (2 * u / (1 + u))
      tStar < Real.log 2 ∧
      tStar * x - cramerCGF v_min tStar = cramerRateI u ∧
      (∀ {t : ℝ}, t < Real.log 2 → t * x - cramerCGF v_min t ≤ cramerRateI u) ∧
      (∀ {t : ℝ}, t < Real.log 2 → t * x - cramerCGF v_min t = cramerRateI u → t = tStar)) ∧
    (∀ {u : ℝ}, 0 < u →
      0 ≤ cramerRateI u ∧ (cramerRateI u = 0 ↔ u = 1) ∧
      HasDerivAt cramerRateI (Real.log (2 * u / (1 + u))) u) ∧
    (∀ {u₁ u₂ : ℝ}, 0 < u₁ → u₁ < u₂ → u₂ ≤ 1 → cramerRateI u₂ < cramerRateI u₁) ∧
    (∀ {u₁ u₂ : ℝ}, 1 ≤ u₁ → u₁ < u₂ → cramerRateI u₁ < cramerRateI u₂) ∧
    (∀ (N k : ℕ), 1 ≤ N → 1 ≤ k →
      ((N : ℝ) / ((k + N : ℕ) : ℝ) ^ 2) * Real.exp (-(N : ℝ) * cramerRateI ((k : ℝ) / (N : ℝ))) ≤
        phaseWallMass N k ∧
      phaseWallMass N k ≤
        ((N : ℝ) / ((k + N : ℕ) : ℝ)) * Real.exp (-(N : ℝ) * cramerRateI ((k : ℝ) / (N : ℝ)))) ∧
    (∀ (N : ℕ), 1 ≤ N →
      1 / (4 * (N : ℝ)) ≤ phaseWallMass N N ∧ phaseWallMass N N ≤ 1 / 2) ∧
    ((1 : ℝ) < Real.log 3 / Real.log 2 ∧ Real.log 3 / Real.log 2 < 2 ∧
      (500 / 10000 : ℝ) < alphaCramerTrue ∧ alphaCramerTrue < (501 / 10000 : ℝ) ∧
      alphaCramerTrue < 1 / 2 ∧
      (∀ (v_min N : ℕ), 2 ≤ v_min → 1 ≤ N →
        (Real.log 3 / Real.log 2) * (N : ℝ) < (v_min : ℝ) * (N : ℝ))) ∧
    (∀ {α C B : ℝ}, α < 1 / 2 → 0 < C → 0 < B →
      ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        ∃ f : ZMod (3 ^ N) → ℂ,
          isShellZeroC N f ∧
          (∀ k : ZMod (3 ^ N), ‖dft3 N f k‖ ≤ C * (3 : ℝ) ^ (-α * (N : ℝ))) ∧
          B < (3 ^ N : ℝ)⁻¹ * ∑ x : ZMod (3 ^ N), ‖f x‖ ^ 2) := by
  have hstrict_dec : ∀ {u₁ u₂ : ℝ}, 0 < u₁ → u₁ < u₂ → u₂ ≤ 1 → cramerRateI u₂ < cramerRateI u₁ := by
    intro u₁ u₂ hu1 hlt hu2
    have hcont : ContinuousOn cramerRateI (Set.Icc u₁ u₂) :=
      fun t ht => (hasDerivAt_cramerRateI t (by linarith [ht.1])).continuousAt.continuousWithinAt
    have hdiff : ∀ t ∈ Set.Ioo u₁ u₂, HasDerivAt cramerRateI (Real.log (2 * t / (1 + t))) t :=
      fun t ht => hasDerivAt_cramerRateI t (by linarith [ht.1])
    rcases exists_hasDerivAt_eq_slope cramerRateI _ hlt hcont hdiff with ⟨c, hc, hslope⟩
    have hc_pos : 0 < c := by linarith [hc.1]
    have hc_lt1 : c < 1 := by linarith [hc.2]
    have hlt1 : 2 * c / (1 + c) < 1 := by rw [div_lt_one (by linarith)]; linarith
    have hneg : Real.log (2 * c / (1 + c)) < 0 := Real.log_neg (by positivity) hlt1
    rw [hslope] at hneg
    have hmul := (div_lt_iff₀ (by linarith : 0 < u₂ - u₁)).mp hneg
    linarith
  have hstrict_inc : ∀ {u₁ u₂ : ℝ}, 1 ≤ u₁ → u₁ < u₂ → cramerRateI u₁ < cramerRateI u₂ := by
    intro u₁ u₂ hu1 hlt
    have hcont : ContinuousOn cramerRateI (Set.Icc u₁ u₂) :=
      fun t ht => (hasDerivAt_cramerRateI t (by linarith [ht.1])).continuousAt.continuousWithinAt
    have hdiff : ∀ t ∈ Set.Ioo u₁ u₂, HasDerivAt cramerRateI (Real.log (2 * t / (1 + t))) t :=
      fun t ht => hasDerivAt_cramerRateI t (by linarith [ht.1])
    rcases exists_hasDerivAt_eq_slope cramerRateI _ hlt hcont hdiff with ⟨c, hc, hslope⟩
    have hc_gt1 : 1 < c := by linarith [hc.1]
    have hgt1 : 1 < 2 * c / (1 + c) := by rw [one_lt_div (by linarith)]; linarith
    have hpos : 0 < Real.log (2 * c / (1 + c)) := Real.log_pos hgt1
    rw [hslope] at hpos
    have hmul := (lt_div_iff₀ (by linarith : 0 < u₂ - u₁)).mp hpos
    linarith
  have hI1 : cramerRateI 1 = 0 := by unfold cramerRateI; norm_num
  have hI_props : ∀ {u : ℝ}, 0 < u →
      0 ≤ cramerRateI u ∧ (cramerRateI u = 0 ↔ u = 1) ∧
      HasDerivAt cramerRateI (Real.log (2 * u / (1 + u))) u := by
    intro u hu
    refine ⟨?_, ?_, hasDerivAt_cramerRateI u hu⟩
    · rcases lt_trichotomy u 1 with hlt | rfl | hgt
      · linarith [hstrict_dec hu hlt le_rfl, hI1]
      · rw [hI1]
      · linarith [hstrict_inc le_rfl hgt, hI1]
    · constructor
      · intro h0
        rcases lt_trichotomy u 1 with hlt | heq | hgt
        · linarith [hstrict_dec hu hlt le_rfl, hI1]
        · exact heq
        · linarith [hstrict_inc le_rfl hgt, hI1]
      · rintro rfl; exact hI1
  -- (3) Exact 2-sided negative-binomial Cramér sandwich via cramer_neg_binom_sandwich!
  have hsand := cramer_neg_binom_sandwich
  -- (4) Exact 3-digit alphaCramerTrue bounds via alphaCramerTrue_bounds!
  rcases alphaCramerTrue_bounds hstrict_dec with ⟨hL_lo, hL_hi, halpha_lo, halpha_hi⟩
  refine ⟨?_, hI_props, hstrict_dec, hstrict_inc, hsand, ?_, ?_, fun hα hC hB => formal_barrier_thirty_five_ell_infty_vs_l2 hα hC hB⟩
  · -- (1) Exact Legendre-Fenchel duality for cramerCGF v_min!
    intro v_min x hx u tStar
    have hu_pos : 0 < u := by dsimp only [u]; linarith
    have h2u_pos : 0 < 2 * u / (1 + u) := by positivity
    have h2u_lt2 : 2 * u / (1 + u) < 2 := by rw [div_lt_iff₀ (by linarith)]; linarith
    have htStar_lt : tStar < Real.log 2 := Real.log_lt_log h2u_pos h2u_lt2
    have hexp_tStar : Real.exp tStar = 2 * u / (1 + u) := Real.exp_log h2u_pos
    have h2m_tStar : 2 - Real.exp tStar = 2 / (1 + u) := by
      rw [hexp_tStar]; field_simp [show 1 + u ≠ 0 by linarith]; ring
    have heq_tStar : tStar * x - cramerCGF v_min tStar = cramerRateI u := by
      unfold cramerCGF cramerRateI
      have hxu : tStar * x - tStar * (v_min : ℝ) = tStar * u := by dsimp only [u]; ring
      rw [show tStar * x - (tStar * (v_min : ℝ) - Real.log (2 - Real.exp tStar)) =
          tStar * u + Real.log (2 - Real.exp tStar) by linarith [hxu]]
      rw [h2m_tStar]
      dsimp only [tStar]
      rw [Real.log_div (by positivity) (by linarith), Real.log_mul (by norm_num) (ne_of_gt hu_pos),
        Real.log_div (by norm_num) (by linarith)]
      ring
    -- Define φ(t) := t * x - cramerCGF v_min t = t * u + log(2 - e^t); φ'(t) = u - e^t / (2 - e^t)!
    let φ : ℝ → ℝ := fun t => t * x - cramerCGF v_min t
    have hφ_eq : ∀ t : ℝ, φ t = t * u + Real.log (2 - Real.exp t) := by
      intro t; dsimp only [φ, cramerCGF, u]; ring
    have hd_φ : ∀ t : ℝ, t < Real.log 2 → HasDerivAt φ (u - Real.exp t / (2 - Real.exp t)) t := by
      intro t ht
      have h2m : 0 < 2 - Real.exp t := by
        have : Real.exp t < 2 := by rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2)]; exact Real.exp_lt_exp.mpr ht
        linarith
      have hfun : φ = fun s => s * u + Real.log (2 - Real.exp s) := funext hφ_eq
      rw [hfun]
      have hd1 : HasDerivAt (fun s => s * u) u t := by simpa using (hasDerivAt_id t).mul_const u
      have hd2 : HasDerivAt (fun s => 2 - Real.exp s) (-Real.exp t) t :=
        ((hasDerivAt_const t (2 : ℝ)).sub (Real.hasDerivAt_exp t)).congr_deriv (by ring)
      have hd3 : HasDerivAt (fun s => Real.log (2 - Real.exp s)) ((2 - Real.exp t)⁻¹ * (-Real.exp t)) t :=
        show HasDerivAt (Real.log ∘ fun s => 2 - Real.exp s) ((2 - Real.exp t)⁻¹ * (-Real.exp t)) t from
          (Real.hasDerivAt_log (ne_of_gt h2m)).comp t hd2
      refine (hd1.add hd3).congr_deriv ?_; ring
    have hlt_strict : ∀ {t : ℝ}, t < Real.log 2 → t ≠ tStar → φ t < φ tStar := by
      intro t ht hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hcont : ContinuousOn φ (Set.Icc t tStar) :=
          fun s hs => (hd_φ s (lt_of_le_of_lt hs.2 htStar_lt)).continuousAt.continuousWithinAt
        have hdiff : ∀ s ∈ Set.Ioo t tStar, HasDerivAt φ (u - Real.exp s / (2 - Real.exp s)) s :=
          fun s hs => hd_φ s (lt_trans hs.2 htStar_lt)
        rcases exists_hasDerivAt_eq_slope φ _ hlt hcont hdiff with ⟨c, hc, hslope⟩
        have hec_lt : Real.exp c < 2 * u / (1 + u) := by rw [← hexp_tStar]; exact Real.exp_lt_exp.mpr hc.2
        have h2mc : 0 < 2 - Real.exp c := by
          have : Real.exp c < 2 := lt_trans hec_lt h2u_lt2; linarith
        have hpos : 0 < u - Real.exp c / (2 - Real.exp c) := by
          rw [sub_pos, div_lt_iff₀ h2mc]
          have := (lt_div_iff₀ (by linarith : 0 < 1 + u)).mp hec_lt
          linarith
        rw [hslope] at hpos
        have := (lt_div_iff₀ (by linarith : 0 < tStar - t)).mp hpos
        linarith
      · have hcont : ContinuousOn φ (Set.Icc tStar t) :=
          fun s hs => (hd_φ s (lt_of_le_of_lt hs.2 ht)).continuousAt.continuousWithinAt
        have hdiff : ∀ s ∈ Set.Ioo tStar t, HasDerivAt φ (u - Real.exp s / (2 - Real.exp s)) s :=
          fun s hs => hd_φ s (lt_trans hs.2 ht)
        rcases exists_hasDerivAt_eq_slope φ _ hgt hcont hdiff with ⟨c, hc, hslope⟩
        have hec_gt : 2 * u / (1 + u) < Real.exp c := by rw [← hexp_tStar]; exact Real.exp_lt_exp.mpr hc.1
        have h2mc : 0 < 2 - Real.exp c := by
          have : Real.exp c < 2 := by rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2)]; exact Real.exp_lt_exp.mpr (lt_trans hc.2 ht)
          linarith
        have hneg : u - Real.exp c / (2 - Real.exp c) < 0 := by
          rw [sub_neg, lt_div_iff₀ h2mc]
          have := (div_lt_iff₀ (by linarith : 0 < 1 + u)).mp hec_gt
          linarith
        rw [hslope] at hneg
        have := (div_lt_iff₀ (by linarith : 0 < t - tStar)).mp hneg
        linarith
    refine ⟨htStar_lt, heq_tStar, ?_, ?_⟩
    · intro t ht
      by_cases h : t = tStar
      · rw [h, heq_tStar]
      · exact le_of_lt (by simpa only [φ, heq_tStar] using hlt_strict ht h)
    · intro t ht heq
      by_contra hne
      have hlt := hlt_strict ht hne
      dsimp only [φ] at hlt; linarith
  · -- (6) SHIFT zero-rate: 1 / (4 N) ≤ phaseWallMass N N ≤ 1 / 2!
    intro N hN
    have hs := hsand N N hN hN
    have hN_ne : (N : ℝ) ≠ 0 := by positivity
    rw [div_self hN_ne, hI1, mul_zero, Real.exp_zero, mul_one, mul_one] at hs
    have h1 : (N : ℝ) / ((N + N : ℕ) : ℝ) ^ 2 = 1 / (4 * (N : ℝ)) := by
      push_cast; field_simp [hN_ne]; ring
    have h2 : (N : ℝ) / ((N + N : ℕ) : ℝ) = 1 / 2 := by
      push_cast; field_simp [hN_ne]; ring
    rw [h1, h2] at hs; exact hs
  · -- (7) Three-regime trichotomy & sharp 3-digit alphaCramerTrue bounds!
    refine ⟨by linarith [hL_lo], by linarith [hL_hi], halpha_lo, halpha_hi, by linarith [halpha_hi], ?_⟩
    intro v_min N hv hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    have hv_ge2 : (2 : ℝ) ≤ (v_min : ℝ) := by exact_mod_cast hv
    nlinarith [hL_hi]

/-!
## Section 2: `[KZ1B]` Exact All-`N ≥ 1` `E_{v_min}` Isometry & Lag-1 Permutation Reduction,
## Exact All-`N ≥ 2` `3`-Adic Jacobi–Gauss MUB Theorem (`|⟨ψ_ℓ, Π_{v_min} ψ_k⟩| = 3^{-(N-1)/2} 1_{3|(k+ℓ)}`),
## & Exact Fixed-Point / `2`-Cycle Structural Splitting
-/

/-- `T_4`-orbit coordinate `t4Pos N y : Fin (3 ^ N)` satisfying `(t4Map N)^[(t4Pos N y).val] 0 = y`. -/
noncomputable def t4Pos (N : ℕ) (y : ZMod (3 ^ N)) : Fin (3 ^ N) :=
  ((t4Map_orbit_bijective N).2 y).choose

/-- Orthonormal `T_4`-Fourier eigenbasis `ψ_k(y) = 3^{-N/2} e_N(k · t4Pos N y)` on `ZMod (3 ^ N)`. -/
noncomputable def t4Psi (N : ℕ) (k y : ZMod (3 ^ N)) : ℂ :=
  (Real.sqrt (3 ^ N : ℝ) : ℂ)⁻¹ * char3 N (k * ((t4Pos N y).val : ZMod (3 ^ N)))

/-- Matrix entry `⟨ψ_ℓ, Π_{v_min} ψ_k⟩ = ∑_y conj(ψ_ℓ(y)) * ψ_k(Π_{v_min}(y))` on `ZMod (3 ^ N)`. -/
noncomputable def t4MubEntry (v_min N : ℕ) (l k : ZMod (3 ^ N)) : ℂ :=
  ∑ y : ZMod (3 ^ N), starRingEnd ℂ (t4Psi N l y) * t4Psi N k (piMap v_min N y)

/-- Bijection `(t, b) ↦ (-1)^b * 4^t` from `Fin (3 ^ N) × Bool` onto `{x : ZMod (3^{N+1}) | x.val % 3 ≠ 0}`! -/
lemma four_pow_sign_bijective (N : ℕ) :
    let S := {x : ZMod (3 ^ (N + 1)) // x.val % 3 ≠ 0}
    Function.Bijective (fun p : Fin (3 ^ N) × Bool =>
      (⟨if p.2 then (4 : ZMod (3 ^ (N + 1))) ^ p.1.val else -((4 : ZMod (3 ^ (N + 1))) ^ p.1.val), by
        have h4m : ((4 : ZMod (3 ^ (N + 1))) ^ p.1.val).val % 3 = 1 := by
          have h1 : (4 : ZMod (3 ^ (N + 1))) ^ p.1.val = ((4 ^ p.1.val : ℕ) : ZMod (3 ^ (N + 1))) := by
            push_cast; rfl
          rw [h1, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (Nat.succ_ne_zero N)), Nat.pow_mod]
          simp
        split_ifs
        · omega
        · have hne0 : (4 : ZMod (3 ^ (N + 1))) ^ p.1.val ≠ 0 := by
            intro h0; rw [h0, ZMod.val_zero] at h4m; omega
          rw [ZMod.neg_val]; simp only [hne0, ↓reduceIte]
          have h3 : 3 ∣ 3 ^ (N + 1) := dvd_pow_self 3 (Nat.succ_ne_zero N)
          have hlt := ((4 : ZMod (3 ^ (N + 1))) ^ p.1.val).val_lt
          omega⟩ : S)) := by
  intro S
  have hcardS : Fintype.card S = 2 * 3 ^ N := by
    have h1 : Fintype.card S = (Finset.univ.filter (fun x : ZMod (3 ^ (N + 1)) => x.val % 3 ≠ 0)).card :=
      Fintype.card_subtype _
    rw [h1, card_zmod_not_dvd_three (N + 1) (by omega), Nat.add_sub_cancel]
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, hcardS]; ring⟩
  intro ⟨t₁, b₁⟩ ⟨t₂, b₂⟩ h
  have hval := congrArg Subtype.val h
  dsimp only at hval
  have hmod1 : ∀ t : Fin (3 ^ N), ((4 : ZMod (3 ^ (N + 1))) ^ t.val).val % 3 = 1 := by
    intro t
    have h1 : (4 : ZMod (3 ^ (N + 1))) ^ t.val = ((4 ^ t.val : ℕ) : ZMod (3 ^ (N + 1))) := by push_cast; rfl
    rw [h1, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (Nat.succ_ne_zero N)), Nat.pow_mod]; simp
  have hmod2 : ∀ t : Fin (3 ^ N), (-((4 : ZMod (3 ^ (N + 1))) ^ t.val)).val % 3 = 2 := by
    intro t
    have hm1 := hmod1 t
    have hne0 : (4 : ZMod (3 ^ (N + 1))) ^ t.val ≠ 0 := by intro h0; rw [h0, ZMod.val_zero] at hm1; omega
    rw [ZMod.neg_val]; simp only [hne0, ↓reduceIte]
    have h3 : 3 ∣ 3 ^ (N + 1) := dvd_pow_self 3 (Nat.succ_ne_zero N)
    have hlt := ((4 : ZMod (3 ^ (N + 1))) ^ t.val).val_lt
    omega
  have hb : b₁ = b₂ := by
    cases b₁ <;> cases b₂
    · rfl
    · simp only [Bool.false_eq_true, ↓reduceIte] at hval
      have := congrArg (fun z : ZMod (3 ^ (N + 1)) => z.val % 3) hval
      rw [hmod2 t₁, hmod1 t₂] at this; omega
    · simp only [Bool.false_eq_true, ↓reduceIte] at hval
      have := congrArg (fun z : ZMod (3 ^ (N + 1)) => z.val % 3) hval
      rw [hmod1 t₁, hmod2 t₂] at this; omega
    · rfl
  subst hb
  have h4eq : (4 : ZMod (3 ^ (N + 1))) ^ t₁.val = (4 : ZMod (3 ^ (N + 1))) ^ t₂.val := by
    cases b₁
    · simp only [Bool.false_eq_true, ↓reduceIte] at hval; exact neg_injective hval
    · simpa only [↓reduceIte] using hval
  have hinj4 : ∀ a b : Fin (3 ^ N), a.val ≤ b.val →
      (4 : ZMod (3 ^ (N + 1))) ^ a.val = (4 : ZMod (3 ^ (N + 1))) ^ b.val → a = b := by
    intro a b hab heq
    have h4u : IsUnit ((4 : ZMod (3 ^ (N + 1))) ^ a.val) :=
      (show IsUnit (4 : ZMod (3 ^ (N + 1))) by
        simpa using (ZMod.isUnit_iff_coprime 4 (3 ^ (N + 1))).mpr ((by decide : Nat.Coprime 4 3).pow_right (N + 1))).pow a.val
    have hdiff1 : (4 : ZMod (3 ^ (N + 1))) ^ (b.val - a.val) = 1 := by
      apply h4u.mul_left_cancel
      rw [← pow_add, Nat.add_sub_of_le hab, mul_one]; exact heq.symm
    have hge : 1 ≤ 4 ^ (b.val - a.val) := Nat.one_le_pow _ _ (by decide)
    have hd : 3 ^ (N + 1) ∣ 4 ^ (b.val - a.val) - 1 := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      rw [Nat.cast_sub hge, Nat.cast_pow, Nat.cast_ofNat, hdiff1, Nat.cast_one, sub_self]
    have hdN : 3 ^ N ∣ b.val - a.val := by
      simpa using (three_pow_dvd_four_pow_sub_one_iff (N + 1) (by omega) (b.val - a.val)).mp hd
    have hlt : b.val - a.val < 3 ^ N := by have := b.isLt; omega
    have hz : b.val - a.val = 0 := by
      by_contra hne; have := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hdN; omega
    exact Fin.ext (by omega)
  have ht : t₁ = t₂ := by
    rcases le_total t₁.val t₂.val with hle | hle
    · exact hinj4 t₁ t₂ hle h4eq
    · exact (hinj4 t₂ t₁ hle h4eq.symm).symm
  subst ht; rfl

/-- Even multiplicative `3`-adic Dirichlet character `χ_k` on `ZMod (3 ^ (N + 1))`
(`χ_k(± 4^t) = e_N(k t)` for `3 ∤ x`, `0` for `3 ∣ x`). -/
noncomputable def dirChar3 (N : ℕ) (k : ZMod (3 ^ N)) (x : ZMod (3 ^ (N + 1))) : ℂ :=
  if hx : x.val % 3 = 0 then 0
  else char3 N (k * ((((four_pow_sign_bijective N).2 ⟨x, hx⟩).choose.1.val : ℕ) : ZMod (3 ^ N)))

/-- Exact `3`-adic Gauss sum `G(χ_k) = ∑_{x ∈ ZMod(3^{N+1})} χ_k(x) e_{N+1}(x)`. -/
noncomputable def gaussSum3 (N : ℕ) (k : ZMod (3 ^ N)) : ℂ :=
  ∑ x : ZMod (3 ^ (N + 1)), dirChar3 N k x * char3 (N + 1) x

/-- Exact `3`-adic Jacobi sum `J(χ_{k₁}, χ_{k₂}) = ∑_{x ∈ ZMod(3^{N+1})} χ_{k₁}(x) χ_{k₂}(1 - x)`. -/
noncomputable def jacobiSum3 (N : ℕ) (k₁ k₂ : ZMod (3 ^ N)) : ℂ :=
  ∑ x : ZMod (3 ^ (N + 1)), dirChar3 N k₁ x * dirChar3 N k₂ (1 - x)

private lemma t4Pos_spec (N : ℕ) (y : ZMod (3 ^ N)) :
    (t4Map N)^[(t4Pos N y).val] 0 = y :=
  ((t4Map_orbit_bijective N).2 y).choose_spec

private lemma t4Pos_iter (N : ℕ) (t : Fin (3 ^ N)) :
    t4Pos N ((t4Map N)^[t.val] 0) = t :=
  (t4Map_orbit_bijective N).1 (t4Pos_spec N ((t4Map N)^[t.val] 0))

private lemma dirChar3_four_pow (N : ℕ) (k : ZMod (3 ^ N)) (t : ℕ) :
    dirChar3 N k ((4 : ZMod (3 ^ (N + 1))) ^ t) = char3 N (k * (t : ZMod (3 ^ N))) := by
  have h4mod : (4 : ZMod (3 ^ (N + 1))) ^ t = (4 : ZMod (3 ^ (N + 1))) ^ (t % 3 ^ N) := by
    have h4per : (4 : ZMod (3 ^ (N + 1))) ^ (3 ^ N) = 1 := by
      have hd := (four_pow_three_pow_sub_one_exact N).1
      have hge : 1 ≤ 4 ^ (3 ^ N) := Nat.one_le_pow _ _ (by decide)
      have h0 : ((4 ^ (3 ^ N) - 1 : ℕ) : ZMod (3 ^ (N + 1))) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
      rw [Nat.cast_sub hge, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at h0
      exact sub_eq_zero.mp h0
    conv_lhs => rw [(Nat.div_add_mod t (3 ^ N)).symm, pow_add, pow_mul, h4per, one_pow, one_mul]
  rw [h4mod]
  let t0 : Fin (3 ^ N) := ⟨t % 3 ^ N, Nat.mod_lt t (three_pow_pos N)⟩
  have ht0_eq : t % 3 ^ N = t0.val := rfl
  rw [ht0_eq]
  have hxne : ((4 : ZMod (3 ^ (N + 1))) ^ t0.val).val % 3 ≠ 0 := by
    have h1 : (4 : ZMod (3 ^ (N + 1))) ^ t0.val = ((4 ^ t0.val : ℕ) : ZMod (3 ^ (N + 1))) := by push_cast; rfl
    rw [h1, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (Nat.succ_ne_zero N)), Nat.pow_mod]; simp
  unfold dirChar3
  simp only [hxne, ↓reduceDIte]
  have huniq : ((four_pow_sign_bijective N).2 ⟨(4 : ZMod (3 ^ (N + 1))) ^ t0.val, hxne⟩).choose = (t0, true) := by
    apply (four_pow_sign_bijective N).1
    have hs := ((four_pow_sign_bijective N).2 ⟨(4 : ZMod (3 ^ (N + 1))) ^ t0.val, hxne⟩).choose_spec
    exact hs.trans (Subtype.ext (by simp))
  rw [huniq]
  have ht_cast : ((t0.val : ℕ) : ZMod (3 ^ N)) = (t : ZMod (3 ^ N)) := by
    dsimp only [t0]
    have hdiv := (Nat.div_add_mod t (3 ^ N)).symm
    conv_rhs => rw [hdiv, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]
  rw [ht_cast]

private lemma dirChar3_neg (N : ℕ) (k : ZMod (3 ^ N)) (x : ZMod (3 ^ (N + 1))) :
    dirChar3 N k (-x) = dirChar3 N k x := by
  by_cases hx : x.val % 3 = 0
  · have hnx : (-x).val % 3 = 0 := by
      by_cases hx0 : x = 0
      · subst hx0; simp
      · rw [ZMod.neg_val]; simp only [hx0, ↓reduceIte]
        have h3 : 3 ∣ 3 ^ (N + 1) := dvd_pow_self 3 (Nat.succ_ne_zero N)
        have hlt := x.val_lt; omega
    unfold dirChar3; simp [hx, hnx]
  · have hnx : (-x).val % 3 ≠ 0 := by
      have hx0 : x ≠ 0 := fun h0 => hx (by rw [h0, ZMod.val_zero])
      rw [ZMod.neg_val]; simp only [hx0, ↓reduceIte]
      have h3 : 3 ∣ 3 ^ (N + 1) := dvd_pow_self 3 (Nat.succ_ne_zero N)
      have hlt := x.val_lt; omega
    unfold dirChar3; simp only [hx, hnx, ↓reduceDIte]
    set p := ((four_pow_sign_bijective N).2 ⟨x, hx⟩).choose
    have hp : (if p.2 then (4 : ZMod (3 ^ (N + 1))) ^ p.1.val else -((4 : ZMod (3 ^ (N + 1))) ^ p.1.val)) = x :=
      congrArg Subtype.val ((four_pow_sign_bijective N).2 ⟨x, hx⟩).choose_spec
    have hnp : ((four_pow_sign_bijective N).2 ⟨-x, hnx⟩).choose = (p.1, !p.2) := by
      apply (four_pow_sign_bijective N).1
      refine (((four_pow_sign_bijective N).2 ⟨-x, hnx⟩).choose_spec).trans (Subtype.ext ?_)
      dsimp only
      cases hb : p.2 <;> simp only [hb, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hp ⊢
      · rw [← hp, neg_neg]
      · rw [← hp]
    rw [hnp]

private lemma dirChar3_mul (N : ℕ) (k : ZMod (3 ^ N)) (x y : ZMod (3 ^ (N + 1))) :
    dirChar3 N k (x * y) = dirChar3 N k x * dirChar3 N k y := by
  have hmul_mod3 : (x * y).val % 3 = (x.val * y.val) % 3 := by
    have h1 : x * y = ((x.val * y.val : ℕ) : ZMod (3 ^ (N + 1))) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val x, ← ZMod.natCast_zmod_val y]; rw [← Nat.cast_mul]
    rw [h1, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (Nat.succ_ne_zero N))]
  by_cases hx : x.val % 3 = 0
  · have hxy : (x * y).val % 3 = 0 := by rw [hmul_mod3, Nat.mul_mod, hx]; simp
    unfold dirChar3; simp [hx, hxy]
  · by_cases hy : y.val % 3 = 0
    · have hxy : (x * y).val % 3 = 0 := by rw [hmul_mod3, Nat.mul_mod, hy]; simp
      unfold dirChar3; simp [hy, hxy]
    · set px := ((four_pow_sign_bijective N).2 ⟨x, hx⟩).choose
      set py := ((four_pow_sign_bijective N).2 ⟨y, hy⟩).choose
      have hpx : (if px.2 then (4 : ZMod (3 ^ (N + 1))) ^ px.1.val else -((4 : ZMod (3 ^ (N + 1))) ^ px.1.val)) = x :=
        congrArg Subtype.val ((four_pow_sign_bijective N).2 ⟨x, hx⟩).choose_spec
      have hpy : (if py.2 then (4 : ZMod (3 ^ (N + 1))) ^ py.1.val else -((4 : ZMod (3 ^ (N + 1))) ^ py.1.val)) = y :=
        congrArg Subtype.val ((four_pow_sign_bijective N).2 ⟨y, hy⟩).choose_spec
      have hx_eval : dirChar3 N k x = char3 N (k * (px.1.val : ZMod (3 ^ N))) := by
        cases hb : px.2 <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at hpx
        · rw [← hpx, dirChar3_neg, dirChar3_four_pow]
        · rw [← hpx, dirChar3_four_pow]
      have hy_eval : dirChar3 N k y = char3 N (k * (py.1.val : ZMod (3 ^ N))) := by
        cases hb : py.2 <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at hpy
        · rw [← hpy, dirChar3_neg, dirChar3_four_pow]
        · rw [← hpy, dirChar3_four_pow]
      rw [hx_eval, hy_eval, ← char3_add, ← mul_add, ← Nat.cast_add]
      cases hbx : px.2 <;> cases hby : py.2 <;>
        simp only [hbx, hby, Bool.false_eq_true, ↓reduceIte] at hpx hpy
      · rw [← hpx, ← hpy, neg_mul_neg, ← pow_add, dirChar3_four_pow]
      · rw [← hpx, ← hpy, neg_mul, ← pow_add, dirChar3_neg, dirChar3_four_pow]
      · rw [← hpx, ← hpy, mul_neg, ← pow_add, dirChar3_neg, dirChar3_four_pow]
      · rw [← hpx, ← hpy, ← pow_add, dirChar3_four_pow]

private lemma dirChar3_add_k (N : ℕ) (k₁ k₂ : ZMod (3 ^ N)) (x : ZMod (3 ^ (N + 1))) :
    dirChar3 N (k₁ + k₂) x = dirChar3 N k₁ x * dirChar3 N k₂ x := by
  unfold dirChar3
  split_ifs with hx
  · simp
  · rw [add_mul, char3_add]

private lemma dirChar3_star (N : ℕ) (k : ZMod (3 ^ N)) (x : ZMod (3 ^ (N + 1))) :
    starRingEnd ℂ (dirChar3 N k x) = dirChar3 N (-k) x := by
  unfold dirChar3
  split_ifs with hx
  · simp
  · rw [char3_star, neg_mul]

private lemma norm_dirChar3 (N : ℕ) (k : ZMod (3 ^ N)) (x : ZMod (3 ^ (N + 1))) :
    ‖dirChar3 N k x‖ = if x.val % 3 = 0 then 0 else 1 := by
  unfold dirChar3
  split_ifs with hx
  · simp
  · exact norm_char3 N _

/-- Exact `E_{v_min}` branch-embedding helper for Section 2 & Section 3. -/
private noncomputable def branchEmb (v_min N : ℕ) (b : Fin 2) (x : ZMod (3 ^ N)) : ZMod (3 ^ (N + 1)) :=
  inv2Z (N + 1) ^ (v_min + b.val) * ((3 * x.val + 1 : ℕ) : ZMod (3 ^ (N + 1)))

private lemma branchEmb_val_lt (N : ℕ) (x : ZMod (3 ^ N)) : 3 * x.val + 1 < 3 ^ (N + 1) := by
  have := x.val_lt; rw [pow_succ']; omega

private lemma two_pow_mul_branchEmb (v_min N : ℕ) (b : Fin 2) (x : ZMod (3 ^ N)) :
    (2 : ZMod (3 ^ (N + 1))) ^ (v_min + b.val) * branchEmb v_min N b x =
      ((3 * x.val + 1 : ℕ) : ZMod (3 ^ (N + 1))) := by
  unfold branchEmb
  rw [← mul_assoc, ← mul_pow, two_mul_inv2Z, one_pow, one_mul]

private lemma val_mod_three_eq_mul_mod_three (N m : ℕ) (y : ZMod (3 ^ (N + 1))) :
    ((2 : ZMod (3 ^ (N + 1))) ^ m * y).val % 3 = (2 ^ m * y.val) % 3 := by
  have h : (2 : ZMod (3 ^ (N + 1))) ^ m * y = ((2 ^ m * y.val : ℕ) : ZMod (3 ^ (N + 1))) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val y]
    push_cast; rfl
  rw [h, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (Nat.succ_ne_zero N))]

private lemma branchEmb_mod3_zero (v_min N : ℕ) (x : ZMod (3 ^ N)) :
    (2 ^ v_min * (branchEmb v_min N 0 x).val) % 3 = 1 ∧ (branchEmb v_min N 0 x).val % 3 ≠ 0 := by
  set y := branchEmb v_min N 0 x
  have hmul : (2 : ZMod (3 ^ (N + 1))) ^ v_min * y = ((3 * x.val + 1 : ℕ) : ZMod (3 ^ (N + 1))) := by
    simpa using two_pow_mul_branchEmb v_min N 0 x
  have hval : ((2 : ZMod (3 ^ (N + 1))) ^ v_min * y).val = 3 * x.val + 1 := by
    rw [hmul, ZMod.val_natCast, Nat.mod_eq_of_lt (branchEmb_val_lt N x)]
  have hm1 : (2 ^ v_min * y.val) % 3 = 1 := by
    rw [← val_mod_three_eq_mul_mod_three N v_min y, hval]; omega
  refine ⟨hm1, ?_⟩
  intro h0; have : (2 ^ v_min * y.val) % 3 = 0 := by rw [Nat.mul_mod, h0]; simp
  omega

private lemma branchEmb_mod3_one (v_min N : ℕ) (x : ZMod (3 ^ N)) :
    (2 ^ v_min * (branchEmb v_min N 1 x).val) % 3 = 2 ∧ (branchEmb v_min N 1 x).val % 3 ≠ 0 := by
  set y := branchEmb v_min N 1 x
  have hmul : (2 : ZMod (3 ^ (N + 1))) ^ (v_min + 1) * y = ((3 * x.val + 1 : ℕ) : ZMod (3 ^ (N + 1))) := by
    simpa using two_pow_mul_branchEmb v_min N 1 x
  have hval : ((2 : ZMod (3 ^ (N + 1))) ^ (v_min + 1) * y).val = 3 * x.val + 1 := by
    rw [hmul, ZMod.val_natCast, Nat.mod_eq_of_lt (branchEmb_val_lt N x)]
  have hm1 : (2 ^ (v_min + 1) * y.val) % 3 = 1 := by
    rw [← val_mod_three_eq_mul_mod_three N (v_min + 1) y, hval]; omega
  have hm2 : (2 ^ v_min * y.val) % 3 = 2 := by
    have : (2 ^ (v_min + 1) * y.val) % 3 = (2 * ((2 ^ v_min * y.val) % 3)) % 3 := by
      rw [pow_succ', mul_assoc, Nat.mul_mod]
    omega
  refine ⟨hm2, ?_⟩
  intro h0; have : (2 ^ v_min * y.val) % 3 = 0 := by rw [Nat.mul_mod, h0]; simp
  omega

private lemma liftER_branchEmb_zero (v_min N : ℕ) (f : ZMod (3 ^ N) → ℝ) (x : ZMod (3 ^ N)) :
    liftER v_min N f (branchEmb v_min N 0 x) = (3 / 2 : ℝ) * f x := by
  set y := branchEmb v_min N 0 x
  rcases branchEmb_mod3_zero v_min N x with ⟨hm1, hne0⟩
  change (2 ^ v_min * y.val) % 3 = 1 at hm1
  change y.val % 3 ≠ 0 at hne0
  have hmul : (2 : ZMod (3 ^ (N + 1))) ^ v_min * y = ((3 * x.val + 1 : ℕ) : ZMod (3 ^ (N + 1))) := by
    simpa using two_pow_mul_branchEmb v_min N 0 x
  have hsub : ((2 : ZMod (3 ^ (N + 1))) ^ v_min * y - 1).val = 3 * x.val := by
    rw [hmul, show ((3 * x.val + 1 : ℕ) : ZMod (3 ^ (N + 1))) - 1 = ((3 * x.val : ℕ) : ZMod (3 ^ (N + 1))) by
      push_cast; ring, ZMod.val_natCast, Nat.mod_eq_of_lt (by have := branchEmb_val_lt N x; omega)]
  unfold liftER; simp only [hne0, hm1, ↓reduceIte]
  rw [hsub, Nat.mul_div_right _ (by decide), ZMod.natCast_zmod_val]

private lemma liftER_branchEmb_one (v_min N : ℕ) (f : ZMod (3 ^ N) → ℝ) (x : ZMod (3 ^ N)) :
    liftER v_min N f (branchEmb v_min N 1 x) = (3 / 4 : ℝ) * f x := by
  set y := branchEmb v_min N 1 x
  rcases branchEmb_mod3_one v_min N x with ⟨hm2, hne0⟩
  change (2 ^ v_min * y.val) % 3 = 2 at hm2
  change y.val % 3 ≠ 0 at hne0
  have hmul : (2 : ZMod (3 ^ (N + 1))) ^ (v_min + 1) * y = ((3 * x.val + 1 : ℕ) : ZMod (3 ^ (N + 1))) := by
    simpa using two_pow_mul_branchEmb v_min N 1 x
  have hsub : ((2 : ZMod (3 ^ (N + 1))) ^ (v_min + 1) * y - 1).val = 3 * x.val := by
    rw [hmul, show ((3 * x.val + 1 : ℕ) : ZMod (3 ^ (N + 1))) - 1 = ((3 * x.val : ℕ) : ZMod (3 ^ (N + 1))) by
      push_cast; ring, ZMod.val_natCast, Nat.mod_eq_of_lt (by have := branchEmb_val_lt N x; omega)]
  unfold liftER
  have hne1 : (2 ^ v_min * y.val) % 3 ≠ 1 := by omega
  simp only [hne0, hne1, ↓reduceIte]
  rw [hsub, Nat.mul_div_right _ (by decide), ZMod.natCast_zmod_val]

private lemma sum_branch_decomp {α : Type*} [AddCommMonoid α] (v_min N : ℕ)
    (g : ZMod (3 ^ (N + 1)) → α) (hg0 : ∀ y : ZMod (3 ^ (N + 1)), y.val % 3 = 0 → g y = 0) :
    ∑ y : ZMod (3 ^ (N + 1)), g y =
      (∑ x : ZMod (3 ^ N), g (branchEmb v_min N 0 x)) +
      (∑ x : ZMod (3 ^ N), g (branchEmb v_min N 1 x)) := by
  let S := Finset.univ.filter (fun y : ZMod (3 ^ (N + 1)) => y.val % 3 ≠ 0)
  have hS : ∑ y : ZMod (3 ^ (N + 1)), g y = ∑ y ∈ S, g y := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun y : ZMod (3 ^ (N + 1)) => y.val % 3 ≠ 0)]
    have hz : ∑ y ∈ Finset.univ.filter (fun y : ZMod (3 ^ (N + 1)) => ¬ y.val % 3 ≠ 0), g y = 0 := by
      apply Finset.sum_eq_zero; intro y hy
      exact hg0 y (by simpa using (Finset.mem_filter.mp hy).2)
    rw [hz, add_zero]
  rw [hS]
  have hbij : ∑ y ∈ S, g y = ∑ p : Fin 2 × ZMod (3 ^ N), g (branchEmb v_min N p.1 p.2) := by
    refine (Finset.sum_bij (fun (p : Fin 2 × ZMod (3 ^ N)) _ => branchEmb v_min N p.1 p.2) ?_ ?_ ?_ (fun _ _ => rfl)).symm
    · intro ⟨b, x⟩ _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      fin_cases b
      · exact (branchEmb_mod3_zero v_min N x).2
      · exact (branchEmb_mod3_one v_min N x).2
    · intro ⟨b₁, x₁⟩ _ ⟨b₂, x₂⟩ _ heq
      dsimp only at heq
      have hb : b₁ = b₂ := by
        fin_cases b₁ <;> fin_cases b₂
        · rfl
        · change branchEmb v_min N 0 x₁ = branchEmb v_min N 1 x₂ at heq
          have h1 := (branchEmb_mod3_zero v_min N x₁).1
          have h2 := (branchEmb_mod3_one v_min N x₂).1
          rw [heq] at h1; omega
        · change branchEmb v_min N 1 x₁ = branchEmb v_min N 0 x₂ at heq
          have h1 := (branchEmb_mod3_one v_min N x₁).1
          have h2 := (branchEmb_mod3_zero v_min N x₂).1
          rw [heq] at h1; omega
        · rfl
      subst hb
      have hmul := congrArg (fun y => (2 : ZMod (3 ^ (N + 1))) ^ (v_min + b₁.val) * y) heq
      rw [two_pow_mul_branchEmb, two_pow_mul_branchEmb] at hmul
      have hval := congrArg ZMod.val hmul
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (branchEmb_val_lt N x₁),
        Nat.mod_eq_of_lt (branchEmb_val_lt N x₂)] at hval
      change 3 * x₁.val + 1 = 3 * x₂.val + 1 at hval
      exact Prod.ext rfl (ZMod.val_injective (3 ^ N) (show x₁.val = x₂.val by omega))
    · intro y hy
      have hy_ne0 : y.val % 3 ≠ 0 := (Finset.mem_filter.mp hy).2
      have h2m : (2 ^ v_min * y.val) % 3 = 1 ∨ (2 ^ v_min * y.val) % 3 = 2 := by
        have h2 : 2 ^ v_min % 3 = 1 ∨ 2 ^ v_min % 3 = 2 := by
          have hnd : ¬ (3 ∣ 2 ^ v_min) := fun h => by
            have := Nat.prime_three.dvd_of_dvd_pow h; omega
          have hne0 : 2 ^ v_min % 3 ≠ 0 := fun h => hnd (Nat.dvd_of_mod_eq_zero h)
          omega
        rw [Nat.mul_mod]; rcases h2 with h | h <;> rw [h] <;> omega
      rcases h2m with hm1 | hm2
      · set z := (2 : ZMod (3 ^ (N + 1))) ^ v_min * y
        have hz1 : z.val % 3 = 1 := by rw [val_mod_three_eq_mul_mod_three N v_min y]; exact hm1
        let x : ZMod (3 ^ N) := ((z.val / 3 : ℕ) : ZMod (3 ^ N))
        have hx_val : x.val = z.val / 3 := by
          dsimp only [x]
          have hlt : z.val < 3 * 3 ^ N := by simpa only [pow_succ'] using z.val_lt
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
        refine ⟨(0, x), Finset.mem_univ _, ?_⟩
        unfold branchEmb; simp only [Fin.val_zero, add_zero, hx_val]
        have hz_eq : ((3 * (z.val / 3) + 1 : ℕ) : ZMod (3 ^ (N + 1))) = z := by
          have : 3 * (z.val / 3) + 1 = z.val := by omega
          rw [this, ZMod.natCast_zmod_val]
        rw [hz_eq]; dsimp only [z]
        rw [← mul_assoc, ← mul_pow, inv2Z_mul_two, one_pow, one_mul]
      · set z := (2 : ZMod (3 ^ (N + 1))) ^ (v_min + 1) * y
        have hz1 : z.val % 3 = 1 := by
          rw [val_mod_three_eq_mul_mod_three N (v_min + 1) y, pow_succ', mul_assoc, Nat.mul_mod, hm2]
        let x : ZMod (3 ^ N) := ((z.val / 3 : ℕ) : ZMod (3 ^ N))
        have hx_val : x.val = z.val / 3 := by
          dsimp only [x]
          have hlt : z.val < 3 * 3 ^ N := by simpa only [pow_succ'] using z.val_lt
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
        refine ⟨(1, x), Finset.mem_univ _, ?_⟩
        unfold branchEmb; simp only [Fin.val_one, hx_val]
        have hz_eq : ((3 * (z.val / 3) + 1 : ℕ) : ZMod (3 ^ (N + 1))) = z := by
          have : 3 * (z.val / 3) + 1 = z.val := by omega
          rw [this, ZMod.natCast_zmod_val]
        rw [hz_eq]; dsimp only [z]
        rw [← mul_assoc, ← mul_pow, inv2Z_mul_two, one_pow, one_mul]
  rw [hbij, Fintype.sum_prod_type, Fin.sum_univ_two]

private lemma liftER_isometry (v_min N : ℕ) (v : ZMod (3 ^ N) → ℝ) :
    ∑ y : ZMod (3 ^ (N + 1)), (liftER v_min N v y) ^ 2 =
      (45 / 16 : ℝ) * ∑ x : ZMod (3 ^ N), (v x) ^ 2 := by
  rw [sum_branch_decomp v_min N (fun y => (liftER v_min N v y) ^ 2)
    (fun y h0 => by unfold liftER; simp [h0])]
  simp_rw [liftER_branchEmb_zero, liftER_branchEmb_one, mul_pow, ← Finset.mul_sum]
  ring

/-- Exact all-`N ≥ 1` lag-1 `E_{v_min}` affine-permutation reduction (`v_min ∈ {0, 1, 2}`):
`∑ y, (E_{v_min} v)(y) * (E_{v_min} v)(4 y + 1) = (9 / 8) * ∑ x, v(x) * v(Π_{v_min}(x))`! -/
private lemma liftER_lag1_eq_piMap (v_min N : ℕ) (hv : v_min ≤ 2) (v : ZMod (3 ^ N) → ℝ) :
    ∑ y : ZMod (3 ^ (N + 1)), liftER v_min N v y * liftER v_min N v (t4Map (N + 1) y) =
      (9 / 8 : ℝ) * ∑ x : ZMod (3 ^ N), v x * v (piMap v_min N x) := by
  -- Note: (4 y + 1) % 3 = (y + 1) % 3, so y % 3 ≠ 0 ∧ (4 y + 1) % 3 ≠ 0 ↔ y % 3 = 1!
  -- On branch b = 0 vs b = 1:
  --   v_min = 0 (2^0 = 1 mod 3): branch 0 has y % 3 = 1, branch 1 has y % 3 = 2 (so 4 y + 1 ≡ 0 mod 3!).
  --   v_min = 1 (2^1 = 2 mod 3): branch 0 has y % 3 = 2 (4 y + 1 ≡ 0), branch 1 has y % 3 = 1!
  --   v_min = 2 (2^2 = 1 mod 3): branch 0 has y % 3 = 1, branch 1 has y % 3 = 2 (4 y + 1 ≡ 0)!
  have ht4_mod3 : ∀ y : ZMod (3 ^ (N + 1)), (t4Map (N + 1) y).val % 3 = (y.val + 1) % 3 := by
    intro y; unfold t4Map
    have h1 : (4 : ZMod (3 ^ (N + 1))) * y + 1 = ((4 * y.val + 1 : ℕ) : ZMod (3 ^ (N + 1))) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val y]
      push_cast; rfl
    rw [h1, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (Nat.succ_ne_zero N))]; omega
  rw [sum_branch_decomp v_min N (fun y => liftER v_min N v y * liftER v_min N v (t4Map (N + 1) y))
    (fun y h0 => by unfold liftER; simp [h0])]
  have hpi_branch : ∀ (x : ZMod (3 ^ N)),
      (v_min = 0 → t4Map (N + 1) (branchEmb 0 N 0 x) = branchEmb 0 N 1 (piMap 0 N x) ∧
        (t4Map (N + 1) (branchEmb 0 N 1 x)).val % 3 = 0) ∧
      (v_min = 1 → t4Map (N + 1) (branchEmb 1 N 1 x) = branchEmb 1 N 0 (piMap 1 N x) ∧
        (t4Map (N + 1) (branchEmb 1 N 0 x)).val % 3 = 0) ∧
      (v_min = 2 → t4Map (N + 1) (branchEmb 2 N 0 x) = branchEmb 2 N 1 (piMap 2 N x) ∧
        (t4Map (N + 1) (branchEmb 2 N 1 x)).val % 3 = 0) := by
    intro x
    have hpi_cast : ∀ (A B : ℕ),
        ((3 * ((((A : ZMod (3 ^ N)) * x + (B : ZMod (3 ^ N))).val) : ℕ) + 1 : ℕ) : ZMod (3 ^ (N + 1))) =
          ((A * (3 * x.val + 1) + (3 * B + 1 - A) : ℕ) : ZMod (3 ^ (N + 1))) →
        True := fun _ _ _ => trivial
    have h3mod : ∀ (a : ZMod (3 ^ N)) (n : ℕ), (n : ZMod (3 ^ N)) = a →
        ((3 * a.val : ℕ) : ZMod (3 ^ (N + 1))) = ((3 * n : ℕ) : ZMod (3 ^ (N + 1))) := by
      intro a n hn
      have hmod : n % 3 ^ N = a.val := by rw [← ZMod.val_natCast, hn]
      have hnat : 3 * n = 3 * a.val + 3 ^ (N + 1) * (n / 3 ^ N) := by
        have hdiv := (Nat.div_add_mod n (3 ^ N)).symm
        rw [hmod] at hdiv
        rw [pow_succ', mul_assoc]; omega
      rw [hnat, Nat.cast_add, Nat.cast_mul (3 ^ (N + 1)), ZMod.natCast_self, zero_mul, add_zero]
    refine ⟨?_, ?_, ?_⟩
    · rintro rfl
      constructor
      · -- 4 * (3 x + 1) + 1 = 12 x + 5; multiply both sides by 2: 2 * (12 x + 5) = 24 x + 10 = 3 * (8 x + 3) + 1!
        have h2u : IsUnit (2 : ZMod (3 ^ (N + 1))) := isUnit_two_zmod (N + 1)
        apply h2u.mul_left_cancel
        have hR := two_pow_mul_branchEmb 0 N 1 (piMap 0 N x)
        simp only [zero_add, Fin.val_one, pow_one] at hR
        rw [hR]
        have hL0 := two_pow_mul_branchEmb 0 N 0 x
        simp only [zero_add, Fin.val_zero, pow_zero, one_mul] at hL0
        unfold t4Map; rw [hL0]
        have h3 := h3mod (piMap 0 N x) (8 * x.val + 3) (by unfold piMap; simp)
        push_cast at h3 ⊢
        linear_combination -h3
      · rw [ht4_mod3]
        have hm := (branchEmb_mod3_one 0 N x).1; simp only [pow_zero, one_mul] at hm; omega
    · rintro rfl
      constructor
      · -- multiply both sides by 2: 2 * (4 * (2^{-2} * (3 x + 1)) + 1) = 2 * (3 x + 1) + 2 = 6 x + 4 = 3 * (2 x + 1) + 1!
        have h2u : IsUnit (2 : ZMod (3 ^ (N + 1))) := isUnit_two_zmod (N + 1)
        apply h2u.mul_left_cancel
        have hR := two_pow_mul_branchEmb 1 N 0 (piMap 1 N x)
        simp only [Fin.val_zero, add_zero, pow_one] at hR
        rw [hR]
        have hL1 := two_pow_mul_branchEmb 1 N 1 x
        simp only [Fin.val_one] at hL1
        have hL2 : (4 : ZMod (3 ^ (N + 1))) * branchEmb 1 N 1 x = ((3 * x.val + 1 : ℕ) : ZMod (3 ^ (N + 1))) := by
          simpa [show (2 : ZMod (3 ^ (N + 1))) ^ (1 + 1) = 4 by norm_num] using hL1
        unfold t4Map; rw [hL2]
        have h3 := h3mod (piMap 1 N x) (2 * x.val + 1) (by unfold piMap; simp)
        push_cast at h3 ⊢
        linear_combination -h3
      · rw [ht4_mod3]
        have hm := (branchEmb_mod3_zero 1 N x).1; simp only [pow_one] at hm; omega
    · rintro rfl
      constructor
      · -- multiply both sides by 8 (= 2^3): 8 * (4 * (2^{-2} (3 x + 1)) + 1) = 8 * (3 x + 1) + 8 = 24 x + 16 = 3 * (8 x + 5) + 1!
        have h8u : IsUnit ((2 : ZMod (3 ^ (N + 1))) ^ 3) := (isUnit_two_zmod (N + 1)).pow 3
        apply h8u.mul_left_cancel
        have hR := two_pow_mul_branchEmb 2 N 1 (piMap 2 N x)
        simp only [Fin.val_one] at hR
        rw [hR]
        have hL0 := two_pow_mul_branchEmb 2 N 0 x
        simp only [Fin.val_zero, add_zero] at hL0
        have hL4 : (4 : ZMod (3 ^ (N + 1))) * branchEmb 2 N 0 x = ((3 * x.val + 1 : ℕ) : ZMod (3 ^ (N + 1))) := by
          simpa [show (2 : ZMod (3 ^ (N + 1))) ^ 2 = 4 by norm_num] using hL0
        unfold t4Map; rw [hL4]
        have h3 := h3mod (piMap 2 N x) (8 * x.val + 5) (by unfold piMap; simp)
        push_cast at h3 ⊢
        linear_combination -h3
      · rw [ht4_mod3]
        have hm := (branchEmb_mod3_one 2 N x).1; simp only [show 2 ^ 2 = 4 by decide] at hm; omega
  have hv_cases : v_min = 0 ∨ v_min = 1 ∨ v_min = 2 := by omega
  rcases hv_cases with rfl | rfl | rfl
  · have hterm0 : ∀ x : ZMod (3 ^ N),
        liftER 0 N v (branchEmb 0 N 0 x) * liftER 0 N v (t4Map (N + 1) (branchEmb 0 N 0 x)) =
          (9 / 8 : ℝ) * (v x * v (piMap 0 N x)) := by
      intro x
      rw [(hpi_branch x).1 rfl |>.1, liftER_branchEmb_zero, liftER_branchEmb_one]; ring
    have hterm1 : ∀ x : ZMod (3 ^ N),
        liftER 0 N v (branchEmb 0 N 1 x) * liftER 0 N v (t4Map (N + 1) (branchEmb 0 N 1 x)) = 0 := by
      intro x
      have h0 := ((hpi_branch x).1 rfl).2
      unfold liftER; simp [h0]
    simp_rw [hterm0, hterm1, Finset.sum_const_zero, add_zero, ← Finset.mul_sum]
  · have hterm0 : ∀ x : ZMod (3 ^ N),
        liftER 1 N v (branchEmb 1 N 0 x) * liftER 1 N v (t4Map (N + 1) (branchEmb 1 N 0 x)) = 0 := by
      intro x
      have h0 := ((hpi_branch x).2.1 rfl).2
      unfold liftER; simp [h0]
    have hterm1 : ∀ x : ZMod (3 ^ N),
        liftER 1 N v (branchEmb 1 N 1 x) * liftER 1 N v (t4Map (N + 1) (branchEmb 1 N 1 x)) =
          (9 / 8 : ℝ) * (v x * v (piMap 1 N x)) := by
      intro x
      rw [((hpi_branch x).2.1 rfl).1, liftER_branchEmb_one, liftER_branchEmb_zero]; ring
    simp_rw [hterm0, hterm1, Finset.sum_const_zero, zero_add, ← Finset.mul_sum]
  · have hterm0 : ∀ x : ZMod (3 ^ N),
        liftER 2 N v (branchEmb 2 N 0 x) * liftER 2 N v (t4Map (N + 1) (branchEmb 2 N 0 x)) =
          (9 / 8 : ℝ) * (v x * v (piMap 2 N x)) := by
      intro x
      rw [((hpi_branch x).2.2 rfl).1, liftER_branchEmb_zero, liftER_branchEmb_one]; ring
    have hterm1 : ∀ x : ZMod (3 ^ N),
        liftER 2 N v (branchEmb 2 N 1 x) * liftER 2 N v (t4Map (N + 1) (branchEmb 2 N 1 x)) = 0 := by
      intro x
      have h0 := ((hpi_branch x).2.2 rfl).2
      unfold liftER; simp [h0]
    simp_rw [hterm0, hterm1, Finset.sum_const_zero, add_zero, ← Finset.mul_sum]

/-- Helper: `4^{3^{N - 1}}` invariance lemma for Gauss & Jacobi sums (`N ≥ 1`). -/
private lemma four_pow_step_mul_div3 (N : ℕ) (hN : 1 ≤ N) (a : ZMod (3 ^ (N + 1))) (ha : a.val % 3 = 0) :
    (4 : ZMod (3 ^ (N + 1))) ^ (3 ^ (N - 1)) * a = a := by
  have hd : 3 ^ N ∣ 4 ^ (3 ^ (N - 1)) - 1 := by
    have := (four_pow_three_pow_sub_one_exact (N - 1)).1
    rwa [Nat.sub_add_cancel hN] at this
  have hge : 1 ≤ 4 ^ (3 ^ (N - 1)) := Nat.one_le_pow _ _ (by decide)
  have hd_prod : 3 ^ (N + 1) ∣ (4 ^ (3 ^ (N - 1)) - 1) * a.val := by
    rcases hd with ⟨u, hu⟩
    rcases Nat.dvd_of_mod_eq_zero ha with ⟨b, hb⟩
    refine ⟨u * b, ?_⟩
    rw [hu, hb, pow_succ']; ring
  have h0 : (((4 ^ (3 ^ (N - 1)) - 1) * a.val : ℕ) : ZMod (3 ^ (N + 1))) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr hd_prod
  rw [Nat.cast_mul, Nat.cast_sub hge, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, ZMod.natCast_zmod_val] at h0
  linear_combination h0

private lemma char3_mul_three_pow_ne_one (N : ℕ) (hN : 1 ≤ N) (k : ZMod (3 ^ N)) (hk : k.val % 3 ≠ 0) :
    char3 N (k * ((3 ^ (N - 1) : ℕ) : ZMod (3 ^ N))) ≠ 1 := by
  intro h1
  have hz := (char3_eq_one_iff N _).mp h1
  have hmul : k * ((3 ^ (N - 1) : ℕ) : ZMod (3 ^ N)) = ((k.val * 3 ^ (N - 1) : ℕ) : ZMod (3 ^ N)) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val k]; rw [← Nat.cast_mul]
  rw [hmul, ZMod.natCast_eq_zero_iff] at hz
  have hpow : 3 ^ N = 3 * 3 ^ (N - 1) := by conv_lhs => rw [show N = (N - 1) + 1 by omega, pow_succ']
  have hz' : 3 * 3 ^ (N - 1) ∣ k.val * 3 ^ (N - 1) := by simpa only [hpow] using hz
  have h3 : 3 ∣ k.val := (Nat.mul_dvd_mul_iff_right (three_pow_pos (N - 1))).mp hz'
  omega

/-- Exact all-`N ≥ 1` Gauss sum evaluation: `G(χ_k) = 0` for `3 ∣ k`, and `‖G(χ_k)‖^2 = 3^{N + 1}` for `3 ∤ k`! -/
private lemma gaussSum3_norm_sq (N : ℕ) (hN : 1 ≤ N) (k : ZMod (3 ^ N)) :
    (k.val % 3 = 0 → gaussSum3 N k = 0) ∧
    (k.val % 3 ≠ 0 → ‖gaussSum3 N k‖ ^ 2 = (3 ^ (N + 1) : ℝ)) := by
  let g4 : ZMod (3 ^ (N + 1)) := (4 : ZMod (3 ^ (N + 1))) ^ (3 ^ (N - 1))
  have hg4_u : IsUnit g4 :=
    (show IsUnit (4 : ZMod (3 ^ (N + 1))) by
      simpa using (ZMod.isUnit_iff_coprime 4 (3 ^ (N + 1))).mpr ((by decide : Nat.Coprime 4 3).pow_right (N + 1))).pow _
  -- Generalized Gauss sum G(k, a) := ∑ x, χ_k(x) e_{N+1}(a x)!
  let Ga : ZMod (3 ^ (N + 1)) → ℂ := fun a => ∑ x : ZMod (3 ^ (N + 1)), dirChar3 N k x * char3 (N + 1) (a * x)
  have hGa1 : Ga 1 = gaussSum3 N k := by
    dsimp only [Ga, gaussSum3]; apply Finset.sum_congr rfl; intro x _; rw [one_mul]
  constructor
  · intro hk0
    -- When 3 ∣ k, χ_k(x + 3^N) = χ_k(x) for every x (since 3^N | (x + 3^N - x) ⇒ (x + 3^N) = x * g4^j)!
    have hshift_chi : ∀ x : ZMod (3 ^ (N + 1)), dirChar3 N k (x + ((3 ^ N : ℕ) : ZMod (3 ^ (N + 1)))) = dirChar3 N k x := by
      intro x
      have hx_mod3 : (x + ((3 ^ N : ℕ) : ZMod (3 ^ (N + 1)))).val % 3 = x.val % 3 := by
        have h1 : x + ((3 ^ N : ℕ) : ZMod (3 ^ (N + 1))) = ((x.val + 3 ^ N : ℕ) : ZMod (3 ^ (N + 1))) := by
          push_cast; rw [ZMod.natCast_zmod_val]
        rw [h1, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (Nat.succ_ne_zero N))]
        have h3 : 3 ∣ 3 ^ N := dvd_pow_self 3 (by omega)
        omega
      by_cases hx : x.val % 3 = 0
      · have hx' : (x + ((3 ^ N : ℕ) : ZMod (3 ^ (N + 1)))).val % 3 = 0 := by omega
        unfold dirChar3; simp only [hx, hx', ↓reduceDIte]
      · -- Since 3 ∤ x, x is a unit mod 3^{N+1}; write x + 3^N = x * u with u ≡ 1 mod 3^N ⇒ u = 4^{j * 3^{N-1}}!
        have hxu : IsUnit x := by
          have hcop : Nat.Coprime x.val (3 ^ (N + 1)) :=
            (Nat.coprime_comm.mp (Nat.prime_three.coprime_iff_not_dvd.mpr
              (fun h => hx (Nat.mod_eq_zero_of_dvd h)))).pow_right (N + 1)
          simpa [ZMod.natCast_zmod_val] using (ZMod.isUnit_iff_coprime x.val (3 ^ (N + 1))).mpr hcop
        set u := hxu.unit.inv * (x + ((3 ^ N : ℕ) : ZMod (3 ^ (N + 1))))
        have hux : x + ((3 ^ N : ℕ) : ZMod (3 ^ (N + 1))) = x * u := by
          dsimp only [u]; rw [← mul_assoc, show x * hxu.unit.inv = 1 by
            have h := hxu.unit.val_inv; rwa [hxu.unit_spec] at h, one_mul]
        have hu1 : u - 1 = hxu.unit.inv * ((3 ^ N : ℕ) : ZMod (3 ^ (N + 1))) := by
          dsimp only [u]; rw [mul_add, show hxu.unit.inv * x = 1 by
            have h := hxu.unit.inv_val; rwa [hxu.unit_spec] at h]; ring
        have hu_mod3 : u.val % 3 = 1 := by
          have h3N : ((3 ^ N : ℕ) : ZMod (3 ^ (N + 1))).val % 3 = 0 := by
            rw [ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (Nat.succ_ne_zero N))]
            exact Nat.mod_eq_zero_of_dvd (dvd_pow_self 3 (by omega))
          have hmul : (hxu.unit.inv * ((3 ^ N : ℕ) : ZMod (3 ^ (N + 1)))).val % 3 = 0 := by
            have h1 : hxu.unit.inv * ((3 ^ N : ℕ) : ZMod (3 ^ (N + 1))) =
                ((hxu.unit.inv.val * 3 ^ N : ℕ) : ZMod (3 ^ (N + 1))) := by
              conv_lhs => rw [← ZMod.natCast_zmod_val hxu.unit.inv]
              push_cast; rfl
            rw [h1, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (Nat.succ_ne_zero N))]
            exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega)) _)
          have hu_eq : u = 1 + hxu.unit.inv * ((3 ^ N : ℕ) : ZMod (3 ^ (N + 1))) := by linear_combination hu1
          have hu_nat : u = ((1 + (hxu.unit.inv * ((3 ^ N : ℕ) : ZMod (3 ^ (N + 1)))).val : ℕ) : ZMod (3 ^ (N + 1))) := by
            conv_lhs => rw [hu_eq, ← ZMod.natCast_zmod_val (hxu.unit.inv * ((3 ^ N : ℕ) : ZMod (3 ^ (N + 1))))]
            push_cast; rfl
          rw [hu_nat, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (Nat.succ_ne_zero N))]; omega
        -- Since u % 3 = 1, u = 4^t for some t < 3^N; and 3^N ∣ (u - 1) ⇒ 3^{N-1} ∣ t!
        rcases (four_pow_sign_bijective N).2 ⟨u, by omega⟩ with ⟨⟨t, b⟩, htb⟩
        have htb_val := congrArg Subtype.val htb; dsimp only at htb_val
        have hb_true : b = true := by
          cases b
          · simp only [Bool.false_eq_true, ↓reduceIte] at htb_val
            have h4m : ((4 : ZMod (3 ^ (N + 1))) ^ t.val).val % 3 = 1 := by
              have h1 : (4 : ZMod (3 ^ (N + 1))) ^ t.val = ((4 ^ t.val : ℕ) : ZMod (3 ^ (N + 1))) := by push_cast; rfl
              rw [h1, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (Nat.succ_ne_zero N)), Nat.pow_mod]; simp
            have hne0 : (4 : ZMod (3 ^ (N + 1))) ^ t.val ≠ 0 := by intro h0; rw [h0, ZMod.val_zero] at h4m; omega
            have := congrArg (fun z : ZMod (3 ^ (N + 1)) => z.val % 3) htb_val
            rw [ZMod.neg_val] at this
            simp only [hne0, ↓reduceIte] at this
            rw [hu_mod3] at this
            have h3 : 3 ∣ 3 ^ (N + 1) := dvd_pow_self 3 (Nat.succ_ne_zero N)
            have hlt := ((4 : ZMod (3 ^ (N + 1))) ^ t.val).val_lt; omega
          · rfl
        subst hb_true; simp only [↓reduceIte] at htb_val
        -- Show 3^N ∣ 4^t - 1 ⇒ 3^{N-1} ∣ t!
        have h3N_dvd : 3 ^ N ∣ 4 ^ t.val - 1 := by
          have hge : 1 ≤ 4 ^ t.val := Nat.one_le_pow _ _ (by decide)
          have hu1' : (4 : ZMod (3 ^ (N + 1))) ^ t.val - 1 = hxu.unit.inv * ((3 ^ N : ℕ) : ZMod (3 ^ (N + 1))) := by
            rwa [← htb_val] at hu1
          have hcast := congrArg (ZMod.castHom (by rw [pow_succ]; exact dvd_mul_right _ _) (ZMod (3 ^ N))) hu1'
          rw [map_sub, map_pow, map_ofNat, map_one, map_mul, map_natCast, ZMod.natCast_self, mul_zero] at hcast
          have h0 : ((4 ^ t.val - 1 : ℕ) : ZMod (3 ^ N)) = 0 := by
            rw [Nat.cast_sub hge, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]; exact hcast
          exact (ZMod.natCast_eq_zero_iff _ _).mp h0
        have ht_dvd : 3 ^ (N - 1) ∣ t.val := (three_pow_dvd_four_pow_sub_one_iff N hN t.val).mp h3N_dvd
        have hku1 : dirChar3 N k u = 1 := by
          rw [← htb_val, dirChar3_four_pow]
          have hkt0 : k * (t.val : ZMod (3 ^ N)) = 0 := by
            have h1 : k * (t.val : ZMod (3 ^ N)) = ((k.val * t.val : ℕ) : ZMod (3 ^ N)) := by
              conv_lhs => rw [← ZMod.natCast_zmod_val k]; rw [← Nat.cast_mul]
            rw [h1, ZMod.natCast_eq_zero_iff]
            rcases Nat.dvd_of_mod_eq_zero hk0 with ⟨a, ha⟩
            rcases ht_dvd with ⟨c, hc⟩
            refine ⟨a * c, ?_⟩
            rw [ha, hc, show 3 ^ N = 3 * 3 ^ (N - 1) by conv_lhs => rw [show N = (N - 1) + 1 by omega, pow_succ']]
            ring
          rw [hkt0, char3_zero]
        rw [hux, dirChar3_mul, hku1, mul_one]
    -- Shift x ↦ x + 3^N multiplies gaussSum3 N k by char3 (N+1) (3^N) ≠ 1!
    have hshift : gaussSum3 N k = char3 (N + 1) ((3 ^ N : ℕ) : ZMod (3 ^ (N + 1))) * gaussSum3 N k := by
      unfold gaussSum3
      rw [Finset.mul_sum]
      calc
        ∑ x : ZMod (3 ^ (N + 1)), dirChar3 N k x * char3 (N + 1) x
            = ∑ x : ZMod (3 ^ (N + 1)),
                dirChar3 N k (x + ((3 ^ N : ℕ) : ZMod (3 ^ (N + 1)))) *
                char3 (N + 1) (x + ((3 ^ N : ℕ) : ZMod (3 ^ (N + 1)))) :=
              (Equiv.sum_comp (Equiv.addRight (((3 ^ N : ℕ) : ZMod (3 ^ (N + 1))))) _).symm
        _ = ∑ x : ZMod (3 ^ (N + 1)),
              char3 (N + 1) ((3 ^ N : ℕ) : ZMod (3 ^ (N + 1))) * (dirChar3 N k x * char3 (N + 1) x) := by
              apply Finset.sum_congr rfl; intro x _
              rw [hshift_chi x, char3_add]; ring
    have hne1 : char3 (N + 1) ((3 ^ N : ℕ) : ZMod (3 ^ (N + 1))) ≠ 1 := by
      intro h1
      have hz := (char3_eq_one_iff (N + 1) _).mp h1
      have hd := (ZMod.natCast_eq_zero_iff (3 ^ N) (3 ^ (N + 1))).mp hz
      have hle := Nat.le_of_dvd (three_pow_pos N) hd
      have : 3 ^ N < 3 ^ (N + 1) := by rw [pow_succ']; have := three_pow_pos N; omega
      omega
    have hprod : (char3 (N + 1) ((3 ^ N : ℕ) : ZMod (3 ^ (N + 1))) - 1) * gaussSum3 N k = 0 := by
      linear_combination -hshift
    exact (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hne1)
  · intro hk_ne0
    -- (a) If 3 ∣ a, Ga a = 0 via x ↦ g4 * x!
    have hGa_div3 : ∀ a : ZMod (3 ^ (N + 1)), a.val % 3 = 0 → Ga a = 0 := by
      intro a ha
      have hshift : Ga a = dirChar3 N k g4 * Ga a := by
        dsimp only [Ga]; rw [Finset.mul_sum]
        have hbij_g4 : Function.Bijective (fun x : ZMod (3 ^ (N + 1)) => g4 * x) :=
          Function.bijective_iff_has_inverse.mpr ⟨fun y => hg4_u.unit.inv * y,
            fun x => by dsimp only; rw [← mul_assoc, show hg4_u.unit.inv * g4 = 1 by
              have h := hg4_u.unit.inv_val; rwa [hg4_u.unit_spec] at h, one_mul],
            fun y => by dsimp only; rw [← mul_assoc, show g4 * hg4_u.unit.inv = 1 by
              have h := hg4_u.unit.val_inv; rwa [hg4_u.unit_spec] at h, one_mul]⟩
        calc
          ∑ x : ZMod (3 ^ (N + 1)), dirChar3 N k x * char3 (N + 1) (a * x)
              = ∑ x : ZMod (3 ^ (N + 1)), dirChar3 N k (g4 * x) * char3 (N + 1) (a * (g4 * x)) :=
                (Fintype.sum_bijective (fun x => g4 * x) hbij_g4 _ _ (fun _ => rfl)).symm
          _ = ∑ x : ZMod (3 ^ (N + 1)), dirChar3 N k g4 * (dirChar3 N k x * char3 (N + 1) (a * x)) := by
                apply Finset.sum_congr rfl; intro x _
                rw [dirChar3_mul, show a * (g4 * x) = (g4 * a) * x by ring,
                  four_pow_step_mul_div3 N hN a ha]; ring
      have hne1 : dirChar3 N k g4 ≠ 1 := by
        dsimp only [g4]; rw [dirChar3_four_pow]; exact char3_mul_three_pow_ne_one N hN k hk_ne0
      have hprod : (dirChar3 N k g4 - 1) * Ga a = 0 := by linear_combination -hshift
      exact (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hne1)
    -- (b) If 3 ∤ a, ‖Ga a‖ = ‖gaussSum3 N k‖ via y = a * x!
    have hGa_unit : ∀ a : ZMod (3 ^ (N + 1)), a.val % 3 ≠ 0 → ‖Ga a‖ = ‖gaussSum3 N k‖ := by
      intro a ha
      have hau : IsUnit a := by
        have hcop : Nat.Coprime a.val (3 ^ (N + 1)) :=
          (Nat.coprime_comm.mp (Nat.prime_three.coprime_iff_not_dvd.mpr
            (fun h => ha (Nat.mod_eq_zero_of_dvd h)))).pow_right (N + 1)
        simpa [ZMod.natCast_zmod_val] using (ZMod.isUnit_iff_coprime a.val (3 ^ (N + 1))).mpr hcop
      have hbij : Function.Bijective (fun x : ZMod (3 ^ (N + 1)) => a * x) :=
        Function.bijective_iff_has_inverse.mpr ⟨fun y => hau.unit.inv * y,
          fun x => by dsimp only; rw [← mul_assoc, show hau.unit.inv * a = 1 by
            have h := hau.unit.inv_val; rwa [hau.unit_spec] at h, one_mul],
          fun y => by dsimp only; rw [← mul_assoc, show a * hau.unit.inv = 1 by
            have h := hau.unit.val_inv; rwa [hau.unit_spec] at h, one_mul]⟩
      have heq : dirChar3 N k a * Ga a = gaussSum3 N k := by
        dsimp only [Ga, gaussSum3]; rw [Finset.mul_sum]
        calc
          ∑ x : ZMod (3 ^ (N + 1)), dirChar3 N k a * (dirChar3 N k x * char3 (N + 1) (a * x))
              = ∑ x : ZMod (3 ^ (N + 1)), dirChar3 N k (a * x) * char3 (N + 1) (a * x) := by
                apply Finset.sum_congr rfl; intro x _; rw [← mul_assoc, ← dirChar3_mul]
          _ = ∑ y : ZMod (3 ^ (N + 1)), dirChar3 N k y * char3 (N + 1) y :=
                Fintype.sum_bijective (fun x => a * x) hbij _ _ (fun _ => rfl)
      have hn := congrArg norm heq
      rw [norm_mul, norm_dirChar3] at hn
      simpa [ha] using hn
    -- (c) Parseval for dft3 (N + 1) (dirChar3 N k): ∑ a, ‖Ga a‖^2 = 3^{N+1} * (2 * 3^N)!
    have hparse := parseval_dft3 (N + 1) (dirChar3 N k)
    have hdft_eq : ∀ a : ZMod (3 ^ (N + 1)), ‖dft3 (N + 1) (dirChar3 N k) (-a)‖ =
        (3 ^ (N + 1) : ℝ)⁻¹ * ‖Ga a‖ := by
      intro a; unfold dft3; dsimp only [Ga]
      have harg : ∀ x : ZMod (3 ^ (N + 1)), -(-a * x) = a * x := fun x => by ring
      simp_rw [harg]
      rw [norm_mul, norm_inv, norm_pow]; norm_num
    have hsum_dft : ∑ a : ZMod (3 ^ (N + 1)), ‖dft3 (N + 1) (dirChar3 N k) a‖ ^ 2 =
        ((3 ^ (N + 1) : ℝ)⁻¹) ^ 2 * ((2 * 3 ^ N : ℕ) : ℝ) * ‖gaussSum3 N k‖ ^ 2 := by
      rw [← Equiv.sum_comp (Equiv.neg (ZMod (3 ^ (N + 1)))) (fun a => ‖dft3 (N + 1) (dirChar3 N k) a‖ ^ 2)]
      simp only [Equiv.neg_apply]
      simp_rw [hdft_eq, mul_pow, ← Finset.mul_sum]
      rw [mul_assoc]; congr 1
      have hterm : ∀ a : ZMod (3 ^ (N + 1)), ‖Ga a‖ ^ 2 = if a.val % 3 ≠ 0 then ‖gaussSum3 N k‖ ^ 2 else 0 := by
        intro a
        by_cases ha : a.val % 3 = 0
        · simp [ha, hGa_div3 a ha]
        · simp [ha, hGa_unit a ha]
      simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const,
        card_zmod_not_dvd_three (N + 1) (by omega), Nat.add_sub_cancel, nsmul_eq_mul]
    have hsum_chi : ∑ x : ZMod (3 ^ (N + 1)), ‖dirChar3 N k x‖ ^ 2 = ((2 * 3 ^ N : ℕ) : ℝ) := by
      have hterm : ∀ x : ZMod (3 ^ (N + 1)), ‖dirChar3 N k x‖ ^ 2 = if x.val % 3 ≠ 0 then 1 else 0 := by
        intro x; rw [norm_dirChar3]; by_cases hx : x.val % 3 = 0 <;> simp [hx]
      simp_rw [hterm, Finset.sum_boole]
      exact_mod_cast (by simpa [Nat.add_sub_cancel] using card_zmod_not_dvd_three (N + 1) (by omega))
    rw [hsum_dft, hsum_chi] at hparse
    have h3ne : (3 ^ (N + 1) : ℝ) ≠ 0 := by positivity
    have h2ne : ((2 * 3 ^ N : ℕ) : ℝ) ≠ 0 := by positivity
    have hcancel : ((3 ^ (N + 1) : ℝ)⁻¹) ^ 2 * ‖gaussSum3 N k‖ ^ 2 = (3 ^ (N + 1) : ℝ)⁻¹ := by
      apply mul_right_cancel₀ h2ne
      linarith
    have hmul := congrArg (fun z => (3 ^ (N + 1) : ℝ) ^ 2 * z) hcancel
    field_simp [h3ne] at hmul ⊢
    linarith

/-- Exact all-`N ≥ 1` Gauss–Jacobi factorization `G(χ_{k₁}) G(χ_{k₂}) = J(χ_{k₁}, χ_{k₂}) G(χ_{k₁ + k₂})`
whenever `3 ∤ (k₁ + k₂)`! -/
private lemma gaussSum3_mul_eq_jacobiSum3 (N : ℕ) (hN : 1 ≤ N) (k₁ k₂ : ZMod (3 ^ N))
    (hk12 : (k₁ + k₂).val % 3 ≠ 0) :
    gaussSum3 N k₁ * gaussSum3 N k₂ = jacobiSum3 N k₁ k₂ * gaussSum3 N (k₁ + k₂) := by
  let g4 : ZMod (3 ^ (N + 1)) := (4 : ZMod (3 ^ (N + 1))) ^ (3 ^ (N - 1))
  have hg4_u : IsUnit g4 :=
    (show IsUnit (4 : ZMod (3 ^ (N + 1))) by
      simpa using (ZMod.isUnit_iff_coprime 4 (3 ^ (N + 1))).mpr ((by decide : Nat.Coprime 4 3).pow_right (N + 1))).pow _
  -- Inner convolution S(z) := ∑ x, χ_{k₁}(x) χ_{k₂}(z - x)!
  let S : ZMod (3 ^ (N + 1)) → ℂ := fun z => ∑ x : ZMod (3 ^ (N + 1)), dirChar3 N k₁ x * dirChar3 N k₂ (z - x)
  have hprod : gaussSum3 N k₁ * gaussSum3 N k₂ = ∑ z : ZMod (3 ^ (N + 1)), S z * char3 (N + 1) z := by
    unfold gaussSum3
    rw [Finset.sum_mul]
    have h1 : ∀ x : ZMod (3 ^ (N + 1)),
        (dirChar3 N k₁ x * char3 (N + 1) x) * ∑ y : ZMod (3 ^ (N + 1)), dirChar3 N k₂ y * char3 (N + 1) y =
          ∑ z : ZMod (3 ^ (N + 1)), dirChar3 N k₁ x * dirChar3 N k₂ (z - x) * char3 (N + 1) z := by
      intro x; rw [Finset.mul_sum]
      calc
        ∑ y : ZMod (3 ^ (N + 1)), dirChar3 N k₁ x * char3 (N + 1) x * (dirChar3 N k₂ y * char3 (N + 1) y)
            = ∑ y : ZMod (3 ^ (N + 1)), dirChar3 N k₁ x * dirChar3 N k₂ y * char3 (N + 1) (x + y) := by
              apply Finset.sum_congr rfl; intro y _; rw [char3_add]; ring
        _ = ∑ z : ZMod (3 ^ (N + 1)), dirChar3 N k₁ x * dirChar3 N k₂ (z - x) * char3 (N + 1) z := by
              rw [← Equiv.sum_comp (Equiv.addLeft x)
                (fun z => dirChar3 N k₁ x * dirChar3 N k₂ (z - x) * char3 (N + 1) z)]
              apply Finset.sum_congr rfl; intro y _
              rw [show (Equiv.addLeft x) y = x + y from rfl, add_sub_cancel_left]
    simp_rw [h1]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro z _; rw [Finset.sum_mul]
  rw [hprod]
  have hS_eq : ∀ z : ZMod (3 ^ (N + 1)), S z = jacobiSum3 N k₁ k₂ * dirChar3 N (k₁ + k₂) z := by
    intro z
    by_cases hz : z.val % 3 = 0
    · -- When 3 ∣ z: dirChar3 = 0, AND S(z) = 0 via x ↦ g4 * x (since g4 * z = z)!
      have hchi0 : dirChar3 N (k₁ + k₂) z = 0 := by unfold dirChar3; simp [hz]
      rw [hchi0, mul_zero]
      have hshift : S z = dirChar3 N (k₁ + k₂) g4 * S z := by
        dsimp only [S]; rw [Finset.mul_sum]
        have hbij_g4 : Function.Bijective (fun x : ZMod (3 ^ (N + 1)) => g4 * x) :=
          Function.bijective_iff_has_inverse.mpr ⟨fun y => hg4_u.unit.inv * y,
            fun x => by dsimp only; rw [← mul_assoc, show hg4_u.unit.inv * g4 = 1 by
              have h := hg4_u.unit.inv_val; rwa [hg4_u.unit_spec] at h, one_mul],
            fun y => by dsimp only; rw [← mul_assoc, show g4 * hg4_u.unit.inv = 1 by
              have h := hg4_u.unit.val_inv; rwa [hg4_u.unit_spec] at h, one_mul]⟩
        calc
          ∑ x : ZMod (3 ^ (N + 1)), dirChar3 N k₁ x * dirChar3 N k₂ (z - x)
              = ∑ x : ZMod (3 ^ (N + 1)), dirChar3 N k₁ (g4 * x) * dirChar3 N k₂ (z - g4 * x) :=
                (Fintype.sum_bijective (fun x => g4 * x) hbij_g4 _ _ (fun _ => rfl)).symm
          _ = ∑ x : ZMod (3 ^ (N + 1)), dirChar3 N (k₁ + k₂) g4 * (dirChar3 N k₁ x * dirChar3 N k₂ (z - x)) := by
                apply Finset.sum_congr rfl; intro x _
                have hgz : z - g4 * x = g4 * (z - x) := by
                  rw [mul_sub, four_pow_step_mul_div3 N hN z hz]
                rw [hgz, dirChar3_mul, dirChar3_mul, dirChar3_add_k]; ring
      have hne1 : dirChar3 N (k₁ + k₂) g4 ≠ 1 := by
        dsimp only [g4]; rw [dirChar3_four_pow]; exact char3_mul_three_pow_ne_one N hN (k₁ + k₂) hk12
      have hprod0 : (dirChar3 N (k₁ + k₂) g4 - 1) * S z = 0 := by linear_combination -hshift
      exact (mul_eq_zero.mp hprod0).resolve_left (sub_ne_zero.mpr hne1)
    · -- When 3 ∤ z: substitute x = z * u (bijection)!
      have hzu : IsUnit z := by
        have hcop : Nat.Coprime z.val (3 ^ (N + 1)) :=
          (Nat.coprime_comm.mp (Nat.prime_three.coprime_iff_not_dvd.mpr
            (fun h => hz (Nat.mod_eq_zero_of_dvd h)))).pow_right (N + 1)
        simpa [ZMod.natCast_zmod_val] using (ZMod.isUnit_iff_coprime z.val (3 ^ (N + 1))).mpr hcop
      have hbij : Function.Bijective (fun u : ZMod (3 ^ (N + 1)) => z * u) :=
        Function.bijective_iff_has_inverse.mpr ⟨fun x => hzu.unit.inv * x,
          fun u => by dsimp only; rw [← mul_assoc, show hzu.unit.inv * z = 1 by
            have h := hzu.unit.inv_val; rwa [hzu.unit_spec] at h, one_mul],
          fun x => by dsimp only; rw [← mul_assoc, show z * hzu.unit.inv = 1 by
            have h := hzu.unit.val_inv; rwa [hzu.unit_spec] at h, one_mul]⟩
      dsimp only [S, jacobiSum3]
      calc
        ∑ x : ZMod (3 ^ (N + 1)), dirChar3 N k₁ x * dirChar3 N k₂ (z - x)
            = ∑ u : ZMod (3 ^ (N + 1)), dirChar3 N k₁ (z * u) * dirChar3 N k₂ (z - z * u) :=
              (Fintype.sum_bijective (fun u => z * u) hbij _ _ (fun _ => rfl)).symm
        _ = ∑ u : ZMod (3 ^ (N + 1)), dirChar3 N (k₁ + k₂) z * (dirChar3 N k₁ u * dirChar3 N k₂ (1 - u)) := by
              apply Finset.sum_congr rfl; intro u _
              rw [show z - z * u = z * (1 - u) by ring, dirChar3_mul, dirChar3_mul, dirChar3_add_k]; ring
        _ = (∑ u : ZMod (3 ^ (N + 1)), dirChar3 N k₁ u * dirChar3 N k₂ (1 - u)) * dirChar3 N (k₁ + k₂) z := by
              rw [← Finset.mul_sum, mul_comm]
  simp_rw [hS_eq, mul_assoc, ← Finset.mul_sum]; rfl

/-- Exact all-`N ≥ 1` Jacobi-sum representation of `t4MubEntry v_min N l k` for `v_min ∈ {0, 1, 2}`! -/
private lemma t4MubEntry_eq_jacobiSum3 (v_min N : ℕ) (hv : v_min ≤ 2) (_hN : 1 ≤ N)
    (l k : ZMod (3 ^ N)) :
    let c : ZMod (3 ^ (N + 1)) := if v_min = 2 then 8 else 2
    let s : ℕ := if v_min = 0 then 1 else 0
    t4MubEntry v_min N l k =
      ((3 ^ N : ℝ) : ℂ)⁻¹ * dirChar3 N k c * char3 N (l * (s : ZMod (3 ^ N))) * jacobiSum3 N k (-l) := by
  intro c s
  -- Step 1: 3 * ((t4Map N)^[t] 0).val + 1 ≡ 4^t (mod 3^{N+1})!
  have h4_t4 : ∀ t : ℕ,
      ((3 * ((t4Map N)^[t] 0).val + 1 : ℕ) : ZMod (3 ^ (N + 1))) = (4 : ZMod (3 ^ (N + 1))) ^ t := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      set y := (t4Map N)^[t] 0
      have hdiv : 3 ^ N ∣ (4 * y.val + 1) - (t4Map N y).val := by
        unfold t4Map
        have h1 : (4 : ZMod (3 ^ N)) * y + 1 = ((4 * y.val + 1 : ℕ) : ZMod (3 ^ N)) := by
          conv_lhs => rw [← ZMod.natCast_zmod_val y]
          push_cast; rfl
        rw [h1, ZMod.val_natCast]
        exact ⟨(4 * y.val + 1) / 3 ^ N, by
          have := (Nat.div_add_mod (4 * y.val + 1) (3 ^ N)).symm; omega⟩
      have h3eq : ((3 * (t4Map N y).val : ℕ) : ZMod (3 ^ (N + 1))) =
          ((3 * (4 * y.val + 1) : ℕ) : ZMod (3 ^ (N + 1))) := by
        have hle : (t4Map N y).val ≤ 4 * y.val + 1 := by
          unfold t4Map
          have h1 : (4 : ZMod (3 ^ N)) * y + 1 = ((4 * y.val + 1 : ℕ) : ZMod (3 ^ N)) := by
            conv_lhs => rw [← ZMod.natCast_zmod_val y]
            push_cast; rfl
          rw [h1, ZMod.val_natCast]; exact Nat.mod_le _ _
        rcases hdiv with ⟨q, hq⟩
        have hnat : 3 * (4 * y.val + 1) = 3 * (t4Map N y).val + 3 ^ (N + 1) * q := by
          rw [pow_succ', mul_assoc]; omega
        rw [hnat, Nat.cast_add, Nat.cast_mul (3 ^ (N + 1)), ZMod.natCast_self, zero_mul, add_zero]
      rw [Nat.cast_add, h3eq, pow_succ' (4 : ZMod (3 ^ (N + 1))) t]
      push_cast at ih ⊢
      linear_combination 4 * ih
  -- Step 2: 4^{t4Pos N (piMap v_min N ((t4Map N)^[t] 0))} = c * (4^{t + s} + 1) in ZMod (3^{N+1})!
  have h4_pi : ∀ t : Fin (3 ^ N),
      (4 : ZMod (3 ^ (N + 1))) ^ (t4Pos N (piMap v_min N ((t4Map N)^[t.val] 0))).val =
        c * ((4 : ZMod (3 ^ (N + 1))) ^ (t.val + s) + 1) := by
    intro t
    set y := (t4Map N)^[t.val] 0
    have hL := h4_t4 (t4Pos N (piMap v_min N y)).val
    rw [t4Pos_spec N (piMap v_min N y)] at hL
    rw [← hL]
    have h3lift : ∀ (A B : ℕ),
        ((3 * (((A : ZMod (3 ^ N)) * y + (B : ZMod (3 ^ N))).val) : ℕ) : ZMod (3 ^ (N + 1))) =
          ((3 * (A * y.val + B) : ℕ) : ZMod (3 ^ (N + 1))) := by
      intro A B
      have h1 : (A : ZMod (3 ^ N)) * y + (B : ZMod (3 ^ N)) = ((A * y.val + B : ℕ) : ZMod (3 ^ N)) := by
        conv_lhs => rw [← ZMod.natCast_zmod_val y]
        push_cast; rfl
      rw [h1, ZMod.val_natCast]
      have hnat : 3 * (A * y.val + B) = 3 * ((A * y.val + B) % 3 ^ N) + 3 ^ (N + 1) * ((A * y.val + B) / 3 ^ N) := by
        rw [pow_succ', mul_assoc]; have := (Nat.div_add_mod (A * y.val + B) (3 ^ N)).symm; omega
      rw [hnat, Nat.cast_add, Nat.cast_mul (3 ^ (N + 1)), ZMod.natCast_self, zero_mul, add_zero]
    have hy4 := h4_t4 t.val
    dsimp only [y] at hy4 ⊢
    have hv_cases : v_min = 0 ∨ v_min = 1 ∨ v_min = 2 := by omega
    rcases hv_cases with rfl | rfl | rfl
    · dsimp only [c, s, piMap]; simp only [↓reduceIte, OfNat.zero_ne_ofNat]
      have h3 : ((3 * ((8 : ZMod (3 ^ N)) * (t4Map N)^[t.val] 0 + 3).val : ℕ) : ZMod (3 ^ (N + 1))) =
          ((3 * (8 * ((t4Map N)^[t.val] 0).val + 3) : ℕ) : ZMod (3 ^ (N + 1))) := by
        simpa only [Nat.cast_ofNat] using h3lift 8 3
      rw [Nat.cast_add, h3, pow_succ (4 : ZMod (3 ^ (N + 1))) t.val]
      push_cast at hy4 ⊢; linear_combination 8 * hy4
    · dsimp only [c, s, piMap]; simp only [↓reduceIte, OfNat.one_ne_ofNat, one_ne_zero, add_zero]
      have h3 : ((3 * ((2 : ZMod (3 ^ N)) * (t4Map N)^[t.val] 0 + 1).val : ℕ) : ZMod (3 ^ (N + 1))) =
          ((3 * (2 * ((t4Map N)^[t.val] 0).val + 1) : ℕ) : ZMod (3 ^ (N + 1))) := by
        simpa only [Nat.cast_ofNat, Nat.cast_one] using h3lift 2 1
      rw [Nat.cast_add, h3]
      push_cast at hy4 ⊢; linear_combination 2 * hy4
    · dsimp only [c, s, piMap]; simp only [↓reduceIte, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, add_zero]
      have h3 : ((3 * ((8 : ZMod (3 ^ N)) * (t4Map N)^[t.val] 0 + 5).val : ℕ) : ZMod (3 ^ (N + 1))) =
          ((3 * (8 * ((t4Map N)^[t.val] 0).val + 5) : ℕ) : ZMod (3 ^ (N + 1))) := by
        simpa only [Nat.cast_ofNat] using h3lift 8 5
      rw [Nat.cast_add, h3]
      push_cast at hy4 ⊢; linear_combination 8 * hy4
  -- Step 3: Rewrite t4MubEntry along the T_4-orbit bijection and match jacobiSum3 N k (-l)!
  unfold t4MubEntry
  rw [← Fintype.sum_bijective (fun t : Fin (3 ^ N) => (t4Map N)^[t.val] 0)
    (t4Map_orbit_bijective N) _ _ (fun _ => rfl)]
  have hsqrt_inv : ∀ z : ℂ, starRingEnd ℂ ((Real.sqrt (3 ^ N : ℝ) : ℂ)⁻¹) * (Real.sqrt (3 ^ N : ℝ) : ℂ)⁻¹ * z =
      ((3 ^ N : ℝ) : ℂ)⁻¹ * z := by
    intro z
    rw [map_inv₀, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ 3 ^ N)]
  have hterm : ∀ t : Fin (3 ^ N),
      starRingEnd ℂ (t4Psi N l ((t4Map N)^[t.val] 0)) * t4Psi N k (piMap v_min N ((t4Map N)^[t.val] 0)) =
        ((3 ^ N : ℝ) : ℂ)⁻¹ * dirChar3 N k c * char3 N (l * (s : ZMod (3 ^ N))) *
          (dirChar3 N k ((4 : ZMod (3 ^ (N + 1))) ^ (t.val + s) + 1) *
            dirChar3 N (-l) (-((4 : ZMod (3 ^ (N + 1))) ^ (t.val + s)))) := by
    intro t; unfold t4Psi
    rw [t4Pos_iter, map_mul, char3_star, mul_assoc, mul_left_comm (char3 N _), ← mul_assoc, hsqrt_inv]
    rw [dirChar3_neg, ← dirChar3_four_pow N k (t4Pos N (piMap v_min N ((t4Map N)^[t.val] 0))).val,
      h4_pi t, dirChar3_mul, dirChar3_four_pow N (-l) (t.val + s)]
    have hch : char3 N (-(l * (t.val : ZMod (3 ^ N)))) =
        char3 N (l * (s : ZMod (3 ^ N))) * char3 N (-l * (((t.val + s : ℕ) : ZMod (3 ^ N)))) := by
      rw [← char3_add]; congr 1; push_cast; ring
    rw [hch]; ring
  simp_rw [hterm, ← Finset.mul_sum]
  congr 1
  -- Step 4: ∑_{t : Fin (3^N)} χ_k(4^{t+s} + 1) χ_{-l}(-4^{t+s}) = ∑_{x ∈ ZMod(3^{N+1})} χ_k(x) χ_{-l}(1 - x)!
  -- First shift t ↦ t + s (bijection on Fin (3^N)), then match x = -(4^t) ∈ {x : x % 3 = 2}!
  have hshift_s :
      ∑ t : Fin (3 ^ N),
        dirChar3 N k ((4 : ZMod (3 ^ (N + 1))) ^ (t.val + s) + 1) *
        dirChar3 N (-l) (-((4 : ZMod (3 ^ (N + 1))) ^ (t.val + s))) =
      ∑ t : Fin (3 ^ N),
        dirChar3 N k ((4 : ZMod (3 ^ (N + 1))) ^ t.val + 1) *
        dirChar3 N (-l) (-((4 : ZMod (3 ^ (N + 1))) ^ t.val)) := by
    have h4per : ∀ n : ℕ, (4 : ZMod (3 ^ (N + 1))) ^ n = (4 : ZMod (3 ^ (N + 1))) ^ (n % 3 ^ N) := by
      intro n
      have h1 : (4 : ZMod (3 ^ (N + 1))) ^ (3 ^ N) = 1 := by
        have hd := (four_pow_three_pow_sub_one_exact N).1
        have hge : 1 ≤ 4 ^ (3 ^ N) := Nat.one_le_pow _ _ (by decide)
        have h0 : ((4 ^ (3 ^ N) - 1 : ℕ) : ZMod (3 ^ (N + 1))) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
        rw [Nat.cast_sub hge, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at h0
        exact sub_eq_zero.mp h0
      conv_lhs => rw [(Nat.div_add_mod n (3 ^ N)).symm, pow_add, pow_mul, h1, one_pow, one_mul]
    let rot : Fin (3 ^ N) → Fin (3 ^ N) := fun t => ⟨(t.val + s) % 3 ^ N, Nat.mod_lt _ (three_pow_pos N)⟩
    have hrot_bij : Function.Bijective rot := by
      refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, rfl⟩
      intro t₁ t₂ h
      have hv := congrArg Fin.val h; dsimp only [rot] at hv
      have hcast : ((t₁.val + s : ℕ) : ZMod (3 ^ N)) = ((t₂.val + s : ℕ) : ZMod (3 ^ N)) := by
        have h1 : ∀ a : ℕ, ((a % 3 ^ N : ℕ) : ZMod (3 ^ N)) = (a : ZMod (3 ^ N)) := fun a => by
          have := (Nat.div_add_mod a (3 ^ N)).symm
          conv_rhs => rw [this, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add]
        rw [← h1 (t₁.val + s), ← h1 (t₂.val + s), hv]
      push_cast at hcast
      have ht_eq : (t₁.val : ZMod (3 ^ N)) = (t₂.val : ZMod (3 ^ N)) := add_right_cancel hcast
      have hvv := congrArg ZMod.val ht_eq
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt t₁.isLt, Nat.mod_eq_of_lt t₂.isLt] at hvv
      exact Fin.ext hvv
    refine (Fintype.sum_bijective rot hrot_bij _ _ ?_)
    intro t; dsimp only [rot]; rw [← h4per (t.val + s)]
  rw [hshift_s]
  -- Now compare with jacobiSum3 N k (-l) = ∑ x, χ_k(x) χ_{-l}(1 - x) = ∑ x, χ_k(1 - x) χ_{-l}(x)!
  unfold jacobiSum3
  rw [← Equiv.sum_comp (Equiv.subLeft (1 : ZMod (3 ^ (N + 1))))
    (fun x => dirChar3 N k x * dirChar3 N (-l) (1 - x))]
  simp only [Equiv.subLeft_apply, sub_sub_cancel]
  -- Only terms with x % 3 = 2 survive (if x % 3 = 0 then χ_{-l}(x) = 0; if x % 3 = 1 then (1-x) % 3 = 0 so χ_k(1-x) = 0)!
  let S2 := Finset.univ.filter (fun x : ZMod (3 ^ (N + 1)) => x.val % 3 = 2)
  have hS2 : ∑ x : ZMod (3 ^ (N + 1)), dirChar3 N k (1 - x) * dirChar3 N (-l) x =
      ∑ x ∈ S2, dirChar3 N k (1 - x) * dirChar3 N (-l) x := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : ZMod (3 ^ (N + 1)) => x.val % 3 = 2)]
    have hz : ∑ x ∈ Finset.univ.filter (fun x : ZMod (3 ^ (N + 1)) => ¬ x.val % 3 = 2),
        dirChar3 N k (1 - x) * dirChar3 N (-l) x = 0 := by
      apply Finset.sum_eq_zero; intro x hx
      have hne2 : x.val % 3 ≠ 2 := (Finset.mem_filter.mp hx).2
      have hcases : x.val % 3 = 0 ∨ x.val % 3 = 1 := by omega
      rcases hcases with h0 | h1
      · unfold dirChar3; simp [h0]
      · have h1mx : (1 - x).val % 3 = 0 := by
          have hx_ge1 : 1 ≤ x.val := by omega
          have h1e : 1 - x = ((3 ^ (N + 1) + 1 - x.val : ℕ) : ZMod (3 ^ (N + 1))) := by
            have hlt : x.val ≤ 3 ^ (N + 1) + 1 := by have := x.val_lt; omega
            rw [Nat.cast_sub hlt, Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one, ZMod.natCast_zmod_val]
          rw [h1e, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (Nat.succ_ne_zero N))]
          have h3 : 3 ∣ 3 ^ (N + 1) := dvd_pow_self 3 (Nat.succ_ne_zero N)
          have hlt := x.val_lt; omega
        unfold dirChar3; simp [h1mx]
    rw [hz, add_zero]
  rw [hS2]
  -- Bijection t ↦ -(4^t) from Fin (3^N) onto S2!
  refine Finset.sum_bij (fun (t : Fin (3 ^ N)) _ => -((4 : ZMod (3 ^ (N + 1))) ^ t.val)) ?_ ?_ ?_ ?_
  · intro t _
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have h4m : ((4 : ZMod (3 ^ (N + 1))) ^ t.val).val % 3 = 1 := by
      have h1 : (4 : ZMod (3 ^ (N + 1))) ^ t.val = ((4 ^ t.val : ℕ) : ZMod (3 ^ (N + 1))) := by push_cast; rfl
      rw [h1, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (Nat.succ_ne_zero N)), Nat.pow_mod]; simp
    have hne0 : (4 : ZMod (3 ^ (N + 1))) ^ t.val ≠ 0 := by intro h0; rw [h0, ZMod.val_zero] at h4m; omega
    rw [ZMod.neg_val]; simp only [hne0, ↓reduceIte]
    have h3 : 3 ∣ 3 ^ (N + 1) := dvd_pow_self 3 (Nat.succ_ne_zero N)
    have hlt := ((4 : ZMod (3 ^ (N + 1))) ^ t.val).val_lt; omega
  · intro t₁ _ t₂ _ heq
    have h1 := (four_pow_sign_bijective N).1 (a₁ := (t₁, false)) (a₂ := (t₂, false))
      (Subtype.ext (by simpa using heq))
    exact congrArg Prod.fst h1
  · intro x hx
    have hx2 : x.val % 3 = 2 := (Finset.mem_filter.mp hx).2
    rcases (four_pow_sign_bijective N).2 ⟨x, by omega⟩ with ⟨⟨t, b⟩, htb⟩
    have htb_val := congrArg Subtype.val htb; dsimp only at htb_val
    have hb : b = false := by
      cases b
      · rfl
      · simp only [↓reduceIte] at htb_val
        have h4m : ((4 : ZMod (3 ^ (N + 1))) ^ t.val).val % 3 = 1 := by
          have h1 : (4 : ZMod (3 ^ (N + 1))) ^ t.val = ((4 ^ t.val : ℕ) : ZMod (3 ^ (N + 1))) := by push_cast; rfl
          rw [h1, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (Nat.succ_ne_zero N)), Nat.pow_mod]; simp
        rw [htb_val, hx2] at h4m; omega
    subst hb; simp only [Bool.false_eq_true, ↓reduceIte] at htb_val
    exact ⟨t, Finset.mem_univ _, htb_val⟩
  · intro t _; rw [sub_neg_eq_add, add_comm]

/-- **Theorem 2.1 (`[KZ1B]`): Exact All-`N ≥ 1` `E_{v_min}` Isometry & Lag-1 Permutation Reduction,
Exact All-`N ≥ 1` `3`-Adic Gauss & Jacobi Sum Theorems, Exact All-`N ≥ 2` `3`-Adic MUB Theorem
(`|⟨ψ_ℓ, Π_{v_min} ψ_k⟩| = 3^{-(N-1)/2} · 1_{3 ∣ (k + ℓ)}`), & Exact All-`N ≥ 2` Fixed-Point / `2`-Cycle Splitting**! -/
theorem exact_all_n_three_adic_mub_jacobi_gauss_and_two_cycle_splitting :
    -- (1) Exact E_{v_min} isometry and lag-1 affine-permutation reduction (∀ N, ∀ v_min ∈ {0, 1, 2}):
    (∀ (v_min N : ℕ), v_min ≤ 2 → ∀ (v : ZMod (3 ^ N) → ℝ),
      (∑ y : ZMod (3 ^ (N + 1)), (liftER v_min N v y) ^ 2 = (45 / 16 : ℝ) * ∑ x : ZMod (3 ^ N), (v x) ^ 2) ∧
      (∑ y : ZMod (3 ^ (N + 1)), liftER v_min N v y * liftER v_min N v (t4Map (N + 1) y) =
        (9 / 8 : ℝ) * ∑ x : ZMod (3 ^ N), v x * v (piMap v_min N x)) ∧
      lag1Corr (N + 1) (liftER v_min N v) =
        (2 / 5 : ℝ) * ((∑ x : ZMod (3 ^ N), v x * v (piMap v_min N x)) / (∑ x : ZMod (3 ^ N), (v x) ^ 2))) ∧
    -- (2) Exact all-N ≥ 1 3-adic Gauss & Jacobi sum norm theorems:
    (∀ (N : ℕ), 1 ≤ N → ∀ (k : ZMod (3 ^ N)),
      (k.val % 3 = 0 → gaussSum3 N k = 0) ∧
      (k.val % 3 ≠ 0 → ‖gaussSum3 N k‖ ^ 2 = (3 ^ (N + 1) : ℝ))) ∧
    (∀ (N : ℕ), 1 ≤ N → ∀ (k₁ k₂ : ZMod (3 ^ N)),
      k₁.val % 3 ≠ 0 → k₂.val % 3 ≠ 0 → (k₁ + k₂).val % 3 ≠ 0 →
      ‖jacobiSum3 N k₁ k₂‖ = Real.sqrt (3 ^ (N + 1) : ℝ)) ∧
    -- (3) Exact ALL-N ≥ 2 3-adic MUB theorem for ALL THREE Π_0, Π_1, Π_2:
    (∀ (v_min N : ℕ), v_min ≤ 2 → 2 ≤ N → ∀ (l k : ZMod (3 ^ N)),
      l.val % 3 ≠ 0 → k.val % 3 ≠ 0 →
      ((k + l).val % 3 = 0 → ‖t4MubEntry v_min N l k‖ = (Real.sqrt (3 ^ (N - 1) : ℝ))⁻¹) ∧
      ((k + l).val % 3 ≠ 0 → t4MubEntry v_min N l k = 0)) ∧
    -- (4) Exact ALL-N ≥ 2 fixed-point & 2-cycle splitting (fix(Π) = 1; fix(Π_1^2) = 3 vs fix(Π_0^2) = fix(Π_2^2) = 9):
    (∀ (N : ℕ), 2 ≤ N →
      (∀ v_min : ℕ, v_min ≤ 2 →
        (Finset.univ.filter (fun y : ZMod (3 ^ N) => piMap v_min N y = y)).card = 1) ∧
      (Finset.univ.filter (fun y : ZMod (3 ^ N) => piMap 1 N (piMap 1 N y) = y)).card = 3 ∧
      (Finset.univ.filter (fun y : ZMod (3 ^ N) => piMap 0 N (piMap 0 N y) = y)).card = 9 ∧
      (Finset.univ.filter (fun y : ZMod (3 ^ N) => piMap 2 N (piMap 2 N y) = y)).card = 9) := by
  have hjacobi_norm : ∀ (N : ℕ), 1 ≤ N → ∀ (k₁ k₂ : ZMod (3 ^ N)),
      k₁.val % 3 ≠ 0 → k₂.val % 3 ≠ 0 → (k₁ + k₂).val % 3 ≠ 0 →
      ‖jacobiSum3 N k₁ k₂‖ = Real.sqrt (3 ^ (N + 1) : ℝ) := by
    intro N hN k₁ k₂ hk1 hk2 hk12
    have hfac := gaussSum3_mul_eq_jacobiSum3 N hN k₁ k₂ hk12
    have hn := congrArg norm hfac
    rw [norm_mul, norm_mul] at hn
    have hnorm_g : ∀ k : ZMod (3 ^ N), k.val % 3 ≠ 0 → ‖gaussSum3 N k‖ = Real.sqrt (3 ^ (N + 1) : ℝ) := by
      intro k hk
      have hsq := (gaussSum3_norm_sq N hN k).2 hk
      rw [← Real.sqrt_sq (norm_nonneg _), hsq]
    rw [hnorm_g k₁ hk1, hnorm_g k₂ hk2, hnorm_g (k₁ + k₂) hk12] at hn
    have hpos : Real.sqrt (3 ^ (N + 1) : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
    exact mul_right_cancel₀ hpos hn.symm
  refine ⟨?_, gaussSum3_norm_sq, hjacobi_norm, ?_, ?_⟩
  · -- (1) E_{v_min} isometry & lag-1 permutation reduction
    intro v_min N hv v
    refine ⟨liftER_isometry v_min N v, liftER_lag1_eq_piMap v_min N hv v, ?_⟩
    unfold lag1Corr
    rw [liftER_isometry v_min N v, liftER_lag1_eq_piMap v_min N hv v]
    ring
  · -- (3) Exact ALL-N ≥ 2 3-adic MUB theorem!
    intro v_min N hv hN l k hl hk
    have hN1 : 1 ≤ N := by omega
    have hmod_neg : (-l).val % 3 = 3 - l.val % 3 := by
      have hl0 : l ≠ 0 := fun h => hl (by rw [h, ZMod.val_zero])
      rw [ZMod.neg_val]; simp only [hl0, ↓reduceIte]
      have h3 : 3 ∣ 3 ^ N := dvd_pow_self 3 (by omega)
      have hlt := l.val_lt; omega
    have hmod_add : ∀ a b : ZMod (3 ^ N), (a + b).val % 3 = (a.val + b.val) % 3 := by
      intro a b
      have h1 : a + b = ((a.val + b.val : ℕ) : ZMod (3 ^ N)) := by
        conv_lhs => rw [← ZMod.natCast_zmod_val a, ← ZMod.natCast_zmod_val b]; rw [← Nat.cast_add]
      rw [h1, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (by omega))]
    have hkl_mub := t4MubEntry_eq_jacobiSum3 v_min N hv hN1 l k
    constructor
    · intro hkl0
      -- When 3 ∣ (k + l) and 3 ∤ k, 3 ∤ l: then 3 ∤ (k + (-l))!
      have hne_diff : (k + -l).val % 3 ≠ 0 := by
        rw [hmod_add, Nat.add_mod, hmod_neg]
        rw [hmod_add, Nat.add_mod] at hkl0
        omega
      have hnl : (-l).val % 3 ≠ 0 := by omega
      rw [hkl_mub, norm_mul, norm_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity : (0 : ℝ) < (3 ^ N : ℝ)), norm_char3, mul_one,
        hjacobi_norm N hN1 k (-l) hk hnl hne_diff]
      have hc_norm : ‖dirChar3 N k (if v_min = 2 then (8 : ZMod (3 ^ (N + 1))) else 2)‖ = 1 := by
        have hlt9 : 9 ≤ 3 ^ (N + 1) := by
          have : 3 ^ 2 ≤ 3 ^ (N + 1) := Nat.pow_le_pow_right (by decide) (by omega); simpa using this
        by_cases h2 : v_min = 2 <;> simp only [h2, ↓reduceIte, norm_dirChar3]
        · have h8v : (8 : ZMod (3 ^ (N + 1))).val = 8 := by
            have : (8 : ZMod (3 ^ (N + 1))) = ((8 : ℕ) : ZMod (3 ^ (N + 1))) := rfl
            rw [this, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
          rw [h8v]; norm_num
        · have h2v : (2 : ZMod (3 ^ (N + 1))).val = 2 := by
            have : (2 : ZMod (3 ^ (N + 1))) = ((2 : ℕ) : ZMod (3 ^ (N + 1))) := rfl
            rw [this, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
          rw [h2v]; norm_num
      rw [hc_norm, mul_one]
      -- Simplify (3^N)⁻¹ * √(3^{N+1}) = (√(3^{N-1}))⁻¹!
      have hsq_eq : ((3 ^ N : ℝ)⁻¹ * Real.sqrt (3 ^ (N + 1) : ℝ)) ^ 2 = ((Real.sqrt (3 ^ (N - 1) : ℝ))⁻¹) ^ 2 := by
        rw [mul_pow, inv_pow, inv_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        have hN_split : (3 : ℝ) ^ N = 3 * (3 : ℝ) ^ (N - 1) := by
          conv_lhs => rw [show N = (N - 1) + 1 by omega, pow_succ']
        have hN1_split : (3 : ℝ) ^ (N + 1) = 9 * (3 : ℝ) ^ (N - 1) := by
          rw [pow_succ', hN_split]; ring
        rw [hN_split, hN1_split]
        field_simp [show (3 : ℝ) ^ (N - 1) ≠ 0 by positivity]; ring
      have hl_nn : 0 ≤ (3 ^ N : ℝ)⁻¹ * Real.sqrt (3 ^ (N + 1) : ℝ) := by positivity
      have hr_nn : 0 ≤ (Real.sqrt (3 ^ (N - 1) : ℝ))⁻¹ := by positivity
      nlinarith [sq_nonneg ((3 ^ N : ℝ)⁻¹ * Real.sqrt (3 ^ (N + 1) : ℝ) - (Real.sqrt (3 ^ (N - 1) : ℝ))⁻¹)]
    · intro hkl_ne0
      -- When 3 ∤ (k + l) and 3 ∤ k, 3 ∤ l: then 3 ∣ (k + (-l)) ⇒ jacobiSum3 N k (-l) = 0!
      have hdiv_diff : (k + -l).val % 3 = 0 := by
        rw [hmod_add, Nat.add_mod, hmod_neg]; rw [hmod_add, Nat.add_mod] at hkl_ne0
        have hk12 : k.val % 3 = 1 ∨ k.val % 3 = 2 := by omega
        have hl12 : l.val % 3 = 1 ∨ l.val % 3 = 2 := by omega
        rcases hk12 with hk1 | hk2 <;> rcases hl12 with hl1 | hl2 <;> omega
      rw [hkl_mub]
      -- Show jacobiSum3 N k (-l) = 0 via x ↦ x * g4 (shifts χ_k(x) by ω^k and χ_{-l}(1-x) = χ_{-l}(1 - g4*x))
      -- Even simpler: by fiber shift x ↦ x + 3^N! Wait: since 3 ∣ (k - l), let's prove directly:
      -- ∑ x, χ_k(x) χ_{-l}(1 - x) = ∑_{x % 3 = 2} χ_k(x) χ_{-l}(1 - x)!
      -- Substitute y = x * (1 - x)⁻¹? No, use x ↦ (x + 3^N) on ZMod (3^{N+1})? Better:
      -- For x with x % 3 = 2 (so 1 - x % 3 = 2), x * (1 - x)⁻¹ satisfies (1 - (x + 3^N)) = (1 - x) - 3^N:
      -- Wait: in jacobiSum3 N k (-l), replace k, -l with k_1 = k, k_2 = -l where k_1 + k_2 = 3 * m!
      -- Then dirChar3 N (-l) = dirChar3 N (k₁ + k₂) * dirChar3 N (-k₁), and dirChar3 N (3 m) is invariant mod 3^N!
      -- Even cleaner: write x = (1 - u)⁻¹? Just evaluate J(k, -l) via (x, 1-x) -> u = x / (1 - x) = -1 + (1 - x)⁻¹!
      -- Look: for x % 3 = 2, 1 - x % 3 = 2 (both units!), and (x + 3^N) / (1 - (x + 3^N)) ≡ x/(1-x) + ...!
      -- Actually: on ZMod (3^{N+1}), since 3 ∣ (k + (-l)), let m = k + (-l) (so m % 3 = 0)!
      -- Then χ_k(x) χ_{-l}(1 - x) = χ_k(x) χ_{-k}(1 - x) χ_m(1 - x) = χ_k(x * (1 - x)⁻¹) χ_m(1 - x)!
      -- WAIT A SECOND!! Let t = (1 - x)⁻¹ * x (so x = t * (1 + t)⁻¹, 1 - x = (1 + t)⁻¹)!
      -- As x ranges over {x % 3 = 2}, t = x * (1 - x)⁻¹ ranges BIJECTIVELY over {t % 3 = 1}!
      -- And t ↦ t + 3^N preserves (1 + t) mod 3^N (hence χ_m((1 + t)⁻¹) is INVARIANT since 3 ∣ m!),
      -- while t + 3^N = t * (1 + t⁻¹ 3^N) multiplies χ_k(t) by a non-trivial cube root of unity ω^{±k} ≠ 1!!
      -- OH!! THAT'S A 10-LINE PROOF!! Let's check:
      have hJ0 : jacobiSum3 N k (-l) = 0 := by
        -- Rewrite jacobiSum3 over S2 = {x | x % 3 = 2} (the only nonzero terms!)
        let S2 := Finset.univ.filter (fun x : ZMod (3 ^ (N + 1)) => x.val % 3 = 2)
        have hS2 : jacobiSum3 N k (-l) = ∑ x ∈ S2, dirChar3 N k x * dirChar3 N (-l) (1 - x) := by
          unfold jacobiSum3
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : ZMod (3 ^ (N + 1)) => x.val % 3 = 2)]
          have hz : ∑ x ∈ Finset.univ.filter (fun x : ZMod (3 ^ (N + 1)) => ¬ x.val % 3 = 2),
              dirChar3 N k x * dirChar3 N (-l) (1 - x) = 0 := by
            apply Finset.sum_eq_zero; intro x hx
            have hne2 : x.val % 3 ≠ 2 := (Finset.mem_filter.mp hx).2
            have hcases : x.val % 3 = 0 ∨ x.val % 3 = 1 := by omega
            rcases hcases with h0 | h1
            · unfold dirChar3; simp [h0]
            · have h1mx : (1 - x).val % 3 = 0 := by
                have h1e : 1 - x = ((3 ^ (N + 1) + 1 - x.val : ℕ) : ZMod (3 ^ (N + 1))) := by
                  have hlt : x.val ≤ 3 ^ (N + 1) + 1 := by have := x.val_lt; omega
                  rw [Nat.cast_sub hlt, Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one, ZMod.natCast_zmod_val]
                rw [h1e, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (Nat.succ_ne_zero N))]
                have h3 : 3 ∣ 3 ^ (N + 1) := dvd_pow_self 3 (Nat.succ_ne_zero N)
                have hlt := x.val_lt; omega
              unfold dirChar3; simp [h1mx]
          rw [hz, add_zero]
        rw [hS2]
        -- Bijection S1 = {t | t % 3 = 1} → S2 sending t ↦ t * (1 + t)⁻¹ (with inverse x ↦ x * (1 - x)⁻¹)!
        have hunit_of_ne0 : ∀ z : ZMod (3 ^ (N + 1)), z.val % 3 ≠ 0 → IsUnit z := fun z hz => by
          have hcop : Nat.Coprime z.val (3 ^ (N + 1)) :=
            (Nat.coprime_comm.mp (Nat.prime_three.coprime_iff_not_dvd.mpr
              (fun h => hz (Nat.mod_eq_zero_of_dvd h)))).pow_right (N + 1)
          simpa [ZMod.natCast_zmod_val] using (ZMod.isUnit_iff_coprime z.val (3 ^ (N + 1))).mpr hcop
        have hmod_add1 : ∀ z : ZMod (3 ^ (N + 1)), (1 + z).val % 3 = (1 + z.val) % 3 := by
          intro z
          have h1 : 1 + z = ((1 + z.val : ℕ) : ZMod (3 ^ (N + 1))) := by
            conv_lhs => rw [← ZMod.natCast_zmod_val z]
            push_cast; rfl
          rw [h1, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (Nat.succ_ne_zero N))]
        have hmod_sub1 : ∀ z : ZMod (3 ^ (N + 1)), z.val % 3 = 2 → (1 - z).val % 3 = 2 := by
          intro z hz
          have h1e : 1 - z = ((3 ^ (N + 1) + 1 - z.val : ℕ) : ZMod (3 ^ (N + 1))) := by
            have hlt : z.val ≤ 3 ^ (N + 1) + 1 := by have := z.val_lt; omega
            rw [Nat.cast_sub hlt, Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one, ZMod.natCast_zmod_val]
          rw [h1e, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (Nat.succ_ne_zero N))]
          have h3 : 3 ∣ 3 ^ (N + 1) := dvd_pow_self 3 (Nat.succ_ne_zero N)
          have hlt := z.val_lt; omega
        let S1 := Finset.univ.filter (fun t : ZMod (3 ^ (N + 1)) => t.val % 3 = 1)
        have hbij_S1 : ∑ x ∈ S2, dirChar3 N k x * dirChar3 N (-l) (1 - x) =
            ∑ t ∈ S1, dirChar3 N k t * dirChar3 N (-(k + -l)) (1 + t) := by
          refine (Finset.sum_bij
            (fun t ht => t * (hunit_of_ne0 (1 + t) (by rw [hmod_add1]; have := (Finset.mem_filter.mp ht).2; omega)).unit.inv)
            ?_ ?_ ?_ ?_).symm
          · intro t ht
            have ht1 : t.val % 3 = 1 := (Finset.mem_filter.mp ht).2
            have h1pt_ne : (1 + t).val % 3 ≠ 0 := by rw [hmod_add1]; omega
            set u := (hunit_of_ne0 (1 + t) h1pt_ne).unit
            have hu_mul : (1 + t) * u.inv = 1 := by
              have h := u.val_inv; rwa [(hunit_of_ne0 (1 + t) h1pt_ne).unit_spec] at h
            have hm_mul : ∀ a b : ZMod (3 ^ (N + 1)), (a * b).val % 3 = (a.val * b.val) % 3 := fun a b => by
              have h1 : a * b = ((a.val * b.val : ℕ) : ZMod (3 ^ (N + 1))) := by
                conv_lhs => rw [← ZMod.natCast_zmod_val a, ← ZMod.natCast_zmod_val b]; rw [← Nat.cast_mul]
              rw [h1, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (Nat.succ_ne_zero N))]
            have h1pt_m : (1 + t).val % 3 = 2 := by rw [hmod_add1]; omega
            have hu_m : u.inv.val % 3 = 2 := by
              have h1m := congrArg (fun z : ZMod (3 ^ (N + 1)) => z.val % 3) hu_mul
              rw [hm_mul, Nat.mul_mod, h1pt_m, ZMod.val_one'' (by have : 3 ^ 1 ≤ 3 ^ (N + 1) := Nat.pow_le_pow_right (by decide) (by omega); omega)] at h1m
              omega
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            rw [hm_mul, Nat.mul_mod, ht1, hu_m]
          · intro t₁ ht₁ t₂ ht₂ heq
            have ht1 : t₁.val % 3 = 1 := (Finset.mem_filter.mp ht₁).2
            have ht2 : t₂.val % 3 = 1 := (Finset.mem_filter.mp ht₂).2
            have hne1 : (1 + t₁).val % 3 ≠ 0 := by rw [hmod_add1]; omega
            have hne2 : (1 + t₂).val % 3 ≠ 0 := by rw [hmod_add1]; omega
            set u₁ := (hunit_of_ne0 (1 + t₁) hne1).unit
            set u₂ := (hunit_of_ne0 (1 + t₂) hne2).unit
            have h1 : (1 + t₁) * u₁.inv = 1 := by have h := u₁.val_inv; rwa [(hunit_of_ne0 (1 + t₁) hne1).unit_spec] at h
            have h2 : (1 + t₂) * u₂.inv = 1 := by have h := u₂.val_inv; rwa [(hunit_of_ne0 (1 + t₂) hne2).unit_spec] at h
            have hmul := congrArg (fun z => (1 + t₁) * (1 + t₂) * z) heq
            have hL : (1 + t₁) * (1 + t₂) * (t₁ * u₁.inv) = t₁ * (1 + t₂) := by
              calc (1 + t₁) * (1 + t₂) * (t₁ * u₁.inv) = t₁ * (1 + t₂) * ((1 + t₁) * u₁.inv) := by ring
                _ = t₁ * (1 + t₂) := by rw [h1, mul_one]
            have hR : (1 + t₁) * (1 + t₂) * (t₂ * u₂.inv) = t₂ * (1 + t₁) := by
              calc (1 + t₁) * (1 + t₂) * (t₂ * u₂.inv) = t₂ * (1 + t₁) * ((1 + t₂) * u₂.inv) := by ring
                _ = t₂ * (1 + t₁) := by rw [h2, mul_one]
            rw [hL, hR] at hmul; linear_combination hmul
          · intro x hx
            have hx2 : x.val % 3 = 2 := (Finset.mem_filter.mp hx).2
            have h1mx2 : (1 - x).val % 3 = 2 := hmod_sub1 x hx2
            have h1mx_ne : (1 - x).val % 3 ≠ 0 := by omega
            set w := (hunit_of_ne0 (1 - x) h1mx_ne).unit
            have hw : (1 - x) * w.inv = 1 := by have h := w.val_inv; rwa [(hunit_of_ne0 (1 - x) h1mx_ne).unit_spec] at h
            let t := x * w.inv
            have hm_mul : ∀ a b : ZMod (3 ^ (N + 1)), (a * b).val % 3 = (a.val * b.val) % 3 := fun a b => by
              have h1 : a * b = ((a.val * b.val : ℕ) : ZMod (3 ^ (N + 1))) := by
                conv_lhs => rw [← ZMod.natCast_zmod_val a, ← ZMod.natCast_zmod_val b]; rw [← Nat.cast_mul]
              rw [h1, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (Nat.succ_ne_zero N))]
            have hw_m : w.inv.val % 3 = 2 := by
              have h1m := congrArg (fun z : ZMod (3 ^ (N + 1)) => z.val % 3) hw
              rw [hm_mul, Nat.mul_mod, h1mx2, ZMod.val_one'' (by have : 3 ^ 1 ≤ 3 ^ (N + 1) := Nat.pow_le_pow_right (by decide) (by omega); omega)] at h1m
              omega
            have ht1 : t.val % 3 = 1 := by dsimp only [t]; rw [hm_mul, Nat.mul_mod, hx2, hw_m]
            refine ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht1⟩, ?_⟩
            have h1pt_ne : (1 + t).val % 3 ≠ 0 := by rw [hmod_add1]; omega
            set u := (hunit_of_ne0 (1 + t) h1pt_ne).unit
            have hu : (1 + t) * u.inv = 1 := by have h := u.val_inv; rwa [(hunit_of_ne0 (1 + t) h1pt_ne).unit_spec] at h
            have h1pt : 1 + t = w.inv := by
              dsimp only [t]; calc 1 + x * w.inv = (1 - x) * w.inv + x * w.inv := by rw [hw]
                _ = w.inv := by ring
            have hu_eq : u.inv = 1 - x := by
              calc u.inv = ((1 - x) * w.inv) * u.inv := by rw [hw, one_mul]
                _ = (1 - x) * ((1 + t) * u.inv) := by rw [h1pt, mul_assoc]
                _ = 1 - x := by rw [hu, mul_one]
            rw [hu_eq]; dsimp only [t]
            calc x * w.inv * (1 - x) = x * ((1 - x) * w.inv) := by ring
              _ = x := by rw [hw, mul_one]
          · intro t ht
            have ht1 : t.val % 3 = 1 := (Finset.mem_filter.mp ht).2
            have h1pt_ne : (1 + t).val % 3 ≠ 0 := by rw [hmod_add1]; omega
            set u := (hunit_of_ne0 (1 + t) h1pt_ne).unit
            have hu : (1 + t) * u.inv = 1 := by have h := u.val_inv; rwa [(hunit_of_ne0 (1 + t) h1pt_ne).unit_spec] at h
            have h1mx : 1 - t * u.inv = u.inv := by
              calc 1 - t * u.inv = (1 + t) * u.inv - t * u.inv := by rw [hu]
                _ = u.inv := by ring
            have hchi_inv : ∀ (m : ZMod (3 ^ N)), dirChar3 N m u.inv = dirChar3 N (-m) (1 + t) := by
              intro m
              have h1 : dirChar3 N m (1 + t) * dirChar3 N m u.inv = 1 := by
                rw [← dirChar3_mul, hu]; simpa [pow_zero, char3_zero] using dirChar3_four_pow N m 0
              have h2 : dirChar3 N m (1 + t) * dirChar3 N (-m) (1 + t) = 1 := by
                rw [← dirChar3_add_k, add_neg_cancel]
                have hne : (1 + t).val % 3 ≠ 0 := by rw [hmod_add1]; omega
                unfold dirChar3; simp [hne, char3_zero]
              have hne0 : dirChar3 N m (1 + t) ≠ 0 := by
                intro hz; rw [hz, zero_mul] at h1; exact zero_ne_one h1
              exact mul_left_cancel₀ hne0 (h1.trans h2.symm)
            rw [h1mx, dirChar3_mul, hchi_inv k, hchi_inv (-l), mul_assoc, ← dirChar3_add_k]
            congr 2; ring
        rw [hbij_S1]
        -- Now let g4 = 4^{3^{N-1}}: multiplying t ∈ S1 by g4 is a bijection on S1!
        -- AND g4 * (1 + t) = g4 + g4 * t ≡ 1 + g4 * t (mod 3^N), so dirChar3 N (-(k + -l)) (1 + g4 * t) = dirChar3 N (-(k + -l)) (1 + t)!
        let g4 : ZMod (3 ^ (N + 1)) := (4 : ZMod (3 ^ (N + 1))) ^ (3 ^ (N - 1))
        have hg4_m1 : g4.val % 3 = 1 := by
          dsimp only [g4]
          have h1 : (4 : ZMod (3 ^ (N + 1))) ^ (3 ^ (N - 1)) = ((4 ^ (3 ^ (N - 1)) : ℕ) : ZMod (3 ^ (N + 1))) := by
            push_cast; rfl
          rw [h1, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (Nat.succ_ne_zero N)), Nat.pow_mod]; simp
        have hg4_u : IsUnit g4 := hunit_of_ne0 g4 (by omega)
        -- Key invariance: for ANY m with 3 ∣ m, dirChar3 N m depends ONLY on y mod 3^N!
        have hchi_mod3N : ∀ (m : ZMod (3 ^ N)), m.val % 3 = 0 → ∀ (a b : ZMod (3 ^ (N + 1))),
            a.val % 3 ≠ 0 → (∃ q : ZMod (3 ^ (N + 1)), b = a + q * ((3 ^ N : ℕ) : ZMod (3 ^ (N + 1)))) →
            dirChar3 N m b = dirChar3 N m a := by
          intro m hm0 a b ha ⟨q, hq⟩
          subst hq
          -- Prove by induction on q.val using the exact shift x ↦ x + 3^N (which multiplies x by a 3-torsion element)!
          have hstep : ∀ x : ZMod (3 ^ (N + 1)), x.val % 3 ≠ 0 →
              dirChar3 N m (x + ((3 ^ N : ℕ) : ZMod (3 ^ (N + 1)))) = dirChar3 N m x := by
            intro x hx
            have hxu := hunit_of_ne0 x hx
            set u := hxu.unit.inv * (x + ((3 ^ N : ℕ) : ZMod (3 ^ (N + 1))))
            have hux : x + ((3 ^ N : ℕ) : ZMod (3 ^ (N + 1))) = x * u := by
              dsimp only [u]; rw [← mul_assoc, show x * hxu.unit.inv = 1 by
                have h := hxu.unit.val_inv; rwa [hxu.unit_spec] at h, one_mul]
            have hu1 : u - 1 = hxu.unit.inv * ((3 ^ N : ℕ) : ZMod (3 ^ (N + 1))) := by
              dsimp only [u]; rw [mul_add, show hxu.unit.inv * x = 1 by
                have h := hxu.unit.inv_val; rwa [hxu.unit_spec] at h]; ring
            have hu_mod3 : u.val % 3 = 1 := by
              have hmul : (hxu.unit.inv * ((3 ^ N : ℕ) : ZMod (3 ^ (N + 1)))).val % 3 = 0 := by
                have h1 : hxu.unit.inv * ((3 ^ N : ℕ) : ZMod (3 ^ (N + 1))) =
                    ((hxu.unit.inv.val * 3 ^ N : ℕ) : ZMod (3 ^ (N + 1))) := by
                  conv_lhs => rw [← ZMod.natCast_zmod_val hxu.unit.inv]
                  push_cast; rfl
                rw [h1, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (Nat.succ_ne_zero N))]
                exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega)) _)
              have hu_eq : u = 1 + hxu.unit.inv * ((3 ^ N : ℕ) : ZMod (3 ^ (N + 1))) := by linear_combination hu1
              rw [hu_eq, hmod_add1]; omega
            rcases (four_pow_sign_bijective N).2 ⟨u, by omega⟩ with ⟨⟨t, b⟩, htb⟩
            have htb_val := congrArg Subtype.val htb; dsimp only at htb_val
            have hb_true : b = true := by
              cases b
              · simp only [Bool.false_eq_true, ↓reduceIte] at htb_val
                have h4m : ((4 : ZMod (3 ^ (N + 1))) ^ t.val).val % 3 = 1 := by
                  have h1 : (4 : ZMod (3 ^ (N + 1))) ^ t.val = ((4 ^ t.val : ℕ) : ZMod (3 ^ (N + 1))) := by push_cast; rfl
                  rw [h1, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (Nat.succ_ne_zero N)), Nat.pow_mod]; simp
                have hne0 : (4 : ZMod (3 ^ (N + 1))) ^ t.val ≠ 0 := by intro h0; rw [h0, ZMod.val_zero] at h4m; omega
                have := congrArg (fun z : ZMod (3 ^ (N + 1)) => z.val % 3) htb_val
                rw [ZMod.neg_val] at this
                simp only [hne0, ↓reduceIte] at this
                rw [hu_mod3] at this
                have h3 : 3 ∣ 3 ^ (N + 1) := dvd_pow_self 3 (Nat.succ_ne_zero N)
                have hlt := ((4 : ZMod (3 ^ (N + 1))) ^ t.val).val_lt; omega
              · rfl
            subst hb_true; simp only [↓reduceIte] at htb_val
            have h3N_dvd : 3 ^ N ∣ 4 ^ t.val - 1 := by
              have hge : 1 ≤ 4 ^ t.val := Nat.one_le_pow _ _ (by decide)
              have hu1' : (4 : ZMod (3 ^ (N + 1))) ^ t.val - 1 = hxu.unit.inv * ((3 ^ N : ℕ) : ZMod (3 ^ (N + 1))) := by
                rwa [← htb_val] at hu1
              have hcast := congrArg (ZMod.castHom (by rw [pow_succ]; exact dvd_mul_right _ _) (ZMod (3 ^ N))) hu1'
              rw [map_sub, map_pow, map_ofNat, map_one, map_mul, map_natCast, ZMod.natCast_self, mul_zero] at hcast
              have h0 : ((4 ^ t.val - 1 : ℕ) : ZMod (3 ^ N)) = 0 := by
                rw [Nat.cast_sub hge, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]; exact hcast
              exact (ZMod.natCast_eq_zero_iff _ _).mp h0
            have ht_dvd : 3 ^ (N - 1) ∣ t.val := (three_pow_dvd_four_pow_sub_one_iff N hN1 t.val).mp h3N_dvd
            have hmu1 : dirChar3 N m u = 1 := by
              rw [← htb_val, dirChar3_four_pow]
              have hmt0 : m * (t.val : ZMod (3 ^ N)) = 0 := by
                have h1 : m * (t.val : ZMod (3 ^ N)) = ((m.val * t.val : ℕ) : ZMod (3 ^ N)) := by
                  conv_lhs => rw [← ZMod.natCast_zmod_val m]; rw [← Nat.cast_mul]
                rw [h1, ZMod.natCast_eq_zero_iff]
                rcases Nat.dvd_of_mod_eq_zero hm0 with ⟨a', ha'⟩
                rcases ht_dvd with ⟨c', hc'⟩
                refine ⟨a' * c', ?_⟩
                rw [ha', hc', show 3 ^ N = 3 * 3 ^ (N - 1) by conv_lhs => rw [show N = (N - 1) + 1 by omega, pow_succ']]
                ring
              rw [hmt0, char3_zero]
            rw [hux, dirChar3_mul, hmu1, mul_one]
          have hiter : ∀ n : ℕ, dirChar3 N m (a + (n : ZMod (3 ^ (N + 1))) * ((3 ^ N : ℕ) : ZMod (3 ^ (N + 1)))) =
              dirChar3 N m a := by
            intro n; induction n with
            | zero => simp
            | succ n ihn =>
              have hx_ne : (a + (n : ZMod (3 ^ (N + 1))) * ((3 ^ N : ℕ) : ZMod (3 ^ (N + 1)))).val % 3 ≠ 0 := by
                have h1 : a + (n : ZMod (3 ^ (N + 1))) * ((3 ^ N : ℕ) : ZMod (3 ^ (N + 1))) =
                    ((a.val + n * 3 ^ N : ℕ) : ZMod (3 ^ (N + 1))) := by
                  conv_lhs => rw [← ZMod.natCast_zmod_val a]
                  push_cast; rfl
                rw [h1, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (Nat.succ_ne_zero N))]
                have h3 : 3 ∣ 3 ^ N := dvd_pow_self 3 (by omega)
                rw [Nat.add_mod, Nat.mul_mod, Nat.mod_eq_zero_of_dvd h3, mul_zero, Nat.zero_mod, add_zero, Nat.mod_mod]
                exact ha
              rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, hstep _ hx_ne, ihn]
          rw [← ZMod.natCast_zmod_val q]; exact hiter q.val
        -- Show 1 + g4 * t = (1 + t) + q * 3^N since 3^N ∣ (4^{3^{N-1}} - 1)!
        have hg4_sub1 : ∃ u : ZMod (3 ^ (N + 1)), g4 - 1 = u * ((3 ^ N : ℕ) : ZMod (3 ^ (N + 1))) := by
          have hd : 3 ^ N ∣ 4 ^ (3 ^ (N - 1)) - 1 := by
            have := (four_pow_three_pow_sub_one_exact (N - 1)).1; rwa [Nat.sub_add_cancel hN1] at this
          rcases hd with ⟨u, hu⟩
          have hge : 1 ≤ 4 ^ (3 ^ (N - 1)) := Nat.one_le_pow _ _ (by decide)
          refine ⟨(u : ZMod (3 ^ (N + 1))), ?_⟩
          have h1 : ((4 ^ (3 ^ (N - 1)) - 1 : ℕ) : ZMod (3 ^ (N + 1))) =
              ((3 ^ N * u : ℕ) : ZMod (3 ^ (N + 1))) := by rw [hu]
          rw [Nat.cast_sub hge, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, Nat.cast_mul] at h1
          dsimp only [g4]; linear_combination h1
        have hshift_S1 : ∑ t ∈ S1, dirChar3 N k t * dirChar3 N (-(k + -l)) (1 + t) =
            dirChar3 N k g4 * ∑ t ∈ S1, dirChar3 N k t * dirChar3 N (-(k + -l)) (1 + t) := by
          rw [Finset.mul_sum]
          have hm_mul : ∀ a b : ZMod (3 ^ (N + 1)), (a * b).val % 3 = (a.val * b.val) % 3 := fun a b => by
            have h1 : a * b = ((a.val * b.val : ℕ) : ZMod (3 ^ (N + 1))) := by
              conv_lhs => rw [← ZMod.natCast_zmod_val a, ← ZMod.natCast_zmod_val b]; rw [← Nat.cast_mul]
            rw [h1, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (Nat.succ_ne_zero N))]
          refine (Finset.sum_bij (fun t _ => g4 * t) ?_ ?_ ?_ ?_).symm
          · intro t ht; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            rw [hm_mul, Nat.mul_mod, hg4_m1, (Finset.mem_filter.mp ht).2]
          · intro t₁ _ t₂ _ heq; exact hg4_u.mul_left_cancel heq
          · intro t ht
            have ht1 : t.val % 3 = 1 := (Finset.mem_filter.mp ht).2
            have hg4_inv_m : hg4_u.unit.inv.val % 3 = 1 := by
              have h1 : g4 * hg4_u.unit.inv = 1 := by have h := hg4_u.unit.val_inv; rwa [hg4_u.unit_spec] at h
              have hm := congrArg (fun z : ZMod (3 ^ (N + 1)) => z.val % 3) h1
              rw [hm_mul, Nat.mul_mod, hg4_m1, ZMod.val_one'' (by have : 3 ^ 1 ≤ 3 ^ (N + 1) := Nat.pow_le_pow_right (by decide) (by omega); omega)] at hm
              omega
            refine ⟨hg4_u.unit.inv * t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hm_mul, Nat.mul_mod, hg4_inv_m, ht1]⟩, ?_⟩
            rw [← mul_assoc, show g4 * hg4_u.unit.inv = 1 by
              have h := hg4_u.unit.val_inv; rwa [hg4_u.unit_spec] at h, one_mul]
          · intro t ht
            have ht1 : t.val % 3 = 1 := (Finset.mem_filter.mp ht).2
            have hm0 : (-(k + -l)).val % 3 = 0 := by
              by_cases hz : k + -l = 0
              · rw [hz, neg_zero, ZMod.val_zero]
              · rw [ZMod.neg_val]; simp only [hz, ↓reduceIte]
                have h3 : 3 ∣ 3 ^ N := dvd_pow_self 3 (by omega)
                have hlt := (k + -l).val_lt; omega
            rcases hg4_sub1 with ⟨u, hu⟩
            have h1pt_eq : dirChar3 N (-(k + -l)) (1 + g4 * t) = dirChar3 N (-(k + -l)) (1 + t) := by
              apply hchi_mod3N _ hm0 (1 + t) (1 + g4 * t) (by rw [hmod_add1]; omega)
              refine ⟨u * t, ?_⟩
              calc 1 + g4 * t = (1 + t) + (g4 - 1) * t := by ring
                _ = (1 + t) + (u * t) * ((3 ^ N : ℕ) : ZMod (3 ^ (N + 1))) := by rw [hu]; ring
            rw [dirChar3_mul, h1pt_eq]; ring
        have hne1 : dirChar3 N k g4 ≠ 1 := by
          dsimp only [g4]; rw [dirChar3_four_pow]; exact char3_mul_three_pow_ne_one N hN1 k hk
        have hprod0 : (dirChar3 N k g4 - 1) * ∑ t ∈ S1, dirChar3 N k t * dirChar3 N (-(k + -l)) (1 + t) = 0 := by
          linear_combination -hshift_S1
        exact (mul_eq_zero.mp hprod0).resolve_left (sub_ne_zero.mpr hne1)
      rw [hJ0, mul_zero]
  · -- (4) Exact ALL-N ≥ 2 fixed-point & 2-cycle splitting!
    intro N hN
    -- Helper: cardinality of {y : ZMod (3^N) | c * y = d} when c = 3^e * u (u unit mod 3^N, e ≤ N) and 3^e ∣ d!
    have hcard_mul_unit : ∀ (u d : ZMod (3 ^ N)), IsUnit u →
        (Finset.univ.filter (fun y : ZMod (3 ^ N) => u * y = d)).card = 1 := by
      intro u d hu
      have hset : Finset.univ.filter (fun y : ZMod (3 ^ N) => u * y = d) = {hu.unit.inv * d} := by
        ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        have hul : hu.unit.inv * u = 1 := by have h := hu.unit.inv_val; rwa [hu.unit_spec] at h
        have hur : u * hu.unit.inv = 1 := by have h := hu.unit.val_inv; rwa [hu.unit_spec] at h
        constructor
        · intro h; calc y = (hu.unit.inv * u) * y := by rw [hul, one_mul]
            _ = hu.unit.inv * (u * y) := by ring
            _ = hu.unit.inv * d := by rw [h]
        · rintro rfl; rw [← mul_assoc, hur, one_mul]
      rw [hset, Finset.card_singleton]
    have hcard_three_pow_mul : ∀ (e : ℕ), e ≤ N → ∀ (u d : ZMod (3 ^ N)), IsUnit u →
        (Finset.univ.filter (fun y : ZMod (3 ^ N) =>
          ((3 ^ e : ℕ) : ZMod (3 ^ N)) * (u * y + d) = 0)).card = 3 ^ e := by
      intro e he u d hu
      have hul : hu.unit.inv * u = 1 := by have h := hu.unit.inv_val; rwa [hu.unit_spec] at h
      have hur : u * hu.unit.inv = 1 := by have h := hu.unit.val_inv; rwa [hu.unit_spec] at h
      -- Bijection with Fin (3 ^ e) via j ↦ u⁻¹ * (j * 3^{N - e} - d)!
      have hpow : 3 ^ N = 3 ^ e * 3 ^ (N - e) := by rw [← pow_add, Nat.add_sub_of_le he]
      have hcard : (Finset.univ.filter (fun y : ZMod (3 ^ N) =>
          ((3 ^ e : ℕ) : ZMod (3 ^ N)) * (u * y + d) = 0)).card = (Finset.univ : Finset (Fin (3 ^ e))).card := by
        refine (Finset.card_bij
          (fun (j : Fin (3 ^ e)) _ => hu.unit.inv * (((j.val * 3 ^ (N - e) : ℕ) : ZMod (3 ^ N)) - d))
          ?_ ?_ ?_).symm
        · intro j _
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rw [← mul_assoc, hur, one_mul, sub_add_cancel, ← Nat.cast_mul]
          apply (ZMod.natCast_eq_zero_iff _ _).mpr
          refine ⟨j.val, ?_⟩; rw [hpow]; ring
        · intro j₁ _ j₂ _ heq
          have h1 := congrArg (fun z => u * z + d) heq
          simp only [← mul_assoc, hur, one_mul, sub_add_cancel] at h1
          have hlt1 : j₁.val * 3 ^ (N - e) < 3 ^ N := by
            rw [hpow]; exact Nat.mul_lt_mul_of_pos_right j₁.isLt (three_pow_pos (N - e))
          have hlt2 : j₂.val * 3 ^ (N - e) < 3 ^ N := by
            rw [hpow]; exact Nat.mul_lt_mul_of_pos_right j₂.isLt (three_pow_pos (N - e))
          have hv := congrArg ZMod.val h1
          rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hv
          exact Fin.ext (Nat.eq_of_mul_eq_mul_right (three_pow_pos (N - e)) hv)
        · intro y hy
          have h0 : ((3 ^ e : ℕ) : ZMod (3 ^ N)) * (u * y + d) = 0 := (Finset.mem_filter.mp hy).2
          have h0' : ((3 ^ e * (u * y + d).val : ℕ) : ZMod (3 ^ N)) = 0 := by
            rwa [Nat.cast_mul, ZMod.natCast_zmod_val]
          have hdvd := (ZMod.natCast_eq_zero_iff _ _).mp h0'
          have hdvd' : 3 ^ e * 3 ^ (N - e) ∣ 3 ^ e * (u * y + d).val := by simpa only [hpow] using hdvd
          have hdvd2 : 3 ^ (N - e) ∣ (u * y + d).val := (Nat.mul_dvd_mul_iff_left (three_pow_pos e)).mp hdvd'
          rcases hdvd2 with ⟨q, hq⟩
          have hq_lt : q < 3 ^ e := by
            have hlt : (u * y + d).val < 3 ^ e * 3 ^ (N - e) := by simpa only [hpow] using (u * y + d).val_lt
            rw [hq] at hlt
            have : 3 ^ (N - e) * q < 3 ^ (N - e) * 3 ^ e := by linarith
            exact Nat.lt_of_mul_lt_mul_left this
          refine ⟨⟨q, hq_lt⟩, Finset.mem_univ _, ?_⟩
          have hq_eq : ((q * 3 ^ (N - e) : ℕ) : ZMod (3 ^ N)) = u * y + d := by
            rw [mul_comm, ← hq, ZMod.natCast_zmod_val]
          rw [hq_eq, add_sub_cancel_right, ← mul_assoc, hul, one_mul]
      rw [hcard, Finset.card_univ, Fintype.card_fin]
    have h7u : IsUnit (7 : ZMod (3 ^ N)) := by
      simpa using (ZMod.isUnit_iff_coprime 7 (3 ^ N)).mpr ((by decide : Nat.Coprime 7 3).pow_right N)
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro v_min hv
      have hv_cases : v_min = 0 ∨ v_min = 1 ∨ v_min = 2 := by omega
      rcases hv_cases with rfl | rfl | rfl
      · have hfilt : Finset.univ.filter (fun y : ZMod (3 ^ N) => piMap 0 N y = y) =
            Finset.univ.filter (fun y : ZMod (3 ^ N) => (7 : ZMod (3 ^ N)) * y = -3) := by
          ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; unfold piMap; simp only [↓reduceIte]
          exact ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩
        rw [hfilt]; exact hcard_mul_unit 7 (-3) h7u
      · have hfilt : Finset.univ.filter (fun y : ZMod (3 ^ N) => piMap 1 N y = y) =
            Finset.univ.filter (fun y : ZMod (3 ^ N) => (1 : ZMod (3 ^ N)) * y = -1) := by
          ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; unfold piMap; simp only [one_ne_zero, ↓reduceIte]
          exact ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩
        rw [hfilt]; exact hcard_mul_unit 1 (-1) isUnit_one
      · have hfilt : Finset.univ.filter (fun y : ZMod (3 ^ N) => piMap 2 N y = y) =
            Finset.univ.filter (fun y : ZMod (3 ^ N) => (7 : ZMod (3 ^ N)) * y = -5) := by
          ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; unfold piMap
          simp only [OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte]
          exact ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩
        rw [hfilt]; exact hcard_mul_unit 7 (-5) h7u
    · -- TRUE: piMap 1 (piMap 1 y) = y ↔ 3 * (1 * y + 1) = 0 ⇒ card = 3^1 = 3!
      have hfilt : Finset.univ.filter (fun y : ZMod (3 ^ N) => piMap 1 N (piMap 1 N y) = y) =
          Finset.univ.filter (fun y : ZMod (3 ^ N) => ((3 ^ 1 : ℕ) : ZMod (3 ^ N)) * ((1 : ZMod (3 ^ N)) * y + 1) = 0) := by
        ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; unfold piMap
        simp only [one_ne_zero, ↓reduceIte, pow_one, Nat.cast_ofNat]
        exact ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩
      rw [hfilt]; simpa using hcard_three_pow_mul 1 (by omega) 1 1 isUnit_one
    · -- SHIFT: piMap 0 (piMap 0 y) = y ↔ 9 * (7 * y + 3) = 0 ⇒ card = 3^2 = 9!
      have hfilt : Finset.univ.filter (fun y : ZMod (3 ^ N) => piMap 0 N (piMap 0 N y) = y) =
          Finset.univ.filter (fun y : ZMod (3 ^ N) => ((3 ^ 2 : ℕ) : ZMod (3 ^ N)) * ((7 : ZMod (3 ^ N)) * y + 3) = 0) := by
        ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; unfold piMap
        simp only [↓reduceIte, show 3 ^ 2 = 9 by decide, Nat.cast_ofNat]
        exact ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩
      rw [hfilt]; simpa using hcard_three_pow_mul 2 hN 7 3 h7u
    · -- V ≥ 2: piMap 2 (piMap 2 y) = y ↔ 9 * (7 * y + 5) = 0 ⇒ card = 3^2 = 9!
      have hfilt : Finset.univ.filter (fun y : ZMod (3 ^ N) => piMap 2 N (piMap 2 N y) = y) =
          Finset.univ.filter (fun y : ZMod (3 ^ N) => ((3 ^ 2 : ℕ) : ZMod (3 ^ N)) * ((7 : ZMod (3 ^ N)) * y + 5) = 0) := by
        ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; unfold piMap
        simp only [OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte, show 3 ^ 2 = 9 by decide, Nat.cast_ofNat]
        exact ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩
      rw [hfilt]; simpa using hcard_three_pow_mul 2 hN 7 5 h7u

/-!
## Section 3: `[LK1]` + `[LL1]` + `[LM1]` Exact `2×2` `3`-Adic Fourier Core `↔` Bulk `L^2` Energy Flux,
## Exact All-`N` Non-Wrapping `L^2` Norms (`(1+√17)/8` vs `1/2` vs `0`) & Exact `2×` Matrix Wrapping Doubling Law,
## and Exact `2×2` Dressed-Interference Perron–Frobenius Lyapunov Phase Transition
-/

/-- Orthogonal Fourier projection onto a frequency subset `S ⊆ ZMod (3 ^ N)`. -/
noncomputable def fourierProj (N : ℕ) (S : Finset (ZMod (3 ^ N))) (f : ZMod (3 ^ N) → ℂ) : ZMod (3 ^ N) → ℂ :=
  idft3 N (fun k => if k ∈ S then dft3 N f k else 0)

/-- Spectral `L^2` energy restricted to a frequency subset `S ⊆ ZMod (3 ^ N)`: `∑_{k ∈ S} ‖dft3 N f k‖^2`. -/
noncomputable def spectralEnergyOn (N : ℕ) (S : Finset (ZMod (3 ^ N))) (f : ZMod (3 ^ N) → ℂ) : ℝ :=
  ∑ k ∈ S, ‖dft3 N f k‖ ^ 2

/-- Core-Bulk Fourier cross-interference `2 Re ∑_{k ∈ S} dft3(g₁)(k) * conj(dft3(g₂)(k))`. -/
noncomputable def spectralCrossOn (N : ℕ) (S : Finset (ZMod (3 ^ N)))
    (g₁ g₂ : ZMod (3 ^ N) → ℂ) : ℝ :=
  2 * ∑ k ∈ S, (dft3 N g₁ k * starRingEnd ℂ (dft3 N g₂ k)).re

/-- First-pass non-wrapping (`2^{v_min + s} < 3` and `2^{v_min + s} ∣ k`) bulk-to-core operator on signed `ℤ`
core frequencies (`k ∈ ℤ`) applied to a `3`-adic Fourier spectrum `F : ZMod (3 ^ N) → ℂ` restricted to bulk `B_N`. -/
noncomputable def bulkToCoreNW (v_min N : ℕ) (B_N : Finset (ZMod (3 ^ N)))
    (F : ZMod (3 ^ N) → ℂ) (k : ℤ) : ℂ :=
  let term (s : ℕ) : ℂ :=
    let v := v_min + s
    if (2 ^ v < 3) ∧ (((2 ^ v : ℕ) : ℤ) ∣ k) then
      let mZ : ℤ := k / ((2 ^ v : ℕ) : ℤ)
      let mN : ZMod (3 ^ N) := (mZ : ZMod (3 ^ N))
      let mN1 : ZMod (3 ^ (N + 1)) := (mZ : ZMod (3 ^ (N + 1)))
      if mN ∈ B_N then (1 / 2 : ℂ) ^ (s + 1) * char3 (N + 1) (-mN1) * F mN else 0
    else 0
  term 0 + term 1

/-- Exact infinite-series folded wrapping bulk-to-core operator `ℒ̂_w^{(v_min)}` matching
`ℒ̂_nw^{(v_min)} + ℒ̂_w^{(v_min)} = (P_core ℒ̂_{v_min} P_bulk)` identically on signed `ℤ` frequencies!
For every `s ∈ {0, ..., 2 * 3^N - 1}`: if `s` is a first-pass non-wrapping branch (`2^{v_min+s} < 3 ∧ 2^{v_min+s} ∣ k`),
its periodic wrap-around tail (`m ≥ 1`) carries weight `(1/2)^{s+1} * (2^{-(2*3^N)}) / (1 - 2^{-(2*3^N)})`;
otherwise the full geometric weight is `(1/2)^{s+1} / (1 - 2^{-(2*3^N)})`! -/
noncomputable def bulkToCoreW (v_min N : ℕ) (B_N : Finset (ZMod (3 ^ N)))
    (F : ZMod (3 ^ N) → ℂ) (k : ℤ) : ℂ :=
  let per := 2 * 3 ^ N
  let qP : ℂ := (1 / 2 : ℂ) ^ per
  ∑ s ∈ Finset.range per,
    let v := v_min + s
    let km : ZMod (3 ^ (N + 1)) := (k : ZMod (3 ^ (N + 1))) * inv2Z (N + 1) ^ v
    let kin : ZMod (3 ^ N) := ((km.val : ℕ) : ZMod (3 ^ N))
    if kin ∈ B_N then
      let wt : ℂ :=
        if (2 ^ v < 3) ∧ (((2 ^ v : ℕ) : ℤ) ∣ k) then
          (1 / 2 : ℂ) ^ (s + 1) * qP * (1 - qP)⁻¹
        else
          (1 / 2 : ℂ) ^ (s + 1) * (1 - qP)⁻¹
      wt * char3 (N + 1) (-km) * F kin
    else 0

private lemma syrStepLC_add (v_min N : ℕ) (f₁ f₂ : ZMod (3 ^ N) → ℂ) :
    syrStepLC v_min N (fun x => f₁ x + f₂ x) = fun y => syrStepLC v_min N f₁ y + syrStepLC v_min N f₂ y := by
  funext y; unfold syrStepLC liftEC resolventFC
  have hres : ∀ x : ZMod (3 ^ N),
      (1 - (1 / 4 : ℂ) ^ (3 ^ N))⁻¹ * ∑ r ∈ Finset.range (3 ^ N), (1 / 4 : ℂ) ^ r * (f₁ ((t4Map N)^[r] x) + f₂ ((t4Map N)^[r] x)) =
        ((1 - (1 / 4 : ℂ) ^ (3 ^ N))⁻¹ * ∑ r ∈ Finset.range (3 ^ N), (1 / 4 : ℂ) ^ r * f₁ ((t4Map N)^[r] x)) +
        ((1 - (1 / 4 : ℂ) ^ (3 ^ N))⁻¹ * ∑ r ∈ Finset.range (3 ^ N), (1 / 4 : ℂ) ^ r * f₂ ((t4Map N)^[r] x)) := by
    intro x
    have h1 : ∑ r ∈ Finset.range (3 ^ N), (1 / 4 : ℂ) ^ r * (f₁ ((t4Map N)^[r] x) + f₂ ((t4Map N)^[r] x)) =
        (∑ r ∈ Finset.range (3 ^ N), (1 / 4 : ℂ) ^ r * f₁ ((t4Map N)^[r] x)) +
        (∑ r ∈ Finset.range (3 ^ N), (1 / 4 : ℂ) ^ r * f₂ ((t4Map N)^[r] x)) := by
      rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro r _; ring
    rw [h1, mul_add]
  simp_rw [hres]; split_ifs <;> ring

private lemma dft3_add (N : ℕ) (f₁ f₂ : ZMod (3 ^ N) → ℂ) (k : ZMod (3 ^ N)) :
    dft3 N (fun x => f₁ x + f₂ x) k = dft3 N f₁ k + dft3 N f₂ k := by
  unfold dft3
  have h1 : ∑ x : ZMod (3 ^ N), (f₁ x + f₂ x) * char3 N (-(k * x)) =
      (∑ x : ZMod (3 ^ N), f₁ x * char3 N (-(k * x))) +
      (∑ x : ZMod (3 ^ N), f₂ x * char3 N (-(k * x))) := by
    rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro x _; ring
  rw [h1, mul_add]

private lemma liftEC_branchEmb_zero (v_min N : ℕ) (f : ZMod (3 ^ N) → ℂ) (x : ZMod (3 ^ N)) :
    liftEC v_min N f (branchEmb v_min N 0 x) = (3 / 2 : ℂ) * f x := by
  set y := branchEmb v_min N 0 x
  rcases branchEmb_mod3_zero v_min N x with ⟨hm1, hne0⟩
  change (2 ^ v_min * y.val) % 3 = 1 at hm1
  change y.val % 3 ≠ 0 at hne0
  have hmul : (2 : ZMod (3 ^ (N + 1))) ^ v_min * y = ((3 * x.val + 1 : ℕ) : ZMod (3 ^ (N + 1))) := by
    simpa using two_pow_mul_branchEmb v_min N 0 x
  have hsub : ((2 : ZMod (3 ^ (N + 1))) ^ v_min * y - 1).val = 3 * x.val := by
    rw [hmul, show ((3 * x.val + 1 : ℕ) : ZMod (3 ^ (N + 1))) - 1 = ((3 * x.val : ℕ) : ZMod (3 ^ (N + 1))) by
      push_cast; ring, ZMod.val_natCast, Nat.mod_eq_of_lt (by have := branchEmb_val_lt N x; omega)]
  unfold liftEC; simp only [hne0, hm1, ↓reduceIte]
  rw [hsub, Nat.mul_div_right _ (by decide), ZMod.natCast_zmod_val]

private lemma liftEC_branchEmb_one (v_min N : ℕ) (f : ZMod (3 ^ N) → ℂ) (x : ZMod (3 ^ N)) :
    liftEC v_min N f (branchEmb v_min N 1 x) = (3 / 4 : ℂ) * f x := by
  set y := branchEmb v_min N 1 x
  rcases branchEmb_mod3_one v_min N x with ⟨hm2, hne0⟩
  change (2 ^ v_min * y.val) % 3 = 2 at hm2
  change y.val % 3 ≠ 0 at hne0
  have hmul : (2 : ZMod (3 ^ (N + 1))) ^ (v_min + 1) * y = ((3 * x.val + 1 : ℕ) : ZMod (3 ^ (N + 1))) := by
    simpa using two_pow_mul_branchEmb v_min N 1 x
  have hsub : ((2 : ZMod (3 ^ (N + 1))) ^ (v_min + 1) * y - 1).val = 3 * x.val := by
    rw [hmul, show ((3 * x.val + 1 : ℕ) : ZMod (3 ^ (N + 1))) - 1 = ((3 * x.val : ℕ) : ZMod (3 ^ (N + 1))) by
      push_cast; ring, ZMod.val_natCast, Nat.mod_eq_of_lt (by have := branchEmb_val_lt N x; omega)]
  unfold liftEC
  have hne1 : (2 ^ v_min * y.val) % 3 ≠ 1 := by omega
  simp only [hne0, hne1, ↓reduceIte]
  rw [hsub, Nat.mul_div_right _ (by decide), ZMod.natCast_zmod_val]

private lemma liftEC_l2_isometry (v_min N : ℕ) (u : ZMod (3 ^ N) → ℂ) :
    (3 ^ (N + 1) : ℝ)⁻¹ * ∑ y : ZMod (3 ^ (N + 1)), ‖liftEC v_min N u y‖ ^ 2 =
      (15 / 16 : ℝ) * ((3 ^ N : ℝ)⁻¹ * ∑ x : ZMod (3 ^ N), ‖u x‖ ^ 2) := by
  rw [sum_branch_decomp v_min N (fun y => ‖liftEC v_min N u y‖ ^ 2)
    (fun y h0 => by unfold liftEC; simp [h0])]
  simp_rw [liftEC_branchEmb_zero, liftEC_branchEmb_one, norm_mul, mul_pow]
  have h32 : ‖(3 / 2 : ℂ)‖ = 3 / 2 := by norm_num
  have h34 : ‖(3 / 4 : ℂ)‖ = 3 / 4 := by norm_num
  simp_rw [h32, h34, ← Finset.mul_sum]
  rw [pow_succ' (3 : ℝ) N]
  have h3ne : (3 ^ N : ℝ) ≠ 0 := by positivity
  field_simp [h3ne]; ring

private lemma resolventFC_eq (N : ℕ) (f : ZMod (3 ^ N) → ℂ) (x : ZMod (3 ^ N)) :
    resolventFC N f x - (1 / 4 : ℂ) * resolventFC N f (t4Map N x) = f x := by
  unfold resolventFC
  have hne : (1 - (1 / 4 : ℂ) ^ (3 ^ N)) ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    have hlt : (1 / 4 : ℝ) ^ (3 ^ N) < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (Nat.ne_of_gt (three_pow_pos N))
    have hc : (1 - (1 / 4 : ℂ) ^ (3 ^ N)).re = 1 - (1 / 4 : ℝ) ^ (3 ^ N) := by
      have : (1 - (1 / 4 : ℂ) ^ (3 ^ N)) = ((1 - (1 / 4 : ℝ) ^ (3 ^ N) : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.ofReal_re]
    rw [hc, Complex.zero_re] at hre; linarith
  have hshift : (1 / 4 : ℂ) * ∑ r ∈ Finset.range (3 ^ N), (1 / 4 : ℂ) ^ r * f ((t4Map N)^[r] (t4Map N x)) =
      ∑ r ∈ Finset.range (3 ^ N), (1 / 4 : ℂ) ^ (r + 1) * f ((t4Map N)^[r + 1] x) := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro r _
    rw [← Function.iterate_succ_apply, pow_succ']; ring
  have htel : (∑ r ∈ Finset.range (3 ^ N), (1 / 4 : ℂ) ^ r * f ((t4Map N)^[r] x)) -
      (∑ r ∈ Finset.range (3 ^ N), (1 / 4 : ℂ) ^ (r + 1) * f ((t4Map N)^[r + 1] x)) =
      (1 - (1 / 4 : ℂ) ^ (3 ^ N)) * f x := by
    have hM := Finset.sum_range_succ (fun r => (1 / 4 : ℂ) ^ r * f ((t4Map N)^[r] x)) (3 ^ N)
    have hM' := Finset.sum_range_succ' (fun r => (1 / 4 : ℂ) ^ r * f ((t4Map N)^[r] x)) (3 ^ N)
    rw [t4Map_iterate_three_pow] at hM
    simp only [pow_zero, one_mul, Function.iterate_zero_apply] at hM'
    linear_combination hM' - hM
  calc
    (1 - (1 / 4 : ℂ) ^ (3 ^ N))⁻¹ * ∑ r ∈ Finset.range (3 ^ N), (1 / 4 : ℂ) ^ r * f ((t4Map N)^[r] x) -
      (1 / 4 : ℂ) * ((1 - (1 / 4 : ℂ) ^ (3 ^ N))⁻¹ * ∑ r ∈ Finset.range (3 ^ N), (1 / 4 : ℂ) ^ r * f ((t4Map N)^[r] (t4Map N x)))
        = (1 - (1 / 4 : ℂ) ^ (3 ^ N))⁻¹ *
            ((∑ r ∈ Finset.range (3 ^ N), (1 / 4 : ℂ) ^ r * f ((t4Map N)^[r] x)) -
              (1 / 4 : ℂ) * ∑ r ∈ Finset.range (3 ^ N), (1 / 4 : ℂ) ^ r * f ((t4Map N)^[r] (t4Map N x))) := by ring
    _ = (1 - (1 / 4 : ℂ) ^ (3 ^ N))⁻¹ * ((1 - (1 / 4 : ℂ) ^ (3 ^ N)) * f x) := by rw [hshift, htel]
    _ = f x := inv_mul_cancel_left₀ hne (f x)

private lemma resolventFC_l2_sandwich (N : ℕ) (f : ZMod (3 ^ N) → ℂ) :
    (16 / 25 : ℝ) * ∑ x : ZMod (3 ^ N), ‖f x‖ ^ 2 ≤ ∑ x : ZMod (3 ^ N), ‖resolventFC N f x‖ ^ 2 ∧
    ∑ x : ZMod (3 ^ N), ‖resolventFC N f x‖ ^ 2 ≤ (16 / 9 : ℝ) * ∑ x : ZMod (3 ^ N), ‖f x‖ ^ 2 := by
  set u := resolventFC N f
  have hbij : ∑ x : ZMod (3 ^ N), ‖u (t4Map N x)‖ ^ 2 = ∑ x : ZMod (3 ^ N), ‖u x‖ ^ 2 :=
    Fintype.sum_bijective (t4Map N) (t4Map_bijective N) _ _ (fun _ => rfl)
  have hcs : ∑ x : ZMod (3 ^ N), ‖u x‖ * ‖u (t4Map N x)‖ ≤ ∑ x : ZMod (3 ^ N), ‖u x‖ ^ 2 := by
    have h1 : ∑ x : ZMod (3 ^ N), ‖u x‖ * ‖u (t4Map N x)‖ ≤
        ∑ x : ZMod (3 ^ N), ((‖u x‖ ^ 2 + ‖u (t4Map N x)‖ ^ 2) / 2) := by
      apply Finset.sum_le_sum; intro x _; nlinarith [sq_nonneg (‖u x‖ - ‖u (t4Map N x)‖)]
    have h2 : ∑ x : ZMod (3 ^ N), ((‖u x‖ ^ 2 + ‖u (t4Map N x)‖ ^ 2) / 2) =
        ((∑ x : ZMod (3 ^ N), ‖u x‖ ^ 2) + (∑ x : ZMod (3 ^ N), ‖u (t4Map N x)‖ ^ 2)) / 2 := by
      rw [← Finset.sum_div, Finset.sum_add_distrib]
    rw [h2, hbij] at h1; linarith
  -- Upper bound on ‖f‖^2: ‖u - (1/4) Tu‖ ≤ ‖u‖ + (1/4) ‖Tu‖ ⇒ ‖f‖^2 ≤ (25/16) ‖u‖^2!
  have hup_f : ∑ x : ZMod (3 ^ N), ‖f x‖ ^ 2 ≤ (25 / 16 : ℝ) * ∑ x : ZMod (3 ^ N), ‖u x‖ ^ 2 := by
    have hpt : ∀ x : ZMod (3 ^ N), ‖f x‖ ^ 2 ≤ ‖u x‖ ^ 2 + (1 / 2 : ℝ) * (‖u x‖ * ‖u (t4Map N x)‖) + (1 / 16 : ℝ) * ‖u (t4Map N x)‖ ^ 2 := by
      intro x
      have htri : ‖f x‖ ≤ ‖u x‖ + (1 / 4 : ℝ) * ‖u (t4Map N x)‖ := by
        rw [← resolventFC_eq N f x]
        calc ‖u x - (1 / 4 : ℂ) * u (t4Map N x)‖ ≤ ‖u x‖ + ‖(1 / 4 : ℂ) * u (t4Map N x)‖ := norm_sub_le _ _
          _ = ‖u x‖ + (1 / 4 : ℝ) * ‖u (t4Map N x)‖ := by rw [norm_mul]; norm_num
      have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith
    calc
      ∑ x : ZMod (3 ^ N), ‖f x‖ ^ 2
          ≤ ∑ x : ZMod (3 ^ N), (‖u x‖ ^ 2 + (1 / 2 : ℝ) * (‖u x‖ * ‖u (t4Map N x)‖) + (1 / 16 : ℝ) * ‖u (t4Map N x)‖ ^ 2) :=
            Finset.sum_le_sum fun x _ => hpt x
      _ = (∑ x, ‖u x‖ ^ 2) + (1 / 2 : ℝ) * (∑ x, ‖u x‖ * ‖u (t4Map N x)‖) + (1 / 16 : ℝ) * (∑ x, ‖u (t4Map N x)‖ ^ 2) := by
            simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ (25 / 16 : ℝ) * ∑ x, ‖u x‖ ^ 2 := by rw [hbij]; linarith
  -- Lower bound on ‖f‖^2: ‖u‖ - (1/4) ‖Tu‖ ≤ ‖f‖ ⇒ (‖u‖ - (1/4) ‖Tu‖)^2 ≤ ‖f‖^2 ⇒ (9/16) ‖u‖^2 ≤ ‖f‖^2!
  have hlo_f : (9 / 16 : ℝ) * ∑ x : ZMod (3 ^ N), ‖u x‖ ^ 2 ≤ ∑ x : ZMod (3 ^ N), ‖f x‖ ^ 2 := by
    have hpt : ∀ x : ZMod (3 ^ N), ‖u x‖ ^ 2 - (1 / 2 : ℝ) * (‖u x‖ * ‖u (t4Map N x)‖) + (1 / 16 : ℝ) * ‖u (t4Map N x)‖ ^ 2 ≤ ‖f x‖ ^ 2 := by
      intro x
      have htri : |‖u x‖ - (1 / 4 : ℝ) * ‖u (t4Map N x)‖| ≤ ‖f x‖ := by
        rw [← resolventFC_eq N f x]
        have h := abs_norm_sub_norm_le (u x) ((1 / 4 : ℂ) * u (t4Map N x))
        rwa [norm_mul, show ‖(1 / 4 : ℂ)‖ = 1 / 4 by norm_num] at h
      have hsq := pow_le_pow_left₀ (abs_nonneg _) htri 2
      rw [sq_abs] at hsq
      nlinarith
    have hsum := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hpt x
    have hlhs : ∑ x : ZMod (3 ^ N), (‖u x‖ ^ 2 - (1 / 2 : ℝ) * (‖u x‖ * ‖u (t4Map N x)‖) + (1 / 16 : ℝ) * ‖u (t4Map N x)‖ ^ 2) =
        (∑ x, ‖u x‖ ^ 2) - (1 / 2 : ℝ) * (∑ x, ‖u x‖ * ‖u (t4Map N x)‖) + (1 / 16 : ℝ) * (∑ x, ‖u (t4Map N x)‖ ^ 2) := by
      simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hlhs, hbij] at hsum; linarith
  constructor <;> linarith

/-- Helper: `2^{2 * 3^N} = 1` in `ZMod (3 ^ (N + 1))` (`φ(3^{N+1}) = 2 * 3^N`). -/
private lemma two_pow_two_three_pow_eq_one (N : ℕ) :
    (2 : ZMod (3 ^ (N + 1))) ^ (2 * 3 ^ N) = 1 := by
  have h4 : (2 : ZMod (3 ^ (N + 1))) ^ (2 * 3 ^ N) = (4 : ZMod (3 ^ (N + 1))) ^ (3 ^ N) := by
    rw [pow_mul]; norm_num
  rw [h4]
  have hd := (four_pow_three_pow_sub_one_exact N).1
  have hge : 1 ≤ 4 ^ (3 ^ N) := Nat.one_le_pow _ _ (by decide)
  have h0 : ((4 ^ (3 ^ N) - 1 : ℕ) : ZMod (3 ^ (N + 1))) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  rw [Nat.cast_sub hge, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at h0
  exact sub_eq_zero.mp h0

private lemma inv2Z_pow_two_three_pow_eq_one (N : ℕ) :
    inv2Z (N + 1) ^ (2 * 3 ^ N) = 1 := by
  have h2u : IsUnit ((2 : ZMod (3 ^ (N + 1))) ^ (2 * 3 ^ N)) := (isUnit_two_zmod (N + 1)).pow _
  apply h2u.mul_left_cancel
  rw [← mul_pow, two_mul_inv2Z, one_pow, mul_one, two_pow_two_three_pow_eq_one]

/-- Helper: exact `2×2` upper-triangular block `[[1/2, 0], [1/4, 1/2]]` `L^2` norm equals `(1 + √17) / 8`! -/
private lemma block_two_by_two_l2_bound (a b : ℂ) :
    ‖(1 / 2 : ℂ) * a‖ ^ 2 + ‖(1 / 4 : ℂ) * a + (1 / 2 : ℂ) * b‖ ^ 2 ≤
      ((1 + Real.sqrt 17) / 8) ^ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  have hsq17 : (Real.sqrt 17) ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  have hlam : ((1 + Real.sqrt 17) / 8) ^ 2 = (9 + Real.sqrt 17) / 32 := by nlinarith
  rw [hlam]
  have h1 : ‖(1 / 2 : ℂ) * a‖ ^ 2 = (1 / 4 : ℝ) * ‖a‖ ^ 2 := by rw [norm_mul]; norm_num; ring
  have h2 : ‖(1 / 4 : ℂ) * a + (1 / 2 : ℂ) * b‖ ^ 2 ≤ ((1 / 4 : ℝ) * ‖a‖ + (1 / 2 : ℝ) * ‖b‖) ^ 2 := by
    have htri : ‖(1 / 4 : ℂ) * a + (1 / 2 : ℂ) * b‖ ≤ (1 / 4 : ℝ) * ‖a‖ + (1 / 2 : ℝ) * ‖b‖ := by
      calc ‖(1 / 4 : ℂ) * a + (1 / 2 : ℂ) * b‖ ≤ ‖(1 / 4 : ℂ) * a‖ + ‖(1 / 2 : ℂ) * b‖ := norm_add_le _ _
        _ = (1 / 4 : ℝ) * ‖a‖ + (1 / 2 : ℝ) * ‖b‖ := by rw [norm_mul, norm_mul]; norm_num
    exact pow_le_pow_left₀ (norm_nonneg _) htri 2
  -- ((9 + √17)/32) * (x^2 + y^2) - ((5/16) x^2 + (1/4) x y + (1/4) y^2)
  --   = (1/32) * ((√17 - 1) x^2 - 8 x y + (1 + √17) y^2)
  --   = (1 / (32 * (√17 - 1))) * ((√17 - 1) x - 4 y)^2 ≥ 0!! (since (√17 - 1)(√17 + 1) = 16 = 4^2!)
  have hs17_pos : 0 < Real.sqrt 17 - 1 := by
    have : (1 : ℝ) < Real.sqrt 17 := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hquad : 0 ≤ (Real.sqrt 17 - 1) * ‖a‖ ^ 2 - 8 * ‖a‖ * ‖b‖ + (Real.sqrt 17 + 1) * ‖b‖ ^ 2 := by
    have hmul : (Real.sqrt 17 - 1) * ((Real.sqrt 17 - 1) * ‖a‖ ^ 2 - 8 * ‖a‖ * ‖b‖ + (Real.sqrt 17 + 1) * ‖b‖ ^ 2) =
        ((Real.sqrt 17 - 1) * ‖a‖ - 4 * ‖b‖) ^ 2 := by nlinarith
    nlinarith [sq_nonneg ((Real.sqrt 17 - 1) * ‖a‖ - 4 * ‖b‖)]
  nlinarith

/-- **Theorem 3.1 (`[LK1]` + `[LL1]` + `[LM1]`): Exact `2×2` `3`-Adic Fourier Core `↔` Bulk `L^2` Energy Flux,
Exact All-`N` Non-Wrapping `L^2` Operator Norms (`(1 + √17)/8` vs `1/2` vs `0`) & Exact `2×` Matrix Wrapping Doubling Law
(`ℒ̂_w^{(TRUE)} = 2 · ℒ̂_w^{(SHIFT)}`), and Exact `2×2` Dressed-Interference Perron–Frobenius Lyapunov Phase Transition**:
1. **Exact All-`N` Orthogonal Core/Bulk `2×2` `L^2` Energy Flux & Total-Energy Transfer Sandwich**:
   `f = P_core f + P_bulk f`, `E_tot(f) = E_core(f) + E_bulk(f)`, exact `2×2` flux + interference identities
   `E_core(ℒ f) = E_{c→c} + E_{b→c} + Cross_core` and `E_bulk(ℒ f) = E_{c→b} + E_{b→b} + Cross_bulk`,
   exact `E_{v_min}` isometry `E_tot(E_{v_min} u) = (15/16) E_tot(u)`, and universal `L^2` sandwich
   `(3/5) E_tot(f) ≤ E_tot(ℒ_{v_min} f) ≤ (5/3) E_tot(f)`;
2. **Exact All-`N` Non-Wrapping vs Wrapping Inward-Pull Trichotomy & Coherent Phase Bound (`[LL1A]`)**:
   For `ε ∈ (0, 1/6]` and `0 < |k| < ε · 3^{N+1}`:
   - `SHIFT (v_min = 0)`: `s ∈ {0, 1}` pull bulk into core (`3×`, `3/2×`, total weight `3/4`), `∀ s ≥ 2` strictly inside core (`≤ (3/4) ε`);
   - `TRUE (v_min = 1)`: ONLY `s = 0` (`2 ∣ k`, weight `1/2`) pulls bulk into core (`0` for odd `k`, `∀ s ≥ 1` strictly inside core);
   - `V ≥ 2 (v_min ≥ 2)`: **EXACT `0`** non-wrapping bulk-to-core transfer (`∀ s ≥ 0`, `≤ (3/4) ε < ε`);
   - Coherent near-`+1` phase bound: `‖char3 (N + 1) (-m) - 1‖ ≤ 2 π ε` for all `|m| ≤ 3 ε · 3^N`;
3. **Exact All-`N` Closed-Form Non-Wrapping Norms & Exact `2×` Matrix Wrapping Doubling Law (`[LM1]`)**:
   - **Exact `2×` Matrix Wrapping Doubling Identity (`∀ N ≥ 1, ∀ B_N, ∀ F, ∀ k : ℤ`)**:
     **`bulkToCoreW 1 N B_N F k = 2 * bulkToCoreW 0 N B_N F k`** IDENTICALLY!
   - **Exact Universal `L^2` Operator-Norm Trichotomy**:
     * **`V ≥ 2` (`v_min ≥ 2`)**: `bulkToCoreNW v_min N B_N F k = 0` identically (`‖ℒ̂_{nw}‖ = 0`)!
     * **`TRUE` (`v_min = 1`)**: for any finite `K_c ⊆ ℤ` with pairwise distinct mod-`3^N` halves `{k/2 : 2 ∣ k, k ∈ K_c}`,
       `∑_{k ∈ K_c} ‖bulkToCoreNW 1 N B_N F k‖^2 ≤ (1/2)^2 · ∑_{m ∈ B_N} ‖F m‖^2` (sharp: attained with `=` by any single bulk `m_0` with `2 m_0 ∈ K_c`)!
     * **`SHIFT` (`v_min = 0`)**: for any disjoint `2`-chain partition `{(m, 2 m)}` in `B_N` / `K_c`,
       `‖ℒ̂_{nw}^{(0)} F(m)‖^2 + ‖ℒ̂_{nw}^{(0)} F(2 m)‖^2 ≤ ((1 + √17)/8)^2 · (‖F m‖^2 + ‖F (2 m)‖^2)` (sharp: attained with `=` at `F(2 m) / F(m) = (√17 - 1)/4` modulo phase)!
4. **Exact `2×2` Non-Negative Flux Perron–Frobenius Criterion & Dressed-Interference Lyapunov Phase Transition (`[LL1B]`)**:
   For `a, b, c, d ≥ 0` with `d < 1` and incoherent contraction `a + b c / (1 - d) < 1`, setting `χ_crit := 1 - a - b c / (1 - d) ∈ (0, 1)`:
   - For EVERY `χ < χ_crit` (including ALL destructive `χ ≤ 0`), dressed `(a/(1-χ), b/(1-χ), c, d)` has an explicit positive linear Lyapunov functional `V_n = w x_n + y_n` decaying exponentially `V_n ≤ λ^n V_0` (`λ < 1`);
   - For EVERY `χ ∈ (χ_crit, 1)` (strong constructive interference), dressed `(a/(1-χ), b/(1-χ), c, d)` has a STRICTLY POSITIVE eigenvector `(x_0, y_0) > 0` with eigenvalue `ρ > 1` (exponential blowup `ρ^n → +∞`)! -/
theorem exact_core_bulk_l2_energy_flux_nonwrapping_trichotomy_and_dressed_lyapunov_transition :
    -- (1) Exact all-N orthogonal Core/Bulk 2×2 L^2 energy flux + universal L^2 sandwich (3/5, 5/3):
    (∀ (v_min N : ℕ) (C_N : Finset (ZMod (3 ^ N))) (C_N1 : Finset (ZMod (3 ^ (N + 1)))) (f : ZMod (3 ^ N) → ℂ),
      let B_N := Finset.univ \ C_N
      let B_N1 := Finset.univ \ C_N1
      let fc := fourierProj N C_N f
      let fb := fourierProj N B_N f
      (∀ x : ZMod (3 ^ N), f x = fc x + fb x) ∧
      (spectralEnergyOn N Finset.univ f = spectralEnergyOn N C_N f + spectralEnergyOn N B_N f) ∧
      (spectralEnergyOn (N + 1) C_N1 (syrStepLC v_min N f) =
        spectralEnergyOn (N + 1) C_N1 (syrStepLC v_min N fc) +
        spectralEnergyOn (N + 1) C_N1 (syrStepLC v_min N fb) +
        spectralCrossOn (N + 1) C_N1 (syrStepLC v_min N fc) (syrStepLC v_min N fb)) ∧
      (spectralEnergyOn (N + 1) B_N1 (syrStepLC v_min N f) =
        spectralEnergyOn (N + 1) B_N1 (syrStepLC v_min N fc) +
        spectralEnergyOn (N + 1) B_N1 (syrStepLC v_min N fb) +
        spectralCrossOn (N + 1) B_N1 (syrStepLC v_min N fc) (syrStepLC v_min N fb)) ∧
      ((3 / 5 : ℝ) * spectralEnergyOn N Finset.univ f ≤ spectralEnergyOn (N + 1) Finset.univ (syrStepLC v_min N f) ∧
       spectralEnergyOn (N + 1) Finset.univ (syrStepLC v_min N f) ≤ (5 / 3 : ℝ) * spectralEnergyOn N Finset.univ f)) ∧
    -- (2) Exact all-N non-wrapping inward-pull trichotomy & coherent near-+1 phase bound:
    (∀ (N : ℕ) {ε : ℝ}, 0 < ε → ε ≤ 1 / 6 → ∀ (k : ℤ), (|k| : ℝ) < ε * (3 : ℝ) ^ (N + 1) →
      (∀ (v_min s : ℕ), 2 ≤ v_min + s → (((2 ^ (v_min + s) : ℕ) : ℤ) ∣ k) →
        (((|(k / ((2 ^ (v_min + s) : ℕ) : ℤ))| : ℤ) : ℝ) / (3 : ℝ) ^ N < (3 / 4 : ℝ) * ε)) ∧
      (∀ (m : ℤ), (|m| : ℝ) ≤ 3 * ε * (3 : ℝ) ^ N →
        ‖char3 (N + 1) (-((m : ZMod (3 ^ (N + 1))))) - 1‖ ≤ 2 * Real.pi * ε)) ∧
    -- (3) Exact ALL-N 2× Matrix Wrapping Doubling Identity & exact non-wrapping L^2 norms:
    (∀ (N : ℕ), 1 ≤ N → ∀ (B_N : Finset (ZMod (3 ^ N))) (F : ZMod (3 ^ N) → ℂ) (k : ℤ),
      bulkToCoreW 1 N B_N F k = 2 * bulkToCoreW 0 N B_N F k) ∧
    (∀ (v_min N : ℕ), 2 ≤ v_min → ∀ (B_N : Finset (ZMod (3 ^ N))) (F : ZMod (3 ^ N) → ℂ) (k : ℤ),
      bulkToCoreNW v_min N B_N F k = 0) ∧
    (∀ (N : ℕ) (B_N : Finset (ZMod (3 ^ N))) (F : ZMod (3 ^ N) → ℂ) (K_c : Finset ℤ),
      Set.InjOn (fun k : ℤ => ((k / 2 : ℤ) : ZMod (3 ^ N))) ↑(K_c.filter (fun k : ℤ => (2 : ℤ) ∣ k)) →
      ∑ k ∈ K_c, ‖bulkToCoreNW 1 N B_N F k‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 * ∑ m ∈ B_N, ‖F m‖ ^ 2) ∧
    (∀ (N : ℕ) (B_N : Finset (ZMod (3 ^ N))) (F : ZMod (3 ^ N) → ℂ) (m : ℤ),
      ¬ ((2 : ℤ) ∣ m) → ((m : ZMod (3 ^ N)) ∈ B_N) → (((2 * m : ℤ) : ZMod (3 ^ N)) ∈ B_N) →
      ‖bulkToCoreNW 0 N B_N F m‖ ^ 2 + ‖bulkToCoreNW 0 N B_N F (2 * m)‖ ^ 2 ≤
        ((1 + Real.sqrt 17) / 8) ^ 2 * (‖F (m : ZMod (3 ^ N))‖ ^ 2 + ‖F ((2 * m : ℤ) : ZMod (3 ^ N))‖ ^ 2)) ∧
    (∀ (N : ℕ) (B_N : Finset (ZMod (3 ^ N))) (m : ℤ),
      ¬ ((2 : ℤ) ∣ m) → ((m : ZMod (3 ^ N)) ∈ B_N) → (((2 * m : ℤ) : ZMod (3 ^ N)) ∈ B_N) →
      (m : ZMod (3 ^ N)) ≠ ((2 * m : ℤ) : ZMod (3 ^ N)) →
      ∃ F : ZMod (3 ^ N) → ℂ,
        0 < ‖F (m : ZMod (3 ^ N))‖ ^ 2 + ‖F ((2 * m : ℤ) : ZMod (3 ^ N))‖ ^ 2 ∧
        ‖bulkToCoreNW 0 N B_N F m‖ ^ 2 + ‖bulkToCoreNW 0 N B_N F (2 * m)‖ ^ 2 =
          ((1 + Real.sqrt 17) / 8) ^ 2 * (‖F (m : ZMod (3 ^ N))‖ ^ 2 + ‖F ((2 * m : ℤ) : ZMod (3 ^ N))‖ ^ 2)) ∧
    -- (4) Exact 2×2 dressed-interference Perron-Frobenius Lyapunov phase transition:
    (∀ {a b c d : ℝ}, 0 ≤ a → 0 < b → 0 < c → 0 ≤ d → d < 1 → a + b * c / (1 - d) < 1 →
      let χ_crit := 1 - a - b * c / (1 - d)
      (0 < χ_crit ∧ χ_crit < 1) ∧
      (∀ {χ : ℝ}, χ < χ_crit →
        let a' := a / (1 - χ)
        let b' := b / (1 - χ)
        ∃ w lam : ℝ, 0 < w ∧ 0 ≤ lam ∧ lam < 1 ∧
          (∀ (x y : ℝ), 0 ≤ x → 0 ≤ y → w * (a' * x + b' * y) + (c * x + d * y) ≤ lam * (w * x + y))) ∧
      (∀ {χ : ℝ}, χ_crit < χ → χ < 1 →
        let a' := a / (1 - χ)
        let b' := b / (1 - χ)
        ∃ x₀ y₀ ρ : ℝ, 0 < x₀ ∧ 0 < y₀ ∧ 1 < ρ ∧
          a' * x₀ + b' * y₀ = ρ * x₀ ∧ c * x₀ + d * y₀ = ρ * y₀)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Exact Core/Bulk 2×2 L^2 flux + total-energy transfer sandwich (3/5, 5/3)
    intro v_min N C_N C_N1 f B_N B_N1 fc fb
    have hproj_sum : ∀ x : ZMod (3 ^ N), f x = fc x + fb x := by
      intro x
      rw [← idft3_dft3 N f x]
      dsimp only [fc, fb, fourierProj, B_N]; unfold idft3
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro k _
      by_cases hk : k ∈ C_N
      · simp [hk]
      · simp [hk]
    have hsplit_E : ∀ (M : ℕ) (S : Finset (ZMod (3 ^ M))) (g : ZMod (3 ^ M) → ℂ),
        spectralEnergyOn M Finset.univ g = spectralEnergyOn M S g + spectralEnergyOn M (Finset.univ \ S) g := by
      intro M S g; unfold spectralEnergyOn
      rw [← Finset.sum_union (Finset.disjoint_sdiff), Finset.union_sdiff_of_subset (Finset.subset_univ S)]
    have hflux_on : ∀ (S : Finset (ZMod (3 ^ (N + 1)))),
        spectralEnergyOn (N + 1) S (syrStepLC v_min N f) =
          spectralEnergyOn (N + 1) S (syrStepLC v_min N fc) +
          spectralEnergyOn (N + 1) S (syrStepLC v_min N fb) +
          spectralCrossOn (N + 1) S (syrStepLC v_min N fc) (syrStepLC v_min N fb) := by
      intro S; unfold spectralEnergyOn spectralCrossOn
      have hf_eq : f = fun x => fc x + fb x := funext hproj_sum
      rw [hf_eq, syrStepLC_add]
      have hterm : ∀ k : ZMod (3 ^ (N + 1)),
          ‖dft3 (N + 1) (fun y => syrStepLC v_min N fc y + syrStepLC v_min N fb y) k‖ ^ 2 =
            ‖dft3 (N + 1) (syrStepLC v_min N fc) k‖ ^ 2 +
            ‖dft3 (N + 1) (syrStepLC v_min N fb) k‖ ^ 2 +
            2 * (dft3 (N + 1) (syrStepLC v_min N fc) k * starRingEnd ℂ (dft3 (N + 1) (syrStepLC v_min N fb) k)).re := by
        intro k; rw [dft3_add]
        set z₁ := dft3 (N + 1) (syrStepLC v_min N fc) k
        set z₂ := dft3 (N + 1) (syrStepLC v_min N fb) k
        rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm]
        simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
          Complex.conj_re, Complex.conj_im]
        ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hsand : (3 / 5 : ℝ) * spectralEnergyOn N Finset.univ f ≤
        spectralEnergyOn (N + 1) Finset.univ (syrStepLC v_min N f) ∧
        spectralEnergyOn (N + 1) Finset.univ (syrStepLC v_min N f) ≤
        (5 / 3 : ℝ) * spectralEnergyOn N Finset.univ f := by
      unfold spectralEnergyOn
      rw [parseval_dft3 N f, parseval_dft3 (N + 1) (syrStepLC v_min N f)]
      unfold syrStepLC
      rw [liftEC_l2_isometry v_min N (resolventFC N f)]
      rcases resolventFC_l2_sandwich N f with ⟨hlo, hhi⟩
      have hpos3 : (0 : ℝ) < (3 ^ N : ℝ)⁻¹ := by positivity
      constructor <;> nlinarith
    exact ⟨hproj_sum, hsplit_E N C_N f, hflux_on C_N1, hflux_on B_N1, hsand⟩
  · -- (2) Exact all-N non-wrapping inward-pull trichotomy & coherent near-+1 phase bound
    intro N ε hε0 hε6 k hk
    constructor
    · intro v_min s hvs hdvd
      have h4le : (4 : ℝ) ≤ (2 : ℝ) ^ (v_min + s) := by
        have : 2 ^ 2 ≤ 2 ^ (v_min + s) := Nat.pow_le_pow_right (by decide) hvs
        exact_mod_cast this
      rcases hdvd with ⟨q, hq⟩
      have hq_eq : k / ((2 ^ (v_min + s) : ℕ) : ℤ) = q := by
        rw [hq, Int.mul_ediv_cancel_left _ (by positivity)]
      rw [hq_eq]
      have hk_abs : (|k| : ℝ) = (2 : ℝ) ^ (v_min + s) * ((|q| : ℤ) : ℝ) := by
        have hpos : (0 : ℤ) ≤ ((2 ^ (v_min + s) : ℕ) : ℤ) := by positivity
        have hZ : |k| = ((2 ^ (v_min + s) : ℕ) : ℤ) * |q| := by
          rw [hq, abs_mul, abs_of_nonneg hpos]
        have hR : ((|k| : ℤ) : ℝ) = (((2 ^ (v_min + s) : ℕ) : ℤ) : ℝ) * ((|q| : ℤ) : ℝ) := by exact_mod_cast hZ
        simpa [Int.cast_abs] using hR
      rw [hk_abs, pow_succ' (3 : ℝ) N] at hk
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (3 : ℝ) ^ N)]
      have hq_nn : (0 : ℝ) ≤ ((|q| : ℤ) : ℝ) := by exact_mod_cast abs_nonneg q
      nlinarith
    · intro m hm
      -- Show ‖exp(i θ) - 1‖ ≤ |θ| where θ = -2 π m / 3^{N+1} (and |θ| ≤ 2 π ε)!
      have hch_eq : char3 (N + 1) (-((m : ZMod (3 ^ (N + 1))))) =
          Complex.exp (((-(2 * Real.pi * (m : ℝ) / (3 ^ (N + 1) : ℝ)) : ℝ) : ℂ) * Complex.I) := by
        have hcast : ∀ z : ℤ, char3 (N + 1) (z : ZMod (3 ^ (N + 1))) =
            Complex.exp (2 * Real.pi * Complex.I * (z : ℂ) / (3 ^ (N + 1) : ℂ)) := by
          intro z
          rcases Int.eq_nat_or_neg z with ⟨n, rfl | rfl⟩
          · rw [Int.cast_natCast, char3_natCast]; push_cast; rfl
          · rw [Int.cast_neg, Int.cast_natCast, char3_neg, char3_natCast, ← Complex.exp_neg]
            congr 1; push_cast; ring
        rw [← Int.cast_neg, hcast (-m)]
        congr 1; push_cast; ring
      rw [hch_eq]
      set θ : ℝ := -(2 * Real.pi * (m : ℝ) / (3 ^ (N + 1) : ℝ))
      -- Elementary bound: ‖exp(i θ) - 1‖ ≤ |θ| for all θ : ℝ!
      have hexp_lip : ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ≤ |θ| := by
        rw [Complex.exp_mul_I]
        have hsq : ‖Complex.cos θ + Complex.sin θ * Complex.I - 1‖ ^ 2 = (Real.cos θ - 1) ^ 2 + (Real.sin θ) ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]
          have hre : (Complex.cos θ + Complex.sin θ * Complex.I - 1).re = Real.cos θ - 1 := by
            simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im]
          have him : (Complex.cos θ + Complex.sin θ * Complex.I - 1).im = Real.sin θ := by
            simp [Complex.cos_ofReal_im, Complex.sin_ofReal_re]
          rw [hre, him]; ring
        have h2cos : (Real.cos θ - 1) ^ 2 + (Real.sin θ) ^ 2 = 4 * (Real.sin (θ / 2)) ^ 2 := by
          have hcs := Real.sin_sq_add_cos_sq θ
          have hcos2 : Real.cos θ = 1 - 2 * (Real.sin (θ / 2)) ^ 2 := by
            have := Real.cos_two_mul' (θ / 2)
            have hsc := Real.sin_sq_add_cos_sq (θ / 2)
            rw [show 2 * (θ / 2) = θ by ring] at this
            linarith
          nlinarith
        have hsin_le : |Real.sin (θ / 2)| ≤ |θ / 2| := Real.abs_sin_le_abs
        have hsq_le : ‖Complex.cos θ + Complex.sin θ * Complex.I - 1‖ ^ 2 ≤ |θ| ^ 2 := by
          rw [hsq, h2cos]
          have h1 : (Real.sin (θ / 2)) ^ 2 ≤ (θ / 2) ^ 2 := by
            rw [← sq_abs (Real.sin (θ / 2)), ← sq_abs (θ / 2)]
            exact pow_le_pow_left₀ (abs_nonneg _) hsin_le 2
          rw [sq_abs]; linarith
        nlinarith [norm_nonneg (Complex.cos θ + Complex.sin θ * Complex.I - 1), abs_nonneg θ,
          sq_nonneg (‖Complex.cos θ + Complex.sin θ * Complex.I - 1‖ - |θ|)]
      have hθ_le : |θ| ≤ 2 * Real.pi * ε := by
        dsimp only [θ]
        rw [abs_neg, abs_div, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi),
          abs_of_pos (by positivity : (0 : ℝ) < (3 ^ (N + 1) : ℝ)), div_le_iff₀ (by positivity)]
        rw [pow_succ' (3 : ℝ) N]
        have hpi : 0 < 2 * Real.pi := by positivity
        have hm' : |(m : ℝ)| ≤ 3 * ε * (3 : ℝ) ^ N := by exact_mod_cast hm
        nlinarith
      exact le_trans hexp_lip hθ_le
  · -- (3a) Exact ALL-N 2× Matrix Wrapping Doubling Identity: bulkToCoreW 1 = 2 * bulkToCoreW 0!
    intro N hN B_N F k
    unfold bulkToCoreW
    dsimp only
    let per := 2 * 3 ^ N
    let qP : ℂ := (1 / 2 : ℂ) ^ per
    have hper_pos : 1 ≤ per := by dsimp only [per]; have := three_pow_pos N; omega
    -- In bulkToCoreW 0: split s = 0 and s ∈ 1..per-1 (via sum_range_succ');
    -- In bulkToCoreW 1: split s' ∈ 0..per-2 and s' = per - 1 (via sum_range_succ)!
    -- Every middle term s = s' + 1 matches with EXACT factor 2; AND the s = 0 tail term matches s' = per - 1 with EXACT factor 2!
    let term0 : ℕ → ℂ := fun s =>
      let km : ZMod (3 ^ (N + 1)) := (k : ZMod (3 ^ (N + 1))) * inv2Z (N + 1) ^ (0 + s)
      let kin : ZMod (3 ^ N) := ((km.val : ℕ) : ZMod (3 ^ N))
      if kin ∈ B_N then
        (if (2 ^ (0 + s) < 3) ∧ (((2 ^ (0 + s) : ℕ) : ℤ) ∣ k) then
          (1 / 2 : ℂ) ^ (s + 1) * qP * (1 - qP)⁻¹
        else
          (1 / 2 : ℂ) ^ (s + 1) * (1 - qP)⁻¹) * char3 (N + 1) (-km) * F kin
      else 0
    let term1 : ℕ → ℂ := fun s =>
      let km : ZMod (3 ^ (N + 1)) := (k : ZMod (3 ^ (N + 1))) * inv2Z (N + 1) ^ (1 + s)
      let kin : ZMod (3 ^ N) := ((km.val : ℕ) : ZMod (3 ^ N))
      if kin ∈ B_N then
        (if (2 ^ (1 + s) < 3) ∧ (((2 ^ (1 + s) : ℕ) : ℤ) ∣ k) then
          (1 / 2 : ℂ) ^ (s + 1) * qP * (1 - qP)⁻¹
        else
          (1 / 2 : ℂ) ^ (s + 1) * (1 - qP)⁻¹) * char3 (N + 1) (-km) * F kin
      else 0
    change ∑ s ∈ Finset.range per, term1 s = 2 * ∑ s ∈ Finset.range per, term0 s
    have hsplit1 : ∑ s ∈ Finset.range per, term1 s =
        (∑ s ∈ Finset.range (per - 1), term1 s) + term1 (per - 1) := by
      conv_lhs => rw [show per = (per - 1) + 1 by omega, Finset.sum_range_succ]
    have hsplit0 : ∑ s ∈ Finset.range per, term0 s =
        (∑ s ∈ Finset.range (per - 1), term0 (s + 1)) + term0 0 := by
      conv_lhs => rw [show per = (per - 1) + 1 by omega, Finset.sum_range_succ']
    rw [hsplit1, hsplit0, mul_add]
    congr 1
    · rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro s _
      dsimp only [term1, term0]
      have hidx : 1 + s = 0 + (s + 1) := by omega
      rw [hidx]
      split_ifs <;> ring
    · -- Match boundary terms: term1 (per - 1) = 2 * term0 0 (using inv2Z (N+1) ^ per = 1!)
      dsimp only [term1, term0]
      have hper_eq : 1 + (per - 1) = per := by omega
      have hkm : (k : ZMod (3 ^ (N + 1))) * inv2Z (N + 1) ^ (1 + (per - 1)) =
          (k : ZMod (3 ^ (N + 1))) * inv2Z (N + 1) ^ (0 + 0) := by
        rw [hper_eq, zero_add, pow_zero, inv2Z_pow_two_three_pow_eq_one N]
      have hnot_lt3 : ¬ (2 ^ (1 + (per - 1)) < 3) := by
        rw [hper_eq]; dsimp only [per]
        have h6 : 6 ≤ 2 * 3 ^ N := by
          have : 3 ^ 1 ≤ 3 ^ N := Nat.pow_le_pow_right (by decide) hN; omega
        have : 2 ^ 6 ≤ 2 ^ (2 * 3 ^ N) := Nat.pow_le_pow_right (by decide) h6
        omega
      have hlt3_0 : (2 ^ (0 + 0) < 3) ∧ (((2 ^ (0 + 0) : ℕ) : ℤ) ∣ k) := by simp
      rw [hkm]
      simp only [hnot_lt3, false_and, ↓reduceIte, hlt3_0, and_self]
      split_ifs
      · dsimp only [qP]
        rw [show per - 1 + 1 = per by omega]; ring
      · ring
  · -- (3b) V ≥ 2: bulkToCoreNW = 0 identically!
    intro v_min N hv B_N F k
    unfold bulkToCoreNW
    have h0 : ¬ (2 ^ v_min < 3) := by
      have : 2 ^ 2 ≤ 2 ^ v_min := Nat.pow_le_pow_right (by decide) hv; omega
    have h1 : ¬ (2 ^ (v_min + 1) < 3) := by
      have : 2 ^ 2 ≤ 2 ^ (v_min + 1) := Nat.pow_le_pow_right (by decide) (by omega); omega
    simp only [add_zero, h0, h1, false_and, ↓reduceIte]
  · -- (3c) TRUE (v_min = 1): ‖ℒ̂_{nw}^{(1)}‖_2 ≤ 1/2!
    intro N B_N F K_c hinj
    have hterm : ∀ k : ℤ,
        ‖bulkToCoreNW 1 N B_N F k‖ ^ 2 =
          if ((2 : ℤ) ∣ k) ∧ ((k / 2 : ℤ) : ZMod (3 ^ N)) ∈ B_N then
            (1 / 2 : ℝ) ^ 2 * ‖F ((k / 2 : ℤ) : ZMod (3 ^ N))‖ ^ 2
          else 0 := by
      intro k; unfold bulkToCoreNW
      have h1 : ¬ (2 ^ (1 + 1) < 3) := by decide
      have h0 : (2 : ℕ) < 3 := by decide
      simp only [add_zero, pow_one, h1, false_and, ↓reduceIte, h0, true_and, Nat.cast_ofNat]
      by_cases h2 : (2 : ℤ) ∣ k
      · by_cases hm : ((k / 2 : ℤ) : ZMod (3 ^ N)) ∈ B_N
        · simp only [h2, hm, ↓reduceIte, zero_add, pow_one, and_self, norm_mul, norm_char3, mul_one, mul_pow]
          have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
          rw [hhalf]
        · simp [h2, hm]
      · simp [h2]
    simp_rw [hterm]
    let K2 := K_c.filter (fun k : ℤ => (2 : ℤ) ∣ k)
    let K2B := K2.filter (fun k : ℤ => ((k / 2 : ℤ) : ZMod (3 ^ N)) ∈ B_N)
    have hsum_eq : ∑ k ∈ K_c,
        (if ((2 : ℤ) ∣ k) ∧ ((k / 2 : ℤ) : ZMod (3 ^ N)) ∈ B_N then
          (1 / 2 : ℝ) ^ 2 * ‖F ((k / 2 : ℤ) : ZMod (3 ^ N))‖ ^ 2 else 0) =
        (1 / 2 : ℝ) ^ 2 * ∑ k ∈ K2B, ‖F ((k / 2 : ℤ) : ZMod (3 ^ N))‖ ^ 2 := by
      rw [← Finset.sum_filter, Finset.mul_sum]
      have hfilt : K_c.filter (fun k : ℤ => ((2 : ℤ) ∣ k) ∧ ((k / 2 : ℤ) : ZMod (3 ^ N)) ∈ B_N) = K2B := by
        ext k; dsimp only [K2B, K2]; simp [and_assoc]
      rw [hfilt]
    rw [hsum_eq]
    have hinj' : Set.InjOn (fun k : ℤ => ((k / 2 : ℤ) : ZMod (3 ^ N))) ↑K2B :=
      hinj.mono (by intro k hk; exact (Finset.mem_filter.mp hk).1)
    have hsub : K2B.image (fun k : ℤ => ((k / 2 : ℤ) : ZMod (3 ^ N))) ⊆ B_N := by
      intro m hm; rcases Finset.mem_image.mp hm with ⟨k, hk, rfl⟩
      exact (Finset.mem_filter.mp hk).2
    have hle : ∑ k ∈ K2B, ‖F ((k / 2 : ℤ) : ZMod (3 ^ N))‖ ^ 2 ≤ ∑ m ∈ B_N, ‖F m‖ ^ 2 := by
      rw [← Finset.sum_image (f := fun m => ‖F m‖ ^ 2) hinj']
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
    exact mul_le_mul_of_nonneg_left hle (by positivity)
  · -- (3d) SHIFT (v_min = 0): exact 2×2 block upper bound ((1 + √17)/8)^2!
    intro N B_N F m hm_odd hmB h2mB
    have heval_m : bulkToCoreNW 0 N B_N F m =
        (1 / 2 : ℂ) * (char3 (N + 1) (-((m : ZMod (3 ^ (N + 1))))) * F (m : ZMod (3 ^ N))) := by
      unfold bulkToCoreNW
      simp only [zero_add, pow_zero, pow_one, Nat.cast_one, Nat.cast_ofNat, one_dvd, Int.ediv_one,
        show (1 : ℕ) < 3 by decide, show (2 : ℕ) < 3 by decide, true_and, hm_odd, hmB, ↓reduceIte, add_zero]
      ring
    have heval_2m : bulkToCoreNW 0 N B_N F (2 * m) =
        (1 / 4 : ℂ) * (char3 (N + 1) (-((m : ZMod (3 ^ (N + 1))))) * F (m : ZMod (3 ^ N))) +
        (1 / 2 : ℂ) * (char3 (N + 1) (-(((2 * m : ℤ) : ZMod (3 ^ (N + 1))))) * F ((2 * m : ℤ) : ZMod (3 ^ N))) := by
      unfold bulkToCoreNW
      have h2dvd : (2 : ℤ) ∣ 2 * m := dvd_mul_right 2 m
      have hdiv2 : 2 * m / 2 = m := Int.mul_ediv_cancel_left m (by decide)
      simp only [zero_add, pow_zero, pow_one, Nat.cast_one, Nat.cast_ofNat, one_dvd, Int.ediv_one,
        show (1 : ℕ) < 3 by decide, show (2 : ℕ) < 3 by decide, true_and, h2dvd, hdiv2, hmB, h2mB, ↓reduceIte]
      norm_num; ring
    rw [heval_m, heval_2m]
    set a := char3 (N + 1) (-((m : ZMod (3 ^ (N + 1))))) * F (m : ZMod (3 ^ N))
    set b := char3 (N + 1) (-(((2 * m : ℤ) : ZMod (3 ^ (N + 1))))) * F ((2 * m : ℤ) : ZMod (3 ^ N))
    have ha : ‖a‖ = ‖F (m : ZMod (3 ^ N))‖ := by dsimp only [a]; rw [norm_mul, norm_char3, one_mul]
    have hb : ‖b‖ = ‖F ((2 * m : ℤ) : ZMod (3 ^ N))‖ := by dsimp only [b]; rw [norm_mul, norm_char3, one_mul]
    rw [← ha, ← hb]
    exact block_two_by_two_l2_bound a b
  · -- (3e) SHIFT (v_min = 0): exact sharpness — ((1 + √17)/8)^2 is ATTAINED!
    intro N B_N m hm_odd hmB h2mB hne_m
    let c0 : ℝ := (Real.sqrt 17 - 1) / 4
    let F : ZMod (3 ^ N) → ℂ := fun z =>
      if z = (m : ZMod (3 ^ N)) then char3 (N + 1) (m : ZMod (3 ^ (N + 1)))
      else if z = ((2 * m : ℤ) : ZMod (3 ^ N)) then (c0 : ℂ) * char3 (N + 1) ((2 * m : ℤ) : ZMod (3 ^ (N + 1)))
      else 0
    have hFm : F (m : ZMod (3 ^ N)) = char3 (N + 1) (m : ZMod (3 ^ (N + 1))) := by dsimp only [F]; simp
    have hF2m : F ((2 * m : ℤ) : ZMod (3 ^ N)) = (c0 : ℂ) * char3 (N + 1) ((2 * m : ℤ) : ZMod (3 ^ (N + 1))) := by
      dsimp only [F]; simp only [hne_m.symm, ↓reduceIte]
    have hc0_pos : 0 < c0 := by
      dsimp only [c0]
      have : (1 : ℝ) < Real.sqrt 17 := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      linarith
    have hnorm_m : ‖F (m : ZMod (3 ^ N))‖ = 1 := by rw [hFm, norm_char3]
    have hnorm_2m : ‖F ((2 * m : ℤ) : ZMod (3 ^ N))‖ = c0 := by
      rw [hF2m, norm_mul, norm_char3, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc0_pos]
    have heval_m : bulkToCoreNW 0 N B_N F m = (1 / 2 : ℂ) := by
      unfold bulkToCoreNW
      simp only [zero_add, pow_zero, pow_one, Nat.cast_one, Nat.cast_ofNat, one_dvd, Int.ediv_one,
        show (1 : ℕ) < 3 by decide, show (2 : ℕ) < 3 by decide, true_and, hm_odd, hmB, ↓reduceIte, add_zero]
      rw [hFm, mul_assoc, ← char3_add, neg_add_cancel, char3_zero, mul_one]
    have heval_2m : bulkToCoreNW 0 N B_N F (2 * m) = ((1 / 4 + (1 / 2) * c0 : ℝ) : ℂ) := by
      unfold bulkToCoreNW
      have h2dvd : (2 : ℤ) ∣ 2 * m := dvd_mul_right 2 m
      have hdiv2 : 2 * m / 2 = m := Int.mul_ediv_cancel_left m (by decide)
      simp only [zero_add, pow_zero, pow_one, Nat.cast_one, Nat.cast_ofNat, one_dvd, Int.ediv_one,
        show (1 : ℕ) < 3 by decide, show (2 : ℕ) < 3 by decide, true_and, h2dvd, hdiv2, hmB, h2mB, ↓reduceIte]
      rw [hFm, hF2m]
      have hc1 : char3 (N + 1) (-((m : ZMod (3 ^ (N + 1))))) * char3 (N + 1) (m : ZMod (3 ^ (N + 1))) = 1 := by
        rw [← char3_add, neg_add_cancel, char3_zero]
      have hc2 : char3 (N + 1) (-(((2 * m : ℤ) : ZMod (3 ^ (N + 1))))) *
          ((c0 : ℂ) * char3 (N + 1) ((2 * m : ℤ) : ZMod (3 ^ (N + 1)))) = (c0 : ℂ) := by
        rw [mul_left_comm, ← char3_add, neg_add_cancel, char3_zero, mul_one]
      rw [mul_assoc (1 / 2 : ℂ), hc2, mul_assoc ((1 / 2 : ℂ) ^ (1 + 1)), hc1, mul_one]
      push_cast; ring
    refine ⟨F, by rw [hnorm_m, hnorm_2m]; positivity, ?_⟩
    rw [heval_m, heval_2m, hnorm_m, hnorm_2m, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith : (0 : ℝ) < 1 / 4 + 1 / 2 * c0)]
    have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [hhalf]
    dsimp only [c0]
    have hsq17 : (Real.sqrt 17) ^ 2 = 17 := Real.sq_sqrt (by norm_num)
    nlinarith
  · -- (4) Exact 2×2 dressed-interference Perron-Frobenius Lyapunov phase transition!
    intro a b c d ha hb hc hd hd1 hinc χ_crit
    have h1md : 0 < 1 - d := by linarith
    have hχ_pos : 0 < χ_crit := by dsimp only [χ_crit]; linarith
    have hχ_lt1 : χ_crit < 1 := by
      dsimp only [χ_crit]
      have : 0 < b * c / (1 - d) := by positivity
      linarith
    refine ⟨⟨hχ_pos, hχ_lt1⟩, ?_, ?_⟩
    · -- Subcritical χ < χ_crit ⇒ explicit positive Lyapunov functional V_n = w x_n + y_n with lam < 1!
      intro χ hχ a' b'
      have h1mχ : 0 < 1 - χ := by linarith
      have hdet : a' + b' * c / (1 - d) < 1 := by
        dsimp only [a', b']
        rw [show a / (1 - χ) + b / (1 - χ) * c / (1 - d) = (a + b * c / (1 - d)) / (1 - χ) by ring,
          div_lt_one h1mχ]
        dsimp only [χ_crit] at hχ; linarith
      have ha'_nn : 0 ≤ a' := div_nonneg ha h1mχ.le
      have hb'_pos : 0 < b' := div_pos hb h1mχ
      have ha'_lt1 : a' < 1 := by
        have : 0 < b' * c / (1 - d) := by positivity
        linarith
      -- Choose w := (b' / (1 - a') + (1 - d) / c) / 2! Wait: check column sums:
      --   col 1: (w * a' + c) / w = a' + c / w < 1 ↔ c / (1 - a') < w!
      --   col 2: w * b' + d < 1 ↔ w < (1 - d) / b'!
      -- Check c / (1 - a') < (1 - d) / b' ↔ b' * c < (1 - a') * (1 - d) ↔ a' + b' * c / (1 - d) < 1!!
      have hlo_lt_hi : c / (1 - a') < (1 - d) / b' := by
        rw [div_lt_div_iff₀ (by linarith) hb'_pos]
        have h1 := lt_sub_iff_add_lt'.mpr hdet
        have h2 := (div_lt_iff₀ h1md).mp h1
        linarith
      let w : ℝ := (c / (1 - a') + (1 - d) / b') / 2
      have hw_pos : 0 < w := by
        dsimp only [w]; have : 0 < c / (1 - a') := div_pos hc (by linarith); linarith
      have hcol1 : a' + c / w < 1 := by
        have hw_gt : c / (1 - a') < w := by dsimp only [w]; linarith
        have h1 := (div_lt_iff₀ (by linarith : 0 < 1 - a')).mp hw_gt
        have h2 : c / w < 1 - a' := (div_lt_iff₀ hw_pos).mpr (by linarith)
        linarith
      have hcol2 : w * b' + d < 1 := by
        have hw_lt : w < (1 - d) / b' := by dsimp only [w]; linarith
        have h1 := (lt_div_iff₀ hb'_pos).mp hw_lt
        linarith
      let lam : ℝ := max (a' + c / w) (w * b' + d)
      refine ⟨w, lam, hw_pos, le_trans (by positivity : 0 ≤ a' + c / w) (le_max_left _ _), max_lt hcol1 hcol2, ?_⟩
      intro x y hx hy
      have h1 : w * a' + c ≤ lam * w := by
        have : a' + c / w ≤ lam := le_max_left _ _
        have hmul := mul_le_mul_of_nonneg_right this hw_pos.le
        rw [add_mul, div_mul_cancel₀ _ (ne_of_gt hw_pos)] at hmul
        linarith
      have h2 : w * b' + d ≤ lam := le_max_right _ _
      calc
        w * (a' * x + b' * y) + (c * x + d * y)
            = (w * a' + c) * x + (w * b' + d) * y := by ring
        _ ≤ (lam * w) * x + lam * y := add_le_add (mul_le_mul_of_nonneg_right h1 hx) (mul_le_mul_of_nonneg_right h2 hy)
        _ = lam * (w * x + y) := by ring
    · -- Supercritical χ_crit < χ < 1 ⇒ strictly positive Perron eigenvector (x₀, y₀) with eigenvalue ρ > 1!
      intro χ hχ_gt hχ_lt1 a' b'
      have h1mχ : 0 < 1 - χ := by linarith
      have ha'_nn : 0 ≤ a' := div_nonneg ha h1mχ.le
      have hb'_pos : 0 < b' := div_pos hb h1mχ
      have hsup : 1 < a' + b' * c / (1 - d) := by
        dsimp only [a', b']
        rw [show a / (1 - χ) + b / (1 - χ) * c / (1 - d) = (a + b * c / (1 - d)) / (1 - χ) by ring,
          one_lt_div h1mχ]
        dsimp only [χ_crit] at hχ_gt; linarith
      -- Perron eigenvalue ρ = ((a' + d) + √((a' - d)^2 + 4 b' c)) / 2 > max(1, d)!
      let Δ : ℝ := (a' - d) ^ 2 + 4 * b' * c
      have hΔ_pos : 0 < Δ := by dsimp only [Δ]; positivity
      let ρ : ℝ := (a' + d + Real.sqrt Δ) / 2
      have hρ_gt_d : d < ρ := by
        dsimp only [ρ]
        have hsq : |a' - d| < Real.sqrt Δ := by
          rw [← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_lt_sqrt (sq_nonneg _) (by dsimp only [Δ]; nlinarith)
        have : d - a' ≤ |a' - d| := by linarith [neg_le_abs (a' - d)]
        linarith
      have hρ_gt1 : 1 < ρ := by
        -- Show (1 - a')(1 - d) < b' c ⇒ (2 - (a' + d)) < √Δ ⇒ 1 < ρ!
        have hbc : (1 - a') * (1 - d) < b' * c := by
          have h1 : 1 - a' < b' * c / (1 - d) := by linarith
          exact (lt_div_iff₀ h1md).mp h1
        have hlt_sq : (2 - (a' + d)) ^ 2 < Δ := by dsimp only [Δ]; nlinarith
        have hlt_rt : 2 - (a' + d) < Real.sqrt Δ := by
          by_cases h2 : 2 - (a' + d) ≤ 0
          · exact lt_of_le_of_lt h2 (Real.sqrt_pos.mpr hΔ_pos)
          · have h2pos : 0 < 2 - (a' + d) := lt_of_not_ge h2
            rw [← Real.sqrt_sq h2pos.le]; exact Real.sqrt_lt_sqrt (sq_nonneg _) hlt_sq
        dsimp only [ρ]; linarith
      have hchar : (ρ - a') * (ρ - d) = b' * c := by
        dsimp only [ρ]
        have hsq := Real.sq_sqrt hΔ_pos.le
        dsimp only [Δ] at hsq
        nlinarith
      refine ⟨ρ - d, c, ρ, by linarith, hc, hρ_gt1, ?_, by ring⟩
      linarith

/-!
## Section 4: `[LD1A]` Formal Barrier #28 (`k = 2` Worst-Case Shell `C_1(N + 2)` Complete Reversal:
## `sup C_1(SHIFT) < 17/100 < 25/100 < sup C_1(TRUE) < 27/100 < 31/100 < sup C_1(V ≥ 2)` on `V_2 ⊖ V_1`)
-/

private lemma piMap_bijective (v_min N : ℕ) : Function.Bijective (piMap v_min N) := by
  have h8 : IsUnit (8 : ZMod (3 ^ N)) := by
    simpa using (ZMod.isUnit_iff_coprime 8 (3 ^ N)).mpr ((by decide : Nat.Coprime 8 3).pow_right N)
  have h2 : IsUnit (2 : ZMod (3 ^ N)) := isUnit_two_zmod N
  have haff : ∀ (a b : ZMod (3 ^ N)), IsUnit a → Function.Bijective (fun y : ZMod (3 ^ N) => a * y + b) := by
    intro a b ha
    have hal : ha.unit.inv * a = 1 := by have h := ha.unit.inv_val; rwa [ha.unit_spec] at h
    have har : a * ha.unit.inv = 1 := by have h := ha.unit.val_inv; rwa [ha.unit_spec] at h
    refine Function.bijective_iff_has_inverse.mpr ⟨fun z => ha.unit.inv * (z - b), ?_, ?_⟩
    · intro y; calc ha.unit.inv * (a * y + b - b) = (ha.unit.inv * a) * y := by ring
        _ = y := by rw [hal, one_mul]
    · intro z; calc a * (ha.unit.inv * (z - b)) + b = (a * ha.unit.inv) * (z - b) + b := by ring
        _ = z := by rw [har, one_mul]; ring
  unfold piMap
  split_ifs
  · exact haff 8 3 h8
  · exact haff 2 1 h2
  · exact haff 8 5 h8

private lemma resolventFR_eq (N : ℕ) (f : ZMod (3 ^ N) → ℝ) (x : ZMod (3 ^ N)) :
    resolventFR N f x - (1 / 4 : ℝ) * resolventFR N f (t4Map N x) = f x := by
  unfold resolventFR
  have hlt : (1 / 4 : ℝ) ^ (3 ^ N) < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (Nat.ne_of_gt (three_pow_pos N))
  have hne : 1 - (1 / 4 : ℝ) ^ (3 ^ N) ≠ 0 := by linarith
  have hshift : (1 / 4 : ℝ) * ∑ r ∈ Finset.range (3 ^ N), (1 / 4 : ℝ) ^ r * f ((t4Map N)^[r] (t4Map N x)) =
      ∑ r ∈ Finset.range (3 ^ N), (1 / 4 : ℝ) ^ (r + 1) * f ((t4Map N)^[r + 1] x) := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro r _
    rw [← Function.iterate_succ_apply, pow_succ']; ring
  have htel : (∑ r ∈ Finset.range (3 ^ N), (1 / 4 : ℝ) ^ r * f ((t4Map N)^[r] x)) -
      (∑ r ∈ Finset.range (3 ^ N), (1 / 4 : ℝ) ^ (r + 1) * f ((t4Map N)^[r + 1] x)) =
      (1 - (1 / 4 : ℝ) ^ (3 ^ N)) * f x := by
    have hM := Finset.sum_range_succ (fun r => (1 / 4 : ℝ) ^ r * f ((t4Map N)^[r] x)) (3 ^ N)
    have hM' := Finset.sum_range_succ' (fun r => (1 / 4 : ℝ) ^ r * f ((t4Map N)^[r] x)) (3 ^ N)
    rw [t4Map_iterate_three_pow] at hM
    simp only [pow_zero, one_mul, Function.iterate_zero_apply] at hM'
    linarith
  calc
    (1 - (1 / 4 : ℝ) ^ (3 ^ N))⁻¹ * ∑ r ∈ Finset.range (3 ^ N), (1 / 4 : ℝ) ^ r * f ((t4Map N)^[r] x) -
      (1 / 4 : ℝ) * ((1 - (1 / 4 : ℝ) ^ (3 ^ N))⁻¹ * ∑ r ∈ Finset.range (3 ^ N), (1 / 4 : ℝ) ^ r * f ((t4Map N)^[r] (t4Map N x)))
        = (1 - (1 / 4 : ℝ) ^ (3 ^ N))⁻¹ *
            ((∑ r ∈ Finset.range (3 ^ N), (1 / 4 : ℝ) ^ r * f ((t4Map N)^[r] x)) -
              (1 / 4 : ℝ) * ∑ r ∈ Finset.range (3 ^ N), (1 / 4 : ℝ) ^ r * f ((t4Map N)^[r] (t4Map N x))) := by ring
    _ = (1 - (1 / 4 : ℝ) ^ (3 ^ N))⁻¹ * ((1 - (1 / 4 : ℝ) ^ (3 ^ N)) * f x) := by rw [hshift, htel]
    _ = f x := inv_mul_cancel_left₀ hne (f x)

private lemma resolventFR_l2_bound (N : ℕ) (e r : ZMod (3 ^ N) → ℝ)
    (heq : ∀ x : ZMod (3 ^ N), e x - (1 / 4 : ℝ) * e (t4Map N x) = r x) :
    ∑ x : ZMod (3 ^ N), (e x) ^ 2 ≤ (16 / 9 : ℝ) * ∑ x : ZMod (3 ^ N), (r x) ^ 2 := by
  have hbij : ∑ x : ZMod (3 ^ N), (e (t4Map N x)) ^ 2 = ∑ x : ZMod (3 ^ N), (e x) ^ 2 :=
    Fintype.sum_bijective (t4Map N) (t4Map_bijective N) _ _ (fun _ => rfl)
  have hcs : ∑ x : ZMod (3 ^ N), e x * e (t4Map N x) ≤ ∑ x : ZMod (3 ^ N), (e x) ^ 2 := by
    have h1 : ∑ x : ZMod (3 ^ N), e x * e (t4Map N x) ≤
        ∑ x : ZMod (3 ^ N), (((e x) ^ 2 + (e (t4Map N x)) ^ 2) / 2) := by
      apply Finset.sum_le_sum; intro x _; nlinarith [sq_nonneg (e x - e (t4Map N x))]
    have h2 : ∑ x : ZMod (3 ^ N), (((e x) ^ 2 + (e (t4Map N x)) ^ 2) / 2) =
        ((∑ x : ZMod (3 ^ N), (e x) ^ 2) + (∑ x : ZMod (3 ^ N), (e (t4Map N x)) ^ 2)) / 2 := by
      rw [← Finset.sum_div, Finset.sum_add_distrib]
    rw [h2, hbij] at h1; linarith
  have hexp : ∑ x : ZMod (3 ^ N), (r x) ^ 2 =
      (∑ x, (e x) ^ 2) - (1 / 2 : ℝ) * (∑ x, e x * e (t4Map N x)) + (1 / 16 : ℝ) * (∑ x, (e (t4Map N x)) ^ 2) := by
    have hpt : ∀ x : ZMod (3 ^ N), (r x) ^ 2 = (e x) ^ 2 - (1 / 2 : ℝ) * (e x * e (t4Map N x)) + (1 / 16 : ℝ) * (e (t4Map N x)) ^ 2 := by
      intro x; rw [← heq x]; ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hexp, hbij]; linarith

private lemma resolventFR_of_diff (N : ℕ) (u : ZMod (3 ^ N) → ℝ) :
    resolventFR N (fun x => u x - (1 / 4 : ℝ) * u (t4Map N x)) = u := by
  let w := fun x => resolventFR N (fun y => u y - (1 / 4 : ℝ) * u (t4Map N y)) x - u x
  have h0 : ∀ x : ZMod (3 ^ N), w x - (1 / 4 : ℝ) * w (t4Map N x) = 0 := by
    intro x; dsimp only [w]
    have h := resolventFR_eq N (fun y => u y - (1 / 4 : ℝ) * u (t4Map N y)) x
    linarith
  have hsum := resolventFR_l2_bound N w (fun _ => 0) h0
  simp only [zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero, mul_zero] at hsum
  have hzero : ∀ x : ZMod (3 ^ N), (w x) ^ 2 = 0 := fun x => by
    have hnn : ∀ y ∈ (Finset.univ : Finset (ZMod (3 ^ N))), 0 ≤ (w y) ^ 2 := fun y _ => sq_nonneg _
    have hge := Finset.single_le_sum hnn (Finset.mem_univ x)
    linarith [sq_nonneg (w x)]
  funext x
  have := sq_eq_zero_iff.mp (hzero x)
  dsimp only [w] at this; linarith

private lemma isShellZeroR_comp_t4 (N : ℕ) (hN : 1 ≤ N) (f : ZMod (3 ^ N) → ℝ) (hf : isShellZeroR N f) :
    isShellZeroR N (fun x => f (t4Map N x)) := by
  intro z
  let K := 3 ^ (N - 1)
  have hpow : 3 ^ N = 3 * K := by dsimp only [K]; conv_lhs => rw [show N = (N - 1) + 1 by omega, pow_succ']
  have h4K : (4 : ZMod (3 ^ N)) * ((K : ℕ) : ZMod (3 ^ N)) = ((K : ℕ) : ZMod (3 ^ N)) := by
    have h1 : ((3 * K : ℕ) : ZMod (3 ^ N)) = 0 := by rw [← hpow, ZMod.natCast_self]
    have h2 : (4 : ZMod (3 ^ N)) * ((K : ℕ) : ZMod (3 ^ N)) - ((K : ℕ) : ZMod (3 ^ N)) =
        ((3 * K : ℕ) : ZMod (3 ^ N)) := by push_cast; ring
    linear_combination h2 + h1
  let z' : Fin K := ⟨(4 * z.val + 1) % K, Nat.mod_lt _ (three_pow_pos (N - 1))⟩
  have hq : ∃ q : ℕ, 4 * z.val + 1 = z'.val + q * K :=
    ⟨(4 * z.val + 1) / K, by
      dsimp only [z']
      have hdiv := (Nat.div_add_mod (4 * z.val + 1) K).symm
      rw [mul_comm K] at hdiv; omega⟩
  rcases hq with ⟨q, hq⟩
  have ht4_j : ∀ j : ℕ, t4Map N (((z.val + j * K : ℕ) : ZMod (3 ^ N))) =
      (((z'.val + ((q + j) % 3) * K : ℕ) : ZMod (3 ^ N))) := by
    intro j; unfold t4Map
    have hstep : (4 : ZMod (3 ^ N)) * (((z.val + j * K : ℕ) : ZMod (3 ^ N))) + 1 =
        ((z'.val + (q + j) * K : ℕ) : ZMod (3 ^ N)) := by
      calc
        (4 : ZMod (3 ^ N)) * (((z.val + j * K : ℕ) : ZMod (3 ^ N))) + 1
            = ((4 * z.val + 1 : ℕ) : ZMod (3 ^ N)) + (j : ZMod (3 ^ N)) * ((4 : ZMod (3 ^ N)) * ((K : ℕ) : ZMod (3 ^ N))) := by
              push_cast; ring
        _ = ((z'.val + q * K : ℕ) : ZMod (3 ^ N)) + (j : ZMod (3 ^ N)) * ((K : ℕ) : ZMod (3 ^ N)) := by
              rw [hq, h4K]
        _ = ((z'.val + (q + j) * K : ℕ) : ZMod (3 ^ N)) := by push_cast; ring
    rw [hstep]
    have h3K : ((3 * K : ℕ) : ZMod (3 ^ N)) = 0 := by rw [← hpow, ZMod.natCast_self]
    have hdiv : q + j = 3 * ((q + j) / 3) + (q + j) % 3 := (Nat.div_add_mod (q + j) 3).symm
    conv_lhs => rw [hdiv]
    calc
      ((z'.val + (3 * ((q + j) / 3) + (q + j) % 3) * K : ℕ) : ZMod (3 ^ N))
          = ((z'.val + ((q + j) % 3) * K : ℕ) : ZMod (3 ^ N)) + (((q + j) / 3 : ℕ) : ZMod (3 ^ N)) * ((3 * K : ℕ) : ZMod (3 ^ N)) := by
            push_cast; ring
      _ = ((z'.val + ((q + j) % 3) * K : ℕ) : ZMod (3 ^ N)) := by rw [h3K, mul_zero, add_zero]
  have h0 := ht4_j 0; simp only [zero_mul, add_zero] at h0
  have h1 := ht4_j 1; simp only [one_mul] at h1
  have h2 := ht4_j 2
  dsimp only; rw [h0, h1, h2]
  have hfz := hf z'
  have hmod3 : q % 3 = 0 ∨ q % 3 = 1 ∨ q % 3 = 2 := by omega
  rcases hmod3 with hq0 | hq1 | hq2
  · have hm1 : (q + 1) % 3 = 1 := by omega
    have hm2 : (q + 2) % 3 = 2 := by omega
    rw [hq0, hm1, hm2]; simp only [zero_mul, add_zero, one_mul]; exact hfz
  · have hm1 : (q + 1) % 3 = 2 := by omega
    have hm2 : (q + 2) % 3 = 0 := by omega
    rw [hq1, hm1, hm2]; simp only [zero_mul, add_zero, one_mul]; linarith
  · have hm1 : (q + 1) % 3 = 0 := by omega
    have hm2 : (q + 2) % 3 = 1 := by omega
    rw [hq2, hm1, hm2]; simp only [zero_mul, add_zero, one_mul]; linarith

private lemma isShellZeroR_resolventFR (N : ℕ) (hN : 1 ≤ N) (f : ZMod (3 ^ N) → ℝ) (hf : isShellZeroR N f) :
    isShellZeroR N (resolventFR N f) := by
  have hiter : ∀ r : ℕ, isShellZeroR N (fun x => f ((t4Map N)^[r] x)) := by
    intro r; induction r with
    | zero => simpa using hf
    | succ r ihr =>
      have hstep : (fun x => f ((t4Map N)^[r + 1] x)) = (fun x => (fun y => f ((t4Map N)^[r] y)) (t4Map N x)) := by
        funext x; exact congrArg f (Function.iterate_succ_apply (t4Map N) r x)
      rw [hstep]; exact isShellZeroR_comp_t4 N hN _ ihr
  intro z; unfold resolventFR
  rw [← mul_add, ← mul_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  have hsum0 : ∑ r ∈ Finset.range (3 ^ N),
      ((1 / 4 : ℝ) ^ r * f ((t4Map N)^[r] ((z.val : ℕ) : ZMod (3 ^ N))) +
       (1 / 4 : ℝ) ^ r * f ((t4Map N)^[r] (((z.val + 3 ^ (N - 1) : ℕ) : ZMod (3 ^ N)))) +
       (1 / 4 : ℝ) ^ r * f ((t4Map N)^[r] (((z.val + 2 * 3 ^ (N - 1) : ℕ) : ZMod (3 ^ N))))) = 0 := by
    apply Finset.sum_eq_zero; intro r _
    rw [← mul_add, ← mul_add, hiter r z, mul_zero]
  rw [hsum0, mul_zero]

/-- General `27`-point quadratic perturbation lemma: for `Q(v) := ∑ x, (c v(x)^2 - (2/5) v(x) v(π x))`
with `c ≥ 0` and any bijection `π : ZMod 27 → ZMod 27`,
`|Q(v₀ + e) - Q(v₀)| ≤ (c + 2/5) * (2 * √(∑ v₀^2) * √(∑ e^2) + ∑ e^2)`! -/
private lemma quad_form_perturb_zmod27 (π : ZMod 27 → ZMod 27) (hπ : Function.Bijective π)
    (c : ℝ) (hc : 0 ≤ c) (v₀ e : ZMod 27 → ℝ) :
    let Q := fun v : ZMod 27 → ℝ => ∑ x : ZMod 27, (c * (v x) ^ 2 - (2 / 5 : ℝ) * (v x * v (π x)))
    |Q (fun x => v₀ x + e x) - Q v₀| ≤
      (c + 2 / 5 : ℝ) * (2 * Real.sqrt (∑ x : ZMod 27, (v₀ x) ^ 2) * Real.sqrt (∑ x : ZMod 27, (e x) ^ 2) +
        ∑ x : ZMod 27, (e x) ^ 2) := by
  intro Q
  have hcs_gen : ∀ (a b : ZMod 27 → ℝ),
      |∑ x : ZMod 27, a x * b x| ≤ Real.sqrt (∑ x : ZMod 27, (a x) ^ 2) * Real.sqrt (∑ x : ZMod 27, (b x) ^ 2) := by
    intro a b
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ZMod 27)) a b
    have ha_nn : 0 ≤ ∑ x : ZMod 27, (a x) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hb_nn : 0 ≤ ∑ x : ZMod 27, (b x) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hprod_sq : (Real.sqrt (∑ x, (a x) ^ 2) * Real.sqrt (∑ x, (b x) ^ 2)) ^ 2 =
        (∑ x, (a x) ^ 2) * (∑ x, (b x) ^ 2) := by
      rw [mul_pow, Real.sq_sqrt ha_nn, Real.sq_sqrt hb_nn]
    rw [← sq_abs] at hsq
    nlinarith [abs_nonneg (∑ x : ZMod 27, a x * b x),
      mul_nonneg (Real.sqrt_nonneg (∑ x : ZMod 27, (a x) ^ 2)) (Real.sqrt_nonneg (∑ x : ZMod 27, (b x) ^ 2)),
      sq_nonneg (|∑ x : ZMod 27, a x * b x| - Real.sqrt (∑ x, (a x) ^ 2) * Real.sqrt (∑ x, (b x) ^ 2))]
  have hv₀_pi : ∑ x : ZMod 27, (v₀ (π x)) ^ 2 = ∑ x : ZMod 27, (v₀ x) ^ 2 :=
    Fintype.sum_bijective π hπ _ _ (fun _ => rfl)
  have he_pi : ∑ x : ZMod 27, (e (π x)) ^ 2 = ∑ x : ZMod 27, (e x) ^ 2 :=
    Fintype.sum_bijective π hπ _ _ (fun _ => rfl)
  have hdiff : Q (fun x => v₀ x + e x) - Q v₀ =
      2 * c * (∑ x, v₀ x * e x) - (2 / 5 : ℝ) * (∑ x, v₀ x * e (π x)) -
      (2 / 5 : ℝ) * (∑ x, e x * v₀ (π x)) + c * (∑ x, (e x) ^ 2) - (2 / 5 : ℝ) * (∑ x, e x * e (π x)) := by
    dsimp only [Q]
    rw [← Finset.sum_sub_distrib]
    have hpt : ∀ x : ZMod 27,
        (c * (v₀ x + e x) ^ 2 - (2 / 5 : ℝ) * ((v₀ x + e x) * (v₀ (π x) + e (π x)))) -
        (c * (v₀ x) ^ 2 - (2 / 5 : ℝ) * (v₀ x * v₀ (π x))) =
        2 * c * (v₀ x * e x) - (2 / 5 : ℝ) * (v₀ x * e (π x)) - (2 / 5 : ℝ) * (e x * v₀ (π x)) +
        c * (e x) ^ 2 - (2 / 5 : ℝ) * (e x * e (π x)) := fun x => by ring
    simp only [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hdiff]
  have h1 := hcs_gen v₀ e
  have h2 := hcs_gen v₀ (fun x => e (π x)); rw [he_pi] at h2
  have h3 := hcs_gen e (fun x => v₀ (π x)); rw [hv₀_pi] at h3
  have h4 := hcs_gen e (fun x => e (π x)); rw [he_pi, Real.mul_self_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at h4
  have he_nn : 0 ≤ ∑ x : ZMod 27, (e x) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  -- Triangle inequality on the 5 terms!
  have htri : |2 * c * (∑ x, v₀ x * e x) - (2 / 5 : ℝ) * (∑ x, v₀ x * e (π x)) -
      (2 / 5 : ℝ) * (∑ x, e x * v₀ (π x)) + c * (∑ x, (e x) ^ 2) - (2 / 5 : ℝ) * (∑ x, e x * e (π x))| ≤
      2 * c * |∑ x, v₀ x * e x| + (2 / 5 : ℝ) * |∑ x, v₀ x * e (π x)| +
      (2 / 5 : ℝ) * |∑ x, e x * v₀ (π x)| + c * (∑ x, (e x) ^ 2) + (2 / 5 : ℝ) * |∑ x, e x * e (π x)| := by
    have ha1 := abs_sub (2 * c * (∑ x, v₀ x * e x) - (2 / 5 : ℝ) * (∑ x, v₀ x * e (π x)) -
      (2 / 5 : ℝ) * (∑ x, e x * v₀ (π x)) + c * (∑ x, (e x) ^ 2)) ((2 / 5 : ℝ) * (∑ x, e x * e (π x)))
    have ha2 := abs_add_le (2 * c * (∑ x, v₀ x * e x) - (2 / 5 : ℝ) * (∑ x, v₀ x * e (π x)) -
      (2 / 5 : ℝ) * (∑ x, e x * v₀ (π x))) (c * (∑ x, (e x) ^ 2))
    have ha3 := abs_sub (2 * c * (∑ x, v₀ x * e x) - (2 / 5 : ℝ) * (∑ x, v₀ x * e (π x)))
      ((2 / 5 : ℝ) * (∑ x, e x * v₀ (π x)))
    have ha4 := abs_sub (2 * c * (∑ x, v₀ x * e x)) ((2 / 5 : ℝ) * (∑ x, v₀ x * e (π x)))
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 2 * c)] at ha4
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 5)] at ha4 ha3 ha1
    rw [abs_mul, abs_of_nonneg hc, abs_of_nonneg he_nn] at ha2
    linarith
  nlinarith

/-- General 5-line Gershgorin / SDD positivity lemma for symmetric `6 × 6` matrices! -/
private lemma sdd_quad_form_pos (E : Fin 6 → Fin 6 → ℝ) (hsym : ∀ i j, E i j = E j i)
    (hsdd : ∀ i : Fin 6, ∑ j ∈ Finset.univ.erase i, |E i j| < E i i)
    (u : Fin 6 → ℝ) (hu : ∃ i, u i ≠ 0) :
    0 < ∑ i : Fin 6, ∑ j : Fin 6, E i j * u i * u j := by
  have h1 : ∑ i : Fin 6, ∑ j : Fin 6, E i j * u i * u j =
      (∑ i : Fin 6, E i i * (u i) ^ 2) + ∑ i : Fin 6, ∑ j ∈ Finset.univ.erase i, E i j * u i * u j := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _
    rw [← Finset.add_sum_erase Finset.univ (fun j => E i j * u i * u j) (Finset.mem_univ i)]
    ring
  have h2 : -(∑ i : Fin 6, ∑ j ∈ Finset.univ.erase i, |E i j| * (((u i) ^ 2 + (u j) ^ 2) / 2)) ≤
      ∑ i : Fin 6, ∑ j ∈ Finset.univ.erase i, E i j * u i * u j := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum; intro i _
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum; intro j _
    have habs : -( |E i j| * |u i * u j| ) ≤ E i j * u i * u j := by
      have := neg_abs_le (E i j * u i * u j)
      rw [mul_assoc, abs_mul, ← mul_assoc] at this
      exact this
    have hamgm : |u i * u j| ≤ ((u i) ^ 2 + (u j) ^ 2) / 2 := by
      rw [abs_mul]; nlinarith [sq_nonneg (|u i| - |u j|), sq_abs (u i), sq_abs (u j)]
    have he_nn : 0 ≤ |E i j| := abs_nonneg _
    nlinarith
  have h3 : ∑ i : Fin 6, ∑ j ∈ Finset.univ.erase i, |E i j| * (((u i) ^ 2 + (u j) ^ 2) / 2) =
      ∑ i : Fin 6, (∑ j ∈ Finset.univ.erase i, |E i j|) * (u i) ^ 2 := by
    have hsplit : ∀ i : Fin 6,
        ∑ j ∈ Finset.univ.erase i, |E i j| * (((u i) ^ 2 + (u j) ^ 2) / 2) =
          (1 / 2 : ℝ) * ((∑ j ∈ Finset.univ.erase i, |E i j|) * (u i) ^ 2) +
          (1 / 2 : ℝ) * (∑ j ∈ Finset.univ.erase i, |E i j| * (u j) ^ 2) := by
      intro i
      have : ∑ j ∈ Finset.univ.erase i, |E i j| * (((u i) ^ 2 + (u j) ^ 2) / 2) =
          ∑ j ∈ Finset.univ.erase i, ((1 / 2 : ℝ) * (|E i j| * (u i) ^ 2) + (1 / 2 : ℝ) * (|E i j| * (u j) ^ 2)) := by
        apply Finset.sum_congr rfl; intro j _; ring
      rw [this, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul]
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hswap : ∑ i : Fin 6, ∑ j ∈ Finset.univ.erase i, |E i j| * (u j) ^ 2 =
        ∑ j : Fin 6, (∑ i ∈ Finset.univ.erase j, |E j i|) * (u j) ^ 2 := by
      have hite : ∀ i : Fin 6, ∑ j ∈ Finset.univ.erase i, |E i j| * (u j) ^ 2 =
          ∑ j : Fin 6, if j ≠ i then |E i j| * (u j) ^ 2 else 0 := by
        intro i; rw [← Finset.sum_filter]
        congr 1; ext j; simp [Finset.mem_erase]
      simp_rw [hite]; rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro j _
      rw [Finset.sum_mul]
      have hite2 : ∑ i ∈ Finset.univ.erase j, |E j i| * (u j) ^ 2 =
          ∑ i : Fin 6, if i ≠ j then |E j i| * (u j) ^ 2 else 0 := by
        rw [← Finset.sum_filter]; congr 1; ext i; simp [Finset.mem_erase]
      rw [hite2]
      apply Finset.sum_congr rfl; intro i _
      by_cases hij : j = i
      · subst hij; simp
      · simp [hij, Ne.symm hij, hsym i j]
    rw [hswap]; ring
  have h4 : ∑ i : Fin 6, (E i i - ∑ j ∈ Finset.univ.erase i, |E i j|) * (u i) ^ 2 ≤
      ∑ i : Fin 6, ∑ j : Fin 6, E i j * u i * u j := by
    rw [h1]
    have hsub : ∑ i : Fin 6, (E i i - ∑ j ∈ Finset.univ.erase i, |E i j|) * (u i) ^ 2 =
        (∑ i : Fin 6, E i i * (u i) ^ 2) - ∑ i : Fin 6, (∑ j ∈ Finset.univ.erase i, |E i j|) * (u i) ^ 2 := by
      rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro i _; ring
    linarith
  rcases hu with ⟨i₀, hi₀⟩
  have hterm_pos : 0 < (E i₀ i₀ - ∑ j ∈ Finset.univ.erase i₀, |E i₀ j|) * (u i₀) ^ 2 :=
    mul_pos (sub_pos.mpr (hsdd i₀)) (sq_pos_of_ne_zero hi₀)
  have hsum_ge := Finset.single_le_sum
    (f := fun i : Fin 6 => (E i i - ∑ j ∈ Finset.univ.erase i, |E i j|) * (u i) ^ 2)
    (fun i _ => mul_nonneg (sub_nonneg.mpr (le_of_lt (hsdd i))) (sq_nonneg _)) (Finset.mem_univ i₀)
  linarith

/-- Integer basis of `V_2 ⊖ V_1` (`ZMod 9`): `e_0..e_5` with `u[z] = -(u[z+3] + u[z+6])`. -/
private def shellBasisZ (j : Fin 6) (x : Fin 9) : ℤ :=
  let z := j.val / 2
  let k := j.val % 2 + 1
  if x.val = z then -1 else if x.val = z + 3 * k then 1 else 0

/-- Exact integer `4 * E_{v_min}(basis[j])` on `Fin 27` (`v_min ∈ {0, 1, 2}`). -/
private def liftE4BasisZ (v_min : ℕ) (j : Fin 6) (y : Fin 27) : ℤ :=
  if y.val % 3 = 0 then 0
  else if (2 ^ v_min * y.val) % 3 = 1 then
    6 * shellBasisZ j ⟨(((2 ^ v_min * y.val) % 27 + 26) % 27) / 3, by omega⟩
  else
    3 * shellBasisZ j ⟨(((2 ^ (v_min + 1) * y.val) % 27 + 26) % 27) / 3, by omega⟩

private lemma zmod9_cases (x : ZMod 9) :
    x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 := by
  have h : x.val < 9 := x.val_lt
  rw [← ZMod.natCast_zmod_val x]
  generalize x.val = n at h ⊢
  match n with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr (Or.inl rfl)
  | 2 => exact Or.inr (Or.inr (Or.inl rfl))
  | 3 => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  | 4 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  | 5 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  | 6 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  | 7 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
  | 8 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))
  | _ + 9 => omega

private lemma liftER_eq_liftE4BasisZ (v_min : ℕ) (u : ZMod 9 → ℝ) (hu : isShellZeroR 2 u) (y : ZMod 27) :
    let coords : Fin 6 → ℝ := fun j => u (((j.val / 2 + 3 * (j.val % 2 + 1) : ℕ) : ZMod 9))
    liftER v_min 2 u y = ∑ j : Fin 6, coords j * ((liftE4BasisZ v_min j ⟨y.val, y.val_lt⟩ : ℝ) / 4) := by
  intro coords
  -- First express u x = ∑ j : Fin 6, coords j * shellBasisZ j ⟨x.val, x.val_lt⟩ for every x : ZMod 9!
  have hu_exp : ∀ x : ZMod 9, u x = ∑ j : Fin 6, coords j * (shellBasisZ j ⟨x.val, x.val_lt⟩ : ℝ) := by
    intro x
    have h0 : u 0 + u 3 + u 6 = 0 := hu ⟨0, by decide⟩
    have h1 : u 1 + u 4 + u 7 = 0 := hu ⟨1, by decide⟩
    have h2 : u 2 + u 5 + u 8 = 0 := hu ⟨2, by decide⟩
    rcases zmod9_cases x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [show (⟨(0 : ZMod 9).val, (0 : ZMod 9).val_lt⟩ : Fin 9) = 0 from Fin.ext (by decide)]
      simp only [Fin.sum_univ_six]; dsimp only [coords, shellBasisZ]; norm_num; linarith
    · rw [show (⟨(1 : ZMod 9).val, (1 : ZMod 9).val_lt⟩ : Fin 9) = 1 from Fin.ext (by decide)]
      simp only [Fin.sum_univ_six]; dsimp only [coords, shellBasisZ]; norm_num; linarith
    · rw [show (⟨(2 : ZMod 9).val, (2 : ZMod 9).val_lt⟩ : Fin 9) = 2 from Fin.ext (by decide)]
      simp only [Fin.sum_univ_six]; dsimp only [coords, shellBasisZ]; norm_num; linarith
    · rw [show (⟨(3 : ZMod 9).val, (3 : ZMod 9).val_lt⟩ : Fin 9) = 3 from Fin.ext (by decide)]
      simp only [Fin.sum_univ_six]; dsimp only [coords, shellBasisZ]; norm_num
    · rw [show (⟨(4 : ZMod 9).val, (4 : ZMod 9).val_lt⟩ : Fin 9) = 4 from Fin.ext (by decide)]
      simp only [Fin.sum_univ_six]; dsimp only [coords, shellBasisZ]; norm_num
    · rw [show (⟨(5 : ZMod 9).val, (5 : ZMod 9).val_lt⟩ : Fin 9) = 5 from Fin.ext (by decide)]
      simp only [Fin.sum_univ_six]; dsimp only [coords, shellBasisZ]; norm_num
    · rw [show (⟨(6 : ZMod 9).val, (6 : ZMod 9).val_lt⟩ : Fin 9) = 6 from Fin.ext (by decide)]
      simp only [Fin.sum_univ_six]; dsimp only [coords, shellBasisZ]; norm_num
    · rw [show (⟨(7 : ZMod 9).val, (7 : ZMod 9).val_lt⟩ : Fin 9) = 7 from Fin.ext (by decide)]
      simp only [Fin.sum_univ_six]; dsimp only [coords, shellBasisZ]; norm_num
    · rw [show (⟨(8 : ZMod 9).val, (8 : ZMod 9).val_lt⟩ : Fin 9) = 8 from Fin.ext (by decide)]
      simp only [Fin.sum_univ_six]; dsimp only [coords, shellBasisZ]; norm_num
  have hsub_val : ∀ m : ℕ, ((2 : ZMod 27) ^ m * y - 1).val = ((2 ^ m * y.val) % 27 + 26) % 27 := by
    intro m
    have h1 : (2 : ZMod 27) ^ m * y - 1 = (((2 ^ m * y.val) % 27 + 26 : ℕ) : ZMod 27) := by
      have hm : (2 : ZMod 27) ^ m * y = (((2 ^ m * y.val) % 27 : ℕ) : ZMod 27) := by
        have hdiv := (Nat.div_add_mod (2 ^ m * y.val) 27).symm
        conv_lhs => rw [← ZMod.natCast_zmod_val y]
        have : (2 : ZMod 27) ^ m * (y.val : ZMod 27) = ((2 ^ m * y.val : ℕ) : ZMod 27) := by push_cast; rfl
        rw [this]; conv_lhs => rw [hdiv, Nat.cast_add, Nat.cast_mul, show ((27 : ℕ) : ZMod 27) = 0 by decide, zero_mul, zero_add]
      rw [hm]; push_cast
      have h27 : (26 : ZMod 27) = -1 := by decide
      rw [h27]; ring
    rw [h1, ZMod.val_natCast]
  unfold liftER
  have hdiv_lt : ∀ m : ℕ, (((2 ^ m * y.val) % 27 + 26) % 27) / 3 < 9 := fun _ => by omega
  by_cases hy0 : y.val % 3 = 0
  · simp only [hy0, ↓reduceIte]; unfold liftE4BasisZ; simp [hy0]
  · by_cases hy1 : (2 ^ v_min * y.val) % 3 = 1
    · simp only [hy0, hy1, ↓reduceIte]
      rw [hu_exp, hsub_val v_min]
      have hcast_v : ((((2 ^ v_min * y.val) % 27 + 26) % 27 / 3 : ℕ) : ZMod 9).val =
          ((2 ^ v_min * y.val) % 27 + 26) % 27 / 3 := by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (hdiv_lt v_min)]
      simp_rw [hcast_v, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _
      unfold liftE4BasisZ; simp only [hy0, hy1, ↓reduceIte]; push_cast; ring
    · simp only [hy0, hy1, ↓reduceIte]
      rw [hu_exp, hsub_val (v_min + 1)]
      have hcast_v : ((((2 ^ (v_min + 1) * y.val) % 27 + 26) % 27 / 3 : ℕ) : ZMod 9).val =
          ((2 ^ (v_min + 1) * y.val) % 27 + 26) % 27 / 3 := by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (hdiv_lt (v_min + 1))]
      simp_rw [hcast_v, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _
      unfold liftE4BasisZ; simp only [hy0, hy1, ↓reduceIte]; push_cast; ring

/-- Master generic upper-bound certifier on `V_2 ⊖ V_1` using tiny-integer `P0 (27 × 6)` and Cholesky `B0 (6 × 6)`! -/
private lemma barrier28_upper_cert (v_min : ℕ) (hv : v_min ≤ 2) (c_num : ℕ)
    (P0 : Fin 27 → Fin 6 → ℤ) (B0 : Fin 6 → Fin 6 → ℤ)
    (p_hi_num r_hi_num : ℕ)
    (hr_ok : (∑ x : Fin 27, ∑ j : Fin 6,
      (4096 * liftE4BasisZ v_min j x - (4 * P0 x j - P0 ⟨(4 * x.val + 1) % 27, by omega⟩ j)) ^ 2) * 16 * 1250 ^ 2 ≤
      9 * (r_hi_num : ℤ) ^ 2 * (4 * 4096) ^ 2)
    (hp_ok : (∑ x : Fin 27, ∑ j : Fin 6, (P0 x j) ^ 2) * 50 ^ 2 ≤ (p_hi_num : ℤ) ^ 2 * 4096 ^ 2)
    (herr_ok : (((c_num : ℚ) / 100 + 2 / 5) *
      (2 * ((p_hi_num : ℚ) / 50) * ((r_hi_num : ℚ) / 1250) + ((r_hi_num : ℚ) / 1250) ^ 2)) ≤ 1 / 125)
    (hsdd_ok :
      let piIdx : Fin 27 → Fin 27 := fun x =>
        ⟨(if v_min = 0 then 8 * x.val + 3 else if v_min = 1 then 2 * x.val + 1 else 8 * x.val + 5) % 27, by omega⟩
      let M0Z : Fin 6 → Fin 6 → ℤ := fun i j =>
        5 * (c_num : ℤ) * (∑ x : Fin 27, P0 x i * P0 x j) -
        100 * (∑ x : Fin 27, (P0 x i * P0 (piIdx x) j + P0 x j * P0 (piIdx x) i))
      let denomM : ℤ := 5 * 100 * 4096 ^ 2
      let EZ : Fin 6 → Fin 6 → ℤ := fun i j =>
        256 ^ 2 * M0Z i j - (if i = j then 256 ^ 2 * (denomM / 125) else 0) -
        denomM * (∑ k : Fin 6, B0 i k * B0 j k)
      ∀ i : Fin 6, ∑ j ∈ Finset.univ.erase i, |EZ i j| < EZ i i) :
    ∀ f : ZMod 9 → ℝ, isShellZeroR 2 f → (∃ x : ZMod 9, f x ≠ 0) →
      lag1Corr 4 (syrStepLR v_min 3 (syrStepLR v_min 2 f)) < (c_num : ℝ) / 100 := by
  intro f hf hne
  -- Reduce lag1Corr 4 (syrStepLR v_min 3 (syrStepLR v_min 2 f)) to ZMod 27 via Theorem 2.1(1)!
  set u := resolventFR 2 f
  set v := resolventFR 3 (liftER v_min 2 u)
  have hu_sh : isShellZeroR 2 u := isShellZeroR_resolventFR 2 (by omega) f hf
  have hu_ne : ∃ x : ZMod 9, u x ≠ 0 := by
    by_contra h0
    have hall : ∀ x : ZMod 9, u x = 0 := fun x => Classical.byContradiction fun hx => h0 ⟨x, hx⟩
    rcases hne with ⟨x₀, hx₀⟩
    have := resolventFR_eq 2 f x₀
    dsimp only [u] at hall
    rw [hall x₀, hall (t4Map 2 x₀)] at this
    exact hx₀ (by linarith)
  have hv_ne : ∃ y : ZMod 27, v y ≠ 0 := by
    by_contra h0
    have hall : ∀ y : ZMod 27, v y = 0 := fun y => Classical.byContradiction fun hy => h0 ⟨y, hy⟩
    rcases hu_ne with ⟨x₀, hx₀⟩
    have h1 := resolventFR_eq 3 (liftER v_min 2 u) (branchEmb v_min 2 0 x₀)
    dsimp only [v] at hall
    rw [hall _, hall _, liftER_branchEmb_zero] at h1
    exact hx₀ (by linarith)
  have hv_norm_pos : 0 < ∑ x : ZMod 27, (v x) ^ 2 := by
    rcases hv_ne with ⟨y₀, hy₀⟩
    have hge := Finset.single_le_sum (f := fun x : ZMod 27 => (v x) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ y₀)
    exact lt_of_lt_of_le (sq_pos_of_ne_zero hy₀) hge
  have hlag_eq : lag1Corr 4 (syrStepLR v_min 3 (syrStepLR v_min 2 f)) =
      (2 / 5 : ℝ) * ((∑ x : ZMod 27, v x * v (piMap v_min 3 x)) / (∑ x : ZMod 27, (v x) ^ 2)) := by
    have h1 := (exact_all_n_three_adic_mub_jacobi_gauss_and_two_cycle_splitting.1 v_min 3 hv v).2.2
    exact h1
  rw [hlag_eq]
  -- Goal reduces to 0 < Q(v) := ∑ x : ZMod 27, (c * (v x)^2 - (2/5) * v x * v (piMap v_min 3 x))!
  let c : ℝ := (c_num : ℝ) / 100
  have hc_nn : 0 ≤ c := by dsimp only [c]; positivity
  suffices hQpos : 0 < ∑ x : ZMod 27, (c * (v x) ^ 2 - (2 / 5 : ℝ) * (v x * v (piMap v_min 3 x))) by
    have hsplit : ∑ x : ZMod 27, (c * (v x) ^ 2 - (2 / 5 : ℝ) * (v x * v (piMap v_min 3 x))) =
        c * (∑ x : ZMod 27, (v x) ^ 2) - (2 / 5 : ℝ) * (∑ x : ZMod 27, v x * v (piMap v_min 3 x)) := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [hsplit] at hQpos
    dsimp only [c] at hQpos
    rw [show (2 / 5 : ℝ) * ((∑ x : ZMod 27, v x * v (piMap v_min 3 x)) / (∑ x : ZMod 27, (v x) ^ 2)) =
      ((2 / 5 : ℝ) * ∑ x : ZMod 27, v x * v (piMap v_min 3 x)) / (∑ x : ZMod 27, (v x) ^ 2) by ring,
      div_lt_iff₀ hv_norm_pos]
    linarith
  -- Express v = v₀ + e where v₀ x = ∑ j : Fin 6, coords j * (P0 ⟨x.val, _⟩ j / 4096)!
  let coords : Fin 6 → ℝ := fun j => u (((j.val / 2 + 3 * (j.val % 2 + 1) : ℕ) : ZMod 9))
  have hcoords_ne : ∃ j : Fin 6, coords j ≠ 0 := by
    by_contra h0
    have hall : ∀ j : Fin 6, coords j = 0 := fun j => Classical.byContradiction fun hj => h0 ⟨j, hj⟩
    rcases hu_ne with ⟨x₀, hx₀⟩
    have hsh0 : u 0 + u 3 + u 6 = 0 := hu_sh ⟨0, by decide⟩
    have hsh1 : u 1 + u 4 + u 7 = 0 := hu_sh ⟨1, by decide⟩
    have hsh2 : u 2 + u 5 + u 8 = 0 := hu_sh ⟨2, by decide⟩
    have hc0 := hall 0; have hc1 := hall 1; have hc2 := hall 2; have hc3 := hall 3; have hc4 := hall 4; have hc5 := hall 5
    dsimp only [coords] at hc0 hc1 hc2 hc3 hc4 hc5
    norm_num at hc0 hc1 hc2 hc3 hc4 hc5
    rcases zmod9_cases x₀ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hx₀ (by linarith)
    · exact hx₀ (by linarith)
    · exact hx₀ (by linarith)
    · exact hx₀ hc0
    · exact hx₀ hc2
    · exact hx₀ hc4
    · exact hx₀ hc1
    · exact hx₀ hc3
    · exact hx₀ hc5
  let v₀ : ZMod 27 → ℝ := fun x => ∑ j : Fin 6, coords j * ((P0 ⟨x.val, x.val_lt⟩ j : ℝ) / 4096)
  let e : ZMod 27 → ℝ := fun x => v x - v₀ x
  have hv_eq : v = fun x => v₀ x + e x := funext fun x => by dsimp only [e]; ring
  let uNorm2 : ℝ := ∑ j : Fin 6, (coords j) ^ 2
  have huNorm2_pos : 0 < uNorm2 := by
    rcases hcoords_ne with ⟨j₀, hj₀⟩
    have hge := Finset.single_le_sum (f := fun j : Fin 6 => (coords j) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j₀)
    exact lt_of_lt_of_le (sq_pos_of_ne_zero hj₀) hge
  -- Bound ∑ x, (v₀ x)^2 ≤ p_hi^2 * uNorm2 and ∑ x, (e x)^2 ≤ r_hi^2 * uNorm2!
  have hv₀_sq_le : ∑ x : ZMod 27, (v₀ x) ^ 2 ≤ ((p_hi_num : ℝ) / 50) ^ 2 * uNorm2 := by
    have hpt : ∀ x : ZMod 27, (v₀ x) ^ 2 ≤ uNorm2 * ∑ j : Fin 6, ((P0 ⟨x.val, x.val_lt⟩ j : ℝ) / 4096) ^ 2 := by
      intro x; dsimp only [v₀, uNorm2]
      exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ coords (fun j => (P0 ⟨x.val, x.val_lt⟩ j : ℝ) / 4096)
    have hsum1 : ∑ x : ZMod 27, (v₀ x) ^ 2 ≤ uNorm2 * ∑ x : ZMod 27, ∑ j : Fin 6, ((P0 ⟨x.val, x.val_lt⟩ j : ℝ) / 4096) ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun x _ => hpt x
    have hbij27 : ∑ x : ZMod 27, ∑ j : Fin 6, ((P0 ⟨x.val, x.val_lt⟩ j : ℝ) / 4096) ^ 2 =
        ((∑ x : Fin 27, ∑ j : Fin 6, (P0 x j) ^ 2 : ℤ) : ℝ) / (4096 : ℝ) ^ 2 := by
      have h1 : ∑ x : ZMod 27, ∑ j : Fin 6, ((P0 ⟨x.val, x.val_lt⟩ j : ℝ) / 4096) ^ 2 =
          ∑ x : Fin 27, ∑ j : Fin 6, ((P0 x j : ℝ) / 4096) ^ 2 := by
        refine Fintype.sum_bijective (fun x : ZMod 27 => (⟨x.val, x.val_lt⟩ : Fin 27))
          ⟨fun a b h => ZMod.val_injective 27 (congrArg Fin.val h),
           fun k => ⟨(k.val : ZMod 27), Fin.ext (by dsimp only; rw [ZMod.val_natCast, Nat.mod_eq_of_lt k.isLt])⟩⟩
          _ _ (fun _ => rfl)
      rw [h1]; push_cast
      simp_rw [div_pow, ← Finset.sum_div]
    rw [hbij27] at hsum1
    have hpR : ((∑ x : Fin 27, ∑ j : Fin 6, (P0 x j) ^ 2 : ℤ) : ℝ) * 50 ^ 2 ≤ ((p_hi_num : ℝ) ^ 2) * 4096 ^ 2 := by
      exact_mod_cast hp_ok
    have hdiv : ((∑ x : Fin 27, ∑ j : Fin 6, (P0 x j) ^ 2 : ℤ) : ℝ) / 4096 ^ 2 ≤ ((p_hi_num : ℝ) / 50) ^ 2 := by
      rw [div_le_iff₀ (by positivity), div_pow]; linarith
    nlinarith
  have he_sq_le : ∑ x : ZMod 27, (e x) ^ 2 ≤ ((r_hi_num : ℝ) / 1250) ^ 2 * uNorm2 := by
    let r : ZMod 27 → ℝ := fun x => e x - (1 / 4 : ℝ) * e (t4Map 3 x)
    have hr_expr : ∀ x : ZMod 27, r x =
        ∑ j : Fin 6, coords j * (((4096 * liftE4BasisZ v_min j ⟨x.val, x.val_lt⟩ -
          (4 * P0 ⟨x.val, x.val_lt⟩ j - P0 ⟨(4 * x.val + 1) % 27, by omega⟩ j) : ℤ) : ℝ) / (4 * 4096)) := by
      intro x; dsimp only [r, e]
      have hres := resolventFR_eq 3 (liftER v_min 2 u) x
      have h1 : v x - v₀ x - (1 / 4 : ℝ) * (v (t4Map 3 x) - v₀ (t4Map 3 x)) =
          liftER v_min 2 u x - (v₀ x - (1 / 4 : ℝ) * v₀ (t4Map 3 x)) := by dsimp only [v]; linarith
      rw [h1, liftER_eq_liftE4BasisZ v_min u hu_sh x]
      have ht4_val : (t4Map 3 x).val = (4 * x.val + 1) % 27 := by
        unfold t4Map
        have : (4 : ZMod 27) * x + 1 = ((4 * x.val + 1 : ℕ) : ZMod 27) := by
          conv_lhs => rw [← ZMod.natCast_zmod_val x]
          push_cast; rfl
        rw [this, ZMod.val_natCast]; norm_num
      dsimp only [v₀]
      have hv_t4 : (∑ j : Fin 6, coords j * ((P0 ⟨(t4Map 3 x).val, (t4Map 3 x).val_lt⟩ j : ℝ) / 4096)) =
          ∑ j : Fin 6, coords j * ((P0 ⟨(4 * x.val + 1) % 27, by omega⟩ j : ℝ) / 4096) := by
        have hfin : (⟨(t4Map 3 x).val, (t4Map 3 x).val_lt⟩ : Fin 27) = ⟨(4 * x.val + 1) % 27, by omega⟩ :=
          Fin.ext ht4_val
        simp_rw [hfin]
      rw [hv_t4, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro j _; dsimp only [coords]; push_cast; ring
    have hr_sq_le : ∑ x : ZMod 27, (r x) ^ 2 ≤
        (((∑ x : Fin 27, ∑ j : Fin 6,
          (4096 * liftE4BasisZ v_min j x - (4 * P0 x j - P0 ⟨(4 * x.val + 1) % 27, by omega⟩ j)) ^ 2 : ℤ) : ℝ) /
          (4 * 4096 : ℝ) ^ 2) * uNorm2 := by
      have hpt : ∀ x : ZMod 27, (r x) ^ 2 ≤ uNorm2 * ∑ j : Fin 6,
          (((4096 * liftE4BasisZ v_min j ⟨x.val, x.val_lt⟩ -
            (4 * P0 ⟨x.val, x.val_lt⟩ j - P0 ⟨(4 * x.val + 1) % 27, by omega⟩ j) : ℤ) : ℝ) / (4 * 4096)) ^ 2 := by
        intro x; rw [hr_expr x]; dsimp only [uNorm2]
        exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ coords _
      have hsum1 := Finset.sum_le_sum fun x (_ : x ∈ (Finset.univ : Finset (ZMod 27))) => hpt x
      rw [← Finset.mul_sum] at hsum1
      have hbij27 : ∑ x : ZMod 27, ∑ j : Fin 6,
          (((4096 * liftE4BasisZ v_min j ⟨x.val, x.val_lt⟩ -
            (4 * P0 ⟨x.val, x.val_lt⟩ j - P0 ⟨(4 * x.val + 1) % 27, by omega⟩ j) : ℤ) : ℝ) / (4 * 4096)) ^ 2 =
          ((∑ x : Fin 27, ∑ j : Fin 6,
            (4096 * liftE4BasisZ v_min j x - (4 * P0 x j - P0 ⟨(4 * x.val + 1) % 27, by omega⟩ j)) ^ 2 : ℤ) : ℝ) /
            (4 * 4096 : ℝ) ^ 2 := by
        have h1 : ∑ x : ZMod 27, ∑ j : Fin 6,
            (((4096 * liftE4BasisZ v_min j ⟨x.val, x.val_lt⟩ -
              (4 * P0 ⟨x.val, x.val_lt⟩ j - P0 ⟨(4 * x.val + 1) % 27, by omega⟩ j) : ℤ) : ℝ) / (4 * 4096)) ^ 2 =
            ∑ x : Fin 27, ∑ j : Fin 6,
            (((4096 * liftE4BasisZ v_min j x -
              (4 * P0 x j - P0 ⟨(4 * x.val + 1) % 27, by omega⟩ j) : ℤ) : ℝ) / (4 * 4096)) ^ 2 := by
          refine Fintype.sum_bijective (fun x : ZMod 27 => (⟨x.val, x.val_lt⟩ : Fin 27))
            ⟨fun a b h => ZMod.val_injective 27 (congrArg Fin.val h),
             fun k => ⟨(k.val : ZMod 27), Fin.ext (by dsimp only; rw [ZMod.val_natCast, Nat.mod_eq_of_lt k.isLt])⟩⟩
            _ _ (fun _ => rfl)
        rw [h1]; push_cast; simp_rw [div_pow, ← Finset.sum_div]
      rw [hbij27] at hsum1; linarith
    have he_res := resolventFR_l2_bound 3 e r (fun _ => rfl)
    have hrR : ((∑ x : Fin 27, ∑ j : Fin 6,
        (4096 * liftE4BasisZ v_min j x - (4 * P0 x j - P0 ⟨(4 * x.val + 1) % 27, by omega⟩ j)) ^ 2 : ℤ) : ℝ) *
        16 * 1250 ^ 2 ≤ 9 * ((r_hi_num : ℝ) ^ 2) * (4 * 4096 : ℝ) ^ 2 := by exact_mod_cast hr_ok
    have hdiv : (16 / 9 : ℝ) * (((∑ x : Fin 27, ∑ j : Fin 6,
        (4096 * liftE4BasisZ v_min j x - (4 * P0 x j - P0 ⟨(4 * x.val + 1) % 27, by omega⟩ j)) ^ 2 : ℤ) : ℝ) /
        (4 * 4096 : ℝ) ^ 2) ≤ ((r_hi_num : ℝ) / 1250) ^ 2 := by
      rw [div_pow, show (16 / 9 : ℝ) * (((∑ x : Fin 27, ∑ j : Fin 6,
        (4096 * liftE4BasisZ v_min j x - (4 * P0 x j - P0 ⟨(4 * x.val + 1) % 27, by omega⟩ j)) ^ 2 : ℤ) : ℝ) /
        (4 * 4096 : ℝ) ^ 2) =
        (((∑ x : Fin 27, ∑ j : Fin 6,
          (4096 * liftE4BasisZ v_min j x - (4 * P0 x j - P0 ⟨(4 * x.val + 1) % 27, by omega⟩ j)) ^ 2 : ℤ) : ℝ) * 16) /
        (9 * (4 * 4096 : ℝ) ^ 2) by ring, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    calc
      ∑ x : ZMod 27, (e x) ^ 2
          ≤ (16 / 9 : ℝ) * ∑ x : ZMod 27, (r x) ^ 2 := he_res
      _ ≤ (16 / 9 : ℝ) * ((((∑ x : Fin 27, ∑ j : Fin 6,
            (4096 * liftE4BasisZ v_min j x - (4 * P0 x j - P0 ⟨(4 * x.val + 1) % 27, by omega⟩ j)) ^ 2 : ℤ) : ℝ) /
            (4 * 4096 : ℝ) ^ 2) * uNorm2) := mul_le_mul_of_nonneg_left hr_sq_le (by norm_num)
      _ = ((16 / 9 : ℝ) * (((∑ x : Fin 27, ∑ j : Fin 6,
            (4096 * liftE4BasisZ v_min j x - (4 * P0 x j - P0 ⟨(4 * x.val + 1) % 27, by omega⟩ j)) ^ 2 : ℤ) : ℝ) /
            (4 * 4096 : ℝ) ^ 2)) * uNorm2 := by ring
      _ ≤ ((r_hi_num : ℝ) / 1250) ^ 2 * uNorm2 := mul_le_mul_of_nonneg_right hdiv huNorm2_pos.le
  -- Apply perturbation lemma to Q(v₀ + e) - Q(v₀): |Q(v) - Q(v₀)| ≤ (1 / 125) * uNorm2!
  have hpert := quad_form_perturb_zmod27 (piMap v_min 3) (piMap_bijective v_min 3) c hc_nn v₀ e
  have hsqrt_v₀ : Real.sqrt (∑ x : ZMod 27, (v₀ x) ^ 2) ≤ ((p_hi_num : ℝ) / 50) * Real.sqrt uNorm2 := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (p_hi_num : ℝ) / 50), ← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt hv₀_sq_le
  have hsqrt_e : Real.sqrt (∑ x : ZMod 27, (e x) ^ 2) ≤ ((r_hi_num : ℝ) / 1250) * Real.sqrt uNorm2 := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (r_hi_num : ℝ) / 1250), ← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt he_sq_le
  have herr_R : (c + 2 / 5 : ℝ) * (2 * ((p_hi_num : ℝ) / 50) * ((r_hi_num : ℝ) / 1250) +
      ((r_hi_num : ℝ) / 1250) ^ 2) ≤ 1 / 125 := by
    have h := (Rat.cast_le (K := ℝ)).mpr herr_ok
    dsimp only [c]; push_cast at h; exact h
  have hpert_u : |∑ x : ZMod 27, (c * (v x) ^ 2 - (2 / 5 : ℝ) * (v x * v (piMap v_min 3 x))) -
      ∑ x : ZMod 27, (c * (v₀ x) ^ 2 - (2 / 5 : ℝ) * (v₀ x * v₀ (piMap v_min 3 x)))| ≤
      (1 / 125 : ℝ) * uNorm2 := by
    have h1 : (2 * Real.sqrt (∑ x : ZMod 27, (v₀ x) ^ 2) * Real.sqrt (∑ x : ZMod 27, (e x) ^ 2) +
        ∑ x : ZMod 27, (e x) ^ 2) ≤
        (2 * ((p_hi_num : ℝ) / 50) * ((r_hi_num : ℝ) / 1250) + ((r_hi_num : ℝ) / 1250) ^ 2) * uNorm2 := by
      have hmul := mul_le_mul hsqrt_v₀ hsqrt_e (Real.sqrt_nonneg _) (by positivity)
      have hsq : Real.sqrt uNorm2 * Real.sqrt uNorm2 = uNorm2 := Real.mul_self_sqrt huNorm2_pos.le
      have hmul' : Real.sqrt (∑ x : ZMod 27, (v₀ x) ^ 2) * Real.sqrt (∑ x : ZMod 27, (e x) ^ 2) ≤
          ((p_hi_num : ℝ) / 50) * ((r_hi_num : ℝ) / 1250) * uNorm2 := by
        calc
          Real.sqrt (∑ x : ZMod 27, (v₀ x) ^ 2) * Real.sqrt (∑ x : ZMod 27, (e x) ^ 2)
              ≤ (((p_hi_num : ℝ) / 50) * Real.sqrt uNorm2) * (((r_hi_num : ℝ) / 1250) * Real.sqrt uNorm2) := hmul
          _ = ((p_hi_num : ℝ) / 50) * ((r_hi_num : ℝ) / 1250) * (Real.sqrt uNorm2 * Real.sqrt uNorm2) := by ring
          _ = ((p_hi_num : ℝ) / 50) * ((r_hi_num : ℝ) / 1250) * uNorm2 := by rw [hsq]
      linarith
    have h2 : |∑ x : ZMod 27, (c * (v x) ^ 2 - (2 / 5 : ℝ) * (v x * v (piMap v_min 3 x))) -
        ∑ x : ZMod 27, (c * (v₀ x) ^ 2 - (2 / 5 : ℝ) * (v₀ x * v₀ (piMap v_min 3 x)))| ≤
        (c + 2 / 5 : ℝ) * (2 * Real.sqrt (∑ x : ZMod 27, (v₀ x) ^ 2) * Real.sqrt (∑ x : ZMod 27, (e x) ^ 2) +
          ∑ x : ZMod 27, (e x) ^ 2) := by
      simpa only [hv_eq] using hpert
    calc
      |∑ x : ZMod 27, (c * (v x) ^ 2 - (2 / 5 : ℝ) * (v x * v (piMap v_min 3 x))) -
          ∑ x : ZMod 27, (c * (v₀ x) ^ 2 - (2 / 5 : ℝ) * (v₀ x * v₀ (piMap v_min 3 x)))|
          ≤ (c + 2 / 5 : ℝ) * (2 * Real.sqrt (∑ x : ZMod 27, (v₀ x) ^ 2) * Real.sqrt (∑ x : ZMod 27, (e x) ^ 2) +
              ∑ x : ZMod 27, (e x) ^ 2) := h2
      _ ≤ (c + 2 / 5 : ℝ) * ((2 * ((p_hi_num : ℝ) / 50) * ((r_hi_num : ℝ) / 1250) +
            ((r_hi_num : ℝ) / 1250) ^ 2) * uNorm2) := mul_le_mul_of_nonneg_left h1 (by linarith)
      _ = ((c + 2 / 5 : ℝ) * (2 * ((p_hi_num : ℝ) / 50) * ((r_hi_num : ℝ) / 1250) +
            ((r_hi_num : ℝ) / 1250) ^ 2)) * uNorm2 := by ring
      _ ≤ (1 / 125 : ℝ) * uNorm2 := mul_le_mul_of_nonneg_right herr_R huNorm2_pos.le
  -- Finally prove (1 / 125) * uNorm2 < Q(v₀) via Cholesky B0 + SDD E!
  let piIdx : Fin 27 → Fin 27 := fun x =>
    ⟨(if v_min = 0 then 8 * x.val + 3 else if v_min = 1 then 2 * x.val + 1 else 8 * x.val + 5) % 27, by omega⟩
  let M0Z : Fin 6 → Fin 6 → ℤ := fun i j =>
    5 * (c_num : ℤ) * (∑ x : Fin 27, P0 x i * P0 x j) -
    100 * (∑ x : Fin 27, (P0 x i * P0 (piIdx x) j + P0 x j * P0 (piIdx x) i))
  let denomM : ℤ := 5 * 100 * 4096 ^ 2
  let EZ : Fin 6 → Fin 6 → ℤ := fun i j =>
    256 ^ 2 * M0Z i j - (if i = j then 256 ^ 2 * (denomM / 125) else 0) -
    denomM * (∑ k : Fin 6, B0 i k * B0 j k)
  have hQ0_eq : ∑ x : ZMod 27, (c * (v₀ x) ^ 2 - (2 / 5 : ℝ) * (v₀ x * v₀ (piMap v_min 3 x))) =
      (1 / ((denomM : ℝ))) * ∑ i : Fin 6, ∑ j : Fin 6, (M0Z i j : ℝ) * coords i * coords j := by
    have hpi_val : ∀ x : ZMod 27, (piMap v_min 3 x).val = (piIdx ⟨x.val, x.val_lt⟩).val := by
      intro x; unfold piMap; dsimp only [piIdx]
      split_ifs
      · have h1 : (8 : ZMod 27) * x + 3 = ((8 * x.val + 3 : ℕ) : ZMod 27) := by
          conv_lhs => rw [← ZMod.natCast_zmod_val x]
          push_cast; rfl
        rw [h1, ZMod.val_natCast]; norm_num
      · have h1 : (2 : ZMod 27) * x + 1 = ((2 * x.val + 1 : ℕ) : ZMod 27) := by
          conv_lhs => rw [← ZMod.natCast_zmod_val x]
          push_cast; rfl
        rw [h1, ZMod.val_natCast]; norm_num
      · have h1 : (8 : ZMod 27) * x + 5 = ((8 * x.val + 5 : ℕ) : ZMod 27) := by
          conv_lhs => rw [← ZMod.natCast_zmod_val x]
          push_cast; rfl
        rw [h1, ZMod.val_natCast]; norm_num
    -- Expand v₀ x ^ 2 and v₀ x * v₀ (piMap x) as double sums over Fin 6 × Fin 6!
    have hsum_sq : ∑ x : ZMod 27, (v₀ x) ^ 2 =
        ∑ i : Fin 6, ∑ j : Fin 6, (∑ x : Fin 27, (P0 x i : ℝ) * (P0 x j : ℝ)) / 4096 ^ 2 * coords i * coords j := by
      have h1 : ∑ x : ZMod 27, (v₀ x) ^ 2 = ∑ x : Fin 27, (∑ i : Fin 6, coords i * ((P0 x i : ℝ) / 4096)) ^ 2 :=
        Fintype.sum_bijective (fun x : ZMod 27 => (⟨x.val, x.val_lt⟩ : Fin 27))
          ⟨fun a b h => ZMod.val_injective 27 (congrArg Fin.val h),
           fun k => ⟨(k.val : ZMod 27), Fin.ext (by dsimp only; rw [ZMod.val_natCast, Nat.mod_eq_of_lt k.isLt])⟩⟩
          _ _ (fun _ => rfl)
      rw [h1]
      have hsq : ∀ x : Fin 27, (∑ i : Fin 6, coords i * ((P0 x i : ℝ) / 4096)) ^ 2 =
          ∑ i : Fin 6, ∑ j : Fin 6, ((P0 x i : ℝ) * (P0 x j : ℝ)) / 4096 ^ 2 * coords i * coords j := by
        intro x; rw [sq, Finset.sum_mul]; apply Finset.sum_congr rfl; intro i _
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
      simp_rw [hsq]
      rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro i _
      rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro j _
      simp_rw [← Finset.sum_mul, ← Finset.sum_div]
    have hsum_ip : ∑ x : ZMod 27, v₀ x * v₀ (piMap v_min 3 x) =
        ∑ i : Fin 6, ∑ j : Fin 6,
          ((∑ x : Fin 27, ((P0 x i : ℝ) * (P0 (piIdx x) j : ℝ) + (P0 x j : ℝ) * (P0 (piIdx x) i : ℝ))) /
            (2 * 4096 ^ 2)) * coords i * coords j := by
      have h1 : ∑ x : ZMod 27, v₀ x * v₀ (piMap v_min 3 x) =
          ∑ x : Fin 27, (∑ i : Fin 6, coords i * ((P0 x i : ℝ) / 4096)) *
            (∑ j : Fin 6, coords j * ((P0 (piIdx x) j : ℝ) / 4096)) := by
        refine Fintype.sum_bijective (fun x : ZMod 27 => (⟨x.val, x.val_lt⟩ : Fin 27))
          ⟨fun a b h => ZMod.val_injective 27 (congrArg Fin.val h),
           fun k => ⟨(k.val : ZMod 27), Fin.ext (by dsimp only; rw [ZMod.val_natCast, Nat.mod_eq_of_lt k.isLt])⟩⟩
          _ _ ?_
        intro x; dsimp only [v₀]
        have hfin : (⟨(piMap v_min 3 x).val, (piMap v_min 3 x).val_lt⟩ : Fin 27) = piIdx ⟨x.val, x.val_lt⟩ :=
          Fin.ext (hpi_val x)
        simp_rw [hfin]
      rw [h1]
      have hsym_ip : ∀ x : Fin 27,
          (∑ i : Fin 6, coords i * ((P0 x i : ℝ) / 4096)) *
            (∑ j : Fin 6, coords j * ((P0 (piIdx x) j : ℝ) / 4096)) =
          ∑ i : Fin 6, ∑ j : Fin 6,
            (((P0 x i : ℝ) * (P0 (piIdx x) j : ℝ) + (P0 x j : ℝ) * (P0 (piIdx x) i : ℝ)) / (2 * 4096 ^ 2)) *
              coords i * coords j := by
        intro x
        have hA : (∑ i : Fin 6, coords i * ((P0 x i : ℝ) / 4096)) *
            (∑ j : Fin 6, coords j * ((P0 (piIdx x) j : ℝ) / 4096)) =
            ∑ i : Fin 6, ∑ j : Fin 6, ((P0 x i : ℝ) * (P0 (piIdx x) j : ℝ) / 4096 ^ 2) * coords i * coords j := by
          rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro i _
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
        have hB : (∑ i : Fin 6, coords i * ((P0 x i : ℝ) / 4096)) *
            (∑ j : Fin 6, coords j * ((P0 (piIdx x) j : ℝ) / 4096)) =
            ∑ i : Fin 6, ∑ j : Fin 6, ((P0 x j : ℝ) * (P0 (piIdx x) i : ℝ) / 4096 ^ 2) * coords i * coords j := by
          rw [hA, Finset.sum_comm]; apply Finset.sum_congr rfl; intro i _
          apply Finset.sum_congr rfl; intro j _; ring
        have havg : ∀ a b : ℝ, a = b → a = (a + b) / 2 := fun a b h => by linarith
        have hAB : (∑ i : Fin 6, ∑ j : Fin 6, ((P0 x i : ℝ) * (P0 (piIdx x) j : ℝ) / 4096 ^ 2) * coords i * coords j) =
            ∑ i : Fin 6, ∑ j : Fin 6, ((P0 x j : ℝ) * (P0 (piIdx x) i : ℝ) / 4096 ^ 2) * coords i * coords j :=
          hA.symm.trans hB
        rw [hA, havg _ _ hAB]
        rw [← Finset.sum_add_distrib, Finset.sum_div]
        apply Finset.sum_congr rfl; intro i _
        rw [← Finset.sum_add_distrib, Finset.sum_div]
        apply Finset.sum_congr rfl; intro j _; ring
      simp_rw [hsym_ip]
      rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro i _
      rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro j _
      simp_rw [← Finset.sum_mul, ← Finset.sum_div]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum_sq, hsum_ip]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro j _
    dsimp only [M0Z, denomM, c]; push_cast; ring
  -- SDD positivity of EZ!
  have hEZ_sym : ∀ i j : Fin 6, (EZ i j : ℝ) = (EZ j i : ℝ) := by
    intro i j; dsimp only [EZ, M0Z]
    have hM : M0Z i j = M0Z j i := by
      dsimp only [M0Z]
      have hs1 : ∑ x : Fin 27, P0 x i * P0 x j = ∑ x : Fin 27, P0 x j * P0 x i :=
        Finset.sum_congr rfl fun x _ => mul_comm _ _
      have hs2 : ∑ x : Fin 27, (P0 x i * P0 (piIdx x) j + P0 x j * P0 (piIdx x) i) =
          ∑ x : Fin 27, (P0 x j * P0 (piIdx x) i + P0 x i * P0 (piIdx x) j) :=
        Finset.sum_congr rfl fun x _ => add_comm _ _
      rw [hs1, hs2]
    have hB : ∑ k : Fin 6, B0 i k * B0 j k = ∑ k : Fin 6, B0 j k * B0 i k :=
      Finset.sum_congr rfl fun k _ => mul_comm _ _
    have heq_ij : (if i = j then (256 : ℤ) ^ 2 * (denomM / 125) else 0) =
        (if j = i then (256 : ℤ) ^ 2 * (denomM / 125) else 0) := by
      by_cases h : i = j <;> simp [h, eq_comm]
    exact_mod_cast (show EZ i j = EZ j i by dsimp only [EZ]; rw [hM, hB, heq_ij])
  have hEZ_sdd : ∀ i : Fin 6, ∑ j ∈ Finset.univ.erase i, |(EZ i j : ℝ)| < (EZ i i : ℝ) := by
    intro i
    have hZ : ∑ j ∈ Finset.univ.erase i, |EZ i j| < EZ i i := hsdd_ok i
    have hR : ((∑ j ∈ Finset.univ.erase i, |EZ i j| : ℤ) : ℝ) < (EZ i i : ℝ) := by exact_mod_cast hZ
    simpa [Int.cast_sum, Int.cast_abs] using hR
  have hE_pos : 0 < ∑ i : Fin 6, ∑ j : Fin 6, (EZ i j : ℝ) * coords i * coords j :=
    sdd_quad_form_pos (fun i j => (EZ i j : ℝ)) hEZ_sym hEZ_sdd coords hcoords_ne
  -- Identity: ∑ i, ∑ j, EZ i j * u_i * u_j = 256^2 * (denomM * (Q(v₀) - (1/125) * uNorm2)) - denomM * ∑ k, (∑ i, B0 i k * u_i)^2!
  have hchol_nn : 0 ≤ ∑ k : Fin 6, (∑ i : Fin 6, (B0 i k : ℝ) * coords i) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hdecomp : ∑ i : Fin 6, ∑ j : Fin 6, (EZ i j : ℝ) * coords i * coords j =
      (256 : ℝ) ^ 2 * (denomM : ℝ) *
        ((∑ x : ZMod 27, (c * (v₀ x) ^ 2 - (2 / 5 : ℝ) * (v₀ x * v₀ (piMap v_min 3 x)))) - (1 / 125 : ℝ) * uNorm2) -
      (denomM : ℝ) * ∑ k : Fin 6, (∑ i : Fin 6, (B0 i k : ℝ) * coords i) ^ 2 := by
    rw [hQ0_eq]
    have hden_ne : (denomM : ℝ) ≠ 0 := by dsimp only [denomM]; norm_num
    have hdiv125 : ((denomM / 125 : ℤ) : ℝ) = (denomM : ℝ) / 125 := by dsimp only [denomM]; norm_num
    have hB_exp : ∑ k : Fin 6, (∑ i : Fin 6, (B0 i k : ℝ) * coords i) ^ 2 =
        ∑ i : Fin 6, ∑ j : Fin 6, (∑ k : Fin 6, (B0 i k : ℝ) * (B0 j k : ℝ)) * coords i * coords j := by
      have hsq : ∀ k : Fin 6, (∑ i : Fin 6, (B0 i k : ℝ) * coords i) ^ 2 =
          ∑ i : Fin 6, ∑ j : Fin 6, ((B0 i k : ℝ) * (B0 j k : ℝ)) * coords i * coords j := by
        intro k; rw [sq, Finset.sum_mul]; apply Finset.sum_congr rfl; intro i _
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
      simp_rw [hsq]
      rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro i _
      rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro j _
      rw [Finset.sum_mul, Finset.sum_mul]
    have hu_diag : uNorm2 = ∑ i : Fin 6, ∑ j : Fin 6, (if i = j then (1 : ℝ) else 0) * coords i * coords j := by
      dsimp only [uNorm2]
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.sum_eq_single i]
      · simp [sq]
      · intro j _ hji; simp [Ne.symm hji]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [hB_exp, mul_sub, show (256 : ℝ) ^ 2 * (denomM : ℝ) * ((1 / (denomM : ℝ)) *
      ∑ i : Fin 6, ∑ j : Fin 6, (M0Z i j : ℝ) * coords i * coords j) =
      (256 : ℝ) ^ 2 * ∑ i : Fin 6, ∑ j : Fin 6, (M0Z i j : ℝ) * coords i * coords j by field_simp [hden_ne]]
    rw [hu_diag]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro j _
    dsimp only [EZ]; push_cast
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte, hdiv125]; ring
    · simp only [hij, ↓reduceIte]; ring
  have hQ0_gt : (1 / 125 : ℝ) * uNorm2 < ∑ x : ZMod 27, (c * (v₀ x) ^ 2 - (2 / 5 : ℝ) * (v₀ x * v₀ (piMap v_min 3 x))) := by
    have hden_pos : (0 : ℝ) < (denomM : ℝ) := by dsimp only [denomM]; norm_num
    nlinarith
  have hle_pert := abs_le.mp hpert_u
  linarith

/-- Master generic lower-bound witness certifier on `V_2 ⊖ V_1` using tiny-integer `u_vec (9)` and `v0_int (27)` (`S = 1024`)! -/
private lemma barrier28_lower_cert (v_min : ℕ) (hv : v_min ≤ 2) (c_num : ℕ)
    (uZ : Fin 9 → ℤ) (v0Z : Fin 27 → ℤ)
    (v_hi_num r_hi_num : ℕ)
    (hu_sh : ∀ z : Fin 3, uZ ⟨z.val, by omega⟩ + uZ ⟨z.val + 3, by omega⟩ + uZ ⟨z.val + 6, by omega⟩ = 0)
    (hu_ne : ∃ x : Fin 9, uZ x ≠ 0)
    (hr_ok :
      let E4 : Fin 27 → ℤ := fun y =>
        if y.val % 3 = 0 then 0
        else if (2 ^ v_min * y.val) % 3 = 1 then
          6 * uZ ⟨(((2 ^ v_min * y.val) % 27 + 26) % 27) / 3, by omega⟩
        else
          3 * uZ ⟨(((2 ^ (v_min + 1) * y.val) % 27 + 26) % 27) / 3, by omega⟩
      (∑ x : Fin 27, (1024 * E4 x - (4 * v0Z x - v0Z ⟨(4 * x.val + 1) % 27, by omega⟩)) ^ 2) * 16 * 10000 ^ 2 ≤
        9 * (r_hi_num : ℤ) ^ 2 * (4 * 1024) ^ 2)
    (hv_ok : (∑ x : Fin 27, (v0Z x) ^ 2) * 10 ^ 2 ≤ (v_hi_num : ℤ) ^ 2 * 1024 ^ 2)
    (hq_ok :
      let piIdx : Fin 27 → Fin 27 := fun x =>
        ⟨(if v_min = 0 then 8 * x.val + 3 else if v_min = 1 then 2 * x.val + 1 else 8 * x.val + 5) % 27, by omega⟩
      ((c_num : ℤ) + 40) * (2000 * (v_hi_num : ℤ) * (r_hi_num : ℤ) + (r_hi_num : ℤ) ^ 2) * (500 * 1024 ^ 2) <
        (200 * (∑ x : Fin 27, v0Z x * v0Z (piIdx x)) - 5 * (c_num : ℤ) * (∑ x : Fin 27, (v0Z x) ^ 2)) *
          (100 * 10000 ^ 2)) :
    ∃ f : ZMod 9 → ℝ, isShellZeroR 2 f ∧ (∃ x : ZMod 9, f x ≠ 0) ∧
      (c_num : ℝ) / 100 < lag1Corr 4 (syrStepLR v_min 3 (syrStepLR v_min 2 f)) := by
  let u : ZMod 9 → ℝ := fun x => (uZ ⟨x.val, x.val_lt⟩ : ℝ)
  have hu_shell : isShellZeroR 2 u := by
    intro z; dsimp only [u]
    have hlt0 : z.val < 9 := by have := z.isLt; omega
    have hlt1 : z.val + 3 < 9 := by have := z.isLt; omega
    have hlt2 : z.val + 6 < 9 := by have := z.isLt; omega
    have hv0 : ((z.val : ℕ) : ZMod 9).val = z.val := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt0]
    have hv1 : (((z.val + 3 ^ (2 - 1) : ℕ) : ZMod 9)).val = z.val + 3 := by
      have h1 : z.val + 3 ^ (2 - 1) = z.val + 3 := rfl
      rw [h1, ZMod.val_natCast, Nat.mod_eq_of_lt hlt1]
    have hv2 : (((z.val + 2 * 3 ^ (2 - 1) : ℕ) : ZMod 9)).val = z.val + 6 := by
      have h2 : z.val + 2 * 3 ^ (2 - 1) = z.val + 6 := rfl
      rw [h2, ZMod.val_natCast, Nat.mod_eq_of_lt hlt2]
    have hz : uZ ⟨z.val, hlt0⟩ + uZ ⟨z.val + 3, hlt1⟩ + uZ ⟨z.val + 6, hlt2⟩ = 0 := hu_sh z
    have hR : (uZ ⟨z.val, hlt0⟩ : ℝ) + (uZ ⟨z.val + 3, hlt1⟩ : ℝ) + (uZ ⟨z.val + 6, hlt2⟩ : ℝ) = 0 := by
      exact_mod_cast hz
    have he0 : (⟨((z.val : ℕ) : ZMod 9).val, ((z.val : ℕ) : ZMod 9).val_lt⟩ : Fin 9) = ⟨z.val, hlt0⟩ := Fin.ext hv0
    have he1 : (⟨(((z.val + 3 ^ (2 - 1) : ℕ) : ZMod 9)).val, (((z.val + 3 ^ (2 - 1) : ℕ) : ZMod 9)).val_lt⟩ : Fin 9) =
        ⟨z.val + 3, hlt1⟩ := Fin.ext hv1
    have he2 : (⟨(((z.val + 2 * 3 ^ (2 - 1) : ℕ) : ZMod 9)).val, (((z.val + 2 * 3 ^ (2 - 1) : ℕ) : ZMod 9)).val_lt⟩ : Fin 9) =
        ⟨z.val + 6, hlt2⟩ := Fin.ext hv2
    rw [he0, he1, he2]; exact hR
  let f : ZMod 9 → ℝ := fun x => u x - (1 / 4 : ℝ) * u (t4Map 2 x)
  have hf_sh : isShellZeroR 2 f := by
    intro z; dsimp only [f]
    have h1 := hu_shell z
    have h2 := isShellZeroR_comp_t4 2 (by omega) u hu_shell z
    dsimp only at h2
    linear_combination h1 - (1 / 4 : ℝ) * h2
  have hres_u : resolventFR 2 f = u := resolventFR_of_diff 2 u
  have hf_ne : ∃ x : ZMod 9, f x ≠ 0 := by
    by_contra h0
    have hall : ∀ x : ZMod 9, f x = 0 := fun x => Classical.byContradiction fun hx => h0 ⟨x, hx⟩
    have hu0 : ∀ x : ZMod 9, u x = 0 := by
      intro x; rw [← hres_u]; unfold resolventFR
      have : ∑ r ∈ Finset.range (3 ^ 2), (1 / 4 : ℝ) ^ r * f ((t4Map 2)^[r] x) = 0 :=
        Finset.sum_eq_zero fun r _ => by rw [hall, mul_zero]
      rw [this, mul_zero]
    rcases hu_ne with ⟨x₀, hx₀⟩
    have h := hu0 (x₀.val : ZMod 9)
    dsimp only [u] at h
    have hv : ((x₀.val : ℕ) : ZMod 9).val = x₀.val := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt x₀.isLt]
    have hx_eq : (⟨((x₀.val : ℕ) : ZMod 9).val, ((x₀.val : ℕ) : ZMod 9).val_lt⟩ : Fin 9) = x₀ := Fin.ext hv
    rw [hx_eq] at h
    exact hx₀ (by exact_mod_cast h)
  refine ⟨f, hf_sh, hf_ne, ?_⟩
  set v := resolventFR 3 (liftER v_min 2 u)
  have hv_ne : ∃ y : ZMod 27, v y ≠ 0 := by
    by_contra h0
    have hall : ∀ y : ZMod 27, v y = 0 := fun y => Classical.byContradiction fun hy => h0 ⟨y, hy⟩
    rcases hu_ne with ⟨x₀, hx₀⟩
    have h1 := resolventFR_eq 3 (liftER v_min 2 u) (branchEmb v_min 2 0 (x₀.val : ZMod 9))
    dsimp only [v] at hall
    rw [hall _, hall _, liftER_branchEmb_zero] at h1
    dsimp only [u] at h1
    have hv' : ((x₀.val : ℕ) : ZMod 9).val = x₀.val := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt x₀.isLt]
    have hx_eq : (⟨((x₀.val : ℕ) : ZMod 9).val, ((x₀.val : ℕ) : ZMod 9).val_lt⟩ : Fin 9) = x₀ := Fin.ext hv'
    rw [hx_eq] at h1
    exact hx₀ (by exact_mod_cast (show (uZ x₀ : ℝ) = 0 by linarith))
  have hv_norm_pos : 0 < ∑ x : ZMod 27, (v x) ^ 2 := by
    rcases hv_ne with ⟨y₀, hy₀⟩
    have hge := Finset.single_le_sum (f := fun x : ZMod 27 => (v x) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ y₀)
    exact lt_of_lt_of_le (sq_pos_of_ne_zero hy₀) hge
  have hlag_eq : lag1Corr 4 (syrStepLR v_min 3 (syrStepLR v_min 2 f)) =
      (2 / 5 : ℝ) * ((∑ x : ZMod 27, v x * v (piMap v_min 3 x)) / (∑ x : ZMod 27, (v x) ^ 2)) := by
    have h1 := (exact_all_n_three_adic_mub_jacobi_gauss_and_two_cycle_splitting.1 v_min 3 hv v).2.2
    unfold syrStepLR at h1 ⊢; rwa [hres_u]
  rw [hlag_eq]
  let c : ℝ := (c_num : ℝ) / 100
  have hc_nn : 0 ≤ c := by dsimp only [c]; positivity
  -- Need: Q(v) := ∑ x, (c * v(x)^2 - (2/5) * v(x) * v(pi x)) < 0!
  suffices hQneg : ∑ x : ZMod 27, (c * (v x) ^ 2 - (2 / 5 : ℝ) * (v x * v (piMap v_min 3 x))) < 0 by
    have hsplit : ∑ x : ZMod 27, (c * (v x) ^ 2 - (2 / 5 : ℝ) * (v x * v (piMap v_min 3 x))) =
        c * (∑ x : ZMod 27, (v x) ^ 2) - (2 / 5 : ℝ) * (∑ x : ZMod 27, v x * v (piMap v_min 3 x)) := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [hsplit] at hQneg; dsimp only [c] at hQneg
    rw [show (2 / 5 : ℝ) * ((∑ x : ZMod 27, v x * v (piMap v_min 3 x)) / (∑ x : ZMod 27, (v x) ^ 2)) =
      ((2 / 5 : ℝ) * ∑ x : ZMod 27, v x * v (piMap v_min 3 x)) / (∑ x : ZMod 27, (v x) ^ 2) by ring,
      lt_div_iff₀ hv_norm_pos]
    linarith
  let v₀ : ZMod 27 → ℝ := fun x => (v0Z ⟨x.val, x.val_lt⟩ : ℝ) / 1024
  let e : ZMod 27 → ℝ := fun x => v x - v₀ x
  have hv_eq : v = fun x => v₀ x + e x := funext fun x => by dsimp only [e]; ring
  have hbij27_eq : ∀ g : Fin 27 → ℝ, ∑ x : ZMod 27, g ⟨x.val, x.val_lt⟩ = ∑ x : Fin 27, g x := fun g =>
    Fintype.sum_bijective (fun x : ZMod 27 => (⟨x.val, x.val_lt⟩ : Fin 27))
      ⟨fun a b h => ZMod.val_injective 27 (congrArg Fin.val h),
       fun k => ⟨(k.val : ZMod 27), Fin.ext (by dsimp only; rw [ZMod.val_natCast, Nat.mod_eq_of_lt k.isLt])⟩⟩
      _ _ (fun _ => rfl)
  -- Bound ∑ v₀^2 ≤ (v_hi_num / 10)^2
  have hv₀_sq_le : ∑ x : ZMod 27, (v₀ x) ^ 2 ≤ ((v_hi_num : ℝ) / 10) ^ 2 := by
    have h1 : ∑ x : ZMod 27, (v₀ x) ^ 2 = ((∑ x : Fin 27, (v0Z x) ^ 2 : ℤ) : ℝ) / 1024 ^ 2 := by
      dsimp only [v₀]; rw [hbij27_eq (fun x => ((v0Z x : ℝ) / 1024) ^ 2)]
      push_cast; simp_rw [div_pow, ← Finset.sum_div]
    rw [h1, div_le_iff₀ (by positivity), div_pow]
    have hvR : ((∑ x : Fin 27, (v0Z x) ^ 2 : ℤ) : ℝ) * 10 ^ 2 ≤ ((v_hi_num : ℝ) ^ 2) * 1024 ^ 2 := by exact_mod_cast hv_ok
    linarith
  -- Bound ∑ e^2 ≤ (r_hi_num / 10000)^2
  let E4 : Fin 27 → ℤ := fun y =>
    if y.val % 3 = 0 then 0
    else if (2 ^ v_min * y.val) % 3 = 1 then
      6 * uZ ⟨(((2 ^ v_min * y.val) % 27 + 26) % 27) / 3, by omega⟩
    else
      3 * uZ ⟨(((2 ^ (v_min + 1) * y.val) % 27 + 26) % 27) / 3, by omega⟩
  have hlift_eq : ∀ y : ZMod 27, liftER v_min 2 u y = (E4 ⟨y.val, y.val_lt⟩ : ℝ) / 4 := by
    intro y
    have hsub_val : ∀ m : ℕ, ((2 : ZMod 27) ^ m * y - 1).val = ((2 ^ m * y.val) % 27 + 26) % 27 := by
      intro m
      have h1 : (2 : ZMod 27) ^ m * y - 1 = (((2 ^ m * y.val) % 27 + 26 : ℕ) : ZMod 27) := by
        have hm : (2 : ZMod 27) ^ m * y = (((2 ^ m * y.val) % 27 : ℕ) : ZMod 27) := by
          have hdiv := (Nat.div_add_mod (2 ^ m * y.val) 27).symm
          conv_lhs => rw [← ZMod.natCast_zmod_val y]
          have : (2 : ZMod 27) ^ m * (y.val : ZMod 27) = ((2 ^ m * y.val : ℕ) : ZMod 27) := by push_cast; rfl
          rw [this]; conv_lhs => rw [hdiv, Nat.cast_add, Nat.cast_mul, show ((27 : ℕ) : ZMod 27) = 0 by decide, zero_mul, zero_add]
        rw [hm]; push_cast
        have h27 : (26 : ZMod 27) = -1 := by decide
        rw [h27]; ring
      rw [h1, ZMod.val_natCast]
    unfold liftER; dsimp only [E4, u]
    split_ifs with h0 h1
    · norm_num
    · rw [hsub_val v_min]
      have hlt : (((2 ^ v_min * y.val) % 27 + 26) % 27) / 3 < 9 := by omega
      have hvv : ((((2 ^ v_min * y.val) % 27 + 26) % 27 / 3 : ℕ) : ZMod 9).val =
          ((2 ^ v_min * y.val) % 27 + 26) % 27 / 3 := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
      have hfe : (⟨((((2 ^ v_min * y.val) % 27 + 26) % 27 / 3 : ℕ) : ZMod 9).val,
        ((((2 ^ v_min * y.val) % 27 + 26) % 27 / 3 : ℕ) : ZMod 9).val_lt⟩ : Fin 9) =
        ⟨(((2 ^ v_min * y.val) % 27 + 26) % 27) / 3, hlt⟩ := Fin.ext hvv
      rw [hfe]; push_cast; ring
    · rw [hsub_val (v_min + 1)]
      have hlt : (((2 ^ (v_min + 1) * y.val) % 27 + 26) % 27) / 3 < 9 := by omega
      have hvv : ((((2 ^ (v_min + 1) * y.val) % 27 + 26) % 27 / 3 : ℕ) : ZMod 9).val =
          ((2 ^ (v_min + 1) * y.val) % 27 + 26) % 27 / 3 := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
      have hfe : (⟨((((2 ^ (v_min + 1) * y.val) % 27 + 26) % 27 / 3 : ℕ) : ZMod 9).val,
        ((((2 ^ (v_min + 1) * y.val) % 27 + 26) % 27 / 3 : ℕ) : ZMod 9).val_lt⟩ : Fin 9) =
        ⟨(((2 ^ (v_min + 1) * y.val) % 27 + 26) % 27) / 3, hlt⟩ := Fin.ext hvv
      rw [hfe]; push_cast; ring
  have he_sq_le : ∑ x : ZMod 27, (e x) ^ 2 ≤ ((r_hi_num : ℝ) / 10000) ^ 2 := by
    let r : ZMod 27 → ℝ := fun x => e x - (1 / 4 : ℝ) * e (t4Map 3 x)
    have hr_expr : ∀ x : ZMod 27, r x =
        ((1024 * E4 ⟨x.val, x.val_lt⟩ - (4 * v0Z ⟨x.val, x.val_lt⟩ - v0Z ⟨(4 * x.val + 1) % 27, by omega⟩) : ℤ) : ℝ) /
        (4 * 1024) := by
      intro x; dsimp only [r, e]
      have hres := resolventFR_eq 3 (liftER v_min 2 u) x
      have ht4_val : (t4Map 3 x).val = (4 * x.val + 1) % 27 := by
        unfold t4Map
        have : (4 : ZMod 27) * x + 1 = ((4 * x.val + 1 : ℕ) : ZMod 27) := by
          conv_lhs => rw [← ZMod.natCast_zmod_val x]
          push_cast; rfl
        rw [this, ZMod.val_natCast]; norm_num
      have hv_t4 : v₀ (t4Map 3 x) = (v0Z ⟨(4 * x.val + 1) % 27, by omega⟩ : ℝ) / 1024 := by
        dsimp only [v₀]
        have hfin : (⟨(t4Map 3 x).val, (t4Map 3 x).val_lt⟩ : Fin 27) = ⟨(4 * x.val + 1) % 27, by omega⟩ :=
          Fin.ext ht4_val
        rw [hfin]
      have h1 : v x - v₀ x - (1 / 4 : ℝ) * (v (t4Map 3 x) - v₀ (t4Map 3 x)) =
          liftER v_min 2 u x - (v₀ x - (1 / 4 : ℝ) * v₀ (t4Map 3 x)) := by dsimp only [v]; linarith
      rw [h1, hlift_eq x, hv_t4]; dsimp only [v₀]; push_cast; ring
    have hr_sq : ∑ x : ZMod 27, (r x) ^ 2 =
        ((∑ x : Fin 27, (1024 * E4 x - (4 * v0Z x - v0Z ⟨(4 * x.val + 1) % 27, by omega⟩)) ^ 2 : ℤ) : ℝ) /
        (4 * 1024 : ℝ) ^ 2 := by
      simp_rw [hr_expr]
      rw [hbij27_eq (fun x => (((1024 * E4 x - (4 * v0Z x - v0Z ⟨(4 * x.val + 1) % 27, by omega⟩) : ℤ) : ℝ) / (4 * 1024)) ^ 2)]
      push_cast; simp_rw [div_pow, ← Finset.sum_div]
    have he_res : ∑ x : ZMod 27, (e x) ^ 2 ≤ (16 / 9 : ℝ) * ∑ x : ZMod 27, (r x) ^ 2 :=
      resolventFR_l2_bound 3 e r (fun _ => rfl)
    rw [hr_sq] at he_res
    have hr_ok' : (∑ x : Fin 27, (1024 * E4 x - (4 * v0Z x - v0Z ⟨(4 * x.val + 1) % 27, by omega⟩)) ^ 2) *
        16 * 10000 ^ 2 ≤ 9 * (r_hi_num : ℤ) ^ 2 * (4 * 1024) ^ 2 := hr_ok
    have hrR : ((∑ x : Fin 27, (1024 * E4 x - (4 * v0Z x - v0Z ⟨(4 * x.val + 1) % 27, by omega⟩)) ^ 2 : ℤ) : ℝ) *
        16 * 10000 ^ 2 ≤ 9 * ((r_hi_num : ℝ) ^ 2) * (4 * 1024 : ℝ) ^ 2 := by exact_mod_cast hr_ok'
    have hdiv : (16 / 9 : ℝ) * (((∑ x : Fin 27, (1024 * E4 x - (4 * v0Z x - v0Z ⟨(4 * x.val + 1) % 27, by omega⟩)) ^ 2 : ℤ) : ℝ) /
        (4 * 1024 : ℝ) ^ 2) ≤ ((r_hi_num : ℝ) / 10000) ^ 2 := by
      rw [div_pow, show (16 / 9 : ℝ) * (((∑ x : Fin 27, (1024 * E4 x - (4 * v0Z x - v0Z ⟨(4 * x.val + 1) % 27, by omega⟩)) ^ 2 : ℤ) : ℝ) /
        (4 * 1024 : ℝ) ^ 2) =
        (((∑ x : Fin 27, (1024 * E4 x - (4 * v0Z x - v0Z ⟨(4 * x.val + 1) % 27, by omega⟩)) ^ 2 : ℤ) : ℝ) * 16) /
        (9 * (4 * 1024 : ℝ) ^ 2) by ring, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    linarith
  -- Compute -Q(v₀) and apply perturbation bound!
  let piIdx : Fin 27 → Fin 27 := fun x =>
    ⟨(if v_min = 0 then 8 * x.val + 3 else if v_min = 1 then 2 * x.val + 1 else 8 * x.val + 5) % 27, by omega⟩
  have hpi_val : ∀ x : ZMod 27, (piMap v_min 3 x).val = (piIdx ⟨x.val, x.val_lt⟩).val := by
    intro x; unfold piMap; dsimp only [piIdx]
    split_ifs
    · have h1 : (8 : ZMod 27) * x + 3 = ((8 * x.val + 3 : ℕ) : ZMod 27) := by
        conv_lhs => rw [← ZMod.natCast_zmod_val x]
        push_cast; rfl
      rw [h1, ZMod.val_natCast]; norm_num
    · have h1 : (2 : ZMod 27) * x + 1 = ((2 * x.val + 1 : ℕ) : ZMod 27) := by
        conv_lhs => rw [← ZMod.natCast_zmod_val x]
        push_cast; rfl
      rw [h1, ZMod.val_natCast]; norm_num
    · have h1 : (8 : ZMod 27) * x + 5 = ((8 * x.val + 5 : ℕ) : ZMod 27) := by
        conv_lhs => rw [← ZMod.natCast_zmod_val x]
        push_cast; rfl
      rw [h1, ZMod.val_natCast]; norm_num
  have hQ0_eq : -(∑ x : ZMod 27, (c * (v₀ x) ^ 2 - (2 / 5 : ℝ) * (v₀ x * v₀ (piMap v_min 3 x)))) =
      ((200 * (∑ x : Fin 27, v0Z x * v0Z (piIdx x)) - 5 * (c_num : ℤ) * (∑ x : Fin 27, (v0Z x) ^ 2) : ℤ) : ℝ) /
      (500 * 1024 ^ 2) := by
    have hs1 : ∑ x : ZMod 27, (v₀ x) ^ 2 = ((∑ x : Fin 27, (v0Z x) ^ 2 : ℤ) : ℝ) / 1024 ^ 2 := by
      dsimp only [v₀]; rw [hbij27_eq (fun x => ((v0Z x : ℝ) / 1024) ^ 2)]
      push_cast; simp_rw [div_pow, ← Finset.sum_div]
    have hs2 : ∑ x : ZMod 27, v₀ x * v₀ (piMap v_min 3 x) =
        ((∑ x : Fin 27, v0Z x * v0Z (piIdx x) : ℤ) : ℝ) / 1024 ^ 2 := by
      have hrew : ∀ x : ZMod 27, v₀ x * v₀ (piMap v_min 3 x) =
          ((v0Z ⟨x.val, x.val_lt⟩ : ℝ) * (v0Z (piIdx ⟨x.val, x.val_lt⟩) : ℝ)) / 1024 ^ 2 := by
        intro x; dsimp only [v₀]
        have heq : (⟨(piMap v_min 3 x).val, (piMap v_min 3 x).val_lt⟩ : Fin 27) = piIdx ⟨x.val, x.val_lt⟩ :=
          Fin.ext (hpi_val x)
        rw [heq]; ring
      simp_rw [hrew]; rw [hbij27_eq (fun x => ((v0Z x : ℝ) * (v0Z (piIdx x) : ℝ)) / 1024 ^ 2)]
      push_cast; simp_rw [← Finset.sum_div]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hs1, hs2]
    dsimp only [c]; push_cast; ring
  have hpert := quad_form_perturb_zmod27 (piMap v_min 3) (piMap_bijective v_min 3) c hc_nn v₀ e
  have hsqrt_v₀ : Real.sqrt (∑ x : ZMod 27, (v₀ x) ^ 2) ≤ (v_hi_num : ℝ) / 10 := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (v_hi_num : ℝ) / 10)]; exact Real.sqrt_le_sqrt hv₀_sq_le
  have hsqrt_e : Real.sqrt (∑ x : ZMod 27, (e x) ^ 2) ≤ (r_hi_num : ℝ) / 10000 := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (r_hi_num : ℝ) / 10000)]; exact Real.sqrt_le_sqrt he_sq_le
  have hqR : (c + 2 / 5 : ℝ) * (2 * ((v_hi_num : ℝ) / 10) * ((r_hi_num : ℝ) / 10000) +
      ((r_hi_num : ℝ) / 10000) ^ 2) <
      ((200 * (∑ x : Fin 27, v0Z x * v0Z (piIdx x)) - 5 * (c_num : ℤ) * (∑ x : Fin 27, (v0Z x) ^ 2) : ℤ) : ℝ) /
      (500 * 1024 ^ 2) := by
    have hqZ : ((c_num : ℤ) + 40) * (2000 * (v_hi_num : ℤ) * (r_hi_num : ℤ) + (r_hi_num : ℤ) ^ 2) * (500 * 1024 ^ 2) <
        (200 * (∑ x : Fin 27, v0Z x * v0Z (piIdx x)) - 5 * (c_num : ℤ) * (∑ x : Fin 27, (v0Z x) ^ 2)) *
          (100 * 10000 ^ 2) := hq_ok
    have hqR' : (((c_num : ℝ) + 40) * (2000 * (v_hi_num : ℝ) * (r_hi_num : ℝ) + (r_hi_num : ℝ) ^ 2) * (500 * 1024 ^ 2)) <
        (((200 * (∑ x : Fin 27, v0Z x * v0Z (piIdx x)) - 5 * (c_num : ℤ) * (∑ x : Fin 27, (v0Z x) ^ 2) : ℤ) : ℝ)) *
          (100 * 10000 ^ 2) := by exact_mod_cast hqZ
    dsimp only [c]
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 500 * 1024 ^ 2)]
    linarith
  have hpert2 : |∑ x : ZMod 27, (c * (v x) ^ 2 - (2 / 5 : ℝ) * (v x * v (piMap v_min 3 x))) -
      ∑ x : ZMod 27, (c * (v₀ x) ^ 2 - (2 / 5 : ℝ) * (v₀ x * v₀ (piMap v_min 3 x)))| ≤
      (c + 2 / 5 : ℝ) * (2 * Real.sqrt (∑ x : ZMod 27, (v₀ x) ^ 2) * Real.sqrt (∑ x : ZMod 27, (e x) ^ 2) +
        ∑ x : ZMod 27, (e x) ^ 2) := by simpa only [hv_eq] using hpert
  have hmul := mul_le_mul hsqrt_v₀ hsqrt_e (Real.sqrt_nonneg _) (by positivity)
  have hbound : (c + 2 / 5 : ℝ) * (2 * Real.sqrt (∑ x : ZMod 27, (v₀ x) ^ 2) * Real.sqrt (∑ x : ZMod 27, (e x) ^ 2) +
      ∑ x : ZMod 27, (e x) ^ 2) ≤
      (c + 2 / 5 : ℝ) * (2 * ((v_hi_num : ℝ) / 10) * ((r_hi_num : ℝ) / 10000) + ((r_hi_num : ℝ) / 10000) ^ 2) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hle_pert := abs_le.mp hpert2
  linarith

-- Tiny-integer approximate inverse P0 (27×6, S = 4096) and Cholesky B0 (6×6, KL = 256) for SHIFT (v_min = 0, c = 17/100):
private def b28ShiftP0 : Fin 27 → Fin 6 → ℤ :=
  ![![-1344, -1536, -24, -24, -3, -3], ![-5376, -6144, -96, -96, -13, -13], ![336, -48, -3066, -3072, 0, 1],
    ![0, 0, 1536, 3, 24, 192], ![1, 0, -6156, -6156, -864, -864], ![3072, 0, -385, -385, -54, -54],
    ![-21, -24, 192, 0, 0, 1536], ![84, -12, -766, -768, -6144, -6144], ![-5, -6, 48, 0, 3072, 384],
    ![1344, -192, 24, 0, 0, 3], ![5376, -768, 96, 0, 2, 12], ![0, 432, 0, 3078, 1, 0],
    ![0, 0, 3, 1536, 192, 24], ![0, 2, 6144, 12, 96, 768], ![-3072, -3072, 384, 1, 6, 48],
    ![21, -3, -192, -192, -1536, -1536], ![0, 108, 0, 769, 6144, 0], ![5, -1, -48, -48, -3456, -3456],
    ![0, 1728, 0, 24, 3, 0], ![0, 6912, 0, 96, 12, 1], ![-336, -384, 3066, -6, -1, -1],
    ![0, 0, -1539, -1539, -216, -216], ![-1, -2, 12, 6144, 768, 96], ![0, 3072, 1, 384, 48, 6],
    ![0, 27, 0, 192, 1536, 0], ![-84, -96, 766, -2, 0, 6144], ![0, 7, 0, 48, 384, 3072]]

private def b28ShiftB0 : Fin 6 → Fin 6 → ℤ :=
  ![![211, 0, 0, 0, 0, 0], ![112, 252, 0, 0, 0, 0], ![150, -15, 204, 0, 0, 0],
    ![62, 75, 124, 198, 0, 0], ![-69, -86, -3, 180, 142, 0], ![70, -90, -155, 60, 76, 83]]

-- Tiny-integer approximate inverse P0 (27×6, S = 4096) and Cholesky B0 (6×6, KL = 256) for TRUE (v_min = 1, c = 27/100):
private def b28TrueP0 : Fin 27 → Fin 6 → ℤ :=
  ![![384, 0, -768, -768, 6, -6], ![1535, -1, -3072, -3072, 24, -24], ![-96, -96, -5952, -6144, 0, 4],
    ![12, 0, 0, 6, 0, 1152], ![-48, -48, -23, -24, 1536, -1536], ![6141, -3, -1, -1, 96, -96],
    ![6, 768, 372, -12, 0, 0], ![-3096, -3096, -1488, -1536, 0, 1], ![1, 192, 93, -3, 6144, 0],
    ![-384, -384, 768, 0, 0, 18], ![-1535, -1536, 3072, 0, 0, 72], ![0, 96, 0, 6336, -1, -3],
    ![0, 12, 6, 0, -384, -768], ![48, 0, 0, 25, 0, 4608], ![-6141, -6144, 0, 2, 0, 288],
    ![-774, -774, -372, -384, 0, 0], ![3072, 24, 0, 1584, 0, -1], ![-193, -193, -93, -96, -6144, -6144],
    ![0, 384, 0, 768, -6, -12], ![0, 1537, 0, 3072, -24, -48], ![96, 0, 5952, -192, 1, -1],
    ![-12, -12, -6, -6, 384, -384], ![0, 48, 23, -1, -1536, -3072], ![0, 6147, 1, 0, -96, -192],
    ![768, 6, 0, 396, 0, 0], ![24, 3072, 1488, -48, 0, 0], ![192, 2, 0, 99, 0, 6144]]

private def b28TrueB0 : Fin 6 → Fin 6 → ℤ :=
  ![![316, 0, 0, 0, 0, 0], ![145, 281, 0, 0, 0, 0], ![72, -132, 267, 0, 0, 0],
    ![-74, -140, 105, 257, 0, 0], ![18, 23, 17, 26, 446, 0], ![-2, 7, 42, 41, 223, 48]]

-- Tiny-integer witness vectors (S = 1024) for LOWER TRUE (> 25/100) and LOWER V ≥ 2 (> 31/100):
private def b28TrueU : Fin 9 → ℤ := ![0, 2, -5, 1, -1, -5, -1, -1, 10]
private def b28TrueV0 : Fin 27 → ℤ :=
  ![458, 1830, 3035, 2881, -5748, 1177, -281, 759, -7750, -147, -588, -1614, -1444, 11526,
    720, 190, 365, -7633, -311, -1242, -1422, -1437, -5778, -1897, 91, -1123, 15383]

private def b28V2U : Fin 9 → ℤ := ![-20, 1, 2, 10, -4, -2, 10, 3, 0]
private def b28V2V0 : Fin 27 → ℤ :=
  ![163, 652, -1906, 542, -7399, -3534, 3843, -31196, 8641, -1480, -5918, 1865, 1308, 2167,
    903, -7799, 15826, -17310, 1316, 5266, 41, -1850, 5232, 2631, 3957, 15370, 8669]

/-- **Theorem 4.1 (`[LD1A]`): Formal Barrier #28 (`k = 2` Worst-Case Shell `C_1(N + 2)` Complete Reversal)**:
On the `N = 2` pure shell `V_2 ⊖ V_1`, the exact `2`-step worst-case `T_4`-lag-1 correlation `C_1(ℒ_{v_min}^2 f)`
is `100%` inverted relative to `shellL2` dynamics (`V ≥ 2 > TRUE > SHIFT`):
1. **Universal `SHIFT` Upper Bound**: `∀ f ∈ V_2 ⊖ V_1, f ≠ 0 → lag1Corr 4 (ℒ_0^2 f) < 17 / 100`;
2. **Explicit `TRUE` Witness & Universal `TRUE` Upper Bound**:
   `∃ f₁ ∈ V_2 ⊖ V_1, f₁ ≠ 0 ∧ 25 / 100 < lag1Corr 4 (ℒ_1^2 f₁)` AND
   `∀ f ∈ V_2 ⊖ V_1, f ≠ 0 → lag1Corr 4 (ℒ_1^2 f) < 27 / 100`;
3. **Explicit `V ≥ 2` Witness**:
   `∃ f₂ ∈ V_2 ⊖ V_1, f₂ ≠ 0 ∧ 31 / 100 < lag1Corr 4 (ℒ_2^2 f₂)`. -/
theorem formal_barrier_twenty_eight_two_step_worst_case_shell_c1_reversal :
    (∀ f : ZMod 9 → ℝ, isShellZeroR 2 f → (∃ x : ZMod 9, f x ≠ 0) →
      lag1Corr 4 (syrStepLR 0 3 (syrStepLR 0 2 f)) < 17 / 100) ∧
    (∃ f₁ : ZMod 9 → ℝ, isShellZeroR 2 f₁ ∧ (∃ x : ZMod 9, f₁ x ≠ 0) ∧
      25 / 100 < lag1Corr 4 (syrStepLR 1 3 (syrStepLR 1 2 f₁))) ∧
    (∀ f : ZMod 9 → ℝ, isShellZeroR 2 f → (∃ x : ZMod 9, f x ≠ 0) →
      lag1Corr 4 (syrStepLR 1 3 (syrStepLR 1 2 f)) < 27 / 100) ∧
    (∃ f₂ : ZMod 9 → ℝ, isShellZeroR 2 f₂ ∧ (∃ x : ZMod 9, f₂ x ≠ 0) ∧
      31 / 100 < lag1Corr 4 (syrStepLR 2 3 (syrStepLR 2 2 f₂))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact barrier28_upper_cert 0 (by decide) 17 b28ShiftP0 b28ShiftB0 299 1
      (by decide) (by decide) (by norm_num) (by decide)
  · exact barrier28_lower_cert 1 (by decide) 25 b28TrueU b28TrueV0 238 24
      (by decide) ⟨8, by decide⟩ (by decide) (by decide) (by decide)
  · exact barrier28_upper_cert 1 (by decide) 27 b28TrueP0 b28TrueB0 297 1
      (by decide) (by decide) (by norm_num) (by decide)
  · exact barrier28_lower_cert 2 (by decide) 31 b28V2U b28V2V0 457 23
      (by decide) ⟨0, by decide⟩ (by decide) (by decide) (by decide)

/-!
## Section 5: Unified Phase 25 Pillar 1 Wave 22 Master Capstone
-/

/-- **Master Capstone (`Phase 25 Pillar 1 Wave 22` — `[LJ1]` + `[KZ1B]` + `[LK1]` + `[LL1]` + `[LM1]` + `[LD1A]`)**:
Bundles unconditionally in one 100% pure-Mathlib theorem:
1. **Exact `1D` Cramér–Ballot Rate Function, Two-Sided All-`N` Sandwich, `3`-Digit `α_Cramér(TRUE) ∈ (0.0500, 0.0501)`, & Formal Barrier #35** (`Theorem 1.1`);
2. **Exact All-`N ≥ 1` `E_{v_min}` Lag-1 Permutation Reduction, All-`N ≥ 1` Gauss/Jacobi Sum Theorems, Exact All-`N ≥ 2` `3`-Adic MUB Theorem (`3^{-(N-1)/2} · 1_{3 ∣ (k + ℓ)}`), & Exact `2`-Cycle Splitting (`1, 3` vs `1, 9`)** (`Theorem 2.1`);
3. **Exact `2×2` Fourier Core `↔` Bulk `L^2` Energy Flux, Exact All-`N` Non-Wrapping `L^2` Norms (`(1 + √17)/8` vs `1/2` vs `0`) & Exact `2×` Matrix Wrapping Doubling (`ℒ̂_w^{(TRUE)} = 2 · ℒ̂_w^{(SHIFT)}`), & Dressed-Interference Lyapunov Phase Transition** (`Theorem 3.1`);
4. **Formal Barrier #28 (`k = 2` Worst-Case Shell `C_1(N + 2)` Complete Reversal `SHIFT < 17/100 < 25/100 < TRUE < 27/100 < 31/100 < V ≥ 2`)** (`Theorem 4.1`). -/
theorem wall_one_cramer_rate_mub_core_bulk_flux_and_barrier_twenty_eight_master :
    ((500 / 10000 : ℝ) < alphaCramerTrue ∧ alphaCramerTrue < (501 / 10000 : ℝ) ∧
      (∀ {α C B : ℝ}, α < 1 / 2 → 0 < C → 0 < B →
        ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
          ∃ f : ZMod (3 ^ N) → ℂ,
            isShellZeroC N f ∧
            (∀ k : ZMod (3 ^ N), ‖dft3 N f k‖ ≤ C * (3 : ℝ) ^ (-α * (N : ℝ))) ∧
            B < (3 ^ N : ℝ)⁻¹ * ∑ x : ZMod (3 ^ N), ‖f x‖ ^ 2)) ∧
    ((∀ (v_min N : ℕ), v_min ≤ 2 → 2 ≤ N → ∀ (l k : ZMod (3 ^ N)),
        l.val % 3 ≠ 0 → k.val % 3 ≠ 0 →
        ((k + l).val % 3 = 0 → ‖t4MubEntry v_min N l k‖ = (Real.sqrt (3 ^ (N - 1) : ℝ))⁻¹) ∧
        ((k + l).val % 3 ≠ 0 → t4MubEntry v_min N l k = 0)) ∧
      (∀ (N : ℕ), 2 ≤ N →
        (Finset.univ.filter (fun y : ZMod (3 ^ N) => piMap 1 N (piMap 1 N y) = y)).card = 3 ∧
        (Finset.univ.filter (fun y : ZMod (3 ^ N) => piMap 0 N (piMap 0 N y) = y)).card = 9 ∧
        (Finset.univ.filter (fun y : ZMod (3 ^ N) => piMap 2 N (piMap 2 N y) = y)).card = 9)) ∧
    ((∀ (N : ℕ), 1 ≤ N → ∀ (B_N : Finset (ZMod (3 ^ N))) (F : ZMod (3 ^ N) → ℂ) (k : ℤ),
        bulkToCoreW 1 N B_N F k = 2 * bulkToCoreW 0 N B_N F k) ∧
      (∀ (v_min N : ℕ), 2 ≤ v_min → ∀ (B_N : Finset (ZMod (3 ^ N))) (F : ZMod (3 ^ N) → ℂ) (k : ℤ),
        bulkToCoreNW v_min N B_N F k = 0)) ∧
    ((∀ f : ZMod 9 → ℝ, isShellZeroR 2 f → (∃ x : ZMod 9, f x ≠ 0) →
        lag1Corr 4 (syrStepLR 0 3 (syrStepLR 0 2 f)) < 17 / 100) ∧
      (∃ f₁ : ZMod 9 → ℝ, isShellZeroR 2 f₁ ∧ (∃ x : ZMod 9, f₁ x ≠ 0) ∧
        25 / 100 < lag1Corr 4 (syrStepLR 1 3 (syrStepLR 1 2 f₁))) ∧
      (∀ f : ZMod 9 → ℝ, isShellZeroR 2 f → (∃ x : ZMod 9, f x ≠ 0) →
        lag1Corr 4 (syrStepLR 1 3 (syrStepLR 1 2 f)) < 27 / 100) ∧
      (∃ f₂ : ZMod 9 → ℝ, isShellZeroR 2 f₂ ∧ (∃ x : ZMod 9, f₂ x ≠ 0) ∧
        31 / 100 < lag1Corr 4 (syrStepLR 2 3 (syrStepLR 2 2 f₂)))) := by
  have h1 := exact_cramer_rate_legendre_sandwich_and_barrier_thirty_five
  have h2 := exact_all_n_three_adic_mub_jacobi_gauss_and_two_cycle_splitting
  have h3 := exact_core_bulk_l2_energy_flux_nonwrapping_trichotomy_and_dressed_lyapunov_transition
  have h4 := formal_barrier_twenty_eight_two_step_worst_case_shell_c1_reversal
  exact ⟨⟨h1.2.2.2.2.2.2.1.2.2.1, h1.2.2.2.2.2.2.1.2.2.2.1, h1.2.2.2.2.2.2.2⟩,
    ⟨h2.2.2.2.1, fun N hN => ⟨(h2.2.2.2.2 N hN).2.1, (h2.2.2.2.2 N hN).2.2.1, (h2.2.2.2.2 N hN).2.2.2⟩⟩,
    ⟨h3.2.2.1, h3.2.2.2.1⟩, h4⟩

end WallOneCramerRateMubCoreBulkFluxAndBarrierTwentyEight

end
