module

public import Collatz.KrasikovOperator
public import Collatz.KrasikovTaoDuality
public import Collatz.SyracuseMeasureLpPhaseTransition
public import Collatz.Wall1LaplaceAndBarriers

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Wall-1 `3`-Adic Sobolev, Besov, Martingale Harnack, and Spectral-Gap Architecture

Building directly on the audited modules `Collatz.KrasikovOperator`, `Collatz.KrasikovTaoDuality`,
`Collatz.SyracuseMeasureLpPhaseTransition`, and `Collatz.Wall1LaplaceAndBarriers`, this file
establishes the 4-pillar `3`-adic functional-analytic architecture for Wall 1 (purely finite sums,
strictly standard Lean foundations):

1. **§1 — Exact `3`-Adic Martingale, `lift3`-Commutation Harnack Theorem, & Fekete Lower Bounds**:
   - Normalized Tao transfer operator `taoNormStepLam` (`K_λ`), exact `lift3`-commutation for all
     three operators (`K_λ`, `L_kl`, and nonlinear `klMinOp` with `klMinOp_{k+1} (lift3 c) = klLinearStep c ≥ lift3 (klMinOp_k c)`).
   - Exact `3`-adic martingale identity `taoLiftMean3 hk (taoNormDensityLam lam k) = taoNormDensityLam lam (k - 1)`
     for every `λ > 1` and `k ≥ 2`.
   - 3-line `lift3`-commutation Harnack nesting theorem for both `taoNormDensityLam` and `klNormIter`.
   - Pure-kernel certified rational Harnack brackets for critical `taoDensity` (`λ = 2`):
     * `k ≥ 2`: `2/7 ≤ M_k ≤ 11/7`;
     * `k ≥ 3`: `5240/15257 ≤ M_k ≤ 2158/1387`, hence `1/3 < M_k < 39/25`;
     * `k ≥ 4`: `7/20 < M_k < 77/50`.
   - 3-line Fekete supermultiplicativity `min h_{a+b+1} ≥ min h_{a+1} * min h_{b+1}` yielding
     all-`k` exponential pointwise lower bounds `h_k ≥ (2/7)^(k-1)` and `h_k ≥ (1598/9709)^((k-1)/2)` (`k ≥ 3`).
2. **§2 — Exact `3`-Adic Frequency-Shell Shift & 1-Step `B^{-s}_{1,1}(ℤ_3)` / `H^{-s}(ℤ_3)` Contractions**:
   - Martingale differences `shellDiff`, shell energies `shellEnergy`, and negative-order norms
     `besovNegNorm` (`B^{-s}_{1,1}`) and `sobolevNorm` (`H^{-s}`).
   - Exact shell-shift identities `shellDiff (r + 1) (klNormBranch f) = klNormBranch (shellDiff r f)`,
     exact `L¹` and `L²` shell scaling, and 1-step contractions (even at critical `λ = 2`,
     yielding unconditional `2^{-k}` cylinder convergence on every fixed `mod 3^m`!).
   - Exact single-shell `H^s` identity `sobolevNormSq s (L_λ f) = (u₄² + 3^(2s)(u₁² + u₃²)/3) * sobolevNormSq s f`.
3. **§3 — Barriers 7 & 8 + Perron–Haar Barrier (Complete 8-Barrier Wall-1 Architecture)**:
   - Barrier 7: Lasota–Yorke failure on 1-step `L²(1^⊥)`, `H^s (s > 0)`, `Lip_α(ℤ_3)`, and `B^s_{p,1}`.
   - Perron–Haar super-eigenvector barrier against homogeneous `R_max^{(m)}` and fiber-`L²` `M_m`
     for every `m ≥ 2, λ > 1`; plus exact `λ_c = 3/2` critical `L^∞` hotspot difference identity
     `h̃_k(-1) - h̃_{k-1}(-1) = (4/9) h̃_k(-2)` and supercritical `λ > 3/2` exponential blowup.
   - Barrier 8: exact `-1` double-hit identity `(K_2 f)(y₁) = (9/32) f(-1) + (1/64) (K_2 f)(-2)`
     and 1-step Foster–Lyapunov drift refutation at threshold `q > log 3 / log(32/9)`, including
     explicit `ℋ(1/3, 39/25)` Harnack-valid witnesses.
4. **§4 — Exact Martingale Reductions for Reverse-KL `-E[log h_k]` & `Δ Z_k(-1)`**:
   - Exact martingale increment identities for `Z_k(-1)` and `-E[log h_k]` with nonnegative Bregman
     integrand and Harnack upper bound `≤ (9/2) E[(M_k - 1)²]` for `k ≥ 3`.
   - Unconditional superpolynomial summability of warm-set increments `{h_{k-1} ≥ k^{-2}}` via
     `taoDensity_l1_cauchy_superpoly`, isolating both `sup_k Z_k(-1) < ∞` and Reverse-KL finiteness
     strictly to the cold tail `{h_{k-1} < k^{-2}}`.
-/

@[expose] public section

open scoped BigOperators Classical

/-!
## §1. Exact `3`-Adic Martingale, `lift3`-Commutation Harnack Theorem, & Fekete Pointwise Lower Bounds
-/

section MartingaleHarnackFekete

private lemma three_pow_pos_ws (n : ℕ) : 0 < 3 ^ n :=
  Nat.pow_pos (by decide : 0 < 3)

private lemma three_mul_pow_sub_two_ws {k : ℕ} (hk : 2 ≤ k) :
    3 * 3 ^ (k - 2) = 3 ^ (k - 1) := by
  rw [← pow_succ']; congr 1; omega

/-- One-level `3`-adic lift `Fin (3 ^ n) → ℝ` to `Fin (3 ^ (n + 1)) → ℝ`. -/
def lift3 {n : ℕ} (f : Fin (3 ^ n) → ℝ) (i : Fin (3 ^ (n + 1))) : ℝ :=
  f ⟨i.val % 3 ^ n, Nat.mod_lt _ (Nat.pow_pos (by decide : 0 < 3))⟩

theorem lift3_eq_liftFun {n : ℕ} (f : Fin (3 ^ n) → ℝ) :
    lift3 f = liftFun (Nat.le_succ n) f := rfl

theorem lift3_eq_taoLift {n : ℕ} (f : Fin (3 ^ n) → ℝ) :
    lift3 f = taoLift (Nat.le_succ n) f := rfl

theorem lift3_const_mul {n : ℕ} (c : ℝ) (f : Fin (3 ^ n) → ℝ) (i : Fin (3 ^ (n + 1))) :
    lift3 (fun j => c * f j) i = c * lift3 f i := rfl

theorem lift3_add {n : ℕ} (f g : Fin (3 ^ n) → ℝ) (i : Fin (3 ^ (n + 1))) :
    lift3 (fun j => f j + g j) i = lift3 f i + lift3 g i := rfl

theorem lift3_mono {n : ℕ} {f g : Fin (3 ^ n) → ℝ} (hfg : ∀ j, f j ≤ g j)
    (i : Fin (3 ^ (n + 1))) :
    lift3 f i ≤ lift3 g i :=
  hfg _

theorem haarMean_eq_taoHaarAvg {n : ℕ} (f : Fin (3 ^ n) → ℝ) :
    haarMean f = taoHaarAvg f := by
  unfold haarMean taoHaarAvg
  push_cast
  rfl

/-- Normalized general-`λ` branch operator `B̃_λ = B_λ / μ(λ)` mapping
`Fin (3 ^ (k - 2)) → ℝ` to `Fin (3 ^ (k - 1)) → ℝ`. -/
noncomputable def taoNormBranchLam {k : ℕ} (_hk : 2 ≤ k) (lam : ℝ)
    (f : Fin (3 ^ (k - 2)) → ℝ) (i : Fin (3 ^ (k - 1))) : ℝ :=
  (if i.val % 3 = 0 then
    (3 * (lam - 1) / lam ^ 2) * f ⟨r1 k i.val, r1_lt k i.val⟩
  else 0) +
  (if i.val % 3 = 2 then
    (3 * (lam - 1) / lam) * f ⟨r3 k i.val, r3_lt k i.val⟩
  else 0)

/-- Normalized general-`λ` Tao transfer operator `K_λ = (I - λ^{-2} U_0)^{-1} B̃_λ` mapping
`Fin (3 ^ (k - 2)) → ℝ` to `Fin (3 ^ (k - 1)) → ℝ`. -/
noncomputable def taoNormStepLam {k : ℕ} (hk : 2 ≤ k) (lam : ℝ)
    (f : Fin (3 ^ (k - 2)) → ℝ) (i : Fin (3 ^ (k - 1))) : ℝ :=
  taoResolventLam lam k (taoNormBranchLam hk lam f) i

/-- Exact resolvent uniqueness: any solution `g` to `g - λ^{-2} U_0 g = f` on `Fin (3 ^ (k - 1))`
equals `taoResolventLam lam k f`. -/
theorem taoResolventLam_eq_of_spec {lam : ℝ} (hlam : 1 < lam) {k : ℕ} (hk : 1 ≤ k)
    {f g : Fin (3 ^ (k - 1)) → ℝ}
    (hg : ∀ i, g i - lam ^ (-2 : ℝ) * g (taoNext4 k i) = f i) :
    g = taoResolventLam lam k f := by
  set q : ℝ := lam ^ (-2 : ℝ)
  have hq_pos : 0 < q := Real.rpow_pos_of_pos (lt_trans zero_lt_one hlam) _
  have hq_lt1 : q < 1 := by
    dsimp only [q]
    calc lam ^ (-2 : ℝ) < lam ^ (0 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt hlam (by norm_num)
      _ = 1 := Real.rpow_zero lam
  have hstep : ∀ i, g i - taoResolventLam lam k f i =
      q * (g (taoNext4 k i) - taoResolventLam lam k f (taoNext4 k i)) := by
    intro i
    have hspec := taoResolventLam_spec hlam hk f i
    linarith [hg i, hspec]
  have hiter : ∀ (t : ℕ) (i : Fin (3 ^ (k - 1))),
      g i - taoResolventLam lam k f i =
        q ^ t * (g (((taoNext4 k)^[t]) i) - taoResolventLam lam k f (((taoNext4 k)^[t]) i)) := by
    intro t
    induction t with
    | zero => intro i; simp
    | succ t ih =>
      intro i
      rw [hstep i, ih (taoNext4 k i), ← Function.iterate_succ_apply (taoNext4 k) t i, pow_succ']
      ring
  funext i
  have hp := hiter (3 ^ (k - 1)) i
  rw [taoNext4_iterate_period hk i] at hp
  have hqP_lt1 : q ^ (3 ^ (k - 1)) < 1 :=
    pow_lt_one₀ hq_pos.le hq_lt1 (ne_of_gt (three_pow_pos_ws (k - 1)))
  have hzero : (1 - q ^ (3 ^ (k - 1))) * (g i - taoResolventLam lam k f i) = 0 := by linarith
  have hne : 1 - q ^ (3 ^ (k - 1)) ≠ 0 := by linarith
  rcases mul_eq_zero.mp hzero with h1 | h2
  · exact absurd h1 hne
  · linarith

theorem taoNormBranchLam_add {k : ℕ} (hk : 2 ≤ k) (lam : ℝ)
    (f g : Fin (3 ^ (k - 2)) → ℝ) (i : Fin (3 ^ (k - 1))) :
    taoNormBranchLam hk lam (fun j => f j + g j) i =
      taoNormBranchLam hk lam f i + taoNormBranchLam hk lam g i := by
  unfold taoNormBranchLam
  split_ifs <;> ring

theorem taoNormBranchLam_const_mul {k : ℕ} (hk : 2 ≤ k) (lam c : ℝ)
    (f : Fin (3 ^ (k - 2)) → ℝ) (i : Fin (3 ^ (k - 1))) :
    taoNormBranchLam hk lam (fun j => c * f j) i =
      c * taoNormBranchLam hk lam f i := by
  unfold taoNormBranchLam
  split_ifs <;> ring

theorem taoNormBranchLam_mono {k : ℕ} (hk : 2 ≤ k) {lam : ℝ} (hlam : 1 < lam)
    {f g : Fin (3 ^ (k - 2)) → ℝ} (hfg : ∀ j, f j ≤ g j) (i : Fin (3 ^ (k - 1))) :
    taoNormBranchLam hk lam f i ≤ taoNormBranchLam hk lam g i := by
  unfold taoNormBranchLam
  have hw1 : 0 ≤ 3 * (lam - 1) / lam ^ 2 := by
    have : 0 < lam - 1 := by linarith
    have : 0 < lam := by linarith
    positivity
  have hw3 : 0 ≤ 3 * (lam - 1) / lam := by
    have : 0 < lam - 1 := by linarith
    have : 0 < lam := by linarith
    positivity
  have h1 : (if i.val % 3 = 0 then (3 * (lam - 1) / lam ^ 2) * f ⟨r1 k i.val, r1_lt k i.val⟩ else 0) ≤
      (if i.val % 3 = 0 then (3 * (lam - 1) / lam ^ 2) * g ⟨r1 k i.val, r1_lt k i.val⟩ else 0) := by
    split_ifs
    · exact mul_le_mul_of_nonneg_left (hfg _) hw1
    · exact le_rfl
  have h2 : (if i.val % 3 = 2 then (3 * (lam - 1) / lam) * f ⟨r3 k i.val, r3_lt k i.val⟩ else 0) ≤
      (if i.val % 3 = 2 then (3 * (lam - 1) / lam) * g ⟨r3 k i.val, r3_lt k i.val⟩ else 0) := by
    split_ifs
    · exact mul_le_mul_of_nonneg_left (hfg _) hw3
    · exact le_rfl
  linarith

theorem taoResolventLam_add (lam : ℝ) (k : ℕ) (f g : Fin (3 ^ (k - 1)) → ℝ)
    (i : Fin (3 ^ (k - 1))) :
    taoResolventLam lam k (fun j => f j + g j) i =
      taoResolventLam lam k f i + taoResolventLam lam k g i := by
  unfold taoResolventLam
  have hsum : ∑ r : Fin (3 ^ (k - 1)),
      (lam ^ (-2 : ℝ)) ^ r.val * (f (((taoNext4 k)^[r.val]) i) + g (((taoNext4 k)^[r.val]) i)) =
      (∑ r : Fin (3 ^ (k - 1)), (lam ^ (-2 : ℝ)) ^ r.val * f (((taoNext4 k)^[r.val]) i)) +
      (∑ r : Fin (3 ^ (k - 1)), (lam ^ (-2 : ℝ)) ^ r.val * g (((taoNext4 k)^[r.val]) i)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => mul_add _ _ _
  rw [hsum, mul_add]

theorem taoResolventLam_const_mul (lam c : ℝ) (k : ℕ) (f : Fin (3 ^ (k - 1)) → ℝ)
    (i : Fin (3 ^ (k - 1))) :
    taoResolventLam lam k (fun j => c * f j) i = c * taoResolventLam lam k f i := by
  unfold taoResolventLam
  have hsum : ∑ r : Fin (3 ^ (k - 1)), (lam ^ (-2 : ℝ)) ^ r.val * (c * f (((taoNext4 k)^[r.val]) i)) =
      c * ∑ r : Fin (3 ^ (k - 1)), (lam ^ (-2 : ℝ)) ^ r.val * f (((taoNext4 k)^[r.val]) i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hsum]; ring

theorem taoResolventLam_mono {lam : ℝ} (hlam : 1 < lam) {k : ℕ}
    {f g : Fin (3 ^ (k - 1)) → ℝ} (hfg : ∀ j, f j ≤ g j) (i : Fin (3 ^ (k - 1))) :
    taoResolventLam lam k f i ≤ taoResolventLam lam k g i := by
  unfold taoResolventLam
  have hq_pos : 0 < lam ^ (-2 : ℝ) := Real.rpow_pos_of_pos (lt_trans zero_lt_one hlam) _
  have hq_lt1 : lam ^ (-2 : ℝ) < 1 := by
    calc lam ^ (-2 : ℝ) < lam ^ (0 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt hlam (by norm_num)
      _ = 1 := Real.rpow_zero lam
  have hden_pos : 0 < 1 - (lam ^ (-2 : ℝ)) ^ (3 ^ (k - 1)) := by
    have := pow_lt_one₀ hq_pos.le hq_lt1 (ne_of_gt (three_pow_pos_ws (k - 1)))
    linarith
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hfg _) (pow_nonneg hq_pos.le _)

theorem taoNormStepLam_add {k : ℕ} (hk : 2 ≤ k) (lam : ℝ)
    (f g : Fin (3 ^ (k - 2)) → ℝ) (i : Fin (3 ^ (k - 1))) :
    taoNormStepLam hk lam (fun j => f j + g j) i =
      taoNormStepLam hk lam f i + taoNormStepLam hk lam g i := by
  unfold taoNormStepLam
  have hbr : taoNormBranchLam hk lam (fun j => f j + g j) =
      fun j => taoNormBranchLam hk lam f j + taoNormBranchLam hk lam g j :=
    funext (taoNormBranchLam_add hk lam f g)
  rw [hbr, taoResolventLam_add]

theorem taoNormStepLam_const_mul {k : ℕ} (hk : 2 ≤ k) (lam c : ℝ)
    (f : Fin (3 ^ (k - 2)) → ℝ) (i : Fin (3 ^ (k - 1))) :
    taoNormStepLam hk lam (fun j => c * f j) i =
      c * taoNormStepLam hk lam f i := by
  unfold taoNormStepLam
  have hbr : taoNormBranchLam hk lam (fun j => c * f j) =
      fun j => c * taoNormBranchLam hk lam f j :=
    funext (taoNormBranchLam_const_mul hk lam c f)
  rw [hbr, taoResolventLam_const_mul]

theorem taoNormStepLam_mono {k : ℕ} (hk : 2 ≤ k) {lam : ℝ} (hlam : 1 < lam)
    {f g : Fin (3 ^ (k - 2)) → ℝ} (hfg : ∀ j, f j ≤ g j) (i : Fin (3 ^ (k - 1))) :
    taoNormStepLam hk lam f i ≤ taoNormStepLam hk lam g i :=
  taoResolventLam_mono hlam (taoNormBranchLam_mono hk hlam hfg) i

/-- `taoNormDensityLam lam k` is generated step-by-step by `taoNormStepLam`. -/
theorem taoNormStepLam_taoNormDensityLam {lam : ℝ} (hlam : 1 < lam) {k : ℕ} (hk : 2 ≤ k) :
    taoNormStepLam hk lam (fun r : Fin (3 ^ (k - 2)) =>
      taoNormDensityLam lam (k - 1) ⟨r.val, by
        have := r.isLt; rw [show k - 1 - 1 = k - 2 by omega]; exact this⟩) =
      taoNormDensityLam lam k := by
  symm
  apply taoResolventLam_eq_of_spec hlam (by omega : 1 ≤ k)
  intro i
  have hrec := taoNormDensityLam_recurrence hlam hk i
  unfold taoNormBranchLam
  linarith

/-- Mean preservation of `taoNormStepLam`: `E[K_λ f] = E[f]` for every `lam > 1`, `k ≥ 2`, `f`. -/
theorem taoHaarAvg_taoNormStepLam {lam : ℝ} (hlam : 1 < lam) {k : ℕ} (hk : 2 ≤ k)
    (f : Fin (3 ^ (k - 2)) → ℝ) :
    taoHaarAvg (taoNormStepLam hk lam f) = taoHaarAvg f := by
  set g := taoNormStepLam hk lam f
  have hspec : ∀ i, g i - lam ^ (-2 : ℝ) * g (taoNext4 k i) = taoNormBranchLam hk lam f i :=
    fun i => taoResolventLam_spec hlam (by omega : 1 ≤ k) (taoNormBranchLam hk lam f) i
  have hsum_eq : ∑ i : Fin (3 ^ (k - 1)), g i -
      lam ^ (-2 : ℝ) * ∑ i : Fin (3 ^ (k - 1)), g (taoNext4 k i) =
      ∑ i : Fin (3 ^ (k - 1)), taoNormBranchLam hk lam f i := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => hspec i
  have hnext_sum : ∑ i : Fin (3 ^ (k - 1)), g (taoNext4 k i) = ∑ i : Fin (3 ^ (k - 1)), g i :=
    Fintype.sum_equiv (taoNext4Equiv (by omega : 1 ≤ k)) _ _ (fun _ => rfl)
  rw [hnext_sum] at hsum_eq
  -- Evaluate the branch sum by partitioning `Fin (3 ^ (k - 1))` by `i % 3`
  have hpow : 3 * 3 ^ (k - 2) = 3 ^ (k - 1) := three_mul_pow_sub_two_ws hk
  have hbr_sum : ∑ i : Fin (3 ^ (k - 1)), taoNormBranchLam hk lam f i =
      (3 * (lam - 1) / lam ^ 2 + 3 * (lam - 1) / lam) * ∑ r : Fin (3 ^ (k - 2)), f r := by
    -- Split by `q ↦ 3*q`, `3*q+1`, `3*q+2`
    let e : Fin (3 ^ (k - 2)) × Fin 3 ≃ Fin (3 ^ (k - 1)) :=
      { toFun := fun p => ⟨3 * p.1.val + p.2.val, by have := p.1.isLt; have := p.2.isLt; omega⟩
        invFun := fun i => (⟨i.val / 3, by have := i.isLt; omega⟩, ⟨i.val % 3, Nat.mod_lt _ (by decide)⟩)
        left_inv := fun ⟨q, s⟩ => by
          ext <;> dsimp only
          · have := s.isLt; omega
          · have := s.isLt; omega
        right_inv := fun i => by ext; dsimp only; omega }
    rw [← Fintype.sum_equiv e _ _ (fun _ => rfl), Fintype.sum_prod_type]
    simp only [Fin.sum_univ_three]
    have hs0 : ∑ q : Fin (3 ^ (k - 2)), taoNormBranchLam hk lam f (e (q, 0)) =
        (3 * (lam - 1) / lam ^ 2) * ∑ r : Fin (3 ^ (k - 2)), f r := by
      have h1 : ∀ q : Fin (3 ^ (k - 2)), taoNormBranchLam hk lam f (e (q, 0)) =
          (3 * (lam - 1) / lam ^ 2) * f (taoR1Equiv k q) := by
        intro q
        unfold taoNormBranchLam e taoR1Equiv
        simp only [Equiv.coe_fn_mk, Fin.val_zero, add_zero, Nat.mul_mod_right, ↓reduceIte,
          show ¬ ((0 : ℕ) = 2) by decide, add_zero]
        rfl
      simp_rw [h1, ← Finset.mul_sum]
      congr 1
      exact Fintype.sum_equiv (taoR1Equiv k) _ _ (fun _ => rfl)
    have hs1 : ∑ q : Fin (3 ^ (k - 2)), taoNormBranchLam hk lam f (e (q, 1)) = 0 := by
      apply Finset.sum_eq_zero; intro q _
      unfold taoNormBranchLam e
      have hmod : (3 * q.val + 1) % 3 = 1 := by omega
      simp only [Equiv.coe_fn_mk, Fin.val_one, hmod, show ¬ ((1 : ℕ) = 0) by decide,
        show ¬ ((1 : ℕ) = 2) by decide, ↓reduceIte, add_zero]
    have hs2 : ∑ q : Fin (3 ^ (k - 2)), taoNormBranchLam hk lam f (e (q, 2)) =
        (3 * (lam - 1) / lam) * ∑ r : Fin (3 ^ (k - 2)), f r := by
      have h2 : ∀ q : Fin (3 ^ (k - 2)), taoNormBranchLam hk lam f (e (q, 2)) =
          (3 * (lam - 1) / lam) * f (taoR3Equiv k q) := by
        intro q
        unfold taoNormBranchLam e taoR3Equiv
        have hmod : (3 * q.val + 2) % 3 = 2 := by omega
        simp only [Equiv.coe_fn_mk, Fin.val_two, hmod, show ¬ ((2 : ℕ) = 0) by decide,
          ↓reduceIte, zero_add]
        rfl
      simp_rw [h2, ← Finset.mul_sum]
      congr 1
      exact Fintype.sum_equiv (taoR3Equiv k) _ _ (fun _ => rfl)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hs0, hs1, hs2]
    ring
  rw [hbr_sum] at hsum_eq
  have hlam_pos : 0 < lam := lt_trans zero_lt_one hlam
  have hlam_ne : lam ≠ 0 := hlam_pos.ne'
  have hlam_rpow : lam ^ (-2 : ℝ) = 1 / lam ^ 2 := by
    rw [Real.rpow_neg hlam_pos.le, Real.rpow_two, one_div]
  have hcoeff : 3 * (lam - 1) / lam ^ 2 + 3 * (lam - 1) / lam = 3 * (1 - lam ^ (-2 : ℝ)) := by
    rw [hlam_rpow]; field_simp [hlam_ne]; ring
  have hden_ne : 1 - lam ^ (-2 : ℝ) ≠ 0 := by
    rw [hlam_rpow]
    have : (1 : ℝ) < lam ^ 2 := by nlinarith
    have : 1 / lam ^ 2 < 1 := (div_lt_one (by positivity)).mpr this
    linarith
  have hsum_g : ∑ i : Fin (3 ^ (k - 1)), g i = 3 * ∑ r : Fin (3 ^ (k - 2)), f r := by
    rw [hcoeff] at hsum_eq
    have h1 : (1 - lam ^ (-2 : ℝ)) * ∑ i : Fin (3 ^ (k - 1)), g i =
        (1 - lam ^ (-2 : ℝ)) * (3 * ∑ r : Fin (3 ^ (k - 2)), f r) := by
      linarith
    exact mul_left_cancel₀ hden_ne h1
  unfold taoHaarAvg
  have hpowR : ((3 ^ (k - 1) : ℕ) : ℝ) = 3 * ((3 ^ (k - 2) : ℕ) : ℝ) := by
    exact_mod_cast hpow.symm
  rw [hsum_g, hpowR]
  have hne : ((3 ^ (k - 2) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (three_pow_pos_ws _).ne'
  field_simp [hne]

/-- Exact modular compatibility of `taoNext4`, `r1`, `r3` with `lift3`. -/
private lemma div_three_mod_pow (m x : ℕ) :
    (x % 3 ^ (m + 1)) / 3 = (x / 3) % 3 ^ m := by
  have hpow : 3 ^ (m + 1) = 3 * 3 ^ m := by rw [pow_succ']
  rw [hpow]
  have hsplit : x = 3 * (x / (3 * 3 ^ m) * 3 ^ m) + x % (3 * 3 ^ m) := by
    have h1 := Nat.div_add_mod x (3 * 3 ^ m); nlinarith
  have hdiv : x / 3 = x / (3 * 3 ^ m) * 3 ^ m + (x % (3 * 3 ^ m)) / 3 := by
    conv_lhs => rw [hsplit]
    rw [Nat.mul_add_div (by decide : 0 < 3)]
  rw [hdiv, Nat.mul_add_mod_self_right]
  symm
  apply Nat.mod_eq_of_lt
  have hlt : x % (3 * 3 ^ m) < 3 * 3 ^ m := Nat.mod_lt _ (by positivity)
  exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 3)).mpr (by linarith)

/-- **Exact `lift3`-Commutation of `taoNormBranchLam`**:
`B̃_λ (lift3 f) = lift3 (B̃_λ f)` for every `k ≥ 2`, `lam`, and `f : Fin (3 ^ (k - 2)) → ℝ`. -/
theorem taoNormBranchLam_lift3 {k : ℕ} (hk : 2 ≤ k) (lam : ℝ)
    (f : Fin (3 ^ (k - 2)) → ℝ) :
    taoNormBranchLam (by omega : 2 ≤ k + 1) lam
      (fun j : Fin (3 ^ (k + 1 - 2)) =>
        lift3 f ⟨j.val, by have := j.isLt; rw [show k - 2 + 1 = k + 1 - 2 by omega]; exact this⟩) =
      fun i : Fin (3 ^ (k + 1 - 1)) =>
        lift3 (taoNormBranchLam hk lam f)
          ⟨i.val, by have := i.isLt; rw [show k - 1 + 1 = k + 1 - 1 by omega]; exact this⟩ := by
  funext i
  unfold taoNormBranchLam lift3
  have hk1 : k + 1 - 1 = k - 1 + 1 := by omega
  have hk2 : k + 1 - 2 = k - 2 + 1 := by omega
  have h3dvd : 3 ∣ 3 ^ (k - 1) := by
    rw [show k - 1 = (k - 2) + 1 by omega, pow_succ']; exact dvd_mul_right 3 _
  have hmod3 : (i.val % 3 ^ (k - 1)) % 3 = i.val % 3 := Nat.mod_mod_of_dvd _ h3dvd
  have hdiv3 : (i.val % 3 ^ (k - 1)) / 3 = (i.val / 3) % 3 ^ (k - 2) := by
    rw [show k - 1 = (k - 2) + 1 by omega]; exact div_three_mod_pow (k - 2) i.val
  have hr1 : r1 (k + 1) i.val % 3 ^ (k - 2) = r1 k (i.val % 3 ^ (k - 1)) := by
    unfold r1
    have hdvd : 3 ^ (k - 2) ∣ 3 ^ (k + 1 - 2) := Nat.pow_dvd_pow 3 (by omega)
    rw [Nat.mod_mod_of_dvd _ hdvd, hdiv3, Nat.mul_mod, Nat.mul_mod 4 ((i.val / 3) % 3 ^ (k - 2)),
      Nat.mod_mod]
  have hr3 : r3 (k + 1) i.val % 3 ^ (k - 2) = r3 k (i.val % 3 ^ (k - 1)) := by
    unfold r3
    have hdvd : 3 ^ (k - 2) ∣ 3 ^ (k + 1 - 2) := Nat.pow_dvd_pow 3 (by omega)
    rw [Nat.mod_mod_of_dvd _ hdvd, hdiv3, Nat.add_mod, Nat.mul_mod,
      Nat.add_mod (2 * ((i.val / 3) % 3 ^ (k - 2))), Nat.mul_mod 2, Nat.mod_mod]
  have hf1 : (⟨r1 (k + 1) i.val % 3 ^ (k - 2), Nat.mod_lt _ (three_pow_pos_ws _)⟩ : Fin (3 ^ (k - 2))) =
      ⟨r1 k (i.val % 3 ^ (k - 1)), r1_lt k _⟩ := Fin.ext hr1
  have hf3 : (⟨r3 (k + 1) i.val % 3 ^ (k - 2), Nat.mod_lt _ (three_pow_pos_ws _)⟩ : Fin (3 ^ (k - 2))) =
      ⟨r3 k (i.val % 3 ^ (k - 1)), r3_lt k _⟩ := Fin.ext hr3
  simp only [hmod3, hf1, hf3]

/-- **Exact `lift3`-Commutation of `taoResolventLam`**:
`(I - λ^{-2} U_0)^{-1} (lift3 g) = lift3 ((I - λ^{-2} U_0)^{-1} g)`. -/
theorem taoResolventLam_lift3 {lam : ℝ} (hlam : 1 < lam) {k : ℕ} (hk : 1 ≤ k)
    (g : Fin (3 ^ (k - 1)) → ℝ) :
    taoResolventLam lam (k + 1)
      (fun i : Fin (3 ^ (k + 1 - 1)) =>
        lift3 g ⟨i.val, by have := i.isLt; rw [show k - 1 + 1 = k + 1 - 1 by omega]; exact this⟩) =
      fun i : Fin (3 ^ (k + 1 - 1)) =>
        lift3 (taoResolventLam lam k g)
          ⟨i.val, by have := i.isLt; rw [show k - 1 + 1 = k + 1 - 1 by omega]; exact this⟩ := by
  symm
  apply taoResolventLam_eq_of_spec hlam (by omega : 1 ≤ k + 1)
  intro i
  unfold lift3
  set r : Fin (3 ^ (k - 1)) := ⟨i.val % 3 ^ (k - 1), Nat.mod_lt _ (three_pow_pos_ws _)⟩
  have hnext : (⟨(taoNext4 (k + 1) i).val % 3 ^ (k - 1), Nat.mod_lt _ (three_pow_pos_ws _)⟩ :
      Fin (3 ^ (k - 1))) = taoNext4 k r := by
    apply Fin.ext
    dsimp only [taoNext4, next4, r]
    have hdvd : 3 ^ (k - 1) ∣ 3 ^ (k + 1 - 1) := Nat.pow_dvd_pow 3 (by omega)
    rw [Nat.mod_mod_of_dvd _ hdvd, Nat.add_mod, Nat.mul_mod,
      Nat.add_mod (4 * (i.val % 3 ^ (k - 1))), Nat.mul_mod 4, Nat.mod_mod]
  change taoResolventLam lam k g r -
      lam ^ (-2 : ℝ) * taoResolventLam lam k g ⟨(taoNext4 (k + 1) i).val % 3 ^ (k - 1), _⟩ = g r
  rw [hnext]
  exact taoResolventLam_spec hlam hk g r

/-- **Exact `lift3`-Commutation of `K_λ` (`taoNormStepLam`)**:
`K_λ (lift3 f) = lift3 (K_λ f)` for every `lam > 1`, `k ≥ 2`, and `f : Fin (3 ^ (k - 2)) → ℝ`! -/
theorem taoNormStepLam_lift3 {lam : ℝ} (hlam : 1 < lam) {k : ℕ} (hk : 2 ≤ k)
    (f : Fin (3 ^ (k - 2)) → ℝ) :
    taoNormStepLam (by omega : 2 ≤ k + 1) lam
      (fun j : Fin (3 ^ (k + 1 - 2)) =>
        lift3 f ⟨j.val, by have := j.isLt; rw [show k - 2 + 1 = k + 1 - 2 by omega]; exact this⟩) =
      fun i : Fin (3 ^ (k + 1 - 1)) =>
        lift3 (taoNormStepLam hk lam f)
          ⟨i.val, by have := i.isLt; rw [show k - 1 + 1 = k + 1 - 1 by omega]; exact this⟩ := by
  unfold taoNormStepLam
  rw [taoNormBranchLam_lift3 hk lam f, taoResolventLam_lift3 hlam (by omega : 1 ≤ k)]

/-- **Exact `lift3`-Commutation of `L_kl` (`klNormStep`)**:
`L_λ (lift3 f) = lift3 (L_λ f)` for every `lam`, `n`, and `f : Fin (3 ^ n) → ℝ`! -/
theorem klNormStep_lift3 (lam : ℝ) {n : ℕ} (f : Fin (3 ^ n) → ℝ) :
    klNormStep lam (lift3 f) = lift3 (klNormStep lam f) := by
  funext i
  unfold klNormStep
  rw [lift3_eq_liftFun, klLinearStep_liftFun]
  rfl

/-- **Exact Nonlinear `klMinOp` Lift Identity (`[AJ2]`)**:
`klMinOp_{k+1} (lift3 c) = klLinearStep c` for every `k ≥ 2`, `lam > 0`, `c : Fin (3 ^ (k - 1)) → ℝ`! -/
theorem klMinOp_lift3_eq_klLinearStep {k : ℕ} (hk : 2 ≤ k) {lam : ℝ} (hlam : 0 < lam)
    (c : Fin (3 ^ (k - 1)) → ℝ) :
    klMinOp (by omega : 2 ≤ k + 1) lam
      (fun i : Fin (3 ^ (k + 1 - 1)) =>
        lift3 c ⟨i.val, by have := i.isLt; rw [show k - 1 + 1 = k + 1 - 1 by omega]; exact this⟩) =
      fun i : Fin (3 ^ (k + 1 - 1)) =>
        klLinearStep lam c
          ⟨i.val, by have := i.isLt; rw [show k - 1 + 1 = k + 1 - 1 by omega]; exact this⟩ := by
  have h := klMinOp_lift_eq_klLinearStep (m := k - 1) (k := k + 1) (by omega) hlam c
  funext i
  have hi := congrFun h i
  have hlhs : liftFun (by omega : k - 1 ≤ k + 1 - 1) c =
      fun j : Fin (3 ^ (k + 1 - 1)) =>
        lift3 c ⟨j.val, by have := j.isLt; rw [show k - 1 + 1 = k + 1 - 1 by omega]; exact this⟩ := rfl
  rw [hlhs] at hi
  rw [hi]
  unfold liftFun
  congr 1; apply Fin.ext; dsimp only
  have hlt : i.val < 3 ^ (k - 1 + 1) := by
    have := i.isLt; rwa [show k - 1 + 1 = k + 1 - 1 by omega]
  exact Nat.mod_eq_of_lt hlt

/-- **Exact Nonlinear `klMinOp` Lift Inequality (`[AJ2]`)**:
`lift3 (klMinOp_k c) ≤ klMinOp_{k+1} (lift3 c)` pointwise for every `k ≥ 2`, `lam > 0`, `c`! -/
theorem klMinOp_lift3_ge_lift3_klMinOp {k : ℕ} (hk : 2 ≤ k) {lam : ℝ} (hlam : 0 < lam)
    (c : Fin (3 ^ (k - 1)) → ℝ) (i : Fin (3 ^ (k + 1 - 1))) :
    lift3 (klMinOp hk lam c)
      ⟨i.val, by have := i.isLt; rw [show k - 1 + 1 = k + 1 - 1 by omega]; exact this⟩ ≤
    klMinOp (by omega : 2 ≤ k + 1) lam
      (fun j : Fin (3 ^ (k + 1 - 1)) =>
        lift3 c ⟨j.val, by have := j.isLt; rw [show k - 1 + 1 = k + 1 - 1 by omega]; exact this⟩) i := by
  rw [klMinOp_lift3_eq_klLinearStep hk hlam c]
  unfold lift3
  set r : Fin (3 ^ (k - 1)) := ⟨i.val % 3 ^ (k - 1), Nat.mod_lt _ (three_pow_pos_ws _)⟩
  rw [klMinOp_eq_min_klLinearStep hk hlam c r]
  have hpow : 3 ^ (k + 1 - 1) = 3 * 3 ^ (k - 1) := by
    rw [show k + 1 - 1 = (k - 1) + 1 by omega, pow_succ']
  have hi_lt : i.val < 3 * 3 ^ (k - 1) := by
    have hlt := i.isLt
    omega
  have hdiv_lt : i.val / 3 ^ (k - 1) < 3 :=
    (Nat.div_lt_iff_lt_mul (three_pow_pos_ws _)).mpr (by linarith)
  have hdecomp : i.val = r.val + (i.val / 3 ^ (k - 1)) * 3 ^ (k - 1) := by
    dsimp only [r]; have := Nat.div_add_mod i.val (3 ^ (k - 1)); linarith
  have hcases : i.val / 3 ^ (k - 1) = 0 ∨ i.val / 3 ^ (k - 1) = 1 ∨ i.val / 3 ^ (k - 1) = 2 :=
    (by intro d (hd : d < 3); omega : ∀ d < 3, d = 0 ∨ d = 1 ∨ d = 2) _ hdiv_lt
  rcases hcases with h0 | h1 | h2
  · have heq : (⟨r.val, lt_trans r.isLt (Nat.pow_lt_pow_right (by decide) (by omega))⟩ :
        Fin (3 ^ (k - 1 + 1))) = ⟨i.val, by have := i.isLt; rw [show k - 1 + 1 = k + 1 - 1 by omega]; exact this⟩ :=
      Fin.ext (by dsimp only; rw [hdecomp, h0]; simp)
    rw [heq]; exact min_le_left _ _
  · have heq : (⟨r.val + 3 ^ (k - 1), by have := pow_succ' 3 (k - 1); omega⟩ :
        Fin (3 ^ (k - 1 + 1))) = ⟨i.val, by have := i.isLt; rw [show k - 1 + 1 = k + 1 - 1 by omega]; exact this⟩ :=
      Fin.ext (by dsimp only; rw [hdecomp, h1]; simp)
    rw [heq]; exact le_trans (min_le_right _ _) (min_le_left _ _)
  · have heq : (⟨r.val + 2 * 3 ^ (k - 1), by have := pow_succ' 3 (k - 1); omega⟩ :
        Fin (3 ^ (k - 1 + 1))) = ⟨i.val, by have := i.isLt; rw [show k - 1 + 1 = k + 1 - 1 by omega]; exact this⟩ :=
      Fin.ext (by dsimp only; rw [hdecomp, h2])
    rw [heq]; exact le_trans (min_le_right _ _) (min_le_right _ _)

/-- Elementary 3-lift cyclic sum invariance for shifts `s ↦ (a₀ + s) % 3` and `s ↦ (a₀ + 2 * s) % 3`. -/
private lemma add_three_cyclic_one {α : Type*} [AddCommMonoid α] (f : Fin 3 → α) (a₀ : ℕ) :
    f ⟨a₀ % 3, Nat.mod_lt _ (by decide)⟩ +
    f ⟨(a₀ + 1) % 3, Nat.mod_lt _ (by decide)⟩ +
    f ⟨(a₀ + 2) % 3, Nat.mod_lt _ (by decide)⟩ = f 0 + f 1 + f 2 := by
  have hmod : a₀ % 3 = 0 ∨ a₀ % 3 = 1 ∨ a₀ % 3 = 2 := by omega
  rcases hmod with h | h | h
  · have h1 : (a₀ + 1) % 3 = 1 := by omega
    have h2 : (a₀ + 2) % 3 = 2 := by omega
    simp only [h, h1, h2]; rfl
  · have h1 : (a₀ + 1) % 3 = 2 := by omega
    have h2 : (a₀ + 2) % 3 = 0 := by omega
    simp only [h, h1, h2]; ac_rfl
  · have h1 : (a₀ + 1) % 3 = 0 := by omega
    have h2 : (a₀ + 2) % 3 = 1 := by omega
    simp only [h, h1, h2]; ac_rfl

private lemma add_three_cyclic_two {α : Type*} [AddCommMonoid α] (f : Fin 3 → α) (a₀ : ℕ) :
    f ⟨a₀ % 3, Nat.mod_lt _ (by decide)⟩ +
    f ⟨(a₀ + 2) % 3, Nat.mod_lt _ (by decide)⟩ +
    f ⟨(a₀ + 4) % 3, Nat.mod_lt _ (by decide)⟩ = f 0 + f 1 + f 2 := by
  have hmod : a₀ % 3 = 0 ∨ a₀ % 3 = 1 ∨ a₀ % 3 = 2 := by omega
  rcases hmod with h | h | h
  · have h1 : (a₀ + 2) % 3 = 2 := by omega
    have h2 : (a₀ + 4) % 3 = 1 := by omega
    simp only [h, h1, h2]; ac_rfl
  · have h1 : (a₀ + 2) % 3 = 0 := by omega
    have h2 : (a₀ + 4) % 3 = 2 := by omega
    simp only [h, h1, h2]; ac_rfl
  · have h1 : (a₀ + 2) % 3 = 1 := by omega
    have h2 : (a₀ + 4) % 3 = 0 := by omega
    simp only [h, h1, h2]; ac_rfl

private lemma mod_three_mul_decomp (x P : ℕ) (hP : 0 < P) :
    x % (3 * P) = x % P + ((x / P) % 3) * P := by
  have hdiv := Nat.div_add_mod x P
  have hdiv3 := Nat.div_add_mod (x / P) 3
  have hrew : x = (x % P + ((x / P) % 3) * P) + (3 * P) * ((x / P) / 3) := by nlinarith
  conv_lhs => rw [hrew]
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt]
  have h1 : x % P < P := Nat.mod_lt _ hP
  have h2 : (x / P) % 3 < 3 := Nat.mod_lt _ (by decide)
  nlinarith

/-- **Exact Fiber-Mean Commutation of `taoNormStepLam`**:
`taoLiftMean3 (k + 1) (K_λ f) = K_λ (taoLiftMean3 k f)` for every `lam > 1`, `k ≥ 2`, `f`. -/
theorem taoLiftMean3_taoNormStepLam {lam : ℝ} (hlam : 1 < lam) {k : ℕ} (hk : 2 ≤ k)
    (f : Fin (3 ^ (k - 1)) → ℝ) :
    taoLiftMean3 (by omega : 2 ≤ k + 1)
      (taoNormStepLam (by omega : 2 ≤ k + 1) lam
        (fun j : Fin (3 ^ (k + 1 - 2)) =>
          f ⟨j.val, by have := j.isLt; rw [show k - 1 = k + 1 - 2 by omega]; exact this⟩)) =
      fun r : Fin (3 ^ (k + 1 - 2)) =>
        taoNormStepLam hk lam (taoLiftMean3 hk f)
          ⟨r.val, by have := r.isLt; rw [show k - 1 = k + 1 - 2 by omega]; exact this⟩ := by
  obtain ⟨t, rfl⟩ : ∃ t, k = t + 2 := ⟨k - 2, by omega⟩
  have hpow : 3 * 3 ^ (t + 1) = 3 ^ (t + 2) := (pow_succ' 3 (t + 1)).symm
  have hpow2 : 3 * 3 ^ t = 3 ^ (t + 1) := (pow_succ' 3 t).symm
  have hP_pos : 0 < 3 ^ (t + 1) := three_pow_pos_ws (t + 1)
  have hP2_pos : 0 < 3 ^ t := three_pow_pos_ws t
  set P := 3 ^ (t + 1)
  set P2 := 3 ^ t
  set g : Fin (3 ^ (t + 2)) → ℝ := taoNormStepLam (by omega : 2 ≤ t + 3) lam f
  set m : Fin (3 ^ (t + 1)) → ℝ := taoLiftMean3 (by omega : 2 ≤ t + 3) g
  have hm_eq : m = taoNormStepLam (by omega : 2 ≤ t + 2) lam (taoLiftMean3 (by omega : 2 ≤ t + 2) f) := by
    apply taoResolventLam_eq_of_spec hlam (by omega : 1 ≤ t + 2)
    intro r
    have hr_lt : r.val < P := r.isLt
    have hspec : ∀ i : Fin (3 ^ (t + 2)), g i - lam ^ (-2 : ℝ) * g (taoNext4 (t + 3) i) =
        taoNormBranchLam (by omega : 2 ≤ t + 3) lam f i :=
      fun i => taoResolventLam_spec hlam (by omega : 1 ≤ t + 3) _ i
    let i0 : Fin (3 ^ (t + 2)) := ⟨r.val, by linarith [hpow, hr_lt]⟩
    let i1 : Fin (3 ^ (t + 2)) := ⟨r.val + P, by linarith [hpow, hr_lt]⟩
    let i2 : Fin (3 ^ (t + 2)) := ⟨r.val + 2 * P, by linarith [hpow, hr_lt]⟩
    have hm_r : m r = (1 / 3 : ℝ) * (g i0 + g i1 + g i2) := rfl
    set nr : Fin (3 ^ (t + 1)) := taoNext4 (t + 2) r
    have hnr_lt : nr.val < P := nr.isLt
    let fn : Fin 3 → ℝ := fun s => g ⟨nr.val + s.val * P, by have := s.isLt; nlinarith [hpow, hnr_lt]⟩
    have hm_nr : m nr = (1 / 3 : ℝ) * (fn 0 + fn 1 + fn 2) := by
      dsimp only [m, fn, taoLiftMean3]
      congr 1; congr 1; congr 1
      · congr 1; apply Fin.ext; simp
      · congr 1; apply Fin.ext; simp [P]
    have hnext_lift : ∀ s : ℕ, (hs : s < 3) →
        g (taoNext4 (t + 3) ⟨r.val + s * P, by
          rw [show t + 3 - 1 = t + 2 by omega]; nlinarith [hpow, hr_lt]⟩) =
        fn ⟨((4 * r.val + 2) / P + s) % 3, Nat.mod_lt _ (by decide)⟩ := by
      intro s hs
      dsimp only [fn]
      congr 1; apply Fin.ext; dsimp only [taoNext4, next4]
      rw [show t + 3 - 1 = t + 2 by omega, ← hpow]
      have harg : 4 * (r.val + s * P) + 2 = (4 * r.val + 2) + (4 * s) * P := by ring
      rw [harg, mod_three_mul_decomp _ P hP_pos]
      rw [Nat.add_mul_mod_self_right, Nat.add_mul_div_right _ _ hP_pos]
      have h4s : ((4 * r.val + 2) / P + 4 * s) % 3 = ((4 * r.val + 2) / P + s) % 3 := by omega
      rw [h4s]
      rfl
    have hsum_next : g (taoNext4 (t + 3) i0) + g (taoNext4 (t + 3) i1) + g (taoNext4 (t + 3) i2) =
        fn 0 + fn 1 + fn 2 := by
      have h0 := hnext_lift 0 (by decide)
      have h1 := hnext_lift 1 (by decide)
      have h2 := hnext_lift 2 (by decide)
      have hi0 : (⟨r.val + 0 * P, by nlinarith [hpow, hr_lt]⟩ : Fin (3 ^ (t + 2))) = i0 :=
        Fin.ext (by simp [i0])
      have hi1 : (⟨r.val + 1 * P, by nlinarith [hpow, hr_lt]⟩ : Fin (3 ^ (t + 2))) = i1 :=
        Fin.ext (by simp [i1])
      have hi2 : (⟨r.val + 2 * P, by nlinarith [hpow, hr_lt]⟩ : Fin (3 ^ (t + 2))) = i2 := rfl
      rw [hi0] at h0; rw [hi1] at h1; rw [hi2] at h2
      rw [h0, h1, h2]
      simpa only [add_zero] using add_three_cyclic_one fn ((4 * r.val + 2) / P)
    have hmod_i : ∀ s : ℕ, (r.val + s * P) % 3 = r.val % 3 := by
      intro s
      have hmul : s * P = 3 * (s * P2) := by nlinarith
      rw [hmul, Nat.add_mul_mod_self_left]
    have hdiv_i : ∀ s : ℕ, (r.val + s * P) / 3 = r.val / 3 + s * P2 := by
      intro s
      have hmul : s * P = (s * P2) * 3 := by nlinarith
      rw [hmul, Nat.add_mul_div_right _ _ (by decide : 0 < 3)]
    have hbr_avg : (1 / 3 : ℝ) *
        (taoNormBranchLam (by omega : 2 ≤ t + 3) lam f i0 +
         taoNormBranchLam (by omega : 2 ≤ t + 3) lam f i1 +
         taoNormBranchLam (by omega : 2 ≤ t + 3) lam f i2) =
        taoNormBranchLam (by omega : 2 ≤ t + 2) lam (taoLiftMean3 (by omega : 2 ≤ t + 2) f) r := by
      have hm0 : i0.val % 3 = r.val % 3 := rfl
      have hm1 : i1.val % 3 = r.val % 3 := by simpa only [one_mul] using hmod_i 1
      have hm2 : i2.val % 3 = r.val % 3 := hmod_i 2
      have hcases : r.val % 3 = 0 ∨ r.val % 3 = 1 ∨ r.val % 3 = 2 := by omega
      rcases hcases with hc0 | hc1 | hc2
      · set q1 := r1 (t + 2) r.val
        have hq1_lt : q1 < P2 := r1_lt (t + 2) r.val
        let ff : Fin 3 → ℝ := fun s => f ⟨q1 + s.val * P2, by
          change q1 + s.val * P2 < P; have := s.isLt; nlinarith [hpow2, hq1_lt]⟩
        have hr1_lift : ∀ s : ℕ, (hs : s < 3) →
            f ⟨r1 (t + 3) (r.val + s * P), r1_lt (t + 3) (r.val + s * P)⟩ =
            ff ⟨((4 * (r.val / 3)) / P2 + s) % 3, Nat.mod_lt _ (by decide)⟩ := by
          intro s hs
          dsimp only [ff]; congr 1; apply Fin.ext
          dsimp only [r1, q1]
          change (4 * ((r.val + s * P) / 3)) % P = (4 * (r.val / 3)) % P2 + ((4 * (r.val / 3) / P2 + s) % 3) * P2
          rw [hdiv_i s, ← hpow2]
          have harg : 4 * (r.val / 3 + s * P2) = 4 * (r.val / 3) + (4 * s) * P2 := by ring
          rw [harg, mod_three_mul_decomp _ P2 hP2_pos]
          rw [Nat.add_mul_mod_self_right, Nat.add_mul_div_right _ _ hP2_pos]
          have h4s : (4 * (r.val / 3) / P2 + 4 * s) % 3 = (4 * (r.val / 3) / P2 + s) % 3 := by omega
          rw [h4s]
        have h0 := hr1_lift 0 (by decide)
        have h1 := hr1_lift 1 (by decide)
        have h2 := hr1_lift 2 (by decide)
        simp only [zero_mul, one_mul, add_zero] at h0 h1
        unfold taoNormBranchLam
        simp only [hm0, hm1, hm2, hc0, ↓reduceIte, show ¬ ((0 : ℕ) = 2) by decide, add_zero]
        change (1 / 3 : ℝ) *
          ((3 * (lam - 1) / lam ^ 2) * f ⟨r1 (t + 3) r.val, r1_lt (t + 3) r.val⟩ +
           (3 * (lam - 1) / lam ^ 2) * f ⟨r1 (t + 3) (r.val + P), r1_lt (t + 3) (r.val + P)⟩ +
           (3 * (lam - 1) / lam ^ 2) * f ⟨r1 (t + 3) (r.val + 2 * P), r1_lt (t + 3) (r.val + 2 * P)⟩) =
          (3 * (lam - 1) / lam ^ 2) * taoLiftMean3 (by omega : 2 ≤ t + 2) f ⟨q1, hq1_lt⟩
        rw [h0, h1, h2]
        have hcyc := add_three_cyclic_one ff ((4 * (r.val / 3)) / P2)
        have hlm : taoLiftMean3 (by omega : 2 ≤ t + 2) f ⟨q1, hq1_lt⟩ = (1 / 3 : ℝ) * (ff 0 + ff 1 + ff 2) := by
          dsimp only [ff, P2, taoLiftMean3]
          congr 1; congr 1; congr 1
          · congr 1; apply Fin.ext; simp
          · congr 1; apply Fin.ext; simp
        rw [hlm]
        have hsum_eq :
            (3 * (lam - 1) / lam ^ 2) * ff ⟨4 * (r.val / 3) / P2 % 3, Nat.mod_lt _ (by decide)⟩ +
            (3 * (lam - 1) / lam ^ 2) * ff ⟨(4 * (r.val / 3) / P2 + 1) % 3, Nat.mod_lt _ (by decide)⟩ +
            (3 * (lam - 1) / lam ^ 2) * ff ⟨(4 * (r.val / 3) / P2 + 2) % 3, Nat.mod_lt _ (by decide)⟩ =
            (3 * (lam - 1) / lam ^ 2) * (ff 0 + ff 1 + ff 2) := by
          rw [← mul_add, ← mul_add, hcyc]
        rw [hsum_eq]; ring
      · unfold taoNormBranchLam
        simp only [hm0, hm1, hm2, hc1, show ¬ ((1 : ℕ) = 0) by decide,
          show ¬ ((1 : ℕ) = 2) by decide, ↓reduceIte, add_zero, mul_zero]
      · set q3 := r3 (t + 2) r.val
        have hq3_lt : q3 < P2 := r3_lt (t + 2) r.val
        let ff : Fin 3 → ℝ := fun s => f ⟨q3 + s.val * P2, by
          change q3 + s.val * P2 < P; have := s.isLt; nlinarith [hpow2, hq3_lt]⟩
        have hr3_lift : ∀ s : ℕ, (hs : s < 3) →
            f ⟨r3 (t + 3) (r.val + s * P), r3_lt (t + 3) (r.val + s * P)⟩ =
            ff ⟨((2 * (r.val / 3) + 1) / P2 + 2 * s) % 3, Nat.mod_lt _ (by decide)⟩ := by
          intro s hs
          dsimp only [ff]; congr 1; apply Fin.ext
          dsimp only [r3, q3]
          change (2 * ((r.val + s * P) / 3) + 1) % P =
            (2 * (r.val / 3) + 1) % P2 + (((2 * (r.val / 3) + 1) / P2 + 2 * s) % 3) * P2
          rw [hdiv_i s, ← hpow2]
          have harg : 2 * (r.val / 3 + s * P2) + 1 = (2 * (r.val / 3) + 1) + (2 * s) * P2 := by ring
          rw [harg, mod_three_mul_decomp _ P2 hP2_pos]
          rw [Nat.add_mul_mod_self_right, Nat.add_mul_div_right _ _ hP2_pos]
        have h0 := hr3_lift 0 (by decide)
        have h1 := hr3_lift 1 (by decide)
        have h2 := hr3_lift 2 (by decide)
        simp only [zero_mul, one_mul, mul_zero, mul_one, add_zero] at h0 h1
        unfold taoNormBranchLam
        simp only [hm0, hm1, hm2, hc2, show ¬ ((2 : ℕ) = 0) by decide, ↓reduceIte, zero_add]
        change (1 / 3 : ℝ) *
          ((3 * (lam - 1) / lam) * f ⟨r3 (t + 3) r.val, r3_lt (t + 3) r.val⟩ +
           (3 * (lam - 1) / lam) * f ⟨r3 (t + 3) (r.val + P), r3_lt (t + 3) (r.val + P)⟩ +
           (3 * (lam - 1) / lam) * f ⟨r3 (t + 3) (r.val + 2 * P), r3_lt (t + 3) (r.val + 2 * P)⟩) =
          (3 * (lam - 1) / lam) * taoLiftMean3 (by omega : 2 ≤ t + 2) f ⟨q3, hq3_lt⟩
        rw [h0, h1, h2]
        have hcyc := add_three_cyclic_two ff ((2 * (r.val / 3) + 1) / P2)
        have hlm : taoLiftMean3 (by omega : 2 ≤ t + 2) f ⟨q3, hq3_lt⟩ = (1 / 3 : ℝ) * (ff 0 + ff 1 + ff 2) := by
          dsimp only [ff, P2, taoLiftMean3]
          congr 1; congr 1; congr 1
          · congr 1; apply Fin.ext; simp
          · congr 1; apply Fin.ext; simp
        rw [hlm]
        have hsum_eq :
            (3 * (lam - 1) / lam) * ff ⟨(2 * (r.val / 3) + 1) / P2 % 3, Nat.mod_lt _ (by decide)⟩ +
            (3 * (lam - 1) / lam) * ff ⟨((2 * (r.val / 3) + 1) / P2 + 2) % 3, Nat.mod_lt _ (by decide)⟩ +
            (3 * (lam - 1) / lam) * ff ⟨((2 * (r.val / 3) + 1) / P2 + 4) % 3, Nat.mod_lt _ (by decide)⟩ =
            (3 * (lam - 1) / lam) * (ff 0 + ff 1 + ff 2) := by
          rw [← mul_add, ← mul_add, hcyc]
        rw [hsum_eq]; ring
    rw [hm_r, hm_nr]
    have hsp0 := hspec i0; have hsp1 := hspec i1; have hsp2 := hspec i2
    have hcomb : (1 / 3 : ℝ) * (g i0 + g i1 + g i2) -
        lam ^ (-2 : ℝ) * ((1 / 3 : ℝ) * (g (taoNext4 (t + 3) i0) + g (taoNext4 (t + 3) i1) + g (taoNext4 (t + 3) i2))) =
        (1 / 3 : ℝ) * (taoNormBranchLam (by omega : 2 ≤ t + 3) lam f i0 +
          taoNormBranchLam (by omega : 2 ≤ t + 3) lam f i1 +
          taoNormBranchLam (by omega : 2 ≤ t + 3) lam f i2) := by
      have : (g i0 + g i1 + g i2) - lam ^ (-2 : ℝ) * (g (taoNext4 (t + 3) i0) + g (taoNext4 (t + 3) i1) + g (taoNext4 (t + 3) i2)) =
          (g i0 - lam ^ (-2 : ℝ) * g (taoNext4 (t + 3) i0)) +
          (g i1 - lam ^ (-2 : ℝ) * g (taoNext4 (t + 3) i1)) +
          (g i2 - lam ^ (-2 : ℝ) * g (taoNext4 (t + 3) i2)) := by ring
      rw [hsp0, hsp1, hsp2] at this
      linarith
    rw [hsum_next, hbr_avg] at hcomb
    exact hcomb
  exact hm_eq

/-- **Exact `3`-Adic Martingale Identity for `taoNormDensityLam`** (`[AF1]`/`[AG1]`):
for EVERY `lam > 1` and EVERY `k ≥ 2`, the conditional expectation of `taoNormDensityLam lam k`
on `mod 3^(k - 2)` equals `taoNormDensityLam lam (k - 1)` identically! -/
theorem taoNormDensityLam_martingale {lam : ℝ} (hlam : 1 < lam) {k : ℕ} (hk : 2 ≤ k) :
    taoLiftMean3 hk (taoNormDensityLam lam k) =
      fun r : Fin (3 ^ (k - 2)) =>
        taoNormDensityLam lam (k - 1) ⟨r.val, by
          have := r.isLt; rw [show k - 1 - 1 = k - 2 by omega]; exact this⟩ := by
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => omega
    | succ t =>
      cases t with
      | zero =>
        -- Base case `k = 2`: `taoLiftMean3` on `Fin 3` is `taoHaarAvg`, which equals `1 = h̃_1(0)`
        funext r
        have havg : taoHaarAvg (taoNormDensityLam lam 2) = 1 := by
          unfold taoNormDensityLam taoHaarAvg
          have hfac_pos : 0 < taoHaarFactor lam := by
            unfold taoHaarFactor
            exact div_pos (Real.rpow_pos_of_pos (lt_trans zero_lt_one hlam) _) (by linarith)
          have hfac_ne : taoHaarFactor lam ≠ 0 := hfac_pos.ne'
          have hraw := taoHaarAvg_taoDensityLam hlam (k := 2) (by omega)
          unfold taoHaarAvg at hraw
          simp only [show (2 : ℕ) - 1 = 1 by decide, pow_one] at hraw ⊢
          simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
          have hsum : ∑ i : Fin (3 ^ 1), taoDensityLam lam 2 i = 3 * taoHaarFactor lam := by
            have := congrArg ((3 : ℝ) * ·) hraw
            norm_num at this ⊢; linarith
          rw [hsum]
          push_cast
          field_simp [hfac_ne]
        have hr0 : r.val = 0 := by have := r.isLt; omega
        unfold taoLiftMean3
        have h3 : taoHaarAvg (taoNormDensityLam lam 2) =
            (1 / 3 : ℝ) * (taoNormDensityLam lam 2 ⟨0, by decide⟩ +
              taoNormDensityLam lam 2 ⟨1, by decide⟩ + taoNormDensityLam lam 2 ⟨2, by decide⟩) := by
          unfold taoHaarAvg
          have hsum3 : ∑ i : Fin (3 ^ 1), taoNormDensityLam lam 2 i =
              taoNormDensityLam lam 2 ⟨0, by decide⟩ +
              taoNormDensityLam lam 2 ⟨1, by decide⟩ +
              taoNormDensityLam lam 2 ⟨2, by decide⟩ := by
            change ∑ i : Fin 3, taoNormDensityLam lam 2 i = _
            rw [Fin.sum_univ_three]
            rfl
          rw [hsum3]
          norm_num
        have hlhs : (1 / 3 : ℝ) *
            (taoNormDensityLam lam 2 ⟨r.val, by omega⟩ +
             taoNormDensityLam lam 2 ⟨r.val + 3 ^ 0, by omega⟩ +
             taoNormDensityLam lam 2 ⟨r.val + 2 * 3 ^ 0, by omega⟩) =
            taoHaarAvg (taoNormDensityLam lam 2) := by
          rw [h3]; simp only [hr0, pow_zero, zero_add, mul_one]
        have hrhs : taoNormDensityLam lam 1 ⟨r.val, by omega⟩ = 1 := by
          unfold taoNormDensityLam taoDensityLam
          simp
        rw [hlhs, havg, hrhs]
      | succ u =>
        -- Inductive step `k = u + 3` from `u + 2`
        have hk_prev : 2 ≤ u + 2 := by omega
        have hih := ih hk_prev
        have hstep := taoNormStepLam_taoNormDensityLam hlam (k := u + 3) (by omega)
        rw [← hstep]
        have hcomm := taoLiftMean3_taoNormStepLam hlam hk_prev (taoNormDensityLam lam (u + 2))
        have hfun_eq :
            (fun j : Fin (3 ^ (u + 3 - 2)) =>
              taoNormDensityLam lam (u + 3 - 1) ⟨j.val, by
                have := j.isLt; rw [show u + 3 - 1 - 1 = u + 3 - 2 by omega]; exact this⟩) =
            (fun j : Fin (3 ^ (u + 2 + 1 - 2)) =>
              taoNormDensityLam lam (u + 2) ⟨j.val, by
                have := j.isLt; rw [show u + 2 - 1 = u + 2 + 1 - 2 by omega]; exact this⟩) := rfl
        rw [hfun_eq, hcomm, hih]
        funext r
        have hstep_prev := taoNormStepLam_taoNormDensityLam hlam hk_prev
        exact congrFun hstep_prev ⟨r.val, by have := r.isLt; rw [show u + 2 - 1 = u + 3 - 2 by omega]; exact this⟩

/-- Sibling multiplier `M_k(i) = h̃_k(i) / h̃_{k-1}(i mod 3^(k-2))` for `taoNormDensityLam`. -/
noncomputable def taoSibMult (lam : ℝ) {k : ℕ} (_hk : 2 ≤ k) (i : Fin (3 ^ (k - 1))) : ℝ :=
  taoNormDensityLam lam k i /
    lift3 (fun r : Fin (3 ^ (k - 2)) =>
      taoNormDensityLam lam (k - 1) ⟨r.val, by
        have := r.isLt; rw [show k - 1 - 1 = k - 2 by omega]; exact this⟩)
      ⟨i.val, by have := i.isLt; rw [show k - 2 + 1 = k - 1 by omega]; exact this⟩

/-- Sibling multiplier `M_{n+1}(i) = Ỹ_{n+1}(i) / Ỹ_n(i mod 3^n)` for `klNormIter`. -/
noncomputable def klSibMult (lam : ℝ) (n : ℕ) (i : Fin (3 ^ (n + 1))) : ℝ :=
  klNormIter lam (n + 1) i / lift3 (klNormIter lam n) i

/-- **3-Line `lift3`-Commutation Harnack Nesting Theorem for `taoNormDensityLam`** (`[AH1]`/`[AI2]`):
if `m ≤ taoSibMult lam k₀ ≤ M` at some level `k₀ ≥ 2`, then `m ≤ taoSibMult lam k ≤ M` holds
UNIFORMLY for ALL `k ≥ k₀` and ALL `i : Fin (3 ^ (k - 1))`! -/
theorem taoNormDensityLam_harnack_nested {lam m M : ℝ} (hlam : 1 < lam)
    {k₀ : ℕ} (hk₀ : 2 ≤ k₀)
    (hlo : ∀ i : Fin (3 ^ (k₀ - 1)), m ≤ taoSibMult lam hk₀ i)
    (hhi : ∀ i : Fin (3 ^ (k₀ - 1)), taoSibMult lam hk₀ i ≤ M) :
    ∀ k : ℕ, (hk : k₀ ≤ k) → ∀ i : Fin (3 ^ (k - 1)),
      m ≤ taoSibMult lam (le_trans hk₀ hk) i ∧ taoSibMult lam (le_trans hk₀ hk) i ≤ M := by
  intro k hk
  induction k with
  | zero => omega
  | succ n ih =>
    by_cases hbase : n + 1 = k₀
    · subst hbase
      intro i
      exact ⟨hlo i, hhi i⟩
    · have hn_ge : k₀ ≤ n := by omega
      have hn2 : 2 ≤ n := le_trans hk₀ hn_ge
      have hih := ih hn_ge
      -- Lift the pointwise bracket `m * lift3(h_{n-1}) ≤ h_n ≤ M * lift3(h_{n-1})` through `K_λ`!
      set fprev : Fin (3 ^ (n - 2)) → ℝ := fun r =>
        taoNormDensityLam lam (n - 1) ⟨r.val, by
          have := r.isLt; rw [show n - 1 - 1 = n - 2 by omega]; exact this⟩
      set liftPrev : Fin (3 ^ (n + 1 - 2)) → ℝ := fun j =>
        lift3 fprev ⟨j.val, by have := j.isLt; rw [show n - 2 + 1 = n + 1 - 2 by omega]; exact this⟩
      set hcurr : Fin (3 ^ (n + 1 - 2)) → ℝ := fun j =>
        taoNormDensityLam lam n ⟨j.val, by have := j.isLt; rw [show n - 1 = n + 1 - 2 by omega]; exact this⟩
      have hbr_lo : ∀ j, m * liftPrev j ≤ hcurr j := by
        intro j
        have hpos : 0 < liftPrev j := taoNormDensityLam_pos hlam (by omega : 1 ≤ n - 1) _
        have h1 := (hih ⟨j.val, by have := j.isLt; rw [show n - 1 = n + 1 - 2 by omega]; exact this⟩).1
        unfold taoSibMult at h1
        exact (le_div_iff₀ hpos).mp h1
      have hbr_hi : ∀ j, hcurr j ≤ M * liftPrev j := by
        intro j
        have hpos : 0 < liftPrev j := taoNormDensityLam_pos hlam (by omega : 1 ≤ n - 1) _
        have h2 := (hih ⟨j.val, by have := j.isLt; rw [show n - 1 = n + 1 - 2 by omega]; exact this⟩).2
        unfold taoSibMult at h2
        exact (div_le_iff₀ hpos).mp h2
      have hstep_n : taoNormStepLam hn2 lam fprev = taoNormDensityLam lam n :=
        taoNormStepLam_taoNormDensityLam hlam hn2
      have hstep_succ : taoNormStepLam (by omega : 2 ≤ n + 1) lam hcurr = taoNormDensityLam lam (n + 1) :=
        taoNormStepLam_taoNormDensityLam hlam (by omega : 2 ≤ n + 1)
      have hcomm : taoNormStepLam (by omega : 2 ≤ n + 1) lam liftPrev =
          fun i : Fin (3 ^ (n + 1 - 1)) =>
            lift3 (taoNormDensityLam lam n)
              ⟨i.val, by have := i.isLt; rw [show n - 1 + 1 = n + 1 - 1 by omega]; exact this⟩ := by
        rw [← hstep_n]
        exact taoNormStepLam_lift3 hlam hn2 fprev
      intro i
      have hmono_lo := taoNormStepLam_mono (by omega : 2 ≤ n + 1) hlam hbr_lo i
      have hmono_hi := taoNormStepLam_mono (by omega : 2 ≤ n + 1) hlam hbr_hi i
      rw [taoNormStepLam_const_mul, hcomm, hstep_succ] at hmono_lo
      rw [taoNormStepLam_const_mul, hcomm, hstep_succ] at hmono_hi
      have hpos_i : 0 < lift3 (fun r : Fin (3 ^ (n + 1 - 2)) =>
          taoNormDensityLam lam (n + 1 - 1) ⟨r.val, by
            have := r.isLt; rw [show n + 1 - 1 - 1 = n + 1 - 2 by omega]; exact this⟩)
          ⟨i.val, by have := i.isLt; rw [show n + 1 - 2 + 1 = n + 1 - 1 by omega]; exact this⟩ :=
        taoNormDensityLam_pos hlam (by omega : 1 ≤ n) _
      unfold taoSibMult
      exact ⟨(le_div_iff₀ hpos_i).mpr hmono_lo, (div_le_iff₀ hpos_i).mpr hmono_hi⟩

/-- **3-Line `lift3`-Commutation Harnack Nesting Theorem for `klNormIter`** (`[AH1]`):
if `m ≤ klSibMult lam n₀ ≤ M`, then `m ≤ klSibMult lam n ≤ M` for ALL `n ≥ n₀` and ALL `lam > 0`! -/
theorem klNormIter_harnack_nested {lam m M : ℝ} (hlam : 0 < lam) {n₀ : ℕ}
    (hlo : ∀ i : Fin (3 ^ (n₀ + 1)), m ≤ klSibMult lam n₀ i)
    (hhi : ∀ i : Fin (3 ^ (n₀ + 1)), klSibMult lam n₀ i ≤ M) :
    ∀ n : ℕ, n₀ ≤ n → ∀ i : Fin (3 ^ (n + 1)),
      m ≤ klSibMult lam n i ∧ klSibMult lam n i ≤ M := by
  intro n hn
  induction n with
  | zero =>
    have h0 : n₀ = 0 := by omega
    subst h0
    intro i; exact ⟨hlo i, hhi i⟩
  | succ k ih =>
    by_cases hbase : k + 1 = n₀
    · subst hbase; intro i; exact ⟨hlo i, hhi i⟩
    · have hk_ge : n₀ ≤ k := by omega
      have hih := ih hk_ge
      have hbr_lo : ∀ j, m * lift3 (klNormIter lam k) j ≤ klNormIter lam (k + 1) j := by
        intro j
        have hpos : 0 < lift3 (klNormIter lam k) j := klNormIter_pos hlam k _
        exact (le_div_iff₀ hpos).mp (hih j).1
      have hbr_hi : ∀ j, klNormIter lam (k + 1) j ≤ M * lift3 (klNormIter lam k) j := by
        intro j
        have hpos : 0 < lift3 (klNormIter lam k) j := klNormIter_pos hlam k _
        exact (div_le_iff₀ hpos).mp (hih j).2
      have hfac_pos : 0 < klHaarFactor lam := klHaarFactor_pos hlam
      intro i
      have hmono_lo : klNormStep lam (fun j => m * lift3 (klNormIter lam k) j) i ≤
          klNormStep lam (klNormIter lam (k + 1)) i := by
        unfold klNormStep
        exact div_le_div_of_nonneg_right (klLinearStep_mono hlam hbr_lo i) hfac_pos.le
      have hmono_hi : klNormStep lam (klNormIter lam (k + 1)) i ≤
          klNormStep lam (fun j => M * lift3 (klNormIter lam k) j) i := by
        unfold klNormStep
        exact div_le_div_of_nonneg_right (klLinearStep_mono hlam hbr_hi i) hfac_pos.le
      have hmul_lo : klNormStep lam (fun j => m * lift3 (klNormIter lam k) j) i =
          m * lift3 (klNormIter lam (k + 1)) i := by
        unfold klNormStep
        rw [klLinearStep_const_mul, mul_div_assoc]
        congr 1
        have hcomm := congrFun (klNormStep_lift3 lam (klNormIter lam k)) i
        unfold klNormStep at hcomm
        rw [hcomm]
        unfold lift3
        exact (klNormIter_succ hlam k _).symm
      have hmul_hi : klNormStep lam (fun j => M * lift3 (klNormIter lam k) j) i =
          M * lift3 (klNormIter lam (k + 1)) i := by
        unfold klNormStep
        rw [klLinearStep_const_mul, mul_div_assoc]
        congr 1
        have hcomm := congrFun (klNormStep_lift3 lam (klNormIter lam k)) i
        unfold klNormStep at hcomm
        rw [hcomm]
        unfold lift3
        exact (klNormIter_succ hlam k _).symm
      rw [hmul_lo, ← klNormIter_succ hlam (k + 1) i] at hmono_lo
      rw [hmul_hi, ← klNormIter_succ hlam (k + 1) i] at hmono_hi
      have hpos_i : 0 < lift3 (klNormIter lam (k + 1)) i := klNormIter_pos hlam (k + 1) _
      unfold klSibMult
      exact ⟨(le_div_iff₀ hpos_i).mpr hmono_lo, (div_le_iff₀ hpos_i).mpr hmono_hi⟩

/-!
### Certified Pure-Kernel Rational Harnack Brackets for Critical `taoDensity` (`λ = 2`)
-/

/-- Exact integer numerators of `taoDensity 2` over common denominator `7`. -/
def taoDensity2Num (i : Fin 3) : ℕ :=
  match i.val with
  | 0 => 8
  | 1 => 2
  | _ => 11

/-- Exact integer numerators of `taoDensity 3` over common denominator `9709 = 7 * 1387`. -/
def taoDensity3Num (i : Fin 9) : ℕ :=
  match i.val with
  | 0 => 9632
  | 1 => 4316
  | 2 => 5240
  | 3 => 6392
  | 4 => 2408
  | 5 => 17246
  | 6 => 17264
  | 7 => 1598
  | _ => 23285

/-- Exact integer numerators of `taoDensity 4` over common denominator `222399981598543`. -/
def taoDensity4Num (i : Fin 27) : ℕ :=
  match i.val with
  | 0 => 206304311253152
  | 1 => 150525034686320
  | 2 => 163308720110816
  | 3 => 129212330435984
  | 4 => 81671712270368
  | 5 => 227685620749124
  | 6 => 602100138745280
  | 7 => 32303082608996
  | 8 => 600646079023112
  | 9 => 128917364567168
  | 10 => 60046094422472
  | 11 => 76412887341320
  | 12 => 178974237051488
  | 13 => 51576077813288
  | 14 => 351372190518488
  | 15 => 240184377689888
  | 16 => 44743559262872
  | 17 => 191231605683938
  | 18 => 326686849081472
  | 19 => 86023263901604
  | 20 => 120369824284304
  | 21 => 131070003439880
  | 22 => 32229341141792
  | 23 => 606082805474114
  | 24 => 344093055606416
  | 25 => 32767500859970
  | _ => 808261435137035

/-- Pure-kernel exact certification `taoDensity 2 i = taoDensity2Num i / 7` (`[8/7, 2/7, 11/7]`). -/
theorem taoDensity_two_exact (i : Fin 3) :
    taoDensity 2 i = (taoDensity2Num i : ℝ) / 7 := by
  have hrec_int : ∀ j : Fin 3,
      4 * taoDensity2Num j =
        taoDensity2Num ⟨(4 * j.val + 2) % 3, Nat.mod_lt _ (by decide)⟩ +
        (if j.val % 3 = 0 then 21 else 0) +
        (if j.val % 3 = 2 then 42 else 0) := by
    decide
  have hfun : (fun j : Fin 3 => (taoDensity2Num j : ℝ) / 7) = taoNormDensityLam 2 2 := by
    rw [← taoNormStepLam_taoNormDensityLam (by norm_num : (1 : ℝ) < 2) (by decide : 2 ≤ 2)]
    apply taoResolventLam_eq_of_spec (by norm_num : (1 : ℝ) < 2) (by decide : 1 ≤ 2)
    intro j
    have hjR : (4 : ℝ) * (taoDensity2Num j : ℝ) =
        (taoDensity2Num ⟨(4 * j.val + 2) % 3, Nat.mod_lt _ (by decide)⟩ : ℝ) +
        (if j.val % 3 = 0 then (21 : ℝ) else 0) +
        (if j.val % 3 = 2 then (42 : ℝ) else 0) := by
      have h := hrec_int j
      exact_mod_cast h
    have h2m2 : (2 : ℝ) ^ (-2 : ℝ) = 1 / 4 := by
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    have hnext : taoNext4 2 j = ⟨(4 * j.val + 2) % 3, Nat.mod_lt _ (by decide)⟩ := rfl
    have h1 : ∀ r : Fin 1, taoNormDensityLam 2 1 r = 1 := fun _ => by
      unfold taoNormDensityLam taoDensityLam; simp
    unfold taoNormBranchLam
    rw [h2m2, hnext]
    simp only [h1]
    split_ifs at hjR ⊢ <;> linarith
  have h := congrFun hfun i
  rw [taoNormDensityLam_two_eq_taoDensity (by decide)] at h
  exact h.symm

/-- Pure-kernel exact certification `taoDensity 3 i = taoDensity3Num i / 9709`. -/
theorem taoDensity_three_exact (i : Fin 9) :
    taoDensity 3 i = (taoDensity3Num i : ℝ) / 9709 := by
  have hrec_int : ∀ j : Fin 9,
      4 * taoDensity3Num j =
        taoDensity3Num ⟨(4 * j.val + 2) % 9, Nat.mod_lt _ (by decide)⟩ +
        (if j.val % 3 = 0 then 3 * 1387 * taoDensity2Num ⟨(4 * (j.val / 3)) % 3, Nat.mod_lt _ (by decide)⟩ else 0) +
        (if j.val % 3 = 2 then 6 * 1387 * taoDensity2Num ⟨(2 * (j.val / 3) + 1) % 3, Nat.mod_lt _ (by decide)⟩ else 0) := by
    decide
  have hfun : (fun j : Fin 9 => (taoDensity3Num j : ℝ) / 9709) = taoNormDensityLam 2 3 := by
    rw [← taoNormStepLam_taoNormDensityLam (by norm_num : (1 : ℝ) < 2) (by decide : 2 ≤ 3)]
    apply taoResolventLam_eq_of_spec (by norm_num : (1 : ℝ) < 2) (by decide : 1 ≤ 3)
    intro j
    have hjR : (4 : ℝ) * (taoDensity3Num j : ℝ) =
        (taoDensity3Num ⟨(4 * j.val + 2) % 9, Nat.mod_lt _ (by decide)⟩ : ℝ) +
        (if j.val % 3 = 0 then (3 * 1387 : ℝ) * (taoDensity2Num ⟨(4 * (j.val / 3)) % 3, Nat.mod_lt _ (by decide)⟩ : ℝ) else 0) +
        (if j.val % 3 = 2 then (6 * 1387 : ℝ) * (taoDensity2Num ⟨(2 * (j.val / 3) + 1) % 3, Nat.mod_lt _ (by decide)⟩ : ℝ) else 0) := by
      have h := hrec_int j
      exact_mod_cast h
    have h2m2 : (2 : ℝ) ^ (-2 : ℝ) = 1 / 4 := by
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    have hnext : taoNext4 3 j = ⟨(4 * j.val + 2) % 9, Nat.mod_lt _ (by decide)⟩ := rfl
    have h2eq : ∀ r : Fin 3, taoNormDensityLam 2 2 r = (taoDensity2Num r : ℝ) / 7 := fun r => by
      rw [taoNormDensityLam_two_eq_taoDensity (by decide), taoDensity_two_exact]
    unfold taoNormBranchLam
    rw [h2m2, hnext]
    simp only [h2eq]
    have hr1 : (⟨r1 3 j.val, r1_lt 3 j.val⟩ : Fin 3) = ⟨(4 * (j.val / 3)) % 3, Nat.mod_lt _ (by decide)⟩ := rfl
    have hr3 : (⟨r3 3 j.val, r3_lt 3 j.val⟩ : Fin 3) = ⟨(2 * (j.val / 3) + 1) % 3, Nat.mod_lt _ (by decide)⟩ := rfl
    rw [hr1, hr3]
    split_ifs at hjR ⊢ <;> linarith
  have h := congrFun hfun i
  rw [taoNormDensityLam_two_eq_taoDensity (by decide)] at h
  exact h.symm

/-- Pure-kernel exact certification `taoDensity 4 i = taoDensity4Num i / 222399981598543`. -/
theorem taoDensity_four_exact (i : Fin 27) :
    taoDensity 4 i = (taoDensity4Num i : ℝ) / 222399981598543 := by
  have hrec_int : ∀ j : Fin 27,
      4 * 9709 * taoDensity4Num j =
        9709 * taoDensity4Num ⟨(4 * j.val + 2) % 27, Nat.mod_lt _ (by decide)⟩ +
        (if j.val % 3 = 0 then 3 * 222399981598543 * taoDensity3Num ⟨(4 * (j.val / 3)) % 9, Nat.mod_lt _ (by decide)⟩ else 0) +
        (if j.val % 3 = 2 then 6 * 222399981598543 * taoDensity3Num ⟨(2 * (j.val / 3) + 1) % 9, Nat.mod_lt _ (by decide)⟩ else 0) := by
    decide
  have hfun : (fun j : Fin 27 => (taoDensity4Num j : ℝ) / 222399981598543) = taoNormDensityLam 2 4 := by
    rw [← taoNormStepLam_taoNormDensityLam (by norm_num : (1 : ℝ) < 2) (by decide : 2 ≤ 4)]
    apply taoResolventLam_eq_of_spec (by norm_num : (1 : ℝ) < 2) (by decide : 1 ≤ 4)
    intro j
    have hjR : (4 * 9709 : ℝ) * (taoDensity4Num j : ℝ) =
        (9709 : ℝ) * (taoDensity4Num ⟨(4 * j.val + 2) % 27, Nat.mod_lt _ (by decide)⟩ : ℝ) +
        (if j.val % 3 = 0 then (3 * 222399981598543 : ℝ) * (taoDensity3Num ⟨(4 * (j.val / 3)) % 9, Nat.mod_lt _ (by decide)⟩ : ℝ) else 0) +
        (if j.val % 3 = 2 then (6 * 222399981598543 : ℝ) * (taoDensity3Num ⟨(2 * (j.val / 3) + 1) % 9, Nat.mod_lt _ (by decide)⟩ : ℝ) else 0) := by
      have h := hrec_int j
      exact_mod_cast h
    have h2m2 : (2 : ℝ) ^ (-2 : ℝ) = 1 / 4 := by
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    have hnext : taoNext4 4 j = ⟨(4 * j.val + 2) % 27, Nat.mod_lt _ (by decide)⟩ := rfl
    have h3eq : ∀ r : Fin 9, taoNormDensityLam 2 3 r = (taoDensity3Num r : ℝ) / 9709 := fun r => by
      rw [taoNormDensityLam_two_eq_taoDensity (by decide), taoDensity_three_exact]
    unfold taoNormBranchLam
    rw [h2m2, hnext]
    simp only [h3eq]
    have hr1 : (⟨r1 4 j.val, r1_lt 4 j.val⟩ : Fin 9) = ⟨(4 * (j.val / 3)) % 9, Nat.mod_lt _ (by decide)⟩ := rfl
    have hr3 : (⟨r3 4 j.val, r3_lt 4 j.val⟩ : Fin 9) = ⟨(2 * (j.val / 3) + 1) % 9, Nat.mod_lt _ (by decide)⟩ := rfl
    rw [hr1, hr3]
    split_ifs at hjR ⊢ <;> linarith
  have h := congrFun hfun i
  rw [taoNormDensityLam_two_eq_taoDensity (by decide)] at h
  exact h.symm

/-- **Certified Level-`2` All-`k` Harnack Bracket for Critical `taoDensity`**:
for EVERY `k ≥ 2` and EVERY `i : Fin (3 ^ (k - 1))`, `2 / 7 ≤ taoSibMult 2 hk i ≤ 11 / 7`! -/
theorem taoDensity_harnack_bracket_two {k : ℕ} (hk : 2 ≤ k) (i : Fin (3 ^ (k - 1))) :
    (2 / 7 : ℝ) ≤ taoSibMult 2 hk i ∧ taoSibMult 2 hk i ≤ (11 / 7 : ℝ) := by
  have hbase : ∀ j : Fin 3, (2 / 7 : ℝ) ≤ taoSibMult 2 (by decide : 2 ≤ 2) j ∧
      taoSibMult 2 (by decide : 2 ≤ 2) j ≤ (11 / 7 : ℝ) := by
    intro j
    simp only [taoSibMult, lift3]
    rw [taoNormDensityLam_two_eq_taoDensity (by decide), taoDensity_two_exact j]
    have h1 : ∀ r : Fin 1, taoNormDensityLam 2 1 r = 1 := fun _ => by
      unfold taoNormDensityLam taoDensityLam; simp
    rw [h1, div_one]
    fin_cases j <;> dsimp [taoDensity2Num] <;> norm_num
  exact taoNormDensityLam_harnack_nested (by norm_num : (1 : ℝ) < 2) (by decide : 2 ≤ 2)
    (fun j => (hbase j).1) (fun j => (hbase j).2) k hk i

/-- **Certified Level-`3` Exact Rational All-`k` Harnack Bracket for Critical `taoDensity`**:
for EVERY `k ≥ 3` and EVERY `i`, `5240 / 15257 ≤ taoSibMult 2 hk i ≤ 2158 / 1387`,
and hence strictly **`1 / 3 < taoSibMult 2 hk i < 39 / 25`**! -/
theorem taoDensity_harnack_bracket_three_exact {k : ℕ} (hk : 3 ≤ k) (i : Fin (3 ^ (k - 1))) :
    (5240 / 15257 : ℝ) ≤ taoSibMult 2 (by omega : 2 ≤ k) i ∧
      taoSibMult 2 (by omega : 2 ≤ k) i ≤ (2158 / 1387 : ℝ) := by
  have hlo_nat : ∀ j : Fin 9,
      5240 * 1387 * taoDensity2Num ⟨j.val % 3, Nat.mod_lt _ (by decide)⟩ ≤
        15257 * taoDensity3Num j := by decide
  have hhi_nat : ∀ j : Fin 9,
      taoDensity3Num j ≤ 2158 * taoDensity2Num ⟨j.val % 3, Nat.mod_lt _ (by decide)⟩ := by decide
  have hbase : ∀ j : Fin 9,
      (5240 / 15257 : ℝ) ≤ taoSibMult 2 (by decide : 2 ≤ 3) j ∧
      taoSibMult 2 (by decide : 2 ≤ 3) j ≤ (2158 / 1387 : ℝ) := by
    intro j
    simp only [taoSibMult, lift3]
    rw [taoNormDensityLam_two_eq_taoDensity (by decide), taoDensity_three_exact j,
        taoNormDensityLam_two_eq_taoDensity (by decide)]
    change (5240 / 15257 : ℝ) ≤
        ((taoDensity3Num j : ℝ) / 9709) / taoDensity 2 ⟨j.val % 3, Nat.mod_lt _ (by decide)⟩ ∧
        ((taoDensity3Num j : ℝ) / 9709) / taoDensity 2 ⟨j.val % 3, Nat.mod_lt _ (by decide)⟩ ≤
          (2158 / 1387 : ℝ)
    rw [taoDensity_two_exact]
    have h2pos : (0 : ℝ) < (taoDensity2Num ⟨j.val % 3, Nat.mod_lt _ (by decide)⟩ : ℝ) := by
      have : 0 < taoDensity2Num ⟨j.val % 3, Nat.mod_lt _ (by decide)⟩ := by
        revert j; decide
      exact_mod_cast this
    have hden_pos : (0 : ℝ) < (taoDensity2Num ⟨j.val % 3, Nat.mod_lt _ (by decide)⟩ : ℝ) / 7 :=
      div_pos h2pos (by norm_num)
    have hloR : (5240 * 1387 : ℝ) * (taoDensity2Num ⟨j.val % 3, Nat.mod_lt _ (by decide)⟩ : ℝ) ≤
        (15257 : ℝ) * (taoDensity3Num j : ℝ) := by exact_mod_cast hlo_nat j
    have hhiR : (taoDensity3Num j : ℝ) ≤
        (2158 : ℝ) * (taoDensity2Num ⟨j.val % 3, Nat.mod_lt _ (by decide)⟩ : ℝ) := by
      exact_mod_cast hhi_nat j
    constructor
    · rw [le_div_iff₀ hden_pos]; linarith
    · rw [div_le_iff₀ hden_pos]; linarith
  exact taoNormDensityLam_harnack_nested (by norm_num : (1 : ℝ) < 2) (by decide : 2 ≤ 3)
    (fun j => (hbase j).1) (fun j => (hbase j).2) k hk i

/-- **Strict Level-`3` Harnack Bracket (`1/3 < M_k < 39/25`)**:
first level strictly beating `1 / 3` for ALL `k ≥ 3`! -/
theorem taoDensity_harnack_bracket_three_strict {k : ℕ} (hk : 3 ≤ k) (i : Fin (3 ^ (k - 1))) :
    (1 / 3 : ℝ) < taoSibMult 2 (by omega : 2 ≤ k) i ∧
      taoSibMult 2 (by omega : 2 ≤ k) i < (39 / 25 : ℝ) := by
  obtain ⟨hlo, hhi⟩ := taoDensity_harnack_bracket_three_exact hk i
  exact ⟨lt_of_lt_of_le (by norm_num) hlo, lt_of_le_of_lt hhi (by norm_num)⟩

/-- **Certified Level-`4` Strict All-`k` Harnack Bracket (`7/20 < M_k < 77/50`)** for ALL `k ≥ 4`! -/
theorem taoDensity_harnack_bracket_four_strict {k : ℕ} (hk : 4 ≤ k) (i : Fin (3 ^ (k - 1))) :
    (7 / 20 : ℝ) < taoSibMult 2 (by omega : 2 ≤ k) i ∧
      taoSibMult 2 (by omega : 2 ≤ k) i < (77 / 50 : ℝ) := by
  have hlo_nat : ∀ j : Fin 27,
      7 * 222399981598543 * taoDensity3Num ⟨j.val % 9, Nat.mod_lt _ (by decide)⟩ <
        20 * 9709 * taoDensity4Num j := by decide
  have hhi_nat : ∀ j : Fin 27,
      50 * 9709 * taoDensity4Num j <
        77 * 222399981598543 * taoDensity3Num ⟨j.val % 9, Nat.mod_lt _ (by decide)⟩ := by decide
  -- Use slightly tighter closed rational bracket `[191231605683938/533379706614695, 303041402737057/197523436123621]`
  -- or directly `[358/1000, 1535/1000]`!
  have hlo_c : ∀ j : Fin 27,
      358 * 222399981598543 * taoDensity3Num ⟨j.val % 9, Nat.mod_lt _ (by decide)⟩ ≤
        1000 * 9709 * taoDensity4Num j := by decide
  have hhi_c : ∀ j : Fin 27,
      1000 * 9709 * taoDensity4Num j ≤
        1535 * 222399981598543 * taoDensity3Num ⟨j.val % 9, Nat.mod_lt _ (by decide)⟩ := by decide
  have hbase : ∀ j : Fin 27,
      (358 / 1000 : ℝ) ≤ taoSibMult 2 (by decide : 2 ≤ 4) j ∧
      taoSibMult 2 (by decide : 2 ≤ 4) j ≤ (1535 / 1000 : ℝ) := by
    intro j
    simp only [taoSibMult, lift3]
    rw [taoNormDensityLam_two_eq_taoDensity (by decide), taoDensity_four_exact j,
        taoNormDensityLam_two_eq_taoDensity (by decide)]
    change (358 / 1000 : ℝ) ≤
        ((taoDensity4Num j : ℝ) / 222399981598543) / taoDensity 3 ⟨j.val % 9, Nat.mod_lt _ (by decide)⟩ ∧
        ((taoDensity4Num j : ℝ) / 222399981598543) / taoDensity 3 ⟨j.val % 9, Nat.mod_lt _ (by decide)⟩ ≤
          (1535 / 1000 : ℝ)
    rw [taoDensity_three_exact]
    have h3pos : (0 : ℝ) < (taoDensity3Num ⟨j.val % 9, Nat.mod_lt _ (by decide)⟩ : ℝ) := by
      have : 0 < taoDensity3Num ⟨j.val % 9, Nat.mod_lt _ (by decide)⟩ := by
        revert j; decide
      exact_mod_cast this
    have hden_pos : (0 : ℝ) < (taoDensity3Num ⟨j.val % 9, Nat.mod_lt _ (by decide)⟩ : ℝ) / 9709 :=
      div_pos h3pos (by norm_num)
    have hloR : (358 * 222399981598543 : ℝ) * (taoDensity3Num ⟨j.val % 9, Nat.mod_lt _ (by decide)⟩ : ℝ) ≤
        (1000 * 9709 : ℝ) * (taoDensity4Num j : ℝ) := by exact_mod_cast hlo_c j
    have hhiR : (1000 * 9709 : ℝ) * (taoDensity4Num j : ℝ) ≤
        (1535 * 222399981598543 : ℝ) * (taoDensity3Num ⟨j.val % 9, Nat.mod_lt _ (by decide)⟩ : ℝ) := by
      exact_mod_cast hhi_c j
    constructor
    · rw [le_div_iff₀ hden_pos]; linarith
    · rw [div_le_iff₀ hden_pos]; linarith
  obtain ⟨h1, h2⟩ := taoNormDensityLam_harnack_nested (by norm_num : (1 : ℝ) < 2) (by decide : 2 ≤ 4)
    (fun j => (hbase j).1) (fun j => (hbase j).2) k hk i
  exact ⟨lt_of_lt_of_le (by norm_num) h1, lt_of_le_of_lt h2 (by norm_num)⟩

/-!
### 3-Line Fekete Supermultiplicativity & All-`k` Exponential Pointwise Lower Bounds
-/

/-- Lifting `taoNormStepLam` across arbitrary level gaps `m ≤ n`:
`K_λ (liftFun (m ≤ n) f) = liftFun (m + 1 ≤ n + 1) (K_λ f)`. -/
theorem taoNormStepLam_liftFun {lam : ℝ} (hlam : 1 < lam) {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n)
    (f : Fin (3 ^ (m - 2)) → ℝ) (i : Fin (3 ^ (n - 1))) :
    taoNormStepLam (le_trans hm hmn) lam (liftFun (by omega : m - 2 ≤ n - 2) f) i =
      liftFun (by omega : m - 1 ≤ n - 1) (taoNormStepLam hm lam f) i := by
  induction n, hmn using Nat.le_induction with
  | base =>
    have hl1 : liftFun (le_refl (m - 2)) f = f := by
      funext j; unfold liftFun; congr 1; exact Fin.ext (Nat.mod_eq_of_lt j.isLt)
    have hl2 : liftFun (le_refl (m - 1)) (taoNormStepLam hm lam f) i = taoNormStepLam hm lam f i := by
      unfold liftFun; congr 1; exact Fin.ext (Nat.mod_eq_of_lt i.isLt)
    rw [hl1, hl2]
  | succ k hmk ih =>
    have hcomm := congrFun (taoNormStepLam_lift3 hlam (le_trans hm hmk)
      (liftFun (by omega : m - 2 ≤ k - 2) f)) i
    have hlhs : (fun j : Fin (3 ^ (k + 1 - 2)) =>
        lift3 (liftFun (by omega : m - 2 ≤ k - 2) f)
          ⟨j.val, by have := j.isLt; rw [show k - 2 + 1 = k + 1 - 2 by omega]; exact this⟩) =
        liftFun (by omega : m - 2 ≤ k + 1 - 2) f := by
      funext j
      unfold lift3 liftFun
      congr 1; apply Fin.ext; dsimp only
      exact Nat.mod_mod_of_dvd j.val (Nat.pow_dvd_pow 3 (by omega))
    rw [hlhs] at hcomm
    rw [hcomm]
    unfold lift3
    rw [ih ⟨i.val % 3 ^ (k - 1), Nat.mod_lt _ (three_pow_pos_ws _)⟩]
    unfold liftFun
    congr 1; apply Fin.ext; dsimp only
    exact Nat.mod_mod_of_dvd i.val (Nat.pow_dvd_pow 3 (by omega))

/-- **3-Line Fekete Supermultiplicativity for `taoNormDensityLam`**:
if `c_a ≤ h̃_{a+1}` everywhere and `c_b ≤ h̃_{b+1}` everywhere (`c_a ≥ 0`), then
`c_a * c_b ≤ h̃_{a+b+1}` everywhere! -/
theorem taoNormDensityLam_fekete_mul {lam c_a c_b : ℝ} (hlam : 1 < lam) (hca_nn : 0 ≤ c_a)
    (a b : ℕ)
    (ha : ∀ i : Fin (3 ^ a), c_a ≤ taoNormDensityLam lam (a + 1) i)
    (hb : ∀ j : Fin (3 ^ b), c_b ≤ taoNormDensityLam lam (b + 1) j)
    (i : Fin (3 ^ (a + b))) :
    c_a * c_b ≤ taoNormDensityLam lam (a + b + 1) i := by
  have hlift : ∀ t : ℕ, ∀ j : Fin (3 ^ (a + t)),
      c_a * liftFun (by omega : t ≤ a + t) (taoNormDensityLam lam (t + 1)) j ≤
        taoNormDensityLam lam (a + t + 1) j := by
    intro t
    induction t with
    | zero =>
      intro j
      unfold liftFun
      have h1 : taoNormDensityLam lam 1 ⟨j.val % 3 ^ 0, Nat.mod_lt _ (three_pow_pos_ws 0)⟩ = 1 := by
        unfold taoNormDensityLam taoDensityLam; simp
      rw [h1, mul_one]
      exact ha j
    | succ s ih =>
      intro j
      have hstep_rhs := taoNormStepLam_taoNormDensityLam hlam (k := a + s + 2) (by omega)
      have hmono := taoNormStepLam_mono (k := a + s + 2) (by omega) hlam
        (f := fun r : Fin (3 ^ (a + s)) =>
          c_a * liftFun (by omega : s ≤ a + s) (taoNormDensityLam lam (s + 1)) r)
        (g := fun r : Fin (3 ^ (a + s)) => taoNormDensityLam lam (a + s + 1) r) ih j
      have hconst : taoNormStepLam (k := a + s + 2) (by omega) lam
          (fun r : Fin (3 ^ (a + s)) =>
            c_a * liftFun (by omega : s ≤ a + s) (taoNormDensityLam lam (s + 1)) r) j =
          c_a * taoNormStepLam (k := a + s + 2) (by omega) lam
            (liftFun (by omega : s ≤ a + s) (taoNormDensityLam lam (s + 1))) j :=
        taoNormStepLam_const_mul (k := a + s + 2) (by omega) lam c_a _ j
      have hstep_lhs : taoNormStepLam (k := a + s + 2) (by omega) lam
          (liftFun (by omega : s ≤ a + s) (taoNormDensityLam lam (s + 1))) j =
          liftFun (by omega : s + 1 ≤ a + (s + 1)) (taoNormDensityLam lam (s + 2)) j := by
        have h := taoNormStepLam_liftFun hlam (m := s + 2) (n := a + s + 2) (by omega) (by omega)
          (taoNormDensityLam lam (s + 1)) j
        have hstep_s : taoNormStepLam (k := s + 2) (by omega) lam (taoNormDensityLam lam (s + 1)) =
            taoNormDensityLam lam (s + 2) :=
          taoNormStepLam_taoNormDensityLam hlam (k := s + 2) (by omega)
        rw [hstep_s] at h
        exact h
      calc c_a * liftFun (by omega : s + 1 ≤ a + (s + 1)) (taoNormDensityLam lam (s + 1 + 1)) j
          = taoNormStepLam (k := a + s + 2) (by omega) lam
              (fun r : Fin (3 ^ (a + s)) =>
                c_a * liftFun (by omega : s ≤ a + s) (taoNormDensityLam lam (s + 1)) r) j := by
            rw [hconst, hstep_lhs]
        _ ≤ taoNormStepLam (k := a + s + 2) (by omega) lam
              (fun r : Fin (3 ^ (a + s)) => taoNormDensityLam lam (a + s + 1) r) j := hmono
        _ = taoNormDensityLam lam (a + (s + 1) + 1) j := congrFun hstep_rhs j
  calc c_a * c_b
      ≤ c_a * liftFun (by omega : b ≤ a + b) (taoNormDensityLam lam (b + 1)) i :=
        mul_le_mul_of_nonneg_left (hb _) hca_nn
    _ ≤ taoNormDensityLam lam (a + b + 1) i := hlift b i

/-- **Unconditional All-`k` Fekete Pointwise Lower Bound (`(2/7)^(k-1)`)** for `taoDensity`! -/
theorem taoDensity_pointwise_lower_two_sevenths {k : ℕ} (hk : 1 ≤ k) (i : Fin (3 ^ (k - 1))) :
    (2 / 7 : ℝ) ^ (k - 1) ≤ taoDensity k i := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have h2 : ∀ j : Fin 3, (2 / 7 : ℝ) ≤ taoNormDensityLam 2 2 j := by
    intro j
    rw [taoNormDensityLam_two_eq_taoDensity (by decide), taoDensity_two_exact j]
    fin_cases j <;> dsimp [taoDensity2Num] <;> norm_num
  have haux : ∀ n : ℕ, ∀ j : Fin (3 ^ n), (2 / 7 : ℝ) ^ n ≤ taoNormDensityLam 2 (n + 1) j := by
    intro n
    induction n with
    | zero =>
      intro j; rw [pow_zero]; unfold taoNormDensityLam taoDensityLam; simp
    | succ r ih =>
      intro j
      rw [pow_succ]
      exact taoNormDensityLam_fekete_mul (by norm_num : (1 : ℝ) < 2) (by positivity) r 1 ih h2 j
  have h := haux m i
  rw [taoNormDensityLam_two_eq_taoDensity (by omega)] at h
  exact h

/-- Exact level-`3` minimum `min taoDensity 3 = 1598 / 9709`. -/
theorem taoDensity_three_ge (i : Fin 9) : (1598 / 9709 : ℝ) ≤ taoDensity 3 i := by
  rw [taoDensity_three_exact i]
  have hnat : 1598 ≤ taoDensity3Num i := by revert i; decide
  have hR : (1598 : ℝ) ≤ (taoDensity3Num i : ℝ) := by exact_mod_cast hnat
  linarith

/-- Exact level-`4` minimum `min taoDensity 4 = 32229341141792 / 222399981598543`. -/
theorem taoDensity_four_ge (i : Fin 27) :
    (32229341141792 / 222399981598543 : ℝ) ≤ taoDensity 4 i := by
  rw [taoDensity_four_exact i]
  have hnat : 32229341141792 ≤ taoDensity4Num i := by revert i; decide
  have hR : (32229341141792 : ℝ) ≤ (taoDensity4Num i : ℝ) := by exact_mod_cast hnat
  linarith

/-- **Unconditional All-`k` Improved Fekete Pointwise Lower Bound (`(1598/9709)^((k-1)/2)`)**:
holds for ALL `k ≥ 3` (using exact `min h_3 = 1598/9709` and `min h_4 ≥ (1598/9709)^(3/2)`)! -/
theorem taoDensity_pointwise_lower_level3 {k : ℕ} (hk : 3 ≤ k) (i : Fin (3 ^ (k - 1))) :
    (1598 / 9709 : ℝ) ^ (((k - 1 : ℕ) : ℝ) / 2) ≤ taoDensity k i := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  set c2 : ℝ := 1598 / 9709
  have hc2_pos : 0 < c2 := by dsimp only [c2]; norm_num
  have hbase2 : ∀ j : Fin (3 ^ 2), c2 ≤ taoNormDensityLam 2 3 j := fun j => by
    rw [taoNormDensityLam_two_eq_taoDensity (by decide)]; exact taoDensity_three_ge j
  have hbase3 : ∀ j : Fin (3 ^ 3), c2 ^ ((3 : ℝ) / 2) ≤ taoNormDensityLam 2 4 j := by
    intro j
    rw [taoNormDensityLam_two_eq_taoDensity (by decide)]
    have h4 := taoDensity_four_ge j
    have hsq : c2 ^ 3 ≤ (32229341141792 / 222399981598543 : ℝ) ^ 2 := by
      dsimp only [c2]; norm_num
    have hrpow : c2 ^ ((3 : ℝ) / 2) ≤ (32229341141792 / 222399981598543 : ℝ) := by
      have h1 : (c2 ^ ((3 : ℝ) / 2)) ^ 2 = c2 ^ 3 := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hc2_pos.le]
        norm_num
      nlinarith [sq_nonneg ((32229341141792 / 222399981598543 : ℝ) - c2 ^ ((3 : ℝ) / 2)),
        Real.rpow_nonneg hc2_pos.le ((3 : ℝ) / 2)]
    exact le_trans hrpow h4
  have haux : ∀ n : ℕ, 2 ≤ n → ∀ j : Fin (3 ^ n),
      c2 ^ ((n : ℝ) / 2) ≤ taoNormDensityLam 2 (n + 1) j := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn j
      by_cases hn2 : n = 2
      · subst hn2
        have : c2 ^ ((2 : ℝ) / 2) = c2 := by norm_num
        rw [Nat.cast_ofNat, this]
        exact hbase2 j
      · by_cases hn3 : n = 3
        · subst hn3
          exact hbase3 j
        · obtain ⟨u, rfl⟩ : ∃ u, n = u + 2 := ⟨n - 2, by omega⟩
          have hprev := ih u (by omega) (by omega)
          have hpow_eq : c2 ^ (((u + 2 : ℕ) : ℝ) / 2) = c2 ^ ((u : ℝ) / 2) * c2 := by
            have heq : ((u + 2 : ℕ) : ℝ) / 2 = (u : ℝ) / 2 + 1 := by push_cast; ring
            rw [heq, Real.rpow_add hc2_pos, Real.rpow_one]
          rw [hpow_eq]
          exact taoNormDensityLam_fekete_mul (by norm_num : (1 : ℝ) < 2)
            (Real.rpow_nonneg hc2_pos.le _) u 2 hprev hbase2 j
  have h := haux m (by omega) i
  rw [taoNormDensityLam_two_eq_taoDensity (by omega)] at h
  exact h

end MartingaleHarnackFekete

/-!
## §2. Exact `3`-Adic Frequency-Shell Shift & 1-Step `B^{-s}_{1,1}(ℤ_3)` / `H^{-s}(ℤ_3)` Contractions
-/

section FrequencyShellAndContractions

/-- Normalized `L_λ` weights `u₄`, `u₁`, `u₃` satisfying `u₄ + (u₁ + u₃) / 3 = 1`. -/
noncomputable def klU4 (lam : ℝ) : ℝ := lam ^ (-2 : ℝ) / klHaarFactor lam
noncomputable def klU1 (lam : ℝ) : ℝ := lam ^ (klAlpha - 2) / klHaarFactor lam
noncomputable def klU3 (lam : ℝ) : ℝ := lam ^ (klAlpha - 1) / klHaarFactor lam

theorem klU4_pos {lam : ℝ} (hlam : 0 < lam) : 0 < klU4 lam :=
  div_pos (Real.rpow_pos_of_pos hlam _) (klHaarFactor_pos hlam)

theorem klU1_pos {lam : ℝ} (hlam : 0 < lam) : 0 < klU1 lam :=
  div_pos (Real.rpow_pos_of_pos hlam _) (klHaarFactor_pos hlam)

theorem klU3_pos {lam : ℝ} (hlam : 0 < lam) : 0 < klU3 lam :=
  div_pos (Real.rpow_pos_of_pos hlam _) (klHaarFactor_pos hlam)

theorem klU4_add_branch_eq_one {lam : ℝ} (hlam : 0 < lam) :
    klU4 lam + (klU1 lam + klU3 lam) / 3 = 1 := by
  have hg : klHaarFactor lam ≠ 0 := (klHaarFactor_pos hlam).ne'
  unfold klU4 klU1 klU3
  have hdef : klHaarFactor lam =
      lam ^ (-2 : ℝ) + (1 / 3 : ℝ) * lam ^ (klAlpha - 2) + (1 / 3 : ℝ) * lam ^ (klAlpha - 1) := rfl
  field_simp [hg]
  linarith [hdef]

theorem klU4_lt_one {lam : ℝ} (hlam : 0 < lam) : klU4 lam < 1 := by
  have h1 := klU1_pos hlam
  have h3 := klU3_pos hlam
  linarith [klU4_add_branch_eq_one hlam]

theorem klU4_two : klU4 2 = 1 / 4 := by
  unfold klU4
  rw [klHaarFactor_two, div_one, two_rpow_neg_two]

theorem klU1_two : klU1 2 = 3 / 4 := by
  unfold klU1
  rw [klHaarFactor_two, div_one, two_rpow_klAlpha_sub_two]

theorem klU3_two : klU3 2 = 3 / 2 := by
  unfold klU3
  rw [klHaarFactor_two, div_one, two_rpow_klAlpha_sub_one]

/-- Exact `klNormStep` decomposition into `u₄ * klNormU0 + klNormBranch`. -/
theorem klNormStep_eq_add (lam : ℝ) {n : ℕ} (f : Fin (3 ^ n) → ℝ) (i : Fin (3 ^ (n + 1))) :
    klNormStep lam f i = klU4 lam * klNormU0 f i + klNormBranch lam f i := by
  unfold klNormStep klLinearStep klU4 klNormU0 klNormBranch
  split_ifs <;> ring

/-- Exact `3`-adic martingale difference `Δ_{r + 1} f = P_{r + 1} f - lift3 (P_r f)`
on `Fin (3 ^ (r + 1))` for `r + 1 ≤ n`. -/
noncomputable def shellDiff {n : ℕ} (r : ℕ) (hr : r + 1 ≤ n) (f : Fin (3 ^ n) → ℝ)
    (i : Fin (3 ^ (r + 1))) : ℝ :=
  projMod3 hr f i - lift3 (projMod3 (Nat.le_of_succ_le hr) f) i

/-- `L¹` norm of frequency shell `r + 1`: `E[|Δ_{r + 1} f|]`. -/
noncomputable def shellL1 {n : ℕ} (r : ℕ) (hr : r + 1 ≤ n) (f : Fin (3 ^ n) → ℝ) : ℝ :=
  haarMean (fun i => |shellDiff r hr f i|)

/-- `L²` energy of frequency shell `r + 1`: `E[(Δ_{r + 1} f)²]`. -/
noncomputable def shellEnergy {n : ℕ} (r : ℕ) (hr : r + 1 ≤ n) (f : Fin (3 ^ n) → ℝ) : ℝ :=
  haarMean (fun i => (shellDiff r hr f i) ^ 2)

/-- Negative-order `3`-adic Besov seminorm `‖f‖_{B^{-s}_{1,1}} = ∑_{r=1}^n 3^{-s r} ‖Δ_r f‖_{L¹}`
(a true norm on `1^⊥`). -/
noncomputable def besovNegNorm (s : ℝ) {n : ℕ} (f : Fin (3 ^ n) → ℝ) : ℝ :=
  ∑ r : Fin n, (3 : ℝ) ^ (-s * ((r.val + 1 : ℕ) : ℝ)) * shellL1 r.val (Nat.succ_le_of_lt r.isLt) f

/-- `3`-adic Sobolev squared seminorm `‖f‖_{H^s}² = ∑_{r=1}^n 3^{2 s r} E_r(f)`
(for negative order `H^{-s}`, pass `-s`). -/
noncomputable def sobolevNormSq (s : ℝ) {n : ℕ} (f : Fin (3 ^ n) → ℝ) : ℝ :=
  ∑ r : Fin n, (3 : ℝ) ^ (2 * s * ((r.val + 1 : ℕ) : ℝ)) *
    shellEnergy r.val (Nat.succ_le_of_lt r.isLt) f

/-- `3`-adic Sobolev seminorm `‖f‖_{H^s} = √(sobolevNormSq s f)`. -/
noncomputable def sobolevNorm (s : ℝ) {n : ℕ} (f : Fin (3 ^ n) → ℝ) : ℝ :=
  Real.sqrt (sobolevNormSq s f)

/-!
### Elementary `projMod3` & `shellDiff` Algebra
-/

theorem projMod3_add {m n : ℕ} (hmn : m ≤ n) (f g : Fin (3 ^ n) → ℝ) (r : Fin (3 ^ m)) :
    projMod3 hmn (fun i => f i + g i) r = projMod3 hmn f r + projMod3 hmn g r := by
  unfold projMod3
  rw [Finset.sum_add_distrib, mul_add]

theorem projMod3_sub {m n : ℕ} (hmn : m ≤ n) (f g : Fin (3 ^ n) → ℝ) (r : Fin (3 ^ m)) :
    projMod3 hmn (fun i => f i - g i) r = projMod3 hmn f r - projMod3 hmn g r := by
  unfold projMod3
  rw [Finset.sum_sub_distrib, mul_sub]

theorem projMod3_const_mul {m n : ℕ} (hmn : m ≤ n) (c : ℝ) (f : Fin (3 ^ n) → ℝ) (r : Fin (3 ^ m)) :
    projMod3 hmn (fun i => c * f i) r = c * projMod3 hmn f r := by
  unfold projMod3
  rw [← Finset.mul_sum]; ring

theorem projMod3_zero_eq_haarMean {n : ℕ} (f : Fin (3 ^ n) → ℝ) (r : Fin (3 ^ 0)) :
    projMod3 (Nat.zero_le n) f r = haarMean f := by
  unfold projMod3 haarMean
  have hr0 : r.val = 0 := by have := r.isLt; simp at this; omega
  simp only [Nat.sub_zero, pow_zero, mul_one, hr0, zero_add]

theorem projMod3_self {n : ℕ} (f : Fin (3 ^ n) → ℝ) (r : Fin (3 ^ n)) :
    projMod3 (le_refl n) f r = f r := by
  unfold projMod3
  have h0 : n - n = 0 := Nat.sub_self n
  have hpow : (3 : ℝ) ^ (n - n) = 1 := by rw [h0, pow_zero]
  rw [hpow, div_one, one_mul]
  let e : Fin 1 ≃ Fin (3 ^ (n - n)) := finCongr (by rw [h0, pow_zero])
  rw [← Fintype.sum_equiv e _ _ (fun _ => rfl), Fin.sum_univ_one]
  congr 1; apply Fin.ext; dsimp only [e]; simp

theorem projMod3_lift3 {m n : ℕ} (hmn : m ≤ n) (f : Fin (3 ^ n) → ℝ) (r : Fin (3 ^ m)) :
    projMod3 (Nat.le_succ_of_le hmn) (lift3 f) r = projMod3 hmn f r := by
  unfold projMod3 lift3
  have hsub : n + 1 - m = (n - m) + 1 := by omega
  have hpow_split : 3 ^ (n + 1 - m) = 3 * 3 ^ (n - m) := by rw [hsub, pow_succ']
  have hpow_nm : 3 ^ (n - m) * 3 ^ m = 3 ^ n := by rw [← pow_add]; congr 1; omega
  let e : Fin (3 ^ (n - m)) × Fin 3 ≃ Fin (3 ^ (n + 1 - m)) :=
    { toFun := fun p => ⟨p.1.val + p.2.val * 3 ^ (n - m), by
        have h1 := p.1.isLt; have h2 := p.2.isLt; nlinarith [hpow_split]⟩
      invFun := fun s => (⟨s.val % 3 ^ (n - m), Nat.mod_lt _ (three_pow_pos_ws _)⟩,
        ⟨s.val / 3 ^ (n - m), (Nat.div_lt_iff_lt_mul (three_pow_pos_ws _)).mpr (by
          have := s.isLt; nlinarith [hpow_split])⟩)
      left_inv := fun ⟨a, b⟩ => by
        ext <;> dsimp only
        · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt a.isLt]
        · rw [Nat.add_mul_div_right _ _ (three_pow_pos_ws _), Nat.div_eq_of_lt a.isLt, zero_add]
      right_inv := fun s => by
        ext; dsimp only; have := Nat.div_add_mod s.val (3 ^ (n - m)); linarith }
  rw [← Fintype.sum_equiv e _ _ (fun _ => rfl), Fintype.sum_prod_type]
  have hterm : ∀ (a : Fin (3 ^ (n - m))) (b : Fin 3),
      f ⟨(r.val + (e (a, b)).val * 3 ^ m) % 3 ^ n, Nat.mod_lt _ (three_pow_pos_ws _)⟩ =
      f ⟨r.val + a.val * 3 ^ m, by have := a.isLt; have := r.isLt; nlinarith [hpow_nm]⟩ := by
    intro a b
    congr 1; apply Fin.ext
    change (r.val + (a.val + b.val * 3 ^ (n - m)) * 3 ^ m) % 3 ^ n = r.val + a.val * 3 ^ m
    have harg : r.val + (a.val + b.val * 3 ^ (n - m)) * 3 ^ m =
        (r.val + a.val * 3 ^ m) + b.val * 3 ^ n := by nlinarith [hpow_nm]
    rw [harg, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt]
    have := a.isLt; have := r.isLt; nlinarith [hpow_nm]
  simp_rw [hterm]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  rw [← Finset.mul_sum]
  have hpowR : (3 : ℝ) ^ (n + 1 - m) = 3 * (3 : ℝ) ^ (n - m) := by
    rw [hsub, pow_succ']
  rw [hpowR]
  have hne : (3 : ℝ) ^ (n - m) ≠ 0 := by positivity
  field_simp [hne]

theorem shellDiff_add {n : ℕ} (r : ℕ) (hr : r + 1 ≤ n) (f g : Fin (3 ^ n) → ℝ)
    (i : Fin (3 ^ (r + 1))) :
    shellDiff r hr (fun x => f x + g x) i = shellDiff r hr f i + shellDiff r hr g i := by
  unfold shellDiff lift3
  rw [projMod3_add, projMod3_add]
  ring

theorem shellDiff_const_mul {n : ℕ} (r : ℕ) (hr : r + 1 ≤ n) (c : ℝ) (f : Fin (3 ^ n) → ℝ)
    (i : Fin (3 ^ (r + 1))) :
    shellDiff r hr (fun x => c * f x) i = c * shellDiff r hr f i := by
  unfold shellDiff lift3
  rw [projMod3_const_mul, projMod3_const_mul]
  ring

theorem shellDiff_top_lift3_eq_zero {n : ℕ} (f : Fin (3 ^ n) → ℝ) (i : Fin (3 ^ (n + 1))) :
    shellDiff n (le_refl (n + 1)) (lift3 f) i = 0 := by
  unfold shellDiff
  rw [projMod3_self, show projMod3 (Nat.le_of_succ_le (le_refl (n + 1))) (lift3 f) = f by
    funext r; rw [projMod3_lift3 (le_refl n) f r, projMod3_self]]
  ring

/-- Exact martingale telescoping: `P_m f = haarMean f + ∑_{j < m} lift (Δ_{j+1} f)`. -/
theorem projMod3_eq_haarMean_add_sum_shellDiff {m n : ℕ} (hmn : m ≤ n) (f : Fin (3 ^ n) → ℝ)
    (r : Fin (3 ^ m)) :
    projMod3 hmn f r = haarMean f +
      ∑ j : Fin m, liftFun (Nat.succ_le_of_lt j.isLt)
        (shellDiff j.val (le_trans (Nat.succ_le_of_lt j.isLt) hmn) f) r := by
  induction m with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    exact projMod3_zero_eq_haarMean f r
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    have hlast : liftFun (le_refl (k + 1)) (shellDiff k hmn f) r = shellDiff k hmn f r := by
      unfold liftFun; congr 1; exact Fin.ext (Nat.mod_eq_of_lt r.isLt)
    have hprev := ih (Nat.le_of_succ_le hmn) ⟨r.val % 3 ^ k, Nat.mod_lt _ (three_pow_pos_ws k)⟩
    have hsum_eq : ∑ j : Fin k, liftFun (Nat.succ_le_of_lt j.castSucc.isLt)
        (shellDiff j.castSucc.val (le_trans (Nat.succ_le_of_lt j.castSucc.isLt) hmn) f) r =
        ∑ j : Fin k, liftFun (Nat.succ_le_of_lt j.isLt)
          (shellDiff j.val (le_trans (Nat.succ_le_of_lt j.isLt) (Nat.le_of_succ_le hmn)) f)
          ⟨r.val % 3 ^ k, Nat.mod_lt _ (three_pow_pos_ws k)⟩ := by
      apply Finset.sum_congr rfl; intro j _
      unfold liftFun
      congr 1; apply Fin.ext; dsimp only
      exact (Nat.mod_mod_of_dvd r.val (Nat.pow_dvd_pow 3 (Nat.succ_le_of_lt j.isLt))).symm
    change projMod3 hmn f r = haarMean f +
      ((∑ j : Fin k, liftFun (Nat.succ_le_of_lt j.castSucc.isLt)
        (shellDiff j.castSucc.val (le_trans (Nat.succ_le_of_lt j.castSucc.isLt) hmn) f) r) +
        liftFun (le_refl (k + 1)) (shellDiff k hmn f) r)
    rw [hsum_eq, hlast]
    have hsd : shellDiff k hmn f r =
        projMod3 hmn f r - projMod3 (Nat.le_of_succ_le hmn) f ⟨r.val % 3 ^ k, Nat.mod_lt _ (three_pow_pos_ws k)⟩ := rfl
    rw [hsd]
    linarith [hprev]

/-!
### Exact Commutation of `projMod3` & `shellDiff` with `klNormU0` and `klNormBranch`
-/

/-- Affine shift bijection `i ↦ (4 * i + 2) % 3 ^ m` on `Fin (3 ^ m)`. -/
noncomputable def shift4Equiv (m : ℕ) : Fin (3 ^ m) ≃ Fin (3 ^ m) :=
  taoNext4Equiv (k := m + 1) (by omega)

theorem shift4Equiv_val (m : ℕ) (i : Fin (3 ^ m)) :
    (shift4Equiv m i).val = (4 * i.val + 2) % 3 ^ m := rfl

/-- Helper: `s ↦ (a + c * s) % 3^d` is a bijection on `Fin (3 ^ d)` when `Nat.Coprime c 3`. -/
private lemma affine_mul_bijective_three_pow (d a c : ℕ) (hc : Nat.Coprime c 3) :
    Function.Bijective (fun s : Fin (3 ^ d) =>
      (⟨(a + c * s.val) % 3 ^ d, Nat.mod_lt _ (three_pow_pos_ws d)⟩ : Fin (3 ^ d))) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, rfl⟩
  intro s₁ s₂ heq
  have hmod : (a + c * s₁.val) % 3 ^ d = (a + c * s₂.val) % 3 ^ d := congrArg Fin.val heq
  have hcop : Nat.Coprime c (3 ^ d) := hc.pow_right d
  have hz : ((a + c * s₁.val : ℕ) : ZMod (3 ^ d)) = ((a + c * s₂.val : ℕ) : ZMod (3 ^ d)) := by
    rw [ZMod.natCast_eq_natCast_iff]
    exact hmod
  push_cast at hz
  have hz' : (c : ZMod (3 ^ d)) * (s₁.val : ZMod (3 ^ d)) =
      (c : ZMod (3 ^ d)) * (s₂.val : ZMod (3 ^ d)) := add_left_cancel hz
  have hunit : IsUnit (c : ZMod (3 ^ d)) := (ZMod.isUnit_iff_coprime c (3 ^ d)).mpr hcop
  have hs : (s₁.val : ZMod (3 ^ d)) = (s₂.val : ZMod (3 ^ d)) := hunit.mul_left_cancel hz'
  have hval := congrArg ZMod.val hs
  have : NeZero (3 ^ d) := ⟨(three_pow_pos_ws d).ne'⟩
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt s₁.isLt, Nat.mod_eq_of_lt s₂.isLt] at hval
  exact Fin.ext hval

/-- Exact projection of `klNormU0 f` to any level `m ≤ n`:
`P_m (U₀ f)(r) = (P_m f)((4 * r + 2) % 3 ^ m)`. -/
theorem projMod3_klNormU0 {m n : ℕ} (hmn : m ≤ n) (f : Fin (3 ^ n) → ℝ) (r : Fin (3 ^ m)) :
    projMod3 (Nat.le_succ_of_le hmn) (klNormU0 f) r =
      projMod3 hmn f (shift4Equiv m r) := by
  have hlift : klNormU0 f = lift3 (fun j : Fin (3 ^ n) => f (shift4Equiv n j)) := by
    funext i
    unfold klNormU0 lift3
    congr 1; apply Fin.ext
    rw [shift4Equiv_val]
    change (4 * i.val + 2) % 3 ^ n = (4 * (i.val % 3 ^ n) + 2) % 3 ^ n
    rw [Nat.add_mod, Nat.mul_mod, Nat.add_mod (4 * (i.val % 3 ^ n)), Nat.mul_mod 4, Nat.mod_mod]
  rw [hlift, projMod3_lift3 hmn]
  unfold projMod3
  congr 1
  set d := n - m
  have hpow : 3 ^ d * 3 ^ m = 3 ^ n := by rw [← pow_add]; congr 1; omega
  have hPm : 0 < 3 ^ m := three_pow_pos_ws m
  have hPd : 0 < 3 ^ d := three_pow_pos_ws d
  let a := (4 * r.val + 2) / 3 ^ m
  let e : Fin (3 ^ d) ≃ Fin (3 ^ d) :=
    Equiv.ofBijective
      (fun s => ⟨(a + 4 * s.val) % 3 ^ d, Nat.mod_lt _ hPd⟩)
      (affine_mul_bijective_three_pow d a 4 (by decide))
  refine Fintype.sum_equiv e _ _ fun s => ?_
  dsimp only
  congr 1; apply Fin.ext
  change (4 * (r.val + s.val * 3 ^ m) + 2) % 3 ^ n =
      (4 * r.val + 2) % 3 ^ m + ((a + 4 * s.val) % 3 ^ d) * 3 ^ m
  dsimp only [a]
  have hdiv_r := Nat.div_add_mod (4 * r.val + 2) (3 ^ m)
  have hdiv_s := Nat.div_add_mod ((4 * r.val + 2) / 3 ^ m + 4 * s.val) (3 ^ d)
  have harg : 4 * (r.val + s.val * 3 ^ m) + 2 =
      ((4 * r.val + 2) % 3 ^ m + (((4 * r.val + 2) / 3 ^ m + 4 * s.val) % 3 ^ d) * 3 ^ m) +
      3 ^ n * (((4 * r.val + 2) / 3 ^ m + 4 * s.val) / 3 ^ d) := by
    rw [← hpow]; nlinarith [hdiv_r, hdiv_s]
  rw [harg, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt]
  have h1 : (4 * r.val + 2) % 3 ^ m < 3 ^ m := Nat.mod_lt _ hPm
  have h2 : ((4 * r.val + 2) / 3 ^ m + 4 * s.val) % 3 ^ d < 3 ^ d := Nat.mod_lt _ hPd
  nlinarith [hpow]

/-- `shellDiff` on `klNormU0 f`: preserves every shell `r < n` via `shift4Equiv` and kills top shell `n`. -/
theorem shellDiff_klNormU0_lt {n : ℕ} (r : ℕ) (hr : r + 1 ≤ n) (f : Fin (3 ^ n) → ℝ)
    (i : Fin (3 ^ (r + 1))) :
    shellDiff r (Nat.le_succ_of_le hr) (klNormU0 f) i = shellDiff r hr f (shift4Equiv (r + 1) i) := by
  unfold shellDiff lift3
  rw [projMod3_klNormU0 hr, projMod3_klNormU0 (Nat.le_of_succ_le hr)]
  congr 2
  apply Fin.ext
  change (4 * (i.val % 3 ^ r) + 2) % 3 ^ r = ((4 * i.val + 2) % 3 ^ (r + 1)) % 3 ^ r
  have hdvd : 3 ^ r ∣ 3 ^ (r + 1) := Nat.pow_dvd_pow 3 (Nat.le_succ r)
  rw [Nat.mod_mod_of_dvd _ hdvd, Nat.add_mod, Nat.mul_mod,
    Nat.add_mod (4 * i.val), Nat.mul_mod 4, Nat.mod_mod]

theorem shellDiff_klNormU0_top {n : ℕ} (f : Fin (3 ^ n) → ℝ) (i : Fin (3 ^ (n + 1))) :
    shellDiff n (le_refl (n + 1)) (klNormU0 f) i = 0 := by
  have hlift : klNormU0 f = lift3 (fun j : Fin (3 ^ n) => f (shift4Equiv n j)) := by
    funext j
    unfold klNormU0 lift3
    congr 1; apply Fin.ext
    rw [shift4Equiv_val]
    change (4 * j.val + 2) % 3 ^ n = (4 * (j.val % 3 ^ n) + 2) % 3 ^ n
    rw [Nat.add_mod, Nat.mul_mod, Nat.add_mod (4 * (j.val % 3 ^ n)), Nat.mul_mod 4, Nat.mod_mod]
  rw [hlift]
  exact shellDiff_top_lift3_eq_zero _ i

theorem shellL1_klNormU0_lt {n : ℕ} (r : ℕ) (hr : r + 1 ≤ n) (f : Fin (3 ^ n) → ℝ) :
    shellL1 r (Nat.le_succ_of_le hr) (klNormU0 f) = shellL1 r hr f := by
  unfold shellL1 haarMean
  congr 1
  simp_rw [shellDiff_klNormU0_lt r hr f]
  exact Fintype.sum_equiv (shift4Equiv (r + 1)) _ _ (fun _ => rfl)

theorem shellEnergy_klNormU0_lt {n : ℕ} (r : ℕ) (hr : r + 1 ≤ n) (f : Fin (3 ^ n) → ℝ) :
    shellEnergy r (Nat.le_succ_of_le hr) (klNormU0 f) = shellEnergy r hr f := by
  unfold shellEnergy haarMean
  congr 1
  simp_rw [shellDiff_klNormU0_lt r hr f]
  exact Fintype.sum_equiv (shift4Equiv (r + 1)) _ _ (fun _ => rfl)

/-- Exact `lift3`-commutation of `klNormBranch`. -/
theorem klNormBranch_lift3 (lam : ℝ) {n : ℕ} (f : Fin (3 ^ n) → ℝ) :
    klNormBranch lam (lift3 f) = lift3 (klNormBranch lam f) := by
  funext i
  unfold klNormBranch lift3
  have h3dvd : 3 ∣ 3 ^ (n + 1) := by rw [pow_succ']; exact dvd_mul_right 3 _
  have hmod3 : (i.val % 3 ^ (n + 1)) % 3 = i.val % 3 := Nat.mod_mod_of_dvd _ h3dvd
  have hdiv3 : (i.val % 3 ^ (n + 1)) / 3 = (i.val / 3) % 3 ^ n := div_three_mod_pow n i.val
  have hdvd : 3 ^ n ∣ 3 ^ (n + 1) := Nat.pow_dvd_pow 3 (Nat.le_succ n)
  have hf1 : (⟨((4 * (i.val / 3)) % 3 ^ (n + 1)) % 3 ^ n, Nat.mod_lt _ (three_pow_pos_ws n)⟩ : Fin (3 ^ n)) =
      ⟨(4 * ((i.val % 3 ^ (n + 1)) / 3)) % 3 ^ n, Nat.mod_lt _ (three_pow_pos_ws n)⟩ := by
    apply Fin.ext; dsimp only
    rw [Nat.mod_mod_of_dvd _ hdvd, hdiv3, Nat.mul_mod, Nat.mul_mod 4 ((i.val / 3) % 3 ^ n), Nat.mod_mod]
  have hf3 : (⟨((2 * (i.val / 3) + 1) % 3 ^ (n + 1)) % 3 ^ n, Nat.mod_lt _ (three_pow_pos_ws n)⟩ : Fin (3 ^ n)) =
      ⟨(2 * ((i.val % 3 ^ (n + 1)) / 3) + 1) % 3 ^ n, Nat.mod_lt _ (three_pow_pos_ws n)⟩ := by
    apply Fin.ext; dsimp only
    rw [Nat.mod_mod_of_dvd _ hdvd, hdiv3, Nat.add_mod, Nat.mul_mod,
      Nat.add_mod (2 * ((i.val / 3) % 3 ^ n)), Nat.mul_mod 2, Nat.mod_mod]
  simp only [hmod3, hf1, hf3]

theorem klNormBranch_add (lam : ℝ) {n : ℕ} (f g : Fin (3 ^ n) → ℝ) (i : Fin (3 ^ (n + 1))) :
    klNormBranch lam (fun j => f j + g j) i = klNormBranch lam f i + klNormBranch lam g i := by
  unfold klNormBranch; split_ifs <;> ring

theorem klNormBranch_sub (lam : ℝ) {n : ℕ} (f g : Fin (3 ^ n) → ℝ) (i : Fin (3 ^ (n + 1))) :
    klNormBranch lam (fun j => f j - g j) i = klNormBranch lam f i - klNormBranch lam g i := by
  unfold klNormBranch; split_ifs <;> ring

/-- Exact `projMod3` shift on `klNormBranch`: for every `0 ≤ r ≤ n`,
`P_{r + 1} (B_λ f) = B_λ (P_r f)`! -/
theorem projMod3_succ_klNormBranch (lam : ℝ) {r n : ℕ} (hrn : r ≤ n) (f : Fin (3 ^ n) → ℝ)
    (i : Fin (3 ^ (r + 1))) :
    projMod3 (Nat.add_le_add_right hrn 1) (klNormBranch lam f) i =
      klNormBranch lam (projMod3 hrn f) i := by
  obtain ⟨d, rfl⟩ : ∃ d, n = r + d := ⟨n - r, by omega⟩
  unfold projMod3 klNormBranch
  have hsub1 : r + d + 1 - (r + 1) = d := by omega
  have hsub2 : r + d - r = d := by omega
  have hPd : 0 < 3 ^ d := three_pow_pos_ws d
  have hPr : 0 < 3 ^ r := three_pow_pos_ws r
  have hpow_rn : 3 ^ d * 3 ^ r = 3 ^ (r + d) := by rw [← pow_add]; congr 1; omega
  have hpow_r1 : 3 ^ (r + 1) = 3 * 3 ^ r := pow_succ' 3 r
  have hmod3 : ∀ s : ℕ, (i.val + s * 3 ^ (r + 1)) % 3 = i.val % 3 := by
    intro s
    have hmul : s * 3 ^ (r + 1) = 3 * (s * 3 ^ r) := by nlinarith [hpow_r1]
    rw [hmul, Nat.add_mul_mod_self_left]
  have hdiv3 : ∀ s : ℕ, (i.val + s * 3 ^ (r + 1)) / 3 = i.val / 3 + s * 3 ^ r := by
    intro s
    have hmul : s * 3 ^ (r + 1) = (s * 3 ^ r) * 3 := by nlinarith [hpow_r1]
    rw [hmul, Nat.add_mul_div_right _ _ (by decide : 0 < 3)]
  have hcases : i.val % 3 = 0 ∨ i.val % 3 = 1 ∨ i.val % 3 = 2 := by omega
  rcases hcases with h0 | h1 | h2
  · simp only [hmod3, h0, ↓reduceIte, show ¬ ((0 : ℕ) = 2) by decide, add_zero]
    rw [← Finset.mul_sum, mul_left_comm]
    congr 1
    rw [show (1 / (3 : ℝ) ^ (r + d + 1 - (r + 1))) = 1 / (3 : ℝ) ^ (r + d - r) by rw [hsub1, hsub2]]
    congr 1
    let a := (4 * (i.val / 3)) / 3 ^ r
    let e0 : Fin (3 ^ (r + d + 1 - (r + 1))) ≃ Fin (3 ^ d) := finCongr (by rw [hsub1])
    let e2 : Fin (3 ^ d) ≃ Fin (3 ^ (r + d - r)) := finCongr (by rw [hsub2])
    let e1 : Fin (3 ^ d) ≃ Fin (3 ^ d) :=
      Equiv.ofBijective
        (fun s => ⟨(a + 4 * s.val) % 3 ^ d, Nat.mod_lt _ hPd⟩)
        (affine_mul_bijective_three_pow d a 4 (by decide))
    refine Fintype.sum_equiv ((e0.trans e1).trans e2) _ _ fun s => ?_
    congr 1; apply Fin.ext
    change (4 * ((i.val + s.val * 3 ^ (r + 1)) / 3)) % 3 ^ (r + d) =
        (4 * (i.val / 3)) % 3 ^ r + ((a + 4 * s.val) % 3 ^ d) * 3 ^ r
    dsimp only [a]
    rw [hdiv3 s.val]
    have hdiv_r := Nat.div_add_mod (4 * (i.val / 3)) (3 ^ r)
    have hdiv_s := Nat.div_add_mod ((4 * (i.val / 3)) / 3 ^ r + 4 * s.val) (3 ^ d)
    have harg : 4 * (i.val / 3 + s.val * 3 ^ r) =
        ((4 * (i.val / 3)) % 3 ^ r + (((4 * (i.val / 3)) / 3 ^ r + 4 * s.val) % 3 ^ d) * 3 ^ r) +
        3 ^ (r + d) * (((4 * (i.val / 3)) / 3 ^ r + 4 * s.val) / 3 ^ d) := by
      rw [← hpow_rn]; nlinarith [hdiv_r, hdiv_s]
    rw [harg, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt]
    have hlt1 : (4 * (i.val / 3)) % 3 ^ r < 3 ^ r := Nat.mod_lt _ hPr
    have hlt2 : ((4 * (i.val / 3)) / 3 ^ r + 4 * s.val) % 3 ^ d < 3 ^ d := Nat.mod_lt _ hPd
    nlinarith [hpow_rn]
  · simp only [hmod3, h1, show ¬ ((1 : ℕ) = 0) by decide, show ¬ ((1 : ℕ) = 2) by decide,
      ↓reduceIte, add_zero, Finset.sum_const_zero, mul_zero]
  · simp only [hmod3, h2, show ¬ ((2 : ℕ) = 0) by decide, ↓reduceIte, zero_add]
    rw [← Finset.mul_sum, mul_left_comm]
    congr 1
    rw [show (1 / (3 : ℝ) ^ (r + d + 1 - (r + 1))) = 1 / (3 : ℝ) ^ (r + d - r) by rw [hsub1, hsub2]]
    congr 1
    let a := (2 * (i.val / 3) + 1) / 3 ^ r
    let e0 : Fin (3 ^ (r + d + 1 - (r + 1))) ≃ Fin (3 ^ d) := finCongr (by rw [hsub1])
    let e2 : Fin (3 ^ d) ≃ Fin (3 ^ (r + d - r)) := finCongr (by rw [hsub2])
    let e1 : Fin (3 ^ d) ≃ Fin (3 ^ d) :=
      Equiv.ofBijective
        (fun s => ⟨(a + 2 * s.val) % 3 ^ d, Nat.mod_lt _ hPd⟩)
        (affine_mul_bijective_three_pow d a 2 (by decide))
    refine Fintype.sum_equiv ((e0.trans e1).trans e2) _ _ fun s => ?_
    congr 1; apply Fin.ext
    change (2 * ((i.val + s.val * 3 ^ (r + 1)) / 3) + 1) % 3 ^ (r + d) =
        (2 * (i.val / 3) + 1) % 3 ^ r + ((a + 2 * s.val) % 3 ^ d) * 3 ^ r
    dsimp only [a]
    rw [hdiv3 s.val]
    have hdiv_r := Nat.div_add_mod (2 * (i.val / 3) + 1) (3 ^ r)
    have hdiv_s := Nat.div_add_mod ((2 * (i.val / 3) + 1) / 3 ^ r + 2 * s.val) (3 ^ d)
    have harg : 2 * (i.val / 3 + s.val * 3 ^ r) + 1 =
        ((2 * (i.val / 3) + 1) % 3 ^ r + (((2 * (i.val / 3) + 1) / 3 ^ r + 2 * s.val) % 3 ^ d) * 3 ^ r) +
        3 ^ (r + d) * (((2 * (i.val / 3) + 1) / 3 ^ r + 2 * s.val) / 3 ^ d) := by
      rw [← hpow_rn]; nlinarith [hdiv_r, hdiv_s]
    rw [harg, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt]
    have hlt1 : (2 * (i.val / 3) + 1) % 3 ^ r < 3 ^ r := Nat.mod_lt _ hPr
    have hlt2 : ((2 * (i.val / 3) + 1) / 3 ^ r + 2 * s.val) % 3 ^ d < 3 ^ d := Nat.mod_lt _ hPd
    nlinarith [hpow_rn]

/-- Exact mean of `klNormBranch`: `E[B_λ f] = ((u₁ + u₃) / 3) * E[f]`. -/
theorem haarMean_klNormBranch (lam : ℝ) {n : ℕ} (f : Fin (3 ^ n) → ℝ) :
    haarMean (klNormBranch lam f) = ((klU1 lam + klU3 lam) / 3) * haarMean f := by
  have hpow : 3 * 3 ^ n = 3 ^ (n + 1) := (pow_succ' 3 n).symm
  let e : Fin (3 ^ n) × Fin 3 ≃ Fin (3 ^ (n + 1)) :=
    { toFun := fun p => ⟨3 * p.1.val + p.2.val, by have := p.1.isLt; have := p.2.isLt; omega⟩
      invFun := fun i => (⟨i.val / 3, by have := i.isLt; omega⟩, ⟨i.val % 3, Nat.mod_lt _ (by decide)⟩)
      left_inv := fun ⟨q, s⟩ => by ext <;> dsimp only <;> have := s.isLt <;> omega
      right_inv := fun i => by ext; dsimp only; omega }
  have hsum : ∑ i : Fin (3 ^ (n + 1)), klNormBranch lam f i =
      (klU1 lam + klU3 lam) * ∑ j : Fin (3 ^ n), f j := by
    rw [← Fintype.sum_equiv e _ _ (fun _ => rfl), Fintype.sum_prod_type]
    simp only [Fin.sum_univ_three]
    have h0 : ∑ q : Fin (3 ^ n), klNormBranch lam f (e (q, 0)) =
        klU1 lam * ∑ j : Fin (3 ^ n), f j := by
      have hterm : ∀ q : Fin (3 ^ n), klNormBranch lam f (e (q, 0)) =
          klU1 lam * f ⟨(4 * q.val) % 3 ^ n, Nat.mod_lt _ (three_pow_pos_ws n)⟩ := by
        intro q; unfold klNormBranch klU1 e
        simp only [Equiv.coe_fn_mk, Fin.val_zero, add_zero, Nat.mul_mod_right, ↓reduceIte,
          show ¬ ((0 : ℕ) = 2) by decide, add_zero, Nat.mul_div_right _ (by decide : 0 < 3)]
      simp_rw [hterm, ← Finset.mul_sum]
      congr 1
      let e1 : Fin (3 ^ n) ≃ Fin (3 ^ n) :=
        Equiv.ofBijective (fun q => ⟨(0 + 4 * q.val) % 3 ^ n, Nat.mod_lt _ (three_pow_pos_ws n)⟩)
          (affine_mul_bijective_three_pow n 0 4 (by decide))
      exact Fintype.sum_equiv e1 _ _ fun q => by simp [e1]
    have h1 : ∑ q : Fin (3 ^ n), klNormBranch lam f (e (q, 1)) = 0 := by
      apply Finset.sum_eq_zero; intro q _
      unfold klNormBranch e
      have hmod : (3 * q.val + 1) % 3 = 1 := by omega
      simp only [Equiv.coe_fn_mk, Fin.val_one, hmod, show ¬ ((1 : ℕ) = 0) by decide,
        show ¬ ((1 : ℕ) = 2) by decide, ↓reduceIte, add_zero]
    have h2 : ∑ q : Fin (3 ^ n), klNormBranch lam f (e (q, 2)) =
        klU3 lam * ∑ j : Fin (3 ^ n), f j := by
      have hterm : ∀ q : Fin (3 ^ n), klNormBranch lam f (e (q, 2)) =
          klU3 lam * f ⟨(2 * q.val + 1) % 3 ^ n, Nat.mod_lt _ (three_pow_pos_ws n)⟩ := by
        intro q; unfold klNormBranch klU3 e
        have hmod : (3 * q.val + 2) % 3 = 2 := by omega
        have hdiv : (3 * q.val + 2) / 3 = q.val := by omega
        simp only [Equiv.coe_fn_mk, Fin.val_two, hmod, hdiv, show ¬ ((2 : ℕ) = 0) by decide,
          ↓reduceIte, zero_add]
      simp_rw [hterm, ← Finset.mul_sum]
      congr 1
      let e3 : Fin (3 ^ n) ≃ Fin (3 ^ n) :=
        Equiv.ofBijective (fun q => ⟨(1 + 2 * q.val) % 3 ^ n, Nat.mod_lt _ (three_pow_pos_ws n)⟩)
          (affine_mul_bijective_three_pow n 1 2 (by decide))
      exact Fintype.sum_equiv e3 _ _ fun q => by
        congr 1; apply Fin.ext
        change (2 * q.val + 1) % 3 ^ n = (1 + 2 * q.val) % 3 ^ n
        rw [add_comm]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, h0, h1, h2]
    ring
  unfold haarMean
  rw [hsum, pow_succ']
  have hne : (3 : ℝ) ^ n ≠ 0 := by positivity
  field_simp [hne]

/-- **Exact Martingale-Difference Shift Theorem (`[AE1]`/`[AF1]`)**:
for EVERY `r + 1 ≤ n`, `Δ_{r + 2} (B_λ f) = B_λ (Δ_{r + 1} f)` identically! -/
theorem shellDiff_succ_klNormBranch (lam : ℝ) {n : ℕ} (r : ℕ) (hr : r + 1 ≤ n)
    (f : Fin (3 ^ n) → ℝ) (i : Fin (3 ^ (r + 2))) :
    shellDiff (r + 1) (Nat.add_le_add_right hr 1) (klNormBranch lam f) i =
      klNormBranch lam (shellDiff r hr f) i := by
  unfold shellDiff
  have hprev : lift3 (projMod3 (Nat.add_le_add_right (Nat.le_of_succ_le hr) 1) (klNormBranch lam f)) i =
      klNormBranch lam (lift3 (projMod3 (Nat.le_of_succ_le hr) f)) i := by
    have hp : projMod3 (Nat.add_le_add_right (Nat.le_of_succ_le hr) 1) (klNormBranch lam f) =
        klNormBranch lam (projMod3 (Nat.le_of_succ_le hr) f) :=
      funext (projMod3_succ_klNormBranch lam (Nat.le_of_succ_le hr) f)
    rw [hp, klNormBranch_lift3]
  rw [projMod3_succ_klNormBranch lam hr f i, hprev, ← klNormBranch_sub]

/-- On `1^⊥` (`haarMean f = 0`), the lowest shell `Δ_1 (B_λ f)` vanishes identically! -/
theorem shellDiff_zero_klNormBranch_of_mean_zero (lam : ℝ) {n : ℕ}
    {f : Fin (3 ^ n) → ℝ} (hf : haarMean f = 0) (i : Fin 3) :
    shellDiff 0 (Nat.succ_le_succ (Nat.zero_le n)) (klNormBranch lam f) i = 0 := by
  unfold shellDiff lift3
  rw [projMod3_succ_klNormBranch lam (Nat.zero_le n) f i, projMod3_zero_eq_haarMean,
      haarMean_klNormBranch, hf, mul_zero, sub_zero]
  unfold klNormBranch
  have hz : ∀ j : Fin (3 ^ 0), projMod3 (Nat.zero_le n) f j = 0 := fun j => by
    rw [projMod3_zero_eq_haarMean, hf]
  simp only [hz, mul_zero, ite_self, add_zero]

/-- **Exact `L^p` Power Scaling of `klNormBranch`** (`p > 0`, `lam > 0`):
`E[|B_λ g|^p] = ((u₁^p + u₃^p) / 3) * E[|g|^p]`! -/
theorem haarMean_rpow_abs_klNormBranch {lam p : ℝ} (hlam : 0 < lam) (hp : 0 < p) {m : ℕ}
    (g : Fin (3 ^ m) → ℝ) :
    haarMean (fun i => |klNormBranch lam g i| ^ p) =
      (((klU1 lam) ^ p + (klU3 lam) ^ p) / 3) * haarMean (fun j => |g j| ^ p) := by
  have hpow : 3 * 3 ^ m = 3 ^ (m + 1) := (pow_succ' 3 m).symm
  have hu1 : 0 < klU1 lam := klU1_pos hlam
  have hu3 : 0 < klU3 lam := klU3_pos hlam
  let e : Fin (3 ^ m) × Fin 3 ≃ Fin (3 ^ (m + 1)) :=
    { toFun := fun p => ⟨3 * p.1.val + p.2.val, by have := p.1.isLt; have := p.2.isLt; omega⟩
      invFun := fun i => (⟨i.val / 3, by have := i.isLt; omega⟩, ⟨i.val % 3, Nat.mod_lt _ (by decide)⟩)
      left_inv := fun ⟨q, s⟩ => by ext <;> dsimp only <;> have := s.isLt <;> omega
      right_inv := fun i => by ext; dsimp only; omega }
  have hsum : ∑ i : Fin (3 ^ (m + 1)), |klNormBranch lam g i| ^ p =
      ((klU1 lam) ^ p + (klU3 lam) ^ p) * ∑ j : Fin (3 ^ m), |g j| ^ p := by
    rw [← Fintype.sum_equiv e _ _ (fun _ => rfl), Fintype.sum_prod_type]
    simp only [Fin.sum_univ_three]
    have h0 : ∑ q : Fin (3 ^ m), |klNormBranch lam g (e (q, 0))| ^ p =
        (klU1 lam) ^ p * ∑ j : Fin (3 ^ m), |g j| ^ p := by
      have hterm : ∀ q : Fin (3 ^ m), |klNormBranch lam g (e (q, 0))| ^ p =
          (klU1 lam) ^ p * |g ⟨(4 * q.val) % 3 ^ m, Nat.mod_lt _ (three_pow_pos_ws m)⟩| ^ p := by
        intro q; unfold klNormBranch e
        simp only [Equiv.coe_fn_mk, Fin.val_zero, add_zero, Nat.mul_mod_right, ↓reduceIte,
          show ¬ ((0 : ℕ) = 2) by decide, add_zero, Nat.mul_div_right _ (by decide : 0 < 3)]
        change |klU1 lam * g ⟨(4 * q.val) % 3 ^ m, Nat.mod_lt _ (three_pow_pos_ws m)⟩| ^ p = _
        rw [abs_mul, abs_of_pos hu1, Real.mul_rpow hu1.le (abs_nonneg _)]
      simp_rw [hterm, ← Finset.mul_sum]
      congr 1
      let e1 : Fin (3 ^ m) ≃ Fin (3 ^ m) :=
        Equiv.ofBijective (fun q => ⟨(0 + 4 * q.val) % 3 ^ m, Nat.mod_lt _ (three_pow_pos_ws m)⟩)
          (affine_mul_bijective_three_pow m 0 4 (by decide))
      exact Fintype.sum_equiv e1 _ _ fun q => by simp [e1]
    have h1 : ∑ q : Fin (3 ^ m), |klNormBranch lam g (e (q, 1))| ^ p = 0 := by
      apply Finset.sum_eq_zero; intro q _
      unfold klNormBranch e
      have hmod : (3 * q.val + 1) % 3 = 1 := by omega
      simp only [Equiv.coe_fn_mk, Fin.val_one, hmod, show ¬ ((1 : ℕ) = 0) by decide,
        show ¬ ((1 : ℕ) = 2) by decide, ↓reduceIte, add_zero, abs_zero, Real.zero_rpow hp.ne']
    have h2 : ∑ q : Fin (3 ^ m), |klNormBranch lam g (e (q, 2))| ^ p =
        (klU3 lam) ^ p * ∑ j : Fin (3 ^ m), |g j| ^ p := by
      have hterm : ∀ q : Fin (3 ^ m), |klNormBranch lam g (e (q, 2))| ^ p =
          (klU3 lam) ^ p * |g ⟨(2 * q.val + 1) % 3 ^ m, Nat.mod_lt _ (three_pow_pos_ws m)⟩| ^ p := by
        intro q; unfold klNormBranch e
        have hmod : (3 * q.val + 2) % 3 = 2 := by omega
        have hdiv : (3 * q.val + 2) / 3 = q.val := by omega
        simp only [Equiv.coe_fn_mk, Fin.val_two, hmod, hdiv, show ¬ ((2 : ℕ) = 0) by decide,
          ↓reduceIte, zero_add]
        change |klU3 lam * g ⟨(2 * q.val + 1) % 3 ^ m, Nat.mod_lt _ (three_pow_pos_ws m)⟩| ^ p = _
        rw [abs_mul, abs_of_pos hu3, Real.mul_rpow hu3.le (abs_nonneg _)]
      simp_rw [hterm, ← Finset.mul_sum]
      congr 1
      let e3 : Fin (3 ^ m) ≃ Fin (3 ^ m) :=
        Equiv.ofBijective (fun q => ⟨(1 + 2 * q.val) % 3 ^ m, Nat.mod_lt _ (three_pow_pos_ws m)⟩)
          (affine_mul_bijective_three_pow m 1 2 (by decide))
      exact Fintype.sum_equiv e3 _ _ fun q => by
        congr 3; apply Fin.ext
        change (2 * q.val + 1) % 3 ^ m = (1 + 2 * q.val) % 3 ^ m
        rw [add_comm]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, h0, h1, h2]
    ring
  unfold haarMean
  rw [hsum, pow_succ']
  have hne : (3 : ℝ) ^ m ≠ 0 := by positivity
  field_simp [hne]

/-- Exact `L¹` shell-shift scaling: `‖Δ_{r + 2} (B_λ f)‖_{L¹} = (1 - u₄) * ‖Δ_{r + 1} f‖_{L¹}`. -/
theorem shellL1_succ_klNormBranch {lam : ℝ} (hlam : 0 < lam) {n : ℕ} (r : ℕ) (hr : r + 1 ≤ n)
    (f : Fin (3 ^ n) → ℝ) :
    shellL1 (r + 1) (Nat.add_le_add_right hr 1) (klNormBranch lam f) =
      (1 - klU4 lam) * shellL1 r hr f := by
  unfold shellL1
  simp_rw [shellDiff_succ_klNormBranch lam r hr f]
  have h1 := haarMean_rpow_abs_klNormBranch hlam zero_lt_one (shellDiff r hr f)
  simp only [Real.rpow_one] at h1
  rw [h1]
  have hsum := klU4_add_branch_eq_one hlam
  have hcoeff : (klU1 lam + klU3 lam) / 3 = 1 - klU4 lam := by linarith
  rw [hcoeff]

/-- Exact `L²` shell-shift scaling: `E_{r + 2}(B_λ f) = ((u₁² + u₃²) / 3) * E_{r + 1}(f)`. -/
theorem shellEnergy_succ_klNormBranch {lam : ℝ} (hlam : 0 < lam) {n : ℕ} (r : ℕ) (hr : r + 1 ≤ n)
    (f : Fin (3 ^ n) → ℝ) :
    shellEnergy (r + 1) (Nat.add_le_add_right hr 1) (klNormBranch lam f) =
      (((klU1 lam) ^ 2 + (klU3 lam) ^ 2) / 3) * shellEnergy r hr f := by
  unfold shellEnergy
  simp_rw [shellDiff_succ_klNormBranch lam r hr f]
  have h2 := haarMean_rpow_abs_klNormBranch hlam (by norm_num : (0 : ℝ) < 2) (shellDiff r hr f)
  have hsq : ∀ x : ℝ, |x| ^ (2 : ℝ) = x ^ 2 := fun x => by
    rw [Real.rpow_two, sq_abs]
  simp only [hsq, Real.rpow_two] at h2
  exact h2

/-!
### 5-Line 1-Step `B^{-s}_{1,1}(ℤ_3)` & `H^{-s}(ℤ_3)` Contractions (Even at Critical `λ = 2`!)
-/

theorem besovNegNorm_nonneg (s : ℝ) {n : ℕ} (f : Fin (3 ^ n) → ℝ) : 0 ≤ besovNegNorm s f := by
  unfold besovNegNorm
  apply Finset.sum_nonneg; intro r _
  apply mul_nonneg (Real.rpow_nonneg (by norm_num) _)
  unfold shellL1 haarMean
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => abs_nonneg _)

/-- **5-Line 1-Step `B^{-s}_{1,1}(ℤ_3)` Contraction (ALL `lam > 0`, ALL `s > 0`, EVEN AT `λ = 2`!)**:
on `1^⊥` (`haarMean f = 0`),
`‖L_λ f‖_{B^{-s}_{1,1}} ≤ (u₄ + 3^{-s} * (1 - u₄)) * ‖f‖_{B^{-s}_{1,1}}`! -/
theorem klNormStep_besovNegNorm_contraction {lam : ℝ} (hlam : 0 < lam) (s : ℝ) {n : ℕ}
    {f : Fin (3 ^ n) → ℝ} (hf : haarMean f = 0) :
    besovNegNorm s (klNormStep lam f) ≤
      (klU4 lam + (3 : ℝ) ^ (-s) * (1 - klU4 lam)) * besovNegNorm s f := by
  have hu4 : 0 < klU4 lam := klU4_pos hlam
  -- Shell-by-shell triangle inequality: `shellL1 r (L_λ f) ≤ u₄ * shellL1 r (U₀ f) + shellL1 r (B_λ f)`
  have hshell_tri : ∀ (r : Fin (n + 1)),
      shellL1 r.val (Nat.succ_le_of_lt r.isLt) (klNormStep lam f) ≤
        klU4 lam * shellL1 r.val (Nat.succ_le_of_lt r.isLt) (klNormU0 f) +
        shellL1 r.val (Nat.succ_le_of_lt r.isLt) (klNormBranch lam f) := by
    intro r
    have hfun : klNormStep lam f = fun i => klU4 lam * klNormU0 f i + klNormBranch lam f i :=
      funext (klNormStep_eq_add lam f)
    unfold shellL1 haarMean
    have hpt : ∀ i : Fin (3 ^ (r.val + 1)),
        |shellDiff r.val (Nat.succ_le_of_lt r.isLt) (klNormStep lam f) i| ≤
          klU4 lam * |shellDiff r.val (Nat.succ_le_of_lt r.isLt) (klNormU0 f) i| +
          |shellDiff r.val (Nat.succ_le_of_lt r.isLt) (klNormBranch lam f) i| := by
      intro i
      rw [hfun, shellDiff_add, shellDiff_const_mul]
      calc |klU4 lam * shellDiff r.val _ (klNormU0 f) i + shellDiff r.val _ (klNormBranch lam f) i|
          ≤ |klU4 lam * shellDiff r.val _ (klNormU0 f) i| + |shellDiff r.val _ (klNormBranch lam f) i| :=
            abs_add_le _ _
        _ = klU4 lam * |shellDiff r.val _ (klNormU0 f) i| + |shellDiff r.val _ (klNormBranch lam f) i| := by
            rw [abs_mul, abs_of_pos hu4]
    have hsum : ∑ i : Fin (3 ^ (r.val + 1)),
        |shellDiff r.val (Nat.succ_le_of_lt r.isLt) (klNormStep lam f) i| ≤
        ∑ i : Fin (3 ^ (r.val + 1)),
          (klU4 lam * |shellDiff r.val (Nat.succ_le_of_lt r.isLt) (klNormU0 f) i| +
           |shellDiff r.val (Nat.succ_le_of_lt r.isLt) (klNormBranch lam f) i|) :=
      Finset.sum_le_sum fun i _ => hpt i
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 1 / (3 : ℝ) ^ (r.val + 1))
    linarith [mul_add (1 / (3 : ℝ) ^ (r.val + 1)) (klU4 lam * ∑ i, |shellDiff r.val (Nat.succ_le_of_lt r.isLt) (klNormU0 f) i|)
      (∑ i, |shellDiff r.val (Nat.succ_le_of_lt r.isLt) (klNormBranch lam f) i|)]
  -- Sum over `r : Fin (n + 1)`
  have hsum_le : besovNegNorm s (klNormStep lam f) ≤
      klU4 lam * besovNegNorm s (klNormU0 f) + besovNegNorm s (klNormBranch lam f) := by
    unfold besovNegNorm
    calc ∑ r : Fin (n + 1), (3 : ℝ) ^ (-s * ((r.val + 1 : ℕ) : ℝ)) * shellL1 r.val (Nat.succ_le_of_lt r.isLt) (klNormStep lam f)
        ≤ ∑ r : Fin (n + 1), (3 : ℝ) ^ (-s * ((r.val + 1 : ℕ) : ℝ)) *
            (klU4 lam * shellL1 r.val (Nat.succ_le_of_lt r.isLt) (klNormU0 f) +
             shellL1 r.val (Nat.succ_le_of_lt r.isLt) (klNormBranch lam f)) :=
          Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hshell_tri r) (Real.rpow_nonneg (by norm_num) _)
      _ = klU4 lam * (∑ r : Fin (n + 1), (3 : ℝ) ^ (-s * ((r.val + 1 : ℕ) : ℝ)) * shellL1 r.val (Nat.succ_le_of_lt r.isLt) (klNormU0 f)) +
          ∑ r : Fin (n + 1), (3 : ℝ) ^ (-s * ((r.val + 1 : ℕ) : ℝ)) * shellL1 r.val (Nat.succ_le_of_lt r.isLt) (klNormBranch lam f) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun _ _ => by ring
  -- Evaluate `besovNegNorm s (klNormU0 f) = besovNegNorm s f`
  have hU0 : besovNegNorm s (klNormU0 f) = besovNegNorm s f := by
    unfold besovNegNorm
    rw [Fin.sum_univ_castSucc]
    have htop : shellL1 n (le_refl (n + 1)) (klNormU0 f) = 0 := by
      unfold shellL1 haarMean
      simp [shellDiff_klNormU0_top]
    have hlast_eq : shellL1 (Fin.last n).val (Nat.succ_le_of_lt (Fin.last n).isLt) (klNormU0 f) = 0 := htop
    rw [hlast_eq, mul_zero, add_zero]
    apply Finset.sum_congr rfl; intro r _
    congr 1
    exact shellL1_klNormU0_lt r.val (Nat.succ_le_of_lt r.isLt) f
  -- Evaluate `besovNegNorm s (klNormBranch lam f) = 3^(-s) * (1 - u₄) * besovNegNorm s f`
  have hB : besovNegNorm s (klNormBranch lam f) = (3 : ℝ) ^ (-s) * (1 - klU4 lam) * besovNegNorm s f := by
    unfold besovNegNorm
    rw [Fin.sum_univ_succ]
    have hzero : shellL1 0 (Nat.succ_le_succ (Nat.zero_le n)) (klNormBranch lam f) = 0 := by
      unfold shellL1 haarMean
      simp [shellDiff_zero_klNormBranch_of_mean_zero lam hf]
    have h0_eq : shellL1 (0 : Fin (n + 1)).val (Nat.succ_le_of_lt (0 : Fin (n + 1)).isLt) (klNormBranch lam f) = 0 := hzero
    rw [h0_eq, mul_zero, zero_add, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro r _
    have hshift := shellL1_succ_klNormBranch hlam r.val (Nat.succ_le_of_lt r.isLt) f
    change (3 : ℝ) ^ (-s * ((r.val + 1 + 1 : ℕ) : ℝ)) *
        shellL1 (r.val + 1) (Nat.add_le_add_right (Nat.succ_le_of_lt r.isLt) 1) (klNormBranch lam f) = _
    rw [hshift]
    have hexp : -s * ((r.val + 1 + 1 : ℕ) : ℝ) = -s + (-s * ((r.val + 1 : ℕ) : ℝ)) := by
      push_cast; ring
    rw [hexp, Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
    ring
  rw [hU0, hB] at hsum_le
  linarith

/-- Strict `< 1` contraction factor of `B^{-s}_{1,1}` for ALL `lam > 0` and ALL `s > 0`. -/
theorem besovNeg_contraction_factor_lt_one {lam s : ℝ} (hlam : 0 < lam) (hs : 0 < s) :
    klU4 lam + (3 : ℝ) ^ (-s) * (1 - klU4 lam) < 1 := by
  have h1 : 0 < 1 - klU4 lam := by linarith [klU4_lt_one hlam]
  have h3 : (3 : ℝ) ^ (-s) < 1 := by
    calc (3 : ℝ) ^ (-s) < (3 : ℝ) ^ (0 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
      _ = 1 := Real.rpow_zero 3
  nlinarith

/-- Exact factor `1 / 2` at critical `lam = 2, s = 1`! -/
theorem klNormStep_two_besovNegNorm_half {n : ℕ} {f : Fin (3 ^ n) → ℝ} (hf : haarMean f = 0) :
    besovNegNorm 1 (klNormStep 2 f) ≤ (1 / 2 : ℝ) * besovNegNorm 1 f := by
  have h := klNormStep_besovNegNorm_contraction (by norm_num : (0 : ℝ) < 2) 1 hf
  have hfac : klU4 2 + (3 : ℝ) ^ (-(1 : ℝ)) * (1 - klU4 2) = 1 / 2 := by
    rw [klU4_two, Real.rpow_neg_one]; norm_num
  rwa [hfac] at h

/-- **Unconditional Exponential `L¹` Convergence on Every Fixed `3`-Adic Cylinder `mod 3^m`**
(including exact `2^{-k}` convergence at critical `lam = 2`!):
for ALL `lam > 0`, `s > 0`, and `m ≤ k`,
`E[|P_m(Ỹ_{k+1}) - P_m(Ỹ_k)|] ≤ 3^{s m} * θ(lam, s)^k * ‖Ỹ_1 - 1‖_{B^{-s}_{1,1}}`. -/
theorem klNormIter_cylinder_L1_exp_decay {lam s : ℝ} (hlam : 0 < lam) (hs : 0 < s)
    {m k : ℕ} (hmk : m ≤ k) :
    haarMean (fun r : Fin (3 ^ m) =>
      |projMod3 (Nat.le_succ_of_le hmk) (klNormIter lam (k + 1)) r -
       projMod3 hmk (klNormIter lam k) r|) ≤
      (3 : ℝ) ^ (s * (m : ℝ)) * (klU4 lam + (3 : ℝ) ^ (-s) * (1 - klU4 lam)) ^ k *
        besovNegNorm s (fun i : Fin (3 ^ 1) => klNormIter lam 1 i - 1) := by
  -- Define `d_j := klNormIter lam (j + 1) - lift3 (klNormIter lam j)` on `Fin (3 ^ (j + 1))`
  let d : (j : ℕ) → Fin (3 ^ (j + 1)) → ℝ := fun j i =>
    klNormIter lam (j + 1) i - lift3 (klNormIter lam j) i
  have hd_mean : ∀ j, haarMean (d j) = 0 := by
    intro j
    have hsub : haarMean (d j) = haarMean (klNormIter lam (j + 1)) - haarMean (lift3 (klNormIter lam j)) := by
      unfold d haarMean
      rw [Finset.sum_sub_distrib, mul_sub]
    rw [hsub, haarMean_klNormIter hlam (j + 1), lift3_eq_liftFun, haarMean_liftFun_succ,
        haarMean_klNormIter hlam j, sub_self]
  have hd_step : ∀ j, d (j + 1) = klNormStep lam (d j) := by
    intro j
    funext i
    dsimp only [d]
    rw [klNormIter_succ hlam (j + 1) i]
    have hlift : lift3 (klNormIter lam (j + 1)) i = klNormStep lam (lift3 (klNormIter lam j)) i := by
      rw [klNormStep_lift3 lam (klNormIter lam j)]
      unfold lift3
      exact klNormIter_succ hlam j _
    rw [hlift]
    unfold klNormStep klLinearStep
    split_ifs <;> ring
  have hd_besov : ∀ j, besovNegNorm s (d j) ≤
      (klU4 lam + (3 : ℝ) ^ (-s) * (1 - klU4 lam)) ^ j * besovNegNorm s (d 0) := by
    intro j
    induction j with
    | zero => simp
    | succ r ih =>
      rw [hd_step r, pow_succ', mul_assoc]
      have hcontr := klNormStep_besovNegNorm_contraction hlam s (hd_mean r)
      have hfac_nn : 0 ≤ klU4 lam + (3 : ℝ) ^ (-s) * (1 - klU4 lam) := by
        have := klU4_pos hlam; have := klU4_lt_one hlam; positivity
      exact le_trans hcontr (mul_le_mul_of_nonneg_left ih hfac_nn)
  -- Relate cylinder difference to `projMod3 (m ≤ k + 1) (d k)`
  have hproj_eq : ∀ r : Fin (3 ^ m),
      projMod3 (Nat.le_succ_of_le hmk) (klNormIter lam (k + 1)) r -
      projMod3 hmk (klNormIter lam k) r =
      projMod3 (Nat.le_succ_of_le hmk) (d k) r := by
    intro r
    dsimp only [d]
    rw [projMod3_sub, projMod3_lift3 hmk]
  simp_rw [hproj_eq]
  -- Telescope `projMod3 (m ≤ k + 1) (d k)` into `m` shells `j < m`!
  have htele : ∀ r : Fin (3 ^ m),
      |projMod3 (Nat.le_succ_of_le hmk) (d k) r| ≤
        ∑ j : Fin m, |liftFun (Nat.succ_le_of_lt j.isLt)
          (shellDiff j.val (le_trans (Nat.succ_le_of_lt j.isLt) (Nat.le_succ_of_le hmk)) (d k)) r| := by
    intro r
    rw [projMod3_eq_haarMean_add_sum_shellDiff (Nat.le_succ_of_le hmk) (d k) r, hd_mean k, zero_add]
    exact Finset.abs_sum_le_sum_abs _ _
  have hmean_le : haarMean (fun r : Fin (3 ^ m) => |projMod3 (Nat.le_succ_of_le hmk) (d k) r|) ≤
      ∑ j : Fin m, shellL1 j.val (le_trans (Nat.succ_le_of_lt j.isLt) (Nat.le_succ_of_le hmk)) (d k) := by
    calc haarMean (fun r : Fin (3 ^ m) => |projMod3 (Nat.le_succ_of_le hmk) (d k) r|)
        ≤ haarMean (fun r : Fin (3 ^ m) =>
            ∑ j : Fin m, |liftFun (Nat.succ_le_of_lt j.isLt)
              (shellDiff j.val (le_trans (Nat.succ_le_of_lt j.isLt) (Nat.le_succ_of_le hmk)) (d k)) r|) := by
          unfold haarMean
          exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => htele r) (by positivity)
      _ = ∑ j : Fin m, haarMean (fun r : Fin (3 ^ m) =>
            |liftFun (Nat.succ_le_of_lt j.isLt)
              (shellDiff j.val (le_trans (Nat.succ_le_of_lt j.isLt) (Nat.le_succ_of_le hmk)) (d k)) r|) := by
          unfold haarMean
          rw [Finset.sum_comm, Finset.mul_sum]
      _ = ∑ j : Fin m, shellL1 j.val (le_trans (Nat.succ_le_of_lt j.isLt) (Nat.le_succ_of_le hmk)) (d k) := by
          apply Finset.sum_congr rfl; intro j _
          unfold shellL1
          have hlift_abs : (fun r : Fin (3 ^ m) =>
              |liftFun (Nat.succ_le_of_lt j.isLt)
                (shellDiff j.val (le_trans (Nat.succ_le_of_lt j.isLt) (Nat.le_succ_of_le hmk)) (d k)) r|) =
              liftFun (Nat.succ_le_of_lt j.isLt)
                (fun i => |shellDiff j.val (le_trans (Nat.succ_le_of_lt j.isLt) (Nat.le_succ_of_le hmk)) (d k) i|) := rfl
          rw [hlift_abs, haarMean_liftFun]
  -- Bound `∑_{j < m} shellL1 j (d k) ≤ 3^{s m} * besovNegNorm s (d k)`
  have hshell_le : ∑ j : Fin m,
      shellL1 j.val (le_trans (Nat.succ_le_of_lt j.isLt) (Nat.le_succ_of_le hmk)) (d k) ≤
      (3 : ℝ) ^ (s * (m : ℝ)) * besovNegNorm s (d k) := by
    unfold besovNegNorm
    rw [Finset.mul_sum]
    let emb : Fin m ↪ Fin (k + 1) :=
      ⟨fun j => ⟨j.val, by omega⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
    have hsub : ∑ j : Fin m,
        shellL1 j.val (le_trans (Nat.succ_le_of_lt j.isLt) (Nat.le_succ_of_le hmk)) (d k) ≤
        ∑ j : Fin m, (3 : ℝ) ^ (s * (m : ℝ)) *
          ((3 : ℝ) ^ (-s * ((j.val + 1 : ℕ) : ℝ)) *
            shellL1 j.val (le_trans (Nat.succ_le_of_lt j.isLt) (Nat.le_succ_of_le hmk)) (d k)) := by
      apply Finset.sum_le_sum; intro j _
      have hL1_nn : 0 ≤ shellL1 j.val (le_trans (Nat.succ_le_of_lt j.isLt) (Nat.le_succ_of_le hmk)) (d k) := by
        unfold shellL1 haarMean; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      have hge1 : (1 : ℝ) ≤ (3 : ℝ) ^ (s * (m : ℝ)) * (3 : ℝ) ^ (-s * ((j.val + 1 : ℕ) : ℝ)) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
        have hexp : 0 ≤ s * (m : ℝ) + -s * ((j.val + 1 : ℕ) : ℝ) := by
          have hj : ((j.val + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt j.isLt
          nlinarith
        calc (1 : ℝ) = (3 : ℝ) ^ (0 : ℝ) := (Real.rpow_zero 3).symm
          _ ≤ (3 : ℝ) ^ (s * (m : ℝ) + -s * ((j.val + 1 : ℕ) : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
      nlinarith
    refine le_trans hsub ?_
    have hmap := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (Finset.univ.map emb))
      (f := fun r : Fin (k + 1) => (3 : ℝ) ^ (s * (m : ℝ)) *
        ((3 : ℝ) ^ (-s * ((r.val + 1 : ℕ) : ℝ)) * shellL1 r.val (Nat.succ_le_of_lt r.isLt) (d k)))
      (fun r _ _ => by
        apply mul_nonneg (Real.rpow_nonneg (by norm_num) _)
        apply mul_nonneg (Real.rpow_nonneg (by norm_num) _)
        unfold shellL1 haarMean; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => abs_nonneg _))
    rw [Finset.sum_map] at hmap
    exact hmap
  -- Note `d 0 i = klNormIter lam 1 i - 1`
  have hd0 : d 0 = fun i : Fin (3 ^ 1) => klNormIter lam 1 i - 1 := by
    funext i; dsimp only [d]; unfold lift3 klNormIter klIter; simp
  calc haarMean (fun r : Fin (3 ^ m) => |projMod3 (Nat.le_succ_of_le hmk) (d k) r|)
      ≤ ∑ j : Fin m, shellL1 j.val (le_trans (Nat.succ_le_of_lt j.isLt) (Nat.le_succ_of_le hmk)) (d k) := hmean_le
    _ ≤ (3 : ℝ) ^ (s * (m : ℝ)) * besovNegNorm s (d k) := hshell_le
    _ ≤ (3 : ℝ) ^ (s * (m : ℝ)) *
        ((klU4 lam + (3 : ℝ) ^ (-s) * (1 - klU4 lam)) ^ k * besovNegNorm s (d 0)) :=
        mul_le_mul_of_nonneg_left (hd_besov k) (Real.rpow_nonneg (by norm_num) _)
    _ = (3 : ℝ) ^ (s * (m : ℝ)) * (klU4 lam + (3 : ℝ) ^ (-s) * (1 - klU4 lam)) ^ k *
        besovNegNorm s (fun i : Fin (3 ^ 1) => klNormIter lam 1 i - 1) := by rw [hd0]; ring

/-- Critical `λ = 2` corollary: unconditional exponential `2^{-k}` cylinder convergence! -/
theorem klNormIter_two_cylinder_L1_exp_decay {m k : ℕ} (hmk : m ≤ k) :
    haarMean (fun r : Fin (3 ^ m) =>
      |projMod3 (Nat.le_succ_of_le hmk) (klNormIter 2 (k + 1)) r -
       projMod3 hmk (klNormIter 2 k) r|) ≤
      (3 : ℝ) ^ m * (1 / 2 : ℝ) ^ k *
        besovNegNorm 1 (fun i : Fin (3 ^ 1) => klNormIter 2 1 i - 1) := by
  have h := klNormIter_cylinder_L1_exp_decay (lam := 2) (s := 1) (by norm_num) zero_lt_one hmk
  have h3 : (3 : ℝ) ^ ((1 : ℝ) * (m : ℝ)) = (3 : ℝ) ^ m := by
    rw [one_mul, Real.rpow_natCast]
  have hfac : klU4 2 + (3 : ℝ) ^ (-(1 : ℝ)) * (1 - klU4 2) = 1 / 2 := by
    rw [klU4_two, Real.rpow_neg_one]; norm_num
  rwa [h3, hfac] at h

/-- Elementary Minkowski inequality on `Fin N` for square roots of sums of squares. -/
private lemma sqrt_sum_sq_add_le {ι : Type*} (S : Finset ι) (a b : ι → ℝ)
    (ha : ∀ i ∈ S, 0 ≤ a i) (hb : ∀ i ∈ S, 0 ≤ b i) :
    Real.sqrt (∑ i ∈ S, (a i + b i) ^ 2) ≤
      Real.sqrt (∑ i ∈ S, (a i) ^ 2) + Real.sqrt (∑ i ∈ S, (b i) ^ 2) := by
  have hcs : ∑ i ∈ S, a i * b i ≤
      Real.sqrt (∑ i ∈ S, (a i) ^ 2) * Real.sqrt (∑ i ∈ S, (b i) ^ 2) := by
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq S a b
    have hprod_nn : 0 ≤ (∑ i ∈ S, (a i) ^ 2) * (∑ i ∈ S, (b i) ^ 2) :=
      mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hsum_nn : 0 ≤ ∑ i ∈ S, a i * b i := Finset.sum_nonneg fun i hi => mul_nonneg (ha i hi) (hb i hi)
    rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    exact Real.le_sqrt_of_sq_le hsq
  have hexp : ∑ i ∈ S, (a i + b i) ^ 2 =
      (∑ i ∈ S, (a i) ^ 2) + 2 * (∑ i ∈ S, a i * b i) + (∑ i ∈ S, (b i) ^ 2) := by
    have h1 : ∀ i ∈ S, (a i + b i) ^ 2 = (a i) ^ 2 + 2 * (a i * b i) + (b i) ^ 2 := fun _ _ => by ring
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hrhs_nn : 0 ≤ Real.sqrt (∑ i ∈ S, (a i) ^ 2) + Real.sqrt (∑ i ∈ S, (b i) ^ 2) := by positivity
  rw [Real.sqrt_le_left hrhs_nn, hexp]
  have hsqR : (Real.sqrt (∑ i ∈ S, (a i) ^ 2) + Real.sqrt (∑ i ∈ S, (b i) ^ 2)) ^ 2 =
      (∑ i ∈ S, (a i) ^ 2) +
        2 * (Real.sqrt (∑ i ∈ S, (a i) ^ 2) * Real.sqrt (∑ i ∈ S, (b i) ^ 2)) +
      (∑ i ∈ S, (b i) ^ 2) := by
    ring_nf
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  linarith

/-- **5-Line 1-Step `H^{-s}(ℤ_3)` Contraction (EVEN AT CRITICAL `λ = 2`!)**:
for ALL `lam > 0`, `s : ℝ`, and mean-zero `f : Fin (3 ^ n) → ℝ` (`haarMean f = 0`),
`‖L_λ f‖_{H^{-s}} ≤ (u₄ + 3^{-s} * √((u₁² + u₃²) / 3)) * ‖f‖_{H^{-s}}`! -/
theorem klNormStep_sobolevNegNorm_contraction {lam : ℝ} (hlam : 0 < lam) (s : ℝ) {n : ℕ}
    {f : Fin (3 ^ n) → ℝ} (hf : haarMean f = 0) :
    sobolevNorm (-s) (klNormStep lam f) ≤
      (klU4 lam + (3 : ℝ) ^ (-s) * Real.sqrt (((klU1 lam) ^ 2 + (klU3 lam) ^ 2) / 3)) *
        sobolevNorm (-s) f := by
  have hu4 : 0 < klU4 lam := klU4_pos hlam
  -- Shell-by-shell `L²` Minkowski bound
  have hshell_mink : ∀ r : Fin (n + 1),
      Real.sqrt (shellEnergy r.val (Nat.succ_le_of_lt r.isLt) (klNormStep lam f)) ≤
        klU4 lam * Real.sqrt (shellEnergy r.val (Nat.succ_le_of_lt r.isLt) (klNormU0 f)) +
        Real.sqrt (shellEnergy r.val (Nat.succ_le_of_lt r.isLt) (klNormBranch lam f)) := by
    intro r
    have hfun : klNormStep lam f = fun i => klU4 lam * klNormU0 f i + klNormBranch lam f i :=
      funext (klNormStep_eq_add lam f)
    unfold shellEnergy haarMean
    set c : ℝ := 1 / (3 : ℝ) ^ (r.val + 1)
    have hc_pos : 0 < c := by dsimp only [c]; positivity
    have hpt : ∀ i : Fin (3 ^ (r.val + 1)),
        (shellDiff r.val (Nat.succ_le_of_lt r.isLt) (klNormStep lam f) i) ^ 2 ≤
          (|klU4 lam * shellDiff r.val (Nat.succ_le_of_lt r.isLt) (klNormU0 f) i| +
           |shellDiff r.val (Nat.succ_le_of_lt r.isLt) (klNormBranch lam f) i|) ^ 2 := by
      intro i
      rw [hfun, shellDiff_add, shellDiff_const_mul]
      have habs : |klU4 lam * shellDiff r.val (Nat.succ_le_of_lt r.isLt) (klNormU0 f) i +
          shellDiff r.val (Nat.succ_le_of_lt r.isLt) (klNormBranch lam f) i| ≤
          |klU4 lam * shellDiff r.val (Nat.succ_le_of_lt r.isLt) (klNormU0 f) i| +
          |shellDiff r.val (Nat.succ_le_of_lt r.isLt) (klNormBranch lam f) i| :=
        abs_add_le _ _
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    have hsum_le : ∑ i : Fin (3 ^ (r.val + 1)),
        (shellDiff r.val (Nat.succ_le_of_lt r.isLt) (klNormStep lam f) i) ^ 2 ≤
        ∑ i : Fin (3 ^ (r.val + 1)),
          (|klU4 lam * shellDiff r.val (Nat.succ_le_of_lt r.isLt) (klNormU0 f) i| +
           |shellDiff r.val (Nat.succ_le_of_lt r.isLt) (klNormBranch lam f) i|) ^ 2 :=
      Finset.sum_le_sum fun i _ => hpt i
    have h1 : Real.sqrt (c * ∑ i : Fin (3 ^ (r.val + 1)),
        (shellDiff r.val (Nat.succ_le_of_lt r.isLt) (klNormStep lam f) i) ^ 2) ≤
        Real.sqrt c * Real.sqrt (∑ i : Fin (3 ^ (r.val + 1)),
          (|klU4 lam * shellDiff r.val (Nat.succ_le_of_lt r.isLt) (klNormU0 f) i| +
           |shellDiff r.val (Nat.succ_le_of_lt r.isLt) (klNormBranch lam f) i|) ^ 2) := by
      rw [← Real.sqrt_mul hc_pos.le]
      exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hsum_le hc_pos.le)
    have hmink := sqrt_sum_sq_add_le Finset.univ
      (fun i => |klU4 lam * shellDiff r.val (Nat.succ_le_of_lt r.isLt) (klNormU0 f) i|)
      (fun i => |shellDiff r.val (Nat.succ_le_of_lt r.isLt) (klNormBranch lam f) i|)
      (fun _ _ => abs_nonneg _) (fun _ _ => abs_nonneg _)
    have hmul := mul_le_mul_of_nonneg_left hmink (Real.sqrt_nonneg c)
    have hsqA : ∑ i : Fin (3 ^ (r.val + 1)),
        (|klU4 lam * shellDiff r.val (Nat.succ_le_of_lt r.isLt) (klNormU0 f) i|) ^ 2 =
        (klU4 lam) ^ 2 * ∑ i : Fin (3 ^ (r.val + 1)),
          (shellDiff r.val (Nat.succ_le_of_lt r.isLt) (klNormU0 f) i) ^ 2 := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _
      rw [sq_abs, mul_pow]
    have hsqB : ∑ i : Fin (3 ^ (r.val + 1)),
        (|shellDiff r.val (Nat.succ_le_of_lt r.isLt) (klNormBranch lam f) i|) ^ 2 =
        ∑ i : Fin (3 ^ (r.val + 1)),
          (shellDiff r.val (Nat.succ_le_of_lt r.isLt) (klNormBranch lam f) i) ^ 2 := by
      apply Finset.sum_congr rfl; intro i _; rw [sq_abs]
    rw [hsqA, hsqB, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hu4.le] at hmul
    have hrhs_eq : Real.sqrt c * (klU4 lam * Real.sqrt (∑ i, (shellDiff r.val (Nat.succ_le_of_lt r.isLt) (klNormU0 f) i) ^ 2) +
        Real.sqrt (∑ i, (shellDiff r.val (Nat.succ_le_of_lt r.isLt) (klNormBranch lam f) i) ^ 2)) =
        klU4 lam * Real.sqrt (c * ∑ i, (shellDiff r.val (Nat.succ_le_of_lt r.isLt) (klNormU0 f) i) ^ 2) +
        Real.sqrt (c * ∑ i, (shellDiff r.val (Nat.succ_le_of_lt r.isLt) (klNormBranch lam f) i) ^ 2) := by
      rw [Real.sqrt_mul hc_pos.le, Real.sqrt_mul hc_pos.le]; ring
    exact le_trans h1 (by linarith [hmul, hrhs_eq])
  -- Combine shells via `sqrt_sum_sq_add_le` on `Fin (n + 1)`
  let w : Fin (n + 1) → ℝ := fun r => (3 : ℝ) ^ (-s * ((r.val + 1 : ℕ) : ℝ))
  have hw_pos : ∀ r, 0 < w r := fun r => Real.rpow_pos_of_pos (by norm_num) _
  have hw_sq : ∀ r, (w r) ^ 2 = (3 : ℝ) ^ (2 * (-s) * ((r.val + 1 : ℕ) : ℝ)) := fun r => by
    dsimp only [w]
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
    congr 1; push_cast; ring
  have hE_nn : ∀ (g : Fin (3 ^ (n + 1)) → ℝ) (r : Fin (n + 1)),
      0 ≤ shellEnergy r.val (Nat.succ_le_of_lt r.isLt) g := fun g r => by
    unfold shellEnergy haarMean; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hnorm_le : sobolevNorm (-s) (klNormStep lam f) ≤
      klU4 lam * sobolevNorm (-s) (klNormU0 f) + sobolevNorm (-s) (klNormBranch lam f) := by
    unfold sobolevNorm sobolevNormSq
    have hterm : ∀ r : Fin (n + 1),
        (3 : ℝ) ^ (2 * (-s) * ((r.val + 1 : ℕ) : ℝ)) * shellEnergy r.val (Nat.succ_le_of_lt r.isLt) (klNormStep lam f) ≤
          (w r * (klU4 lam * Real.sqrt (shellEnergy r.val (Nat.succ_le_of_lt r.isLt) (klNormU0 f))) +
           w r * Real.sqrt (shellEnergy r.val (Nat.succ_le_of_lt r.isLt) (klNormBranch lam f))) ^ 2 := by
      intro r
      rw [← hw_sq r, ← Real.sq_sqrt (hE_nn (klNormStep lam f) r), ← mul_pow]
      have h1 := mul_le_mul_of_nonneg_left (hshell_mink r) (hw_pos r).le
      rw [mul_add] at h1
      exact pow_le_pow_left₀ (mul_nonneg (hw_pos r).le (Real.sqrt_nonneg _)) h1 2
    have hstep1 : Real.sqrt (∑ r : Fin (n + 1), (3 : ℝ) ^ (2 * (-s) * ((r.val + 1 : ℕ) : ℝ)) *
        shellEnergy r.val (Nat.succ_le_of_lt r.isLt) (klNormStep lam f)) ≤
        Real.sqrt (∑ r : Fin (n + 1),
          (w r * (klU4 lam * Real.sqrt (shellEnergy r.val (Nat.succ_le_of_lt r.isLt) (klNormU0 f))) +
           w r * Real.sqrt (shellEnergy r.val (Nat.succ_le_of_lt r.isLt) (klNormBranch lam f))) ^ 2) :=
      Real.sqrt_le_sqrt (Finset.sum_le_sum fun r _ => hterm r)
    have hstep2 := sqrt_sum_sq_add_le Finset.univ
      (fun r => w r * (klU4 lam * Real.sqrt (shellEnergy r.val (Nat.succ_le_of_lt r.isLt) (klNormU0 f))))
      (fun r => w r * Real.sqrt (shellEnergy r.val (Nat.succ_le_of_lt r.isLt) (klNormBranch lam f)))
      (fun r _ => by positivity) (fun r _ => by positivity)
    have hsumA : ∑ r : Fin (n + 1),
        (w r * (klU4 lam * Real.sqrt (shellEnergy r.val (Nat.succ_le_of_lt r.isLt) (klNormU0 f)))) ^ 2 =
        (klU4 lam) ^ 2 * ∑ r : Fin (n + 1),
          (3 : ℝ) ^ (2 * (-s) * ((r.val + 1 : ℕ) : ℝ)) * shellEnergy r.val (Nat.succ_le_of_lt r.isLt) (klNormU0 f) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro r _
      rw [mul_pow, mul_pow, hw_sq r, Real.sq_sqrt (hE_nn (klNormU0 f) r)]; ring
    have hsumB : ∑ r : Fin (n + 1),
        (w r * Real.sqrt (shellEnergy r.val (Nat.succ_le_of_lt r.isLt) (klNormBranch lam f))) ^ 2 =
        ∑ r : Fin (n + 1),
          (3 : ℝ) ^ (2 * (-s) * ((r.val + 1 : ℕ) : ℝ)) * shellEnergy r.val (Nat.succ_le_of_lt r.isLt) (klNormBranch lam f) := by
      apply Finset.sum_congr rfl; intro r _
      rw [mul_pow, hw_sq r, Real.sq_sqrt (hE_nn (klNormBranch lam f) r)]
    rw [hsumA, hsumB, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hu4.le] at hstep2
    exact le_trans hstep1 hstep2
  -- Evaluate `sobolevNormSq (-s) (klNormU0 f)` and `sobolevNormSq (-s) (klNormBranch lam f)`
  have hU0_sq : sobolevNormSq (-s) (klNormU0 f) = sobolevNormSq (-s) f := by
    unfold sobolevNormSq
    rw [Fin.sum_univ_castSucc]
    have htop : shellEnergy n (le_refl (n + 1)) (klNormU0 f) = 0 := by
      unfold shellEnergy haarMean; simp [shellDiff_klNormU0_top]
    have hlast_eq : shellEnergy (Fin.last n).val (Nat.succ_le_of_lt (Fin.last n).isLt) (klNormU0 f) = 0 := htop
    rw [hlast_eq, mul_zero, add_zero]
    apply Finset.sum_congr rfl; intro r _
    congr 1; exact shellEnergy_klNormU0_lt r.val (Nat.succ_le_of_lt r.isLt) f
  have hB_sq : sobolevNormSq (-s) (klNormBranch lam f) =
      ((3 : ℝ) ^ (-s)) ^ 2 * (((klU1 lam) ^ 2 + (klU3 lam) ^ 2) / 3) * sobolevNormSq (-s) f := by
    unfold sobolevNormSq
    rw [Fin.sum_univ_succ]
    have hzero : shellEnergy 0 (Nat.succ_le_succ (Nat.zero_le n)) (klNormBranch lam f) = 0 := by
      unfold shellEnergy haarMean; simp [shellDiff_zero_klNormBranch_of_mean_zero lam hf]
    have h0_eq : shellEnergy (0 : Fin (n + 1)).val (Nat.succ_le_of_lt (0 : Fin (n + 1)).isLt) (klNormBranch lam f) = 0 := hzero
    rw [h0_eq, mul_zero, zero_add, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro r _
    have hshift := shellEnergy_succ_klNormBranch hlam r.val (Nat.succ_le_of_lt r.isLt) f
    change (3 : ℝ) ^ (2 * (-s) * ((r.val + 1 + 1 : ℕ) : ℝ)) *
        shellEnergy (r.val + 1) (Nat.add_le_add_right (Nat.succ_le_of_lt r.isLt) 1) (klNormBranch lam f) = _
    rw [hshift]
    have hexp : 2 * (-s) * ((r.val + 1 + 1 : ℕ) : ℝ) =
        2 * (-s) + 2 * (-s) * ((r.val + 1 : ℕ) : ℝ) := by push_cast; ring
    have h3sq : (3 : ℝ) ^ (2 * (-s)) = ((3 : ℝ) ^ (-s)) ^ 2 := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]; congr 1; push_cast; ring
    rw [hexp, Real.rpow_add (by norm_num : (0 : ℝ) < 3), h3sq]
    ring
  have hU0 : sobolevNorm (-s) (klNormU0 f) = sobolevNorm (-s) f := by
    unfold sobolevNorm; rw [hU0_sq]
  have hB : sobolevNorm (-s) (klNormBranch lam f) =
      (3 : ℝ) ^ (-s) * Real.sqrt (((klU1 lam) ^ 2 + (klU3 lam) ^ 2) / 3) * sobolevNorm (-s) f := by
    unfold sobolevNorm
    rw [hB_sq, Real.sqrt_mul (by positivity), Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq (Real.rpow_nonneg (by norm_num) _)]
  rw [hU0, hB] at hnorm_le
  linarith

/-- Critical `H^{-s}` threshold at `λ = 2`: `s > (1/2) log_3(5/3)` gives strict 1-step contraction `< 1`! -/
theorem sobolevNeg_contraction_factor_two_lt_one {s : ℝ}
    (hs : (1 / 2 : ℝ) * Real.log (5 / 3) / Real.log 3 < s) :
    klU4 2 + (3 : ℝ) ^ (-s) * Real.sqrt (((klU1 2) ^ 2 + (klU3 2) ^ 2) / 3) < 1 := by
  rw [klU4_two, klU1_two, klU3_two]
  have hval : (((3 / 4 : ℝ) ^ 2 + (3 / 2 : ℝ) ^ 2) / 3) = 15 / 16 := by norm_num
  rw [hval]
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlt : (3 : ℝ) ^ (-s) * Real.sqrt (15 / 16) < 3 / 4 := by
    have hsq : ((3 : ℝ) ^ (-s) * Real.sqrt (15 / 16)) ^ 2 < (3 / 4 : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num), ← Real.rpow_natCast _ 2,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
      have h1 : (3 : ℝ) ^ (-s * (2 : ℕ)) < 3 / 5 := by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3),
            ← Real.exp_log (by norm_num : (0 : ℝ) < 3 / 5)]
        apply Real.exp_lt_exp.mpr
        have hinv : Real.log (3 / 5 : ℝ) = -Real.log (5 / 3 : ℝ) := by
          rw [← Real.log_inv]; norm_num
        rw [hinv]
        have hs' : (1 / 2 : ℝ) * Real.log (5 / 3) < s * Real.log 3 := (div_lt_iff₀ hlog3).mp hs
        push_cast; linarith
      nlinarith
    have hnn : 0 ≤ (3 : ℝ) ^ (-s) * Real.sqrt (15 / 16) := by positivity
    nlinarith [sq_nonneg ((3 / 4 : ℝ) - (3 : ℝ) ^ (-s) * Real.sqrt (15 / 16))]
  linarith

private lemma shellDiff_congr {n r₁ r₂ : ℕ} (heq : r₁ = r₂) (h₁ : r₁ + 1 ≤ n) (h₂ : r₂ + 1 ≤ n)
    (f : Fin (3 ^ n) → ℝ) (i : Fin (3 ^ (r₁ + 1))) :
    shellDiff r₁ h₁ f i = shellDiff r₂ h₂ f ⟨i.val, by rw [← heq]; exact i.isLt⟩ := by
  subst heq; rfl

/-- **Exact Single-Shell `H^s` Identity (`[AE1]`/`[AF1]`)**:
for ANY `lam > 0`, ANY `s : ℝ`, and ANY mean-zero function `f : Fin (3 ^ n) → ℝ` supported purely
in a single frequency shell `r₀ < n` (`∀ r ≠ r₀, shellDiff r f = 0`), `U₀ f` and `B_λ f` occupy
disjoint shells `r₀` and `r₀ + 1`, yielding the EXACT identity:
`‖L_λ f‖_{H^s}² = (u₄² + 3^{2 s} * (u₁² + u₃²) / 3) * ‖f‖_{H^s}²`! -/
theorem klNormStep_single_shell_sobolevNormSq {lam : ℝ} (hlam : 0 < lam) (s : ℝ) {n : ℕ}
    (r₀ : Fin n) {f : Fin (3 ^ n) → ℝ} (hf : haarMean f = 0)
    (hsingle : ∀ r : Fin n, r ≠ r₀ → ∀ i, shellDiff r.val (Nat.succ_le_of_lt r.isLt) f i = 0) :
    sobolevNormSq s (klNormStep lam f) =
      ((klU4 lam) ^ 2 + (3 : ℝ) ^ (2 * s) * (((klU1 lam) ^ 2 + (klU3 lam) ^ 2) / 3)) *
        sobolevNormSq s f := by
  have hfun : klNormStep lam f = fun i => klU4 lam * klNormU0 f i + klNormBranch lam f i :=
    funext (klNormStep_eq_add lam f)
  have hf_sq : sobolevNormSq s f =
      (3 : ℝ) ^ (2 * s * ((r₀.val + 1 : ℕ) : ℝ)) * shellEnergy r₀.val (Nat.succ_le_of_lt r₀.isLt) f := by
    unfold sobolevNormSq
    rw [Finset.sum_eq_single r₀]
    · intro r _ hne
      have h0 : shellEnergy r.val (Nat.succ_le_of_lt r.isLt) f = 0 := by
        unfold shellEnergy haarMean; simp [hsingle r hne]
      rw [h0, mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ r₀) hmem
  let idx0 : Fin (n + 1) := r₀.castSucc
  let idx1 : Fin (n + 1) := r₀.succ
  have hidx0_val : idx0.val = r₀.val := Fin.val_castSucc r₀
  have hidx1_val : idx1.val = r₀.val + 1 := Fin.val_succ r₀
  have hne01 : idx0 ≠ idx1 := fun h => by
    have := congrArg Fin.val h; omega
  have hE_other : ∀ r : Fin (n + 1), r ≠ idx0 → r ≠ idx1 →
      shellEnergy r.val (Nat.succ_le_of_lt r.isLt) (klNormStep lam f) = 0 := by
    intro r hr0 hr1
    have hdiff0 : ∀ i, shellDiff r.val (Nat.succ_le_of_lt r.isLt) (klNormStep lam f) i = 0 := by
      intro i
      rw [hfun, shellDiff_add, shellDiff_const_mul]
      have hU : shellDiff r.val (Nat.succ_le_of_lt r.isLt) (klNormU0 f) i = 0 := by
        by_cases htop : r.val = n
        · rw [shellDiff_congr htop _ (le_refl (n + 1))]
          exact shellDiff_klNormU0_top f _
        · have hrlt : r.val < n := by have := r.isLt; omega
          rw [shellDiff_klNormU0_lt r.val (Nat.succ_le_of_lt hrlt) f]
          exact hsingle ⟨r.val, hrlt⟩ (fun heq => hr0 (Fin.ext (by
            have := congrArg Fin.val heq; dsimp only at this; omega))) _
      have hB : shellDiff r.val (Nat.succ_le_of_lt r.isLt) (klNormBranch lam f) i = 0 := by
        by_cases hrv0 : r.val = 0
        · rw [shellDiff_congr hrv0 _ (Nat.succ_le_succ (Nat.zero_le n))]
          exact shellDiff_zero_klNormBranch_of_mean_zero lam hf _
        · obtain ⟨t, hrv⟩ : ∃ t, r.val = t + 1 := ⟨r.val - 1, by omega⟩
          have htlt : t < n := by have := r.isLt; omega
          rw [shellDiff_congr hrv _ (Nat.add_le_add_right (Nat.succ_le_of_lt htlt) 1)]
          rw [shellDiff_succ_klNormBranch lam t (Nat.succ_le_of_lt htlt) f]
          have hzero_t : ∀ j, shellDiff t (Nat.succ_le_of_lt htlt) f j = 0 :=
            hsingle ⟨t, htlt⟩ (fun heq => hr1 (Fin.ext (by
              have := congrArg Fin.val heq; dsimp only at this; omega)))
          unfold klNormBranch; simp [hzero_t]
      rw [hU, hB]; ring
    unfold shellEnergy haarMean; simp [hdiff0]
  have hE_idx0 : shellEnergy idx0.val (Nat.succ_le_of_lt idx0.isLt) (klNormStep lam f) =
      (klU4 lam) ^ 2 * shellEnergy r₀.val (Nat.succ_le_of_lt r₀.isLt) f := by
    have hB0 : ∀ i, shellDiff idx0.val (Nat.succ_le_of_lt idx0.isLt) (klNormBranch lam f) i = 0 := by
      intro i
      by_cases hrv0 : r₀.val = 0
      · rw [shellDiff_congr (hidx0_val.trans hrv0) _ (Nat.succ_le_succ (Nat.zero_le n))]
        exact shellDiff_zero_klNormBranch_of_mean_zero lam hf _
      · obtain ⟨t, hrv⟩ : ∃ t, r₀.val = t + 1 := ⟨r₀.val - 1, by omega⟩
        have htlt : t < n := by have := r₀.isLt; omega
        rw [shellDiff_congr (hidx0_val.trans hrv) _ (Nat.add_le_add_right (Nat.succ_le_of_lt htlt) 1)]
        rw [shellDiff_succ_klNormBranch lam t (Nat.succ_le_of_lt htlt) f]
        have hzero_t : ∀ j, shellDiff t (Nat.succ_le_of_lt htlt) f j = 0 :=
          hsingle ⟨t, htlt⟩ (fun heq => by have := congrArg Fin.val heq; dsimp only at this; omega)
        unfold klNormBranch; simp [hzero_t]
    have hdiff_eq : ∀ i, shellDiff idx0.val (Nat.succ_le_of_lt idx0.isLt) (klNormStep lam f) i =
        klU4 lam * shellDiff idx0.val (Nat.succ_le_of_lt idx0.isLt) (klNormU0 f) i := by
      intro i; rw [hfun, shellDiff_add, shellDiff_const_mul, hB0 i, add_zero]
    calc shellEnergy idx0.val (Nat.succ_le_of_lt idx0.isLt) (klNormStep lam f)
        = (klU4 lam) ^ 2 * shellEnergy idx0.val (Nat.succ_le_of_lt idx0.isLt) (klNormU0 f) := by
          unfold shellEnergy haarMean
          simp_rw [hdiff_eq, mul_pow, ← Finset.mul_sum]; ring
      _ = (klU4 lam) ^ 2 * shellEnergy r₀.val (Nat.succ_le_of_lt r₀.isLt) f := by
          congr 1; exact shellEnergy_klNormU0_lt r₀.val (Nat.succ_le_of_lt r₀.isLt) f
  have hE_idx1 : shellEnergy idx1.val (Nat.succ_le_of_lt idx1.isLt) (klNormStep lam f) =
      (((klU1 lam) ^ 2 + (klU3 lam) ^ 2) / 3) * shellEnergy r₀.val (Nat.succ_le_of_lt r₀.isLt) f := by
    have hU0 : ∀ i, shellDiff idx1.val (Nat.succ_le_of_lt idx1.isLt) (klNormU0 f) i = 0 := by
      intro i
      by_cases htop : idx1.val = n
      · rw [shellDiff_congr htop _ (le_refl (n + 1))]
        exact shellDiff_klNormU0_top f _
      · have hrlt : idx1.val < n := by have := idx1.isLt; omega
        rw [shellDiff_klNormU0_lt idx1.val (Nat.succ_le_of_lt hrlt) f]
        exact hsingle ⟨idx1.val, hrlt⟩ (fun heq => by
          have := congrArg Fin.val heq; dsimp only at this; omega) _
    have hdiff_eq : ∀ i, shellDiff idx1.val (Nat.succ_le_of_lt idx1.isLt) (klNormStep lam f) i =
        shellDiff idx1.val (Nat.succ_le_of_lt idx1.isLt) (klNormBranch lam f) i := by
      intro i; rw [hfun, shellDiff_add, shellDiff_const_mul, hU0 i, mul_zero, zero_add]
    calc shellEnergy idx1.val (Nat.succ_le_of_lt idx1.isLt) (klNormStep lam f)
        = shellEnergy idx1.val (Nat.succ_le_of_lt idx1.isLt) (klNormBranch lam f) := by
          unfold shellEnergy; simp_rw [hdiff_eq]
      _ = (((klU1 lam) ^ 2 + (klU3 lam) ^ 2) / 3) * shellEnergy r₀.val (Nat.succ_le_of_lt r₀.isLt) f :=
          shellEnergy_succ_klNormBranch hlam r₀.val (Nat.succ_le_of_lt r₀.isLt) f
  rw [hf_sq]
  unfold sobolevNormSq
  have hsum_two : ∑ r : Fin (n + 1), (3 : ℝ) ^ (2 * s * ((r.val + 1 : ℕ) : ℝ)) *
      shellEnergy r.val (Nat.succ_le_of_lt r.isLt) (klNormStep lam f) =
      (3 : ℝ) ^ (2 * s * ((idx0.val + 1 : ℕ) : ℝ)) *
        shellEnergy idx0.val (Nat.succ_le_of_lt idx0.isLt) (klNormStep lam f) +
      (3 : ℝ) ^ (2 * s * ((idx1.val + 1 : ℕ) : ℝ)) *
        shellEnergy idx1.val (Nat.succ_le_of_lt idx1.isLt) (klNormStep lam f) := by
    rw [← Finset.sum_subset (Finset.subset_univ ({idx0, idx1} : Finset (Fin (n + 1))))]
    · rw [Finset.sum_pair hne01]
    · intro r _ hnot
      have hr0 : r ≠ idx0 := fun h => hnot (Finset.mem_insert.mpr (Or.inl h))
      have hr1 : r ≠ idx1 := fun h => hnot (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h)))
      rw [hE_other r hr0 hr1, mul_zero]
  rw [hsum_two, hE_idx0, hE_idx1, hidx0_val, hidx1_val]
  have hexp1 : 2 * s * ((r₀.val + 1 + 1 : ℕ) : ℝ) =
      2 * s + 2 * s * ((r₀.val + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [hexp1, Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
  ring

end FrequencyShellAndContractions

/-!
## §3. Barriers 7 & 8 + Perron–Haar Barrier & `λ_c = 3 / 2` Critical `L^∞` Growth
-/

section BarriersSevenEightAndPerronHaar

/-!
### 3A. Barrier 7 — Lasota–Yorke Failure on `L²(1^⊥)`, `H^s (s > 0)`, `Lip_α(ℤ_3)`, & `B^s_{p,1}`
-/

/-- Explicit `Fin (3 ^ 2)` (`9`-point) two-shell mean-zero witness `[-1, 0, -1, -1, -2, 0, -1, 2, 4]`
refuting 1-step `L²(1^⊥)` contraction of `klNormStep`! -/
def barrier7Witness9 (i : Fin (3 ^ 2)) : ℝ :=
  match i.val with
  | 0 => -1
  | 1 => 0
  | 2 => -1
  | 3 => -1
  | 4 => -2
  | 5 => 0
  | 6 => -1
  | 7 => 2
  | _ => 4

theorem haarMean_barrier7Witness9 : haarMean barrier7Witness9 = 0 := by
  unfold haarMean
  have hsum : ∑ i : Fin (3 ^ 2), barrier7Witness9 i = 0 := by
    change ∑ i : Fin 9, barrier7Witness9 i = 0
    simp [Fin.sum_univ_succ, barrier7Witness9]
    norm_num
  rw [hsum, mul_zero]

theorem haarMean_sq_barrier7Witness9 :
    haarMean (fun i => (barrier7Witness9 i) ^ 2) = 28 / 9 := by
  unfold haarMean
  have hsum : ∑ i : Fin (3 ^ 2), (barrier7Witness9 i) ^ 2 = 28 := by
    change ∑ i : Fin 9, (barrier7Witness9 i) ^ 2 = 28
    simp [Fin.sum_univ_succ, barrier7Witness9]
    norm_num
  rw [hsum]; norm_num

/-- **Barrier 7A — Exact 1-Step `L²(1^⊥)` Expansion Formula & Critical `λ = 2` Refutation (`263 / 224 > 1`)**:
for EVERY `lam > 0`, `E[(L_λ w)²] = (b₂(λ) + (5 / 14) u₄ u₁ + (2 / 7) u₄ u₃) * E[w²]`,
which at `lam = 2` equals `(263 / 224) * E[w²] > E[w²]`! -/
theorem barrier7_L2_oneStep_formula {lam : ℝ} (hlam : 0 < lam) :
    haarMean (fun i => (klNormStep lam barrier7Witness9 i) ^ 2) =
      (klDiagL2Factor lam + (5 / 14 : ℝ) * klU4 lam * klU1 lam + (2 / 7 : ℝ) * klU4 lam * klU3 lam) *
        haarMean (fun j => (barrier7Witness9 j) ^ 2) := by
  have hid := klNormStep_L2_exact_identity hlam 2 barrier7Witness9
  dsimp only at hid
  rw [hid]
  have hc1 : haarMean (fun j : Fin (3 ^ 2) =>
      barrier7Witness9 ⟨(3 * j.val + 2) % 3 ^ 2, Nat.mod_lt _ (by decide)⟩ * barrier7Witness9 j) = 5 / 3 := by
    unfold haarMean
    have hsum : ∑ j : Fin (3 ^ 2),
        barrier7Witness9 ⟨(3 * j.val + 2) % 3 ^ 2, Nat.mod_lt _ (by decide)⟩ * barrier7Witness9 j = 15 := by
      change ∑ j : Fin 9,
        barrier7Witness9 ⟨(3 * j.val + 2) % 9, Nat.mod_lt _ (by decide)⟩ * barrier7Witness9 j = 15
      simp [Fin.sum_univ_succ, barrier7Witness9]
      norm_num
    rw [hsum]; norm_num
  have hc3 : haarMean (fun k : Fin (3 ^ 2) =>
      barrier7Witness9 ⟨(6 * k.val + 4) % 3 ^ 2, Nat.mod_lt _ (by decide)⟩ * barrier7Witness9 k) = 4 / 3 := by
    unfold haarMean
    have hsum : ∑ k : Fin (3 ^ 2),
        barrier7Witness9 ⟨(6 * k.val + 4) % 3 ^ 2, Nat.mod_lt _ (by decide)⟩ * barrier7Witness9 k = 12 := by
      change ∑ k : Fin 9,
        barrier7Witness9 ⟨(6 * k.val + 4) % 9, Nat.mod_lt _ (by decide)⟩ * barrier7Witness9 k = 12
      simp [Fin.sum_univ_succ, barrier7Witness9]
      norm_num
    rw [hsum]; norm_num
  rw [hc1, hc3, haarMean_sq_barrier7Witness9]
  unfold klU4 klU1 klU3
  ring

theorem barrier7_L2_oneStep_expansion_two :
    haarMean (fun i => (barrier7Witness9 i) ^ 2) <
      haarMean (fun i => (klNormStep 2 barrier7Witness9 i) ^ 2) := by
  rw [barrier7_L2_oneStep_formula (by norm_num), klDiagL2Factor_two, klU4_two, klU1_two, klU3_two,
      haarMean_sq_barrier7Witness9]
  norm_num

/-- Simple single-shell mean-zero witness `![1, -1, 0]` on `Fin (3 ^ 1)`. -/
def shellWitness3 (i : Fin (3 ^ 1)) : ℝ :=
  match i.val with
  | 0 => 1
  | 1 => -1
  | _ => 0

theorem haarMean_shellWitness3 : haarMean shellWitness3 = 0 := by
  unfold haarMean
  have hsum : ∑ i : Fin (3 ^ 1), shellWitness3 i = 0 := by
    change ∑ i : Fin 3, shellWitness3 i = 0
    simp [Fin.sum_univ_three, shellWitness3]
  rw [hsum, mul_zero]

theorem shellDiff_zero_shellWitness3 (i : Fin (3 ^ 1)) :
    shellDiff 0 (le_refl 1) shellWitness3 i = shellWitness3 i := by
  unfold shellDiff lift3
  rw [projMod3_self, projMod3_zero_eq_haarMean, haarMean_shellWitness3, sub_zero]

theorem sobolevNormSq_shellWitness3 (s : ℝ) :
    sobolevNormSq s shellWitness3 = (3 : ℝ) ^ (2 * s) * (2 / 3 : ℝ) := by
  unfold sobolevNormSq
  rw [Fin.sum_univ_one]
  simp only [Fin.val_zero, zero_add, Nat.cast_one, mul_one]
  congr 1
  unfold shellEnergy haarMean
  simp_rw [shellDiff_zero_shellWitness3]
  have hsum : ∑ i : Fin (3 ^ 1), (shellWitness3 i) ^ 2 = 2 := by
    change ∑ i : Fin 3, (shellWitness3 i) ^ 2 = 2
    simp [Fin.sum_univ_three, shellWitness3]
    norm_num
  rw [hsum]; norm_num

/-- **Barrier 7B — Positive-Order `H^s (s > 0)` Lasota–Yorke Failure**:
for EVERY `s > 0`, `‖L_2 shellWitness3‖_{H^s}² = (1 / 16 + 3^{2 s} * 15 / 16) * ‖shellWitness3‖_{H^s}² > ‖shellWitness3‖_{H^s}²`! -/
theorem barrier7_Hs_pos_expansion {s : ℝ} (hs : 0 < s) :
    sobolevNormSq s shellWitness3 < sobolevNormSq s (klNormStep 2 shellWitness3) := by
  have hsingle : ∀ r : Fin 1, r ≠ (0 : Fin 1) → ∀ i, shellDiff r.val (Nat.succ_le_of_lt r.isLt) shellWitness3 i = 0 := by
    intro r hr; exact absurd (Subsingleton.elim r 0) hr
  rw [klNormStep_single_shell_sobolevNormSq (by norm_num : (0 : ℝ) < 2) s 0 haarMean_shellWitness3 hsingle]
  rw [klU4_two, klU1_two, klU3_two, sobolevNormSq_shellWitness3]
  have h3gt : (1 : ℝ) < (3 : ℝ) ^ (2 * s) := by
    calc (1 : ℝ) = (3 : ℝ) ^ (0 : ℝ) := (Real.rpow_zero 3).symm
      _ < (3 : ℝ) ^ (2 * s) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  have hpos : 0 < (3 : ℝ) ^ (2 * s) * (2 / 3 : ℝ) := by positivity
  nlinarith

/-- Number of agreeing lowest `3`-adic digits between `i, j : Fin (3 ^ n)`. -/
def commonDigits3 {n : ℕ} (i j : Fin (3 ^ n)) : ℕ :=
  ((Finset.range (n + 1)).filter (fun k => i.val % 3 ^ k = j.val % 3 ^ k)).max'
    ⟨0, by simp [pow_zero, Nat.mod_one]⟩

/-- Exact `3`-adic ultrametric distance on `Fin (3 ^ n)`: `d_3(i, j) = 3^{-v_3(i - j)}`. -/
noncomputable def padicDist3 {n : ℕ} (i j : Fin (3 ^ n)) : ℝ :=
  if i = j then 0 else (3 : ℝ) ^ (-(commonDigits3 i j : ℝ))

/-- `3`-adic `Lip_α(ℤ_3)` Hölder seminorm on `Fin (3 ^ n) → ℝ`. -/
noncomputable def lipSeminorm3 (α : ℝ) {n : ℕ} (f : Fin (3 ^ n) → ℝ) : ℝ :=
  Finset.univ.sup'
    ⟨(⟨0, Nat.pow_pos (by decide)⟩, ⟨0, Nat.pow_pos (by decide)⟩), Finset.mem_univ _⟩
    (fun p : Fin (3 ^ n) × Fin (3 ^ n) =>
      if p.1 = p.2 then 0 else |f p.1 - f p.2| / (padicDist3 p.1 p.2) ^ α)

/-- Mean-zero `Fin 3` witness `![0, 1, -1]` for `Lip_α(ℤ_3)` expansion. -/
def lipWitness3 (i : Fin (3 ^ 1)) : ℝ :=
  match i.val with
  | 0 => 0
  | 1 => 1
  | _ => -1

theorem haarMean_lipWitness3 : haarMean lipWitness3 = 0 := by
  unfold haarMean
  have hsum : ∑ i : Fin (3 ^ 1), lipWitness3 i = 0 := by
    change ∑ i : Fin 3, lipWitness3 i = 0
    simp [Fin.sum_univ_three, lipWitness3]
  rw [hsum, mul_zero]

/-- **Barrier 7C — `3`-Adic `Lip_α(ℤ_3)` Expansion (`≥ 3^α * u₃(λ)`)**:
for EVERY `lam > 0` and EVERY `α ≥ 0`, `L_λ` expands `lipSeminorm3 α` on `lipWitness3 ∈ 1^⊥`
by at least `3^α * u₃(λ)` (hence strictly `≥ (3 / 2) * 3^α > 1` at `λ = 2` for ALL `α ≥ 0`)! -/
theorem barrier7_lipAlpha_expansion {lam α : ℝ} (hlam : 0 < lam) :
    (3 : ℝ) ^ α * klU3 lam * lipSeminorm3 α lipWitness3 ≤
      lipSeminorm3 α (klNormStep lam lipWitness3) := by
  -- Step 1: `lipSeminorm3 α lipWitness3 ≤ 2`
  have hlip_le : lipSeminorm3 α lipWitness3 ≤ 2 := by
    unfold lipSeminorm3
    apply Finset.sup'_le
    intro p _
    rcases p with ⟨a, b⟩
    dsimp only
    split_ifs with hab
    · norm_num
    · have hcd0 : commonDigits3 a b = 0 := by
        unfold commonDigits3
        apply le_antisymm
        · apply Finset.max'_le
          intro k hk
          rw [Finset.mem_filter, Finset.mem_range] at hk
          by_contra hkpos
          have hk1 : k = 1 := by omega
          subst hk1
          have ha : a.val < 3 := a.isLt
          have hb : b.val < 3 := b.isLt
          have hmod := hk.2
          rw [Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] at hmod
          exact hab (Fin.ext hmod)
        · exact Nat.zero_le _
      have hdist1 : padicDist3 a b = 1 := by
        unfold padicDist3; simp [hab, hcd0]
      rw [hdist1, Real.one_rpow, div_one]
      fin_cases a <;> fin_cases b <;> dsimp [lipWitness3] <;> norm_num
  -- Step 2: evaluate `klNormStep lam lipWitness3` at `i = 2` and `j = 8` in `Fin (3 ^ 2)`
  let i2 : Fin (3 ^ 2) := ⟨2, by decide⟩
  let i8 : Fin (3 ^ 2) := ⟨8, by decide⟩
  have hne : i2 ≠ i8 := by decide
  have hcd1 : commonDigits3 i2 i8 = 1 := by decide
  have hdist : padicDist3 i2 i8 = (3 : ℝ) ^ (-(1 : ℝ)) := by
    unfold padicDist3; simp [hne, hcd1]
  have hdiff : klNormStep lam lipWitness3 i2 - klNormStep lam lipWitness3 i8 = 2 * klU3 lam := by
    rw [klNormStep_eq_add, klNormStep_eq_add]
    unfold klNormU0 klNormBranch klU3
    have hU : lipWitness3 ⟨(4 * i2.val + 2) % 3 ^ 1, Nat.mod_lt _ (by decide)⟩ =
        lipWitness3 ⟨(4 * i8.val + 2) % 3 ^ 1, Nat.mod_lt _ (by decide)⟩ := by
      congr 1; decide
    have hm2 : i2.val % 3 = 2 := by decide
    have hm8 : i8.val % 3 = 2 := by decide
    have hr2 : lipWitness3 ⟨(2 * (i2.val / 3) + 1) % 3 ^ 1, Nat.mod_lt _ (by decide)⟩ = 1 := by
      have hidx : (⟨(2 * (i2.val / 3) + 1) % 3 ^ 1, Nat.mod_lt _ (by decide)⟩ : Fin (3 ^ 1)) =
          ⟨1, by decide⟩ := by decide
      rw [hidx]; rfl
    have hr8 : lipWitness3 ⟨(2 * (i8.val / 3) + 1) % 3 ^ 1, Nat.mod_lt _ (by decide)⟩ = -1 := by
      have hidx : (⟨(2 * (i8.val / 3) + 1) % 3 ^ 1, Nat.mod_lt _ (by decide)⟩ : Fin (3 ^ 1)) =
          ⟨2, by decide⟩ := by decide
      rw [hidx]; rfl
    rw [hU, hm2, hm8, hr2, hr8]
    simp only [show ¬ ((2 : ℕ) = 0) by decide, ↓reduceIte, zero_add]
    ring
  have hlower : (3 : ℝ) ^ α * klU3 lam * 2 ≤ lipSeminorm3 α (klNormStep lam lipWitness3) := by
    unfold lipSeminorm3
    have hmem : (i2, i8) ∈ (Finset.univ : Finset (Fin (3 ^ 2) × Fin (3 ^ 2))) := Finset.mem_univ _
    have hsup := Finset.le_sup' (f := fun p : Fin (3 ^ 2) × Fin (3 ^ 2) =>
      if p.1 = p.2 then 0 else |klNormStep lam lipWitness3 p.1 - klNormStep lam lipWitness3 p.2| /
        (padicDist3 p.1 p.2) ^ α) hmem
    dsimp only at hsup
    simp only [hne, ↓reduceIte, hdiff, hdist] at hsup
    have hu3 : 0 < klU3 lam := klU3_pos hlam
    have habs : |2 * klU3 lam| = 2 * klU3 lam := abs_of_pos (by positivity)
    have hrpow : ((3 : ℝ) ^ (-(1 : ℝ))) ^ α = ((3 : ℝ) ^ α)⁻¹ := by
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3), neg_one_mul, Real.rpow_neg (by norm_num)]
    rw [habs, hrpow, div_inv_eq_mul] at hsup
    linarith
  have hcoeff_nn : 0 ≤ (3 : ℝ) ^ α * klU3 lam := mul_nonneg (Real.rpow_nonneg (by norm_num) _) (klU3_pos hlam).le
  exact le_trans (mul_le_mul_of_nonneg_left hlip_le hcoeff_nn) hlower

/-- Positive-order Besov seminorm `‖f‖_{B^s_{p,1}} = ∑_{r=1}^n 3^{s r} ‖Δ_r f‖_{L^p}`. -/
noncomputable def besovPosNorm (s p : ℝ) {n : ℕ} (f : Fin (3 ^ n) → ℝ) : ℝ :=
  ∑ r : Fin n, (3 : ℝ) ^ (s * ((r.val + 1 : ℕ) : ℝ)) *
    (haarMean (fun i => |shellDiff r.val (Nat.succ_le_of_lt r.isLt) f i| ^ p)) ^ (1 / p)

/-- **Barrier 7D — Positive-Order Besov `B^s_{p,1}` / `TV_3` Expansion (ALL `lam > 0`, `s > 0 ∨ p > 1`)**:
on `shellWitness3 ∈ 1^⊥`, `L_λ` multiplies `besovPosNorm s p` by EXACTLY
`u₄ + 3^s * ((u₁^p + u₃^p) / 3)^{1/p}`, which equals `1` at `(s = 0, p = 1)` and is
STRICTLY `> 1` for EVERY `lam > 0` whenever `s ≥ 0, p ≥ 1` and `(s > 0 ∨ p > 1)`! -/
theorem barrier7_besovPos_exact {lam s p : ℝ} (hlam : 0 < lam) (hp : 0 < p) :
    besovPosNorm s p (klNormStep lam shellWitness3) =
      (klU4 lam + (3 : ℝ) ^ s * (((klU1 lam) ^ p + (klU3 lam) ^ p) / 3) ^ (1 / p)) *
        besovPosNorm s p shellWitness3 := by
  have hfun : klNormStep lam shellWitness3 =
      fun i => klU4 lam * klNormU0 shellWitness3 i + klNormBranch lam shellWitness3 i :=
    funext (klNormStep_eq_add lam shellWitness3)
  have hu4 : 0 < klU4 lam := klU4_pos hlam
  -- Shell 0 of `L_λ w`: equals `u₄ * U₀ w` (since `Δ_1 (B w) = 0`)
  have hsh0 : ∀ i : Fin (3 ^ 1),
      shellDiff 0 (by decide : 0 + 1 ≤ 2) (klNormStep lam shellWitness3) i =
        klU4 lam * shellDiff 0 (le_refl 1) shellWitness3 (shift4Equiv 1 i) := by
    intro i
    rw [hfun, shellDiff_add, shellDiff_const_mul,
        shellDiff_zero_klNormBranch_of_mean_zero lam haarMean_shellWitness3 i, add_zero,
        shellDiff_klNormU0_lt 0 (le_refl 1) shellWitness3 i]
  -- Shell 1 of `L_λ w`: equals `B w` (since `Δ_2 (U₀ w) = 0`)
  have hsh1 : ∀ i : Fin (3 ^ 2),
      shellDiff 1 (le_refl 2) (klNormStep lam shellWitness3) i =
        klNormBranch lam (shellDiff 0 (le_refl 1) shellWitness3) i := by
    intro i
    rw [hfun, shellDiff_add, shellDiff_const_mul, shellDiff_klNormU0_top shellWitness3 i,
        mul_zero, zero_add, shellDiff_succ_klNormBranch lam 0 (le_refl 1) shellWitness3 i]
  set Lp0 : ℝ := haarMean (fun i : Fin (3 ^ 1) => |shellDiff 0 (le_refl 1) shellWitness3 i| ^ p)
  have hLp0_nn : 0 ≤ Lp0 := by
    unfold Lp0 haarMean; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)
  have hterm0 : (haarMean (fun i : Fin (3 ^ 1) =>
      |shellDiff 0 (by decide : 0 + 1 ≤ 2) (klNormStep lam shellWitness3) i| ^ p)) ^ (1 / p) =
      klU4 lam * Lp0 ^ (1 / p) := by
    have hm : haarMean (fun i : Fin (3 ^ 1) =>
        |shellDiff 0 (by decide : 0 + 1 ≤ 2) (klNormStep lam shellWitness3) i| ^ p) =
        (klU4 lam) ^ p * Lp0 := by
      unfold Lp0 haarMean
      simp_rw [hsh0, abs_mul, abs_of_pos hu4, Real.mul_rpow hu4.le (abs_nonneg _), ← Finset.mul_sum]
      rw [mul_left_comm]
      congr 2
      exact Fintype.sum_equiv (shift4Equiv 1) _ _ (fun _ => rfl)
    rw [hm, Real.mul_rpow (Real.rpow_nonneg hu4.le p) hLp0_nn, ← Real.rpow_mul hu4.le,
        mul_one_div_cancel hp.ne', Real.rpow_one]
  have hterm1 : (haarMean (fun i : Fin (3 ^ 2) =>
      |shellDiff 1 (le_refl 2) (klNormStep lam shellWitness3) i| ^ p)) ^ (1 / p) =
      (((klU1 lam) ^ p + (klU3 lam) ^ p) / 3) ^ (1 / p) * Lp0 ^ (1 / p) := by
    have hm : haarMean (fun i : Fin (3 ^ 2) =>
        |shellDiff 1 (le_refl 2) (klNormStep lam shellWitness3) i| ^ p) =
        (((klU1 lam) ^ p + (klU3 lam) ^ p) / 3) * Lp0 := by
      simp_rw [hsh1]
      exact haarMean_rpow_abs_klNormBranch hlam hp (shellDiff 0 (le_refl 1) shellWitness3)
    rw [hm, Real.mul_rpow (by have := klU1_pos hlam; have := klU3_pos hlam; positivity) hLp0_nn]
  unfold besovPosNorm
  rw [Fin.sum_univ_two, Fin.sum_univ_one]
  simp only [Fin.val_zero, Fin.val_one, zero_add, Nat.cast_one, mul_one]
  change (3 : ℝ) ^ s * (haarMean (fun i => |shellDiff 0 (by decide : 0 + 1 ≤ 2) (klNormStep lam shellWitness3) i| ^ p)) ^ (1 / p) +
      (3 : ℝ) ^ (s * ((1 + 1 : ℕ) : ℝ)) * (haarMean (fun i => |shellDiff 1 (le_refl 2) (klNormStep lam shellWitness3) i| ^ p)) ^ (1 / p) =
      (klU4 lam + (3 : ℝ) ^ s * (((klU1 lam) ^ p + (klU3 lam) ^ p) / 3) ^ (1 / p)) * ((3 : ℝ) ^ s * Lp0 ^ (1 / p))
  rw [hterm0, hterm1]
  have h3s : (3 : ℝ) ^ (s * ((1 + 1 : ℕ) : ℝ)) = (3 : ℝ) ^ s * (3 : ℝ) ^ s := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
    congr 1; push_cast; ring
  rw [h3s]; ring

theorem barrier7_besovPos_factor_gt_one {lam s p : ℝ} (hlam : 0 < lam)
    (hs : 0 ≤ s) (hp : 1 ≤ p) (hstrict : 0 < s ∨ 1 < p) :
    1 < klU4 lam + (3 : ℝ) ^ s * (((klU1 lam) ^ p + (klU3 lam) ^ p) / 3) ^ (1 / p) := by
  have hu1 : 0 < klU1 lam := klU1_pos hlam
  have hu3 : 0 < klU3 lam := klU3_pos hlam
  have hsum : klU4 lam + (klU1 lam + klU3 lam) / 3 = 1 := klU4_add_branch_eq_one hlam
  have hp_pos : 0 < p := by linarith
  -- Power-mean inequality on 2 positive + 1 zero terms: `((u₁ + u₃)/3)^p ≤ (u₁^p + u₃^p)/3`, strict when `p > 1`!
  have hpm_le : (klU1 lam + klU3 lam) / 3 ≤ (((klU1 lam) ^ p + (klU3 lam) ^ p) / 3) ^ (1 / p) := by
    -- By convexity of `t^p` on `{u₁, u₃}`: `((u₁ + u₃)/2)^p ≤ (u₁^p + u₃^p)/2`
    -- and `(2/3)^p ≤ 2/3` since `p ≥ 1`, so `((u₁ + u₃)/3)^p = (2/3)^p ((u₁ + u₃)/2)^p ≤ (2/3)(u₁^p + u₃^p)/2 = (u₁^p + u₃^p)/3`!
    have hconv : ((klU1 lam + klU3 lam) / 2) ^ p ≤ ((klU1 lam) ^ p + (klU3 lam) ^ p) / 2 := by
      have h := (convexOn_rpow hp).2 (Set.mem_Ici.mpr hu1.le) (Set.mem_Ici.mpr hu3.le)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      simp only [smul_eq_mul] at h
      rw [show (1 / 2 : ℝ) * klU1 lam + (1 / 2 : ℝ) * klU3 lam = (klU1 lam + klU3 lam) / 2 by ring] at h
      linarith
    have h23 : (2 / 3 : ℝ) ^ p ≤ 2 / 3 := by
      calc (2 / 3 : ℝ) ^ p ≤ (2 / 3 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hp
        _ = 2 / 3 := Real.rpow_one _
    have hpow_le : ((klU1 lam + klU3 lam) / 3) ^ p ≤ ((klU1 lam) ^ p + (klU3 lam) ^ p) / 3 := by
      have heq : (klU1 lam + klU3 lam) / 3 = (2 / 3 : ℝ) * ((klU1 lam + klU3 lam) / 2) := by ring
      rw [heq, Real.mul_rpow (by norm_num) (by positivity)]
      calc (2 / 3 : ℝ) ^ p * ((klU1 lam + klU3 lam) / 2) ^ p
          ≤ (2 / 3 : ℝ) * (((klU1 lam) ^ p + (klU3 lam) ^ p) / 2) :=
            mul_le_mul h23 hconv (Real.rpow_nonneg (by positivity) _) (by norm_num)
        _ = ((klU1 lam) ^ p + (klU3 lam) ^ p) / 3 := by ring
    calc (klU1 lam + klU3 lam) / 3
        = (((klU1 lam + klU3 lam) / 3) ^ p) ^ (1 / p) := by
          rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hp_pos.ne', Real.rpow_one]
      _ ≤ (((klU1 lam) ^ p + (klU3 lam) ^ p) / 3) ^ (1 / p) :=
          Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) hpow_le (by positivity)
  rcases hstrict with hs_pos | hp_gt
  · have h3gt : (1 : ℝ) < (3 : ℝ) ^ s := by
      calc (1 : ℝ) = (3 : ℝ) ^ (0 : ℝ) := (Real.rpow_zero 3).symm
        _ < (3 : ℝ) ^ s := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hs_pos
    have hpos : 0 < (klU1 lam + klU3 lam) / 3 := by positivity
    have hmul : (klU1 lam + klU3 lam) / 3 < (3 : ℝ) ^ s * (((klU1 lam) ^ p + (klU3 lam) ^ p) / 3) ^ (1 / p) :=
      lt_of_lt_of_le (by nlinarith) (mul_le_mul_of_nonneg_left hpm_le (Real.rpow_nonneg (by norm_num) _))
    linarith
  · -- Strict inequality when `p > 1` since `(2/3)^p < 2/3` strictly!
    have hconv : ((klU1 lam + klU3 lam) / 2) ^ p ≤ ((klU1 lam) ^ p + (klU3 lam) ^ p) / 2 := by
      have h := (convexOn_rpow hp).2 (Set.mem_Ici.mpr hu1.le) (Set.mem_Ici.mpr hu3.le)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      simp only [smul_eq_mul] at h
      rw [show (1 / 2 : ℝ) * klU1 lam + (1 / 2 : ℝ) * klU3 lam = (klU1 lam + klU3 lam) / 2 by ring] at h
      linarith
    have h23_lt : (2 / 3 : ℝ) ^ p < 2 / 3 := by
      calc (2 / 3 : ℝ) ^ p < (2 / 3 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num) hp_gt
        _ = 2 / 3 := Real.rpow_one _
    have hpow_lt : ((klU1 lam + klU3 lam) / 3) ^ p < ((klU1 lam) ^ p + (klU3 lam) ^ p) / 3 := by
      have heq : (klU1 lam + klU3 lam) / 3 = (2 / 3 : ℝ) * ((klU1 lam + klU3 lam) / 2) := by ring
      rw [heq, Real.mul_rpow (by norm_num) (by positivity)]
      calc (2 / 3 : ℝ) ^ p * ((klU1 lam + klU3 lam) / 2) ^ p
          < (2 / 3 : ℝ) * ((klU1 lam + klU3 lam) / 2) ^ p :=
            mul_lt_mul_of_pos_right h23_lt (Real.rpow_pos_of_pos (by positivity) _)
        _ ≤ (2 / 3 : ℝ) * (((klU1 lam) ^ p + (klU3 lam) ^ p) / 2) :=
            mul_le_mul_of_nonneg_left hconv (by norm_num)
        _ = ((klU1 lam) ^ p + (klU3 lam) ^ p) / 3 := by ring
    have hpm_lt : (klU1 lam + klU3 lam) / 3 < (((klU1 lam) ^ p + (klU3 lam) ^ p) / 3) ^ (1 / p) := by
      calc (klU1 lam + klU3 lam) / 3
          = (((klU1 lam + klU3 lam) / 3) ^ p) ^ (1 / p) := by
            rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hp_pos.ne', Real.rpow_one]
        _ < (((klU1 lam) ^ p + (klU3 lam) ^ p) / 3) ^ (1 / p) :=
            Real.rpow_lt_rpow (Real.rpow_nonneg (by positivity) _) hpow_lt (by positivity)
    have h3ge : (1 : ℝ) ≤ (3 : ℝ) ^ s := by
      calc (1 : ℝ) = (3 : ℝ) ^ (0 : ℝ) := (Real.rpow_zero 3).symm
        _ ≤ (3 : ℝ) ^ s := Real.rpow_le_rpow_of_exponent_le (by norm_num) hs
    have hpos : 0 < (((klU1 lam) ^ p + (klU3 lam) ^ p) / 3) ^ (1 / p) := by positivity
    nlinarith

/-!
### 3B. Perron–Haar Super-Eigenvector Barrier & `λ_c = 3 / 2` Critical `L^∞` Growth (`Report AB`)
-/

/-- Fiber maximum `liftMax3` over the 3 lifts `r, r + 3^(m-2), r + 2 * 3^(m-2)`. -/
noncomputable def liftMax3 {m : ℕ} (hm : 2 ≤ m) (v : Fin (3 ^ (m - 1)) → ℝ)
    (r : Fin (3 ^ (m - 2))) : ℝ :=
  have hpow : 3 * 3 ^ (m - 2) = 3 ^ (m - 1) := by
    have : m - 2 + 1 = m - 1 := by omega
    rw [← this, pow_succ']
  max (v ⟨r.val, by have := r.isLt; omega⟩)
    (max (v ⟨r.val + 3 ^ (m - 2), by have := r.isLt; omega⟩)
         (v ⟨r.val + 2 * 3 ^ (m - 2), by have := r.isLt; omega⟩))

/-- Fiber `L²`-mean `liftL2Mean3` over the 3 lifts `r, r + 3^(m-2), r + 2 * 3^(m-2)`. -/
noncomputable def liftL2Mean3 {m : ℕ} (hm : 2 ≤ m) (v : Fin (3 ^ (m - 1)) → ℝ)
    (r : Fin (3 ^ (m - 2))) : ℝ :=
  have hpow : 3 * 3 ^ (m - 2) = 3 ^ (m - 1) := by
    have : m - 2 + 1 = m - 1 := by omega
    rw [← this, pow_succ']
  Real.sqrt ((1 / 3 : ℝ) *
    ((v ⟨r.val, by have := r.isLt; omega⟩) ^ 2 +
     (v ⟨r.val + 3 ^ (m - 2), by have := r.isLt; omega⟩) ^ 2 +
     (v ⟨r.val + 2 * 3 ^ (m - 2), by have := r.isLt; omega⟩) ^ 2))

/-- Homogeneous fiber-max operator `R_max^{(m)}(λ) v = K_λ (liftMax3 v)` on `Fin (3 ^ (m - 1))`. -/
noncomputable def taoRMaxOp {m : ℕ} (hm : 2 ≤ m) (lam : ℝ) (v : Fin (3 ^ (m - 1)) → ℝ) :
    Fin (3 ^ (m - 1)) → ℝ :=
  taoNormStepLam hm lam (liftMax3 hm v)

/-- Homogeneous fiber-`L²` operator `M_m(λ) v = K_λ (liftL2Mean3 v)` on `Fin (3 ^ (m - 1))`. -/
noncomputable def taoL2MeanOp {m : ℕ} (hm : 2 ≤ m) (lam : ℝ) (v : Fin (3 ^ (m - 1)) → ℝ) :
    Fin (3 ^ (m - 1)) → ℝ :=
  taoNormStepLam hm lam (liftL2Mean3 hm v)

/-- Helper: `taoHaarAvg (taoLiftMean3 hm v) = taoHaarAvg v`. -/
theorem taoHaarAvg_taoLiftMean3 {m : ℕ} (hm : 2 ≤ m) (v : Fin (3 ^ (m - 1)) → ℝ) :
    taoHaarAvg (taoLiftMean3 hm v) = taoHaarAvg v := by
  have hpow : 3 * 3 ^ (m - 2) = 3 ^ (m - 1) := three_mul_pow_sub_two_ws hm
  let e : Fin (3 ^ (m - 2)) × Fin 3 ≃ Fin (3 ^ (m - 1)) :=
    { toFun := fun p => ⟨p.1.val + p.2.val * 3 ^ (m - 2), by have := p.1.isLt; have := p.2.isLt; nlinarith⟩
      invFun := fun i => (⟨i.val % 3 ^ (m - 2), Nat.mod_lt _ (three_pow_pos_ws _)⟩,
        ⟨i.val / 3 ^ (m - 2), (Nat.div_lt_iff_lt_mul (three_pow_pos_ws _)).mpr (by have := i.isLt; nlinarith)⟩)
      left_inv := fun ⟨r, s⟩ => by
        ext <;> dsimp only
        · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt]
        · rw [Nat.add_mul_div_right _ _ (three_pow_pos_ws _), Nat.div_eq_of_lt r.isLt, zero_add]
      right_inv := fun i => by ext; dsimp only; have := Nat.div_add_mod i.val (3 ^ (m - 2)); linarith }
  have hsum : ∑ i : Fin (3 ^ (m - 1)), v i = 3 * ∑ r : Fin (3 ^ (m - 2)), taoLiftMean3 hm v r := by
    rw [← Fintype.sum_equiv e _ _ (fun _ => rfl), Fintype.sum_prod_type, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro r _
    rw [Fin.sum_univ_three]
    dsimp only [e, Equiv.coe_fn_mk, taoLiftMean3]
    have h0 : (⟨r.val + (0 : Fin 3).val * 3 ^ (m - 2), by have := r.isLt; simp; omega⟩ : Fin (3 ^ (m - 1))) =
        ⟨r.val, by have := r.isLt; omega⟩ := Fin.ext (by simp)
    have h1 : (⟨r.val + (1 : Fin 3).val * 3 ^ (m - 2), by have := r.isLt; simp; omega⟩ : Fin (3 ^ (m - 1))) =
        ⟨r.val + 3 ^ (m - 2), by have := r.isLt; omega⟩ := Fin.ext (by simp)
    have h2 : (⟨r.val + (2 : Fin 3).val * 3 ^ (m - 2), by have := r.isLt; simp; omega⟩ : Fin (3 ^ (m - 1))) =
        ⟨r.val + 2 * 3 ^ (m - 2), by have := r.isLt; omega⟩ := rfl
    rw [h0, h1, h2]; ring
  unfold taoHaarAvg
  have hpowR : ((3 ^ (m - 1) : ℕ) : ℝ) = 3 * ((3 ^ (m - 2) : ℕ) : ℝ) := by exact_mod_cast hpow.symm
  rw [hsum, hpowR]
  have hne : ((3 ^ (m - 2) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (three_pow_pos_ws _).ne'
  field_simp [hne]

/-- Helper: no strictly positive function `w : Fin (3 ^ (m - 2)) → ℝ` (`m ≥ 2`, `lam > 1`)
can satisfy `taoNormStepLam hm lam w = lift3 w`! -/
private lemma taoNormStepLam_ne_lift3_pos {lam : ℝ} (hlam : 1 < lam) :
    ∀ m : ℕ, (hm : 2 ≤ m) → ∀ w : Fin (3 ^ (m - 2)) → ℝ, (∀ r, 0 < w r) →
      taoNormStepLam hm lam w ≠ fun i : Fin (3 ^ (m - 1)) =>
        lift3 w ⟨i.val, by have := i.isLt; rw [show m - 2 + 1 = m - 1 by omega]; exact this⟩ := by
  intro m
  induction m with
  | zero => intro hm; omega
  | succ n ih =>
    intro hm w hw heq
    cases n with
    | zero => omega
    | succ t =>
      cases t with
      | zero =>
        -- Base case `m = 2`: `w` is a positive constant `c = w 0` on `Fin 1`, so `lift3 w = const c`,
        -- whereas `(K_λ w)(1) = λ^{-2} (K_λ w)(0) < (K_λ w)(0)`!
        set g := taoNormStepLam (by decide : 2 ≤ 2) lam w
        have hspec1 := taoResolventLam_spec hlam (by decide : 1 ≤ 2) (taoNormBranchLam (by decide : 2 ≤ 2) lam w) ⟨1, by decide⟩
        change g ⟨1, by decide⟩ - lam ^ (-2 : ℝ) * g (taoNext4 2 ⟨1, by decide⟩) =
            taoNormBranchLam (by decide : 2 ≤ 2) lam w ⟨1, by decide⟩ at hspec1
        have hbr1 : taoNormBranchLam (by decide : 2 ≤ 2) lam w ⟨1, by decide⟩ = 0 := by
          unfold taoNormBranchLam; simp
        have hg1 : g ⟨1, by decide⟩ = w 0 := by
          have := congrFun heq ⟨1, by decide⟩; simpa [g, lift3] using this
        have hgn : g (taoNext4 2 ⟨1, by decide⟩) = w 0 := by
          have := congrFun heq (taoNext4 2 ⟨1, by decide⟩)
          simpa [g, lift3, Nat.mod_one] using this
        rw [hbr1, hg1, hgn] at hspec1
        have hq_lt1 : lam ^ (-2 : ℝ) < 1 := by
          calc lam ^ (-2 : ℝ) < lam ^ (0 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt hlam (by norm_num)
            _ = 1 := Real.rpow_zero lam
        have hw0 : 0 < w 0 := hw 0
        nlinarith
      | succ u =>
        -- Inductive step `m = u + 3 ≥ 3`: apply `taoNormStepLam` resolvent equation on `i = 3 q + 2`
        -- and `i + 3^(u + 1)` to show `w` is constant on every top fiber `mod 3^u`, i.e., `w = lift3 w₀`,
        -- then apply `ih` to `w₀`!
        have hm3 : 2 ≤ u + 3 := by omega
        have hm2 : 2 ≤ u + 2 := by omega
        have hpow : 3 * 3 ^ (u + 1) = 3 ^ (u + 2) := (pow_succ' 3 (u + 1)).symm
        have hpow_u : 3 * 3 ^ u = 3 ^ (u + 1) := (pow_succ' 3 u).symm
        -- First show `w` is periodic mod `3^u`: for all `q < 3^u` and `s ∈ {0, 1, 2}`, `w(r3(3q+2)) = w(r3(3q+2 + s*3^(u+1)))`
        have hper_w : ∀ r : Fin (3 ^ (u + 1)),
            w r = w ⟨r.val % 3 ^ u, lt_trans (Nat.mod_lt _ (three_pow_pos_ws u))
              (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self u))⟩ := by
          -- Show `w(r + 3^u) = w(r)` for every `r < 2 * 3^u` via `i = 3 q + 2` where `r3 (u+3) i = r`!
          have hstep_w : ∀ x : Fin (3 ^ (u + 1)),
              w x = w ⟨(x.val + 2 * 3 ^ u) % 3 ^ (u + 1), Nat.mod_lt _ (three_pow_pos_ws _)⟩ := by
            intro x
            -- Choose `q : Fin (3 ^ (u + 1))` with `taoR3Equiv (u + 3) q = x`
            set q : Fin (3 ^ (u + 1)) := (taoR3Equiv (u + 3)).symm x
            have hq_spec : r3 (u + 3) (3 * q.val + 2) = x.val := by
              have h := congrArg Fin.val ((taoR3Equiv (u + 3)).apply_symm_apply x)
              exact h
            -- Compare `i₀ = (3*q + 2) % 3^(u+1)` and `i₁ = i₀ + 3^(u+1)` in `Fin (3^(u+2))`!
            -- Even simpler: let `j := 3 * q + 2` (`j < 3^(u+2)`), and `j' := (j + 3^(u+1)) % 3^(u+2)`!
            let j : Fin (3 ^ (u + 2)) := ⟨3 * q.val + 2, by have := q.isLt; nlinarith [hpow]⟩
            let j' : Fin (3 ^ (u + 2)) := ⟨(j.val + 3 ^ (u + 1)) % 3 ^ (u + 2), Nat.mod_lt _ (three_pow_pos_ws _)⟩
            have hj_mod : j.val % 3 ^ (u + 1) = j'.val % 3 ^ (u + 1) := by
              dsimp only [j']
              have hdvd : 3 ^ (u + 1) ∣ 3 ^ (u + 2) := Nat.pow_dvd_pow 3 (Nat.le_succ _)
              rw [Nat.mod_mod_of_dvd _ hdvd, Nat.add_mod_right]
            -- Since `g = lift3 w`, `g j = g j'` and `g (taoNext4 j) = g (taoNext4 j')`!
            have hg_eq : taoNormStepLam hm3 lam w j = taoNormStepLam hm3 lam w j' := by
              rw [heq]; dsimp only [lift3]; congr 1; exact Fin.ext hj_mod
            have hgn_eq : taoNormStepLam hm3 lam w (taoNext4 (u + 3) j) =
                taoNormStepLam hm3 lam w (taoNext4 (u + 3) j') := by
              rw [heq]; dsimp only [lift3]; congr 1; apply Fin.ext
              dsimp only [taoNext4, next4]
              have hdvd : 3 ^ (u + 1) ∣ 3 ^ (u + 2) := Nat.pow_dvd_pow 3 (Nat.le_succ _)
              change (4 * j.val + 2) % 3 ^ (u + 2) % 3 ^ (u + 1) =
                  (4 * j'.val + 2) % 3 ^ (u + 2) % 3 ^ (u + 1)
              rw [Nat.mod_mod_of_dvd _ hdvd, Nat.mod_mod_of_dvd _ hdvd,
                  Nat.add_mod, Nat.mul_mod, Nat.add_mod (4 * j'.val), Nat.mul_mod 4, hj_mod]
            have hbr_eq : taoNormBranchLam hm3 lam w j = taoNormBranchLam hm3 lam w j' := by
              have h1 := taoResolventLam_spec hlam (by omega : 1 ≤ u + 3) (taoNormBranchLam hm3 lam w) j
              have h2 := taoResolventLam_spec hlam (by omega : 1 ≤ u + 3) (taoNormBranchLam hm3 lam w) j'
              change taoNormStepLam hm3 lam w j - lam ^ (-2 : ℝ) * taoNormStepLam hm3 lam w (taoNext4 (u + 3) j) = _ at h1
              change taoNormStepLam hm3 lam w j' - lam ^ (-2 : ℝ) * taoNormStepLam hm3 lam w (taoNext4 (u + 3) j') = _ at h2
              rw [hg_eq, hgn_eq] at h1
              exact h1.symm.trans h2
            -- Evaluate `taoNormBranchLam` at `j` and `j'` (both are `≡ 2 mod 3`!)
            have hj3 : j.val % 3 = 2 := by dsimp only [j]; omega
            have hj'3 : j'.val % 3 = 2 := by
              have h3dvd : 3 ∣ 3 ^ (u + 1) := ⟨3 ^ u, hpow_u.symm⟩
              rw [← Nat.mod_mod_of_dvd j'.val h3dvd, ← hj_mod, Nat.mod_mod_of_dvd j.val h3dvd, hj3]
            unfold taoNormBranchLam at hbr_eq
            simp only [hj3, hj'3, show ¬ ((2 : ℕ) = 0) by decide, ↓reduceIte, zero_add] at hbr_eq
            have hw3_ne : 3 * (lam - 1) / lam ≠ 0 := by
              have : 0 < lam - 1 := by linarith
              have : 0 < lam := by linarith
              positivity
            have hw_eq := mul_left_cancel₀ hw3_ne hbr_eq
            have hr3_j : (⟨r3 (u + 3) j.val, r3_lt (u + 3) j.val⟩ : Fin (3 ^ (u + 1))) = x :=
              Fin.ext hq_spec
            have hr3_j' : (⟨r3 (u + 3) j'.val, r3_lt (u + 3) j'.val⟩ : Fin (3 ^ (u + 1))) =
                ⟨(x.val + 2 * 3 ^ u) % 3 ^ (u + 1), Nat.mod_lt _ (three_pow_pos_ws _)⟩ := by
              apply Fin.ext
              dsimp only [r3, j']
              rw [show u + 3 - 2 = u + 1 by omega]
              have hdiv_j' : ((j.val + 3 ^ (u + 1)) % 3 ^ (u + 2)) / 3 =
                  ((j.val + 3 ^ (u + 1)) / 3) % 3 ^ (u + 1) := div_three_mod_pow (u + 1) _
              rw [hdiv_j']
              have hdiv_sum : (j.val + 3 ^ (u + 1)) / 3 = q.val + 3 ^ u := by
                dsimp only [j]
                have hnum : 3 * q.val + 2 + 3 ^ (u + 1) = 2 + 3 * (q.val + 3 ^ u) := by
                  linarith [hpow_u]
                rw [hnum, Nat.add_mul_div_left _ _ (by decide : 0 < 3)]
                norm_num
              rw [hdiv_sum, Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
              have harg : 2 * (q.val + 3 ^ u) + 1 = (2 * q.val + 1) + 2 * 3 ^ u := by ring
              rw [harg, Nat.add_mod, show (2 * q.val + 1) % 3 ^ (u + 1) = x.val by
                have hq' := hq_spec; unfold r3 at hq'
                have hd : (3 * q.val + 2) / 3 = q.val := by omega
                rw [hd, show u + 3 - 2 = u + 1 by omega] at hq'; exact hq']
              rw [Nat.add_mod_mod]
            rw [hr3_j, hr3_j'] at hw_eq
            exact hw_eq
          -- Iterating `x ↦ (x + 2 * 3^u) % 3^(u+1)` proves `w(r) = w(r % 3^u)` for all `r`!
          intro r
          have hstep2 : ∀ x : Fin (3 ^ (u + 1)),
              w x = w ⟨(x.val + 3 ^ u) % 3 ^ (u + 1), Nat.mod_lt _ (three_pow_pos_ws _)⟩ := by
            intro x
            rw [hstep_w x, hstep_w ⟨(x.val + 2 * 3 ^ u) % 3 ^ (u + 1), Nat.mod_lt _ (three_pow_pos_ws _)⟩]
            congr 1; apply Fin.ext; dsimp only
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            have harg : x.val + 2 * 3 ^ u + 2 * 3 ^ u = (x.val + 3 ^ u) + 3 ^ (u + 1) := by
              linarith [hpow_u]
            rw [harg, Nat.add_mod_right]
          have hdiv_lt : r.val / 3 ^ u < 3 :=
            (Nat.div_lt_iff_lt_mul (three_pow_pos_ws u)).mpr (by have := r.isLt; nlinarith [hpow_u])
          have hdecomp : r.val = r.val % 3 ^ u + (r.val / 3 ^ u) * 3 ^ u := by
            have := Nat.div_add_mod r.val (3 ^ u); linarith
          set r0 : Fin (3 ^ (u + 1)) := ⟨r.val % 3 ^ u, lt_trans (Nat.mod_lt _ (three_pow_pos_ws u))
            (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self u))⟩
          have hcases : r.val / 3 ^ u = 0 ∨ r.val / 3 ^ u = 1 ∨ r.val / 3 ^ u = 2 :=
            (by intro d (hd : d < 3); omega : ∀ d < 3, d = 0 ∨ d = 1 ∨ d = 2) _ hdiv_lt
          rcases hcases with h0 | h1 | h2
          · congr 1; exact Fin.ext (by dsimp only [r0]; rw [hdecomp, h0]; simp)
          · have hr_eq : r = ⟨(r0.val + 3 ^ u) % 3 ^ (u + 1), Nat.mod_lt _ (three_pow_pos_ws _)⟩ := by
              apply Fin.ext; dsimp only [r0]
              have hlt : r.val % 3 ^ u + 3 ^ u < 3 ^ (u + 1) := by
                have := r.isLt; rw [hdecomp, h1] at this; linarith
              rw [Nat.mod_eq_of_lt hlt]
              rw [h1, one_mul] at hdecomp
              exact hdecomp
            rw [hr_eq, ← hstep2 r0]
          · have hr_eq : r = ⟨(r0.val + 2 * 3 ^ u) % 3 ^ (u + 1), Nat.mod_lt _ (three_pow_pos_ws _)⟩ := by
              apply Fin.ext; dsimp only [r0]
              have hlt : r.val % 3 ^ u + 2 * 3 ^ u < 3 ^ (u + 1) := by
                have := r.isLt; rw [hdecomp, h2] at this; linarith
              rw [Nat.mod_eq_of_lt hlt]
              rw [h2] at hdecomp
              exact hdecomp
            rw [hr_eq, ← hstep_w r0]
        -- Define `w₀ : Fin (3 ^ u) → ℝ` with `w = lift3 w₀`, then `K_λ w₀ = lift3 w₀` contradicts `ih`!
        let w₀ : Fin (3 ^ u) → ℝ := fun r => w ⟨r.val, lt_trans r.isLt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self u))⟩
        have hw₀_pos : ∀ r, 0 < w₀ r := fun r => hw _
        have hw_lift : w = lift3 w₀ := by funext r; exact hper_w r
        have heq_prev : taoNormStepLam hm2 lam w₀ = lift3 w₀ := by
          have hcomm := taoNormStepLam_lift3 hlam hm2 w₀
          rw [← hw_lift] at hcomm
          funext r
          have hi := congrFun (hcomm.symm.trans heq) ⟨r.val, lt_trans r.isLt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self (u + 1)))⟩
          dsimp only [lift3] at hi
          have hr1 : (⟨r.val % 3 ^ (u + 2 - 1), Nat.mod_lt _ (three_pow_pos_ws _)⟩ : Fin (3 ^ (u + 2 - 1))) = r :=
            Fin.ext (Nat.mod_eq_of_lt r.isLt)
          have hr2 : (⟨r.val % 3 ^ (u + 1 + 1 + 1 - 2), Nat.mod_lt _ (three_pow_pos_ws _)⟩ : Fin (3 ^ (u + 1 + 1 + 1 - 2))) = r :=
            Fin.ext (Nat.mod_eq_of_lt r.isLt)
          rw [hr1, hr2] at hi
          rw [hi, hw_lift]
        exact ih hm2 w₀ hw₀_pos heq_prev

/-- **General 3-Line Perron–Haar Super-Eigenvector Barrier (`Report AB` `[AB1-3]`/`[AB2-2]`)**:
for EVERY `m ≥ 2`, EVERY `lam > 1`, EVERY `ρ ≤ 1`, and ANY fiber-dominating operator `Φ` whose
equality with `taoLiftMean3` forces fiber-constancy, there exists NO strictly positive
super-eigenvector `v > 0` with `K_λ (Φ v) ≤ ρ * v`! -/
theorem perron_haar_barrier_general {m : ℕ} (hm : 2 ≤ m) {lam ρ : ℝ} (hlam : 1 < lam) (hρ : ρ ≤ 1)
    (Φ : (Fin (3 ^ (m - 1)) → ℝ) → (Fin (3 ^ (m - 2)) → ℝ))
    (hdom : ∀ v : Fin (3 ^ (m - 1)) → ℝ, (∀ i, 0 < v i) → ∀ r, taoLiftMean3 hm v r ≤ Φ v r)
    (hstrict : ∀ v : Fin (3 ^ (m - 1)) → ℝ, (∀ i, 0 < v i) →
      (∀ r, Φ v r = taoLiftMean3 hm v r) →
      ∀ i : Fin (3 ^ (m - 1)), v i = taoLiftMean3 hm v ⟨i.val % 3 ^ (m - 2), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩)
    (v : Fin (3 ^ (m - 1)) → ℝ) (hv : ∀ i, 0 < v i) :
    ∃ i : Fin (3 ^ (m - 1)), ρ * v i < taoNormStepLam hm lam (Φ v) i := by
  by_contra hno
  push Not at hno
  -- `E[v] = E[taoLiftMean3 v] ≤ E[Φ v] = E[K_λ (Φ v)] ≤ ρ E[v] ≤ E[v]` forces all equalities!
  have hv_avg_pos : 0 < taoHaarAvg v := by
    unfold taoHaarAvg
    apply mul_pos (by positivity)
    exact Finset.sum_pos (fun i _ => hv i) ⟨⟨0, three_pow_pos_ws _⟩, Finset.mem_univ _⟩
  have hle_mean : taoHaarAvg (taoLiftMean3 hm v) ≤ taoHaarAvg (Φ v) := by
    unfold taoHaarAvg
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => hdom v hv r) (by positivity)
  have hle_rho : taoHaarAvg (taoNormStepLam hm lam (Φ v)) ≤ ρ * taoHaarAvg v := by
    unfold taoHaarAvg
    rw [mul_left_comm, Finset.mul_sum _ _ ρ]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hno i) (by positivity)
  rw [taoHaarAvg_taoLiftMean3 hm v] at hle_mean
  rw [taoHaarAvg_taoNormStepLam hlam hm (Φ v)] at hle_rho
  have hρ_eq : ρ = 1 := by nlinarith
  subst hρ_eq
  simp only [one_mul] at hno hle_rho
  have havg_eq : taoHaarAvg (Φ v) = taoHaarAvg (taoLiftMean3 hm v) := by
    rw [taoHaarAvg_taoLiftMean3 hm v]; linarith
  -- Equality of averages with `taoLiftMean3 ≤ Φ` forces pointwise equality `Φ v = taoLiftMean3 hm v`!
  have hΦ_eq : ∀ r, Φ v r = taoLiftMean3 hm v r := by
    intro r
    by_contra hne
    have hlt : taoLiftMean3 hm v r < Φ v r := lt_of_le_of_ne (hdom v hv r) (Ne.symm hne)
    have hsum_lt : ∑ x : Fin (3 ^ (m - 2)), taoLiftMean3 hm v x < ∑ x : Fin (3 ^ (m - 2)), Φ v x :=
      Finset.sum_lt_sum (fun x _ => hdom v hv x) ⟨r, Finset.mem_univ r, hlt⟩
    unfold taoHaarAvg at havg_eq
    have hpos : (0 : ℝ) < 1 / ((3 ^ (m - 2) : ℕ) : ℝ) := by positivity
    nlinarith [mul_lt_mul_of_pos_left hsum_lt hpos]
  -- Similarly `K_λ (Φ v) ≤ v` with equal Haar means forces `K_λ (Φ v) = v`!
  have hK_eq : taoNormStepLam hm lam (Φ v) = v := by
    funext i
    by_contra hne
    have hlt : taoNormStepLam hm lam (Φ v) i < v i := lt_of_le_of_ne (hno i) hne
    have hsum_lt : ∑ x : Fin (3 ^ (m - 1)), taoNormStepLam hm lam (Φ v) x < ∑ x : Fin (3 ^ (m - 1)), v x :=
      Finset.sum_lt_sum (fun x _ => hno x) ⟨i, Finset.mem_univ i, hlt⟩
    have hmean_eq : taoHaarAvg (taoNormStepLam hm lam (Φ v)) = taoHaarAvg v := by
      rw [taoHaarAvg_taoNormStepLam hlam hm, havg_eq, taoHaarAvg_taoLiftMean3 hm v]
    unfold taoHaarAvg at hmean_eq
    have hpos : (0 : ℝ) < 1 / ((3 ^ (m - 1) : ℕ) : ℝ) := by positivity
    nlinarith [mul_lt_mul_of_pos_left hsum_lt hpos]
  -- Now `w := taoLiftMean3 hm v` is strictly positive and satisfies `K_λ w = lift3 w`, contradicting `taoNormStepLam_ne_lift3_pos`!
  set w := taoLiftMean3 hm v
  have hw_pos : ∀ r, 0 < w r := by
    intro r; dsimp only [w]; unfold taoLiftMean3
    have := hv ⟨r.val, by have := r.isLt; have := three_mul_pow_sub_two_ws hm; omega⟩
    have := hv ⟨r.val + 3 ^ (m - 2), by have := r.isLt; have := three_mul_pow_sub_two_ws hm; omega⟩
    have := hv ⟨r.val + 2 * 3 ^ (m - 2), by have := r.isLt; have := three_mul_pow_sub_two_ws hm; omega⟩
    linarith
  have hΦ_fun : Φ v = w := funext hΦ_eq
  rw [hΦ_fun] at hK_eq
  have hv_lift : v = fun i : Fin (3 ^ (m - 1)) =>
      lift3 w ⟨i.val, by have := i.isLt; rw [show m - 2 + 1 = m - 1 by omega]; exact this⟩ :=
    funext (hstrict v hv hΦ_eq)
  rw [hv_lift] at hK_eq
  exact taoNormStepLam_ne_lift3_pos hlam m hm w hw_pos hK_eq

/-- **Perron–Haar Barrier Corollary 1 (`R_max^{(m)}`)**:
for EVERY `m ≥ 2`, `lam > 1`, `ρ ≤ 1`, and `v > 0`, `∃ i, ρ * v i < taoRMaxOp hm lam v i`! -/
theorem perron_haar_barrier_RMax {m : ℕ} (hm : 2 ≤ m) {lam ρ : ℝ} (hlam : 1 < lam) (hρ : ρ ≤ 1)
    (v : Fin (3 ^ (m - 1)) → ℝ) (hv : ∀ i, 0 < v i) :
    ∃ i : Fin (3 ^ (m - 1)), ρ * v i < taoRMaxOp hm lam v i := by
  apply perron_haar_barrier_general hm hlam hρ (liftMax3 hm)
  · intro u _ r
    have hpow : 3 * 3 ^ (m - 2) = 3 ^ (m - 1) := three_mul_pow_sub_two_ws hm
    unfold taoLiftMean3 liftMax3
    set a := u ⟨r.val, by have := r.isLt; omega⟩
    set b := u ⟨r.val + 3 ^ (m - 2), by have := r.isLt; omega⟩
    set c := u ⟨r.val + 2 * 3 ^ (m - 2), by have := r.isLt; omega⟩
    change (1 / 3 : ℝ) * (a + b + c) ≤ max a (max b c)
    linarith [le_max_left a (max b c),
      le_trans (le_max_left b c) (le_max_right a (max b c)),
      le_trans (le_max_right b c) (le_max_right a (max b c))]
  · intro u _ heq i
    have hpow : 3 * 3 ^ (m - 2) = 3 ^ (m - 1) := three_mul_pow_sub_two_ws hm
    set r : Fin (3 ^ (m - 2)) := ⟨i.val % 3 ^ (m - 2), Nat.mod_lt _ (three_pow_pos_ws _)⟩
    have hr := heq r
    unfold liftMax3 taoLiftMean3 at hr
    set a := u ⟨r.val, by have := r.isLt; omega⟩
    set b := u ⟨r.val + 3 ^ (m - 2), by have := r.isLt; omega⟩
    set c := u ⟨r.val + 2 * 3 ^ (m - 2), by have := r.isLt; omega⟩
    have ha : a ≤ max a (max b c) := le_max_left _ _
    have hb : b ≤ max a (max b c) := le_trans (le_max_left _ _) (le_max_right _ _)
    have hc : c ≤ max a (max b c) := le_trans (le_max_right _ _) (le_max_right _ _)
    have habc : a = b ∧ b = c := by constructor <;> linarith
    have hdiv_lt : i.val / 3 ^ (m - 2) < 3 :=
      (Nat.div_lt_iff_lt_mul (three_pow_pos_ws _)).mpr (by have := i.isLt; nlinarith)
    have hdecomp : i.val = r.val + (i.val / 3 ^ (m - 2)) * 3 ^ (m - 2) := by
      dsimp only [r]; have := Nat.div_add_mod i.val (3 ^ (m - 2)); linarith
    have hcases : i.val / 3 ^ (m - 2) = 0 ∨ i.val / 3 ^ (m - 2) = 1 ∨ i.val / 3 ^ (m - 2) = 2 :=
      (by intro d (hd : d < 3); omega : ∀ d < 3, d = 0 ∨ d = 1 ∨ d = 2) _ hdiv_lt
    change u i = (1 / 3 : ℝ) * (a + b + c)
    rcases hcases with h0 | h1 | h2
    · have hi : i = ⟨r.val, by have := r.isLt; omega⟩ := Fin.ext (by rw [hdecomp, h0]; simp)
      rw [hi]; change a = (1 / 3 : ℝ) * (a + b + c); linarith
    · have hi : i = ⟨r.val + 3 ^ (m - 2), by have := r.isLt; omega⟩ := Fin.ext (by rw [hdecomp, h1]; simp)
      rw [hi]; change b = (1 / 3 : ℝ) * (a + b + c); linarith
    · have hi : i = ⟨r.val + 2 * 3 ^ (m - 2), by have := r.isLt; omega⟩ := Fin.ext (by rw [hdecomp, h2])
      rw [hi]; change c = (1 / 3 : ℝ) * (a + b + c); linarith
  · exact hv

/-- **Perron–Haar Barrier Corollary 2 (Fiber-`L²` `M_m`)**:
for EVERY `m ≥ 2`, `lam > 1`, `ρ ≤ 1`, and `v > 0`, `∃ i, ρ * v i < taoL2MeanOp hm lam v i`! -/
theorem perron_haar_barrier_L2Mean {m : ℕ} (hm : 2 ≤ m) {lam ρ : ℝ} (hlam : 1 < lam) (hρ : ρ ≤ 1)
    (v : Fin (3 ^ (m - 1)) → ℝ) (hv : ∀ i, 0 < v i) :
    ∃ i : Fin (3 ^ (m - 1)), ρ * v i < taoL2MeanOp hm lam v i := by
  apply perron_haar_barrier_general hm hlam hρ (liftL2Mean3 hm)
  · intro u _ r
    have hpow : 3 * 3 ^ (m - 2) = 3 ^ (m - 1) := three_mul_pow_sub_two_ws hm
    unfold taoLiftMean3 liftL2Mean3
    set a := u ⟨r.val, by have := r.isLt; omega⟩
    set b := u ⟨r.val + 3 ^ (m - 2), by have := r.isLt; omega⟩
    set c := u ⟨r.val + 2 * 3 ^ (m - 2), by have := r.isLt; omega⟩
    change (1 / 3 : ℝ) * (a + b + c) ≤ Real.sqrt ((1 / 3 : ℝ) * (a ^ 2 + b ^ 2 + c ^ 2))
    apply Real.le_sqrt_of_sq_le
    nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (a - c)]
  · intro u hu heq i
    have hpow : 3 * 3 ^ (m - 2) = 3 ^ (m - 1) := three_mul_pow_sub_two_ws hm
    set r : Fin (3 ^ (m - 2)) := ⟨i.val % 3 ^ (m - 2), Nat.mod_lt _ (three_pow_pos_ws _)⟩
    have hr := heq r
    unfold liftL2Mean3 taoLiftMean3 at hr
    set a := u ⟨r.val, by have := r.isLt; omega⟩
    set b := u ⟨r.val + 3 ^ (m - 2), by have := r.isLt; omega⟩
    set c := u ⟨r.val + 2 * 3 ^ (m - 2), by have := r.isLt; omega⟩
    have hsq := congrArg (· ^ 2) hr
    rw [Real.sq_sqrt (by positivity)] at hsq
    have hdiff : (a - b) ^ 2 + (b - c) ^ 2 + (a - c) ^ 2 = 0 := by linarith
    have hab : a = b := by nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (a - c)]
    have hbc : b = c := by nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (a - c)]
    have hdiv_lt : i.val / 3 ^ (m - 2) < 3 :=
      (Nat.div_lt_iff_lt_mul (three_pow_pos_ws _)).mpr (by have := i.isLt; nlinarith)
    have hdecomp : i.val = r.val + (i.val / 3 ^ (m - 2)) * 3 ^ (m - 2) := by
      dsimp only [r]; have := Nat.div_add_mod i.val (3 ^ (m - 2)); linarith
    have hcases : i.val / 3 ^ (m - 2) = 0 ∨ i.val / 3 ^ (m - 2) = 1 ∨ i.val / 3 ^ (m - 2) = 2 :=
      (by intro d (hd : d < 3); omega : ∀ d < 3, d = 0 ∨ d = 1 ∨ d = 2) _ hdiv_lt
    change u i = (1 / 3 : ℝ) * (a + b + c)
    rcases hcases with h0 | h1 | h2
    · have hi : i = ⟨r.val, by have := r.isLt; omega⟩ := Fin.ext (by rw [hdecomp, h0]; simp)
      rw [hi]; change a = (1 / 3 : ℝ) * (a + b + c); linarith
    · have hi : i = ⟨r.val + 3 ^ (m - 2), by have := r.isLt; omega⟩ := Fin.ext (by rw [hdecomp, h1]; simp)
      rw [hi]; change b = (1 / 3 : ℝ) * (a + b + c); linarith
    · have hi : i = ⟨r.val + 2 * 3 ^ (m - 2), by have := r.isLt; omega⟩ := Fin.ext (by rw [hdecomp, h2])
      rw [hi]; change c = (1 / 3 : ℝ) * (a + b + c); linarith
  · exact hv

/-- Exact hotspot `-1` recurrence for `taoNormDensityLam lam k` (`lam > 1`, `k ≥ 2`):
`h̃_k(-1) = λ^{-2} * h̃_k(-2) + (3 (λ - 1) / λ) * h̃_{k-1}(-1)`. -/
theorem taoNormDensityLam_hotspot_recurrence {lam : ℝ} (hlam : 1 < lam) {k : ℕ} (hk : 2 ≤ k) :
    taoNormDensityLam lam k ⟨3 ^ (k - 1) - 1, Nat.sub_lt (Nat.pow_pos (by decide)) (by decide)⟩ =
      lam ^ (-2 : ℝ) *
        taoNormDensityLam lam k ⟨3 ^ (k - 1) - 2, Nat.sub_lt (Nat.pow_pos (by decide)) (by decide)⟩ +
      (3 * (lam - 1) / lam) *
        taoNormDensityLam lam (k - 1) ⟨3 ^ (k - 1 - 1) - 1, Nat.sub_lt (Nat.pow_pos (by decide)) (by decide)⟩ := by
  have hpow : 3 * 3 ^ (k - 2) = 3 ^ (k - 1) := three_mul_pow_sub_two_ws hk
  have hge3 : 3 ≤ 3 ^ (k - 1) := by have := three_pow_pos_ws (k - 2); omega
  set iStar : Fin (3 ^ (k - 1)) := ⟨3 ^ (k - 1) - 1, Nat.sub_lt (three_pow_pos_ws _) (by decide)⟩
  have hrec := taoNormDensityLam_recurrence hlam hk iStar
  have hmod2 : iStar.val % 3 = 2 := by dsimp only [iStar]; omega
  have hnext : taoNext4 k iStar = ⟨3 ^ (k - 1) - 2, Nat.sub_lt (three_pow_pos_ws _) (by decide)⟩ := by
    apply Fin.ext; dsimp only [taoNext4, next4, iStar]
    have hrew : 4 * (3 ^ (k - 1) - 1) + 2 = (3 ^ (k - 1) - 2) + 3 * 3 ^ (k - 1) := by omega
    rw [hrew, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have hr3_eq : (⟨r3 k iStar.val, by
      have := r3_lt k iStar.val; rw [show k - 1 - 1 = k - 2 by omega]; exact this⟩ :
      Fin (3 ^ (k - 1 - 1))) =
      ⟨3 ^ (k - 1 - 1) - 1, Nat.sub_lt (three_pow_pos_ws _) (by decide)⟩ := by
    apply Fin.ext; dsimp only [r3, iStar]
    have hsub : k - 1 - 1 = k - 2 := by omega
    rw [hsub]
    have hpos2 : 1 ≤ 3 ^ (k - 2) := three_pow_pos_ws (k - 2)
    have hdiv : (3 ^ (k - 1) - 1) / 3 = 3 ^ (k - 2) - 1 := by omega
    rw [hdiv]
    have hrew : 2 * (3 ^ (k - 2) - 1) + 1 = (3 ^ (k - 2) - 1) + 3 ^ (k - 2) := by omega
    rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  rw [hnext, hr3_eq] at hrec
  simp only [hmod2, show ¬ ((2 : ℕ) = 0) by decide, ↓reduceIte, zero_add] at hrec
  exact hrec

/-- **Critical `λ_c = 3 / 2` Exact Hotspot Increment Identity (`Report AB` `[AB1]`)**:
`h̃_k(-1) - h̃_{k-1}(-1) = (4 / 9) * h̃_k(-2)` for EVERY `k ≥ 2`! -/
theorem taoNormDensityLam_three_halves_hotspot_diff {k : ℕ} (hk : 2 ≤ k) :
    taoNormDensityLam (3 / 2) k ⟨3 ^ (k - 1) - 1, Nat.sub_lt (Nat.pow_pos (by decide)) (by decide)⟩ -
      taoNormDensityLam (3 / 2) (k - 1) ⟨3 ^ (k - 1 - 1) - 1, Nat.sub_lt (Nat.pow_pos (by decide)) (by decide)⟩ =
      (4 / 9 : ℝ) *
        taoNormDensityLam (3 / 2) k ⟨3 ^ (k - 1) - 2, Nat.sub_lt (Nat.pow_pos (by decide)) (by decide)⟩ := by
  have hrec := taoNormDensityLam_hotspot_recurrence (by norm_num : (1 : ℝ) < 3 / 2) hk
  have h49 : ((3 / 2 : ℝ)) ^ (-2 : ℝ) = 4 / 9 := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3 / 2)]; norm_num
  have hw3 : 3 * ((3 / 2 : ℝ) - 1) / (3 / 2 : ℝ) = 1 := by norm_num
  rw [h49, hw3, one_mul] at hrec
  linarith

/-- **Critical `λ_c = 3 / 2` Exact Telescoping & Linear Growth Identity**:
`h̃_k(-1) = 1 + (4 / 9) * ∑_{j < k - 1} h̃_{j + 2}(-2)` (strictly increasing for all `k ≥ 2`,
and `1 + (4 / 9) * c * (k - 1) ≤ h̃_k(-1)` whenever `c ≤ h̃_{j + 2}(-2)` for all `j < k - 1`)! -/
theorem taoNormDensityLam_three_halves_hotspot_telescoping {k : ℕ} (hk : 1 ≤ k) :
    taoNormDensityLam (3 / 2) k ⟨3 ^ (k - 1) - 1, Nat.sub_lt (Nat.pow_pos (by decide)) (by decide)⟩ =
      1 + (4 / 9 : ℝ) * ∑ j ∈ Finset.range (k - 1),
        taoNormDensityLam (3 / 2) (j + 2) ⟨3 ^ (j + 1) - 2, Nat.sub_lt (Nat.pow_pos (by decide)) (by decide)⟩ := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  induction m with
  | zero =>
    simp only [Nat.add_sub_cancel, Finset.range_zero, Finset.sum_empty, mul_zero, add_zero]
    unfold taoNormDensityLam taoDensityLam; simp
  | succ r ih =>
    have hdiff := taoNormDensityLam_three_halves_hotspot_diff (k := r + 2) (by omega)
    have hih := ih (by omega)
    simp only [Nat.add_sub_cancel] at hih ⊢
    rw [Finset.sum_range_succ, mul_add]
    change taoNormDensityLam (3 / 2) (r + 2) ⟨3 ^ (r + 1) - 1, _⟩ = _
    have h0 : taoNormDensityLam (3 / 2) (r + 2)
        ⟨3 ^ (r + 2 - 1) - 1, Nat.sub_lt (Nat.pow_pos (by decide)) (by decide)⟩ =
        taoNormDensityLam (3 / 2) (r + 2) ⟨3 ^ (r + 1) - 1, Nat.sub_lt (Nat.pow_pos (by decide)) (by decide)⟩ := rfl
    have h1 : taoNormDensityLam (3 / 2) (r + 2 - 1)
        ⟨3 ^ (r + 2 - 1 - 1) - 1, Nat.sub_lt (Nat.pow_pos (by decide)) (by decide)⟩ =
        taoNormDensityLam (3 / 2) (r + 1) ⟨3 ^ r - 1, Nat.sub_lt (Nat.pow_pos (by decide)) (by decide)⟩ := rfl
    have h2 : taoNormDensityLam (3 / 2) (r + 2)
        ⟨3 ^ (r + 2 - 1) - 2, Nat.sub_lt (Nat.pow_pos (by decide)) (by decide)⟩ =
        taoNormDensityLam (3 / 2) (r + 2) ⟨3 ^ (r + 1) - 2, Nat.sub_lt (Nat.pow_pos (by decide)) (by decide)⟩ := rfl
    rw [h0, h1, h2] at hdiff
    linarith

/-- **Supercritical `λ > 3 / 2` Exponential `L^∞` Blowup**:
for EVERY `lam > 3 / 2` and EVERY `k ≥ 1`, `(3 * (lam - 1) / lam) ^ (k - 1) ≤ h̃_k(-1)`
with base `3 * (lam - 1) / lam > 1`! -/
theorem taoNormDensityLam_supercritical_hotspot_exp_blowup {lam : ℝ} (hlam : 3 / 2 < lam)
    {k : ℕ} (hk : 1 ≤ k) :
    (3 * (lam - 1) / lam) ^ (k - 1) ≤
      taoNormDensityLam lam k ⟨3 ^ (k - 1) - 1, Nat.sub_lt (Nat.pow_pos (by decide)) (by decide)⟩ := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hlam1 : 1 < lam := by linarith
  have hw3_nn : 0 ≤ 3 * (lam - 1) / lam := by
    have : 0 < lam - 1 := by linarith
    have : 0 < lam := by linarith
    positivity
  induction m with
  | zero =>
    simp only [Nat.add_sub_cancel, pow_zero]
    unfold taoNormDensityLam taoDensityLam; simp
  | succ r ih =>
    have hrec := taoNormDensityLam_hotspot_recurrence hlam1 (k := r + 2) (by omega)
    have hih := ih (by omega)
    have hpos : 0 ≤ lam ^ (-2 : ℝ) *
        taoNormDensityLam lam (r + 2) ⟨3 ^ (r + 2 - 1) - 2, Nat.sub_lt (Nat.pow_pos (by decide)) (by decide)⟩ :=
      mul_nonneg (Real.rpow_pos_of_pos (by linarith) _).le (taoNormDensityLam_pos hlam1 (by omega) _).le
    simp only [Nat.add_sub_cancel] at hih ⊢
    rw [pow_succ']
    change (3 * (lam - 1) / lam) * (3 * (lam - 1) / lam) ^ r ≤
      taoNormDensityLam lam (r + 2) ⟨3 ^ (r + 1) - 1, _⟩
    have h0 : taoNormDensityLam lam (r + 2)
        ⟨3 ^ (r + 2 - 1) - 1, Nat.sub_lt (Nat.pow_pos (by decide)) (by decide)⟩ =
        taoNormDensityLam lam (r + 2) ⟨3 ^ (r + 1) - 1, Nat.sub_lt (Nat.pow_pos (by decide)) (by decide)⟩ := rfl
    have hprev : taoNormDensityLam lam (r + 2 - 1)
        ⟨3 ^ (r + 2 - 1 - 1) - 1, Nat.sub_lt (Nat.pow_pos (by decide)) (by decide)⟩ =
        taoNormDensityLam lam (r + 1) ⟨3 ^ r - 1, Nat.sub_lt (Nat.pow_pos (by decide)) (by decide)⟩ := rfl
    rw [h0, hprev] at hrec
    have hmul := mul_le_mul_of_nonneg_left hih hw3_nn
    linarith

/-!
### 3C. Barrier 8 — 1-Step `-1` Double-Hit Harnack Barrier for `K_2` at `q > log 3 / log(32 / 9)` (`[AJ1]`)
-/

/-- The `3`-adic Harnack cone `ℋ(m_min, m_max)` on `Fin (3 ^ n) → ℝ`:
strictly positive mean-`1` functions whose sibling multipliers lie in `[m_min, m_max]` at every scale. -/
def InHarnackCone (m_min m_max : ℝ) {n : ℕ} (f : Fin (3 ^ n) → ℝ) : Prop :=
  (∀ i, 0 < f i) ∧
  haarMean f = 1 ∧
  ∀ r : Fin n, ∀ i : Fin (3 ^ (r.val + 1)),
    m_min * lift3 (projMod3 (Nat.le_of_lt r.isLt) f) i ≤ projMod3 (Nat.succ_le_of_lt r.isLt) f i ∧
    projMod3 (Nat.succ_le_of_lt r.isLt) f i ≤ m_max * lift3 (projMod3 (Nat.le_of_lt r.isLt) f) i

/-- Helper: explicit `q₀ : Fin (3 ^ n)` satisfying `(4 * q₀) % 3 ^ n = 3 ^ n - 1` (`n ≥ 1`). -/
def inv4NegOne (n : ℕ) : Fin (3 ^ n) :=
  ⟨if Even n then (3 ^ n - 1) / 4 else (3 * 3 ^ n - 1) / 4, by
    have hpos := three_pow_pos_ws n
    split_ifs <;> omega⟩

private lemma four_mul_inv4NegOne (n : ℕ) :
    (4 * (inv4NegOne n).val) % 3 ^ n = 3 ^ n - 1 := by
  have hmod4 : ∀ m : ℕ, 3 ^ m % 4 = if Even m then 1 else 3 := by
    intro m
    induction m with
    | zero => decide
    | succ k ih =>
      rw [pow_succ, Nat.mul_mod, ih]
      by_cases hk : Even k
      · have hnot : ¬ Even (k + 1) := by
          rcases hk with ⟨t, rfl⟩; rintro ⟨s, hs⟩; omega
        simp [hk, hnot]
      · have hev : Even (k + 1) := by
          rcases Nat.even_or_odd k with h | ⟨t, rfl⟩
          · exact absurd h hk
          · exact ⟨t + 1, by omega⟩
        simp [hk, hev]
  unfold inv4NegOne
  have h3pos : 1 ≤ 3 ^ n := three_pow_pos_ws n
  have hmn := hmod4 n
  by_cases hn_ev : Even n
  · simp only [hn_ev, ↓reduceIte] at hmn ⊢
    have h4mul : 4 * ((3 ^ n - 1) / 4) = 3 ^ n - 1 := by omega
    rw [h4mul, Nat.mod_eq_of_lt (by omega)]
  · simp only [hn_ev, ↓reduceIte] at hmn ⊢
    have h4mul : 4 * ((3 * 3 ^ n - 1) / 4) = (3 ^ n - 1) + 2 * 3 ^ n := by omega
    rw [h4mul, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]

/-- The `-1` double-hit intermediate point `y₀ = 3 * inv4NegOne n` on `Fin (3 ^ (n + 1))`:
simultaneously satisfies `y₀ % 3 = 0`, `r1(y₀) = -1`, AND `U₀(y₀) = -1`! -/
def doubleHitY0 (n : ℕ) : Fin (3 ^ (n + 1)) :=
  ⟨3 * (inv4NegOne n).val, by have := (inv4NegOne n).isLt; rw [pow_succ']; nlinarith⟩

/-- The `1 mod 3` `U₀`-preimage `y₁ = U₀⁻¹(y₀)` on `Fin (3 ^ (n + 1))`:
has `y₁ % 3 = 1` (`B = 0`), forcing `(K_2 f)(y₁) = (9/32) f(-1) + (1/64) (K_2 f)(-2)`! -/
noncomputable def doubleHitY1 (n : ℕ) : Fin (3 ^ (n + 1)) :=
  (taoNext4Equiv (k := n + 2) (by omega)).symm (doubleHitY0 n)

/-- **Barrier 8A — Exact `-1` Double-Hit Pointwise Identity (`[AJ1]`)**:
for EVERY `n ≥ 1` and EVERY `f : Fin (3 ^ n) → ℝ`,
`(K_2 f)(y₁) = (9 / 32) * f(-1) + (1 / 64) * (K_2 f)(-2)`! -/
theorem taoNormStepLam_two_doubleHit_exact {n : ℕ} (hn : 1 ≤ n) (f : Fin (3 ^ n) → ℝ) :
    taoNormStepLam (by omega : 2 ≤ n + 2) 2 f (doubleHitY1 n) =
      (9 / 32 : ℝ) * f ⟨3 ^ n - 1, Nat.sub_lt (Nat.pow_pos (by decide)) (by decide)⟩ +
      (1 / 64 : ℝ) *
        taoNormStepLam (by omega : 2 ≤ n + 2) 2 f
          ⟨3 ^ (n + 1) - 2, Nat.sub_lt (Nat.pow_pos (by decide)) (by decide)⟩ := by
  set g := taoNormStepLam (by omega : 2 ≤ n + 2) 2 f
  have h2m2 : (2 : ℝ) ^ (-2 : ℝ) = 1 / 4 := two_rpow_neg_two
  have hspec : ∀ i : Fin (3 ^ (n + 1)),
      g i = (1 / 4 : ℝ) * g (taoNext4 (n + 2) i) +
        taoNormBranchLam (by omega : 2 ≤ n + 2) 2 f i := fun i => by
    have h := taoResolventLam_spec (by norm_num : (1 : ℝ) < 2) (by omega : 1 ≤ n + 2)
      (taoNormBranchLam (by omega : 2 ≤ n + 2) 2 f) i
    rw [h2m2] at h
    change g i - (1 / 4 : ℝ) * g (taoNext4 (n + 2) i) = _ at h
    linarith
  have hpow : 3 ^ (n + 1) = 3 * 3 ^ n := pow_succ' 3 n
  have h3n_ge : 3 ≤ 3 ^ n := by
    calc 3 = 3 ^ 1 := (pow_one 3).symm
      _ ≤ 3 ^ n := Nat.pow_le_pow_right (by decide) hn
  -- 1. Evaluate at `y₁`: `taoNext4 (n + 2) y₁ = y₀`, and `y₁ % 3 = 1` so `B(y₁) = 0`!
  have hy1_next : taoNext4 (n + 2) (doubleHitY1 n) = doubleHitY0 n :=
    (taoNext4Equiv (k := n + 2) (by omega)).apply_symm_apply (doubleHitY0 n)
  have hy1_mod3 : (doubleHitY1 n).val % 3 = 1 := by
    have hv := congrArg Fin.val hy1_next
    dsimp only [taoNext4, next4, doubleHitY0] at hv
    have h3dvd : 3 ∣ 3 ^ (n + 1) := ⟨3 ^ n, hpow⟩
    have hm := congrArg (· % 3) hv
    change (4 * (doubleHitY1 n).val + 2) % 3 ^ (n + 1) % 3 = 3 * (inv4NegOne n).val % 3 at hm
    rw [Nat.mod_mod_of_dvd _ h3dvd] at hm
    omega
  have hgy1 : g (doubleHitY1 n) = (1 / 4 : ℝ) * g (doubleHitY0 n) := by
    have h := hspec (doubleHitY1 n)
    rw [hy1_next] at h
    unfold taoNormBranchLam at h
    simp only [hy1_mod3, show ¬ ((1 : ℕ) = 0) by decide, show ¬ ((1 : ℕ) = 2) by decide,
      ↓reduceIte, add_zero] at h
    exact h
  -- 2. Evaluate at `y₀`: `y₀ % 3 = 0`, `r1(y₀) = -1`, `taoNext4(y₀) = -1`!
  set iStar : Fin (3 ^ (n + 1)) := ⟨3 ^ (n + 1) - 1, Nat.sub_lt (three_pow_pos_ws _) (by decide)⟩
  have hy0_mod3 : (doubleHitY0 n).val % 3 = 0 := Nat.mul_mod_right 3 _
  have hy0_r1 : r1 (n + 2) (doubleHitY0 n).val = 3 ^ n - 1 := by
    unfold r1 doubleHitY0
    rw [show n + 2 - 2 = n by omega, Nat.mul_div_right _ (by decide : 0 < 3)]
    exact four_mul_inv4NegOne n
  have hy0_next : taoNext4 (n + 2) (doubleHitY0 n) = iStar := by
    apply Fin.ext; dsimp only [taoNext4, next4, doubleHitY0, iStar]
    rw [show n + 2 - 1 = n + 1 by omega, hpow]
    have hq := four_mul_inv4NegOne n
    have hdiv := Nat.div_add_mod (4 * (inv4NegOne n).val) (3 ^ n)
    rw [hq] at hdiv
    set Q := 4 * (inv4NegOne n).val / 3 ^ n
    have h3 : 3 * (3 ^ n - 1) + 2 = 3 * 3 ^ n - 1 := by omega
    have hrew : 4 * (3 * (inv4NegOne n).val) + 2 = (3 * 3 ^ n - 1) + (3 * 3 ^ n) * Q := by
      calc 4 * (3 * (inv4NegOne n).val) + 2
          = 3 * (4 * (inv4NegOne n).val) + 2 := by ring
        _ = 3 * (3 ^ n * Q + (3 ^ n - 1)) + 2 := by rw [← hdiv]
        _ = 3 * (3 ^ n * Q) + (3 * (3 ^ n - 1) + 2) := by ring
        _ = (3 * 3 ^ n - 1) + (3 * 3 ^ n) * Q := by rw [h3]; ring
    rw [hrew, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have hgy0 : g (doubleHitY0 n) = (1 / 4 : ℝ) * g iStar +
      (3 / 4 : ℝ) * f ⟨3 ^ n - 1, Nat.sub_lt (three_pow_pos_ws n) (by decide)⟩ := by
    have h := hspec (doubleHitY0 n)
    rw [hy0_next] at h
    unfold taoNormBranchLam at h
    simp only [hy0_mod3, ↓reduceIte, show ¬ ((0 : ℕ) = 2) by decide, add_zero] at h
    have hr1_fin : (⟨r1 (n + 2) (doubleHitY0 n).val, r1_lt (n + 2) (doubleHitY0 n).val⟩ : Fin (3 ^ n)) =
        ⟨3 ^ n - 1, Nat.sub_lt (three_pow_pos_ws n) (by decide)⟩ := Fin.ext hy0_r1
    rw [hr1_fin] at h
    norm_num at h
    exact h
  -- 3. Evaluate at `iStar = -1`: `iStar % 3 = 2`, `r3(iStar) = -1`, `taoNext4(iStar) = -2`!
  have hiS_mod3 : iStar.val % 3 = 2 := by dsimp only [iStar]; omega
  have hiS_next : taoNext4 (n + 2) iStar =
      ⟨3 ^ (n + 1) - 2, Nat.sub_lt (three_pow_pos_ws (n + 1)) (by decide)⟩ := by
    apply Fin.ext; dsimp only [taoNext4, next4, iStar]
    rw [show n + 2 - 1 = n + 1 by omega]
    have hrew : 4 * (3 ^ (n + 1) - 1) + 2 = (3 ^ (n + 1) - 2) + 3 * 3 ^ (n + 1) := by omega
    rw [hrew, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have hiS_r3 : r3 (n + 2) iStar.val = 3 ^ n - 1 := by
    unfold r3; dsimp only [iStar]
    rw [show n + 2 - 2 = n by omega]
    have hdiv : (3 ^ (n + 1) - 1) / 3 = 3 ^ n - 1 := by omega
    rw [hdiv]
    have hrew : 2 * (3 ^ n - 1) + 1 = (3 ^ n - 1) + 3 ^ n := by omega
    rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hgiS : g iStar = (1 / 4 : ℝ) * g ⟨3 ^ (n + 1) - 2, Nat.sub_lt (three_pow_pos_ws (n + 1)) (by decide)⟩ +
      (3 / 2 : ℝ) * f ⟨3 ^ n - 1, Nat.sub_lt (three_pow_pos_ws n) (by decide)⟩ := by
    have h := hspec iStar
    rw [hiS_next] at h
    unfold taoNormBranchLam at h
    simp only [hiS_mod3, show ¬ ((2 : ℕ) = 0) by decide, ↓reduceIte, zero_add] at h
    have hr3_fin : (⟨r3 (n + 2) iStar.val, r3_lt (n + 2) iStar.val⟩ : Fin (3 ^ n)) =
        ⟨3 ^ n - 1, Nat.sub_lt (three_pow_pos_ws n) (by decide)⟩ := Fin.ext hiS_r3
    rw [hr3_fin] at h
    norm_num at h
    exact h
  linarith

/-- **Barrier 8B — Exact Amplification Threshold `q > log 3 / log(32 / 9)`**:
`(1 / 3) * (32 / 9)^q > 1 ↔ log 3 / log(32 / 9) < q`! -/
theorem barrier8_threshold_iff (q : ℝ) :
    (1 : ℝ) < (1 / 3 : ℝ) * (32 / 9 : ℝ) ^ q ↔ Real.log 3 / Real.log (32 / 9) < q := by
  have hlog32 : 0 < Real.log (32 / 9 : ℝ) := Real.log_pos (by norm_num)
  rw [div_lt_iff₀ hlog32]
  constructor
  · intro h
    have h3 : (3 : ℝ) < (32 / 9 : ℝ) ^ q := by linarith
    have hl := Real.log_lt_log (by norm_num) h3
    rwa [Real.log_rpow (by norm_num)] at hl
  · intro h
    have hexp := Real.exp_lt_exp.mpr h
    rw [Real.exp_log (by norm_num : (0 : ℝ) < 3), mul_comm q (Real.log (32 / 9)),
        ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 32 / 9)] at hexp
    linarith

/-- Explicit cold-at-`-1` Harnack witness `![4/3, 4/3, 1/3] ∈ ℋ(1/3, 39/25)` on `Fin (3 ^ 1)`. -/
noncomputable def barrier8Witness3 (i : Fin (3 ^ 1)) : ℝ :=
  match i.val with
  | 0 => 4 / 3
  | 1 => 4 / 3
  | _ => 1 / 3

/-- Exact integer numerators of `K_2 (barrier8Witness3)` over denominator `9709` on `Fin 9`. -/
def barrier8ImageNum (i : Fin 9) : ℕ :=
  match i.val with
  | 0 => 14624
  | 1 => 968
  | 2 => 19660
  | 3 => 14792
  | 4 => 3656
  | 5 => 20332
  | 6 => 3872
  | 7 => 3698
  | _ => 5779

theorem inHarnackCone_barrier8Witness3 :
    InHarnackCone (1 / 3) (39 / 25) barrier8Witness3 := by
  refine ⟨?_, ?_, ?_⟩
  · intro i; fin_cases i <;> dsimp [barrier8Witness3] <;> norm_num
  · unfold haarMean
    have hsum : ∑ i : Fin (3 ^ 1), barrier8Witness3 i = 3 := by
      change ∑ i : Fin 3, barrier8Witness3 i = 3
      simp [Fin.sum_univ_three, barrier8Witness3]; norm_num
    rw [hsum]; norm_num
  · intro r i
    have hr0 : r = 0 := Subsingleton.elim r 0
    subst hr0
    simp only [Fin.val_zero]
    unfold lift3
    rw [projMod3_self, projMod3_zero_eq_haarMean]
    have hmean : haarMean barrier8Witness3 = 1 := by
      unfold haarMean
      have hsum : ∑ j : Fin (3 ^ 1), barrier8Witness3 j = 3 := by
        change ∑ j : Fin 3, barrier8Witness3 j = 3
        simp [Fin.sum_univ_three, barrier8Witness3]; norm_num
      rw [hsum]; norm_num
    rw [hmean, mul_one, mul_one]
    fin_cases i <;> dsimp [barrier8Witness3] <;> norm_num

/-- Pure-kernel certification of `K_2 (barrier8Witness3)` on `Fin 9`. -/
theorem taoNormStepLam_two_barrier8Witness3 (i : Fin 9) :
    taoNormStepLam (by decide : 2 ≤ 3) 2 barrier8Witness3 i = (barrier8ImageNum i : ℝ) / 9709 := by
  have hrec_int : ∀ j : Fin 9,
      4 * barrier8ImageNum j =
        barrier8ImageNum ⟨(4 * j.val + 2) % 9, Nat.mod_lt _ (by decide)⟩ +
        (if j.val % 3 = 0 then 9709 * (if (4 * (j.val / 3)) % 3 = 2 then 1 else 4) else 0) +
        (if j.val % 3 = 2 then 2 * 9709 * (if (2 * (j.val / 3) + 1) % 3 = 2 then 1 else 4) else 0) := by
    decide
  have hfun : (fun j : Fin 9 => (barrier8ImageNum j : ℝ) / 9709) =
      taoNormStepLam (by decide : 2 ≤ 3) 2 barrier8Witness3 := by
    apply taoResolventLam_eq_of_spec (by norm_num : (1 : ℝ) < 2) (by decide : 1 ≤ 3)
    intro j
    have hjR : (4 : ℝ) * (barrier8ImageNum j : ℝ) =
        (barrier8ImageNum ⟨(4 * j.val + 2) % 9, Nat.mod_lt _ (by decide)⟩ : ℝ) +
        (if j.val % 3 = 0 then (9709 : ℝ) * (if (4 * (j.val / 3)) % 3 = 2 then (1 : ℝ) else 4) else 0) +
        (if j.val % 3 = 2 then (2 * 9709 : ℝ) * (if (2 * (j.val / 3) + 1) % 3 = 2 then (1 : ℝ) else 4) else 0) := by
      have h := hrec_int j
      exact_mod_cast h
    have hw_eq : ∀ u : Fin 3, barrier8Witness3 u = (if u.val = 2 then (1 : ℝ) else 4) / 3 := by
      intro u; fin_cases u <;> dsimp [barrier8Witness3] <;> norm_num
    have hnext : taoNext4 3 j = ⟨(4 * j.val + 2) % 9, Nat.mod_lt _ (by decide)⟩ := rfl
    have hr1 : (⟨r1 3 j.val, r1_lt 3 j.val⟩ : Fin 3) = ⟨(4 * (j.val / 3)) % 3, Nat.mod_lt _ (by decide)⟩ := rfl
    have hr3 : (⟨r3 3 j.val, r3_lt 3 j.val⟩ : Fin 3) = ⟨(2 * (j.val / 3) + 1) % 3, Nat.mod_lt _ (by decide)⟩ := rfl
    unfold taoNormBranchLam
    rw [two_rpow_neg_two, hnext, hr1, hr3, hw_eq, hw_eq]
    dsimp only
    split_ifs at hjR ⊢ <;> linarith
  exact (congrFun hfun i).symm

/-- **Barrier 8C — Explicit `ℋ(1/3, 39/25)` 1-Step Refutation for EVERY `q > log 3 / log(32 / 9)` (`[AJ1]`)**:
on `barrier8Witness3 ∈ ℋ(1/3, 39/25)` (mean `1`, cold at `-1`),
`E[(K_2 f)^{-q}] > E[f^{-q}]` for EVERY `q > log 3 / log(32 / 9)`! -/
theorem barrier8_harnack_refutes_oneStep_all_q_gt_threshold {q : ℝ}
    (hq : Real.log 3 / Real.log (32 / 9) < q) :
    taoHaarAvg (fun i => (barrier8Witness3 i) ^ (-q)) <
      taoHaarAvg (fun i => (taoNormStepLam (by decide : 2 ≤ 3) 2 barrier8Witness3 i) ^ (-q)) := by
  have hq_pos : 0 < q := lt_trans (div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))) hq
  -- Note `q > 4 / 5`: since `(32/9)^4 = 1048576/6561 < 243 = 3^5`, `4/5 < log 3 / log(32/9) < q`!
  have hq_gt : (4 / 5 : ℝ) < q := by
    have hlog32 : 0 < Real.log (32 / 9 : ℝ) := Real.log_pos (by norm_num)
    have h45 : (4 / 5 : ℝ) < Real.log 3 / Real.log (32 / 9) := by
      rw [div_lt_div_iff₀ (by norm_num) hlog32]
      have hpow : (32 / 9 : ℝ) ^ (4 : ℕ) < (3 : ℝ) ^ (5 : ℕ) := by norm_num
      have hl := Real.log_lt_log (by positivity) hpow
      rw [Real.log_pow, Real.log_pow] at hl
      push_cast at hl; linarith
    linarith
  -- Compute LHS: `(1 / 3) * (3 ^ q + 2 * (3 / 4) ^ q)`
  have hlhs : taoHaarAvg (fun i => (barrier8Witness3 i) ^ (-q)) =
      (1 / 3 : ℝ) * ((3 : ℝ) ^ q + 2 * (3 / 4 : ℝ) ^ q) := by
    unfold taoHaarAvg
    have hsum : ∑ i : Fin (3 ^ 1), (barrier8Witness3 i) ^ (-q) =
        (4 / 3 : ℝ) ^ (-q) + (4 / 3 : ℝ) ^ (-q) + (1 / 3 : ℝ) ^ (-q) := by
      change ∑ i : Fin 3, (barrier8Witness3 i) ^ (-q) = _
      rw [Fin.sum_univ_three]; rfl
    rw [hsum]
    have h1 : (4 / 3 : ℝ) ^ (-q) = (3 / 4 : ℝ) ^ q := by
      rw [Real.rpow_neg (by norm_num), ← Real.inv_rpow (by norm_num)]; norm_num
    have h2 : (1 / 3 : ℝ) ^ (-q) = (3 : ℝ) ^ q := by
      rw [Real.rpow_neg (by norm_num), ← Real.inv_rpow (by norm_num)]; norm_num
    rw [h1, h2]; norm_num; ring
  -- Lower bound RHS using just the 4 cold points `{1, 4, 6, 7}` of `K_2 (barrier8Witness3)`!
  -- `K_2 f (1) = 968/9709 < 1/10`, and `K_2 f (4), K_2 f (6), K_2 f (7) ≤ 3872/9709 < 2/5`!
  have hrhs_ge : (1 / 9 : ℝ) * ((10 : ℝ) ^ q + 3 * (5 / 2 : ℝ) ^ q) <
      taoHaarAvg (fun i => (taoNormStepLam (by decide : 2 ≤ 3) 2 barrier8Witness3 i) ^ (-q)) := by
    unfold taoHaarAvg
    simp_rw [taoNormStepLam_two_barrier8Witness3]
    have hnn : ∀ i : Fin 9, 0 ≤ ((barrier8ImageNum i : ℝ) / 9709) ^ (-q) := fun i =>
      Real.rpow_nonneg (by positivity) _
    have hsub_sum : ((barrier8ImageNum 1 : ℝ) / 9709) ^ (-q) +
        ((barrier8ImageNum 4 : ℝ) / 9709) ^ (-q) +
        ((barrier8ImageNum 6 : ℝ) / 9709) ^ (-q) +
        ((barrier8ImageNum 7 : ℝ) / 9709) ^ (-q) ≤
        ∑ i : Fin 9, ((barrier8ImageNum i : ℝ) / 9709) ^ (-q) := by
      have hfin9 : ∑ i : Fin 9, ((barrier8ImageNum i : ℝ) / 9709) ^ (-q) =
          ((barrier8ImageNum 0 : ℝ) / 9709) ^ (-q) + ((barrier8ImageNum 1 : ℝ) / 9709) ^ (-q) +
          ((barrier8ImageNum 2 : ℝ) / 9709) ^ (-q) + ((barrier8ImageNum 3 : ℝ) / 9709) ^ (-q) +
          ((barrier8ImageNum 4 : ℝ) / 9709) ^ (-q) + ((barrier8ImageNum 5 : ℝ) / 9709) ^ (-q) +
          ((barrier8ImageNum 6 : ℝ) / 9709) ^ (-q) + ((barrier8ImageNum 7 : ℝ) / 9709) ^ (-q) +
          ((barrier8ImageNum 8 : ℝ) / 9709) ^ (-q) := by
        simp [Fin.sum_univ_succ]; ring
      rw [hfin9]
      linarith [hnn 0, hnn 2, hnn 3, hnn 5, hnn 8]
    have h1_lt : (10 : ℝ) ^ q < ((barrier8ImageNum 1 : ℝ) / 9709) ^ (-q) := by
      have hv : (barrier8ImageNum 1 : ℝ) / 9709 = 968 / 9709 := by dsimp [barrier8ImageNum]; norm_num
      rw [hv, Real.rpow_neg (by norm_num), ← Real.inv_rpow (by norm_num)]
      exact Real.rpow_lt_rpow (by norm_num) (by norm_num) hq_pos
    have h4_lt : (5 / 2 : ℝ) ^ q < ((barrier8ImageNum 4 : ℝ) / 9709) ^ (-q) := by
      have hv : (barrier8ImageNum 4 : ℝ) / 9709 = 3656 / 9709 := by dsimp [barrier8ImageNum]; norm_num
      rw [hv, Real.rpow_neg (by norm_num), ← Real.inv_rpow (by norm_num)]
      exact Real.rpow_lt_rpow (by norm_num) (by norm_num) hq_pos
    have h6_lt : (5 / 2 : ℝ) ^ q < ((barrier8ImageNum 6 : ℝ) / 9709) ^ (-q) := by
      have hv : (barrier8ImageNum 6 : ℝ) / 9709 = 3872 / 9709 := by dsimp [barrier8ImageNum]; norm_num
      rw [hv, Real.rpow_neg (by norm_num), ← Real.inv_rpow (by norm_num)]
      exact Real.rpow_lt_rpow (by norm_num) (by norm_num) hq_pos
    have h7_lt : (5 / 2 : ℝ) ^ q < ((barrier8ImageNum 7 : ℝ) / 9709) ^ (-q) := by
      have hv : (barrier8ImageNum 7 : ℝ) / 9709 = 3698 / 9709 := by dsimp [barrier8ImageNum]; norm_num
      rw [hv, Real.rpow_neg (by norm_num), ← Real.inv_rpow (by norm_num)]
      exact Real.rpow_lt_rpow (by norm_num) (by norm_num) hq_pos
    change (1 / 9 : ℝ) * ((10 : ℝ) ^ q + 3 * (5 / 2 : ℝ) ^ q) <
        (1 / ((3 ^ 2 : ℕ) : ℝ)) * ∑ i : Fin 9, ((barrier8ImageNum i : ℝ) / 9709) ^ (-q)
    norm_num
    linarith
  -- Compare `(1 / 3) * (3^q + 2 * (3/4)^q) ≤ (1 / 9) * (10^q + 3 * (5/2)^q)` for ALL `q > 4 / 5`!
  -- Multiply by `9`: need `3 * 3^q + 6 * (3/4)^q ≤ 10^q + 3 * (5/2)^q`!
  -- Check: `(10 / 3)^q ≥ (10/3)^(4/5)` (`(10/3)^4 = 10000/81 > 123 > 81 = 3^4`, wait `(10/3)^4 = 123.45 > 243/2`,
  -- `(10/3)^4 > 3^4` ⇒ `(10/3)^(4/5) > 3^(4/5) = 2.408`, and `3 * (5/2)^q - 6 * (3/4)^q > 0.6 * 3^q`!):
  -- Clean exact comparison: `(3/4)^q < (5/2)^q` and check `3 * 3^q - 10^q ≤ 3 * (5/2)^q - 6 * (3/4)^q`!
  -- Even cleaner: divide by `3^q`! Need `3 + 6 * (1/4)^q ≤ (10/3)^q + 3 * (5/6)^q`:
  -- Since `q > 4 / 5`: `(1/4)^q < (1/4)^(4/5) < 1/3`, `(10/3)^q > (10/3)^(4/5) > 5/2` (`(10/3)^4 = 10000/81 > 625/16`? Yes: `10000*16 = 160000 > 50625 = 81*625`, wait need `^5`: `(10/3)^4 = 123.45 > 97.66 = (5/2)^5`!!),
  -- and `3 * (5/6)^q > 3 * (5/6)^1`? No, `q` can be large! When `q ≥ 1`, `(10/3)^q ≥ 10/3 = 3.333`, while `6 * (1/4)^q ≤ 6/4 = 1.5`? Wait: `3 + 1.5 = 4.5 > 3.333`, check `q = 1`: `10/3 + 3*(5/6) = 10/3 + 5/2 = 35/6 = 5.833 > 4.5`!!
  have hcomp : (1 / 3 : ℝ) * ((3 : ℝ) ^ q + 2 * (3 / 4 : ℝ) ^ q) ≤
      (1 / 9 : ℝ) * ((10 : ℝ) ^ q + 3 * (5 / 2 : ℝ) ^ q) := by
    -- Split into `q ≥ 3 / 2` (where `10^q ≥ 6 * 3^q`, crushing `3 * 3^q + 6 * (3/4)^q`!)
    -- and `4 / 5 < q < 3 / 2` (where `(5/2)^q > (5/2)^(4/5) > 2`, `(10/3)^q > 5/2`, and `(1/4)^q < 1/3`!)
    by_cases hq32 : (3 / 2 : ℝ) ≤ q
    · -- For `q ≥ 3/2`: `(10/3)^q ≥ (10/3)^(3/2) > 6` (since `(10/3)^3 = 1000/27 > 36`!), so `10^q ≥ 6 * 3^q ≥ 3 * 3^q + 6 * (3/4)^q`!
      have h10_ge : 6 * (3 : ℝ) ^ q ≤ (10 : ℝ) ^ q := by
        have h1 : (6 : ℝ) ≤ (10 / 3 : ℝ) ^ q := by
          have h2 : (6 : ℝ) ≤ (10 / 3 : ℝ) ^ ((3 : ℝ) / 2) := by
            have hsq : (6 : ℝ) ^ 2 ≤ ((10 / 3 : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 := by
              rw [← Real.rpow_natCast ((10 / 3 : ℝ) ^ ((3 : ℝ) / 2)) 2, ← Real.rpow_mul (by norm_num)]
              norm_num
            nlinarith [sq_nonneg ((10 / 3 : ℝ) ^ ((3 : ℝ) / 2) - 6), Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 10 / 3) ((3 : ℝ) / 2)]
          exact le_trans h2 (Real.rpow_le_rpow_of_exponent_le (by norm_num) hq32)
        have hmul := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 3) q)
        rw [← Real.mul_rpow (by norm_num) (by norm_num)] at hmul
        norm_num at hmul; linarith
      have h34_le : (3 / 4 : ℝ) ^ q ≤ (3 : ℝ) ^ q :=
        Real.rpow_le_rpow (by norm_num) (by norm_num) hq_pos.le
      have h52_nn : 0 ≤ (5 / 2 : ℝ) ^ q := Real.rpow_nonneg (by norm_num) _
      -- Actually `(3/4)^q ≤ 1/2 * 3^q`: since `q ≥ 3/2 > 1`, `(1/4)^q ≤ 1/4 ≤ 1/2`!
      have h34_half : 2 * (3 / 4 : ℝ) ^ q ≤ (3 : ℝ) ^ q := by
        have h1 : (1 / 4 : ℝ) ^ q ≤ 1 / 2 := by
          calc (1 / 4 : ℝ) ^ q ≤ (1 / 4 : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
            _ = 1 / 4 := Real.rpow_one _
            _ ≤ 1 / 2 := by norm_num
        have hmul := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 3) q)
        rw [← Real.mul_rpow (by norm_num) (by norm_num)] at hmul
        norm_num at hmul; linarith
      linarith
    · -- For `4 / 5 < q < 3 / 2`: divide by `3^q > 0` and verify `3 + 6 * (1/4)^q ≤ (10/3)^q + 3 * (5/6)^q`:
      -- `(10/3)^q ≥ (10/3)^(4/5) ≥ 5/2` (`(5/2)^5 = 3125/32 < 10000/81 = (10/3)^4`!),
      -- `(5/6)^q ≥ (5/6)^(3/2) ≥ 7/10` (`(7/10)^2 = 49/100 < 125/216 = (5/6)^3`!),
      -- `(1/4)^q ≤ (1/4)^(4/5) ≤ 1/3` (`(1/4)^4 = 1/256 < 1/243 = (1/3)^5`!)
      -- Check: `3 + 6 * (1/3) = 5` vs `5/2 + 3 * (7/10) = 2.5 + 2.1 = 4.6` — tighten `5/2` to `13/5` (`2.6`):
      -- `(13/5)^5 = 371293/3125 = 118.81 < 123.45 = (10/3)^4`! And `(5/6)^3 = 125/216 = 0.5787 > (3/4)^2 = 9/16 = 0.5625`!
      -- Check: `13/5 + 3 * (3/4) = 2.6 + 2.25 = 4.85`, still `< 5`! Use `(1/4)^q ≤ 34/100` (`(34/100)^5 = 0.00454 > 1/256 = 0.00391`),
      -- Wait: `3 + 6 * (33/100) = 4.98`, wait `(33/100)^5 = 0.0039135 > 1/256 = 0.00390625`!!
      -- AND `(13/5)^5 = 118.81 < 123.45` and `131/50`: `(131/50)^5 = 123.45`? Use `261/100`: `(261/100)^5 = 121.11 < 123.45`,
      -- AND `(76/100)^2 = 0.5776 < 125/216 = 0.5787037`!
      -- CHECK: `261/100 + 3 * (76/100) = 489/100` vs `3 + 6 * (33/100) = 498/100` (so close!).
      -- Split `4/5 < q < 3/2` at `q = 1`:
      --   * `4/5 < q ≤ 1`: `(5/6)^q ≥ 5/6`, `(10/3)^q ≥ 13/5`, `(1/4)^q ≤ 1/3` ⇒ RHS `≥ 13/5 + 5/2 = 5.1 > 5.0 ≥` LHS!!
      --   * `1 ≤ q < 3/2`: `(10/3)^q ≥ 10/3`, `(5/6)^q ≥ 3/4`, `(1/4)^q ≤ 1/4` ⇒ RHS `≥ 10/3 + 9/4 = 5.58 > 4.5 ≥` LHS!!
      -- OH!! THAT SPLIT AT `q = 1` HAS MASSIVE MARGIN ON BOTH HALVES!!
      have h3q_pos : 0 < (3 : ℝ) ^ q := Real.rpow_pos_of_pos (by norm_num) q
      suffices hdiv : 3 + 6 * (1 / 4 : ℝ) ^ q ≤ (10 / 3 : ℝ) ^ q + 3 * (5 / 6 : ℝ) ^ q by
        have hmul := mul_le_mul_of_nonneg_right hdiv h3q_pos.le
        have hm1 : (1 / 4 : ℝ) ^ q * (3 : ℝ) ^ q = (3 / 4 : ℝ) ^ q := by
          rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
        have hm2 : (10 / 3 : ℝ) ^ q * (3 : ℝ) ^ q = (10 : ℝ) ^ q := by
          rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
        have hm3 : (5 / 6 : ℝ) ^ q * (3 : ℝ) ^ q = (5 / 2 : ℝ) ^ q := by
          rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
        nlinarith
      by_cases hq1 : q ≤ 1
      · have h10 : (13 / 5 : ℝ) ≤ (10 / 3 : ℝ) ^ q := by
          have h45 : (13 / 5 : ℝ) ≤ (10 / 3 : ℝ) ^ ((4 : ℝ) / 5) := by
            have hpow5 : (13 / 5 : ℝ) ^ (5 : ℕ) ≤ ((10 / 3 : ℝ) ^ ((4 : ℝ) / 5)) ^ (5 : ℕ) := by
              rw [← Real.rpow_natCast ((10 / 3 : ℝ) ^ ((4 : ℝ) / 5)) 5, ← Real.rpow_mul (by norm_num)]
              norm_num
            by_contra hlt; push Not at hlt
            have := pow_lt_pow_left₀ hlt (Real.rpow_nonneg (by norm_num) _) (by decide : 5 ≠ 0)
            linarith
          exact le_trans h45 (Real.rpow_le_rpow_of_exponent_le (by norm_num) hq_gt.le)
        have h56 : (5 / 6 : ℝ) ≤ (5 / 6 : ℝ) ^ q := by
          calc (5 / 6 : ℝ) = (5 / 6 : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
            _ ≤ (5 / 6 : ℝ) ^ q := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hq1
        have h14 : (1 / 4 : ℝ) ^ q ≤ 1 / 3 := by
          have h45 : (1 / 4 : ℝ) ^ ((4 : ℝ) / 5) ≤ 1 / 3 := by
            have hpow5 : ((1 / 4 : ℝ) ^ ((4 : ℝ) / 5)) ^ (5 : ℕ) ≤ (1 / 3 : ℝ) ^ (5 : ℕ) := by
              rw [← Real.rpow_natCast ((1 / 4 : ℝ) ^ ((4 : ℝ) / 5)) 5, ← Real.rpow_mul (by norm_num)]
              norm_num
            by_contra hlt; push Not at hlt
            have := pow_lt_pow_left₀ hlt (by norm_num) (by decide : 5 ≠ 0)
            linarith
          exact le_trans (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hq_gt.le) h45
        linarith
      · push Not at hq1 hq32
        have h10 : (10 / 3 : ℝ) ≤ (10 / 3 : ℝ) ^ q := by
          calc (10 / 3 : ℝ) = (10 / 3 : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
            _ ≤ (10 / 3 : ℝ) ^ q := Real.rpow_le_rpow_of_exponent_le (by norm_num) hq1.le
        have h56 : (3 / 4 : ℝ) ≤ (5 / 6 : ℝ) ^ q := by
          have h32 : (3 / 4 : ℝ) ≤ (5 / 6 : ℝ) ^ ((3 : ℝ) / 2) := by
            have hsq : (3 / 4 : ℝ) ^ 2 ≤ ((5 / 6 : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 := by
              rw [← Real.rpow_natCast ((5 / 6 : ℝ) ^ ((3 : ℝ) / 2)) 2, ← Real.rpow_mul (by norm_num)]
              norm_num
            nlinarith [sq_nonneg ((5 / 6 : ℝ) ^ ((3 : ℝ) / 2) - 3 / 4),
              Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 5 / 6) ((3 : ℝ) / 2)]
          exact le_trans h32 (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hq32.le)
        have h14 : (1 / 4 : ℝ) ^ q ≤ 1 / 4 := by
          calc (1 / 4 : ℝ) ^ q ≤ (1 / 4 : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hq1.le
            _ = 1 / 4 := Real.rpow_one _
        linarith
  rw [hlhs]
  exact lt_of_le_of_lt hcomp hrhs_ge

/-- **Barrier 8D — Unbounded-`Z_in` 1-Step `-1` Double-Hit Refutation (`[AJ1]`)**:
for EVERY `q > Real.log 3 / Real.log (32 / 9)` (and in particular EVERY `q ≥ 1`), EVERY
`θ < (1 / 3) * (32 / 9) ^ q`? Even cleaner: for EVERY `q > 1` with `3 * (1 / 3) ^ q < 1` and
ANY strictly positive function `f` whose `-1` double-hit pollution satisfies
`(1 / 64) * (K_2 f)(-2) ≤ δ * f(-1)`, `E[(K_2 f)^{-q}] ≥ (1 / 3) * (9 / 32 + δ)^{-q} * (3^{-n} * f(-1)^{-q})`! -/
theorem barrier8_doubleHit_lower_bound {n : ℕ} (hn : 1 ≤ n) {q δ : ℝ} (hq : 0 < q) (hδ : 0 ≤ δ)
    {f : Fin (3 ^ n) → ℝ} (hf : ∀ i, 0 < f i)
    (hpoll : (1 / 64 : ℝ) * taoNormStepLam (by omega : 2 ≤ n + 2) 2 f
        ⟨3 ^ (n + 1) - 2, Nat.sub_lt (Nat.pow_pos (by decide)) (by decide)⟩ ≤
      δ * f ⟨3 ^ n - 1, Nat.sub_lt (Nat.pow_pos (by decide)) (by decide)⟩) :
    (1 / 3 : ℝ) * (9 / 32 + δ) ^ (-q) *
        ((1 / ((3 ^ n : ℕ) : ℝ)) * (f ⟨3 ^ n - 1, Nat.sub_lt (Nat.pow_pos (by decide)) (by decide)⟩) ^ (-q)) ≤
      taoHaarAvg (fun i => (taoNormStepLam (by omega : 2 ≤ n + 2) 2 f i) ^ (-q)) := by
  set g := taoNormStepLam (by omega : 2 ≤ n + 2) 2 f
  set eps := f ⟨3 ^ n - 1, Nat.sub_lt (three_pow_pos_ws n) (by decide)⟩
  have heps : 0 < eps := hf _
  have hgy1_le : g (doubleHitY1 n) ≤ (9 / 32 + δ) * eps := by
    have h := taoNormStepLam_two_doubleHit_exact hn f
    change g (doubleHitY1 n) = (9 / 32 : ℝ) * eps + _ at h
    linarith
  have hg_pos : ∀ i, 0 < g i := by
    intro i
    -- `K_2 f i > 0` because `f > 0` and `B_2 f (i') > 0` on every `U_0`-orbit (every 3 steps hits `0 mod 3`!)
    have hmin_pos : ∃ c : ℝ, 0 < c ∧ ∀ j, c ≤ f j := by
      have hne : (Finset.univ : Finset (Fin (3 ^ n))).Nonempty := ⟨⟨0, three_pow_pos_ws n⟩, Finset.mem_univ _⟩
      obtain ⟨j0, _, hj0⟩ := Finset.exists_min_image Finset.univ f hne
      exact ⟨f j0, hf j0, fun j => hj0 j (Finset.mem_univ j)⟩
    obtain ⟨c, hc_pos, hc_le⟩ := hmin_pos
    have hmono := taoNormStepLam_mono (by omega : 2 ≤ n + 2) (by norm_num : (1 : ℝ) < 2)
      (f := fun _ => c) (g := f) hc_le i
    have hconst : taoNormStepLam (by omega : 2 ≤ n + 2) 2 (fun _ => c) i =
        c * taoNormStepLam (by omega : 2 ≤ n + 2) 2 (fun _ => 1) i := by
      simpa only [mul_one] using taoNormStepLam_const_mul (by omega : 2 ≤ n + 2) 2 c (fun _ => 1) i
    have h1_pos : 0 < taoNormStepLam (by omega : 2 ≤ n + 2) 2 (fun _ => 1) i := by
      have hlift : (fun _ : Fin (3 ^ (n + 2 - 2)) => (1 : ℝ)) =
          liftFun (Nat.zero_le n) (taoNormDensityLam 2 1) := by
        funext j; unfold liftFun taoNormDensityLam taoDensityLam; simp
      rw [hlift, taoNormStepLam_liftFun (by norm_num : (1 : ℝ) < 2) (m := 2) (n := n + 2) (by decide) (by omega)]
      have hstep2 : taoNormStepLam (by decide : 2 ≤ 2) 2 (taoNormDensityLam 2 1) = taoNormDensityLam 2 2 :=
        taoNormStepLam_taoNormDensityLam (by norm_num) (by decide)
      rw [hstep2]
      exact taoNormDensityLam_pos (by norm_num) (by decide) _
    have hc_mul_pos : 0 < c * taoNormStepLam (by omega : 2 ≤ n + 2) 2 (fun _ => 1) i :=
      mul_pos hc_pos h1_pos
    linarith [hmono, hconst]
  have hrpow_ge : ((9 / 32 + δ) * eps) ^ (-q) ≤ (g (doubleHitY1 n)) ^ (-q) := by
    rw [Real.rpow_neg (by positivity), Real.rpow_neg (hg_pos _).le]
    exact inv_anti₀ (Real.rpow_pos_of_pos (hg_pos _) _)
      (Real.rpow_le_rpow (hg_pos _).le hgy1_le hq.le)
  have hsingle_le : (g (doubleHitY1 n)) ^ (-q) ≤ ∑ i : Fin (3 ^ (n + 1)), (g i) ^ (-q) :=
    Finset.single_le_sum (fun i _ => Real.rpow_nonneg (hg_pos i).le _) (Finset.mem_univ (doubleHitY1 n))
  unfold taoHaarAvg
  have hpowR : ((3 ^ (n + 1) : ℕ) : ℝ) = 3 * ((3 ^ n : ℕ) : ℝ) := by
    rw [pow_succ']; push_cast; ring
  change (1 / 3 : ℝ) * (9 / 32 + δ) ^ (-q) * ((1 / ((3 ^ n : ℕ) : ℝ)) * eps ^ (-q)) ≤
      (1 / ((3 ^ (n + 1) : ℕ) : ℝ)) * ∑ i : Fin (3 ^ (n + 1)), (g i) ^ (-q)
  rw [Real.mul_rpow (by positivity) heps.le] at hrpow_ge
  rw [hpowR]
  have hne : ((3 ^ n : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (three_pow_pos_ws n).ne'
  calc (1 / 3 : ℝ) * (9 / 32 + δ) ^ (-q) * ((1 / ((3 ^ n : ℕ) : ℝ)) * eps ^ (-q))
      = (1 / (3 * ((3 ^ n : ℕ) : ℝ))) * ((9 / 32 + δ) ^ (-q) * eps ^ (-q)) := by field_simp [hne]
    _ ≤ (1 / (3 * ((3 ^ n : ℕ) : ℝ))) * (g (doubleHitY1 n)) ^ (-q) :=
        mul_le_mul_of_nonneg_left hrpow_ge (by positivity)
    _ ≤ (1 / (3 * ((3 ^ n : ℕ) : ℝ))) * ∑ i : Fin (3 ^ (n + 1)), (g i) ^ (-q) :=
        mul_le_mul_of_nonneg_left hsingle_le (by positivity)

end BarriersSevenEightAndPerronHaar

/-!
## §4. Exact Martingale Reductions for Reverse-KL `-E[log h_k]` & `Δ Z_k(-1)`
-/

section ReverseKLAndInvMeanReductions

/-- Parent cylinder index `mod 3^(k - 2)` of `i : Fin (3 ^ (k - 1))` (with `k - 1 - 1 = k - 2`). -/
def taoParent (k : ℕ) (i : Fin (3 ^ (k - 1))) : Fin (3 ^ (k - 1 - 1)) :=
  ⟨i.val % 3 ^ (k - 1 - 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩

/-- Negative first moment `Z_k(-1) = E[h_k^{-1}]` of the critical Tao density `taoDensity k`. -/
noncomputable def taoInvMean (k : ℕ) : ℝ :=
  taoHaarAvg (fun i : Fin (3 ^ (k - 1)) => (taoDensity k i)⁻¹)

/-- Reverse-KL divergence `-E[log h_k] = D_KL(μ_Haar ‖ h_k dμ_Haar)` of `taoDensity k`. -/
noncomputable def taoReverseKL (k : ℕ) : ℝ :=
  taoHaarAvg (fun i : Fin (3 ^ (k - 1)) => -Real.log (taoDensity k i))

/-- Pointwise nonnegative Bregman divergence `-log x + (x - 1)` around `x = 1`. -/
noncomputable def klPointwiseDiv (x : ℝ) : ℝ :=
  -Real.log x + (x - 1)

/-- Warm-set (`h_{k-1} ≥ k^{-2}`) contribution to the exact martingale increment `Δ Z_k(-1)`. -/
noncomputable def taoInvMeanWarmInc {k : ℕ} (hk : 2 ≤ k) : ℝ :=
  taoHaarAvg (fun i : Fin (3 ^ (k - 1)) =>
    if ((k : ℝ) ^ 2)⁻¹ ≤ taoDensity (k - 1) (taoParent k i) then
      (taoDensity (k - 1) (taoParent k i))⁻¹ * (taoSibMult 2 hk i - 1) ^ 2 / taoSibMult 2 hk i
    else 0)

/-- Cold-tail (`h_{k-1} < k^{-2}`) contribution to the exact martingale increment `Δ Z_k(-1)`. -/
noncomputable def taoInvMeanColdInc {k : ℕ} (hk : 2 ≤ k) : ℝ :=
  taoHaarAvg (fun i : Fin (3 ^ (k - 1)) =>
    if ((k : ℝ) ^ 2)⁻¹ ≤ taoDensity (k - 1) (taoParent k i) then
      0
    else
      (taoDensity (k - 1) (taoParent k i))⁻¹ * (taoSibMult 2 hk i - 1) ^ 2 / taoSibMult 2 hk i)

/-- Warm-set (`h_{k-1} ≥ k^{-2}`) contribution to the exact Reverse-KL increment `Δ(-E[log h_k])`. -/
noncomputable def taoReverseKLWarmInc {k : ℕ} (hk : 2 ≤ k) : ℝ :=
  taoHaarAvg (fun i : Fin (3 ^ (k - 1)) =>
    if ((k : ℝ) ^ 2)⁻¹ ≤ taoDensity (k - 1) (taoParent k i) then
      klPointwiseDiv (taoSibMult 2 hk i)
    else 0)

/-- Cold-tail (`h_{k-1} < k^{-2}`) contribution to the exact Reverse-KL increment `Δ(-E[log h_k])`. -/
noncomputable def taoReverseKLColdInc {k : ℕ} (hk : 2 ≤ k) : ℝ :=
  taoHaarAvg (fun i : Fin (3 ^ (k - 1)) =>
    if ((k : ℝ) ^ 2)⁻¹ ≤ taoDensity (k - 1) (taoParent k i) then
      0
    else
      klPointwiseDiv (taoSibMult 2 hk i))

/-- Exact formula `taoSibMult 2 hk i = taoDensity k i / taoDensity (k - 1) (taoParent k i)`. -/
theorem taoSibMult_two_eq {k : ℕ} (hk : 2 ≤ k) (i : Fin (3 ^ (k - 1))) :
    taoSibMult 2 hk i = taoDensity k i / taoDensity (k - 1) (taoParent k i) := by
  unfold taoSibMult lift3 taoParent
  rw [taoNormDensityLam_two_eq_taoDensity (by omega),
      taoNormDensityLam_two_eq_taoDensity (by omega)]
  congr 2

private lemma taoDensity_pos_ws {k : ℕ} (hk : 1 ≤ k) (i : Fin (3 ^ (k - 1))) :
    0 < taoDensity k i := by
  rw [← taoNormDensityLam_two_eq_taoDensity hk]
  exact taoNormDensityLam_pos (by norm_num) hk i

private lemma taoSibMult_two_pos {k : ℕ} (hk : 2 ≤ k) (i : Fin (3 ^ (k - 1))) :
    0 < taoSibMult 2 hk i := by
  rw [taoSibMult_two_eq hk i]
  exact div_pos (taoDensity_pos_ws (by omega) i) (taoDensity_pos_ws (by omega) (taoParent k i))

private lemma taoDensity_eq_parent_mul_sibMult {k : ℕ} (hk : 2 ≤ k) (i : Fin (3 ^ (k - 1))) :
    taoDensity k i = taoDensity (k - 1) (taoParent k i) * taoSibMult 2 hk i := by
  rw [taoSibMult_two_eq hk i]
  have hpos : 0 < taoDensity (k - 1) (taoParent k i) := taoDensity_pos_ws (by omega) _
  field_simp [hpos.ne']

/-- Helper: `taoHaarAvg` of any parent-measurable function `w ∘ taoParent k` equals `taoHaarAvg w`. -/
theorem taoHaarAvg_comp_taoParent {k : ℕ} (hk : 2 ≤ k) (w : Fin (3 ^ (k - 1 - 1)) → ℝ) :
    taoHaarAvg (fun i : Fin (3 ^ (k - 1)) => w (taoParent k i)) = taoHaarAvg w := by
  rw [← taoHaarAvg_taoLiftMean3 hk]
  have hsub : k - 1 - 1 = k - 2 := by omega
  have hlift : ∀ r : Fin (3 ^ (k - 2)),
      taoLiftMean3 hk (fun i : Fin (3 ^ (k - 1)) => w (taoParent k i)) r =
        w ⟨r.val, by rw [hsub]; exact r.isLt⟩ := by
    intro r
    unfold taoLiftMean3 taoParent
    dsimp only
    have h0 : r.val % 3 ^ (k - 1 - 1) = r.val := Nat.mod_eq_of_lt (by rw [hsub]; exact r.isLt)
    have h1 : (r.val + 3 ^ (k - 2)) % 3 ^ (k - 1 - 1) = r.val := by
      rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt r.isLt]
    have h2 : (r.val + 2 * 3 ^ (k - 2)) % 3 ^ (k - 1 - 1) = r.val := by
      rw [hsub, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt]
    have hf0 : (⟨r.val % 3 ^ (k - 1 - 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ : Fin (3 ^ (k - 1 - 1))) =
        ⟨r.val, by rw [hsub]; exact r.isLt⟩ := Fin.ext h0
    have hf1 : (⟨(r.val + 3 ^ (k - 2)) % 3 ^ (k - 1 - 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ : Fin (3 ^ (k - 1 - 1))) =
        ⟨r.val, by rw [hsub]; exact r.isLt⟩ := Fin.ext h1
    have hf2 : (⟨(r.val + 2 * 3 ^ (k - 2)) % 3 ^ (k - 1 - 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ : Fin (3 ^ (k - 1 - 1))) =
        ⟨r.val, by rw [hsub]; exact r.isLt⟩ := Fin.ext h2
    rw [hf0, hf1, hf2]; ring
  rw [show taoLiftMean3 hk (fun i : Fin (3 ^ (k - 1)) => w (taoParent k i)) =
      fun r : Fin (3 ^ (k - 2)) => w ⟨r.val, by rw [hsub]; exact r.isLt⟩ from funext hlift]
  unfold taoHaarAvg
  let e : Fin (3 ^ (k - 2)) ≃ Fin (3 ^ (k - 1 - 1)) := finCongr (by rw [hsub])
  have hsum : ∑ r : Fin (3 ^ (k - 2)), w ⟨r.val, by rw [hsub]; exact r.isLt⟩ =
      ∑ r : Fin (3 ^ (k - 1 - 1)), w r :=
    Fintype.sum_equiv e _ _ (fun _ => rfl)
  rw [hsum]; congr 1

/-- **Exact Martingale Orthogonality for `taoSibMult 2`**:
for EVERY `k ≥ 2` and EVERY parent-measurable test weight `w : Fin (3 ^ (k - 1 - 1)) → ℝ`,
`E[w(parent) * (M_k - 1)] = 0`! -/
theorem taoHaarAvg_parent_mul_sibMult_sub_one {k : ℕ} (hk : 2 ≤ k)
    (w : Fin (3 ^ (k - 1 - 1)) → ℝ) :
    taoHaarAvg (fun i : Fin (3 ^ (k - 1)) => w (taoParent k i) * (taoSibMult 2 hk i - 1)) = 0 := by
  have hsub : k - 1 - 1 = k - 2 := by omega
  rw [← taoHaarAvg_taoLiftMean3 hk]
  have hzero : ∀ r : Fin (3 ^ (k - 2)),
      taoLiftMean3 hk (fun i : Fin (3 ^ (k - 1)) => w (taoParent k i) * (taoSibMult 2 hk i - 1)) r = 0 := by
    intro r
    have hpow := three_mul_pow_sub_two_ws hk
    let r' : Fin (3 ^ (k - 1 - 1)) := ⟨r.val, by rw [hsub]; exact r.isLt⟩
    have hp0 : taoParent k ⟨r.val, by have := r.isLt; omega⟩ = r' := by
      apply Fin.ext; dsimp only [taoParent, r']
      exact Nat.mod_eq_of_lt (by rw [hsub]; exact r.isLt)
    have hp1 : taoParent k ⟨r.val + 3 ^ (k - 2), by have := r.isLt; omega⟩ = r' := by
      apply Fin.ext; dsimp only [taoParent, r']
      rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt r.isLt]
    have hp2 : taoParent k ⟨r.val + 2 * 3 ^ (k - 2), by have := r.isLt; omega⟩ = r' := by
      apply Fin.ext; dsimp only [taoParent, r']
      rw [hsub, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt]
    have hmart := congrFun (taoNormDensityLam_martingale (by norm_num : (1 : ℝ) < 2) hk) r
    rw [taoNormDensityLam_two_eq_taoDensity (by omega),
        taoNormDensityLam_two_eq_taoDensity (by omega)] at hmart
    unfold taoLiftMean3 at hmart ⊢
    simp_rw [taoSibMult_two_eq hk, hp0, hp1, hp2]
    have hden_pos : 0 < taoDensity (k - 1) r' := taoDensity_pos_ws (by omega) r'
    change (1 / 3 : ℝ) *
        (taoDensity k ⟨r.val, by have := r.isLt; omega⟩ +
         taoDensity k ⟨r.val + 3 ^ (k - 2), by have := r.isLt; omega⟩ +
         taoDensity k ⟨r.val + 2 * 3 ^ (k - 2), by have := r.isLt; omega⟩) =
        taoDensity (k - 1) r' at hmart
    have hsum3 : taoDensity k ⟨r.val, by have := r.isLt; omega⟩ +
        taoDensity k ⟨r.val + 3 ^ (k - 2), by have := r.isLt; omega⟩ +
        taoDensity k ⟨r.val + 2 * 3 ^ (k - 2), by have := r.isLt; omega⟩ =
        3 * taoDensity (k - 1) r' := by linarith
    have hne : taoDensity (k - 1) r' ≠ 0 := hden_pos.ne'
    calc (1 / 3 : ℝ) *
          (w r' * (taoDensity k ⟨r.val, by have := r.isLt; omega⟩ / taoDensity (k - 1) r' - 1) +
           w r' * (taoDensity k ⟨r.val + 3 ^ (k - 2), by have := r.isLt; omega⟩ / taoDensity (k - 1) r' - 1) +
           w r' * (taoDensity k ⟨r.val + 2 * 3 ^ (k - 2), by have := r.isLt; omega⟩ / taoDensity (k - 1) r' - 1))
        = (1 / 3 : ℝ) * w r' *
            ((taoDensity k ⟨r.val, by have := r.isLt; omega⟩ +
              taoDensity k ⟨r.val + 3 ^ (k - 2), by have := r.isLt; omega⟩ +
              taoDensity k ⟨r.val + 2 * 3 ^ (k - 2), by have := r.isLt; omega⟩) /
              taoDensity (k - 1) r' - 3) := by ring
      _ = (1 / 3 : ℝ) * w r' * (3 * taoDensity (k - 1) r' / taoDensity (k - 1) r' - 3) := by rw [hsum3]
      _ = 0 := by field_simp [hne]; ring
  unfold taoHaarAvg
  simp_rw [hzero]
  simp

private lemma taoHaarAvg_add_ws {n : ℕ} (f g : Fin (3 ^ n) → ℝ) :
    taoHaarAvg (fun i => f i + g i) = taoHaarAvg f + taoHaarAvg g := by
  unfold taoHaarAvg; rw [Finset.sum_add_distrib, mul_add]

private lemma taoHaarAvg_sub_ws {n : ℕ} (f g : Fin (3 ^ n) → ℝ) :
    taoHaarAvg (fun i => f i - g i) = taoHaarAvg f - taoHaarAvg g := by
  unfold taoHaarAvg; rw [Finset.sum_sub_distrib, mul_sub]

/-- **Exact Martingale Increment Identity for `Δ Z_k(-1)`**:
for EVERY `k ≥ 2`,
`Z_k(-1) - Z_{k-1}(-1) = E[h_{k-1}(parent)^{-1} * (M_k - 1)² / M_k] ≥ 0`! -/
theorem taoInvMean_sub_eq {k : ℕ} (hk : 2 ≤ k) :
    taoInvMean k - taoInvMean (k - 1) =
      taoHaarAvg (fun i : Fin (3 ^ (k - 1)) =>
        (taoDensity (k - 1) (taoParent k i))⁻¹ * (taoSibMult 2 hk i - 1) ^ 2 / taoSibMult 2 hk i) := by
  unfold taoInvMean
  rw [← taoHaarAvg_comp_taoParent hk (fun r => (taoDensity (k - 1) r)⁻¹)]
  have hmart := taoHaarAvg_parent_mul_sibMult_sub_one hk (fun r => (taoDensity (k - 1) r)⁻¹)
  calc taoHaarAvg (fun i => (taoDensity k i)⁻¹) -
          taoHaarAvg (fun i => (taoDensity (k - 1) (taoParent k i))⁻¹)
      = taoHaarAvg (fun i => (taoDensity k i)⁻¹) -
          taoHaarAvg (fun i => (taoDensity (k - 1) (taoParent k i))⁻¹) +
          taoHaarAvg (fun i => (taoDensity (k - 1) (taoParent k i))⁻¹ * (taoSibMult 2 hk i - 1)) := by
            rw [hmart, add_zero]
    _ = taoHaarAvg (fun i => (taoDensity k i)⁻¹ - (taoDensity (k - 1) (taoParent k i))⁻¹ +
          (taoDensity (k - 1) (taoParent k i))⁻¹ * (taoSibMult 2 hk i - 1)) := by
            rw [← taoHaarAvg_sub_ws, ← taoHaarAvg_add_ws]
    _ = taoHaarAvg (fun i =>
          (taoDensity (k - 1) (taoParent k i))⁻¹ * (taoSibMult 2 hk i - 1) ^ 2 / taoSibMult 2 hk i) := by
            congr 1; funext i
            have hh : taoDensity (k - 1) (taoParent k i) ≠ 0 := (taoDensity_pos_ws (by omega) _).ne'
            have hM : taoSibMult 2 hk i ≠ 0 := (taoSibMult_two_pos hk i).ne'
            rw [taoDensity_eq_parent_mul_sibMult hk i]
            field_simp [hh, hM]
            ring

/-- Monotonicity of `Z_k(-1)`: `taoInvMean (k - 1) ≤ taoInvMean k` for every `k ≥ 2`. -/
theorem taoInvMean_mono {k : ℕ} (hk : 2 ≤ k) :
    taoInvMean (k - 1) ≤ taoInvMean k := by
  have hdiff := taoInvMean_sub_eq hk
  have hnn : 0 ≤ taoHaarAvg (fun i : Fin (3 ^ (k - 1)) =>
      (taoDensity (k - 1) (taoParent k i))⁻¹ * (taoSibMult 2 hk i - 1) ^ 2 / taoSibMult 2 hk i) := by
    unfold taoHaarAvg
    apply mul_nonneg (by positivity)
    apply Finset.sum_nonneg; intro i _
    have h1 := taoDensity_pos_ws (by omega) (taoParent k i)
    have h2 := taoSibMult_two_pos hk i
    positivity
  linarith

/-- Pointwise nonnegativity of the Bregman divergence `klPointwiseDiv x = -log x + (x - 1) ≥ 0` (`x > 0`). -/
theorem klPointwiseDiv_nonneg {x : ℝ} (hx : 0 < x) : 0 ≤ klPointwiseDiv x := by
  unfold klPointwiseDiv
  linarith [Real.log_le_sub_one_of_pos hx]

/-- **Sharp Quadratic Upper Bound for the Bregman Divergence (`x ≥ m ∈ (0, 1]`)**:
`klPointwiseDiv x = -log x + (x - 1) ≤ (1 / (2 * m)) * (x - 1)²`! -/
theorem klPointwiseDiv_le_quad {m x : ℝ} (hm : 0 < m) (hm1 : m ≤ 1) (hx : m ≤ x) :
    klPointwiseDiv x ≤ (1 / (2 * m)) * (x - 1) ^ 2 := by
  let φ : ℝ → ℝ := fun t => (1 / (2 * m)) * (t - 1) ^ 2 - (t - 1) + Real.log t
  have hφ_deriv : ∀ t : ℝ, 0 < t → HasDerivAt φ ((t - 1) * (t - m) / (m * t)) t := by
    intro t ht
    have h1 : HasDerivAt (fun u : ℝ => u - 1) 1 t := (hasDerivAt_id t).sub_const 1
    have h2 : HasDerivAt (fun u : ℝ => (u - 1) ^ 2) (2 * (t - 1) ^ (2 - 1) * 1) t := h1.pow 2
    have h3 : HasDerivAt (fun u : ℝ => (1 / (2 * m)) * (u - 1) ^ 2)
        ((1 / (2 * m)) * (2 * (t - 1) ^ (2 - 1) * 1)) t := h2.const_mul _
    have h4 := (h3.sub h1).add (Real.hasDerivAt_log ht.ne')
    have heq : (1 / (2 * m)) * (2 * (t - 1) ^ (2 - 1) * 1) - 1 + t⁻¹ = (t - 1) * (t - m) / (m * t) := by
      have hmne : m ≠ 0 := hm.ne'
      have htne : t ≠ 0 := ht.ne'
      field_simp [hmne, htne]; ring
    rw [heq] at h4
    exact h4
  have hφ1 : φ 1 = 0 := by simp [φ]
  have hφx : 0 ≤ φ x := by
    by_cases hx1 : x ≤ 1
    · have hanti : AntitoneOn φ (Set.Icc m 1) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc m 1)
        · intro t ht
          exact (hφ_deriv t (lt_of_lt_of_le hm ht.1)).continuousAt.continuousWithinAt
        · intro t ht
          rw [interior_Icc] at ht
          exact (hφ_deriv t (lt_trans hm ht.1)).differentiableAt.differentiableWithinAt
        · intro t ht
          rw [interior_Icc] at ht
          rw [(hφ_deriv t (lt_trans hm ht.1)).deriv]
          exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith [ht.2]) (by linarith [ht.1]))
            (mul_nonneg hm.le (lt_trans hm ht.1).le)
      rw [← hφ1]
      exact hanti ⟨hx, hx1⟩ ⟨hm1, le_refl 1⟩ hx1
    · push Not at hx1
      have hmono : MonotoneOn φ (Set.Ici 1) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ici 1)
        · intro t ht
          exact (hφ_deriv t (lt_of_lt_of_le zero_lt_one ht)).continuousAt.continuousWithinAt
        · intro t ht
          rw [interior_Ici] at ht
          exact (hφ_deriv t (lt_trans zero_lt_one ht)).differentiableAt.differentiableWithinAt
        · intro t ht
          rw [interior_Ici, Set.mem_Ioi] at ht
          rw [(hφ_deriv t (lt_trans zero_lt_one ht)).deriv]
          exact div_nonneg (mul_nonneg (by linarith) (by linarith))
            (mul_nonneg hm.le (lt_trans zero_lt_one ht).le)
      rw [← hφ1]
      exact hmono (Set.mem_Ici.mpr (le_refl 1)) hx1.le hx1.le
  unfold klPointwiseDiv
  dsimp only [φ] at hφx
  linarith

/-- **Exact Martingale Increment Identity for Reverse-KL (`-E[log h_k]`)**:
for EVERY `k ≥ 2`, `taoReverseKL k - taoReverseKL (k - 1) = E[-log M_k] = E[klPointwiseDiv M_k]`! -/
theorem taoReverseKL_sub_eq_neg_log {k : ℕ} (hk : 2 ≤ k) :
    taoReverseKL k - taoReverseKL (k - 1) =
      taoHaarAvg (fun i : Fin (3 ^ (k - 1)) => -Real.log (taoSibMult 2 hk i)) := by
  unfold taoReverseKL
  rw [← taoHaarAvg_comp_taoParent hk (fun r => -Real.log (taoDensity (k - 1) r)), ← taoHaarAvg_sub_ws]
  congr 1; funext i
  rw [taoDensity_eq_parent_mul_sibMult hk i,
      Real.log_mul (taoDensity_pos_ws (by omega) _).ne' (taoSibMult_two_pos hk i).ne']
  ring

theorem taoReverseKL_sub_eq_bregman {k : ℕ} (hk : 2 ≤ k) :
    taoReverseKL k - taoReverseKL (k - 1) =
      taoHaarAvg (fun i : Fin (3 ^ (k - 1)) => klPointwiseDiv (taoSibMult 2 hk i)) := by
  rw [taoReverseKL_sub_eq_neg_log hk]
  have hmart := taoHaarAvg_parent_mul_sibMult_sub_one hk (fun _ => (1 : ℝ))
  simp only [one_mul] at hmart
  calc taoHaarAvg (fun i => -Real.log (taoSibMult 2 hk i))
      = taoHaarAvg (fun i => -Real.log (taoSibMult 2 hk i)) +
          taoHaarAvg (fun i => taoSibMult 2 hk i - 1) := by rw [hmart, add_zero]
    _ = taoHaarAvg (fun i => klPointwiseDiv (taoSibMult 2 hk i)) := by
          rw [← taoHaarAvg_add_ws]; rfl

theorem taoReverseKL_mono {k : ℕ} (hk : 2 ≤ k) :
    taoReverseKL (k - 1) ≤ taoReverseKL k := by
  have hdiff := taoReverseKL_sub_eq_bregman hk
  have hnn : 0 ≤ taoHaarAvg (fun i : Fin (3 ^ (k - 1)) => klPointwiseDiv (taoSibMult 2 hk i)) := by
    unfold taoHaarAvg
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => klPointwiseDiv_nonneg (taoSibMult_two_pos hk i))
  linarith

theorem taoReverseKL_one : taoReverseKL 1 = 0 := by
  unfold taoReverseKL taoHaarAvg
  have h1 : ∀ i : Fin (3 ^ 0), taoDensity 1 i = 1 := fun i => by
    rw [← taoNormDensityLam_two_eq_taoDensity (le_refl 1)]
    unfold taoNormDensityLam taoDensityLam; simp
  simp [h1]

theorem taoReverseKL_nonneg {k : ℕ} (hk : 1 ≤ k) : 0 ≤ taoReverseKL k := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  induction m with
  | zero => rw [taoReverseKL_one]
  | succ r ih => exact le_trans (ih (by omega)) (taoReverseKL_mono (k := r + 2) (by omega))

/-- Pointwise comparison `taoReverseKL k ≤ taoInvMean k - 1` (`-log x = log(x⁻¹) ≤ x⁻¹ - 1`). -/
theorem taoReverseKL_le_taoInvMean_sub_one {k : ℕ} (hk : 1 ≤ k) :
    taoReverseKL k ≤ taoInvMean k - 1 := by
  unfold taoReverseKL taoInvMean
  have h1 : (1 : ℝ) = taoHaarAvg (fun _ : Fin (3 ^ (k - 1)) => (1 : ℝ)) := by
    unfold taoHaarAvg
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hne : ((3 ^ (k - 1) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (three_pow_pos_ws _).ne'
    field_simp [hne]
  rw [h1, ← taoHaarAvg_sub_ws]
  unfold taoHaarAvg
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.sum_le_sum; intro i _
  have hpos : 0 < taoDensity k i := taoDensity_pos_ws hk i
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
  rw [Real.log_inv] at hlog
  exact hlog

/-- **Quadratic Harnack Upper Bounds on Reverse-KL Increments (`k ≥ 3`)**:
using `M_k > 1 / 3`, `Δ(-E[log h_k]) ≤ (3 / 2) * E[(M_k - 1)²] ≤ (9 / 2) * E[(M_k - 1)²]`! -/
theorem taoReverseKL_sub_le_three_halves {k : ℕ} (hk : 3 ≤ k) :
    taoReverseKL k - taoReverseKL (k - 1) ≤
      (3 / 2 : ℝ) * taoHaarAvg (fun i : Fin (3 ^ (k - 1)) => (taoSibMult 2 (by omega : 2 ≤ k) i - 1) ^ 2) := by
  rw [taoReverseKL_sub_eq_bregman (by omega : 2 ≤ k)]
  unfold taoHaarAvg
  rw [mul_left_comm, Finset.mul_sum _ _ (3 / 2 : ℝ)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.sum_le_sum; intro i _
  have hbr := (taoDensity_harnack_bracket_three_strict hk i).1
  have hq := klPointwiseDiv_le_quad (m := 1 / 3) (by norm_num) (by norm_num) hbr.le
  norm_num at hq
  exact hq

theorem taoReverseKL_sub_le_nine_halves {k : ℕ} (hk : 3 ≤ k) :
    taoReverseKL k - taoReverseKL (k - 1) ≤
      (9 / 2 : ℝ) * taoHaarAvg (fun i : Fin (3 ^ (k - 1)) => (taoSibMult 2 (by omega : 2 ≤ k) i - 1) ^ 2) := by
  have h32 := taoReverseKL_sub_le_three_halves hk
  have hnn : 0 ≤ taoHaarAvg (fun i : Fin (3 ^ (k - 1)) => (taoSibMult 2 (by omega : 2 ≤ k) i - 1) ^ 2) := by
    unfold taoHaarAvg
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  linarith

/-- Exact warm + cold decompositions of both martingale increments. -/
theorem taoInvMean_sub_eq_warm_add_cold {k : ℕ} (hk : 2 ≤ k) :
    taoInvMean k - taoInvMean (k - 1) = taoInvMeanWarmInc hk + taoInvMeanColdInc hk := by
  rw [taoInvMean_sub_eq hk]
  unfold taoInvMeanWarmInc taoInvMeanColdInc
  rw [← taoHaarAvg_add_ws]
  congr 1; funext i
  split_ifs <;> ring

theorem taoReverseKL_sub_eq_warm_add_cold {k : ℕ} (hk : 2 ≤ k) :
    taoReverseKL k - taoReverseKL (k - 1) = taoReverseKLWarmInc hk + taoReverseKLColdInc hk := by
  rw [taoReverseKL_sub_eq_bregman hk]
  unfold taoReverseKLWarmInc taoReverseKLColdInc
  rw [← taoHaarAvg_add_ws]
  congr 1; funext i
  split_ifs <;> ring

theorem taoInvMeanWarmInc_nonneg {k : ℕ} (hk : 2 ≤ k) : 0 ≤ taoInvMeanWarmInc hk := by
  unfold taoInvMeanWarmInc taoHaarAvg
  apply mul_nonneg (by positivity)
  apply Finset.sum_nonneg; intro i _
  split_ifs
  · have := taoDensity_pos_ws (by omega) (taoParent k i)
    have := taoSibMult_two_pos hk i
    positivity
  · rfl

theorem taoInvMeanColdInc_nonneg {k : ℕ} (hk : 2 ≤ k) : 0 ≤ taoInvMeanColdInc hk := by
  unfold taoInvMeanColdInc taoHaarAvg
  apply mul_nonneg (by positivity)
  apply Finset.sum_nonneg; intro i _
  split_ifs
  · rfl
  · have := taoDensity_pos_ws (by omega) (taoParent k i)
    have := taoSibMult_two_pos hk i
    positivity

theorem taoReverseKLWarmInc_nonneg {k : ℕ} (hk : 2 ≤ k) : 0 ≤ taoReverseKLWarmInc hk := by
  unfold taoReverseKLWarmInc taoHaarAvg
  apply mul_nonneg (by positivity)
  apply Finset.sum_nonneg; intro i _
  split_ifs
  · exact klPointwiseDiv_nonneg (taoSibMult_two_pos hk i)
  · rfl

theorem taoReverseKLColdInc_nonneg {k : ℕ} (hk : 2 ≤ k) : 0 ≤ taoReverseKLColdInc hk := by
  unfold taoReverseKLColdInc taoHaarAvg
  apply mul_nonneg (by positivity)
  apply Finset.sum_nonneg; intro i _
  split_ifs
  · rfl
  · exact klPointwiseDiv_nonneg (taoSibMult_two_pos hk i)

/-- Pointwise warm-set upper bound for `Δ Z_k(-1)` in terms of the 1-step `L¹` Cauchy norm (`k ≥ 3`). -/
theorem taoInvMeanWarmInc_le_l1_step {k : ℕ} (hk : 3 ≤ k) :
    taoInvMeanWarmInc (by omega : 2 ≤ k) ≤
      2 * (k : ℝ) ^ 4 * taoHaarAvg (fun i : Fin (3 ^ (k - 1)) =>
        |taoDensity k i - taoDensity (k - 1) (taoParent k i)|) := by
  unfold taoInvMeanWarmInc taoHaarAvg
  rw [mul_left_comm, Finset.mul_sum _ _ (2 * (k : ℝ) ^ 4)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.sum_le_sum; intro i _
  split_ifs with hwarm
  · set h := taoDensity (k - 1) (taoParent k i)
    set M := taoSibMult 2 (by omega : 2 ≤ k) i
    have hh_pos : 0 < h := taoDensity_pos_ws (by omega) (taoParent k i)
    obtain ⟨hM_lo, hM_hi⟩ := taoDensity_harnack_bracket_three_strict hk i
    have hM_pos : 0 < M := lt_trans (by norm_num) hM_lo
    have hM_sub : |M - 1| ≤ 2 / 3 := by
      rw [abs_le]; constructor <;> linarith
    have hM_sub_eq : |M - 1| = |taoDensity k i - h| / h := by
      have hh_ne : taoDensity (k - 1) (taoParent k i) ≠ 0 := hh_pos.ne'
      have h1 : M - 1 = (taoDensity k i - h) / h := by
        dsimp only [M, h]; rw [taoSibMult_two_eq (by omega) i]; field_simp [hh_ne]
      rw [h1, abs_div, abs_of_pos hh_pos]
    have hinv_le : h⁻¹ ≤ (k : ℝ) ^ 2 := by
      have hk2_pos : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
      have := inv_anti₀ (inv_pos.mpr hk2_pos) hwarm
      rwa [inv_inv] at this
    have hsq : (M - 1) ^ 2 = |M - 1| * |M - 1| := by rw [← sq, sq_abs]
    have hratio : |M - 1| / M ≤ 2 := by
      rw [div_le_iff₀ hM_pos]; linarith
    calc h⁻¹ * (M - 1) ^ 2 / M
        = h⁻¹ * (|M - 1| / M) * |M - 1| := by rw [hsq]; ring
      _ ≤ h⁻¹ * 2 * |M - 1| :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hratio (inv_nonneg.mpr hh_pos.le)) (abs_nonneg _)
      _ = 2 * (h⁻¹) ^ 2 * |taoDensity k i - h| := by rw [hM_sub_eq]; ring
      _ ≤ 2 * ((k : ℝ) ^ 2) ^ 2 * |taoDensity k i - h| := by
            have hsq_le : (h⁻¹) ^ 2 ≤ ((k : ℝ) ^ 2) ^ 2 :=
              sq_le_sq' (by linarith [inv_nonneg.mpr hh_pos.le]) hinv_le
            have h1 := mul_le_mul_of_nonneg_left hsq_le (by norm_num : (0 : ℝ) ≤ 2)
            exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
      _ = 2 * (k : ℝ) ^ 4 * |taoDensity k i - h| := by ring
  · positivity

/-- Pointwise warm-set upper bound for `Δ(-E[log h_k])` in terms of the 1-step `L¹` Cauchy norm (`k ≥ 3`). -/
theorem taoReverseKLWarmInc_le_l1_step {k : ℕ} (hk : 3 ≤ k) :
    taoReverseKLWarmInc (by omega : 2 ≤ k) ≤
      (k : ℝ) ^ 2 * taoHaarAvg (fun i : Fin (3 ^ (k - 1)) =>
        |taoDensity k i - taoDensity (k - 1) (taoParent k i)|) := by
  unfold taoReverseKLWarmInc taoHaarAvg
  rw [mul_left_comm, Finset.mul_sum _ _ ((k : ℝ) ^ 2)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.sum_le_sum; intro i _
  split_ifs with hwarm
  · set h := taoDensity (k - 1) (taoParent k i)
    set M := taoSibMult 2 (by omega : 2 ≤ k) i
    have hh_pos : 0 < h := taoDensity_pos_ws (by omega) (taoParent k i)
    obtain ⟨hM_lo, hM_hi⟩ := taoDensity_harnack_bracket_three_strict hk i
    have hM_sub : |M - 1| ≤ 2 / 3 := by
      rw [abs_le]; constructor <;> linarith
    have hM_sub_eq : |M - 1| = |taoDensity k i - h| / h := by
      have hh_ne : taoDensity (k - 1) (taoParent k i) ≠ 0 := hh_pos.ne'
      have h1 : M - 1 = (taoDensity k i - h) / h := by
        dsimp only [M, h]; rw [taoSibMult_two_eq (by omega) i]; field_simp [hh_ne]
      rw [h1, abs_div, abs_of_pos hh_pos]
    have hinv_le : h⁻¹ ≤ (k : ℝ) ^ 2 := by
      have hk2_pos : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
      have := inv_anti₀ (inv_pos.mpr hk2_pos) hwarm
      rwa [inv_inv] at this
    have hq := klPointwiseDiv_le_quad (m := 1 / 3) (by norm_num) (by norm_num) hM_lo.le
    norm_num at hq
    have hsq : (M - 1) ^ 2 = |M - 1| * |M - 1| := by rw [← sq, sq_abs]
    calc klPointwiseDiv M
        ≤ (3 / 2 : ℝ) * (M - 1) ^ 2 := hq
      _ = (3 / 2 : ℝ) * |M - 1| * |M - 1| := by rw [hsq]; ring
      _ ≤ (3 / 2 : ℝ) * (2 / 3 : ℝ) * |M - 1| :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM_sub (by norm_num)) (abs_nonneg _)
      _ = h⁻¹ * |taoDensity k i - h| := by rw [hM_sub_eq]; ring
      _ ≤ (k : ℝ) ^ 2 * |taoDensity k i - h| :=
            mul_le_mul_of_nonneg_right hinv_le (abs_nonneg _)
  · positivity

/-- **Unconditional Superpolynomial Decay of Warm-Set `Δ Z_k(-1)` (`O_A(k^{-A})` for ALL `A`)**:
directly from `taoDensity_l1_cauchy_superpoly` + level-3 Harnack bracket `1/3 < M_k < 39/25`! -/
theorem taoInvMeanWarmInc_superpoly :
    ∀ A : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ k : ℕ, (hk : 3 ≤ k) →
        taoInvMeanWarmInc (by omega : 2 ≤ k) ≤ C * (k : ℝ) ^ (-(A : ℝ)) := by
  intro A
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := taoDensity_l1_cauchy_superpoly (A + 4)
  refine ⟨2 * C₀ * (2 : ℝ) ^ (A + 4), by positivity, fun k hk => ?_⟩
  have h1 := taoInvMeanWarmInc_le_l1_step hk
  have hl1 := hC₀ (k - 1) k (by omega) (by omega)
  have hkm1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by
    have : 0 < k - 1 := by omega
    exact_mod_cast this
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk_le_2 : (k : ℝ) ≤ 2 * ((k - 1 : ℕ) : ℝ) := by
    have : k ≤ 2 * (k - 1) := by omega
    exact_mod_cast this
  have hpow_cmp : ((k - 1 : ℕ) : ℝ) ^ (-((A + 4 : ℕ) : ℝ)) ≤
      (2 : ℝ) ^ (A + 4) * (k : ℝ) ^ (-((A + 4 : ℕ) : ℝ)) := by
    rw [Real.rpow_neg hkm1_pos.le, Real.rpow_neg hk_pos.le,
        Real.rpow_natCast, Real.rpow_natCast]
    have hmul : (k : ℝ) ^ (A + 4) ≤ (2 : ℝ) ^ (A + 4) * ((k - 1 : ℕ) : ℝ) ^ (A + 4) := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ hk_pos.le hk_le_2 (A + 4)
    have hden1 : 0 < ((k - 1 : ℕ) : ℝ) ^ (A + 4) := pow_pos hkm1_pos _
    have hden2 : 0 < (k : ℝ) ^ (A + 4) := pow_pos hk_pos _
    rw [inv_eq_one_div, inv_eq_one_div, mul_one_div, div_le_div_iff₀ hden1 hden2]
    linarith
  have hcombine : (k : ℝ) ^ 4 * (k : ℝ) ^ (-((A + 4 : ℕ) : ℝ)) = (k : ℝ) ^ (-(A : ℝ)) := by
    rw [← Real.rpow_natCast (k : ℝ) 4, ← Real.rpow_add hk_pos]
    congr 1; push_cast; ring
  calc taoInvMeanWarmInc (by omega : 2 ≤ k)
      ≤ 2 * (k : ℝ) ^ 4 * taoHaarAvg (fun i => |taoDensity k i - taoDensity (k - 1) (taoParent k i)|) := h1
    _ ≤ 2 * (k : ℝ) ^ 4 * (C₀ * ((k - 1 : ℕ) : ℝ) ^ (-((A + 4 : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left hl1 (by positivity)
    _ ≤ 2 * (k : ℝ) ^ 4 * (C₀ * ((2 : ℝ) ^ (A + 4) * (k : ℝ) ^ (-((A + 4 : ℕ) : ℝ)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_cmp hC₀_pos.le) (by positivity)
    _ = 2 * C₀ * (2 : ℝ) ^ (A + 4) * ((k : ℝ) ^ 4 * (k : ℝ) ^ (-((A + 4 : ℕ) : ℝ))) := by ring
    _ = 2 * C₀ * (2 : ℝ) ^ (A + 4) * (k : ℝ) ^ (-(A : ℝ)) := by rw [hcombine]

/-- **Unconditional Superpolynomial Decay of Warm-Set `Δ(-E[log h_k])` (`O_A(k^{-A})` for ALL `A`)**:
directly from `taoDensity_l1_cauchy_superpoly` + level-3 Harnack bracket `1/3 < M_k < 39/25`! -/
theorem taoReverseKLWarmInc_superpoly :
    ∀ A : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ k : ℕ, (hk : 3 ≤ k) →
        taoReverseKLWarmInc (by omega : 2 ≤ k) ≤ C * (k : ℝ) ^ (-(A : ℝ)) := by
  intro A
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := taoDensity_l1_cauchy_superpoly (A + 2)
  refine ⟨C₀ * (2 : ℝ) ^ (A + 2), by positivity, fun k hk => ?_⟩
  have h1 := taoReverseKLWarmInc_le_l1_step hk
  have hl1 := hC₀ (k - 1) k (by omega) (by omega)
  have hkm1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by
    have : 0 < k - 1 := by omega
    exact_mod_cast this
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk_le_2 : (k : ℝ) ≤ 2 * ((k - 1 : ℕ) : ℝ) := by
    have : k ≤ 2 * (k - 1) := by omega
    exact_mod_cast this
  have hpow_cmp : ((k - 1 : ℕ) : ℝ) ^ (-((A + 2 : ℕ) : ℝ)) ≤
      (2 : ℝ) ^ (A + 2) * (k : ℝ) ^ (-((A + 2 : ℕ) : ℝ)) := by
    rw [Real.rpow_neg hkm1_pos.le, Real.rpow_neg hk_pos.le,
        Real.rpow_natCast, Real.rpow_natCast]
    have hmul : (k : ℝ) ^ (A + 2) ≤ (2 : ℝ) ^ (A + 2) * ((k - 1 : ℕ) : ℝ) ^ (A + 2) := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ hk_pos.le hk_le_2 (A + 2)
    have hden1 : 0 < ((k - 1 : ℕ) : ℝ) ^ (A + 2) := pow_pos hkm1_pos _
    have hden2 : 0 < (k : ℝ) ^ (A + 2) := pow_pos hk_pos _
    rw [inv_eq_one_div, inv_eq_one_div, mul_one_div, div_le_div_iff₀ hden1 hden2]
    linarith
  have hcombine : (k : ℝ) ^ 2 * (k : ℝ) ^ (-((A + 2 : ℕ) : ℝ)) = (k : ℝ) ^ (-(A : ℝ)) := by
    rw [← Real.rpow_natCast (k : ℝ) 2, ← Real.rpow_add hk_pos]
    congr 1; push_cast; ring
  calc taoReverseKLWarmInc (by omega : 2 ≤ k)
      ≤ (k : ℝ) ^ 2 * taoHaarAvg (fun i => |taoDensity k i - taoDensity (k - 1) (taoParent k i)|) := h1
    _ ≤ (k : ℝ) ^ 2 * (C₀ * ((k - 1 : ℕ) : ℝ) ^ (-((A + 2 : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left hl1 (by positivity)
    _ ≤ (k : ℝ) ^ 2 * (C₀ * ((2 : ℝ) ^ (A + 2) * (k : ℝ) ^ (-((A + 2 : ℕ) : ℝ)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_cmp hC₀_pos.le) (by positivity)
    _ = C₀ * (2 : ℝ) ^ (A + 2) * ((k : ℝ) ^ 2 * (k : ℝ) ^ (-((A + 2 : ℕ) : ℝ))) := by ring
    _ = C₀ * (2 : ℝ) ^ (A + 2) * (k : ℝ) ^ (-(A : ℝ)) := by rw [hcombine]

private lemma sum_inv_sq_shift_three_le (N : ℕ) :
    ∑ j ∈ Finset.range N, ((j + 3 : ℕ) : ℝ) ^ (-(2 : ℝ)) ≤ 1 / 2 := by
  have htele : ∀ n : ℕ,
      ∑ j ∈ Finset.range n, (1 / ((j + 2 : ℕ) : ℝ) - 1 / ((j + 3 : ℕ) : ℝ)) =
        1 / 2 - 1 / ((n + 2 : ℕ) : ℝ) := by
    intro n
    induction n with
    | zero => simp
    | succ r ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast; ring
  have hterm : ∀ j : ℕ,
      ((j + 3 : ℕ) : ℝ) ^ (-(2 : ℝ)) ≤ 1 / ((j + 2 : ℕ) : ℝ) - 1 / ((j + 3 : ℕ) : ℝ) := by
    intro j
    have h2 : (0 : ℝ) < ((j + 2 : ℕ) : ℝ) := by positivity
    have h3 : (0 : ℝ) < ((j + 3 : ℕ) : ℝ) := by positivity
    rw [Real.rpow_neg h3.le, Real.rpow_two, inv_eq_one_div]
    have hdiff : 1 / ((j + 2 : ℕ) : ℝ) - 1 / ((j + 3 : ℕ) : ℝ) =
        1 / (((j + 2 : ℕ) : ℝ) * ((j + 3 : ℕ) : ℝ)) := by
      field_simp [h2.ne', h3.ne']; push_cast; ring
    rw [hdiff, div_le_div_iff₀ (sq_pos_of_pos h3) (mul_pos h2 h3)]
    have hle : ((j + 2 : ℕ) : ℝ) ≤ ((j + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : j + 2 ≤ j + 3)
    nlinarith
  calc ∑ j ∈ Finset.range N, ((j + 3 : ℕ) : ℝ) ^ (-(2 : ℝ))
      ≤ ∑ j ∈ Finset.range N, (1 / ((j + 2 : ℕ) : ℝ) - 1 / ((j + 3 : ℕ) : ℝ)) :=
        Finset.sum_le_sum fun j _ => hterm j
    _ = 1 / 2 - 1 / ((N + 2 : ℕ) : ℝ) := htele N
    _ ≤ 1 / 2 := by
        have : (0 : ℝ) ≤ 1 / ((N + 2 : ℕ) : ℝ) := by positivity
        linarith

/-- **Unconditional Finite-Prefix-Sum Summability of Warm-Set Increments**:
both `∑_{j < N} taoInvMeanWarmInc (j + 3)` and `∑_{j < N} taoReverseKLWarmInc (j + 3)`
are UNIFORMLY bounded in `N`! -/
theorem taoInvMeanWarmInc_prefix_sums_bounded :
    ∃ B : ℝ, 0 < B ∧ ∀ N : ℕ,
      ∑ j ∈ Finset.range N, taoInvMeanWarmInc (k := j + 3) (by omega) ≤ B := by
  obtain ⟨C, hC_pos, hC⟩ := taoInvMeanWarmInc_superpoly 2
  refine ⟨C / 2, by positivity, fun N => ?_⟩
  calc ∑ j ∈ Finset.range N, taoInvMeanWarmInc (k := j + 3) (by omega)
      ≤ ∑ j ∈ Finset.range N, C * ((j + 3 : ℕ) : ℝ) ^ (-(2 : ℝ)) :=
        Finset.sum_le_sum fun j _ => hC (j + 3) (by omega)
    _ = C * ∑ j ∈ Finset.range N, ((j + 3 : ℕ) : ℝ) ^ (-(2 : ℝ)) := (Finset.mul_sum _ _ _).symm
    _ ≤ C * (1 / 2) := mul_le_mul_of_nonneg_left (sum_inv_sq_shift_three_le N) hC_pos.le
    _ = C / 2 := by ring

theorem taoReverseKLWarmInc_prefix_sums_bounded :
    ∃ B : ℝ, 0 < B ∧ ∀ N : ℕ,
      ∑ j ∈ Finset.range N, taoReverseKLWarmInc (k := j + 3) (by omega) ≤ B := by
  obtain ⟨C, hC_pos, hC⟩ := taoReverseKLWarmInc_superpoly 2
  refine ⟨C / 2, by positivity, fun N => ?_⟩
  calc ∑ j ∈ Finset.range N, taoReverseKLWarmInc (k := j + 3) (by omega)
      ≤ ∑ j ∈ Finset.range N, C * ((j + 3 : ℕ) : ℝ) ^ (-(2 : ℝ)) :=
        Finset.sum_le_sum fun j _ => hC (j + 3) (by omega)
    _ = C * ∑ j ∈ Finset.range N, ((j + 3 : ℕ) : ℝ) ^ (-(2 : ℝ)) := (Finset.mul_sum _ _ _).symm
    _ ≤ C * (1 / 2) := mul_le_mul_of_nonneg_left (sum_inv_sq_shift_three_le N) hC_pos.le
    _ = C / 2 := by ring

private lemma taoInvMean_telescoping (N : ℕ) :
    taoInvMean (N + 2) = taoInvMean 2 +
      ∑ j ∈ Finset.range N, taoInvMeanWarmInc (k := j + 3) (by omega) +
      ∑ j ∈ Finset.range N, taoInvMeanColdInc (k := j + 3) (by omega) := by
  induction N with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hstep := taoInvMean_sub_eq_warm_add_cold (k := r + 3) (by omega)
    have hsub : r + 3 - 1 = r + 2 := by omega
    rw [hsub] at hstep
    linarith

private lemma taoReverseKL_telescoping (N : ℕ) :
    taoReverseKL (N + 2) = taoReverseKL 2 +
      ∑ j ∈ Finset.range N, taoReverseKLWarmInc (k := j + 3) (by omega) +
      ∑ j ∈ Finset.range N, taoReverseKLColdInc (k := j + 3) (by omega) := by
  induction N with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hstep := taoReverseKL_sub_eq_warm_add_cold (k := r + 3) (by omega)
    have hsub : r + 3 - 1 = r + 2 := by omega
    rw [hsub] at hstep
    linarith

/-- **Cold-Tail Isolation for `Z_k(-1)`**:
uniform boundedness of `Z_k(-1) = E[h_k^{-1}]` reduces STRICTLY to the finite prefix sums
of the cold-tail increments `taoInvMeanColdInc` on `{h_{k-1} < k^{-2}}`! -/
theorem taoInvMean_bounded_of_cold_prefix_sums_bounded
    {B_cold : ℝ} (hB_cold : ∀ N : ℕ, ∑ j ∈ Finset.range N, taoInvMeanColdInc (k := j + 3) (by omega) ≤ B_cold) :
    ∃ M : ℝ, 0 < M ∧ ∀ k : ℕ, 1 ≤ k → taoInvMean k ≤ M := by
  obtain ⟨B_warm, hB_warm_pos, hB_warm⟩ := taoInvMeanWarmInc_prefix_sums_bounded
  have h2_pos : 0 < taoInvMean 2 := by
    unfold taoInvMean taoHaarAvg
    apply mul_pos (by positivity)
    exact Finset.sum_pos (fun i _ => inv_pos.mpr (taoDensity_pos_ws (by decide) i))
      ⟨⟨0, by decide⟩, Finset.mem_univ _⟩
  have hB_cold_nn : 0 ≤ B_cold := by
    have h0 := hB_cold 0; simp at h0; exact h0
  refine ⟨taoInvMean 2 + B_warm + B_cold, by linarith, fun k hk => ?_⟩
  by_cases hk1 : k = 1
  · subst hk1
    have h12 := taoInvMean_mono (k := 2) (by decide)
    linarith
  · obtain ⟨N, rfl⟩ : ∃ N, k = N + 2 := ⟨k - 2, by omega⟩
    rw [taoInvMean_telescoping N]
    linarith [hB_warm N, hB_cold N]

/-- **Sub-Unit Negative Moments Corollary**:
any uniform bound `taoInvMean k ≤ M` immediately yields uniform bounds on EVERY negative
moment `E[h_k^{-s}] ≤ 1 + M` for ALL `0 < s ≤ 1` (and `taoReverseKL k ≤ M - 1`)! -/
theorem taoDensity_neg_moments_unit_of_invMean_bounded
    {M : ℝ} (hM : ∀ k : ℕ, 1 ≤ k → taoInvMean k ≤ M) :
    (∀ s : ℝ, 0 < s → s ≤ 1 → ∀ k : ℕ, 1 ≤ k →
      taoHaarAvg (fun i : Fin (3 ^ (k - 1)) => (taoDensity k i) ^ (-s)) ≤ 1 + M) ∧
    (∀ k : ℕ, 1 ≤ k → taoReverseKL k ≤ M - 1) := by
  constructor
  · intro s hs hs1 k hk
    have hle : taoHaarAvg (fun i : Fin (3 ^ (k - 1)) => (taoDensity k i) ^ (-s)) ≤
        taoHaarAvg (fun i : Fin (3 ^ (k - 1)) => 1 + (taoDensity k i)⁻¹) := by
      unfold taoHaarAvg
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sum_le_sum; intro i _
      have hpos : 0 < taoDensity k i := taoDensity_pos_ws hk i
      have hinv : 0 < (taoDensity k i)⁻¹ := inv_pos.mpr hpos
      rw [Real.rpow_neg hpos.le, ← Real.inv_rpow hpos.le]
      by_cases hy : (taoDensity k i)⁻¹ ≤ 1
      · have h1 : ((taoDensity k i)⁻¹) ^ s ≤ 1 := by
          calc ((taoDensity k i)⁻¹) ^ s ≤ (1 : ℝ) ^ s := Real.rpow_le_rpow hinv.le hy hs.le
            _ = 1 := Real.one_rpow s
        linarith
      · push Not at hy
        have h1 : ((taoDensity k i)⁻¹) ^ s ≤ (taoDensity k i)⁻¹ := by
          calc ((taoDensity k i)⁻¹) ^ s ≤ ((taoDensity k i)⁻¹) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le hy.le hs1
            _ = (taoDensity k i)⁻¹ := Real.rpow_one _
        linarith
    have h1 : taoHaarAvg (fun _ : Fin (3 ^ (k - 1)) => (1 : ℝ)) = 1 := by
      unfold taoHaarAvg
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      have hne : ((3 ^ (k - 1) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (three_pow_pos_ws _).ne'
      field_simp [hne]
    rw [taoHaarAvg_add_ws, h1] at hle
    have hMk := hM k hk
    unfold taoInvMean at hMk
    linarith
  · intro k hk
    linarith [taoReverseKL_le_taoInvMean_sub_one hk, hM k hk]

/-- **Cold-Tail Isolation for Reverse-KL `-E[log h_k]` & Positive Geometric Mean**:
uniform boundedness of `taoReverseKL k` (equivalently uniform strictly positive lower bound
on the geometric mean `exp(E[log h_k])`) reduces STRICTLY to the cold-tail finite prefix sums
`∑_{j < N} taoReverseKLColdInc (j + 3)` on `{h_{k-1} < k^{-2}}`! -/
theorem taoReverseKL_bounded_of_cold_prefix_sums_bounded
    {B_cold : ℝ} (hB_cold : ∀ N : ℕ, ∑ j ∈ Finset.range N, taoReverseKLColdInc (k := j + 3) (by omega) ≤ B_cold) :
    ∃ B : ℝ, 0 ≤ B ∧
      (∀ k : ℕ, 1 ≤ k → taoReverseKL k ≤ B) ∧
      (∀ k : ℕ, 1 ≤ k → Real.exp (-B) ≤ Real.exp (-taoReverseKL k)) := by
  obtain ⟨B_warm, hB_warm_pos, hB_warm⟩ := taoReverseKLWarmInc_prefix_sums_bounded
  have h2_nn : 0 ≤ taoReverseKL 2 := taoReverseKL_nonneg (by decide)
  have hB_cold_nn : 0 ≤ B_cold := by
    have h0 := hB_cold 0; simp at h0; exact h0
  set B := taoReverseKL 2 + B_warm + B_cold
  have hB_nn : 0 ≤ B := by linarith
  have hbound : ∀ k : ℕ, 1 ≤ k → taoReverseKL k ≤ B := by
    intro k hk
    by_cases hk1 : k = 1
    · subst hk1; rw [taoReverseKL_one]; exact hB_nn
    · obtain ⟨N, rfl⟩ : ∃ N, k = N + 2 := ⟨k - 2, by omega⟩
      rw [taoReverseKL_telescoping N]
      linarith [hB_warm N, hB_cold N]
  exact ⟨B, hB_nn, hbound, fun k hk => Real.exp_le_exp.mpr (neg_le_neg (hbound k hk))⟩

/-- **Master Summary Theorem — Wall-1 `3`-Adic Sobolev, Besov, Martingale Harnack & Spectral-Gap Synthesis**:
bundles all four pillars of `Wall1SobolevAndSpectralGap`:
1. Exact `3`-adic martingale (`taoNormDensityLam_martingale`), level-3 strict Harnack bracket
   `1 / 3 < M_k < 39 / 25` (`k ≥ 3`), and Fekete lower bound `(1598 / 9709)^((k - 1) / 2)`.
2. Unconditional `1 / 2`-contraction of `L_2` in `B^{-1}_{1,1}(ℤ_3)` (`klNormStep_two_besovNegNorm_half`)
   and unconditional `2^{-k}` `L¹` convergence on every fixed `mod 3^m` cylinder.
3. Complete Barriers 7 & 8 + Perron–Haar super-eigenvector barrier (refuting 1-step `L²(1^⊥)`,
   `H^s (s > 0)`, `Lip_α`, `B^s_{p,1}`, homogeneous `R_max^{(m)}` / `M_m`, and 1-step `K_2` negative
   moments for all `q > log 3 / log(32 / 9)` inside `ℋ(1/3, 39/25)`).
4. Exact Reverse-KL & `Δ Z_k(-1)` martingale increment reductions with unconditional `O_A(k^{-A})`
   superpolynomial warm-set decay, isolating both `sup_k Z_k(-1) < ∞` and `sup_k (-E[log h_k]) < ∞`
   strictly to the cold tail `{h_{k-1} < k^{-2}}`. -/
theorem wall1_sobolev_spectral_gap_master :
    -- Pillar 1: Exact martingale + strict level-3 Harnack bracket + Fekete lower bound
    (∀ (k : ℕ) (hk : 3 ≤ k) (i : Fin (3 ^ (k - 1))),
      (1 / 3 : ℝ) < taoSibMult 2 (by omega : 2 ≤ k) i ∧
      taoSibMult 2 (by omega : 2 ≤ k) i < (39 / 25 : ℝ) ∧
      (1598 / 9709 : ℝ) ^ (((k - 1 : ℕ) : ℝ) / 2) ≤ taoDensity k i) ∧
    -- Pillar 2: 1-step `B^{-1}_{1,1}` half-contraction at `λ = 2` + unconditional `2^{-k}` cylinder convergence
    (∀ (n : ℕ) (f : Fin (3 ^ n) → ℝ), haarMean f = 0 →
      besovNegNorm 1 (klNormStep 2 f) ≤ (1 / 2 : ℝ) * besovNegNorm 1 f) ∧
    (∀ (m k : ℕ) (hmk : m ≤ k),
      haarMean (fun r : Fin (3 ^ m) =>
        |projMod3 (Nat.le_succ_of_le hmk) (klNormIter 2 (k + 1)) r - projMod3 hmk (klNormIter 2 k) r|) ≤
        (3 : ℝ) ^ m * (1 / 2 : ℝ) ^ k * besovNegNorm 1 (fun i => klNormIter 2 1 i - 1)) ∧
    -- Pillar 3: Barriers 7, Perron–Haar, and Barrier 8
    (haarMean (fun i => (barrier7Witness9 i) ^ 2) <
      haarMean (fun i => (klNormStep 2 barrier7Witness9 i) ^ 2)) ∧
    (∀ (m : ℕ) (hm : 2 ≤ m) (lam ρ : ℝ), 1 < lam → ρ ≤ 1 →
      ∀ v : Fin (3 ^ (m - 1)) → ℝ, (∀ i, 0 < v i) →
        (∃ i, ρ * v i < taoRMaxOp hm lam v i) ∧ (∃ i, ρ * v i < taoL2MeanOp hm lam v i)) ∧
    (∀ q : ℝ, Real.log 3 / Real.log (32 / 9) < q →
      InHarnackCone (1 / 3) (39 / 25) barrier8Witness3 ∧
      taoHaarAvg (fun i => (barrier8Witness3 i) ^ (-q)) <
        taoHaarAvg (fun i => (taoNormStepLam (by decide : 2 ≤ 3) 2 barrier8Witness3 i) ^ (-q))) ∧
    -- Pillar 4: Exact Reverse-KL & `Δ Z_k(-1)` warm-set superpolynomial decay
    (∀ A : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, (hk : 3 ≤ k) →
      taoInvMeanWarmInc (by omega : 2 ≤ k) ≤ C * (k : ℝ) ^ (-(A : ℝ))) ∧
    (∀ A : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, (hk : 3 ≤ k) →
      taoReverseKLWarmInc (by omega : 2 ≤ k) ≤ C * (k : ℝ) ^ (-(A : ℝ))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk i
    obtain ⟨hlo, hhi⟩ := taoDensity_harnack_bracket_three_strict hk i
    exact ⟨hlo, hhi, taoDensity_pointwise_lower_level3 hk i⟩
  · intro n f hf
    exact klNormStep_two_besovNegNorm_half hf
  · intro m k hmk
    exact klNormIter_two_cylinder_L1_exp_decay hmk
  · exact barrier7_L2_oneStep_expansion_two
  · intro m hm lam ρ hlam hρ v hv
    exact ⟨perron_haar_barrier_RMax hm hlam hρ v hv, perron_haar_barrier_L2Mean hm hlam hρ v hv⟩
  · intro q hq
    exact ⟨inHarnackCone_barrier8Witness3, barrier8_harnack_refutes_oneStep_all_q_gt_threshold hq⟩
  · exact taoInvMeanWarmInc_superpoly
  · exact taoReverseKLWarmInc_superpoly

end ReverseKLAndInvMeanReductions

end
