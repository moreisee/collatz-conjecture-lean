module

public import Collatz.KrasikovLagarias
public import Collatz.KrasikovOperator
public import Collatz.KrasikovTaoDuality

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Wall-1 Unconditional Laplace Tail, Relaxed Polynomial-`t` Reduction, Exact Barriers, & `m = 7` Decay

This module formalizes all seven unconditional Wall-1 theorems of
`research/krasikov_conjecture11_laplace_na_attack.md` (Report U) using purely finite sums over
`Fin (3 ^ n)` with strictly standard Lean foundations:

1. **Unconditional `(H1)` (`LaplaceUniformTail`) for `taoDensity` at `λ = 2` (Every `t₀ > 0`)**:
   - Exact constant mod-3 residue means `(8/7, 2/7, 11/7)` for every `k ≥ 2` (`taoDensity_res_mean_exact`).
   - Elementary secant-convexity bound on `exp(-t * x)` (`exp_neg_le_secant_min`).
   - Full unconditional `taoDensity_laplace_uniform_tail` via `taoDensity_l1_cauchy_superpoly`.
2. **Tightened Relaxed-Slack, Polynomial-`t` Theorem 3.4**:
   - Compact polynomial box `[0, N) × [t₀, T]` with monotone `D3` argument `t` (`LaplaceNegAssocRelaxedOn`),
     stretched-exponential slack `exp(δ * c * t^(1/4))` (`δ ≤ 14/100`), explicit `T_N = max t₀ (((2 N log 3)/c)^4)`,
     direct Chernoff floor `Ω(N^(-3))`, and full Conjecture 1.1 bridge (`reachesOneCount_all_eps_of_relaxed_poly_H2`).
3. **Unconditional Exact `Odom+` (9-State) & `Odom-` (27-State) Refutation of `(H2)` (`LaplaceNegAssoc`)**:
   - Exact rational odometer cascades `odomTwoIter` / `odomTwoIterQ`, formal proof that `Odom-` shares the
     exact Collatz mod-3 cycle (`odomMinus_mod3_cycle_eq_collatz`), and pure-integer binary-squaring
     certificate bounds proving `R₂ > 105/100 > 1` for `Odom+` (`n = 2 → 3`) and `R₂ > 110/100 > 1`
     for `Odom-` (`n = 3 → 4`) at `λ = 2, t = 4`.
4. **Exact Scalar `L²` Identity, 5-Line `b₂(λ) < 1`, Real-Space Top-Shell Exponential Decay,
   Renewal Word-Projection Identity, & Finite-`m` Pointwise Cone Impossibility**:
   - `klNormStep_L2_exact_identity`, `klDiagL2Factor_two`, `klDiagL2Factor_lt_one` (`∀ λ ∈ (0, 2)`).
   - Exact mod-3 conditional-mean recurrence & lower bound `25/192 ≤ ν_n^(r)`.
   - Zero-complex real-space top-shell decay `topShellEnergy_klNormStep` & `topShellEnergy_klNormIter`.
   - Exact renewal word-projection identity `projMod3_klNormWord_eq_const_one`.
   - Finite-`m` pointwise cold-spot cone barrier `finite_m_pointwise_cone_implies_klMinOp_subeig`.
5. **Unconditional `3`-Adic Hot-Spot `(3/2)^(k-1)` / `u₃^n` Theorems at `y = -1` (`3^k - 1`)**:
   - `taoDensity_hotspot_lower_bound`, `klNormIter_hotspot_lower_bound`, `syrMeasure_hotspot_lower_bound`.
6. **Exact `mod 2^r` Collapse Theorem (`γ_{r, k} = γ_{1, k}` for ALL `r ≥ 1, k ≥ 2`)**:
   - Exact-equality coupled-modulus dual LP feasibility `KLDualFeasible r k gamma`, constructive lift
     `klDualFeasible_lift_succ` (with `0/0` boundary fallback), projection `klDualFeasible_proj_succ`,
     and full equivalence `klDualFeasible_iff_one`.
7. **Exact `L^(-q)` Jensen–Hölder Minimax Duality Barrier & `m = 7` Sparse-Resolvent Decay**:
   - `jensen_holder_minimax_duality` (`J_{m,q,v} w^(-q) ≥ (M_{m,q} w)^(-q)`) and
     `jensen_closure_implies_strict_min_subeig` (`γ < γ_{m+1}` ceiling).
   - Abstract sparse-resolvent soundness engine `taoDensityLam_inv_mean_exp_decay_of_sparse_cert` and
     concrete `m = 7` `TriTree` certificate proving unconditional exponential decay
     `E[(taoDensityLam (2^(9/10)) k)^(-1)] ≤ C * (995/1000)^k → 0`
     (`taoDensityLam_inv_mean_exp_decay_gamma_nine_tenths`,
      `taoDensityLam_inv_mean_exp_decay_gamma_nine_tenths_all`).
-/

@[expose] public section

/-!
## 0. Private Shared Finite-Sum & `Fin (3 ^ n)` Re-indexing Helpers
-/

section SharedHelpers

private theorem w3pow_pos (n : ℕ) : 0 < 3 ^ n :=
  Nat.pow_pos (by decide)

private theorem nat_add_mul_lt {a b M N : ℕ} (ha : a < M) (hb : b < N) :
    a + b * M < N * M := by
  have h1 : b + 1 ≤ N := hb
  have h2 : (b + 1) * M ≤ N * M := Nat.mul_le_mul_right M h1
  nlinarith only [ha, h2]

private theorem w3mul_sub_one {k : ℕ} (hk : 1 ≤ k) : 3 * 3 ^ (k - 1) = 3 ^ k := by
  conv_rhs => rw [show k = (k - 1) + 1 by omega, pow_succ']

private theorem w3mul_sub_two {k : ℕ} (hk : 2 ≤ k) : 3 * 3 ^ (k - 2) = 3 ^ (k - 1) := by
  conv_rhs => rw [show k - 1 = (k - 2) + 1 by omega, pow_succ']

private theorem w_sum_fin_mod3_filter {n : ℕ} (r : ℕ) (hr : r < 3) (g : Fin (3 ^ (n + 1)) → ℝ) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin (3 ^ (n + 1)) => i.val % 3 = r), g i =
      ∑ q : Fin (3 ^ n), g ⟨3 * q.val + r, by have := q.isLt; have := pow_succ' 3 n; omega⟩ := by
  symm
  refine Finset.sum_nbij
    (fun q : Fin (3 ^ n) => (⟨3 * q.val + r, by have := q.isLt; have := pow_succ' 3 n; omega⟩ : Fin (3 ^ (n + 1))))
    ?_ ?_ ?_ ?_
  · intro q _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  · intro q₁ _ q₂ _ h
    apply Fin.ext
    have hv := congrArg Fin.val h
    dsimp only at hv
    omega
  · intro i hi
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    refine ⟨⟨i.val / 3, by have := i.isLt; have := pow_succ' 3 n; omega⟩, Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
    apply Fin.ext
    dsimp only
    omega
  · intro _ _; rfl

private theorem w_sum_fin_mod3_split {n : ℕ} (g : Fin (3 ^ (n + 1)) → ℝ) :
    ∑ i : Fin (3 ^ (n + 1)), g i =
      (∑ q : Fin (3 ^ n), g ⟨3 * q.val, by have := q.isLt; have := pow_succ' 3 n; omega⟩) +
      (∑ q : Fin (3 ^ n), g ⟨3 * q.val + 1, by have := q.isLt; have := pow_succ' 3 n; omega⟩) +
      (∑ q : Fin (3 ^ n), g ⟨3 * q.val + 2, by have := q.isLt; have := pow_succ' 3 n; omega⟩) := by
  let S0 := Finset.univ.filter (fun i : Fin (3 ^ (n + 1)) => i.val % 3 = 0)
  let S1 := Finset.univ.filter (fun i : Fin (3 ^ (n + 1)) => i.val % 3 = 1)
  let S2 := Finset.univ.filter (fun i : Fin (3 ^ (n + 1)) => i.val % 3 = 2)
  have hu : (Finset.univ : Finset (Fin (3 ^ (n + 1)))) = S0 ∪ (S1 ∪ S2) := by
    ext i; simp only [S0, S1, S2, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    omega
  have hd12 : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]; intro i h1 h2
    simp only [S1, S2, Finset.mem_filter] at h1 h2; omega
  have hd0 : Disjoint S0 (S1 ∪ S2) := by
    rw [Finset.disjoint_left]; intro i h0 h12
    simp only [S0, S1, S2, Finset.mem_union, Finset.mem_filter] at h0 h12; omega
  conv_lhs => rw [hu]
  rw [Finset.sum_union hd0, Finset.sum_union hd12,
      w_sum_fin_mod3_filter 0 (by decide),
      w_sum_fin_mod3_filter 1 (by decide),
      w_sum_fin_mod3_filter 2 (by decide)]
  simp only [add_zero]
  ring

private theorem w_sum_fin_lift3 {n : ℕ} (g : Fin (3 ^ (n + 1)) → ℝ) :
    ∑ i : Fin (3 ^ (n + 1)), g i =
      ∑ r : Fin (3 ^ n),
        (g ⟨r.val, lt_trans r.isLt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self n))⟩ +
         g ⟨r.val + 3 ^ n, by have := r.isLt; have := pow_succ' 3 n; omega⟩ +
         g ⟨r.val + 2 * 3 ^ n, by have := r.isLt; have := pow_succ' 3 n; omega⟩) := by
  let e : Fin (3 ^ n) × Fin 3 ≃ Fin (3 ^ (n + 1)) :=
    { toFun := fun p => ⟨p.1.val + p.2.val * 3 ^ n, by
        have := pow_succ' 3 n; linarith [nat_add_mul_lt p.1.isLt p.2.isLt]⟩
      invFun := fun i => (⟨i.val % 3 ^ n, Nat.mod_lt _ (w3pow_pos n)⟩,
        ⟨i.val / 3 ^ n, Nat.div_lt_of_lt_mul (by have := i.isLt; have := pow_succ' 3 n; linarith)⟩)
      left_inv := fun ⟨r, s⟩ => by
        ext
        · dsimp only; rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt]
        · dsimp only; rw [Nat.add_mul_div_right _ _ (w3pow_pos n), Nat.div_eq_of_lt r.isLt, zero_add]
      right_inv := fun i => by ext; dsimp only; rw [mul_comm, Nat.mod_add_div] }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro r _
  rw [Fin.sum_univ_three]
  dsimp only [e, Equiv.coe_fn_mk, Fin.val_zero, Fin.val_one, Fin.val_two]
  simp only [zero_mul, add_zero, one_mul]

private theorem w_sum_fin_mod_three_pow_succ {n : ℕ} (f : Fin (3 ^ n) → ℝ) :
    ∑ i : Fin (3 ^ (n + 1)), f ⟨i.val % 3 ^ n, Nat.mod_lt _ (w3pow_pos n)⟩ =
      3 * ∑ r : Fin (3 ^ n), f r := by
  rw [w_sum_fin_lift3, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  have h0 : (⟨r.val % 3 ^ n, Nat.mod_lt _ (w3pow_pos n)⟩ : Fin (3 ^ n)) = r :=
    Fin.ext (Nat.mod_eq_of_lt r.isLt)
  have h1 : (⟨(r.val + 3 ^ n) % 3 ^ n, Nat.mod_lt _ (w3pow_pos n)⟩ : Fin (3 ^ n)) = r :=
    Fin.ext (by dsimp only; rw [Nat.add_mod_right, Nat.mod_eq_of_lt r.isLt])
  have h2 : (⟨(r.val + 2 * 3 ^ n) % 3 ^ n, Nat.mod_lt _ (w3pow_pos n)⟩ : Fin (3 ^ n)) = r :=
    Fin.ext (by dsimp only; rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt])
  simp only [h0, h1, h2]
  ring

private theorem w_sum_fin_affine_bijective {n : ℕ} (a b : ℕ) (hcop : Nat.Coprime a (3 ^ n))
    (f : Fin (3 ^ n) → ℝ) :
    ∑ i : Fin (3 ^ n), f ⟨(a * i.val + b) % 3 ^ n, Nat.mod_lt _ (w3pow_pos n)⟩ =
      ∑ i : Fin (3 ^ n), f i := by
  let g : Fin (3 ^ n) → Fin (3 ^ n) := fun i => ⟨(a * i.val + b) % 3 ^ n, Nat.mod_lt _ (w3pow_pos n)⟩
  have hbij : Function.Bijective g := by
    rw [← Finite.injective_iff_bijective]
    intro i₁ i₂ h
    have hv : (a * i₁.val + b) % 3 ^ n = (a * i₂.val + b) % 3 ^ n := congrArg Fin.val h
    have hmod : a * i₁.val ≡ a * i₂.val [MOD 3 ^ n] :=
      Nat.ModEq.add_right_cancel' b hv
    have hmod' : i₁.val ≡ i₂.val [MOD 3 ^ n] :=
      Nat.ModEq.cancel_left_of_coprime hcop.symm hmod
    exact Fin.ext (by rwa [Nat.ModEq, Nat.mod_eq_of_lt i₁.isLt, Nat.mod_eq_of_lt i₂.isLt] at hmod')
  exact Fintype.sum_bijective g hbij _ _ (fun _ => rfl)

private theorem w_sum_fin_mod_three_pow_lift {m n : ℕ} (hmn : m ≤ n) (f : Fin (3 ^ m) → ℝ) :
    ∑ i : Fin (3 ^ n), f ⟨i.val % 3 ^ m, Nat.mod_lt _ (w3pow_pos m)⟩ =
      (3 : ℝ) ^ (n - m) * ∑ r : Fin (3 ^ m), f r := by
  obtain ⟨d, rfl⟩ : ∃ d, n = m + d := ⟨n - m, by omega⟩
  rw [Nat.add_sub_cancel_left]
  induction d with
  | zero =>
    simp only [Nat.add_zero, pow_zero, one_mul]
    apply Finset.sum_congr rfl
    intro r _
    exact congrArg f (Fin.ext (Nat.mod_eq_of_lt r.isLt))
  | succ d ih =>
    have hih := ih (Nat.le_add_right m d)
    have hmod_step : ∀ i : Fin (3 ^ (m + d + 1)),
        i.val % 3 ^ m = (i.val % 3 ^ (m + d)) % 3 ^ m := fun i =>
      (Nat.mod_mod_of_dvd i.val (Nat.pow_dvd_pow 3 (by omega : m ≤ m + d))).symm
    have hrew :
        ∑ i : Fin (3 ^ (m + d + 1)), f ⟨i.val % 3 ^ m, Nat.mod_lt _ (w3pow_pos m)⟩ =
        ∑ i : Fin (3 ^ (m + d + 1)),
          (fun j : Fin (3 ^ (m + d)) => f ⟨j.val % 3 ^ m, Nat.mod_lt _ (w3pow_pos m)⟩)
            ⟨i.val % 3 ^ (m + d), Nat.mod_lt _ (w3pow_pos (m + d))⟩ := by
      apply Finset.sum_congr rfl
      intro i _
      exact congrArg f (Fin.ext (hmod_step i))
    have hstep := w_sum_fin_mod_three_pow_succ
      (fun j : Fin (3 ^ (m + d)) => f ⟨j.val % 3 ^ m, Nat.mod_lt _ (w3pow_pos m)⟩)
    rw [← Nat.add_assoc, hrew, hstep, hih, pow_succ']
    ring

end SharedHelpers

/-!
## 1. Unconditional `(H1)` (`LaplaceUniformTail`) for `taoDensity` at `λ = 2` (Every `t₀ > 0`)
-/

/-- Global Laplace transform of `taoDensity k` on `Fin (3 ^ (k - 1))`. -/
noncomputable def taoLaplace (k : ℕ) (t : ℝ) : ℝ :=
  taoHaarAvg (fun i : Fin (3 ^ (k - 1)) => Real.exp (-t * taoDensity k i))

/-- Conditional mod-3 Laplace transform of `taoDensity k` on residue class `r ∈ {0, 1, 2}`. -/
noncomputable def taoLaplaceRes (r : ℕ) : ℕ → ℝ → ℝ
  | 0, t => Real.exp (-t)
  | 1, t => Real.exp (-t)
  | k + 2, t =>
      (1 / (3 : ℝ) ^ k) *
        ∑ i ∈ Finset.univ.filter (fun i : Fin (3 ^ (k + 1)) => i.val % 3 = r),
          Real.exp (-t * taoDensity (k + 2) i)

section UnconditionalH1TaoDensity

private theorem sum_filter_taoNext4 {k : ℕ} (hk : 2 ≤ k) (r : ℕ) (hr : r < 3)
    (f : Fin (3 ^ (k - 1)) → ℝ) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin (3 ^ (k - 1)) => i.val % 3 = r), f (taoNext4 k i) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin (3 ^ (k - 1)) => j.val % 3 = (r + 2) % 3), f j := by
  have hk1 : 1 ≤ k := by omega
  have h3dvd : 3 ∣ 3 ^ (k - 1) := by
    rw [← w3mul_sub_two hk]; exact dvd_mul_right 3 _
  have hmod : ∀ i : Fin (3 ^ (k - 1)), (taoNext4 k i).val % 3 = (i.val % 3 + 2) % 3 := by
    intro i
    dsimp only [taoNext4, next4]
    rw [Nat.mod_mod_of_dvd _ h3dvd]
    omega
  refine Finset.sum_nbij (taoNext4 k) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    rw [hmod i, hi]
  · intro i₁ _ i₂ _ h
    exact (next4_bijective hk1).1 h
  · intro j hj
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    obtain ⟨i, hi_eq⟩ := (next4_bijective hk1).2 j
    have hi_eq' : taoNext4 k i = j := hi_eq
    refine ⟨i, ?_, hi_eq'⟩
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    have hmi := hmod i
    rw [hi_eq', hj] at hmi
    omega
  · intro _ _; rfl

/-- **Lemma 5.1(1) — Exact Constant Mod-3 Residue Means of `taoDensity` for ALL `k ≥ 2`**:
independent of `k`, the three residue-class averages of `taoDensity k` are identically
`(8/7, 2/7, 11/7)`! -/
theorem taoDensity_res_mean_exact {k : ℕ} (hk : 2 ≤ k) :
    let m0 := (1 / ((3 ^ (k - 2) : ℕ) : ℝ)) *
      ∑ i ∈ Finset.univ.filter (fun i : Fin (3 ^ (k - 1)) => i.val % 3 = 0), taoDensity k i
    let m1 := (1 / ((3 ^ (k - 2) : ℕ) : ℝ)) *
      ∑ i ∈ Finset.univ.filter (fun i : Fin (3 ^ (k - 1)) => i.val % 3 = 1), taoDensity k i
    let m2 := (1 / ((3 ^ (k - 2) : ℕ) : ℝ)) *
      ∑ i ∈ Finset.univ.filter (fun i : Fin (3 ^ (k - 1)) => i.val % 3 = 2), taoDensity k i
    m0 = 8 / 7 ∧ m1 = 2 / 7 ∧ m2 = 11 / 7 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  have hk2 : 2 ≤ m + 2 := by omega
  have hm1 : 1 ≤ m + 1 := by omega
  -- Average of `taoDensity (m + 1)` over `Fin (3 ^ m)` equals `1`.
  have havg_prev : (1 / ((3 ^ m : ℕ) : ℝ)) * ∑ r : Fin (3 ^ m), taoDensity (m + 1) r = 1 := by
    have h := taoDensity_avg_eq_one hm1
    unfold taoHaarAvg at h
    exact h
  -- Define the three residue sums `S0, S1, S2`.
  let S0 : ℝ := ∑ i ∈ Finset.univ.filter (fun i : Fin (3 ^ (m + 1)) => i.val % 3 = 0), taoDensity (m + 2) i
  let S1 : ℝ := ∑ i ∈ Finset.univ.filter (fun i : Fin (3 ^ (m + 1)) => i.val % 3 = 1), taoDensity (m + 2) i
  let S2 : ℝ := ∑ i ∈ Finset.univ.filter (fun i : Fin (3 ^ (m + 1)) => i.val % 3 = 2), taoDensity (m + 2) i
  let Tprev : ℝ := ∑ r : Fin (3 ^ m), taoDensity (m + 1) r
  have hS0 : S0 = (1 / 4 : ℝ) * S2 + (3 / 4 : ℝ) * Tprev := by
    dsimp only [S0, S2, Tprev]
    have hcongr :
        ∑ i ∈ Finset.univ.filter (fun i : Fin (3 ^ (m + 1)) => i.val % 3 = 0), taoDensity (m + 2) i =
        ∑ i ∈ Finset.univ.filter (fun i : Fin (3 ^ (m + 1)) => i.val % 3 = 0),
          ((1 / 4 : ℝ) * taoDensity (m + 2) (taoNext4 (m + 2) i) +
            (3 / 4 : ℝ) * taoDensity (m + 1) ⟨r1 (m + 2) i.val, r1_lt (m + 2) i.val⟩) := by
      apply Finset.sum_congr rfl
      intro i hi
      have h0 : i.val % 3 = 0 := (Finset.mem_filter.mp hi).2
      have hrec := taoDensity_recurrence hk2 i
      unfold taoBranchOp at hrec
      simp only [h0, ↓reduceIte, show ¬ ((0 : ℕ) = 2) by decide, add_zero] at hrec
      exact hrec
    rw [hcongr, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have h1 : ∑ i ∈ Finset.univ.filter (fun i : Fin (3 ^ (m + 1)) => i.val % 3 = 0),
        taoDensity (m + 2) (taoNext4 (m + 2) i) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin (3 ^ (m + 1)) => j.val % 3 = 2), taoDensity (m + 2) j :=
      sum_filter_taoNext4 hk2 0 (by decide) (taoDensity (m + 2))
    have h2 :
        ∑ i ∈ Finset.univ.filter (fun i : Fin (3 ^ (m + 1)) => i.val % 3 = 0),
          taoDensity (m + 1) ⟨r1 (m + 2) i.val, r1_lt (m + 2) i.val⟩ =
        ∑ r : Fin (3 ^ m), taoDensity (m + 1) r := by
      rw [w_sum_fin_mod3_filter 0 (by decide)]
      simp only [add_zero]
      exact Equiv.sum_comp (taoR1Equiv (m + 2)) (taoDensity (m + 1))
    rw [h1, h2]
  have hS1 : S1 = (1 / 4 : ℝ) * S0 := by
    dsimp only [S1, S0]
    have hcongr :
        ∑ i ∈ Finset.univ.filter (fun i : Fin (3 ^ (m + 1)) => i.val % 3 = 1), taoDensity (m + 2) i =
        ∑ i ∈ Finset.univ.filter (fun i : Fin (3 ^ (m + 1)) => i.val % 3 = 1),
          ((1 / 4 : ℝ) * taoDensity (m + 2) (taoNext4 (m + 2) i)) := by
      apply Finset.sum_congr rfl
      intro i hi
      have h1 : i.val % 3 = 1 := (Finset.mem_filter.mp hi).2
      have hrec := taoDensity_recurrence hk2 i
      unfold taoBranchOp at hrec
      simp only [h1, show ¬ ((1 : ℕ) = 0) by decide, show ¬ ((1 : ℕ) = 2) by decide,
        ↓reduceIte, add_zero] at hrec
      exact hrec
    rw [hcongr, ← Finset.mul_sum]
    have h1 : ∑ i ∈ Finset.univ.filter (fun i : Fin (3 ^ (m + 1)) => i.val % 3 = 1),
        taoDensity (m + 2) (taoNext4 (m + 2) i) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin (3 ^ (m + 1)) => j.val % 3 = 0), taoDensity (m + 2) j :=
      sum_filter_taoNext4 hk2 1 (by decide) (taoDensity (m + 2))
    rw [h1]
  have hS2 : S2 = (1 / 4 : ℝ) * S1 + (3 / 2 : ℝ) * Tprev := by
    dsimp only [S2, S1, Tprev]
    have hcongr :
        ∑ i ∈ Finset.univ.filter (fun i : Fin (3 ^ (m + 1)) => i.val % 3 = 2), taoDensity (m + 2) i =
        ∑ i ∈ Finset.univ.filter (fun i : Fin (3 ^ (m + 1)) => i.val % 3 = 2),
          ((1 / 4 : ℝ) * taoDensity (m + 2) (taoNext4 (m + 2) i) +
            (3 / 2 : ℝ) * taoDensity (m + 1) ⟨r3 (m + 2) i.val, r3_lt (m + 2) i.val⟩) := by
      apply Finset.sum_congr rfl
      intro i hi
      have h2 : i.val % 3 = 2 := (Finset.mem_filter.mp hi).2
      have hrec := taoDensity_recurrence hk2 i
      unfold taoBranchOp at hrec
      simp only [h2, show ¬ ((2 : ℕ) = 0) by decide, ↓reduceIte, zero_add] at hrec
      exact hrec
    rw [hcongr, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have h1 : ∑ i ∈ Finset.univ.filter (fun i : Fin (3 ^ (m + 1)) => i.val % 3 = 2),
        taoDensity (m + 2) (taoNext4 (m + 2) i) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin (3 ^ (m + 1)) => j.val % 3 = 1), taoDensity (m + 2) j :=
      sum_filter_taoNext4 hk2 2 (by decide) (taoDensity (m + 2))
    have h2 :
        ∑ i ∈ Finset.univ.filter (fun i : Fin (3 ^ (m + 1)) => i.val % 3 = 2),
          taoDensity (m + 1) ⟨r3 (m + 2) i.val, r3_lt (m + 2) i.val⟩ =
        ∑ r : Fin (3 ^ m), taoDensity (m + 1) r := by
      rw [w_sum_fin_mod3_filter 2 (by decide)]
      exact Equiv.sum_comp (taoR3Equiv (m + 2)) (taoDensity (m + 1))
    rw [h1, h2]
  have hm0_eq : (1 / ((3 ^ m : ℕ) : ℝ)) * S0 =
      (1 / 4 : ℝ) * ((1 / ((3 ^ m : ℕ) : ℝ)) * S2) + (3 / 4 : ℝ) := by
    have := congrArg ((1 / ((3 ^ m : ℕ) : ℝ)) * ·) hS0
    linarith [havg_prev]
  have hm1_eq : (1 / ((3 ^ m : ℕ) : ℝ)) * S1 =
      (1 / 4 : ℝ) * ((1 / ((3 ^ m : ℕ) : ℝ)) * S0) := by
    have := congrArg ((1 / ((3 ^ m : ℕ) : ℝ)) * ·) hS1
    linarith
  have hm2_eq : (1 / ((3 ^ m : ℕ) : ℝ)) * S2 =
      (1 / 4 : ℝ) * ((1 / ((3 ^ m : ℕ) : ℝ)) * S1) + (3 / 2 : ℝ) := by
    have := congrArg ((1 / ((3 ^ m : ℕ) : ℝ)) * ·) hS2
    linarith [havg_prev]
  have hsol0 : (1 / ((3 ^ m : ℕ) : ℝ)) * S0 = 8 / 7 := by linarith only [hm0_eq, hm1_eq, hm2_eq]
  have hsol1 : (1 / ((3 ^ m : ℕ) : ℝ)) * S1 = 2 / 7 := by linarith only [hm0_eq, hm1_eq, hm2_eq]
  have hsol2 : (1 / ((3 ^ m : ℕ) : ℝ)) * S2 = 11 / 7 := by linarith only [hm0_eq, hm1_eq, hm2_eq]
  exact ⟨hsol0, hsol1, hsol2⟩

/-- **Elementary Secant Convexity Bound for `exp(-t * x)`**:
for all `t > 0`, `M > 0`, and `x ≥ 0`, `exp(-t * x) ≤ 1 - ((1 - exp(-t * M)) / M) * min x M`. -/
theorem exp_neg_le_secant_min {t M x : ℝ} (ht : 0 < t) (hM : 0 < M) (hx : 0 ≤ x) :
    Real.exp (-t * x) ≤ 1 - ((1 - Real.exp (-t * M)) / M) * min x M := by
  set u : ℝ := min x M
  have hu0 : 0 ≤ u := le_min hx (le_of_lt hM)
  have huM : u ≤ M := min_le_right x M
  have hux : u ≤ x := min_le_left x M
  have hstep1 : Real.exp (-t * x) ≤ Real.exp (-t * u) :=
    Real.exp_le_exp.mpr (by nlinarith)
  set a : ℝ := u / M
  have ha0 : 0 ≤ a := div_nonneg hu0 (le_of_lt hM)
  have ha1 : a ≤ 1 := (div_le_one hM).mpr huM
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-t * M))
    (show (0 : ℝ) ≤ 1 - a by linarith) ha0 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hconv
  have harg : a * (-t * M) = -t * u := by
    dsimp only [a]; field_simp [ne_of_gt hM]
  rw [harg] at hconv
  have hrhs : 1 - a + a * Real.exp (-t * M) = 1 - ((1 - Real.exp (-t * M)) / M) * u := by
    dsimp only [a]; field_simp [ne_of_gt hM]; ring
  linarith

private theorem min_sub_min_abs_le (a b M : ℝ) : |min a M - min b M| ≤ |a - b| := by
  rcases min_choice a M with ha | ha <;> rcases min_choice b M with hb | hb
  · rw [ha, hb]
  · rw [ha, hb]
    have haM : a ≤ M := ha ▸ min_le_right a M
    have hMb : M ≤ b := hb ▸ min_le_left b M
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
  · rw [ha, hb]
    have hMa : M ≤ a := ha ▸ min_le_left a M
    have hbM : b ≤ M := hb ▸ min_le_right b M
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
  · rw [ha, hb, sub_self, abs_zero]; exact abs_nonneg _

private theorem sum_filter_mod3_lift {m k : ℕ} (hm : 2 ≤ m) (hmk : m ≤ k) (r : ℕ) (hr : r < 3)
    (f : Fin (3 ^ (m - 1)) → ℝ) :
    (1 / ((3 ^ (k - 2) : ℕ) : ℝ)) *
      ∑ i ∈ Finset.univ.filter (fun i : Fin (3 ^ (k - 1)) => i.val % 3 = r),
        f ⟨i.val % 3 ^ (m - 1), Nat.mod_lt _ (w3pow_pos (m - 1))⟩ =
    (1 / ((3 ^ (m - 2) : ℕ) : ℝ)) *
      ∑ j ∈ Finset.univ.filter (fun j : Fin (3 ^ (m - 1)) => j.val % 3 = r), f j := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
  have hm'k' : m' ≤ k' := by omega
  change (1 / ((3 ^ k' : ℕ) : ℝ)) *
      ∑ i ∈ Finset.univ.filter (fun i : Fin (3 ^ (k' + 1)) => i.val % 3 = r),
        f ⟨i.val % 3 ^ (m' + 1), Nat.mod_lt _ (w3pow_pos (m' + 1))⟩ =
    (1 / ((3 ^ m' : ℕ) : ℝ)) *
      ∑ j ∈ Finset.univ.filter (fun j : Fin (3 ^ (m' + 1)) => j.val % 3 = r), f j
  rw [w_sum_fin_mod3_filter r hr, w_sum_fin_mod3_filter r hr]
  have hmod_eq : ∀ q : Fin (3 ^ k'),
      (3 * q.val + r) % 3 ^ (m' + 1) = 3 * (q.val % 3 ^ m') + r := by
    intro q
    have hdm := (Nat.div_add_mod q.val (3 ^ m')).symm
    have hpow : 3 * 3 ^ m' = 3 ^ (m' + 1) := (pow_succ' 3 m').symm
    have hrew : 3 * q.val + r = 3 ^ (m' + 1) * (q.val / 3 ^ m') + (3 * (q.val % 3 ^ m') + r) := by
      calc 3 * q.val + r
          = 3 * (3 ^ m' * (q.val / 3 ^ m') + q.val % 3 ^ m') + r := by rw [← hdm]
        _ = (3 * 3 ^ m') * (q.val / 3 ^ m') + (3 * (q.val % 3 ^ m') + r) := by ring
        _ = 3 ^ (m' + 1) * (q.val / 3 ^ m') + (3 * (q.val % 3 ^ m') + r) := by rw [hpow]
    rw [hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt (by have := Nat.mod_lt q.val (w3pow_pos m'); omega)]
  let g : Fin (3 ^ m') → ℝ := fun q0 =>
    f ⟨3 * q0.val + r, by rw [show m' + 2 - 1 = m' + 1 by omega, pow_succ']; have := q0.isLt; omega⟩
  have hcongr :
      ∑ q : Fin (3 ^ k'), f ⟨(3 * q.val + r) % 3 ^ (m' + 1), Nat.mod_lt _ (w3pow_pos _)⟩ =
      ∑ q : Fin (3 ^ k'), g ⟨q.val % 3 ^ m', Nat.mod_lt _ (w3pow_pos m')⟩ := by
    apply Finset.sum_congr rfl
    intro q _
    exact congrArg f (Fin.ext (hmod_eq q))
  rw [hcongr, w_sum_fin_mod_three_pow_lift hm'k' g]
  have hpow : ((3 ^ k' : ℕ) : ℝ) = (3 : ℝ) ^ (k' - m') * ((3 ^ m' : ℕ) : ℝ) := by
    have hnat : 3 ^ k' = 3 ^ (k' - m') * 3 ^ m' := by rw [← pow_add]; congr 1; omega
    exact_mod_cast hnat
  have h3m : ((3 ^ m' : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (w3pow_pos m'))
  have h3d : (3 : ℝ) ^ (k' - m') ≠ 0 := by positivity
  rw [hpow]
  field_simp [h3m, h3d]
  rfl

/-- **Theorem 5.1 — Unconditional `(H1)` (`LaplaceUniformTail`) for `taoDensity` at EVERY `t₀ > 0`**:
for every `t₀ > 0`, there exists `θ₀ ∈ (0, 1)` such that for every `k ≥ 1`, all four Laplace
transforms (`taoLaplace` and `taoLaplaceRes 0, 1, 2`) stay `≤ θ₀` uniformly in `k`! -/
theorem taoDensity_laplace_uniform_tail {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ∃ θ₀ : ℝ, 0 < θ₀ ∧ θ₀ < 1 ∧ ∀ k : ℕ, 1 ≤ k →
      taoLaplace k t₀ ≤ θ₀ ∧
      taoLaplaceRes 0 k t₀ ≤ θ₀ ∧
      taoLaplaceRes 1 k t₀ ≤ θ₀ ∧
      taoLaplaceRes 2 k t₀ ≤ θ₀ := by
  obtain ⟨C, hC_pos, hC⟩ := taoDensity_l1_cauchy_superpoly 1
  -- Pick `m₀ ≥ 2` with `3 * C / m₀ ≤ 1 / 14`.
  set m₀ : ℕ := max 2 (⌈42 * C⌉₊ + 1)
  have hm0_ge2 : 2 ≤ m₀ := le_max_left _ _
  have hm0_pos : (0 : ℝ) < (m₀ : ℝ) := by positivity
  have h3C_le : 3 * C * ((m₀ : ℝ) ^ (-(1 : ℝ))) ≤ 1 / 14 := by
    have hceil : 42 * C ≤ (m₀ : ℝ) := by
      have h1 : ⌈42 * C⌉₊ + 1 ≤ m₀ := le_max_right _ _
      have h2 : (⌈42 * C⌉₊ : ℝ) + 1 ≤ (m₀ : ℝ) := by exact_mod_cast h1
      linarith [Nat.le_ceil (42 * C)]
    rw [Real.rpow_neg (le_of_lt hm0_pos), Real.rpow_one, ← div_eq_mul_inv, div_le_iff₀ hm0_pos]
    linarith
  -- Finite upper cap `M := max_j taoDensity m₀ j > 0`.
  have hne : (Finset.univ : Finset (Fin (3 ^ (m₀ - 1)))).Nonempty :=
    ⟨⟨0, w3pow_pos _⟩, Finset.mem_univ _⟩
  set M : ℝ := Finset.univ.sup' hne (taoDensity m₀)
  have hle_M : ∀ j : Fin (3 ^ (m₀ - 1)), taoDensity m₀ j ≤ M :=
    fun j => Finset.le_sup' (f := taoDensity m₀) (Finset.mem_univ j)
  have hM_pos : 0 < M :=
    lt_of_lt_of_le (taoDensity_pos (by omega : 1 ≤ m₀) ⟨0, w3pow_pos _⟩) (hle_M _)
  -- Tail upper bound `θ_tail := 1 - 3 * (1 - exp(-t₀ * M)) / (14 * M) ∈ (0, 1)`.
  set θ_tail : ℝ := 1 - (3 / 14 : ℝ) * ((1 - Real.exp (-t₀ * M)) / M)
  have hexp_lt1 : Real.exp (-t₀ * M) < 1 := by
    simpa [Real.exp_zero] using Real.exp_lt_exp.mpr (show -t₀ * M < 0 by nlinarith)
  have hθ_tail_lt1 : θ_tail < 1 := by
    have hq : 0 < (1 - Real.exp (-t₀ * M)) / M := div_pos (by linarith) hM_pos
    dsimp only [θ_tail]; linarith
  -- Residue-class tail bound for every `k ≥ m₀` and `r ∈ {0, 1, 2}`.
  have hres_tail : ∀ k : ℕ, m₀ ≤ k → ∀ r : ℕ, r < 3 → taoLaplaceRes r k t₀ ≤ θ_tail := by
    intro k hk r hr
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
    have hL1 := hC m₀ (k' + 2) (by omega) hk
    unfold taoHaarAvg at hL1
    -- Restrict L¹ Cauchy bound to residue class `r`.
    have hL1_res :
        (1 / ((3 ^ k' : ℕ) : ℝ)) *
          ∑ i ∈ Finset.univ.filter (fun i : Fin (3 ^ (k' + 1)) => i.val % 3 = r),
            |taoDensity (k' + 2) i -
              taoDensity m₀ ⟨i.val % 3 ^ (m₀ - 1), Nat.mod_lt _ (w3pow_pos _)⟩| ≤ 1 / 14 := by
      have hsub :
          ∑ i ∈ Finset.univ.filter (fun i : Fin (3 ^ (k' + 1)) => i.val % 3 = r),
            |taoDensity (k' + 2) i -
              taoDensity m₀ ⟨i.val % 3 ^ (m₀ - 1), Nat.mod_lt _ (w3pow_pos _)⟩| ≤
          ∑ i : Fin (3 ^ (k' + 1)),
            |taoDensity (k' + 2) i -
              taoDensity m₀ ⟨i.val % 3 ^ (m₀ - 1), Nat.mod_lt _ (w3pow_pos _)⟩| :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => abs_nonneg _
      have hpowR : ((3 ^ (k' + 1) : ℕ) : ℝ) = 3 * ((3 ^ k' : ℕ) : ℝ) := by
        exact_mod_cast pow_succ' 3 k'
      have h3pos : (0 : ℝ) < ((3 ^ k' : ℕ) : ℝ) := by positivity
      have hmul3 :
          (1 / ((3 ^ k' : ℕ) : ℝ)) *
            ∑ i : Fin (3 ^ (k' + 1)),
              |taoDensity (k' + 2) i -
                taoDensity m₀ ⟨i.val % 3 ^ (m₀ - 1), Nat.mod_lt _ (w3pow_pos _)⟩| =
          3 * ((1 / ((3 ^ (k' + 1) : ℕ) : ℝ)) *
            ∑ i : Fin (3 ^ (k' + 1)),
              |taoDensity (k' + 2) i -
                taoDensity m₀ ⟨i.val % 3 ^ (m₀ - 1), Nat.mod_lt _ (w3pow_pos _)⟩|) := by
        rw [hpowR]; field_simp [ne_of_gt h3pos]
      have hle1 := mul_le_mul_of_nonneg_left hsub (by positivity : (0 : ℝ) ≤ 1 / ((3 ^ k' : ℕ) : ℝ))
      have hle2 := mul_le_mul_of_nonneg_left hL1 (by norm_num : (0 : ℝ) ≤ 3)
      have hcast1 : -((1 : ℕ) : ℝ) = -(1 : ℝ) := by norm_num
      rw [hcast1] at hle2
      have hmul_assoc : 3 * (C * (m₀ : ℝ) ^ (-(1 : ℝ))) = 3 * C * (m₀ : ℝ) ^ (-(1 : ℝ)) := by ring
      have hsub_le : (1 / ((3 ^ k' : ℕ) : ℝ)) *
          ∑ i ∈ Finset.univ.filter (fun i : Fin (3 ^ (k' + 1)) => i.val % 3 = r),
            |taoDensity (k' + 2) i -
              taoDensity m₀ ⟨i.val % 3 ^ (m₀ - 1), Nat.mod_lt _ (w3pow_pos _)⟩| ≤
          3 * ((1 / ((3 ^ (k' + 1) : ℕ) : ℝ)) *
            ∑ i : Fin (3 ^ (k' + 1)),
              |taoDensity (k' + 2) i -
                taoDensity m₀ ⟨i.val % 3 ^ (m₀ - 1), Nat.mod_lt _ (w3pow_pos _)⟩|) := by
        rw [← hmul3]; exact hle1
      exact le_trans hsub_le (le_trans hle2 (by linarith only [hmul_assoc, h3C_le]))
    -- Lift mean at `m₀` is `≥ 2/7`.
    have hmean_m0 :
        (2 / 7 : ℝ) ≤
          (1 / ((3 ^ k' : ℕ) : ℝ)) *
            ∑ i ∈ Finset.univ.filter (fun i : Fin (3 ^ (k' + 1)) => i.val % 3 = r),
              taoDensity m₀ ⟨i.val % 3 ^ (m₀ - 1), Nat.mod_lt _ (w3pow_pos _)⟩ := by
      have hlift : (1 / ((3 ^ k' : ℕ) : ℝ)) *
          ∑ i ∈ Finset.univ.filter (fun i : Fin (3 ^ (k' + 1)) => i.val % 3 = r),
            taoDensity m₀ ⟨i.val % 3 ^ (m₀ - 1), Nat.mod_lt _ (w3pow_pos _)⟩ =
          (1 / ((3 ^ (m₀ - 2) : ℕ) : ℝ)) *
            ∑ j ∈ Finset.univ.filter (fun j : Fin (3 ^ (m₀ - 1)) => j.val % 3 = r), taoDensity m₀ j :=
        sum_filter_mod3_lift hm0_ge2 hk r hr (taoDensity m₀)
      rw [hlift]
      obtain ⟨h0, h1, h2⟩ := taoDensity_res_mean_exact hm0_ge2
      have hcases : r = 0 ∨ r = 1 ∨ r = 2 := by omega
      rcases hcases with rfl | rfl | rfl <;> linarith
    -- Truncated mean lower bound `≥ 3/14`.
    have hmin_mean :
        (3 / 14 : ℝ) ≤
          (1 / ((3 ^ k' : ℕ) : ℝ)) *
            ∑ i ∈ Finset.univ.filter (fun i : Fin (3 ^ (k' + 1)) => i.val % 3 = r),
              min (taoDensity (k' + 2) i) M := by
      have hpt : ∀ i ∈ Finset.univ.filter (fun i : Fin (3 ^ (k' + 1)) => i.val % 3 = r),
          taoDensity m₀ ⟨i.val % 3 ^ (m₀ - 1), Nat.mod_lt _ (w3pow_pos _)⟩ -
            |taoDensity (k' + 2) i - taoDensity m₀ ⟨i.val % 3 ^ (m₀ - 1), Nat.mod_lt _ (w3pow_pos _)⟩| ≤
          min (taoDensity (k' + 2) i) M := by
        intro i _
        have hmin_eq : min (taoDensity m₀ ⟨i.val % 3 ^ (m₀ - 1), Nat.mod_lt _ (w3pow_pos _)⟩) M =
            taoDensity m₀ ⟨i.val % 3 ^ (m₀ - 1), Nat.mod_lt _ (w3pow_pos _)⟩ :=
          min_eq_left (hle_M _)
        have hlip := min_sub_min_abs_le (taoDensity (k' + 2) i)
          (taoDensity m₀ ⟨i.val % 3 ^ (m₀ - 1), Nat.mod_lt _ (w3pow_pos _)⟩) M
        rw [hmin_eq] at hlip
        have habs := neg_le_abs (min (taoDensity (k' + 2) i) M -
          taoDensity m₀ ⟨i.val % 3 ^ (m₀ - 1), Nat.mod_lt _ (w3pow_pos _)⟩)
        linarith
      have hsum := Finset.sum_le_sum hpt
      rw [Finset.sum_sub_distrib] at hsum
      have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 1 / ((3 ^ k' : ℕ) : ℝ))
      rw [mul_sub] at hmul
      linarith
    -- Apply secant convexity pointwise and average over the residue class.
    have hcard :
        ((Finset.univ.filter (fun i : Fin (3 ^ (k' + 1)) => i.val % 3 = r)).card : ℝ) =
          ((3 ^ k' : ℕ) : ℝ) := by
      have h1 : ∑ _i ∈ Finset.univ.filter (fun i : Fin (3 ^ (k' + 1)) => i.val % 3 = r), (1 : ℝ) =
          ∑ _q : Fin (3 ^ k'), (1 : ℝ) := w_sum_fin_mod3_filter r hr (fun _ => (1 : ℝ))
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin] at h1
      exact h1
    have hsec_sum :
        ∑ i ∈ Finset.univ.filter (fun i : Fin (3 ^ (k' + 1)) => i.val % 3 = r),
          Real.exp (-t₀ * taoDensity (k' + 2) i) ≤
        ∑ i ∈ Finset.univ.filter (fun i : Fin (3 ^ (k' + 1)) => i.val % 3 = r),
          (1 - ((1 - Real.exp (-t₀ * M)) / M) * min (taoDensity (k' + 2) i) M) :=
      Finset.sum_le_sum fun i _ =>
        exp_neg_le_secant_min ht₀ hM_pos (taoDensity_nonneg (k' + 2) i)
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.mul_sum, hcard] at hsec_sum
    have havg := mul_le_mul_of_nonneg_left hsec_sum (by positivity : (0 : ℝ) ≤ 1 / ((3 ^ k' : ℕ) : ℝ))
    have h3ne : ((3 ^ k' : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (w3pow_pos k'))
    have h1_eq : (1 / ((3 ^ k' : ℕ) : ℝ)) * ((3 ^ k' : ℕ) : ℝ) = 1 := one_div_mul_cancel h3ne
    have hslope_nn : 0 ≤ (1 - Real.exp (-t₀ * M)) / M := div_nonneg (by linarith) (le_of_lt hM_pos)
    have hstep_final :
        taoLaplaceRes r (k' + 2) t₀ ≤
          1 - ((1 - Real.exp (-t₀ * M)) / M) *
            ((1 / ((3 ^ k' : ℕ) : ℝ)) *
              ∑ i ∈ Finset.univ.filter (fun i : Fin (3 ^ (k' + 1)) => i.val % 3 = r),
                min (taoDensity (k' + 2) i) M) := by
      simp only [taoLaplaceRes]
      have hcast_k : (3 : ℝ) ^ k' = ((3 ^ k' : ℕ) : ℝ) := by norm_cast
      rw [hcast_k]
      rw [mul_sub, h1_eq] at havg
      linarith
    have hmul_min := mul_le_mul_of_nonneg_left hmin_mean hslope_nn
    dsimp only [θ_tail]
    linarith
  -- Strictly `< 1` on every single `k ≥ 1` and `r < 3` (including `1 ≤ k < m₀`).
  have hres_lt1 : ∀ k : ℕ, 1 ≤ k → ∀ r : ℕ, r < 3 → taoLaplaceRes r k t₀ < 1 := by
    intro k hk r hr
    cases k with
    | zero => omega
    | succ k1 =>
      cases k1 with
      | zero =>
        simp only [taoLaplaceRes]
        simpa [Real.exp_zero] using Real.exp_lt_exp.mpr (by linarith : -t₀ < 0)
      | succ k2 =>
        simp only [taoLaplaceRes]
        rw [w_sum_fin_mod3_filter r hr]
        have hpow2 : 3 ^ (k2 + 2 - 1) = 3 * 3 ^ k2 := by rw [show k2 + 2 - 1 = k2 + 1 by omega, pow_succ']
        have hlt : ∑ q : Fin (3 ^ k2), Real.exp (-t₀ * taoDensity (k2 + 2)
            ⟨3 * q.val + r, by have := q.isLt; omega⟩) <
            ∑ _q : Fin (3 ^ k2), (1 : ℝ) := by
          apply Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, w3pow_pos k2⟩⟩)
          intro q _
          have hp := taoDensity_pos (by omega : 1 ≤ k2 + 2)
            ⟨3 * q.val + r, by have := q.isLt; omega⟩
          simpa [Real.exp_zero] using Real.exp_lt_exp.mpr (by nlinarith only [ht₀, hp])
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hlt
        have h3p : (0 : ℝ) < (3 : ℝ) ^ k2 := by positivity
        calc (1 / (3 : ℝ) ^ k2) * _ < (1 / (3 : ℝ) ^ k2) * ((3 ^ k2 : ℕ) : ℝ) :=
              mul_lt_mul_of_pos_left hlt (by positivity)
          _ = 1 := by push_cast; exact one_div_mul_cancel (ne_of_gt h3p)
  -- Global `taoLaplace` equals the average of the 3 residue classes.
  have havg_tao : ∀ k : ℕ, 1 ≤ k →
      taoLaplace k t₀ = (taoLaplaceRes 0 k t₀ + taoLaplaceRes 1 k t₀ + taoLaplaceRes 2 k t₀) / 3 := by
    intro k hk
    cases k with
    | zero => omega
    | succ k1 =>
      cases k1 with
      | zero =>
        simp only [taoLaplace, taoLaplaceRes, taoHaarAvg, Nat.sub_self, pow_zero,
          Nat.cast_one, div_one, one_mul]
        rw [← Equiv.sum_comp (finCongr (by decide : 1 = 3 ^ (0 + 1 - 1))), Fin.sum_univ_one]
        have h1 : taoDensity 1 ⟨0, by decide⟩ = 1 := taoDensity_one _
        change Real.exp (-t₀ * taoDensity 1 ⟨0, by decide⟩) = _
        rw [h1, mul_one]; ring
      | succ k2 =>
        change (1 / ((3 ^ (k2 + 1) : ℕ) : ℝ)) * ∑ i : Fin (3 ^ (k2 + 1)), Real.exp (-t₀ * taoDensity (k2 + 2) i) =
          ((1 / (3 : ℝ) ^ k2) * ∑ i ∈ Finset.univ.filter (fun i : Fin (3 ^ (k2 + 1)) => i.val % 3 = 0),
              Real.exp (-t₀ * taoDensity (k2 + 2) i) +
           (1 / (3 : ℝ) ^ k2) * ∑ i ∈ Finset.univ.filter (fun i : Fin (3 ^ (k2 + 1)) => i.val % 3 = 1),
              Real.exp (-t₀ * taoDensity (k2 + 2) i) +
           (1 / (3 : ℝ) ^ k2) * ∑ i ∈ Finset.univ.filter (fun i : Fin (3 ^ (k2 + 1)) => i.val % 3 = 2),
              Real.exp (-t₀ * taoDensity (k2 + 2) i)) / 3
        rw [w_sum_fin_mod3_split, w_sum_fin_mod3_filter 0 (by decide),
            w_sum_fin_mod3_filter 1 (by decide), w_sum_fin_mod3_filter 2 (by decide)]
        simp only [add_zero]
        have hpowR : ((3 ^ (k2 + 1) : ℕ) : ℝ) = 3 * (3 : ℝ) ^ k2 := by
          push_cast; rw [pow_succ']
        have h3ne : (3 : ℝ) ^ k2 ≠ 0 := by positivity
        rw [hpowR]
        field_simp [h3ne]
  -- Take max over `θ_tail` and finitely many `k ∈ Finset.Ico 1 m₀`.
  have hne_ico : (Finset.Ico 1 m₀).Nonempty := ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
  let fmax : ℕ → ℝ := fun k => max (taoLaplaceRes 0 k t₀) (max (taoLaplaceRes 1 k t₀) (taoLaplaceRes 2 k t₀))
  set θ_head : ℝ := (Finset.Ico 1 m₀).sup' hne_ico fmax
  have hθ_head_lt1 : θ_head < 1 := by
    rw [Finset.sup'_lt_iff]
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
    exact max_lt (hres_lt1 k hk1 0 (by decide))
      (max_lt (hres_lt1 k hk1 1 (by decide)) (hres_lt1 k hk1 2 (by decide)))
  set θ₀ : ℝ := max θ_tail θ_head
  have hθ₀_lt1 : θ₀ < 1 := max_lt hθ_tail_lt1 hθ_head_lt1
  have hθ₀_pos : 0 < θ₀ := by
    have h1_le : taoLaplaceRes 0 1 t₀ ≤ θ_head := by
      have hm1 : 1 ∈ Finset.Ico 1 m₀ := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
      exact le_trans (le_max_left _ _) (Finset.le_sup' (f := fmax) hm1)
    have hpos1 : 0 < taoLaplaceRes 0 1 t₀ := Real.exp_pos _
    exact lt_of_lt_of_le hpos1 (le_trans h1_le (le_max_right _ _))
  refine ⟨θ₀, hθ₀_pos, hθ₀_lt1, fun k hk => ?_⟩
  have hres : ∀ r : ℕ, r < 3 → taoLaplaceRes r k t₀ ≤ θ₀ := by
    intro r hr
    by_cases hkm : m₀ ≤ k
    · exact le_trans (hres_tail k hkm r hr) (le_max_left _ _)
    · have hmem : k ∈ Finset.Ico 1 m₀ := Finset.mem_Ico.mpr ⟨hk, by omega⟩
      have hle := Finset.le_sup' (f := fmax) hmem
      have hcases : r = 0 ∨ r = 1 ∨ r = 2 := by omega
      rcases hcases with rfl | rfl | rfl
      · exact le_trans (le_max_left _ _) (le_trans hle (le_max_right _ _))
      · exact le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans hle (le_max_right _ _))
      · exact le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_trans hle (le_max_right _ _))
  have h0 := hres 0 (by decide)
  have h1 := hres 1 (by decide)
  have h2 := hres 2 (by decide)
  refine ⟨?_, h0, h1, h2⟩
  rw [havg_tao k hk]; linarith

end UnconditionalH1TaoDensity

/-!
## 2. Tightened Relaxed-Slack, Polynomial-`t` Theorem 3.4
-/

/-- **Relaxed Multiplicative `(H2)` on a Compact Polynomial Rectangle `[0, N) × [t₀, T]`**:
allows stretched-exponential multiplicative slack `exp(δ * c * t^(1/4))` AND uses the strictly
weaker monotone `D3` argument `t` (instead of `u₃ * t`) so every inductive call stays inside
`[t₀, T]`! -/
def LaplaceNegAssocRelaxedOn (lam t₀ T δ c : ℝ) (N : ℕ) : Prop :=
  ∀ (n : ℕ), n < N → ∀ (t : ℝ), t₀ ≤ t → t ≤ T →
    klLaplaceRes lam 0 (n + 1) t ≤
      Real.exp (δ * c * t ^ ((1 : ℝ) / 4)) *
        klLaplaceRes lam 2 n (t * (lam ^ (-2 : ℝ) / klHaarFactor lam)) *
        klLaplace lam n (t * (lam ^ (klAlpha - 2) / klHaarFactor lam)) ∧
    klLaplaceRes lam 2 (n + 1) t ≤
      Real.exp (δ * c * t ^ ((1 : ℝ) / 4)) *
        klLaplaceRes lam 1 n (t * (lam ^ (-2 : ℝ) / klHaarFactor lam)) *
        klLaplace lam n t

section RelaxedPolyTheorem34

/-- Sharp 8-line normalized weight bounds for all `lam ∈ [7/4, 2]`:
exact `u4 ≥ 1/4`, `u1 ≥ 25/36`, `u4 < 1`, `u1 < 1`, and `+14%` surplus `(u4*u4)^(1/4) + (u4*u1)^(1/4) ≥ 114/100`! -/
theorem normalized_weight_surplus_ge {lam : ℝ} (hlo : (7 / 4 : ℝ) ≤ lam) (hhi : lam ≤ 2) :
    let u4 := lam ^ (-2 : ℝ) / klHaarFactor lam
    let u1 := lam ^ (klAlpha - 2) / klHaarFactor lam
    (1 / 4 : ℝ) ≤ u4 ∧ u4 < 1 ∧ (25 / 36 : ℝ) ≤ u1 ∧ u1 < 1 ∧ (1 / 16 : ℝ) ≤ u4 * u4 ∧
    (114 / 100 : ℝ) ≤ (u4 * u4) ^ ((1 : ℝ) / 4) + (u4 * u1) ^ ((1 : ℝ) / 4) ∧
    (114 / 100 : ℝ) ≤ u4 ^ ((1 : ℝ) / 4) + u1 ^ ((1 : ℝ) / 4) ∧
    (114 / 100 : ℝ) ≤ u4 ^ ((1 : ℝ) / 4) + 1 := by
  intro u4 u1
  have hlam_pos : 0 < lam := by linarith
  have hlam_gt1 : 1 < lam := by linarith
  have hg_pos : 0 < klHaarFactor lam := klHaarFactor_pos hlam_pos
  have hg_ge1 : 1 ≤ klHaarFactor lam := by
    by_cases heq : lam = 2
    · rw [heq, klHaarFactor_two]
    · exact le_of_lt (klHaarFactor_gt_one hlam_pos (lt_of_le_of_ne hhi heq))
  -- Exact identity `u4 = 1 / (1 + lam^klAlpha * (1 + lam) / 3) ≥ 1/4`!
  have hu4_eq : u4 = 1 / (1 + lam ^ klAlpha * (1 + lam) / 3) := by
    dsimp only [u4]
    unfold klHaarFactor
    have h2 : lam ^ (-2 : ℝ) = (lam ^ 2)⁻¹ := by
      rw [Real.rpow_neg (le_of_lt hlam_pos), Real.rpow_two]
    have h1 : lam ^ (klAlpha - 2) = lam ^ klAlpha / lam ^ 2 := by
      rw [Real.rpow_sub hlam_pos, Real.rpow_two]
    have h3 : lam ^ (klAlpha - 1) = lam ^ klAlpha / lam := by
      rw [Real.rpow_sub hlam_pos, Real.rpow_one]
    have hlne : lam ≠ 0 := ne_of_gt hlam_pos
    have hden : 1 + lam ^ klAlpha * (1 + lam) / 3 ≠ 0 := by
      have : 0 < lam ^ klAlpha := Real.rpow_pos_of_pos hlam_pos _
      positivity
    rw [h2, h1, h3]
    field_simp [hlne, hden]
    ring
  have hlamA_le3 : lam ^ klAlpha ≤ 3 := by
    rw [← two_rpow_klAlpha]
    exact Real.rpow_le_rpow (le_of_lt hlam_pos) hhi (le_of_lt (lt_trans zero_lt_one klAlpha_gt_one))
  have hu4_lo : (1 / 4 : ℝ) ≤ u4 := by
    rw [hu4_eq, one_div_le_one_div (by norm_num : (0 : ℝ) < 4)
      (by have : 0 < lam ^ klAlpha := Real.rpow_pos_of_pos hlam_pos _; positivity)]
    have hprod : lam ^ klAlpha * (1 + lam) ≤ 3 * (1 + 2) :=
      mul_le_mul hlamA_le3 (by linarith) (by linarith) (by norm_num)
    linarith
  have hu4_lt1 : u4 < 1 := by
    rw [hu4_eq, div_lt_one (by have : 0 < lam ^ klAlpha := Real.rpow_pos_of_pos hlam_pos _; positivity)]
    have : 0 < lam ^ klAlpha * (1 + lam) / 3 := by
      have := Real.rpow_pos_of_pos hlam_pos klAlpha; positivity
    linarith
  -- Exact identity `u1 = 1 / (lam^(-klAlpha) + (1 + lam) / 3) ≥ 25/36`!
  have hu1_eq : u1 = 1 / (lam ^ (-klAlpha) + (1 + lam) / 3) := by
    dsimp only [u1]
    unfold klHaarFactor
    have hneg : lam ^ (-klAlpha) = (lam ^ klAlpha)⁻¹ := Real.rpow_neg (le_of_lt hlam_pos) klAlpha
    have h2 : lam ^ (-2 : ℝ) = (lam ^ 2)⁻¹ := by
      rw [Real.rpow_neg (le_of_lt hlam_pos), Real.rpow_two]
    have h1 : lam ^ (klAlpha - 2) = lam ^ klAlpha / lam ^ 2 := by
      rw [Real.rpow_sub hlam_pos, Real.rpow_two]
    have h3 : lam ^ (klAlpha - 1) = lam ^ klAlpha / lam := by
      rw [Real.rpow_sub hlam_pos, Real.rpow_one]
    have hlne : lam ≠ 0 := ne_of_gt hlam_pos
    have hAne : lam ^ klAlpha ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hlam_pos _)
    rw [hneg, h2, h1, h3]
    field_simp [hlne, hAne]
    ring
  have hlamNegA_le : lam ^ (-klAlpha) ≤ 44 / 100 := by
    have h1 : lam ^ (-klAlpha) ≤ (7 / 4 : ℝ) ^ (-(3 / 2 : ℝ)) := by
      calc lam ^ (-klAlpha) ≤ (7 / 4 : ℝ) ^ (-klAlpha) :=
            Real.rpow_le_rpow_of_nonpos (by norm_num) hlo (by linarith [klAlpha_gt_one])
        _ ≤ (7 / 4 : ℝ) ^ (-(3 / 2 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 7 / 4)
              (by linarith [klAlpha_gt_three_halves])
    have h2 : (7 / 4 : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 44 / 100 := by
      have hsq : ((7 / 4 : ℝ) ^ (-(3 / 2 : ℝ))) ^ 2 ≤ (44 / 100 : ℝ) ^ 2 := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 7 / 4)]
        have hexp : -(3 / 2 : ℝ) * (2 : ℕ) = -3 := by norm_num
        rw [hexp, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 7 / 4)]
        norm_num
      have hnn : 0 ≤ (7 / 4 : ℝ) ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg (by norm_num) _
      nlinarith
    linarith
  have hu1_lo : (25 / 36 : ℝ) ≤ u1 := by
    rw [hu1_eq, div_le_div_iff₀ (by norm_num : (0 : ℝ) < 36)
      (by have : 0 < lam ^ (-klAlpha) := Real.rpow_pos_of_pos hlam_pos _; linarith)]
    linarith
  have hu1_lt1 : u1 < 1 := by
    dsimp only [u1]
    have hnum_lt1 : lam ^ (klAlpha - 2) < 1 := by
      calc lam ^ (klAlpha - 2) < lam ^ (0 : ℝ) :=
            Real.rpow_lt_rpow_of_exponent_lt hlam_gt1 (by linarith [klAlpha_lt_two])
        _ = 1 := Real.rpow_zero lam
    rw [div_lt_one hg_pos]
    linarith
  have h14_lo : ∀ {a x : ℝ}, 0 ≤ a → a ^ 4 ≤ x → a ≤ x ^ ((1 : ℝ) / 4) := by
    intro a x ha hax
    have hr := Real.rpow_le_rpow (by positivity) hax (by norm_num : (0 : ℝ) ≤ 1 / 4)
    have hcancel : (a ^ 4) ^ ((1 : ℝ) / 4) = a := by
      rw [← Real.rpow_natCast a 4, ← Real.rpow_mul ha]; norm_num
    rwa [hcancel] at hr
  have hu44_lo : (1 / 16 : ℝ) ≤ u4 * u4 := by nlinarith
  have hu41_lo : (25 / 144 : ℝ) ≤ u4 * u1 := by nlinarith
  have ha1 : (1 / 2 : ℝ) ≤ (u4 * u4) ^ ((1 : ℝ) / 4) :=
    h14_lo (by norm_num) (by linarith [show (1 / 2 : ℝ) ^ 4 = 1 / 16 by norm_num])
  have ha2 : (64 / 100 : ℝ) ≤ (u4 * u1) ^ ((1 : ℝ) / 4) :=
    h14_lo (by norm_num) (by linarith [show (64 / 100 : ℝ) ^ 4 ≤ 25 / 144 by norm_num])
  have hb1 : (7 / 10 : ℝ) ≤ u4 ^ ((1 : ℝ) / 4) :=
    h14_lo (by norm_num) (by linarith [show (7 / 10 : ℝ) ^ 4 ≤ 1 / 4 by norm_num])
  have hb2 : (9 / 10 : ℝ) ≤ u1 ^ ((1 : ℝ) / 4) :=
    h14_lo (by norm_num) (by linarith [show (9 / 10 : ℝ) ^ 4 ≤ 25 / 36 by norm_num])
  refine ⟨hu4_lo, hu4_lt1, hu1_lo, hu1_lt1, hu44_lo, by linarith, by linarith, by linarith⟩

/-- **Theorem 5.2(1) — Self-Contained Strong Induction on the Compact Polynomial Box `[0, N] × [t₀, T]`**:
accepting stretched-exponential slack `δ ≤ 14/100` on `t ∈ [t₀, T]` (no `t > T` queries ever made!). -/
theorem laplace_stretched_exp_on_poly_box {lam t₀ θ₀ T δ : ℝ} {N : ℕ}
    (hlo : (7 / 4 : ℝ) ≤ lam) (hhi : lam ≤ 2)
    (hH1 : LaplaceUniformTail lam t₀ θ₀)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 14 / 100)
    (hH2 : LaplaceNegAssocRelaxedOn lam t₀ T δ
      (min ((-Real.log θ₀) / (16 * t₀) ^ ((1 : ℝ) / 4)) ((1 / 4 : ℝ) * t₀ ^ ((3 : ℝ) / 4))) N) :
    let c := min ((-Real.log θ₀) / (16 * t₀) ^ ((1 : ℝ) / 4)) ((1 / 4 : ℝ) * t₀ ^ ((3 : ℝ) / 4))
    0 < c ∧ ∀ n : ℕ, n ≤ N → ∀ t : ℝ, t₀ ≤ t → t ≤ T →
      klLaplace lam n t ≤ Real.exp (-c * t ^ ((1 : ℝ) / 4)) ∧
      klLaplaceRes lam 0 n t ≤ Real.exp (-c * t ^ ((1 : ℝ) / 4)) ∧
      klLaplaceRes lam 1 n t ≤ Real.exp (-c * t ^ ((1 : ℝ) / 4)) ∧
      klLaplaceRes lam 2 n t ≤ Real.exp (-c * t ^ ((1 : ℝ) / 4)) := by
  have hlam_pos : 0 < lam := by linarith
  rcases hH1 with ⟨ht0_pos, hθ0_pos, hθ0_lt1, hH1_all⟩
  obtain ⟨hu4, hu4_lt1, hu1, hu1_lt1, hu44_ge, hsumD2, hsumD1, hsumD3⟩ :=
    normalized_weight_surplus_ge hlo hhi
  set u4 : ℝ := lam ^ (-2 : ℝ) / klHaarFactor lam
  set u1 : ℝ := lam ^ (klAlpha - 2) / klHaarFactor lam
  have hu4_pos : 0 < u4 := by linarith
  have hu1_pos : 0 < u1 := by linarith
  set c₁ : ℝ := (-Real.log θ₀) / (16 * t₀) ^ ((1 : ℝ) / 4)
  set c₂ : ℝ := (1 / 4 : ℝ) * t₀ ^ ((3 : ℝ) / 4)
  set c : ℝ := min c₁ c₂
  have hc₁_pos : 0 < c₁ :=
    div_pos (by linarith [Real.log_neg hθ0_pos hθ0_lt1]) (Real.rpow_pos_of_pos (by positivity) _)
  have hc₂_pos : 0 < c₂ := mul_pos (by norm_num) (Real.rpow_pos_of_pos ht0_pos _)
  have hc_pos : 0 < c := lt_min hc₁_pos hc₂_pos
  have hθ0_le : θ₀ ≤ Real.exp (-c * (16 * t₀) ^ ((1 : ℝ) / 4)) := by
    have hc_le : c ≤ c₁ := min_le_left _ _
    have h16_pos : 0 < (16 * t₀) ^ ((1 : ℝ) / 4) :=
      Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < 16 * t₀) ((1 : ℝ) / 4)
    have hmul : c * (16 * t₀) ^ ((1 : ℝ) / 4) ≤ -Real.log θ₀ := by
      have hle := mul_le_mul_of_nonneg_right hc_le (le_of_lt h16_pos)
      dsimp only [c₁] at hle
      rwa [div_mul_cancel₀ _ (ne_of_gt h16_pos)] at hle
    calc θ₀ = Real.exp (Real.log θ₀) := (Real.exp_log hθ0_pos).symm
      _ ≤ Real.exp (-c * (16 * t₀) ^ ((1 : ℝ) / 4)) := Real.exp_le_exp.mpr (by linarith)
  have hc_lin : ∀ t : ℝ, t₀ ≤ t → c * t ^ ((1 : ℝ) / 4) ≤ (1 / 4 : ℝ) * t := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le ht0_pos ht
    have hc_le : c ≤ c₂ := min_le_right _ _
    have ht34 : t₀ ^ ((3 : ℝ) / 4) ≤ t ^ ((3 : ℝ) / 4) :=
      Real.rpow_le_rpow (le_of_lt ht0_pos) ht (by norm_num)
    have hprod : t ^ ((3 : ℝ) / 4) * t ^ ((1 : ℝ) / 4) = t := by
      rw [← Real.rpow_add ht_pos]; norm_num
    calc c * t ^ ((1 : ℝ) / 4)
        ≤ c₂ * t ^ ((1 : ℝ) / 4) := mul_le_mul_of_nonneg_right hc_le (le_of_lt (Real.rpow_pos_of_pos ht_pos _))
      _ ≤ ((1 / 4 : ℝ) * t ^ ((3 : ℝ) / 4)) * t ^ ((1 : ℝ) / 4) := by
          dsimp only [c₂]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht34 (by norm_num))
            (le_of_lt (Real.rpow_pos_of_pos ht_pos _))
      _ = (1 / 4 : ℝ) * t := by rw [mul_assoc, hprod]
  refine ⟨hc_pos, fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hnN t ht htT
    have ht_pos : 0 < t := lt_of_lt_of_le ht0_pos ht
    have havg_of_res : ∀ {B : ℝ},
        klLaplaceRes lam 0 n t ≤ B → klLaplaceRes lam 1 n t ≤ B → klLaplaceRes lam 2 n t ≤ B →
        klLaplace lam n t ≤ B := by
      intro B h0 h1 h2; rw [klLaplace_eq_avg_res]; linarith
    match n with
    | 0 =>
      have h0 : Real.exp (-t) ≤ Real.exp (-c * t ^ ((1 : ℝ) / 4)) :=
        Real.exp_le_exp.mpr (by linarith [hc_lin t ht])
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
            · exact mul_nonneg (le_of_lt (Real.rpow_pos_of_pos hlam_pos _)) (by norm_num)
            · exact le_rfl
          have h2 : 0 ≤ (if i.val % 3 = 2 then lam ^ (klAlpha - 1) * (1 : ℝ) else 0) := by
            split_ifs
            · exact mul_nonneg (le_of_lt (Real.rpow_pos_of_pos hlam_pos _)) (by norm_num)
            · exact le_rfl
          linarith
        have hg_pos : 0 < klHaarFactor lam := klHaarFactor_pos hlam_pos
        calc (1 / 4 : ℝ) ≤ u4 := hu4
          _ ≤ klLinearStep lam (fun _ => 1) i / klHaarFactor lam :=
              div_le_div_of_nonneg_right hstep_ge (le_of_lt hg_pos)
      have hres1 : ∀ r : ℕ, r < 3 → klLaplaceRes lam r 1 t ≤ Real.exp (-c * t ^ ((1 : ℝ) / 4)) := by
        intro r hr
        simp only [klLaplaceRes]
        rw [w_sum_fin_mod3_filter r hr]
        simp only [pow_zero, div_one, one_mul]
        rw [← Equiv.sum_comp (finCongr (by decide : 1 = 3 ^ 0)), Fin.sum_univ_one]
        apply Real.exp_le_exp.mpr
        have hi := hnorm1 ⟨3 * ((finCongr (by decide : 1 = 3 ^ 0)) 0).val + r, by simp; omega⟩
        have hlin := hc_lin t ht
        nlinarith only [hi, hlin, ht_pos]
      exact ⟨havg_of_res (hres1 0 (by decide)) (hres1 1 (by decide)) (hres1 2 (by decide)),
        hres1 0 (by decide), hres1 1 (by decide), hres1 2 (by decide)⟩
    | m + 2 =>
      by_cases ht_small : t ≤ 16 * t₀
      · have hexp_le : θ₀ ≤ Real.exp (-c * t ^ ((1 : ℝ) / 4)) := by
          have ht14 : t ^ ((1 : ℝ) / 4) ≤ (16 * t₀) ^ ((1 : ℝ) / 4) :=
            Real.rpow_le_rpow (le_of_lt ht_pos) ht_small (by norm_num)
          exact le_trans hθ0_le (Real.exp_le_exp.mpr (by nlinarith only [hc_pos, ht14]))
        have hH1_n := hH1_all (m + 2)
        exact ⟨le_trans (klLaplace_anti hlam_pos (m + 2) ht) (le_trans hH1_n.1 hexp_le),
               le_trans (klLaplaceRes_anti hlam_pos 0 (m + 2) ht) (le_trans hH1_n.2.1 hexp_le),
               le_trans (klLaplaceRes_anti hlam_pos 1 (m + 2) ht) (le_trans hH1_n.2.2.1 hexp_le),
               le_trans (klLaplaceRes_anti hlam_pos 2 (m + 2) ht) (le_trans hH1_n.2.2.2 hexp_le)⟩
      · push Not at ht_small
        have ht_u4_lo : t₀ ≤ t * u4 := by nlinarith only [ht_small, hu4, ht0_pos]
        have ht_u4_hi : t * u4 ≤ T := by nlinarith only [ht_pos, hu4_lt1, htT]
        have ht_u1_lo : t₀ ≤ t * u1 := by nlinarith only [ht_small, hu1, ht0_pos]
        have ht_u1_hi : t * u1 ≤ T := by nlinarith only [ht_pos, hu1_lt1, htT]
        have ht_u44_lo : t₀ ≤ t * u4 * u4 := by nlinarith only [ht_small, hu44_ge, ht0_pos]
        have ht_u44_hi : t * u4 * u4 ≤ T := by
          have hnn : 0 ≤ t * u4 := mul_nonneg (le_of_lt ht_pos) (le_of_lt hu4_pos)
          nlinarith only [ht_u4_hi, hu4_lt1, hnn]
        have ht_u41_lo : t₀ ≤ t * u4 * u1 := by
          have hu41 : (25 / 144 : ℝ) ≤ u4 * u1 := by nlinarith only [hu4, hu1]
          nlinarith only [ht_small, hu41, ht0_pos]
        have ht_u41_hi : t * u4 * u1 ≤ T := by
          have hnn : 0 ≤ t * u4 := mul_nonneg (le_of_lt ht_pos) (le_of_lt hu4_pos)
          nlinarith only [ht_u4_hi, hu1_lt1, hnn]
        have hih1 := ih (m + 1) (by omega) (by omega)
        have hih0 := ih m (by omega) (by omega)
        have hH2_m1 := hH2 (m + 1) (by omega) t ht htT
        have hH2_m0 := hH2 m (by omega) (t * u4) ht_u4_lo ht_u4_hi
        have ht14_pos : 0 < t ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos ht_pos _
        have hct_pos : 0 < c * t ^ ((1 : ℝ) / 4) := mul_pos hc_pos ht14_pos
        have hlap_nn : ∀ k s, 0 ≤ klLaplace lam k s := fun k s => by
          unfold klLaplace haarMean
          exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => le_of_lt (Real.exp_pos _))
        -- D1 (`r = 0`)
        have hD1 : klLaplaceRes lam 0 (m + 2) t ≤ Real.exp (-c * t ^ ((1 : ℝ) / 4)) := by
          have hb1 := (hih1 (t * u4) ht_u4_lo ht_u4_hi).2.2.2
          have hb2 := (hih1 (t * u1) ht_u1_lo ht_u1_hi).1
          have hmul : klLaplaceRes lam 0 (m + 2) t ≤
              Real.exp (δ * c * t ^ ((1 : ℝ) / 4)) *
                Real.exp (-c * (t * u4) ^ ((1 : ℝ) / 4)) *
                Real.exp (-c * (t * u1) ^ ((1 : ℝ) / 4)) := by
            refine le_trans hH2_m1.1 ?_
            have h1 := mul_le_mul_of_nonneg_left hb1 (le_of_lt (Real.exp_pos (δ * c * t ^ ((1 : ℝ) / 4))))
            exact mul_le_mul h1 hb2 (hlap_nn _ _) (mul_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt (Real.exp_pos _)))
          rw [← Real.exp_add, ← Real.exp_add,
              Real.mul_rpow (le_of_lt ht_pos) (le_of_lt hu4_pos),
              Real.mul_rpow (le_of_lt ht_pos) (le_of_lt hu1_pos)] at hmul
          refine le_trans hmul (Real.exp_le_exp.mpr ?_)
          have hexp :
              δ * c * t ^ ((1 : ℝ) / 4) + -c * (t ^ ((1 : ℝ) / 4) * u4 ^ ((1 : ℝ) / 4)) +
                -c * (t ^ ((1 : ℝ) / 4) * u1 ^ ((1 : ℝ) / 4)) =
              -(c * t ^ ((1 : ℝ) / 4)) * (u4 ^ ((1 : ℝ) / 4) + u1 ^ ((1 : ℝ) / 4) - δ) := by ring
          rw [hexp]; nlinarith only [hct_pos, hsumD1, hδ1]
        -- D3 (`r = 2`, monotone argument `t`!)
        have hD3 : klLaplaceRes lam 2 (m + 2) t ≤ Real.exp (-c * t ^ ((1 : ℝ) / 4)) := by
          have hb1 := (hih1 (t * u4) ht_u4_lo ht_u4_hi).2.2.1
          have hb2 := (hih1 t ht htT).1
          have hmul : klLaplaceRes lam 2 (m + 2) t ≤
              Real.exp (δ * c * t ^ ((1 : ℝ) / 4)) *
                Real.exp (-c * (t * u4) ^ ((1 : ℝ) / 4)) *
                Real.exp (-c * t ^ ((1 : ℝ) / 4)) := by
            refine le_trans hH2_m1.2 ?_
            have h1 := mul_le_mul_of_nonneg_left hb1 (le_of_lt (Real.exp_pos (δ * c * t ^ ((1 : ℝ) / 4))))
            exact mul_le_mul h1 hb2 (hlap_nn _ _) (mul_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt (Real.exp_pos _)))
          rw [← Real.exp_add, ← Real.exp_add,
              Real.mul_rpow (le_of_lt ht_pos) (le_of_lt hu4_pos)] at hmul
          refine le_trans hmul (Real.exp_le_exp.mpr ?_)
          have hexp :
              δ * c * t ^ ((1 : ℝ) / 4) + -c * (t ^ ((1 : ℝ) / 4) * u4 ^ ((1 : ℝ) / 4)) +
                -c * t ^ ((1 : ℝ) / 4) =
              -(c * t ^ ((1 : ℝ) / 4)) * (u4 ^ ((1 : ℝ) / 4) + 1 - δ) := by ring
          rw [hexp]; nlinarith only [hct_pos, hsumD3, hδ1]
        -- D2 (`r = 1`: 2-step `D2 → D1 → (D3, Ω)`)
        have hD2 : klLaplaceRes lam 1 (m + 2) t ≤ Real.exp (-c * t ^ ((1 : ℝ) / 4)) := by
          rw [klLaplaceRes_D2_succ hlam_pos (m + 1) t]
          have hb1 := (hih0 (t * u4 * u4) ht_u44_lo ht_u44_hi).2.2.2
          have hb2 := (hih0 (t * u4 * u1) ht_u41_lo ht_u41_hi).1
          have hmul : klLaplaceRes lam 0 (m + 1) (t * u4) ≤
              Real.exp (δ * c * (t * u4) ^ ((1 : ℝ) / 4)) *
                Real.exp (-c * (t * u4 * u4) ^ ((1 : ℝ) / 4)) *
                Real.exp (-c * (t * u4 * u1) ^ ((1 : ℝ) / 4)) := by
            refine le_trans hH2_m0.1 ?_
            have h1 := mul_le_mul_of_nonneg_left hb1 (le_of_lt (Real.exp_pos (δ * c * (t * u4) ^ ((1 : ℝ) / 4))))
            exact mul_le_mul h1 hb2 (hlap_nn _ _) (mul_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt (Real.exp_pos _)))
          have heq1 : t * u4 * u4 = t * (u4 * u4) := by ring
          have heq2 : t * u4 * u1 = t * (u4 * u1) := by ring
          rw [heq1, heq2, ← Real.exp_add, ← Real.exp_add,
              Real.mul_rpow (le_of_lt ht_pos) (le_of_lt hu4_pos),
              Real.mul_rpow (le_of_lt ht_pos) (mul_nonneg (le_of_lt hu4_pos) (le_of_lt hu4_pos)),
              Real.mul_rpow (le_of_lt ht_pos) (mul_nonneg (le_of_lt hu4_pos) (le_of_lt hu1_pos))] at hmul
          have hu4_14_le1 : u4 ^ ((1 : ℝ) / 4) ≤ 1 := by
            calc u4 ^ ((1 : ℝ) / 4) ≤ (1 : ℝ) ^ ((1 : ℝ) / 4) :=
                  Real.rpow_le_rpow (le_of_lt hu4_pos) (le_of_lt hu4_lt1) (by norm_num)
              _ = 1 := by norm_num
          refine le_trans hmul (Real.exp_le_exp.mpr ?_)
          have hslack : δ * c * (t ^ ((1 : ℝ) / 4) * u4 ^ ((1 : ℝ) / 4)) ≤ δ * c * t ^ ((1 : ℝ) / 4) := by
            have hnn : 0 ≤ δ * (c * t ^ ((1 : ℝ) / 4)) := mul_nonneg hδ0 (le_of_lt hct_pos)
            nlinarith only [hnn, hu4_14_le1]
          have hexp :
              δ * c * t ^ ((1 : ℝ) / 4) +
                -c * (t ^ ((1 : ℝ) / 4) * (u4 * u4) ^ ((1 : ℝ) / 4)) +
                -c * (t ^ ((1 : ℝ) / 4) * (u4 * u1) ^ ((1 : ℝ) / 4)) =
              -(c * t ^ ((1 : ℝ) / 4)) * ((u4 * u4) ^ ((1 : ℝ) / 4) + (u4 * u1) ^ ((1 : ℝ) / 4) - δ) := by ring
          have hbound_d2 :
              -(c * t ^ ((1 : ℝ) / 4)) * ((u4 * u4) ^ ((1 : ℝ) / 4) + (u4 * u1) ^ ((1 : ℝ) / 4) - δ) ≤
                -c * t ^ ((1 : ℝ) / 4) := by nlinarith only [hct_pos, hsumD2, hδ1]
          linarith only [hslack, hexp, hbound_d2]
        exact ⟨havg_of_res hD1 hD2 hD3, hD1, hD2, hD3⟩

/-- **Theorem 5.2(2) — Direct Single-Point Chernoff Floor `Ω(N^(-3))`**:
`klLaplace lam N T_N ≤ exp(-c * T_N^(1/4))` at the SINGLE polynomial point
`T_N = ((2 * N * Real.log 3) / c) ^ 4` forces `klNormIter lam N i ≥ c^4 / (16 * (log 3)^3 * N^3)`
for EVERY `i : Fin (3 ^ N)`! -/
theorem klNormIter_min_ge_inv_cube_of_poly_laplace {lam c : ℝ} {N : ℕ}
    (hc : 0 < c) (hN : 1 ≤ N)
    (hdec : klLaplace lam N (((2 * (N : ℝ) * Real.log 3) / c) ^ 4) ≤
      Real.exp (-c * ((((2 * (N : ℝ) * Real.log 3) / c) ^ 4) ^ ((1 : ℝ) / 4))))
    (i : Fin (3 ^ N)) :
    c ^ 4 / (16 * (Real.log 3) ^ 3 * (N : ℝ) ^ 3) ≤ klNormIter lam N i := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  set A : ℝ := (2 * (N : ℝ) * Real.log 3) / c
  have hA_pos : 0 < A := by positivity
  have hpow_cancel : (A ^ 4) ^ ((1 : ℝ) / 4) = A := by
    rw [← Real.rpow_natCast A 4, ← Real.rpow_mul (le_of_lt hA_pos)]; norm_num
  have hdec' : klLaplace lam N (A ^ 4) ≤ Real.exp (-2 * (N : ℝ) * Real.log 3) := by
    rw [hpow_cancel] at hdec
    have hcA : -c * A = -2 * (N : ℝ) * Real.log 3 := by
      dsimp only [A]; field_simp [ne_of_gt hc]
    rwa [hcA] at hdec
  -- Single-term Markov/Chernoff lower bound `(1 / 3^N) * exp(-A^4 * Y_N(i)) ≤ Φ_N(A^4)`.
  have hmarkov : (1 / (3 : ℝ) ^ N) * Real.exp (-(A ^ 4) * klNormIter lam N i) ≤
      klLaplace lam N (A ^ 4) := by
    unfold klLaplace haarMean
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Finset.single_le_sum
      (f := fun j : Fin (3 ^ N) => Real.exp (-(A ^ 4) * klNormIter lam N j))
      (fun _ _ => le_of_lt (Real.exp_pos _)) (Finset.mem_univ i)
  have h3inv : (1 / (3 : ℝ) ^ N) = Real.exp (-(N : ℝ) * Real.log 3) := by
    rw [one_div, ← Real.exp_log (by positivity : (0 : ℝ) < (3 : ℝ) ^ N), ← Real.exp_neg, Real.log_pow]
    congr 1; ring
  have hexp_le : Real.exp (-(N : ℝ) * Real.log 3 - A ^ 4 * klNormIter lam N i) ≤
      Real.exp (-2 * (N : ℝ) * Real.log 3) := by
    have hmul := le_trans hmarkov hdec'
    rw [h3inv, ← Real.exp_add] at hmul
    convert hmul using 2; ring
  have hlin : (N : ℝ) * Real.log 3 ≤ A ^ 4 * klNormIter lam N i := by
    have := Real.exp_le_exp.mp hexp_le
    linarith
  have hA4_pos : 0 < A ^ 4 := pow_pos hA_pos 4
  have hdiv := (div_le_iff₀ hA4_pos).mpr (by linarith : (N : ℝ) * Real.log 3 ≤ klNormIter lam N i * A ^ 4)
  have heq : c ^ 4 / (16 * (Real.log 3) ^ 3 * (N : ℝ) ^ 3) = (N : ℝ) * Real.log 3 / A ^ 4 := by
    dsimp only [A]
    field_simp [ne_of_gt hc, ne_of_gt hlog3_pos, ne_of_gt hN_pos]
    ring
  rwa [heq]

private theorem one_add_pow_ge_quartic {δ : ℝ} (hδ : 0 ≤ δ) (n : ℕ) :
    (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) / 24 * δ ^ 4 ≤ (1 + δ) ^ n := by
  have h1 : ∀ k : ℕ, 1 + (k : ℝ) * δ ≤ (1 + δ) ^ k := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      push_cast; rw [pow_succ (1 + δ) k]
      have hkd : 0 ≤ (k : ℝ) * δ ^ 2 := by positivity
      nlinarith only [ih, hδ, hkd]
  have h2 : ∀ k : ℕ, (k : ℝ) * ((k : ℝ) - 1) / 2 * δ ^ 2 ≤ (1 + δ) ^ k := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      have hk1 := h1 k; push_cast; rw [pow_succ (1 + δ) k]
      have hmul := mul_le_mul_of_nonneg_right hk1 hδ
      have hadd := mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ 1 + δ)
      have hkd : 0 ≤ (k : ℝ) * ((k : ℝ) - 1) / 2 * δ ^ 3 := by
        cases k with
        | zero => simp
        | succ m =>
          push_cast
          rw [show ((m : ℝ) + 1 - 1) = (m : ℝ) by ring]
          positivity
      nlinarith only [ih, hmul, hδ, hkd]
  have h3 : ∀ k : ℕ, (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) / 6 * δ ^ 3 ≤ (1 + δ) ^ k := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      have hk2 := h2 k; push_cast; rw [pow_succ (1 + δ) k]
      have hmul := mul_le_mul_of_nonneg_right hk2 hδ
      nlinarith only [ih, hmul, hδ]
  induction n with
  | zero => simp
  | succ k ih =>
    have hk3 := h3 k; push_cast; rw [pow_succ (1 + δ) k]
    have hmul := mul_le_mul_of_nonneg_right hk3 hδ
    nlinarith only [ih, hmul, hδ]

/-- **Theorem 5.2(3) — Direct `reachesOneCount` Lower Bound from Relaxed Polynomial-`t` `(H2)`**:
for any `lam ∈ [7/4, 2)` and `(H1)` at `(t₀, θ₀)`, relaxed `(H2)` on the finite polynomial box
`[0, N) × [t₀, max t₀ (((2 N log 3)/c)^4)]` (for a single sufficiently large `N`) unconditionally
implies `∃ C > 0, ∀ X ≥ 1, C * X^(log₂ lam) ≤ reachesOneCount X`! -/
theorem reachesOneCount_lower_bound_of_relaxed_poly_H2 {lam t₀ θ₀ δ : ℝ}
    (hlo : (7 / 4 : ℝ) ≤ lam) (hhi : lam < 2)
    (hH1 : LaplaceUniformTail lam t₀ θ₀)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 14 / 100)
    (hH2 : ∀ N : ℕ,
      let c := min ((-Real.log θ₀) / (16 * t₀) ^ ((1 : ℝ) / 4)) ((1 / 4 : ℝ) * t₀ ^ ((3 : ℝ) / 4))
      LaplaceNegAssocRelaxedOn lam t₀ (max t₀ (((2 * (N : ℝ) * Real.log 3) / c) ^ 4)) δ c N) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
      C * (X : ℝ) ^ (Real.log lam / Real.log 2) ≤ (reachesOneCount X : ℝ) := by
  have hlam_pos : 0 < lam := by linarith
  have hlam1 : 1 ≤ lam := by linarith
  set c : ℝ := min ((-Real.log θ₀) / (16 * t₀) ^ ((1 : ℝ) / 4)) ((1 / 4 : ℝ) * t₀ ^ ((3 : ℝ) / 4))
  have hc_pos : 0 < c := (laplace_stretched_exp_on_poly_box hlo (le_of_lt hhi) hH1 hδ0 hδ1 (hH2 0)).1
  have hg_gt1 : 1 < klHaarFactor lam := klHaarFactor_gt_one hlam_pos hhi
  set η : ℝ := klHaarFactor lam - 1
  have hη_pos : 0 < η := by dsimp only [η]; linarith
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  -- Choose `N ≥ 4` large enough for BOTH `t₀ ≤ ((2 N log 3)/c)^4` (Report U Note 1!)
  -- AND `g(lam)^N * (c^4 / (16 * (log 3)^3 * N^3)) ≥ 1`.
  set B1 : ℝ := c * t₀ ^ ((1 : ℝ) / 4) / (2 * Real.log 3)
  set B2 : ℝ := 384 * (Real.log 3) ^ 3 / (c ^ 4 * η ^ 4)
  set N : ℕ := max 6 (max (⌈B1⌉₊ + 1) (⌈2 * B2⌉₊ + 6))
  have hN6 : 6 ≤ N := le_max_left _ _
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  -- Verify `t₀ ≤ ((2 N log 3)/c)^4`.
  have hTN_ge_t0 : t₀ ≤ ((2 * (N : ℝ) * Real.log 3) / c) ^ 4 := by
    have ht0_pos : 0 < t₀ := hH1.1
    have h1 : B1 ≤ (N : ℝ) := by
      have hn : ⌈B1⌉₊ + 1 ≤ N := le_trans (le_max_left _ _) (le_max_right _ _)
      have hcast : (⌈B1⌉₊ : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hn
      linarith [Nat.le_ceil B1]
    have h2 : t₀ ^ ((1 : ℝ) / 4) ≤ (2 * (N : ℝ) * Real.log 3) / c := by
      have hmul := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 2 * Real.log 3)
      dsimp only [B1] at hmul
      rw [div_mul_cancel₀ _ (ne_of_gt (by positivity : 0 < 2 * Real.log 3))] at hmul
      exact (le_div_iff₀ hc_pos).mpr (by linarith)
    have hpow := pow_le_pow_left₀ (Real.rpow_nonneg (le_of_lt ht0_pos) _) h2 4
    have hlhs : (t₀ ^ ((1 : ℝ) / 4)) ^ 4 = t₀ := by
      rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (le_of_lt ht0_pos)]; norm_num
    rwa [hlhs] at hpow
  -- Extract the stretched-exponential bound at `T_N = ((2 N log 3)/c)^4 ≤ max t₀ T_N`.
  have hbox := (laplace_stretched_exp_on_poly_box hlo (le_of_lt hhi) hH1 hδ0 hδ1 (hH2 N)).2
  have hdecN := (hbox N le_rfl (((2 * (N : ℝ) * Real.log 3) / c) ^ 4) hTN_ge_t0 (le_max_right _ _)).1
  -- Show `klHaarFactor lam ^ N * (c^4 / (16 * (log 3)^3 * N^3)) ≥ 1`.
  have hgN_ge : 16 * (Real.log 3) ^ 3 * (N : ℝ) ^ 3 / c ^ 4 ≤ (klHaarFactor lam) ^ N := by
    have hquart := one_add_pow_ge_quartic (le_of_lt hη_pos) N
    have h1η : 1 + η = klHaarFactor lam := by dsimp only [η]; ring
    rw [h1η] at hquart
    have hN_ge_2B2 : 2 * B2 ≤ (N : ℝ) - 3 := by
      have hn : ⌈2 * B2⌉₊ + 6 ≤ N := le_trans (le_max_right _ _) (le_max_right _ _)
      have hcast : (⌈2 * B2⌉₊ : ℝ) + 6 ≤ (N : ℝ) := by exact_mod_cast hn
      linarith [Nat.le_ceil (2 * B2)]
    have hN_ge6 : (6 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN6
    have hN1_lo : (N : ℝ) / 2 ≤ (N : ℝ) - 1 := by linarith
    have hN2_lo : (N : ℝ) / 2 ≤ (N : ℝ) - 2 := by linarith
    have hN3_lo : (N : ℝ) / 2 ≤ (N : ℝ) - 3 := by linarith
    -- `(N - 1) * (N - 2) * (N - 3) ≥ (N/2) * (N/2) * (2 B2) = (1/2) * N^2 * B2`... wait use `N * (N-1) * (N-2) * (N-3) ≥ N * (N/2) * (N/2) * (2 B2) = (1/2) N^3 B2`!
    -- Even better, `(N - 3) ≥ 2 * B2` gives `N * (N - 1) * (N - 2) * (N - 3) / 24 ≥ N * (N/2) * (N/2) * (2 * B2) / 24`? Check constant: `2 / (4 * 24) = 1 / 48`!
    -- Wait: `B2 = 384 * (log 3)^3 / (c^4 * η^4)`, so `B2 / 48 = 8 * ...` — need `16`, so use `4 * B2`? Let's check exact arithmetic!
    -- Actually `(N - 1) ≥ (2/3) N`, `(N - 2) ≥ (2/3) N` since `N ≥ 6`! Check: `N ≥ 6 ⇒ N - 2 ≥ (2/3) N` (`6 - 2 = 4 = 2/3 * 6`)!
    -- Then `N * (N-1) * (N-2) * (N-3) / 24 ≥ N * (2N/3) * (2N/3) * (2 B2) / 24 = (8/216) N^3 B2 = (1/27) N^3 B2`!
    -- Wait: `384 / 27 = 14.22 < 16`! Use `N - 3 ≥ 2 * B2`? Wait: `(N - 1) ≥ (5/6) N` and `(N - 2) ≥ (2/3) N` for `N ≥ 6`!
    -- Check: `5/6 * 2/3 * 2 / 24 = 20 / (18 * 24) = 5 / 108`! And `384 * 5 / 108 = 1920 / 108 = 17.77 > 16`!!
    have hN1_56 : (5 / 6 : ℝ) * (N : ℝ) ≤ (N : ℝ) - 1 := by linarith
    have hN2_23 : (2 / 3 : ℝ) * (N : ℝ) ≤ (N : ℝ) - 2 := by linarith
    have hB2_nn : 0 ≤ B2 := by dsimp only [B2]; positivity
    have hprod_ge : (N : ℝ) * ((5 / 6 : ℝ) * (N : ℝ)) * ((2 / 3 : ℝ) * (N : ℝ)) * (2 * B2) ≤
        (N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) * ((N : ℝ) - 3) := by
      have h12 : (N : ℝ) * ((5 / 6 : ℝ) * (N : ℝ)) ≤ (N : ℝ) * ((N : ℝ) - 1) :=
        mul_le_mul_of_nonneg_left hN1_56 (le_of_lt hN_pos)
      have h123 : (N : ℝ) * ((5 / 6 : ℝ) * (N : ℝ)) * ((2 / 3 : ℝ) * (N : ℝ)) ≤
          (N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) :=
        mul_le_mul h12 hN2_23 (by positivity) (by nlinarith)
      exact mul_le_mul h123 hN_ge_2B2 (by positivity) (by nlinarith)
    have hnum_eq :
        (N : ℝ) * ((5 / 6 : ℝ) * (N : ℝ)) * ((2 / 3 : ℝ) * (N : ℝ)) * (2 * B2) / 24 * η ^ 4 =
          (160 / 9 : ℝ) * (Real.log 3) ^ 3 * (N : ℝ) ^ 3 / c ^ 4 := by
      dsimp only [B2]
      field_simp [ne_of_gt hc_pos, ne_of_gt hη_pos]
      ring
    have hstep : (160 / 9 : ℝ) * (Real.log 3) ^ 3 * (N : ℝ) ^ 3 / c ^ 4 ≤
        (N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) * ((N : ℝ) - 3) / 24 * η ^ 4 := by
      rw [← hnum_eq]
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right hprod_ge (by norm_num)) (by positivity)
    have h16_le : 16 * (Real.log 3) ^ 3 * (N : ℝ) ^ 3 / c ^ 4 ≤
        (160 / 9 : ℝ) * (Real.log 3) ^ 3 * (N : ℝ) ^ 3 / c ^ 4 := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      have hpos3 : 0 ≤ (Real.log 3) ^ 3 * (N : ℝ) ^ 3 := by positivity
      nlinarith
    linarith
  -- Deduce `∀ i, 1 ≤ klIter lam N i` and invoke `reachesOneCount_lower_bound_of_klIter_ge_one`!
  have hkl_ge1 : ∀ i : Fin (3 ^ N), 1 ≤ klIter lam N i := by
    intro i
    have hmin := klNormIter_min_ge_inv_cube_of_poly_laplace hc_pos hN1 hdecN i
    have hg_pos : 0 < (klHaarFactor lam) ^ N := pow_pos (klHaarFactor_pos hlam_pos) N
    have hkl_eq : klIter lam N i = (klHaarFactor lam) ^ N * klNormIter lam N i := by
      unfold klNormIter; field_simp [ne_of_gt hg_pos]
    rw [hkl_eq]
    have hmul := mul_le_mul hgN_ge hmin (by positivity) (le_of_lt hg_pos)
    have hcancel : (16 * (Real.log 3) ^ 3 * (N : ℝ) ^ 3 / c ^ 4) *
        (c ^ 4 / (16 * (Real.log 3) ^ 3 * (N : ℝ) ^ 3)) = 1 := by
      field_simp [ne_of_gt hc_pos, ne_of_gt hlog3_pos, ne_of_gt hN_pos]
    linarith
  exact reachesOneCount_lower_bound_of_klIter_ge_one hlam1 (le_of_lt hhi) hN1 hkl_ge1

/-- **Theorem 5.2(4) — Full Conjecture 1.1 Reduction from Relaxed Polynomial-`t` `(H2)`**! -/
theorem reachesOneCount_all_eps_of_relaxed_poly_H2
    (h : ∀ lam : ℝ, (7 / 4 : ℝ) < lam → lam < 2 →
      ∃ t₀ θ₀ δ : ℝ, LaplaceUniformTail lam t₀ θ₀ ∧ 0 ≤ δ ∧ δ ≤ 14 / 100 ∧
        ∀ N : ℕ,
          let c := min ((-Real.log θ₀) / (16 * t₀) ^ ((1 : ℝ) / 4)) ((1 / 4 : ℝ) * t₀ ^ ((3 : ℝ) / 4))
          LaplaceNegAssocRelaxedOn lam t₀ (max t₀ (((2 * (N : ℝ) * Real.log 3) / c) ^ 4)) δ c N) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
      C * (X : ℝ) ^ (1 - ε) ≤ (reachesOneCount X : ℝ) := by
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
    have h2eps_lt2 : (2 : ℝ) ^ (1 - ε) < 2 := by
      calc (2 : ℝ) ^ (1 - ε) < (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) (by linarith)
        _ = 2 := Real.rpow_one 2
    set lo : ℝ := max (7 / 4 : ℝ) ((2 : ℝ) ^ (1 - ε))
    have hlo_lt2 : lo < 2 := max_lt (by norm_num) h2eps_lt2
    set lam : ℝ := (lo + 2) / 2
    have hlo_lt_lam : lo < lam := by dsimp only [lam]; linarith
    have hlam_gt : (7 / 4 : ℝ) < lam := lt_of_le_of_lt (le_max_left (7 / 4 : ℝ) ((2 : ℝ) ^ (1 - ε))) hlo_lt_lam
    have hlam_lt2 : lam < 2 := by dsimp only [lam]; linarith
    have hlam_ge_2eps : (2 : ℝ) ^ (1 - ε) ≤ lam :=
      le_of_lt (lt_of_le_of_lt (le_max_right (7 / 4 : ℝ) ((2 : ℝ) ^ (1 - ε))) hlo_lt_lam)
    obtain ⟨t₀, θ₀, δ, hH1, hδ0, hδ1, hH2⟩ := h lam hlam_gt hlam_lt2
    obtain ⟨C, hC_pos, hbound⟩ :=
      reachesOneCount_lower_bound_of_relaxed_poly_H2 (le_of_lt hlam_gt) hlam_lt2 hH1 hδ0 hδ1 hH2
    have hexp_le : 1 - ε ≤ Real.log lam / Real.log 2 := by
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      rw [le_div_iff₀ hlog2]
      have hlog := Real.log_le_log (Real.rpow_pos_of_pos (by norm_num) _) hlam_ge_2eps
      rwa [Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at hlog
    refine ⟨C, hC_pos, fun X hX => ?_⟩
    have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
    have hpow := Real.rpow_le_rpow_of_exponent_le hX1 hexp_le
    exact le_trans (mul_le_mul_of_nonneg_left hpow (le_of_lt hC_pos)) (hbound X hX)

end RelaxedPolyTheorem34

/-!
## 3. Unconditional Exact `Odom+` (9-State) & `Odom-` (27-State) Refutation of `(H2)`
-/

/-- Real-valued linear `λ = 2` odometer step (`isPlus = true` for `Odom+` `i + 1`,
`isPlus = false` for `Odom-` `i - 1`). -/
noncomputable def odomTwoStep (isPlus : Bool) {n : ℕ} (f : Fin (3 ^ n) → ℝ)
    (i : Fin (3 ^ (n + 1))) : ℝ :=
  let j : ℕ := (if isPlus then i.val + 1 else i.val + 3 ^ n - 1) % 3 ^ n
  (1 / 4 : ℝ) * f ⟨j, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ +
  (if i.val % 3 = 0 then (3 / 4 : ℝ) * f ⟨i.val / 3, by have := i.isLt; have := pow_succ' 3 n; omega⟩ else 0) +
  (if i.val % 3 = 2 then (3 / 2 : ℝ) * f ⟨i.val / 3, by have := i.isLt; have := pow_succ' 3 n; omega⟩ else 0)

/-- Iterated `λ = 2` linear odometer cascade `Y_n^{Odom±}` on `Fin (3 ^ n)`. -/
noncomputable def odomTwoIter (isPlus : Bool) : (n : ℕ) → Fin (3 ^ n) → ℝ
  | 0 => fun _ => 1
  | n + 1 => odomTwoStep isPlus (odomTwoIter isPlus n)

/-- Computable pure-`ℕ` scaled mirror of `odomTwoIter` (index-free `ℕ → ℕ` for fast `decide`). -/
def odomTwoIterNatVal (isPlus : Bool) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | n + 1, i =>
      let j : ℕ := (if isPlus then i + 1 else i + 3 ^ n - 1) % 3 ^ n
      odomTwoIterNatVal isPlus n j +
      (if i % 3 = 0 then 3 * odomTwoIterNatVal isPlus n (i / 3) else 0) +
      (if i % 3 = 2 then 6 * odomTwoIterNatVal isPlus n (i / 3) else 0)

/-- Global Laplace transform of `odomTwoIter`. -/
noncomputable def odomLaplace (isPlus : Bool) (n : ℕ) (t : ℝ) : ℝ :=
  haarMean (fun i => Real.exp (-t * odomTwoIter isPlus n i))

/-- Conditional mod-3 Laplace transform of `odomTwoIter` on residue class `r ∈ {0, 1, 2}`. -/
noncomputable def odomLaplaceRes (isPlus : Bool) (r : ℕ) : ℕ → ℝ → ℝ
  | 0, t => Real.exp (-t)
  | n + 1, t =>
      (1 / (3 : ℝ) ^ n) *
        ∑ i ∈ Finset.univ.filter (fun i : Fin (3 ^ (n + 1)) => i.val % 3 = r),
          Real.exp (-t * odomTwoIter isPlus (n + 1) i)

section OdometerH2Refutations

private def sumRange (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => sumRange f n + f n

private theorem sumRange_eq_fin_sum {N : ℕ} (f : ℕ → ℕ) :
    sumRange f N = ∑ i : Fin N, f i.val := by
  induction N with
  | zero => simp [sumRange]
  | succ n ih => rw [sumRange, Fin.sum_univ_castSucc, ih]; rfl

/-- Exact formal certification that `Odom-` (`i ↦ (i + 3^(n+1) - 1) % 3^(n+1)`) has the
**EXACT SAME `mod 3` transition cycle** `D1 → D3 → D2 → D1` as Collatz `i ↦ 4 * i + 2`! -/
theorem odomMinus_mod3_cycle_eq_collatz (n i : ℕ) :
    ((i + 3 ^ (n + 1) - 1) % 3 ^ (n + 1)) % 3 = (4 * i + 2) % 3 := by
  have h3dvd : 3 ∣ 3 ^ (n + 1) := by rw [pow_succ']; exact dvd_mul_right 3 _
  have hpos : 1 ≤ 3 ^ (n + 1) := w3pow_pos (n + 1)
  rw [Nat.mod_mod_of_dvd _ h3dvd]
  have h3m : 3 ^ (n + 1) % 3 = 0 := Nat.dvd_iff_mod_eq_zero.mp h3dvd
  omega

theorem odomTwoIter_eq_natDiv (isPlus : Bool) :
    ∀ (n : ℕ) (i : Fin (3 ^ n)), odomTwoIter isPlus n i = (odomTwoIterNatVal isPlus n i.val : ℝ) / (4 : ℝ) ^ n
  | 0, _ => by simp [odomTwoIter, odomTwoIterNatVal]
  | n + 1, i => by
    unfold odomTwoIter odomTwoIterNatVal odomTwoStep
    have ih := odomTwoIter_eq_natDiv isPlus n
    simp only [ih, pow_succ, Nat.cast_add, Nat.cast_ite, Nat.cast_mul, Nat.cast_zero, Nat.cast_ofNat]
    have h4 : (4 : ℝ) ^ n ≠ 0 := by positivity
    have hrc : i.val % 3 = 0 ∨ i.val % 3 = 1 ∨ i.val % 3 = 2 := by omega
    cases isPlus with
    | true =>
      rcases hrc with h0 | h1 | h2
      · simp only [↓reduceIte, h0, show (0 : ℕ) ≠ 2 by decide]; field_simp [h4]; ring
      · simp only [↓reduceIte, h1, show (1 : ℕ) ≠ 0 by decide, show (1 : ℕ) ≠ 2 by decide]; field_simp [h4]; ring
      · simp only [↓reduceIte, h2, show (2 : ℕ) ≠ 0 by decide]; field_simp [h4]; ring
    | false =>
      rcases hrc with h0 | h1 | h2
      · simp only [Bool.false_eq_true, ↓reduceIte, h0, show (0 : ℕ) ≠ 2 by decide]; field_simp [h4]; ring
      · simp only [Bool.false_eq_true, ↓reduceIte, h1, show (1 : ℕ) ≠ 0 by decide, show (1 : ℕ) ≠ 2 by decide]; field_simp [h4]; ring
      · simp only [Bool.false_eq_true, ↓reduceIte, h2, show (2 : ℕ) ≠ 0 by decide]; field_simp [h4]; ring

/-- Structurally recursive pure-`ℕ` binary-squaring lower bound for `(a / S) ^ n` (all intermediates
`≤ S^2`, zero big-integer blowup, instant kernel `decide`). -/
def powScaleLoAux (S a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, n =>
      if n = 0 then S
      else
        let h := powScaleLoAux S a fuel (n / 2)
        let sq := (h * h) / S
        if n % 2 = 0 then sq else (a * sq) / S

/-- Fast pure-`ℕ` binary-squaring lower bound for `(a / S) ^ n` (exact up to `n < 2^16`). -/
def powScaleLo (S a n : ℕ) : ℕ := powScaleLoAux S a 16 n

/-- Structurally recursive pure-`ℕ` binary-squaring upper bound for `(a / S) ^ n` (exact ceiling div). -/
def powScaleHiAux (S a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => S
  | fuel + 1, n =>
      if n = 0 then S
      else
        let h := powScaleHiAux S a fuel (n / 2)
        let sq := (h * h + S - 1) / S
        if n % 2 = 0 then sq else (a * sq + S - 1) / S

/-- Fast pure-`ℕ` binary-squaring upper bound for `(a / S) ^ n` (exact up to `n < 2^16`). -/
def powScaleHi (S a n : ℕ) : ℕ := powScaleHiAux S a 16 n

private theorem powScaleLoAux_sound {S a : ℕ} (hS : 0 < S) :
    ∀ (fuel n : ℕ), ((powScaleLoAux S a fuel n : ℝ) / (S : ℝ)) ≤ ((a : ℝ) / (S : ℝ)) ^ n := by
  intro fuel
  have hSp : (0 : ℝ) < (S : ℝ) := by positivity
  induction fuel with
  | zero =>
    intro n; simp only [powScaleLoAux, Nat.cast_zero, zero_div]; positivity
  | succ f ih =>
    intro n
    simp only [powScaleLoAux]
    split_ifs with hn0 heven
    · subst hn0; simp only [pow_zero]; exact le_of_eq (div_self (ne_of_gt hSp))
    · set h : ℕ := powScaleLoAux S a f (n / 2)
      have ihh := ih (n / 2)
      have hdiv : (((h * h) / S : ℕ) : ℝ) ≤ ((h : ℝ) * (h : ℝ)) / (S : ℝ) := by
        exact_mod_cast Nat.cast_div_le (m := h * h) (n := S) (α := ℝ)
      have hstep : (((h * h) / S : ℕ) : ℝ) / (S : ℝ) ≤ ((h : ℝ) / (S : ℝ)) * ((h : ℝ) / (S : ℝ)) := by
        calc (((h * h) / S : ℕ) : ℝ) / (S : ℝ)
            ≤ (((h : ℝ) * (h : ℝ)) / (S : ℝ)) / (S : ℝ) := div_le_div_of_nonneg_right hdiv (le_of_lt hSp)
          _ = ((h : ℝ) / (S : ℝ)) * ((h : ℝ) / (S : ℝ)) := by field_simp [ne_of_gt hSp]
      have hmul := mul_le_mul ihh ihh (by positivity) (by positivity)
      have hn_eq : n = n / 2 + n / 2 := by omega
      rw [hn_eq, pow_add]
      exact le_trans hstep hmul
    · set h : ℕ := powScaleLoAux S a f (n / 2)
      set sq : ℕ := (h * h) / S
      have ihh := ih (n / 2)
      have hdiv1 : ((sq : ℝ) / (S : ℝ)) ≤ ((h : ℝ) / (S : ℝ)) * ((h : ℝ) / (S : ℝ)) := by
        have hdiv : ((sq : ℝ)) ≤ ((h : ℝ) * (h : ℝ)) / (S : ℝ) := by
          exact_mod_cast Nat.cast_div_le (m := h * h) (n := S) (α := ℝ)
        calc (sq : ℝ) / (S : ℝ) ≤ (((h : ℝ) * (h : ℝ)) / (S : ℝ)) / (S : ℝ) := div_le_div_of_nonneg_right hdiv (le_of_lt hSp)
          _ = ((h : ℝ) / (S : ℝ)) * ((h : ℝ) / (S : ℝ)) := by field_simp [ne_of_gt hSp]
      have hsq_le : (sq : ℝ) / (S : ℝ) ≤ ((a : ℝ) / (S : ℝ)) ^ (n / 2 + n / 2) := by
        rw [pow_add]; exact le_trans hdiv1 (mul_le_mul ihh ihh (by positivity) (by positivity))
      have hdiv2 : (((a * sq) / S : ℕ) : ℝ) / (S : ℝ) ≤ ((a : ℝ) / (S : ℝ)) * ((sq : ℝ) / (S : ℝ)) := by
        have hdiv : (((a * sq) / S : ℕ) : ℝ) ≤ ((a : ℝ) * (sq : ℝ)) / (S : ℝ) := by
          exact_mod_cast Nat.cast_div_le (m := a * sq) (n := S) (α := ℝ)
        calc (((a * sq) / S : ℕ) : ℝ) / (S : ℝ)
            ≤ (((a : ℝ) * (sq : ℝ)) / (S : ℝ)) / (S : ℝ) := div_le_div_of_nonneg_right hdiv (le_of_lt hSp)
          _ = ((a : ℝ) / (S : ℝ)) * ((sq : ℝ) / (S : ℝ)) := by field_simp [ne_of_gt hSp]
      have hn_eq : n = (n / 2 + n / 2) + 1 := by omega
      rw [hn_eq, pow_succ']
      exact le_trans hdiv2 (mul_le_mul_of_nonneg_left hsq_le (by positivity))

private theorem powScaleLo_sound {S a : ℕ} (hS : 0 < S) (n : ℕ) :
    ((powScaleLo S a n : ℝ) / (S : ℝ)) ≤ ((a : ℝ) / (S : ℝ)) ^ n :=
  powScaleLoAux_sound hS 16 n

private theorem nat_le_ceil_div_mul {x S : ℕ} (hS : 0 < S) :
    x ≤ ((x + S - 1) / S) * S := by
  have h1 := Nat.div_add_mod (x + S - 1) S
  have h2 : (x + S - 1) % S ≤ S - 1 := Nat.le_sub_one_of_lt (Nat.mod_lt _ hS)
  rw [mul_comm]
  omega

private theorem powScaleHiAux_sound {S a : ℕ} (hS : 0 < S) (haS : a ≤ S) :
    ∀ (fuel n : ℕ), ((a : ℝ) / (S : ℝ)) ^ n ≤ ((powScaleHiAux S a fuel n : ℝ) / (S : ℝ)) := by
  intro fuel
  have hSp : (0 : ℝ) < (S : ℝ) := by positivity
  have haS_R : (a : ℝ) / (S : ℝ) ≤ 1 := (div_le_one hSp).mpr (by exact_mod_cast haS)
  induction fuel with
  | zero =>
    intro n
    simp only [powScaleHiAux, div_self (ne_of_gt hSp)]
    exact pow_le_one₀ (by positivity) haS_R
  | succ f ih =>
    intro n
    simp only [powScaleHiAux]
    split_ifs with hn0 heven
    · subst hn0; simp only [pow_zero]; exact le_of_eq (div_self (ne_of_gt hSp)).symm
    · set h : ℕ := powScaleHiAux S a f (n / 2)
      have ihh := ih (n / 2)
      have hceil : (h : ℝ) * (h : ℝ) ≤ (((h * h + S - 1) / S : ℕ) : ℝ) * (S : ℝ) := by
        exact_mod_cast nat_le_ceil_div_mul (x := h * h) hS
      have hstep : ((h : ℝ) / (S : ℝ)) * ((h : ℝ) / (S : ℝ)) ≤ (((h * h + S - 1) / S : ℕ) : ℝ) / (S : ℝ) := by
        rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hSp hSp) hSp]; nlinarith
      have hmul := mul_le_mul ihh ihh (by positivity) (by positivity)
      have hn_eq : n = n / 2 + n / 2 := by omega
      rw [hn_eq, pow_add]
      exact le_trans hmul hstep
    · set h : ℕ := powScaleHiAux S a f (n / 2)
      set sq : ℕ := (h * h + S - 1) / S
      have ihh := ih (n / 2)
      have hstep1 : ((a : ℝ) / (S : ℝ)) ^ (n / 2 + n / 2) ≤ (sq : ℝ) / (S : ℝ) := by
        have hceil : (h : ℝ) * (h : ℝ) ≤ (sq : ℝ) * (S : ℝ) := by
          exact_mod_cast nat_le_ceil_div_mul (x := h * h) hS
        have hle : ((h : ℝ) / (S : ℝ)) * ((h : ℝ) / (S : ℝ)) ≤ (sq : ℝ) / (S : ℝ) := by
          rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hSp hSp) hSp]; nlinarith
        rw [pow_add]; exact le_trans (mul_le_mul ihh ihh (by positivity) (by positivity)) hle
      have hstep2 : ((a : ℝ) / (S : ℝ)) * ((sq : ℝ) / (S : ℝ)) ≤ (((a * sq + S - 1) / S : ℕ) : ℝ) / (S : ℝ) := by
        have hceil : (a : ℝ) * (sq : ℝ) ≤ (((a * sq + S - 1) / S : ℕ) : ℝ) * (S : ℝ) := by
          exact_mod_cast nat_le_ceil_div_mul (x := a * sq) hS
        rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hSp hSp) hSp]; nlinarith
      have hn_eq : n = (n / 2 + n / 2) + 1 := by omega
      rw [hn_eq, pow_succ']
      exact le_trans (mul_le_mul_of_nonneg_left hstep1 (by positivity)) hstep2

private theorem powScaleHi_sound {S a : ℕ} (hS : 0 < S) (haS : a ≤ S) (n : ℕ) :
    ((a : ℝ) / (S : ℝ)) ^ n ≤ ((powScaleHi S a n : ℝ) / (S : ℝ)) :=
  powScaleHiAux_sound hS haS 16 n

private theorem exp_neg_inv16_bracket :
    (939410 : ℝ) / 1000000 ≤ Real.exp (-(1 / 16 : ℝ)) ∧
    Real.exp (-(1 / 16 : ℝ)) ≤ (939420 : ℝ) / 1000000 := by
  have hb := Real.exp_bound (x := -(1 / 16 : ℝ)) (n := 4) (by norm_num) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
    Nat.factorial] at hb
  norm_num at hb
  rw [abs_le] at hb
  constructor <;> linarith

private theorem exp_neg_inv64_bracket :
    (984495 : ℝ) / 1000000 ≤ Real.exp (-(1 / 64 : ℝ)) ∧
    Real.exp (-(1 / 64 : ℝ)) ≤ (984498 : ℝ) / 1000000 := by
  have hb := Real.exp_bound (x := -(1 / 64 : ℝ)) (n := 4) (by norm_num) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
    Nat.factorial] at hb
  norm_num at hb
  rw [abs_le] at hb
  constructor <;> linarith

/-- Helper: express `exp (-q)` as `exp (-1 / D) ^ e` whenever `q = (e : ℚ) / D`. -/
private theorem exp_neg_nat_div_eq_pow {D e : ℕ} :
    Real.exp (-((e : ℝ) / (D : ℝ))) = (Real.exp (-(1 / (D : ℝ)))) ^ e := by
  rw [← Real.exp_nat_mul]
  congr 1; ring

/-- **Theorem 5.3(1) — Unconditional Minimal 9-State Rational Refutation of `(H2)` on `Odom+`**:
at `λ = 2`, `n = 2 → 3` (`3^2 = 9` states!), `t = 4`, the `D3` `(H2)` inequality fails strictly
with margin `> 5%` (`R₂ = 1.057071 > 105 / 100 > 1`)! -/
theorem odomPlus_refutes_H2_at_n2 :
    (105 / 100 : ℝ) * (odomLaplaceRes true 0 2 1 * odomLaplace true 2 6) <
      odomLaplaceRes true 2 3 4 := by
  set S : ℕ := 1000000
  have ⟨hz_lo, hz_hi⟩ := exp_neg_inv16_bracket
  let lhsExp : ℕ → ℕ := fun q => odomTwoIterNatVal true 3 (3 * q + 2)
  let r1Exp : ℕ → ℕ := fun q => odomTwoIterNatVal true 2 (3 * q)
  let r2Exp : ℕ → ℕ := fun q => 6 * odomTwoIterNatVal true 2 q
  -- Lower bound LHS and upper bound RHS using pure-`ℕ` binary squaring `powScaleLo/Hi`.
  have hLHS_ge :
      (1 / (9 : ℝ)) * (∑ q : Fin 9, (powScaleLo S 939410 (lhsExp q.val) : ℝ) / (S : ℝ)) ≤
        odomLaplaceRes true 2 3 4 := by
    simp only [odomLaplaceRes]
    rw [w_sum_fin_mod3_filter 2 (by decide)]
    have h9 : (3 : ℝ) ^ 2 = 9 := by norm_num
    rw [h9]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Finset.sum_le_sum; intro q _
    rw [odomTwoIter_eq_natDiv]
    have heq : -(4 : ℝ) * ((lhsExp q.val : ℝ) / (4 : ℝ) ^ 3) = -((lhsExp q.val : ℝ) / ((16 : ℕ) : ℝ)) := by
      push_cast; ring
    change (powScaleLo S 939410 (lhsExp q.val) : ℝ) / (S : ℝ) ≤
      Real.exp (-(4 : ℝ) * ((lhsExp q.val : ℝ) / (4 : ℝ) ^ 3))
    rw [heq, exp_neg_nat_div_eq_pow]
    have h16 : (1 / ((16 : ℕ) : ℝ)) = 1 / 16 := by norm_num
    rw [h16]
    exact le_trans (powScaleLo_sound (by decide : 0 < S) (lhsExp q.val))
      (pow_le_pow_left₀ (by positivity) hz_lo _)
  have hR1_le :
      odomLaplaceRes true 0 2 1 ≤
        (1 / (3 : ℝ)) * (∑ q : Fin 3, (powScaleHi S 939420 (r1Exp q.val) : ℝ) / (S : ℝ)) := by
    simp only [odomLaplaceRes]
    rw [w_sum_fin_mod3_filter 0 (by decide)]
    simp only [pow_one, add_zero]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Finset.sum_le_sum; intro q _
    rw [odomTwoIter_eq_natDiv]
    have heq : -(1 : ℝ) * ((r1Exp q.val : ℝ) / (4 : ℝ) ^ 2) = -((r1Exp q.val : ℝ) / ((16 : ℕ) : ℝ)) := by
      push_cast; ring
    change Real.exp (-(1 : ℝ) * ((r1Exp q.val : ℝ) / (4 : ℝ) ^ 2)) ≤ _
    rw [heq, exp_neg_nat_div_eq_pow]
    have h16 : (1 / ((16 : ℕ) : ℝ)) = 1 / 16 := by norm_num
    rw [h16]
    exact le_trans (pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) hz_hi _)
      (powScaleHi_sound (by decide : 0 < S) (by decide) (r1Exp q.val))
  have hR2_le :
      odomLaplace true 2 6 ≤
        (1 / (9 : ℝ)) * (∑ q : Fin 9, (powScaleHi S 939420 (r2Exp q.val) : ℝ) / (S : ℝ)) := by
    unfold odomLaplace haarMean
    have h9 : (3 : ℝ) ^ 2 = 9 := by norm_num
    rw [h9]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Finset.sum_le_sum; intro q _
    rw [odomTwoIter_eq_natDiv]
    have heq : -(6 : ℝ) * ((odomTwoIterNatVal true 2 q.val : ℝ) / (4 : ℝ) ^ 2) = -((r2Exp q.val : ℝ) / ((16 : ℕ) : ℝ)) := by
      dsimp only [r2Exp]; push_cast; ring
    rw [heq, exp_neg_nat_div_eq_pow]
    have h16 : (1 / ((16 : ℕ) : ℝ)) = 1 / 16 := by norm_num
    rw [h16]
    exact le_trans (pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) hz_hi _)
      (powScaleHi_sound (by decide : 0 < S) (by decide) (r2Exp q.val))
  -- Reduce to a single exact pure-`ℕ` `sumRange` inequality verified instantaneously by `decide`!
  have hnat_ineq :
      105 * sumRange (fun q => powScaleHi 1000000 939420 (r1Exp q)) 3 *
          sumRange (fun q => powScaleHi 1000000 939420 (r2Exp q)) 9 <
        300 * 1000000 * sumRange (fun q => powScaleLo 1000000 939410 (lhsExp q)) 9 := by
    decide
  set N1 : ℕ := sumRange (fun q => powScaleHi 1000000 939420 (r1Exp q)) 3
  set N2 : ℕ := sumRange (fun q => powScaleHi 1000000 939420 (r2Exp q)) 9
  set N3 : ℕ := sumRange (fun q => powScaleLo 1000000 939410 (lhsExp q)) 9
  have hreal_ineq : (105 : ℝ) * (N1 : ℝ) * (N2 : ℝ) < (300 : ℝ) * (S : ℝ) * (N3 : ℝ) := by
    exact_mod_cast hnat_ineq
  have hR1_nn : 0 ≤ odomLaplaceRes true 0 2 1 := by
    unfold odomLaplaceRes; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => le_of_lt (Real.exp_pos _))
  have hR2_nn : 0 ≤ odomLaplace true 2 6 := by
    unfold odomLaplace haarMean; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => le_of_lt (Real.exp_pos _))
  have hprod_le :
      odomLaplaceRes true 0 2 1 * odomLaplace true 2 6 ≤
        ((1 / (3 : ℝ)) * ((N1 : ℝ) / (S : ℝ))) * ((1 / (9 : ℝ)) * ((N2 : ℝ) / (S : ℝ))) := by
    have hc1 : ∑ q : Fin 3, (powScaleHi S 939420 (r1Exp q.val) : ℝ) / (S : ℝ) = (N1 : ℝ) / (S : ℝ) := by
      rw [← Finset.sum_div]; dsimp only [N1]; rw [sumRange_eq_fin_sum]; push_cast; rfl
    have hc2 : ∑ q : Fin 9, (powScaleHi S 939420 (r2Exp q.val) : ℝ) / (S : ℝ) = (N2 : ℝ) / (S : ℝ) := by
      rw [← Finset.sum_div]; dsimp only [N2]; rw [sumRange_eq_fin_sum]; push_cast; rfl
    rw [hc1] at hR1_le; rw [hc2] at hR2_le
    exact mul_le_mul hR1_le hR2_le hR2_nn (le_trans hR1_nn hR1_le)
  have hLHS_ge' : (1 / (9 : ℝ)) * ((N3 : ℝ) / (S : ℝ)) ≤ odomLaplaceRes true 2 3 4 := by
    have hc3 : ∑ q : Fin 9, (powScaleLo S 939410 (lhsExp q.val) : ℝ) / (S : ℝ) = (N3 : ℝ) / (S : ℝ) := by
      rw [← Finset.sum_div]; dsimp only [N3]; rw [sumRange_eq_fin_sum]; push_cast; rfl
    rwa [hc3] at hLHS_ge
  have hSp : (0 : ℝ) < (S : ℝ) := by positivity
  have hstrict :
      (105 / 100 : ℝ) * (((1 / (3 : ℝ)) * ((N1 : ℝ) / (S : ℝ))) * ((1 / (9 : ℝ)) * ((N2 : ℝ) / (S : ℝ)))) <
        (1 / (9 : ℝ)) * ((N3 : ℝ) / (S : ℝ)) := by
    have hden : (0 : ℝ) < 2700 * (S : ℝ) ^ 2 := by positivity
    rw [show (105 / 100 : ℝ) * (((1 / (3 : ℝ)) * ((N1 : ℝ) / (S : ℝ))) * ((1 / (9 : ℝ)) * ((N2 : ℝ) / (S : ℝ)))) =
        ((105 : ℝ) * (N1 : ℝ) * (N2 : ℝ)) / (2700 * (S : ℝ) ^ 2) by ring,
        show (1 / (9 : ℝ)) * ((N3 : ℝ) / (S : ℝ)) =
        ((300 : ℝ) * (S : ℝ) * (N3 : ℝ)) / (2700 * (S : ℝ) ^ 2) by field_simp [ne_of_gt hSp]; ring]
    exact div_lt_div_of_pos_right hreal_ineq hden
  linarith

/-- **Theorem 5.3(2) — Unconditional Minimal 27-State Rational Refutation of `(H2)` on `Odom-`**:
even though `Odom-` shares the **EXACT SAME `mod 3` cycle** as Collatz (`odomMinus_mod3_cycle_eq_collatz`),
at `λ = 2`, `n = 3 → 4` (`3^3 = 27` states!), `t = 4`, the `D3` `(H2)` inequality fails strictly
with margin `> 10%` (`R₂ = 1.104061 > 110 / 100 > 1`) due to the simultaneous cold-spot collision
at the `3`-adic fixed point `q = 13 = (3^3 - 1)/2` (`-1/2`)! -/
theorem odomMinus_refutes_H2_at_n3 :
    (110 / 100 : ℝ) * (odomLaplaceRes false 1 3 1 * odomLaplace false 3 6) <
      odomLaplaceRes false 2 4 4 := by
  set S : ℕ := 1000000
  have ⟨hz_lo, hz_hi⟩ := exp_neg_inv64_bracket
  let lhsExp : ℕ → ℕ := fun q => odomTwoIterNatVal false 4 (3 * q + 2)
  let r1Exp : ℕ → ℕ := fun q => odomTwoIterNatVal false 3 (3 * q + 1)
  let r2Exp : ℕ → ℕ := fun q => 6 * odomTwoIterNatVal false 3 q
  have hLHS_ge :
      (1 / (27 : ℝ)) * (∑ q : Fin 27, (powScaleLo S 984495 (lhsExp q.val) : ℝ) / (S : ℝ)) ≤
        odomLaplaceRes false 2 4 4 := by
    simp only [odomLaplaceRes]
    rw [w_sum_fin_mod3_filter 2 (by decide)]
    have h27 : (3 : ℝ) ^ 3 = 27 := by norm_num
    rw [h27]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Finset.sum_le_sum; intro q _
    rw [odomTwoIter_eq_natDiv]
    have heq : -(4 : ℝ) * ((lhsExp q.val : ℝ) / (4 : ℝ) ^ 4) = -((lhsExp q.val : ℝ) / ((64 : ℕ) : ℝ)) := by
      push_cast; ring
    change (powScaleLo S 984495 (lhsExp q.val) : ℝ) / (S : ℝ) ≤
      Real.exp (-(4 : ℝ) * ((lhsExp q.val : ℝ) / (4 : ℝ) ^ 4))
    rw [heq, exp_neg_nat_div_eq_pow]
    have h64 : (1 / ((64 : ℕ) : ℝ)) = 1 / 64 := by norm_num
    rw [h64]
    exact le_trans (powScaleLo_sound (by decide : 0 < S) (lhsExp q.val))
      (pow_le_pow_left₀ (by positivity) hz_lo _)
  have hR1_le :
      odomLaplaceRes false 1 3 1 ≤
        (1 / (9 : ℝ)) * (∑ q : Fin 9, (powScaleHi S 984498 (r1Exp q.val) : ℝ) / (S : ℝ)) := by
    simp only [odomLaplaceRes]
    rw [w_sum_fin_mod3_filter 1 (by decide)]
    have h9 : (3 : ℝ) ^ 2 = 9 := by norm_num
    rw [h9]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Finset.sum_le_sum; intro q _
    rw [odomTwoIter_eq_natDiv]
    have heq : -(1 : ℝ) * ((r1Exp q.val : ℝ) / (4 : ℝ) ^ 3) = -((r1Exp q.val : ℝ) / ((64 : ℕ) : ℝ)) := by
      push_cast; ring
    change Real.exp (-(1 : ℝ) * ((r1Exp q.val : ℝ) / (4 : ℝ) ^ 3)) ≤ _
    rw [heq, exp_neg_nat_div_eq_pow]
    have h64 : (1 / ((64 : ℕ) : ℝ)) = 1 / 64 := by norm_num
    rw [h64]
    exact le_trans (pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) hz_hi _)
      (powScaleHi_sound (by decide : 0 < S) (by decide) (r1Exp q.val))
  have hR2_le :
      odomLaplace false 3 6 ≤
        (1 / (27 : ℝ)) * (∑ q : Fin 27, (powScaleHi S 984498 (r2Exp q.val) : ℝ) / (S : ℝ)) := by
    unfold odomLaplace haarMean
    have h27 : (3 : ℝ) ^ 3 = 27 := by norm_num
    rw [h27]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Finset.sum_le_sum; intro q _
    rw [odomTwoIter_eq_natDiv]
    have heq : -(6 : ℝ) * ((odomTwoIterNatVal false 3 q.val : ℝ) / (4 : ℝ) ^ 3) = -((r2Exp q.val : ℝ) / ((64 : ℕ) : ℝ)) := by
      dsimp only [r2Exp]; push_cast; ring
    rw [heq, exp_neg_nat_div_eq_pow]
    have h64 : (1 / ((64 : ℕ) : ℝ)) = 1 / 64 := by norm_num
    rw [h64]
    exact le_trans (pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) hz_hi _)
      (powScaleHi_sound (by decide : 0 < S) (by decide) (r2Exp q.val))
  have hnat_ineq :
      110 * sumRange (fun q => powScaleHi 1000000 984498 (r1Exp q)) 9 *
          sumRange (fun q => powScaleHi 1000000 984498 (r2Exp q)) 27 <
        900 * 1000000 * sumRange (fun q => powScaleLo 1000000 984495 (lhsExp q)) 27 := by
    decide
  set N1 : ℕ := sumRange (fun q => powScaleHi 1000000 984498 (r1Exp q)) 9
  set N2 : ℕ := sumRange (fun q => powScaleHi 1000000 984498 (r2Exp q)) 27
  set N3 : ℕ := sumRange (fun q => powScaleLo 1000000 984495 (lhsExp q)) 27
  have hreal_ineq : (110 : ℝ) * (N1 : ℝ) * (N2 : ℝ) < (900 : ℝ) * (S : ℝ) * (N3 : ℝ) := by
    exact_mod_cast hnat_ineq
  have hR1_nn : 0 ≤ odomLaplaceRes false 1 3 1 := by
    unfold odomLaplaceRes; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => le_of_lt (Real.exp_pos _))
  have hR2_nn : 0 ≤ odomLaplace false 3 6 := by
    unfold odomLaplace haarMean; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => le_of_lt (Real.exp_pos _))
  have hprod_le :
      odomLaplaceRes false 1 3 1 * odomLaplace false 3 6 ≤
        ((1 / (9 : ℝ)) * ((N1 : ℝ) / (S : ℝ))) * ((1 / (27 : ℝ)) * ((N2 : ℝ) / (S : ℝ))) := by
    have hc1 : ∑ q : Fin 9, (powScaleHi S 984498 (r1Exp q.val) : ℝ) / (S : ℝ) = (N1 : ℝ) / (S : ℝ) := by
      rw [← Finset.sum_div]; dsimp only [N1]; rw [sumRange_eq_fin_sum]; push_cast; rfl
    have hc2 : ∑ q : Fin 27, (powScaleHi S 984498 (r2Exp q.val) : ℝ) / (S : ℝ) = (N2 : ℝ) / (S : ℝ) := by
      rw [← Finset.sum_div]; dsimp only [N2]; rw [sumRange_eq_fin_sum]; push_cast; rfl
    rw [hc1] at hR1_le; rw [hc2] at hR2_le
    exact mul_le_mul hR1_le hR2_le hR2_nn (le_trans hR1_nn hR1_le)
  have hLHS_ge' : (1 / (27 : ℝ)) * ((N3 : ℝ) / (S : ℝ)) ≤ odomLaplaceRes false 2 4 4 := by
    have hc3 : ∑ q : Fin 27, (powScaleLo S 984495 (lhsExp q.val) : ℝ) / (S : ℝ) = (N3 : ℝ) / (S : ℝ) := by
      rw [← Finset.sum_div]; dsimp only [N3]; rw [sumRange_eq_fin_sum]; push_cast; rfl
    rwa [hc3] at hLHS_ge
  have hSp : (0 : ℝ) < (S : ℝ) := by positivity
  have hstrict :
      (110 / 100 : ℝ) * (((1 / (9 : ℝ)) * ((N1 : ℝ) / (S : ℝ))) * ((1 / (27 : ℝ)) * ((N2 : ℝ) / (S : ℝ)))) <
        (1 / (27 : ℝ)) * ((N3 : ℝ) / (S : ℝ)) := by
    have hden : (0 : ℝ) < 24300 * (S : ℝ) ^ 2 := by positivity
    rw [show (110 / 100 : ℝ) * (((1 / (9 : ℝ)) * ((N1 : ℝ) / (S : ℝ))) * ((1 / (27 : ℝ)) * ((N2 : ℝ) / (S : ℝ)))) =
        ((110 : ℝ) * (N1 : ℝ) * (N2 : ℝ)) / (24300 * (S : ℝ) ^ 2) by ring,
        show (1 / (27 : ℝ)) * ((N3 : ℝ) / (S : ℝ)) =
        ((900 : ℝ) * (S : ℝ) * (N3 : ℝ)) / (24300 * (S : ℝ) ^ 2) by field_simp [ne_of_gt hSp]; ring]
    exact div_lt_div_of_pos_right hreal_ineq hden
  linarith

end OdometerH2Refutations

/-!
## 4. Exact Scalar `L²` Identity, `b₂(λ) < 1`, Real-Space Top-Shell Decay, Renewal Projection, & Finite-`m` Cone Barrier
-/

/-- Normalized transfer operator `L_λ = (1 / klHaarFactor lam) * klLinearStep lam`. -/
noncomputable def klNormStep (lam : ℝ) {n : ℕ} (f : Fin (3 ^ n) → ℝ) (i : Fin (3 ^ (n + 1))) : ℝ :=
  klLinearStep lam f i / klHaarFactor lam

/-- Diagonal `L²` contraction multiplier `b₂(λ) = u₄² + (u₁² + u₃²)/3`. -/
noncomputable def klDiagL2Factor (lam : ℝ) : ℝ :=
  (lam ^ (-2 : ℝ) / klHaarFactor lam) ^ 2 +
    ((lam ^ (klAlpha - 2) / klHaarFactor lam) ^ 2 + (lam ^ (klAlpha - 1) / klHaarFactor lam) ^ 2) / 3

/-- Exact `mod 3^m` conditional-expectation projection `P_m : (Fin (3^n) → ℝ) → (Fin (3^m) → ℝ)`. -/
noncomputable def projMod3 {m n : ℕ} (_hmn : m ≤ n) (f : Fin (3 ^ n) → ℝ) (r : Fin (3 ^ m)) : ℝ :=
  (1 / (3 : ℝ) ^ (n - m)) *
    ∑ s : Fin (3 ^ (n - m)), f ⟨r.val + s.val * 3 ^ m, by
      have hnat : 3 ^ (n - m) * 3 ^ m = 3 ^ n := by rw [← pow_add]; congr 1; omega
      have hs : s.val + 1 ≤ 3 ^ (n - m) := s.isLt
      have hmul : (s.val + 1) * 3 ^ m ≤ 3 ^ n := by
        calc (s.val + 1) * 3 ^ m ≤ 3 ^ (n - m) * 3 ^ m := Nat.mul_le_mul_right _ hs
          _ = 3 ^ n := hnat
      have := r.isLt; nlinarith⟩

/-- Exact real-space top-shell `3`-adic Fourier energy `E_top(f) = E[f²] - E[(P_n f)²]`
(zero complex numbers!). -/
noncomputable def topShellEnergy {n : ℕ} (f : Fin (3 ^ (n + 1)) → ℝ) : ℝ :=
  haarMean (fun i => (f i) ^ 2) - haarMean (fun r : Fin (3 ^ n) => (projMod3 (Nat.le_succ n) f r) ^ 2)

/-- Pure `U₀` (shift) component of `L_λ`. -/
def klNormU0 {n : ℕ} (f : Fin (3 ^ n) → ℝ) (i : Fin (3 ^ (n + 1))) : ℝ :=
  f ⟨(4 * i.val + 2) % 3 ^ n, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩

/-- Pure `B_λ` (branch) component of `L_λ`. -/
noncomputable def klNormBranch (lam : ℝ) {n : ℕ} (f : Fin (3 ^ n) → ℝ) (i : Fin (3 ^ (n + 1))) : ℝ :=
  (if i.val % 3 = 0 then
    (lam ^ (klAlpha - 2) / klHaarFactor lam) * f ⟨(4 * (i.val / 3)) % 3 ^ n, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
  else 0) +
  (if i.val % 3 = 2 then
    (lam ^ (klAlpha - 1) / klHaarFactor lam) * f ⟨(2 * (i.val / 3) + 1) % 3 ^ n, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
  else 0)

/-- Apply a renewal word `w : List Bool` (`false = U₀`, `true = B_λ`, head applied last) to `f`. -/
noncomputable def klNormWord (lam : ℝ) : (w : List Bool) → {n : ℕ} → (Fin (3 ^ n) → ℝ) → (Fin (3 ^ (n + w.length)) → ℝ)
  | [], _, f => f
  | false :: ws, n, f =>
      fun i => klNormU0 (klNormWord lam ws f) ⟨i.val, by
        have := i.isLt; simp only [List.length_cons] at this; rwa [Nat.add_assoc]⟩
  | true :: ws, n, f =>
      fun i => klNormBranch lam (klNormWord lam ws f) ⟨i.val, by
        have := i.isLt; simp only [List.length_cons] at this; rwa [Nat.add_assoc]⟩

section L2TopShellRenewalAndConeBarrier

theorem klNormIter_succ {lam : ℝ} (hlam : 0 < lam) (n : ℕ) (i : Fin (3 ^ (n + 1))) :
    klNormIter lam (n + 1) i = klNormStep lam (klNormIter lam n) i := by
  change klLinearStep lam (klIter lam n) i / (klHaarFactor lam) ^ (n + 1) =
    klLinearStep lam (fun j => klIter lam n j / (klHaarFactor lam) ^ n) i / klHaarFactor lam
  unfold klLinearStep
  have hg : klHaarFactor lam ≠ 0 := ne_of_gt (klHaarFactor_pos hlam)
  have hgn : (klHaarFactor lam) ^ n ≠ 0 := pow_ne_zero n hg
  rw [pow_succ' (klHaarFactor lam) n]
  split_ifs
  · field_simp [hg, hgn]
  · field_simp [hg, hgn]; ring
  · field_simp [hg, hgn]; ring
  · field_simp [hg, hgn]; ring

/-- **Theorem 5.4(1) — Exact Scalar `L²` Identity for `L_λ`**:
for EVERY `lam > 0`, `n ≥ 0`, and `f : Fin (3^n) → ℝ`:
`E[(L_λ f)²] = b₂(λ) E[f²] + (2 u₄ u₁ / 3) E_j[f(3j+2) f(j)] + (2 u₄ u₃ / 3) E_k[f(6k+4) f(k)]`! -/
theorem klNormStep_L2_exact_identity {lam : ℝ} (hlam : 0 < lam) (n : ℕ) (f : Fin (3 ^ n) → ℝ) :
    let u4 := lam ^ (-2 : ℝ) / klHaarFactor lam
    let u1 := lam ^ (klAlpha - 2) / klHaarFactor lam
    let u3 := lam ^ (klAlpha - 1) / klHaarFactor lam
    haarMean (fun i => (klNormStep lam f i) ^ 2) =
      klDiagL2Factor lam * haarMean (fun j => (f j) ^ 2) +
      (2 * u4 * u1 / 3) * haarMean (fun j =>
        f ⟨(3 * j.val + 2) % 3 ^ n, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ * f j) +
      (2 * u4 * u3 / 3) * haarMean (fun k =>
        f ⟨(6 * k.val + 4) % 3 ^ n, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ * f k) := by
  intro u4 u1 u3
  have hg : klHaarFactor lam ≠ 0 := ne_of_gt (klHaarFactor_pos hlam)
  -- Express `klNormStep` cleanly in terms of `u4, u1, u3` on the 3 residue classes.
  have hD1 : ∀ q : Fin (3 ^ n),
      klNormStep lam f ⟨3 * q.val, by have := q.isLt; have := pow_succ' 3 n; omega⟩ =
        u4 * f ⟨(12 * q.val + 2) % 3 ^ n, Nat.mod_lt _ (w3pow_pos n)⟩ +
        u1 * f ⟨(4 * q.val) % 3 ^ n, Nat.mod_lt _ (w3pow_pos n)⟩ := by
    intro q
    unfold klNormStep klLinearStep
    have h0 : (3 * q.val) % 3 = 0 := by omega
    have hdiv : (3 * q.val) / 3 = q.val := Nat.mul_div_right q.val (by decide)
    simp only [h0, hdiv, ↓reduceIte, show (0 : ℕ) ≠ 2 by decide, add_zero]
    have h12 : (⟨(4 * (3 * q.val) + 2) % 3 ^ n, Nat.mod_lt _ (w3pow_pos n)⟩ : Fin (3 ^ n)) =
        ⟨(12 * q.val + 2) % 3 ^ n, Nat.mod_lt _ (w3pow_pos n)⟩ := Fin.ext (congrArg (· % 3 ^ n) (by ring))
    rw [h12]; dsimp only [u4, u1]; ring
  have hD2 : ∀ q : Fin (3 ^ n),
      klNormStep lam f ⟨3 * q.val + 1, by have := q.isLt; have := pow_succ' 3 n; omega⟩ =
        u4 * f ⟨(12 * q.val + 6) % 3 ^ n, Nat.mod_lt _ (w3pow_pos n)⟩ := by
    intro q
    unfold klNormStep klLinearStep
    have h1 : (3 * q.val + 1) % 3 = 1 := by omega
    simp only [h1, show (1 : ℕ) ≠ 0 by decide, show (1 : ℕ) ≠ 2 by decide, ↓reduceIte, add_zero]
    have h12 : (⟨(4 * (3 * q.val + 1) + 2) % 3 ^ n, Nat.mod_lt _ (w3pow_pos n)⟩ : Fin (3 ^ n)) =
        ⟨(12 * q.val + 6) % 3 ^ n, Nat.mod_lt _ (w3pow_pos n)⟩ := Fin.ext (congrArg (· % 3 ^ n) (by ring))
    rw [h12]; dsimp only [u4]; ring
  have hD3 : ∀ q : Fin (3 ^ n),
      klNormStep lam f ⟨3 * q.val + 2, by have := q.isLt; have := pow_succ' 3 n; omega⟩ =
        u4 * f ⟨(12 * q.val + 10) % 3 ^ n, Nat.mod_lt _ (w3pow_pos n)⟩ +
        u3 * f ⟨(2 * q.val + 1) % 3 ^ n, Nat.mod_lt _ (w3pow_pos n)⟩ := by
    intro q
    unfold klNormStep klLinearStep
    have h2 : (3 * q.val + 2) % 3 = 2 := by omega
    have hdiv : (3 * q.val + 2) / 3 = q.val := by omega
    simp only [h2, hdiv, show (2 : ℕ) ≠ 0 by decide, ↓reduceIte, add_zero]
    have h12 : (⟨(4 * (3 * q.val + 2) + 2) % 3 ^ n, Nat.mod_lt _ (w3pow_pos n)⟩ : Fin (3 ^ n)) =
        ⟨(12 * q.val + 10) % 3 ^ n, Nat.mod_lt _ (w3pow_pos n)⟩ := Fin.ext (congrArg (· % 3 ^ n) (by ring))
    rw [h12]; dsimp only [u4, u3]; ring
  -- Re-index the 3 `u4^2` sums into `∑ i : Fin (3^(n+1)), f((4*i+2)%3^n)^2 = 3 * ∑ j, f(j)^2`!
  have hsum_u4 :
      (∑ q : Fin (3 ^ n), (f ⟨(12 * q.val + 2) % 3 ^ n, Nat.mod_lt _ (w3pow_pos n)⟩) ^ 2) +
      (∑ q : Fin (3 ^ n), (f ⟨(12 * q.val + 6) % 3 ^ n, Nat.mod_lt _ (w3pow_pos n)⟩) ^ 2) +
      (∑ q : Fin (3 ^ n), (f ⟨(12 * q.val + 10) % 3 ^ n, Nat.mod_lt _ (w3pow_pos n)⟩) ^ 2) =
      3 * ∑ j : Fin (3 ^ n), (f j) ^ 2 := by
    have hcomb :
        ∑ i : Fin (3 ^ (n + 1)), (f ⟨(4 * i.val + 2) % 3 ^ n, Nat.mod_lt _ (w3pow_pos n)⟩) ^ 2 =
        (∑ q : Fin (3 ^ n), (f ⟨(12 * q.val + 2) % 3 ^ n, Nat.mod_lt _ (w3pow_pos n)⟩) ^ 2) +
        (∑ q : Fin (3 ^ n), (f ⟨(12 * q.val + 6) % 3 ^ n, Nat.mod_lt _ (w3pow_pos n)⟩) ^ 2) +
        (∑ q : Fin (3 ^ n), (f ⟨(12 * q.val + 10) % 3 ^ n, Nat.mod_lt _ (w3pow_pos n)⟩) ^ 2) := by
      rw [w_sum_fin_mod3_split]
      congr 1
      · congr 1
        · apply Finset.sum_congr rfl; intro q _; congr 2; exact Fin.ext (congrArg (· % 3 ^ n) (by ring))
        · apply Finset.sum_congr rfl; intro q _; congr 2; exact Fin.ext (congrArg (· % 3 ^ n) (by ring))
      · apply Finset.sum_congr rfl; intro q _; congr 2; exact Fin.ext (congrArg (· % 3 ^ n) (by ring))
    rw [← hcomb]
    let g4 : Fin (3 ^ n) → ℝ := fun r => (f ⟨(4 * r.val + 2) % 3 ^ n, Nat.mod_lt _ (w3pow_pos n)⟩) ^ 2
    have hmod_step :
        ∑ i : Fin (3 ^ (n + 1)), (f ⟨(4 * i.val + 2) % 3 ^ n, Nat.mod_lt _ (w3pow_pos n)⟩) ^ 2 =
        ∑ i : Fin (3 ^ (n + 1)), g4 ⟨i.val % 3 ^ n, Nat.mod_lt _ (w3pow_pos n)⟩ := by
      apply Finset.sum_congr rfl; intro i _
      dsimp only [g4]; congr 2; apply Fin.ext; dsimp only
      rw [Nat.add_mod, Nat.mul_mod, Nat.add_mod (4 * (i.val % 3 ^ n)), Nat.mul_mod 4, Nat.mod_mod]
    rw [hmod_step, w_sum_fin_mod_three_pow_succ]
    congr 1
    exact w_sum_fin_affine_bijective 4 2 ((by decide : Nat.Coprime 4 3).pow_right n) (fun j => (f j) ^ 2)
  -- Re-index `u1^2` and `u3^2` sums via affine bijections.
  have hsum_u1 : ∑ q : Fin (3 ^ n), (f ⟨(4 * q.val) % 3 ^ n, Nat.mod_lt _ (w3pow_pos n)⟩) ^ 2 =
      ∑ j : Fin (3 ^ n), (f j) ^ 2 := by
    simpa only [add_zero] using
      w_sum_fin_affine_bijective 4 0 ((by decide : Nat.Coprime 4 3).pow_right n) (fun j => (f j) ^ 2)
  have hsum_u3 : ∑ q : Fin (3 ^ n), (f ⟨(2 * q.val + 1) % 3 ^ n, Nat.mod_lt _ (w3pow_pos n)⟩) ^ 2 =
      ∑ j : Fin (3 ^ n), (f j) ^ 2 :=
    w_sum_fin_affine_bijective 2 1 ((by decide : Nat.Coprime 2 3).pow_right n) (fun j => (f j) ^ 2)
  -- Re-index cross term 1 via `j = 4*q mod 3^n` (`3*j + 2 ≡ 12*q + 2 mod 3^n`).
  have hcross1 :
      ∑ q : Fin (3 ^ n),
        f ⟨(12 * q.val + 2) % 3 ^ n, Nat.mod_lt _ (w3pow_pos n)⟩ *
        f ⟨(4 * q.val) % 3 ^ n, Nat.mod_lt _ (w3pow_pos n)⟩ =
      ∑ j : Fin (3 ^ n),
        f ⟨(3 * j.val + 2) % 3 ^ n, Nat.mod_lt _ (w3pow_pos n)⟩ * f j := by
    let hfn : Fin (3 ^ n) → ℝ := fun j => f ⟨(3 * j.val + 2) % 3 ^ n, Nat.mod_lt _ (w3pow_pos n)⟩ * f j
    have hcongr :
        ∑ q : Fin (3 ^ n),
          f ⟨(12 * q.val + 2) % 3 ^ n, Nat.mod_lt _ (w3pow_pos n)⟩ *
          f ⟨(4 * q.val) % 3 ^ n, Nat.mod_lt _ (w3pow_pos n)⟩ =
        ∑ q : Fin (3 ^ n), hfn ⟨(4 * q.val + 0) % 3 ^ n, Nat.mod_lt _ (w3pow_pos n)⟩ := by
      apply Finset.sum_congr rfl; intro q _
      dsimp only [hfn]; simp only [add_zero]
      congr 1; apply congrArg f; apply Fin.ext; dsimp only
      rw [show 12 * q.val = 3 * (4 * q.val) by ring, Nat.add_mod, Nat.mul_mod,
          Nat.add_mod (3 * (4 * q.val % 3 ^ n)), Nat.mul_mod 3, Nat.mod_mod]
    rw [hcongr]
    exact w_sum_fin_affine_bijective 4 0 ((by decide : Nat.Coprime 4 3).pow_right n) hfn
  -- Re-index cross term 2 via `k = (2*q + 1) mod 3^n` (`6*k + 4 ≡ 12*q + 10 mod 3^n`).
  have hcross3 :
      ∑ q : Fin (3 ^ n),
        f ⟨(12 * q.val + 10) % 3 ^ n, Nat.mod_lt _ (w3pow_pos n)⟩ *
        f ⟨(2 * q.val + 1) % 3 ^ n, Nat.mod_lt _ (w3pow_pos n)⟩ =
      ∑ k : Fin (3 ^ n),
        f ⟨(6 * k.val + 4) % 3 ^ n, Nat.mod_lt _ (w3pow_pos n)⟩ * f k := by
    let hfn : Fin (3 ^ n) → ℝ := fun k => f ⟨(6 * k.val + 4) % 3 ^ n, Nat.mod_lt _ (w3pow_pos n)⟩ * f k
    have hcongr :
        ∑ q : Fin (3 ^ n),
          f ⟨(12 * q.val + 10) % 3 ^ n, Nat.mod_lt _ (w3pow_pos n)⟩ *
          f ⟨(2 * q.val + 1) % 3 ^ n, Nat.mod_lt _ (w3pow_pos n)⟩ =
        ∑ q : Fin (3 ^ n), hfn ⟨(2 * q.val + 1) % 3 ^ n, Nat.mod_lt _ (w3pow_pos n)⟩ := by
      apply Finset.sum_congr rfl; intro q _
      dsimp only [hfn]
      congr 1; apply congrArg f; apply Fin.ext; dsimp only
      have h12 : 12 * q.val + 10 = 6 * (2 * q.val + 1) + 4 := by ring
      rw [h12, Nat.add_mod, Nat.mul_mod, Nat.add_mod (6 * ((2 * q.val + 1) % 3 ^ n)),
          Nat.mul_mod 6, Nat.mod_mod]
    rw [hcongr]
    exact w_sum_fin_affine_bijective 2 1 ((by decide : Nat.Coprime 2 3).pow_right n) hfn
  -- Expand total sum via `w_sum_fin_mod3_split` and collect terms!
  unfold haarMean klDiagL2Factor
  rw [w_sum_fin_mod3_split]
  have he1 : ∑ q : Fin (3 ^ n), (klNormStep lam f ⟨3 * q.val, by have := q.isLt; have := pow_succ' 3 n; omega⟩) ^ 2 =
      u4 ^ 2 * (∑ q : Fin (3 ^ n), (f ⟨(12 * q.val + 2) % 3 ^ n, Nat.mod_lt _ (w3pow_pos n)⟩) ^ 2) +
      u1 ^ 2 * (∑ q : Fin (3 ^ n), (f ⟨(4 * q.val) % 3 ^ n, Nat.mod_lt _ (w3pow_pos n)⟩) ^ 2) +
      (2 * u4 * u1) * (∑ q : Fin (3 ^ n),
        f ⟨(12 * q.val + 2) % 3 ^ n, Nat.mod_lt _ (w3pow_pos n)⟩ *
        f ⟨(4 * q.val) % 3 ^ n, Nat.mod_lt _ (w3pow_pos n)⟩) := by
    have ht : ∀ q : Fin (3 ^ n),
        (klNormStep lam f ⟨3 * q.val, by have := q.isLt; have := pow_succ' 3 n; omega⟩) ^ 2 =
        u4 ^ 2 * (f ⟨(12 * q.val + 2) % 3 ^ n, Nat.mod_lt _ (w3pow_pos n)⟩) ^ 2 +
        u1 ^ 2 * (f ⟨(4 * q.val) % 3 ^ n, Nat.mod_lt _ (w3pow_pos n)⟩) ^ 2 +
        (2 * u4 * u1) * (f ⟨(12 * q.val + 2) % 3 ^ n, Nat.mod_lt _ (w3pow_pos n)⟩ *
          f ⟨(4 * q.val) % 3 ^ n, Nat.mod_lt _ (w3pow_pos n)⟩) := fun q => by rw [hD1 q]; ring
    simp_rw [ht, Finset.sum_add_distrib, ← Finset.mul_sum]
  have he2 : ∑ q : Fin (3 ^ n), (klNormStep lam f ⟨3 * q.val + 1, by have := q.isLt; have := pow_succ' 3 n; omega⟩) ^ 2 =
      u4 ^ 2 * (∑ q : Fin (3 ^ n), (f ⟨(12 * q.val + 6) % 3 ^ n, Nat.mod_lt _ (w3pow_pos n)⟩) ^ 2) := by
    simp_rw [hD2, mul_pow, ← Finset.mul_sum]
  have he3 : ∑ q : Fin (3 ^ n), (klNormStep lam f ⟨3 * q.val + 2, by have := q.isLt; have := pow_succ' 3 n; omega⟩) ^ 2 =
      u4 ^ 2 * (∑ q : Fin (3 ^ n), (f ⟨(12 * q.val + 10) % 3 ^ n, Nat.mod_lt _ (w3pow_pos n)⟩) ^ 2) +
      u3 ^ 2 * (∑ q : Fin (3 ^ n), (f ⟨(2 * q.val + 1) % 3 ^ n, Nat.mod_lt _ (w3pow_pos n)⟩) ^ 2) +
      (2 * u4 * u3) * (∑ q : Fin (3 ^ n),
        f ⟨(12 * q.val + 10) % 3 ^ n, Nat.mod_lt _ (w3pow_pos n)⟩ *
        f ⟨(2 * q.val + 1) % 3 ^ n, Nat.mod_lt _ (w3pow_pos n)⟩) := by
    have ht : ∀ q : Fin (3 ^ n),
        (klNormStep lam f ⟨3 * q.val + 2, by have := q.isLt; have := pow_succ' 3 n; omega⟩) ^ 2 =
        u4 ^ 2 * (f ⟨(12 * q.val + 10) % 3 ^ n, Nat.mod_lt _ (w3pow_pos n)⟩) ^ 2 +
        u3 ^ 2 * (f ⟨(2 * q.val + 1) % 3 ^ n, Nat.mod_lt _ (w3pow_pos n)⟩) ^ 2 +
        (2 * u4 * u3) * (f ⟨(12 * q.val + 10) % 3 ^ n, Nat.mod_lt _ (w3pow_pos n)⟩ *
          f ⟨(2 * q.val + 1) % 3 ^ n, Nat.mod_lt _ (w3pow_pos n)⟩) := fun q => by rw [hD3 q]; ring
    simp_rw [ht, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [he1, he2, he3, hsum_u1, hsum_u3, hcross1, hcross3, pow_succ']
  have h3ne : (3 : ℝ) ^ n ≠ 0 := by positivity
  have hcomb :
      u4 ^ 2 * (∑ q : Fin (3 ^ n), (f ⟨(12 * q.val + 2) % 3 ^ n, Nat.mod_lt _ (w3pow_pos n)⟩) ^ 2) +
      u4 ^ 2 * (∑ q : Fin (3 ^ n), (f ⟨(12 * q.val + 6) % 3 ^ n, Nat.mod_lt _ (w3pow_pos n)⟩) ^ 2) +
      u4 ^ 2 * (∑ q : Fin (3 ^ n), (f ⟨(12 * q.val + 10) % 3 ^ n, Nat.mod_lt _ (w3pow_pos n)⟩) ^ 2) =
      3 * u4 ^ 2 * ∑ j : Fin (3 ^ n), (f j) ^ 2 := by
    linarith [congrArg (u4 ^ 2 * ·) hsum_u4]
  have hrearr :
      u4 ^ 2 * (∑ q : Fin (3 ^ n), (f ⟨(12 * q.val + 2) % 3 ^ n, Nat.mod_lt _ (w3pow_pos n)⟩) ^ 2) +
      u1 ^ 2 * (∑ j : Fin (3 ^ n), (f j) ^ 2) +
      2 * u4 * u1 * (∑ j : Fin (3 ^ n), f ⟨(3 * j.val + 2) % 3 ^ n, Nat.mod_lt _ (w3pow_pos n)⟩ * f j) +
      u4 ^ 2 * (∑ q : Fin (3 ^ n), (f ⟨(12 * q.val + 6) % 3 ^ n, Nat.mod_lt _ (w3pow_pos n)⟩) ^ 2) +
      (u4 ^ 2 * (∑ q : Fin (3 ^ n), (f ⟨(12 * q.val + 10) % 3 ^ n, Nat.mod_lt _ (w3pow_pos n)⟩) ^ 2) +
       u3 ^ 2 * (∑ j : Fin (3 ^ n), (f j) ^ 2) +
       2 * u4 * u3 * (∑ k : Fin (3 ^ n), f ⟨(6 * k.val + 4) % 3 ^ n, Nat.mod_lt _ (w3pow_pos n)⟩ * f k)) =
      (3 * u4 ^ 2 + u1 ^ 2 + u3 ^ 2) * (∑ j : Fin (3 ^ n), (f j) ^ 2) +
      2 * u4 * u1 * (∑ j : Fin (3 ^ n), f ⟨(3 * j.val + 2) % 3 ^ n, Nat.mod_lt _ (w3pow_pos n)⟩ * f j) +
      2 * u4 * u3 * (∑ k : Fin (3 ^ n), f ⟨(6 * k.val + 4) % 3 ^ n, Nat.mod_lt _ (w3pow_pos n)⟩ * f k) := by
    linarith [hcomb]
  rw [hrearr]
  dsimp only [u4, u1, u3]
  field_simp [h3ne, hg]
  ring

theorem klDiagL2Factor_two : klDiagL2Factor 2 = 1 := by
  unfold klDiagL2Factor
  rw [klHaarFactor_two, two_rpow_neg_two, two_rpow_klAlpha_sub_two, two_rpow_klAlpha_sub_one]
  norm_num

/-- **Theorem 5.4(2) — 5-Line Proof of Strict Diagonal `L²` Contraction `b₂(λ) < 1` on ALL `(0, 2)`**:
via the exact cubic factorization `2*(1 + λ) - λ*(λ² - λ + 1) = (2 - λ)*(λ² + λ + 1) > 0`! -/
theorem klDiagL2Factor_lt_one {lam : ℝ} (hpos : 0 < lam) (hlt : lam < 2) :
    klDiagL2Factor lam < 1 := by
  have hg_pos : 0 < klHaarFactor lam := klHaarFactor_pos hpos
  have hlne : lam ≠ 0 := ne_of_gt hpos
  have hx_pos : 0 < lam ^ klAlpha := Real.rpow_pos_of_pos hpos _
  -- Step 1: `lam^klAlpha = 3 * (lam / 2)^klAlpha < 3 * (lam / 2)`.
  have hx_lt : lam ^ klAlpha < 3 * lam / 2 := by
    have hhalf_pos : 0 < lam / 2 := by linarith
    have hhalf_lt1 : lam / 2 < 1 := by linarith
    have hmul : lam ^ klAlpha = 3 * (lam / 2) ^ klAlpha := by
      have hlam_eq : lam = 2 * (lam / 2) := by ring
      conv_lhs => rw [hlam_eq]
      rw [Real.mul_rpow (by norm_num) (le_of_lt hhalf_pos), two_rpow_klAlpha]
    have hpow_lt : (lam / 2) ^ klAlpha < (lam / 2) ^ (1 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_gt hhalf_pos hhalf_lt1 klAlpha_gt_one
    rw [Real.rpow_one] at hpow_lt
    linarith
  -- Step 2: Exact cubic factorization `2*(1 + lam) - lam*(lam^2 - lam + 1) = (2 - lam)*(lam^2 + lam + 1) > 0`.
  have hquad_pos : 0 < lam ^ 2 - lam + 1 := by nlinarith
  have hcubic : 2 * lam ^ klAlpha * (lam ^ 2 - lam + 1) < 6 * (1 + lam) := by
    have h1 : 2 * lam ^ klAlpha * (lam ^ 2 - lam + 1) < 3 * lam * (lam ^ 2 - lam + 1) :=
      mul_lt_mul_of_pos_right (by linarith) hquad_pos
    have h2 : 6 * (1 + lam) - 3 * lam * (lam ^ 2 - lam + 1) =
        3 * (2 - lam) * (lam ^ 2 + lam + 1) := by ring
    have h3 : 0 < 3 * (2 - lam) * (lam ^ 2 + lam + 1) := by nlinarith
    linarith
  -- Step 3: Clear `(klHaarFactor lam)^2 * lam^4 > 0`!
  unfold klDiagL2Factor
  have h2 : lam ^ (-2 : ℝ) = (lam ^ 2)⁻¹ := by
    rw [Real.rpow_neg (le_of_lt hpos), Real.rpow_two]
  have h1 : lam ^ (klAlpha - 2) = lam ^ klAlpha / lam ^ 2 := by
    rw [Real.rpow_sub hpos, Real.rpow_two]
  have h3 : lam ^ (klAlpha - 1) = lam ^ klAlpha / lam := by
    rw [Real.rpow_sub hpos, Real.rpow_one]
  have hlhs_lt_rhs :
      (lam ^ (-2 : ℝ)) ^ 2 + ((lam ^ (klAlpha - 2)) ^ 2 + (lam ^ (klAlpha - 1)) ^ 2) / 3 <
        (klHaarFactor lam) ^ 2 := by
    unfold klHaarFactor
    rw [h2, h1, h3]
    have hden : (0 : ℝ) < 9 * lam ^ 4 := by positivity
    have hL : ((lam ^ 2)⁻¹) ^ 2 + ((lam ^ klAlpha / lam ^ 2) ^ 2 + (lam ^ klAlpha / lam) ^ 2) / 3 =
        (9 + 3 * (lam ^ klAlpha) ^ 2 * (1 + lam ^ 2)) / (9 * lam ^ 4) := by
      field_simp [hlne]; ring
    have hR' : ((lam ^ 2)⁻¹ + (lam ^ klAlpha / lam ^ 2 + lam ^ klAlpha / lam) / 3) ^ 2 =
        (9 + 6 * lam ^ klAlpha * (1 + lam) + (lam ^ klAlpha) ^ 2 * (1 + lam) ^ 2) / (9 * lam ^ 4) := by
      field_simp [hlne]; ring
    have hkl : ((lam ^ 2)⁻¹ + 1 / 3 * (lam ^ klAlpha / lam ^ 2) + 1 / 3 * (lam ^ klAlpha / lam)) ^ 2 =
        ((lam ^ 2)⁻¹ + (lam ^ klAlpha / lam ^ 2 + lam ^ klAlpha / lam) / 3) ^ 2 := by ring
    rw [hL, hkl, hR']
    apply div_lt_div_of_pos_right _ hden
    have hdiff :
        (9 + 6 * lam ^ klAlpha * (1 + lam) + (lam ^ klAlpha) ^ 2 * (1 + lam) ^ 2) -
          (9 + 3 * (lam ^ klAlpha) ^ 2 * (1 + lam ^ 2)) =
        lam ^ klAlpha * (6 * (1 + lam) - 2 * lam ^ klAlpha * (lam ^ 2 - lam + 1)) := by ring
    have hpos_diff : 0 < lam ^ klAlpha * (6 * (1 + lam) - 2 * lam ^ klAlpha * (lam ^ 2 - lam + 1)) :=
      mul_pos hx_pos (by linarith)
    linarith
  have hg2_pos : 0 < (klHaarFactor lam) ^ 2 := pow_pos hg_pos 2
  rw [div_pow, div_pow, div_pow,
      show (lam ^ (-2 : ℝ)) ^ 2 / (klHaarFactor lam) ^ 2 +
        ((lam ^ (klAlpha - 2)) ^ 2 / (klHaarFactor lam) ^ 2 +
         (lam ^ (klAlpha - 1)) ^ 2 / (klHaarFactor lam) ^ 2) / 3 =
      ((lam ^ (-2 : ℝ)) ^ 2 + ((lam ^ (klAlpha - 2)) ^ 2 + (lam ^ (klAlpha - 1)) ^ 2) / 3) /
        (klHaarFactor lam) ^ 2 by ring]
  exact (div_lt_one hg2_pos).mpr hlhs_lt_rhs

/-- Exact mod-3 conditional mean of `klNormIter lam n` (equal to `1` at `n = 0`). -/
noncomputable def klResMean (lam : ℝ) (r : ℕ) : ℕ → ℝ
  | 0 => 1
  | n + 1 =>
      (1 / (3 : ℝ) ^ n) *
        ∑ i ∈ Finset.univ.filter (fun i : Fin (3 ^ (n + 1)) => i.val % 3 = r),
          klNormIter lam (n + 1) i

/-- **Proposition 5.4(3) — Exact Closed `mod 3` Mean Recurrence & Uniform Lower Bound `25/192`**. -/
theorem klResMean_recurrence {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    let u4 := lam ^ (-2 : ℝ) / klHaarFactor lam
    let u1 := lam ^ (klAlpha - 2) / klHaarFactor lam
    let u3 := lam ^ (klAlpha - 1) / klHaarFactor lam
    klResMean lam 0 (n + 1) = u4 * klResMean lam 2 n + u1 ∧
    klResMean lam 1 (n + 1) = u4 * klResMean lam 0 n ∧
    klResMean lam 2 (n + 1) = u4 * klResMean lam 1 n + u3 := by
  intro u4 u1 u3
  have hg : klHaarFactor lam ≠ 0 := ne_of_gt (klHaarFactor_pos hlam)
  have hmean_n : (1 / (3 : ℝ) ^ n) * ∑ j : Fin (3 ^ n), klNormIter lam n j = 1 :=
    haarMean_klNormIter hlam n
  have hshift_res : ∀ (r target : ℕ) (hr : r < 3) (ht : target < 3),
      (4 * r + 2) % 3 = target →
      (1 / (3 : ℝ) ^ n) *
        ∑ q : Fin (3 ^ n),
          klNormIter lam n ⟨(4 * (3 * q.val + r) + 2) % 3 ^ n, Nat.mod_lt _ (w3pow_pos n)⟩ =
      klResMean lam target n := by
    intro r target hr ht hmodt
    cases n with
    | zero =>
      simp only [klResMean, pow_zero, div_one, one_mul]
      unfold klNormIter klIter; simp
    | succ m =>
      simp only [klResMean]
      rw [w_sum_fin_mod3_filter target ht]
      have h4mod : ∀ q : Fin (3 ^ (m + 1)),
          (4 * (3 * q.val + r) + 2) % 3 ^ (m + 1) =
            3 * ((4 * q.val + (4 * r + 2) / 3) % 3 ^ m) + target := by
        intro q
        have h1 : 4 * (3 * q.val + r) + 2 = 3 * (4 * q.val + (4 * r + 2) / 3) + target := by omega
        have hdm := (Nat.div_add_mod (4 * q.val + (4 * r + 2) / 3) (3 ^ m)).symm
        have hpow : 3 * 3 ^ m = 3 ^ (m + 1) := (pow_succ' 3 m).symm
        have hrew : 3 * (4 * q.val + (4 * r + 2) / 3) + target =
            3 ^ (m + 1) * ((4 * q.val + (4 * r + 2) / 3) / 3 ^ m) +
              (3 * ((4 * q.val + (4 * r + 2) / 3) % 3 ^ m) + target) := by
          calc 3 * (4 * q.val + (4 * r + 2) / 3) + target
              = 3 * (3 ^ m * ((4 * q.val + (4 * r + 2) / 3) / 3 ^ m) +
                  (4 * q.val + (4 * r + 2) / 3) % 3 ^ m) + target := by rw [← hdm]
            _ = (3 * 3 ^ m) * ((4 * q.val + (4 * r + 2) / 3) / 3 ^ m) +
                  (3 * ((4 * q.val + (4 * r + 2) / 3) % 3 ^ m) + target) := by ring
            _ = _ := by rw [hpow]
        rw [h1, hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt (by have := Nat.mod_lt (4 * q.val + (4 * r + 2) / 3) (w3pow_pos m); omega)]
      let g : Fin (3 ^ m) → ℝ := fun q0 =>
        klNormIter lam (m + 1) ⟨3 * ((4 * q0.val + (4 * r + 2) / 3) % 3 ^ m) + target, by
          have := Nat.mod_lt (4 * q0.val + (4 * r + 2) / 3) (w3pow_pos m); have := pow_succ' 3 m; omega⟩
      have hcongr :
          ∑ q : Fin (3 ^ (m + 1)),
            klNormIter lam (m + 1) ⟨(4 * (3 * q.val + r) + 2) % 3 ^ (m + 1), Nat.mod_lt _ (w3pow_pos _)⟩ =
          ∑ q : Fin (3 ^ (m + 1)), g ⟨q.val % 3 ^ m, Nat.mod_lt _ (w3pow_pos m)⟩ := by
        apply Finset.sum_congr rfl; intro q _
        dsimp only [g]; apply congrArg (klNormIter lam (m + 1)); apply Fin.ext; dsimp only
        rw [h4mod q]
        congr 2
        rw [Nat.add_mod, Nat.mul_mod, Nat.add_mod (4 * (q.val % 3 ^ m)), Nat.mul_mod 4, Nat.mod_mod]
      rw [hcongr, w_sum_fin_mod_three_pow_succ, pow_succ']
      have hbij := w_sum_fin_affine_bijective 4 ((4 * r + 2) / 3)
        ((by decide : Nat.Coprime 4 3).pow_right m)
        (fun q0 : Fin (3 ^ m) => klNormIter lam (m + 1) ⟨3 * q0.val + target, by have := q0.isLt; have := pow_succ' 3 m; omega⟩)
      rw [show (∑ q0 : Fin (3 ^ m), g q0) =
          ∑ q0 : Fin (3 ^ m), klNormIter lam (m + 1) ⟨3 * q0.val + target, by have := q0.isLt; have := pow_succ' 3 m; omega⟩ from hbij]
      have h3m : (3 : ℝ) ^ m ≠ 0 := by positivity
      field_simp [h3m]
  have hR0 : klResMean lam 0 (n + 1) = u4 * klResMean lam 2 n + u1 := by
    change (1 / (3 : ℝ) ^ n) *
        ∑ i ∈ Finset.univ.filter (fun i : Fin (3 ^ (n + 1)) => i.val % 3 = 0),
          klNormIter lam (n + 1) i = _
    rw [w_sum_fin_mod3_filter 0 (by decide)]
    have hcongr :
        ∑ q : Fin (3 ^ n), klNormIter lam (n + 1) ⟨3 * q.val + 0, by have := q.isLt; have := pow_succ' 3 n; omega⟩ =
        u4 * ∑ q : Fin (3 ^ n), klNormIter lam n ⟨(4 * (3 * q.val + 0) + 2) % 3 ^ n, Nat.mod_lt _ (w3pow_pos n)⟩ +
        u1 * ∑ q : Fin (3 ^ n), klNormIter lam n ⟨(4 * q.val + 0) % 3 ^ n, Nat.mod_lt _ (w3pow_pos n)⟩ := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro q _
      rw [klNormIter_succ hlam]
      unfold klNormStep klLinearStep
      have h0 : (3 * q.val) % 3 = 0 := by omega
      have hdiv : (3 * q.val) / 3 = q.val := Nat.mul_div_right q.val (by decide)
      simp only [add_zero, h0, hdiv, ↓reduceIte, show (0 : ℕ) ≠ 2 by decide]
      dsimp only [u4, u1]; ring
    rw [hcongr, mul_add, ← mul_assoc, mul_comm (1 / (3 : ℝ) ^ n) u4, mul_assoc,
        show (1 / (3 : ℝ) ^ n) * (u1 * ∑ q : Fin (3 ^ n), klNormIter lam n ⟨(4 * q.val + 0) % 3 ^ n, Nat.mod_lt _ (w3pow_pos n)⟩) =
          u1 * ((1 / (3 : ℝ) ^ n) * ∑ q : Fin (3 ^ n), klNormIter lam n ⟨(4 * q.val + 0) % 3 ^ n, Nat.mod_lt _ (w3pow_pos n)⟩) by ring,
        hshift_res 0 2 (by decide) (by decide) rfl,
        w_sum_fin_affine_bijective 4 0 ((by decide : Nat.Coprime 4 3).pow_right n) (klNormIter lam n),
        hmean_n, mul_one]
  have hR1 : klResMean lam 1 (n + 1) = u4 * klResMean lam 0 n := by
    change (1 / (3 : ℝ) ^ n) *
        ∑ i ∈ Finset.univ.filter (fun i : Fin (3 ^ (n + 1)) => i.val % 3 = 1),
          klNormIter lam (n + 1) i = _
    rw [w_sum_fin_mod3_filter 1 (by decide)]
    have hcongr :
        ∑ q : Fin (3 ^ n), klNormIter lam (n + 1) ⟨3 * q.val + 1, by have := q.isLt; have := pow_succ' 3 n; omega⟩ =
        u4 * ∑ q : Fin (3 ^ n), klNormIter lam n ⟨(4 * (3 * q.val + 1) + 2) % 3 ^ n, Nat.mod_lt _ (w3pow_pos n)⟩ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro q _
      rw [klNormIter_succ hlam]
      unfold klNormStep klLinearStep
      have h1 : (3 * q.val + 1) % 3 = 1 := by omega
      simp only [h1, show (1 : ℕ) ≠ 0 by decide, show (1 : ℕ) ≠ 2 by decide, ↓reduceIte, add_zero]
      dsimp only [u4]; ring
    rw [hcongr, ← mul_assoc, mul_comm (1 / (3 : ℝ) ^ n) u4, mul_assoc,
        hshift_res 1 0 (by decide) (by decide) rfl]
  have hR2 : klResMean lam 2 (n + 1) = u4 * klResMean lam 1 n + u3 := by
    change (1 / (3 : ℝ) ^ n) *
        ∑ i ∈ Finset.univ.filter (fun i : Fin (3 ^ (n + 1)) => i.val % 3 = 2),
          klNormIter lam (n + 1) i = _
    rw [w_sum_fin_mod3_filter 2 (by decide)]
    have hcongr :
        ∑ q : Fin (3 ^ n), klNormIter lam (n + 1) ⟨3 * q.val + 2, by have := q.isLt; have := pow_succ' 3 n; omega⟩ =
        u4 * ∑ q : Fin (3 ^ n), klNormIter lam n ⟨(4 * (3 * q.val + 2) + 2) % 3 ^ n, Nat.mod_lt _ (w3pow_pos n)⟩ +
        u3 * ∑ q : Fin (3 ^ n), klNormIter lam n ⟨(2 * q.val + 1) % 3 ^ n, Nat.mod_lt _ (w3pow_pos n)⟩ := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro q _
      rw [klNormIter_succ hlam]
      unfold klNormStep klLinearStep
      have h2 : (3 * q.val + 2) % 3 = 2 := by omega
      have hdiv : (3 * q.val + 2) / 3 = q.val := by omega
      simp only [h2, hdiv, show (2 : ℕ) ≠ 0 by decide, ↓reduceIte, add_zero]
      dsimp only [u4, u3]; ring
    rw [hcongr, mul_add, ← mul_assoc, mul_comm (1 / (3 : ℝ) ^ n) u4, mul_assoc,
        show (1 / (3 : ℝ) ^ n) * (u3 * ∑ q : Fin (3 ^ n), klNormIter lam n ⟨(2 * q.val + 1) % 3 ^ n, Nat.mod_lt _ (w3pow_pos n)⟩) =
          u3 * ((1 / (3 : ℝ) ^ n) * ∑ q : Fin (3 ^ n), klNormIter lam n ⟨(2 * q.val + 1) % 3 ^ n, Nat.mod_lt _ (w3pow_pos n)⟩) by ring,
        hshift_res 2 1 (by decide) (by decide) rfl,
        w_sum_fin_affine_bijective 2 1 ((by decide : Nat.Coprime 2 3).pow_right n) (klNormIter lam n),
        hmean_n, mul_one]
  exact ⟨hR0, hR1, hR2⟩

theorem klResMean_ge {lam : ℝ} (hlo : (7 / 4 : ℝ) ≤ lam) (hhi : lam ≤ 2) (n : ℕ) :
    (25 / 192 : ℝ) ≤ klResMean lam 0 n ∧
    (25 / 192 : ℝ) ≤ klResMean lam 1 n ∧
    (25 / 192 : ℝ) ≤ klResMean lam 2 n := by
  have hlam_pos : 0 < lam := by linarith
  obtain ⟨hu4, _, hu1, _, _, _, _, _⟩ := normalized_weight_surplus_ge hlo hhi
  have hu3_pos : 0 < lam ^ (klAlpha - 1) / klHaarFactor lam :=
    div_pos (Real.rpow_pos_of_pos hlam_pos _) (klHaarFactor_pos hlam_pos)
  have hres_nn : ∀ r m, 0 ≤ klResMean lam r m := by
    intro r m; cases m with
    | zero => simp [klResMean]
    | succ m =>
      unfold klResMean
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => le_of_lt (klNormIter_pos hlam_pos _ i))
  cases n with
  | zero => simp only [klResMean]; norm_num
  | succ m =>
    obtain ⟨h0, h1, h2⟩ := klResMean_recurrence hlam_pos m
    have h0_lo : (25 / 36 : ℝ) ≤ klResMean lam 0 (m + 1) := by
      have := hres_nn 2 m; nlinarith
    have h2_lo : (25 / 36 : ℝ) ≤ klResMean lam 2 (m + 1) := by
      have hu3_ge_u1 : lam ^ (klAlpha - 2) / klHaarFactor lam ≤ lam ^ (klAlpha - 1) / klHaarFactor lam := by
        apply div_le_div_of_nonneg_right _ (le_of_lt (klHaarFactor_pos hlam_pos))
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      have := hres_nn 1 m; nlinarith
    have h1_lo : (25 / 192 : ℝ) ≤ klResMean lam 1 (m + 1) := by
      cases m with
      | zero =>
        have h00 : klResMean lam 0 0 = 1 := rfl
        rw [h00, mul_one] at h1
        linarith
      | succ k =>
        obtain ⟨hk0, _, _⟩ := klResMean_recurrence hlam_pos k
        have hnn := hres_nn 2 k
        have hk0_lo : (25 / 36 : ℝ) ≤ klResMean lam 0 (k + 1) := by nlinarith
        nlinarith
    exact ⟨by linarith, h1_lo, by linarith⟩

/-- **Real-Space Pythagorean Identity for `topShellEnergy` (Zero Complex Numbers!)**:
`E[f²] - E[(P_n f)²] = haarMean (fun r => (1/9) * ((a - b)² + (b - c)² + (c - a)²))` over the
three lifts `a = f(r), b = f(r + 3^n), c = f(r + 2*3^n)`! -/
theorem topShellEnergy_eq_fiber_var {n : ℕ} (f : Fin (3 ^ (n + 1)) → ℝ) :
    topShellEnergy f =
      haarMean (fun r : Fin (3 ^ n) =>
        let a := f ⟨r.val, lt_trans r.isLt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self n))⟩
        let b := f ⟨r.val + 3 ^ n, by have := pow_succ' 3 n; omega⟩
        let c := f ⟨r.val + 2 * 3 ^ n, by have := pow_succ' 3 n; omega⟩
        ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 9) := by
  unfold topShellEnergy haarMean
  rw [w_sum_fin_lift3, pow_succ']
  have hproj : ∀ r : Fin (3 ^ n),
      projMod3 (Nat.le_succ n) f r =
        (f ⟨r.val, lt_trans r.isLt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self n))⟩ +
         f ⟨r.val + 3 ^ n, by have := pow_succ' 3 n; omega⟩ +
         f ⟨r.val + 2 * 3 ^ n, by have := pow_succ' 3 n; omega⟩) / 3 := by
    intro r
    unfold projMod3
    have hsub : n + 1 - n = 1 := by omega
    have hsum : ∑ s : Fin (3 ^ (n + 1 - n)),
        f ⟨r.val + s.val * 3 ^ n, by
          have hnat : 3 ^ (n + 1 - n) * 3 ^ n = 3 ^ (n + 1) := by rw [← pow_add]; congr 1; omega
          have hs : s.val + 1 ≤ 3 ^ (n + 1 - n) := s.isLt
          have hmul : (s.val + 1) * 3 ^ n ≤ 3 ^ (n + 1) :=
            le_trans (Nat.mul_le_mul_right _ hs) (le_of_eq hnat)
          have := r.isLt; nlinarith⟩ =
        f ⟨r.val, lt_trans r.isLt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self n))⟩ +
        f ⟨r.val + 3 ^ n, by have := pow_succ' 3 n; omega⟩ +
        f ⟨r.val + 2 * 3 ^ n, by have := pow_succ' 3 n; omega⟩ := by
      have heq : 3 ^ (n + 1 - n) = 3 := by rw [hsub]; decide
      rw [← Equiv.sum_comp (finCongr heq).symm, Fin.sum_univ_three]
      dsimp only [finCongr, Equiv.coe_fn_symm_mk, Fin.val_cast, Fin.val_zero, Fin.val_one, Fin.val_two]
      congr 1; congr 1
      · exact congrArg f (Fin.ext (by dsimp only; omega))
      · exact congrArg f (Fin.ext (by dsimp only; omega))
    rw [hsum, hsub, pow_one]; ring
  simp_rw [hproj]
  have h3ne : (3 : ℝ) ^ n ≠ 0 := by positivity
  rw [show (1 / (3 * (3 : ℝ) ^ n)) *
        ∑ r : Fin (3 ^ n),
          ((f ⟨r.val, lt_trans r.isLt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self n))⟩) ^ 2 +
           (f ⟨r.val + 3 ^ n, by have := pow_succ' 3 n; omega⟩) ^ 2 +
           (f ⟨r.val + 2 * 3 ^ n, by have := pow_succ' 3 n; omega⟩) ^ 2) -
      (1 / (3 : ℝ) ^ n) *
        ∑ r : Fin (3 ^ n),
          ((f ⟨r.val, lt_trans r.isLt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self n))⟩ +
            f ⟨r.val + 3 ^ n, by have := pow_succ' 3 n; omega⟩ +
            f ⟨r.val + 2 * 3 ^ n, by have := pow_succ' 3 n; omega⟩) / 3) ^ 2 =
      (1 / (3 : ℝ) ^ n) *
        ∑ r : Fin (3 ^ n),
          (((f ⟨r.val, lt_trans r.isLt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self n))⟩) ^ 2 +
            (f ⟨r.val + 3 ^ n, by have := pow_succ' 3 n; omega⟩) ^ 2 +
            (f ⟨r.val + 2 * 3 ^ n, by have := pow_succ' 3 n; omega⟩) ^ 2) / 3 -
           ((f ⟨r.val, lt_trans r.isLt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self n))⟩ +
             f ⟨r.val + 3 ^ n, by have := pow_succ' 3 n; omega⟩ +
             f ⟨r.val + 2 * 3 ^ n, by have := pow_succ' 3 n; omega⟩) / 3) ^ 2) by
        rw [Finset.sum_sub_distrib, ← Finset.sum_div, mul_sub]
        congr 1; field_simp [h3ne]]
  congr 1
  apply Finset.sum_congr rfl; intro r _
  ring

private theorem fiberVar3_shift_scale (u c x y z : ℝ) :
    (((c + u * x) - (c + u * y)) ^ 2 + ((c + u * y) - (c + u * z)) ^ 2 + ((c + u * z) - (c + u * x)) ^ 2) / 9 =
      u ^ 2 * (((x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2) / 9) := by ring

private theorem fiberVar3_perm (x y z : ℝ) :
    ((y - z) ^ 2 + (z - x) ^ 2 + (x - y) ^ 2) / 9 = ((x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2) / 9 ∧
    ((z - x) ^ 2 + (x - y) ^ 2 + (y - z) ^ 2) / 9 = ((x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2) / 9 ∧
    ((x - z) ^ 2 + (z - y) ^ 2 + (y - x) ^ 2) / 9 = ((x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2) / 9 ∧
    ((y - x) ^ 2 + (x - z) ^ 2 + (z - y) ^ 2) / 9 = ((x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2) / 9 ∧
    ((z - y) ^ 2 + (y - x) ^ 2 + (x - z) ^ 2) / 9 = ((x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2) / 9 := by
  refine ⟨by ring, by ring, by ring, by ring, by ring⟩

private theorem mod_three_pow_succ_split (n m : ℕ) :
    m % 3 ^ (n + 1) = m % 3 ^ n + ((m / 3 ^ n) % 3) * 3 ^ n := by
  have hpow : 3 * 3 ^ n = 3 ^ (n + 1) := (pow_succ' 3 n).symm
  have hdm := (Nat.div_add_mod m (3 ^ n)).symm
  have hdm3 := (Nat.div_add_mod (m / 3 ^ n) 3).symm
  have hrew : m = 3 ^ (n + 1) * ((m / 3 ^ n) / 3) + (m % 3 ^ n + ((m / 3 ^ n) % 3) * 3 ^ n) := by
    calc m = 3 ^ n * (m / 3 ^ n) + m % 3 ^ n := hdm
      _ = 3 ^ n * (3 * ((m / 3 ^ n) / 3) + (m / 3 ^ n) % 3) + m % 3 ^ n := by rw [← hdm3]
      _ = (3 * 3 ^ n) * ((m / 3 ^ n) / 3) + (m % 3 ^ n + ((m / 3 ^ n) % 3) * 3 ^ n) := by ring
      _ = _ := by rw [hpow]
  have hlt : m % 3 ^ n + ((m / 3 ^ n) % 3) * 3 ^ n < 3 ^ (n + 1) := by
    rw [← hpow]
    exact nat_add_mul_lt (Nat.mod_lt m (w3pow_pos n)) (Nat.mod_lt (m / 3 ^ n) (by decide : 0 < 3))
  conv_lhs => rw [hrew]
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

private theorem add_step_mod_three_pow_succ {n r0 t0 d : ℕ} (hr0 : r0 < 3 ^ n) :
    (r0 + t0 * 3 ^ n + d * 3 ^ n) % 3 ^ (n + 1) = r0 + ((t0 + d) % 3) * 3 ^ n := by
  have hpow : 3 * 3 ^ n = 3 ^ (n + 1) := (pow_succ' 3 n).symm
  have hdm := (Nat.div_add_mod (t0 + d) 3).symm
  have hrew : r0 + t0 * 3 ^ n + d * 3 ^ n =
      3 ^ (n + 1) * ((t0 + d) / 3) + (r0 + ((t0 + d) % 3) * 3 ^ n) := by
    calc r0 + t0 * 3 ^ n + d * 3 ^ n
        = r0 + (t0 + d) * 3 ^ n := by ring
      _ = r0 + (3 * ((t0 + d) / 3) + (t0 + d) % 3) * 3 ^ n := by rw [← hdm]
      _ = (3 * 3 ^ n) * ((t0 + d) / 3) + (r0 + ((t0 + d) % 3) * 3 ^ n) := by ring
      _ = _ := by rw [hpow]
  have hlt : r0 + ((t0 + d) % 3) * 3 ^ n < 3 ^ (n + 1) := by
    rw [← hpow]
    exact nat_add_mul_lt hr0 (Nat.mod_lt (t0 + d) (by decide : 0 < 3))
  rw [hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

/-- **Theorem 5.4(4) — Exact Unconditional Top-Shell Exponential Decay Law (Zero Complex FFT!)**:
for EVERY `lam > 0`, `n ≥ 0`, and `f : Fin (3 ^ (n + 1)) → ℝ`:
`E_top(L_λ f) = ((u₁² + u₃²) / 3) * E_top(f)` IDENTICALLY! -/
theorem topShellEnergy_klNormStep {lam : ℝ} (hlam : 0 < lam) {n : ℕ}
    (f : Fin (3 ^ (n + 1)) → ℝ) :
    let u1 := lam ^ (klAlpha - 2) / klHaarFactor lam
    let u3 := lam ^ (klAlpha - 1) / klHaarFactor lam
    topShellEnergy (klNormStep lam f) = ((u1 ^ 2 + u3 ^ 2) / 3) * topShellEnergy f := by
  intro u1 u3
  rw [topShellEnergy_eq_fiber_var, topShellEnergy_eq_fiber_var]
  have hg_ne : klHaarFactor lam ≠ 0 := ne_of_gt (klHaarFactor_pos hlam)
  let fv : Fin (3 ^ n) → ℝ := fun r =>
    let a := f ⟨r.val, lt_trans r.isLt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self n))⟩
    let b := f ⟨r.val + 3 ^ n, by have := r.isLt; have := pow_succ' 3 n; omega⟩
    let c := f ⟨r.val + 2 * 3 ^ n, by have := r.isLt; have := pow_succ' 3 n; omega⟩
    ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 9
  have hpow : 3 * 3 ^ n = 3 ^ (n + 1) := (pow_succ' 3 n).symm
  have h3dvd : 3 ∣ 3 ^ (n + 1) := by rw [← hpow]; exact dvd_mul_right 3 _
  -- Helper: evaluate `f` on `Fin (3^(n+1))` at `r0 + s * 3^n` (`s ∈ {0, 1, 2}`).
  let fLift : (r0 : Fin (3 ^ n)) → (s : ℕ) → (hs : s < 3) → ℝ := fun r0 s hs =>
    f ⟨r0.val + s * 3 ^ n, by rw [← hpow]; exact nat_add_mul_lt r0.isLt hs⟩
  have hfv_eq : ∀ r0 : Fin (3 ^ n),
      fv r0 = ((fLift r0 0 (by decide) - fLift r0 1 (by decide)) ^ 2 +
               (fLift r0 1 (by decide) - fLift r0 2 (by decide)) ^ 2 +
               (fLift r0 2 (by decide) - fLift r0 0 (by decide)) ^ 2) / 9 := by
    intro r0; dsimp only [fv, fLift]
    have h0 : (⟨r0.val + 0 * 3 ^ n, by rw [← hpow]; exact nat_add_mul_lt r0.isLt (by decide : 0 < 3)⟩ : Fin (3 ^ (n + 1))) =
        ⟨r0.val, lt_trans r0.isLt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self n))⟩ := Fin.ext (by dsimp only; omega)
    have h1 : (⟨r0.val + 1 * 3 ^ n, by rw [← hpow]; exact nat_add_mul_lt r0.isLt (by decide : 1 < 3)⟩ : Fin (3 ^ (n + 1))) =
        ⟨r0.val + 3 ^ n, by have := r0.isLt; omega⟩ := Fin.ext (by dsimp only; omega)
    rw [h0, h1]
  have hD1_fv : ∀ q : Fin (3 ^ n),
      let i0 : ℕ := 3 * q.val
      let a := klNormStep lam f ⟨i0, by have := q.isLt; have := pow_succ' 3 (n + 1); omega⟩
      let b := klNormStep lam f ⟨i0 + 3 ^ (n + 1), by have := q.isLt; have := pow_succ' 3 (n + 1); omega⟩
      let c := klNormStep lam f ⟨i0 + 2 * 3 ^ (n + 1), by have := q.isLt; have := pow_succ' 3 (n + 1); omega⟩
      ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 9 =
        u1 ^ 2 * fv ⟨(4 * q.val) % 3 ^ n, Nat.mod_lt _ (w3pow_pos n)⟩ := by
    intro q
    set r0 : Fin (3 ^ n) := ⟨(4 * q.val) % 3 ^ n, Nat.mod_lt _ (w3pow_pos n)⟩
    set t0 : ℕ := ((4 * q.val) / 3 ^ n) % 3
    have ht0_lt : t0 < 3 := Nat.mod_lt _ (by decide)
    set c0 : ℝ := (lam ^ (-2 : ℝ) / klHaarFactor lam) *
      f ⟨(4 * (3 * q.val) + 2) % 3 ^ (n + 1), Nat.mod_lt _ (w3pow_pos _)⟩
    have heval : ∀ (s : ℕ) (hs : s < 3),
        klNormStep lam f ⟨3 * q.val + s * 3 ^ (n + 1), by rw [pow_succ' 3 (n + 1)]; exact nat_add_mul_lt (by have := q.isLt; rw [← hpow]; omega) hs⟩ =
        c0 + u1 * fLift r0 ((t0 + s) % 3) (Nat.mod_lt _ (by decide)) := by
      intro s hs
      unfold klNormStep klLinearStep
      have hm : (3 * q.val + s * 3 ^ (n + 1)) % 3 = 0 := by
        rw [Nat.add_mod, Nat.mul_mod s, Nat.dvd_iff_mod_eq_zero.mp h3dvd]; omega
      have hd : (3 * q.val + s * 3 ^ (n + 1)) / 3 = q.val + s * 3 ^ n := by
        have h1 : 3 * q.val + s * 3 ^ (n + 1) = 3 * (q.val + s * 3 ^ n) := by rw [← hpow]; ring
        rw [h1, Nat.mul_div_right _ (by decide)]
      have hn : (4 * (3 * q.val + s * 3 ^ (n + 1)) + 2) % 3 ^ (n + 1) = (4 * (3 * q.val) + 2) % 3 ^ (n + 1) := by
        rw [show 4 * (3 * q.val + s * 3 ^ (n + 1)) + 2 = (4 * (3 * q.val) + 2) + (4 * s) * 3 ^ (n + 1) by ring,
            Nat.add_mul_mod_self_right]
      have hidx : (4 * (q.val + s * 3 ^ n)) % 3 ^ (n + 1) = r0.val + ((t0 + s) % 3) * 3 ^ n := by
        have h1 : 4 * (q.val + s * 3 ^ n) = (4 * q.val + s * 3 ^ n) + s * 3 ^ (n + 1) := by rw [← hpow]; ring
        rw [h1, Nat.add_mul_mod_self_right, Nat.add_mod, mod_three_pow_succ_split n (4 * q.val)]
        have hlt_s : s * 3 ^ n < 3 ^ (n + 1) := by rw [← hpow]; exact Nat.mul_lt_mul_of_pos_right hs (w3pow_pos n)
        rw [Nat.mod_eq_of_lt hlt_s]
        exact add_step_mod_three_pow_succ r0.isLt
      have hf1 : (⟨(4 * (3 * q.val + s * 3 ^ (n + 1)) + 2) % 3 ^ (n + 1), Nat.mod_lt _ (w3pow_pos _)⟩ : Fin (3 ^ (n + 1))) =
          ⟨(4 * (3 * q.val) + 2) % 3 ^ (n + 1), Nat.mod_lt _ (w3pow_pos _)⟩ := Fin.ext hn
      have hf2 : (⟨(4 * ((3 * q.val + s * 3 ^ (n + 1)) / 3)) % 3 ^ (n + 1), Nat.mod_lt _ (w3pow_pos _)⟩ : Fin (3 ^ (n + 1))) =
          ⟨r0.val + ((t0 + s) % 3) * 3 ^ n, by rw [← hpow]; exact nat_add_mul_lt r0.isLt (Nat.mod_lt (t0 + s) (by decide : 0 < 3))⟩ :=
        Fin.ext (by rw [hd]; exact hidx)
      simp only [hm, ↓reduceIte, show (0 : ℕ) ≠ 2 by decide, add_zero, hf1, hf2]
      dsimp only [c0, u1, fLift]; ring
    have ha := heval 0 (by decide)
    have hb := heval 1 (by decide)
    have hc := heval 2 (by decide)
    simp only [zero_mul, add_zero, one_mul] at ha hb
    change ((klNormStep lam f _ - klNormStep lam f _) ^ 2 + _ + _) / 9 = _
    rw [ha, hb, hc, fiberVar3_shift_scale, hfv_eq r0]
    congr 1
    have ht : t0 = 0 ∨ t0 = 1 ∨ t0 = 2 := by omega
    rcases ht with ht | ht | ht
    · rw [ht]
    · rw [ht]; exact (fiberVar3_perm (fLift r0 0 (by decide)) (fLift r0 1 (by decide)) (fLift r0 2 (by decide))).1
    · rw [ht]; exact (fiberVar3_perm (fLift r0 0 (by decide)) (fLift r0 1 (by decide)) (fLift r0 2 (by decide))).2.1
  have hD2_fv : ∀ q : Fin (3 ^ n),
      let i0 : ℕ := 3 * q.val + 1
      let a := klNormStep lam f ⟨i0, by have := q.isLt; have := pow_succ' 3 (n + 1); omega⟩
      let b := klNormStep lam f ⟨i0 + 3 ^ (n + 1), by have := q.isLt; have := pow_succ' 3 (n + 1); omega⟩
      let c := klNormStep lam f ⟨i0 + 2 * 3 ^ (n + 1), by have := q.isLt; have := pow_succ' 3 (n + 1); omega⟩
      ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 9 = 0 := by
    intro q
    set c0 : ℝ := (lam ^ (-2 : ℝ) / klHaarFactor lam) *
      f ⟨(4 * (3 * q.val + 1) + 2) % 3 ^ (n + 1), Nat.mod_lt _ (w3pow_pos _)⟩
    have heval : ∀ (s : ℕ) (hs : s < 3),
        klNormStep lam f ⟨3 * q.val + 1 + s * 3 ^ (n + 1), by rw [pow_succ' 3 (n + 1)]; exact nat_add_mul_lt (by have := q.isLt; rw [← hpow]; omega) hs⟩ = c0 := by
      intro s hs
      unfold klNormStep klLinearStep
      have hm : (3 * q.val + 1 + s * 3 ^ (n + 1)) % 3 = 1 := by
        rw [Nat.add_mod, Nat.mul_mod s, Nat.dvd_iff_mod_eq_zero.mp h3dvd]; omega
      have hn : (4 * (3 * q.val + 1 + s * 3 ^ (n + 1)) + 2) % 3 ^ (n + 1) = (4 * (3 * q.val + 1) + 2) % 3 ^ (n + 1) := by
        rw [show 4 * (3 * q.val + 1 + s * 3 ^ (n + 1)) + 2 = (4 * (3 * q.val + 1) + 2) + (4 * s) * 3 ^ (n + 1) by ring,
            Nat.add_mul_mod_self_right]
      have hf1 : (⟨(4 * (3 * q.val + 1 + s * 3 ^ (n + 1)) + 2) % 3 ^ (n + 1), Nat.mod_lt _ (w3pow_pos _)⟩ : Fin (3 ^ (n + 1))) =
          ⟨(4 * (3 * q.val + 1) + 2) % 3 ^ (n + 1), Nat.mod_lt _ (w3pow_pos _)⟩ := Fin.ext hn
      simp only [hm, show (1 : ℕ) ≠ 0 by decide, show (1 : ℕ) ≠ 2 by decide, ↓reduceIte, add_zero, hf1]
      dsimp only [c0]; ring
    have ha := heval 0 (by decide)
    have hb := heval 1 (by decide)
    have hc := heval 2 (by decide)
    simp only [zero_mul, add_zero, one_mul] at ha hb
    change ((klNormStep lam f _ - klNormStep lam f _) ^ 2 + _ + _) / 9 = 0
    rw [ha, hb, hc]; ring
  have hD3_fv : ∀ q : Fin (3 ^ n),
      let i0 : ℕ := 3 * q.val + 2
      let a := klNormStep lam f ⟨i0, by have := q.isLt; have := pow_succ' 3 (n + 1); omega⟩
      let b := klNormStep lam f ⟨i0 + 3 ^ (n + 1), by have := q.isLt; have := pow_succ' 3 (n + 1); omega⟩
      let c := klNormStep lam f ⟨i0 + 2 * 3 ^ (n + 1), by have := q.isLt; have := pow_succ' 3 (n + 1); omega⟩
      ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 9 =
        u3 ^ 2 * fv ⟨(2 * q.val + 1) % 3 ^ n, Nat.mod_lt _ (w3pow_pos n)⟩ := by
    intro q
    set r0 : Fin (3 ^ n) := ⟨(2 * q.val + 1) % 3 ^ n, Nat.mod_lt _ (w3pow_pos n)⟩
    set t0 : ℕ := ((2 * q.val + 1) / 3 ^ n) % 3
    have ht0_lt : t0 < 3 := Nat.mod_lt _ (by decide)
    set c0 : ℝ := (lam ^ (-2 : ℝ) / klHaarFactor lam) *
      f ⟨(4 * (3 * q.val + 2) + 2) % 3 ^ (n + 1), Nat.mod_lt _ (w3pow_pos _)⟩
    have heval : ∀ (s : ℕ) (hs : s < 3),
        klNormStep lam f ⟨3 * q.val + 2 + s * 3 ^ (n + 1), by rw [pow_succ' 3 (n + 1)]; exact nat_add_mul_lt (by have := q.isLt; rw [← hpow]; omega) hs⟩ =
        c0 + u3 * fLift r0 ((t0 + (2 * s) % 3) % 3) (Nat.mod_lt _ (by decide)) := by
      intro s hs
      unfold klNormStep klLinearStep
      have hm : (3 * q.val + 2 + s * 3 ^ (n + 1)) % 3 = 2 := by
        rw [Nat.add_mod, Nat.mul_mod s, Nat.dvd_iff_mod_eq_zero.mp h3dvd]; omega
      have hd : (3 * q.val + 2 + s * 3 ^ (n + 1)) / 3 = q.val + s * 3 ^ n := by
        have h1 : 3 * q.val + 2 + s * 3 ^ (n + 1) = 3 * (q.val + s * 3 ^ n) + 2 := by rw [← hpow]; ring
        omega
      have hn : (4 * (3 * q.val + 2 + s * 3 ^ (n + 1)) + 2) % 3 ^ (n + 1) = (4 * (3 * q.val + 2) + 2) % 3 ^ (n + 1) := by
        rw [show 4 * (3 * q.val + 2 + s * 3 ^ (n + 1)) + 2 = (4 * (3 * q.val + 2) + 2) + (4 * s) * 3 ^ (n + 1) by ring,
            Nat.add_mul_mod_self_right]
      have hidx : (2 * (q.val + s * 3 ^ n) + 1) % 3 ^ (n + 1) = r0.val + ((t0 + (2 * s) % 3) % 3) * 3 ^ n := by
        have hdm2 := (Nat.div_add_mod (2 * s) 3).symm
        have h1 : 2 * (q.val + s * 3 ^ n) + 1 =
            ((2 * q.val + 1) + ((2 * s) % 3) * 3 ^ n) + ((2 * s) / 3) * 3 ^ (n + 1) := by
          calc 2 * (q.val + s * 3 ^ n) + 1
              = 2 * q.val + 1 + (2 * s) * 3 ^ n := by ring
            _ = 2 * q.val + 1 + (3 * ((2 * s) / 3) + (2 * s) % 3) * 3 ^ n := by rw [← hdm2]
            _ = ((2 * q.val + 1) + ((2 * s) % 3) * 3 ^ n) + ((2 * s) / 3) * (3 * 3 ^ n) := by ring
            _ = _ := by rw [hpow]
        rw [h1, Nat.add_mul_mod_self_right, Nat.add_mod, mod_three_pow_succ_split n (2 * q.val + 1)]
        have h2s_lt : (2 * s) % 3 < 3 := Nat.mod_lt _ (by decide)
        have hlt_s : ((2 * s) % 3) * 3 ^ n < 3 ^ (n + 1) := by rw [← hpow]; exact Nat.mul_lt_mul_of_pos_right h2s_lt (w3pow_pos n)
        rw [Nat.mod_eq_of_lt hlt_s]
        exact add_step_mod_three_pow_succ r0.isLt
      have hf1 : (⟨(4 * (3 * q.val + 2 + s * 3 ^ (n + 1)) + 2) % 3 ^ (n + 1), Nat.mod_lt _ (w3pow_pos _)⟩ : Fin (3 ^ (n + 1))) =
          ⟨(4 * (3 * q.val + 2) + 2) % 3 ^ (n + 1), Nat.mod_lt _ (w3pow_pos _)⟩ := Fin.ext hn
      have hf2 : (⟨(2 * ((3 * q.val + 2 + s * 3 ^ (n + 1)) / 3) + 1) % 3 ^ (n + 1), Nat.mod_lt _ (w3pow_pos _)⟩ : Fin (3 ^ (n + 1))) =
          ⟨r0.val + ((t0 + (2 * s) % 3) % 3) * 3 ^ n, by rw [← hpow]; exact nat_add_mul_lt r0.isLt (Nat.mod_lt (t0 + (2 * s) % 3) (by decide : 0 < 3))⟩ :=
        Fin.ext (by rw [hd]; exact hidx)
      simp only [hm, show (2 : ℕ) ≠ 0 by decide, ↓reduceIte, add_zero, hf1, hf2]
      dsimp only [c0, u3, fLift]; ring
    have ha := heval 0 (by decide)
    have hb := heval 1 (by decide)
    have hc := heval 2 (by decide)
    simp only [zero_mul, add_zero, one_mul] at ha hb
    change ((klNormStep lam f _ - klNormStep lam f _) ^ 2 + _ + _) / 9 = _
    rw [ha, hb, hc, fiberVar3_shift_scale, hfv_eq r0]
    congr 1
    have ht : t0 = 0 ∨ t0 = 1 ∨ t0 = 2 := by omega
    rcases ht with ht | ht | ht
    · rw [ht]; exact (fiberVar3_perm (fLift r0 0 (by decide)) (fLift r0 1 (by decide)) (fLift r0 2 (by decide))).2.2.1
    · rw [ht]; exact (fiberVar3_perm (fLift r0 0 (by decide)) (fLift r0 1 (by decide)) (fLift r0 2 (by decide))).2.2.2.1
    · rw [ht]; exact (fiberVar3_perm (fLift r0 0 (by decide)) (fLift r0 1 (by decide)) (fLift r0 2 (by decide))).2.2.2.2
  -- Average over `Fin (3^(n+1))` via `w_sum_fin_mod3_split` and affine bijections!
  unfold haarMean
  rw [w_sum_fin_mod3_split]
  simp_rw [hD1_fv, hD2_fv, hD3_fv, Finset.sum_const_zero, add_zero, ← Finset.mul_sum]
  have h1 : ∑ q : Fin (3 ^ n), fv ⟨(4 * q.val) % 3 ^ n, Nat.mod_lt _ (w3pow_pos n)⟩ = ∑ r : Fin (3 ^ n), fv r := by
    simpa only [add_zero] using w_sum_fin_affine_bijective 4 0 ((by decide : Nat.Coprime 4 3).pow_right n) fv
  have h3 : ∑ q : Fin (3 ^ n), fv ⟨(2 * q.val + 1) % 3 ^ n, Nat.mod_lt _ (w3pow_pos n)⟩ = ∑ r : Fin (3 ^ n), fv r :=
    w_sum_fin_affine_bijective 2 1 ((by decide : Nat.Coprime 2 3).pow_right n) fv
  rw [h1, h3, pow_succ']
  have h3ne : (3 : ℝ) ^ n ≠ 0 := by positivity
  field_simp [h3ne]
  ring

/-- **Corollary 5.4(4b) — Closed-Form Exponential Decay of Top-Shell Energy on `klNormIter`**! -/
theorem topShellEnergy_klNormIter {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    let u1 := lam ^ (klAlpha - 2) / klHaarFactor lam
    let u3 := lam ^ (klAlpha - 1) / klHaarFactor lam
    topShellEnergy (klNormIter lam (n + 1)) =
      ((u1 ^ 2 + u3 ^ 2) / 3) ^ n * topShellEnergy (klNormIter lam 1) := by
  intro u1 u3
  induction n with
  | zero => simp
  | succ m ih =>
    have hstep : klNormIter lam (m + 2) = klNormStep lam (klNormIter lam (m + 1)) :=
      funext (klNormIter_succ hlam (m + 1))
    rw [hstep, topShellEnergy_klNormStep hlam, ih, pow_succ']
    ring

-- Helpers for Theorem 5.4(5) (Exact Renewal Word-Projection Identity).

private theorem projMod3_zero {n : ℕ} (f : Fin (3 ^ n) → ℝ) (r : Fin (3 ^ 0)) :
    projMod3 (Nat.zero_le n) f r = haarMean f := by
  unfold projMod3 haarMean
  have hr0 : r.val = 0 := by have := r.isLt; omega
  simp only [Nat.sub_zero, pow_zero, hr0, zero_add, mul_one]

private theorem projMod3_klNormU0 {m n : ℕ} (hmn : m ≤ n) (f : Fin (3 ^ n) → ℝ) (r : Fin (3 ^ m)) :
    projMod3 (le_trans hmn (Nat.le_succ n)) (klNormU0 f) r =
      projMod3 hmn f ⟨(4 * r.val + 2) % 3 ^ m, Nat.mod_lt _ (w3pow_pos m)⟩ := by
  -- Express both sides as averages over `i % 3^m = r` and use `4*i + 2` fiber bijection!
  unfold projMod3 klNormU0
  set d : ℕ := n - m
  have hd1 : n + 1 - m = d + 1 := by omega
  have hpow_n : 3 ^ d * 3 ^ m = 3 ^ n := by rw [← pow_add]; congr 1; omega
  have hsum_step :
      ∑ s : Fin (3 ^ (n + 1 - m)),
        f ⟨(4 * (r.val + s.val * 3 ^ m) + 2) % 3 ^ n, Nat.mod_lt _ (w3pow_pos n)⟩ =
      3 * ∑ t : Fin (3 ^ d),
        f ⟨((4 * r.val + 2) % 3 ^ m) + t.val * 3 ^ m, by
          rw [← hpow_n]; exact nat_add_mul_lt (Nat.mod_lt (4 * r.val + 2) (w3pow_pos m)) t.isLt⟩ := by
    let g : Fin (3 ^ d) → ℝ := fun t =>
      f ⟨((4 * r.val + 2) % 3 ^ m) + ((4 * t.val + (4 * r.val + 2) / 3 ^ m) % 3 ^ d) * 3 ^ m, by
        rw [← hpow_n]; exact nat_add_mul_lt (Nat.mod_lt (4 * r.val + 2) (w3pow_pos m))
          (Nat.mod_lt (4 * t.val + (4 * r.val + 2) / 3 ^ m) (w3pow_pos d))⟩
    have hcongr :
        ∑ s : Fin (3 ^ (n + 1 - m)),
          f ⟨(4 * (r.val + s.val * 3 ^ m) + 2) % 3 ^ n, Nat.mod_lt _ (w3pow_pos n)⟩ =
        ∑ s : Fin (3 ^ (d + 1)), g ⟨s.val % 3 ^ d, Nat.mod_lt _ (w3pow_pos d)⟩ := by
      refine Fintype.sum_equiv (finCongr (by rw [hd1])) _ _ fun s => ?_
      dsimp only [g, finCongr, Equiv.coe_fn_mk, Fin.val_cast]
      apply congrArg f; apply Fin.ext; dsimp only
      have hdm := (Nat.div_add_mod (4 * r.val + 2) (3 ^ m)).symm
      have h1 : 4 * (r.val + s.val * 3 ^ m) + 2 =
          (4 * r.val + 2) % 3 ^ m + (4 * s.val + (4 * r.val + 2) / 3 ^ m) * 3 ^ m := by
        calc 4 * (r.val + s.val * 3 ^ m) + 2
            = (4 * r.val + 2) + 4 * s.val * 3 ^ m := by ring
          _ = (3 ^ m * ((4 * r.val + 2) / 3 ^ m) + (4 * r.val + 2) % 3 ^ m) + 4 * s.val * 3 ^ m := by rw [← hdm]
          _ = _ := by ring
      have hdm2 := (Nat.div_add_mod (4 * s.val + (4 * r.val + 2) / 3 ^ m) (3 ^ d)).symm
      have hrew : 4 * (r.val + s.val * 3 ^ m) + 2 =
          3 ^ n * ((4 * s.val + (4 * r.val + 2) / 3 ^ m) / 3 ^ d) +
            ((4 * r.val + 2) % 3 ^ m + ((4 * s.val + (4 * r.val + 2) / 3 ^ m) % 3 ^ d) * 3 ^ m) := by
        calc 4 * (r.val + s.val * 3 ^ m) + 2
            = (4 * r.val + 2) % 3 ^ m + (4 * s.val + (4 * r.val + 2) / 3 ^ m) * 3 ^ m := h1
          _ = (4 * r.val + 2) % 3 ^ m +
                (3 ^ d * ((4 * s.val + (4 * r.val + 2) / 3 ^ m) / 3 ^ d) +
                  (4 * s.val + (4 * r.val + 2) / 3 ^ m) % 3 ^ d) * 3 ^ m := by rw [← hdm2]
          _ = (3 ^ d * 3 ^ m) * ((4 * s.val + (4 * r.val + 2) / 3 ^ m) / 3 ^ d) +
                ((4 * r.val + 2) % 3 ^ m + ((4 * s.val + (4 * r.val + 2) / 3 ^ m) % 3 ^ d) * 3 ^ m) := by ring
          _ = _ := by rw [hpow_n]
      rw [hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt (by
        rw [← hpow_n]; exact nat_add_mul_lt (Nat.mod_lt (4 * r.val + 2) (w3pow_pos m))
          (Nat.mod_lt (4 * s.val + (4 * r.val + 2) / 3 ^ m) (w3pow_pos d)))]
      congr 2
      rw [Nat.add_mod, Nat.mul_mod, Nat.add_mod (4 * (s.val % 3 ^ d)), Nat.mul_mod 4, Nat.mod_mod]
    rw [hcongr, w_sum_fin_mod_three_pow_succ]
    congr 1
    exact w_sum_fin_affine_bijective 4 ((4 * r.val + 2) / 3 ^ m)
      ((by decide : Nat.Coprime 4 3).pow_right d)
      (fun t : Fin (3 ^ d) => f ⟨(4 * r.val + 2) % 3 ^ m + t.val * 3 ^ m, by
        rw [← hpow_n]; exact nat_add_mul_lt (Nat.mod_lt (4 * r.val + 2) (w3pow_pos m)) t.isLt⟩)
  rw [hsum_step, hd1, pow_succ']
  have h3d : (3 : ℝ) ^ d ≠ 0 := by positivity
  field_simp [h3d]
  dsimp only [d]; ring

private theorem projMod3_klNormBranch (lam : ℝ) {m n : ℕ} (hmn : m ≤ n) (f : Fin (3 ^ n) → ℝ)
    (r : Fin (3 ^ (m + 1))) :
    projMod3 (Nat.succ_le_succ hmn) (klNormBranch lam f) r =
      (if r.val % 3 = 0 then
        (lam ^ (klAlpha - 2) / klHaarFactor lam) *
          projMod3 hmn f ⟨(4 * (r.val / 3)) % 3 ^ m, Nat.mod_lt _ (w3pow_pos m)⟩
      else 0) +
      (if r.val % 3 = 2 then
        (lam ^ (klAlpha - 1) / klHaarFactor lam) *
          projMod3 hmn f ⟨(2 * (r.val / 3) + 1) % 3 ^ m, Nat.mod_lt _ (w3pow_pos m)⟩
      else 0) := by
  unfold projMod3 klNormBranch
  set d : ℕ := n - m
  have hd_eq : n + 1 - (m + 1) = d := by omega
  have h3dvd : 3 ∣ 3 ^ (m + 1) := by rw [pow_succ']; exact dvd_mul_right 3 _
  have hpow_m : 3 * 3 ^ m = 3 ^ (m + 1) := (pow_succ' 3 m).symm
  have hpow_n : 3 ^ d * 3 ^ m = 3 ^ n := by rw [← pow_add]; congr 1; omega
  have hmod3 : ∀ s : Fin (3 ^ (n + 1 - (m + 1))), (r.val + s.val * 3 ^ (m + 1)) % 3 = r.val % 3 := by
    intro s
    rw [Nat.add_mod, Nat.mul_mod, Nat.dvd_iff_mod_eq_zero.mp h3dvd, mul_zero, Nat.zero_mod, add_zero, Nat.mod_mod]
  have hdiv3 : ∀ s : Fin (3 ^ (n + 1 - (m + 1))), (r.val + s.val * 3 ^ (m + 1)) / 3 = r.val / 3 + s.val * 3 ^ m := by
    intro s
    have hmul : s.val * 3 ^ (m + 1) = 3 * (s.val * 3 ^ m) := by rw [← hpow_m]; ring
    have h1 : r.val + s.val * 3 ^ (m + 1) = r.val + 3 * (s.val * 3 ^ m) := by omega
    rw [h1, Nat.add_mul_div_left _ _ (by decide : 0 < 3)]
  have haff_sum : ∀ (a b : ℕ), Nat.Coprime a (3 ^ d) →
      ∑ s : Fin (3 ^ d),
        f ⟨(a * (r.val / 3 + s.val * 3 ^ m) + b) % 3 ^ n, Nat.mod_lt _ (w3pow_pos n)⟩ =
      ∑ t : Fin (3 ^ d),
        f ⟨(a * (r.val / 3) + b) % 3 ^ m + t.val * 3 ^ m, by
          rw [← hpow_n]; exact nat_add_mul_lt (Nat.mod_lt (a * (r.val / 3) + b) (w3pow_pos m)) t.isLt⟩ := by
    intro a b hcop
    let hfn : Fin (3 ^ d) → ℝ := fun t =>
      f ⟨(a * (r.val / 3) + b) % 3 ^ m + t.val * 3 ^ m, by
        rw [← hpow_n]; exact nat_add_mul_lt (Nat.mod_lt (a * (r.val / 3) + b) (w3pow_pos m)) t.isLt⟩
    have hcongr :
        ∑ s : Fin (3 ^ d),
          f ⟨(a * (r.val / 3 + s.val * 3 ^ m) + b) % 3 ^ n, Nat.mod_lt _ (w3pow_pos n)⟩ =
        ∑ s : Fin (3 ^ d), hfn ⟨(a * s.val + (a * (r.val / 3) + b) / 3 ^ m) % 3 ^ d, Nat.mod_lt _ (w3pow_pos d)⟩ := by
      apply Finset.sum_congr rfl; intro s _
      dsimp only [hfn]; apply congrArg f; apply Fin.ext; dsimp only
      have hdm := (Nat.div_add_mod (a * (r.val / 3) + b) (3 ^ m)).symm
      have h1 : a * (r.val / 3 + s.val * 3 ^ m) + b =
          (a * (r.val / 3) + b) % 3 ^ m + (a * s.val + (a * (r.val / 3) + b) / 3 ^ m) * 3 ^ m := by
        calc a * (r.val / 3 + s.val * 3 ^ m) + b
            = (a * (r.val / 3) + b) + a * s.val * 3 ^ m := by ring
          _ = (3 ^ m * ((a * (r.val / 3) + b) / 3 ^ m) + (a * (r.val / 3) + b) % 3 ^ m) + a * s.val * 3 ^ m := by rw [← hdm]
          _ = _ := by ring
      have hdm2 := (Nat.div_add_mod (a * s.val + (a * (r.val / 3) + b) / 3 ^ m) (3 ^ d)).symm
      have hrew : a * (r.val / 3 + s.val * 3 ^ m) + b =
          3 ^ n * ((a * s.val + (a * (r.val / 3) + b) / 3 ^ m) / 3 ^ d) +
            ((a * (r.val / 3) + b) % 3 ^ m + ((a * s.val + (a * (r.val / 3) + b) / 3 ^ m) % 3 ^ d) * 3 ^ m) := by
        calc a * (r.val / 3 + s.val * 3 ^ m) + b
            = (a * (r.val / 3) + b) % 3 ^ m + (a * s.val + (a * (r.val / 3) + b) / 3 ^ m) * 3 ^ m := h1
          _ = (a * (r.val / 3) + b) % 3 ^ m +
                (3 ^ d * ((a * s.val + (a * (r.val / 3) + b) / 3 ^ m) / 3 ^ d) +
                  (a * s.val + (a * (r.val / 3) + b) / 3 ^ m) % 3 ^ d) * 3 ^ m := by rw [← hdm2]
          _ = (3 ^ d * 3 ^ m) * ((a * s.val + (a * (r.val / 3) + b) / 3 ^ m) / 3 ^ d) +
                ((a * (r.val / 3) + b) % 3 ^ m + ((a * s.val + (a * (r.val / 3) + b) / 3 ^ m) % 3 ^ d) * 3 ^ m) := by ring
          _ = _ := by rw [hpow_n]
      rw [hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt (by
        rw [← hpow_n]; exact nat_add_mul_lt (Nat.mod_lt (a * (r.val / 3) + b) (w3pow_pos m))
          (Nat.mod_lt (a * s.val + (a * (r.val / 3) + b) / 3 ^ m) (w3pow_pos d)))]
    rw [hcongr]
    exact w_sum_fin_affine_bijective a ((a * (r.val / 3) + b) / 3 ^ m) hcop hfn
  simp_rw [hmod3, hdiv3]
  have hrc : r.val % 3 = 0 ∨ r.val % 3 = 1 ∨ r.val % 3 = 2 := by omega
  rcases hrc with h0 | h1 | h2
  · simp only [h0, ↓reduceIte, show (0 : ℕ) ≠ 2 by decide, add_zero, ← Finset.mul_sum]
    have hsum_eq :
        ∑ s : Fin (3 ^ (n + 1 - (m + 1))),
          f ⟨(4 * (r.val / 3 + s.val * 3 ^ m)) % 3 ^ n, Nat.mod_lt _ (w3pow_pos n)⟩ =
        ∑ t : Fin (3 ^ d),
          f ⟨(4 * (r.val / 3)) % 3 ^ m + t.val * 3 ^ m, by
            rw [← hpow_n]; exact nat_add_mul_lt (Nat.mod_lt (4 * (r.val / 3)) (w3pow_pos m)) t.isLt⟩ := by
      have hcast :
          ∑ s : Fin (3 ^ (n + 1 - (m + 1))),
            f ⟨(4 * (r.val / 3 + s.val * 3 ^ m)) % 3 ^ n, Nat.mod_lt _ (w3pow_pos n)⟩ =
          ∑ s : Fin (3 ^ d),
            f ⟨(4 * (r.val / 3 + s.val * 3 ^ m) + 0) % 3 ^ n, Nat.mod_lt _ (w3pow_pos n)⟩ :=
        Fintype.sum_equiv (finCongr (by rw [hd_eq])) _ _ fun _ => rfl
      rw [hcast]
      simpa only [add_zero] using haff_sum 4 0 ((by decide : Nat.Coprime 4 3).pow_right d)
    rw [hsum_eq, hd_eq]; ring
  · simp only [h1, show (1 : ℕ) ≠ 0 by decide, show (1 : ℕ) ≠ 2 by decide, ↓reduceIte, add_zero,
      Finset.sum_const_zero, mul_zero]
  · simp only [h2, show (2 : ℕ) ≠ 0 by decide, ↓reduceIte, zero_add, ← Finset.mul_sum]
    have hsum_eq :
        ∑ s : Fin (3 ^ (n + 1 - (m + 1))),
          f ⟨(2 * (r.val / 3 + s.val * 3 ^ m) + 1) % 3 ^ n, Nat.mod_lt _ (w3pow_pos n)⟩ =
        ∑ t : Fin (3 ^ d),
          f ⟨(2 * (r.val / 3) + 1) % 3 ^ m + t.val * 3 ^ m, by
            rw [← hpow_n]; exact nat_add_mul_lt (Nat.mod_lt (2 * (r.val / 3) + 1) (w3pow_pos m)) t.isLt⟩ := by
      have hcast :
          ∑ s : Fin (3 ^ (n + 1 - (m + 1))),
            f ⟨(2 * (r.val / 3 + s.val * 3 ^ m) + 1) % 3 ^ n, Nat.mod_lt _ (w3pow_pos n)⟩ =
          ∑ s : Fin (3 ^ d),
            f ⟨(2 * (r.val / 3 + s.val * 3 ^ m) + 1) % 3 ^ n, Nat.mod_lt _ (w3pow_pos n)⟩ :=
        Fintype.sum_equiv (finCongr (by rw [hd_eq])) _ _ fun _ => rfl
      rw [hcast]
      exact haff_sum 2 1 ((by decide : Nat.Coprime 2 3).pow_right d)
    rw [hsum_eq, hd_eq]; ring

private theorem haarMean_klNormU0 {n : ℕ} (f : Fin (3 ^ n) → ℝ) :
    haarMean (klNormU0 f) = haarMean f := by
  have h := projMod3_klNormU0 (Nat.zero_le n) f ⟨0, by decide⟩
  rw [projMod3_zero, projMod3_zero] at h
  exact h

private theorem haarMean_klNormBranch (lam : ℝ) {n : ℕ} (f : Fin (3 ^ n) → ℝ) :
    haarMean (klNormBranch lam f) =
      ((lam ^ (klAlpha - 2) / klHaarFactor lam + lam ^ (klAlpha - 1) / klHaarFactor lam) / 3) * haarMean f := by
  unfold haarMean klNormBranch
  rw [w_sum_fin_mod3_split]
  have h0 : ∑ q : Fin (3 ^ n),
      ((if (3 * q.val) % 3 = 0 then (lam ^ (klAlpha - 2) / klHaarFactor lam) *
          f ⟨(4 * (3 * q.val / 3)) % 3 ^ n, Nat.mod_lt _ (w3pow_pos n)⟩ else 0) +
       (if (3 * q.val) % 3 = 2 then (lam ^ (klAlpha - 1) / klHaarFactor lam) *
          f ⟨(2 * (3 * q.val / 3) + 1) % 3 ^ n, Nat.mod_lt _ (w3pow_pos n)⟩ else 0)) =
      (lam ^ (klAlpha - 2) / klHaarFactor lam) * ∑ j : Fin (3 ^ n), f j := by
    rw [Finset.mul_sum]
    have hc : ∀ q : Fin (3 ^ n),
        ((if (3 * q.val) % 3 = 0 then (lam ^ (klAlpha - 2) / klHaarFactor lam) *
            f ⟨(4 * (3 * q.val / 3)) % 3 ^ n, Nat.mod_lt _ (w3pow_pos n)⟩ else 0) +
         (if (3 * q.val) % 3 = 2 then (lam ^ (klAlpha - 1) / klHaarFactor lam) *
            f ⟨(2 * (3 * q.val / 3) + 1) % 3 ^ n, Nat.mod_lt _ (w3pow_pos n)⟩ else 0)) =
        (lam ^ (klAlpha - 2) / klHaarFactor lam) * f ⟨(4 * q.val + 0) % 3 ^ n, Nat.mod_lt _ (w3pow_pos n)⟩ := by
      intro q
      have hm : (3 * q.val) % 3 = 0 := by omega
      have hd : (3 * q.val) / 3 = q.val := by omega
      simp only [hm, hd, ↓reduceIte, show (0 : ℕ) ≠ 2 by decide, add_zero]
    simp_rw [hc, ← Finset.mul_sum,
      w_sum_fin_affine_bijective 4 0 ((by decide : Nat.Coprime 4 3).pow_right n) f]
  have h1 : ∑ q : Fin (3 ^ n),
      ((if (3 * q.val + 1) % 3 = 0 then (lam ^ (klAlpha - 2) / klHaarFactor lam) *
          f ⟨(4 * ((3 * q.val + 1) / 3)) % 3 ^ n, Nat.mod_lt _ (w3pow_pos n)⟩ else 0) +
       (if (3 * q.val + 1) % 3 = 2 then (lam ^ (klAlpha - 1) / klHaarFactor lam) *
          f ⟨(2 * ((3 * q.val + 1) / 3) + 1) % 3 ^ n, Nat.mod_lt _ (w3pow_pos n)⟩ else 0)) = 0 := by
    apply Finset.sum_eq_zero; intro q _
    have hm : (3 * q.val + 1) % 3 = 1 := by omega
    simp only [hm, show (1 : ℕ) ≠ 0 by decide, show (1 : ℕ) ≠ 2 by decide, ↓reduceIte, add_zero]
  have h2 : ∑ q : Fin (3 ^ n),
      ((if (3 * q.val + 2) % 3 = 0 then (lam ^ (klAlpha - 2) / klHaarFactor lam) *
          f ⟨(4 * ((3 * q.val + 2) / 3)) % 3 ^ n, Nat.mod_lt _ (w3pow_pos n)⟩ else 0) +
       (if (3 * q.val + 2) % 3 = 2 then (lam ^ (klAlpha - 1) / klHaarFactor lam) *
          f ⟨(2 * ((3 * q.val + 2) / 3) + 1) % 3 ^ n, Nat.mod_lt _ (w3pow_pos n)⟩ else 0)) =
      (lam ^ (klAlpha - 1) / klHaarFactor lam) * ∑ j : Fin (3 ^ n), f j := by
    have hc : ∀ q : Fin (3 ^ n),
        ((if (3 * q.val + 2) % 3 = 0 then (lam ^ (klAlpha - 2) / klHaarFactor lam) *
            f ⟨(4 * ((3 * q.val + 2) / 3)) % 3 ^ n, Nat.mod_lt _ (w3pow_pos n)⟩ else 0) +
         (if (3 * q.val + 2) % 3 = 2 then (lam ^ (klAlpha - 1) / klHaarFactor lam) *
            f ⟨(2 * ((3 * q.val + 2) / 3) + 1) % 3 ^ n, Nat.mod_lt _ (w3pow_pos n)⟩ else 0)) =
        (lam ^ (klAlpha - 1) / klHaarFactor lam) * f ⟨(2 * q.val + 1) % 3 ^ n, Nat.mod_lt _ (w3pow_pos n)⟩ := by
      intro q
      have hm : (3 * q.val + 2) % 3 = 2 := by omega
      have hd : (3 * q.val + 2) / 3 = q.val := by omega
      simp only [hm, hd, show (2 : ℕ) ≠ 0 by decide, ↓reduceIte, zero_add]
    simp_rw [hc, ← Finset.mul_sum,
      w_sum_fin_affine_bijective 2 1 ((by decide : Nat.Coprime 2 3).pow_right n) f]
  rw [h0, h1, h2, pow_succ']
  have h3ne : (3 : ℝ) ^ n ≠ 0 := by positivity
  field_simp [h3ne]; ring

private theorem klNormWord_nil (lam : ℝ) {n : ℕ} (f : Fin (3 ^ n) → ℝ) :
    klNormWord lam [] f = f := rfl

private theorem klNormWord_cons_false (lam : ℝ) (ws : List Bool) {n : ℕ}
    (f : Fin (3 ^ n) → ℝ) (i : Fin (3 ^ (n + (false :: ws).length))) :
    klNormWord lam (false :: ws) f i =
      klNormU0 (klNormWord lam ws f) ⟨i.val, by
        have := i.isLt; simp only [List.length_cons] at this; rwa [Nat.add_assoc]⟩ := rfl

private theorem klNormWord_cons_true (lam : ℝ) (ws : List Bool) {n : ℕ}
    (f : Fin (3 ^ n) → ℝ) (i : Fin (3 ^ (n + (true :: ws).length))) :
    klNormWord lam (true :: ws) f i =
      klNormBranch lam (klNormWord lam ws f) ⟨i.val, by
        have := i.isLt; simp only [List.length_cons] at this; rwa [Nat.add_assoc]⟩ := rfl

private theorem haarMean_klNormWord_eq (lam : ℝ) (w : List Bool) {n : ℕ}
    (f g : Fin (3 ^ n) → ℝ) (hmean : haarMean f = haarMean g) :
    haarMean (klNormWord lam w f) = haarMean (klNormWord lam w g) := by
  induction w with
  | nil => exact hmean
  | cons b ws ih =>
    cases b with
    | false =>
      have h1 : haarMean (klNormWord lam (false :: ws) f) = haarMean (klNormU0 (klNormWord lam ws f)) := by
        unfold haarMean
        have hlen : n + (false :: ws).length = n + ws.length + 1 := by simp only [List.length_cons]; omega
        apply congrArg₂ (· * ·)
        · rw [hlen]
        · exact Fintype.sum_equiv (finCongr (by rw [hlen])) _ _ fun i => klNormWord_cons_false lam ws f i
      have h2 : haarMean (klNormWord lam (false :: ws) g) = haarMean (klNormU0 (klNormWord lam ws g)) := by
        unfold haarMean
        have hlen : n + (false :: ws).length = n + ws.length + 1 := by simp only [List.length_cons]; omega
        apply congrArg₂ (· * ·)
        · rw [hlen]
        · exact Fintype.sum_equiv (finCongr (by rw [hlen])) _ _ fun i => klNormWord_cons_false lam ws g i
      rw [h1, h2, haarMean_klNormU0, haarMean_klNormU0, ih]
    | true =>
      have h1 : haarMean (klNormWord lam (true :: ws) f) = haarMean (klNormBranch lam (klNormWord lam ws f)) := by
        unfold haarMean
        have hlen : n + (true :: ws).length = n + ws.length + 1 := by simp only [List.length_cons]; omega
        apply congrArg₂ (· * ·)
        · rw [hlen]
        · exact Fintype.sum_equiv (finCongr (by rw [hlen])) _ _ fun i => klNormWord_cons_true lam ws f i
      have h2 : haarMean (klNormWord lam (true :: ws) g) = haarMean (klNormBranch lam (klNormWord lam ws g)) := by
        unfold haarMean
        have hlen : n + (true :: ws).length = n + ws.length + 1 := by simp only [List.length_cons]; omega
        apply congrArg₂ (· * ·)
        · rw [hlen]
        · exact Fintype.sum_equiv (finCongr (by rw [hlen])) _ _ fun i => klNormWord_cons_true lam ws g i
      rw [h1, h2, haarMean_klNormBranch, haarMean_klNormBranch, ih]

/-- **Theorem 5.4(5) — Exact `3`-Adic Renewal Word-Projection Identity**:
for EVERY `lam : ℝ`, EVERY word `w : List Bool` containing at least `m` branch steps (`w.count true ≥ m`),
and EVERY `f : Fin (3 ^ n) → ℝ` with `haarMean f = 1`, `projMod3 (klNormWord lam w f) = projMod3 (klNormWord lam w 1)`
IDENTICALLY on `Fin (3 ^ m)`! -/
theorem projMod3_klNormWord_eq_const_one (lam : ℝ) (w : List Bool) :
    ∀ {m n : ℕ}, m ≤ w.count true → ∀ (hmn : m ≤ n + w.length)
      (f : Fin (3 ^ n) → ℝ), haarMean f = 1 →
      projMod3 hmn (klNormWord lam w f) = projMod3 hmn (klNormWord lam w (fun _ => 1)) := by
  induction w with
  | nil =>
    intro m n hm hmn f hf
    have hm0 : m = 0 := by simp at hm; omega
    subst hm0
    funext r
    rw [projMod3_zero, projMod3_zero, klNormWord_nil, klNormWord_nil, hf]
    unfold haarMean
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    push_cast
    exact (one_div_mul_cancel (by positivity : (3 : ℝ) ^ n ≠ 0)).symm
  | cons b ws ih =>
    intro m n hm hmn f hf
    cases m with
    | zero =>
      funext r
      rw [projMod3_zero, projMod3_zero]
      apply haarMean_klNormWord_eq
      rw [hf]
      unfold haarMean
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      push_cast
      exact (one_div_mul_cancel (by positivity : (3 : ℝ) ^ n ≠ 0)).symm
    | succ m' =>
      have hlen : n + (b :: ws).length = (n + ws.length) + 1 := by simp only [List.length_cons]; omega
      cases b with
      | false =>
        have hcnt : m' + 1 ≤ ws.count true := by simpa [List.count_cons] using hm
        have hmn' : m' + 1 ≤ n + ws.length := by
          have := List.count_le_length (a := true) (l := ws); omega
        funext r
        have hcast_eq : ∀ g : Fin (3 ^ n) → ℝ,
            projMod3 hmn (klNormWord lam (false :: ws) g) r =
              projMod3 (le_trans hmn' (Nat.le_succ _)) (klNormU0 (klNormWord lam ws g)) r := by
          intro g
          unfold projMod3
          have hsub : n + (false :: ws).length - (m' + 1) = (n + ws.length) + 1 - (m' + 1) := by omega
          apply congrArg₂ (· * ·)
          · rw [hsub]
          · exact Fintype.sum_equiv (finCongr (by rw [hsub])) _ _ fun s => klNormWord_cons_false lam ws g _
        rw [hcast_eq f, hcast_eq (fun _ => 1), projMod3_klNormU0 hmn', projMod3_klNormU0 hmn',
            ih hcnt hmn' f hf]
      | true =>
        have hcnt : m' ≤ ws.count true := by simp at hm; omega
        have hmn' : m' ≤ n + ws.length := by omega
        funext r
        have hcast_eq : ∀ g : Fin (3 ^ n) → ℝ,
            projMod3 hmn (klNormWord lam (true :: ws) g) r =
              projMod3 (Nat.succ_le_succ hmn') (klNormBranch lam (klNormWord lam ws g)) r := by
          intro g
          unfold projMod3
          have hsub : n + (true :: ws).length - (m' + 1) = (n + ws.length) + 1 - (m' + 1) := by omega
          apply congrArg₂ (· * ·)
          · rw [hsub]
          · exact Fintype.sum_equiv (finCongr (by rw [hsub])) _ _ fun s => klNormWord_cons_true lam ws g _
        rw [hcast_eq f, hcast_eq (fun _ => 1), projMod3_klNormBranch lam hmn', projMod3_klNormBranch lam hmn',
            ih hcnt hmn' f hf]

/-- **Theorem 5.4(6) — Exact Finite-`m` Pointwise Cold-Spot Cone Impossibility Barrier**:
if a profile `α : Fin (3^m) → ℝ` (`m ≥ 1`) is preserved pointwise under `klNormStep lam`
(`∀ i : Fin (3^(m+1)), θ * α (i % 3^m) ≤ klNormStep lam α i`), then `α` is IMMEDIATELY a
sub-eigenvector of the finite-level Krasikov–Lagarias min-operator `klMinOp (m + 1) lam` with
eigenvalue `θ * klHaarFactor lam` (which at `θ = 1` forces `ρ(norm-klMinOp_{m+1}) ≥ 1`, impossible
at every finite `m` with `γ_{m+1} < log₂ lam`)! -/
theorem finite_m_pointwise_cone_implies_klMinOp_subeig {m : ℕ} (_hm : 1 ≤ m) {lam θ : ℝ}
    (hlam : 0 < lam) (α : Fin (3 ^ m) → ℝ)
    (hcone : ∀ i : Fin (3 ^ (m + 1)),
      θ * α ⟨i.val % 3 ^ m, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ ≤ klNormStep lam α i) :
    ∀ r : Fin (3 ^ m),
      (θ * klHaarFactor lam) * α r ≤
        klMinOp (by omega : 2 ≤ m + 1) lam
          (fun j : Fin (3 ^ (m + 1 - 1)) => α ⟨j.val, j.isLt⟩)
          ⟨r.val, r.isLt⟩ := by
  intro r
  have hg_pos : 0 < klHaarFactor lam := klHaarFactor_pos hlam
  have hstep : ∀ (s : ℕ) (hs : s < 3),
      (θ * klHaarFactor lam) * α r ≤
        klLinearStep lam α ⟨r.val + s * 3 ^ m, by rw [pow_succ']; exact nat_add_mul_lt r.isLt hs⟩ := by
    intro s hs
    have hi := hcone ⟨r.val + s * 3 ^ m, by rw [pow_succ']; exact nat_add_mul_lt r.isLt hs⟩
    have hmod : (r.val + s * 3 ^ m) % 3 ^ m = r.val := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt]
    have hfin : (⟨(r.val + s * 3 ^ m) % 3 ^ m, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ : Fin (3 ^ m)) = r :=
      Fin.ext hmod
    rw [hfin] at hi
    unfold klNormStep at hi
    have hmul := (le_div_iff₀ hg_pos).mp hi
    linarith
  have hmin := klMinOp_eq_min_klLinearStep (k := m + 1) (by omega) hlam
    (fun j : Fin (3 ^ (m + 1 - 1)) => α ⟨j.val, j.isLt⟩)
    ⟨r.val, r.isLt⟩
  have hα_eq : (fun j : Fin (3 ^ (m + 1 - 1)) => α ⟨j.val, j.isLt⟩) = α := by funext j; rfl
  rw [hmin, hα_eq]
  have h0 : (θ * klHaarFactor lam) * α r ≤
      klLinearStep lam α
        ⟨r.val, lt_trans r.isLt (Nat.pow_lt_pow_right (by decide) (by omega))⟩ := by
    simpa only [zero_mul, add_zero] using hstep 0 (by decide)
  have h1 : (θ * klHaarFactor lam) * α r ≤
      klLinearStep lam α
        ⟨r.val + 3 ^ (m + 1 - 1), by
          have hsub : m + 1 - 1 = m := Nat.add_sub_cancel m 1
          have := pow_succ' 3 m; have := r.isLt; rw [hsub]; omega⟩ := by
    simpa only [one_mul, Nat.add_sub_cancel] using hstep 1 (by decide)
  have h2 : (θ * klHaarFactor lam) * α r ≤
      klLinearStep lam α
        ⟨r.val + 2 * 3 ^ (m + 1 - 1), by
          have hsub : m + 1 - 1 = m := Nat.add_sub_cancel m 1
          have := pow_succ' 3 m; have := r.isLt; rw [hsub]; omega⟩ := by
    simpa only [Nat.add_sub_cancel] using hstep 2 (by decide)
  exact le_min h0 (le_min h1 h2)

end L2TopShellRenewalAndConeBarrier

/-!
## 5. Unconditional `3`-Adic Hot-Spot `(3/2)^(k-1)` & `u₃^n` Theorems at `y = -1` (`3^k - 1`)
-/

section ThreeAdicHotSpot

private theorem three_pow_sub_one_mod3 {n : ℕ} (hn : 1 ≤ n) : (3 ^ n - 1) % 3 = 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hpos : 1 ≤ 3 ^ m := w3pow_pos m
  have hpow : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m
  omega

private theorem r3_three_pow_sub_one {k : ℕ} (hk : 2 ≤ k) :
    r3 k (3 ^ (k - 1) - 1) = 3 ^ (k - 2) - 1 := by
  unfold r3
  have hpow : 3 ^ (k - 1) = 3 * 3 ^ (k - 2) := (w3mul_sub_two hk).symm
  have hpos : 1 ≤ 3 ^ (k - 2) := w3pow_pos (k - 2)
  have hdiv : (3 ^ (k - 1) - 1) / 3 = 3 ^ (k - 2) - 1 := by omega
  rw [hdiv]
  have hrew : 2 * (3 ^ (k - 2) - 1) + 1 = 3 ^ (k - 2) + (3 ^ (k - 2) - 1) := by omega
  rw [hrew, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

/-- **Theorem 5.5(1) — Unconditional `(3/2)^(k-1)` Hot-Spot Lower Bound on `taoDensity` at `y = -1`**:
for EVERY `k ≥ 1`, `taoDensity k (3^(k-1) - 1) ≥ (3 / 2)^(k - 1)`! -/
theorem taoDensity_hotspot_lower_bound {k : ℕ} (hk : 1 ≤ k) :
    (3 / 2 : ℝ) ^ (k - 1) ≤ taoDensity k ⟨3 ^ (k - 1) - 1, Nat.sub_lt (Nat.pow_pos (by decide)) (by decide)⟩ := by
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      simp only [Nat.add_sub_cancel, pow_zero]
      rw [taoDensity_one]
    | succ t =>
      have hk2 : 2 ≤ t + 2 := by omega
      have hih := ih (by omega : 1 ≤ t + 1)
      set iStar : Fin (3 ^ (t + 2 - 1)) := ⟨3 ^ (t + 2 - 1) - 1, Nat.sub_lt (w3pow_pos _) (by decide)⟩
      have hrec := taoDensity_recurrence hk2 iStar
      have hmod2 : iStar.val % 3 = 2 := three_pow_sub_one_mod3 (by omega)
      have hnn : 0 ≤ (1 / 4 : ℝ) * taoDensity (t + 2) (taoNext4 (t + 2) iStar) :=
        mul_nonneg (by norm_num) (taoDensity_nonneg _ _)
      unfold taoBranchOp at hrec
      simp only [hmod2, show ¬ ((2 : ℕ) = 0) by decide, ↓reduceIte, zero_add] at hrec
      have hr3_eq : (⟨r3 (t + 2) iStar.val, by
          have := r3_lt (t + 2) iStar.val; rw [show t + 2 - 1 - 1 = t + 2 - 2 by omega]; exact this⟩ :
          Fin (3 ^ (t + 2 - 1 - 1))) =
        ⟨3 ^ (t + 1 - 1) - 1, Nat.sub_lt (w3pow_pos _) (by decide)⟩ := by
        apply Fin.ext; dsimp only [iStar]
        simpa only [Nat.add_sub_cancel] using r3_three_pow_sub_one hk2
      rw [hr3_eq] at hrec
      have hpow_succ : (3 / 2 : ℝ) ^ (t + 2 - 1) = (3 / 2 : ℝ) * (3 / 2 : ℝ) ^ (t + 1 - 1) := by
        rw [show t + 2 - 1 = (t + 1 - 1) + 1 by omega, pow_succ']
      rw [hpow_succ]
      have hmul := mul_le_mul_of_nonneg_left hih (by norm_num : (0 : ℝ) ≤ 3 / 2)
      have hrec' : taoDensity (t + 2) iStar =
          (1 / 4 : ℝ) * taoDensity (t + 2) (taoNext4 (t + 2) iStar) +
            (3 / 2 : ℝ) * taoDensity (t + 1) ⟨3 ^ (t + 1 - 1) - 1, Nat.sub_lt (w3pow_pos _) (by decide)⟩ := hrec
      change (3 / 2 : ℝ) * (3 / 2 : ℝ) ^ (t + 1 - 1) ≤ taoDensity (t + 2) iStar
      linarith

/-- **Theorem 5.5(2) — Unconditional `u₃(λ)^n` Hot-Spot Lower Bound on `klNormIter`**! -/
theorem klNormIter_hotspot_lower_bound {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    (lam ^ (klAlpha - 1) / klHaarFactor lam) ^ n ≤
      klNormIter lam n ⟨3 ^ n - 1, Nat.sub_lt (Nat.pow_pos (by decide)) (by decide)⟩ := by
  induction n with
  | zero =>
    simp only [pow_zero]; unfold klNormIter klIter; simp
  | succ m ih =>
    rw [klNormIter_succ hlam]
    unfold klNormStep klLinearStep
    have hmod2 : (3 ^ (m + 1) - 1) % 3 = 2 := three_pow_sub_one_mod3 (by omega)
    have hpos_m : 1 ≤ 3 ^ m := w3pow_pos m
    have hpow : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m
    have hdiv : (3 ^ (m + 1) - 1) / 3 = 3 ^ m - 1 := by omega
    have h2m : (2 * (3 ^ m - 1) + 1) % 3 ^ m = 3 ^ m - 1 := by
      have hrew : 2 * (3 ^ m - 1) + 1 = 3 ^ m + (3 ^ m - 1) := by omega
      rw [hrew, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    simp only [hmod2, hdiv, show (2 : ℕ) ≠ 0 by decide, ↓reduceIte, add_zero]
    have hfin : (⟨(2 * (3 ^ m - 1) + 1) % 3 ^ m, Nat.mod_lt _ (w3pow_pos m)⟩ : Fin (3 ^ m)) =
        ⟨3 ^ m - 1, Nat.sub_lt (w3pow_pos m) (by decide)⟩ := Fin.ext h2m
    rw [hfin]
    have hnn : 0 ≤ lam ^ (-2 : ℝ) * klNormIter lam m
        ⟨(4 * (3 ^ (m + 1) - 1) + 2) % 3 ^ m, Nat.mod_lt _ (w3pow_pos m)⟩ :=
      mul_nonneg (le_of_lt (Real.rpow_pos_of_pos hlam _)) (le_of_lt (klNormIter_pos hlam m _))
    have hg_pos : 0 < klHaarFactor lam := klHaarFactor_pos hlam
    have hu3_nn : 0 ≤ lam ^ (klAlpha - 1) / klHaarFactor lam :=
      div_nonneg (le_of_lt (Real.rpow_pos_of_pos hlam _)) (le_of_lt hg_pos)
    have hstep :
        (lam ^ (klAlpha - 1) / klHaarFactor lam) * klNormIter lam m ⟨3 ^ m - 1, Nat.sub_lt (w3pow_pos m) (by decide)⟩ ≤
        (lam ^ (-2 : ℝ) * klNormIter lam m ⟨(4 * (3 ^ (m + 1) - 1) + 2) % 3 ^ m, Nat.mod_lt _ (w3pow_pos m)⟩ +
          lam ^ (klAlpha - 1) * klNormIter lam m ⟨3 ^ m - 1, Nat.sub_lt (w3pow_pos m) (by decide)⟩) / klHaarFactor lam := by
      have hsplit :
          (lam ^ (-2 : ℝ) * klNormIter lam m ⟨(4 * (3 ^ (m + 1) - 1) + 2) % 3 ^ m, Nat.mod_lt _ (w3pow_pos m)⟩ +
            lam ^ (klAlpha - 1) * klNormIter lam m ⟨3 ^ m - 1, Nat.sub_lt (w3pow_pos m) (by decide)⟩) / klHaarFactor lam =
          (lam ^ (-2 : ℝ) * klNormIter lam m ⟨(4 * (3 ^ (m + 1) - 1) + 2) % 3 ^ m, Nat.mod_lt _ (w3pow_pos m)⟩) / klHaarFactor lam +
            (lam ^ (klAlpha - 1) / klHaarFactor lam) * klNormIter lam m ⟨3 ^ m - 1, Nat.sub_lt (w3pow_pos m) (by decide)⟩ := by
        ring
      rw [hsplit]
      linarith [div_nonneg hnn (le_of_lt hg_pos)]
    rw [pow_succ']
    exact le_trans (mul_le_mul_of_nonneg_left ih hu3_nn) hstep

/-- **Corollary 5.5(3) — Exact `syrMeasure` Hot-Spot Growth `3^k * syrMeasure k (-1) ≥ 2 * (3/2)^(k-1)`**! -/
theorem syrMeasure_hotspot_lower_bound {k : ℕ} (hk : 1 ≤ k) :
    2 * (3 / 2 : ℝ) ^ (k - 1) ≤ ((3 ^ k : ℕ) : ℝ) * syrMeasure k ((-1 : ℤ) : ZMod (3 ^ k)) := by
  have h := taoDensity_hotspot_lower_bound hk
  unfold taoDensity at h
  have hcast : ((3 * (3 ^ (k - 1) - 1) + 2 : ℕ) : ZMod (3 ^ k)) = ((-1 : ℤ) : ZMod (3 ^ k)) := by
    have hpow : 3 * 3 ^ (k - 1) = 3 ^ k := w3mul_sub_one hk
    have hpos : 1 ≤ 3 ^ (k - 1) := w3pow_pos (k - 1)
    have hnat : 3 * (3 ^ (k - 1) - 1) + 2 + 1 = 3 ^ k := by omega
    have hz : (((3 * (3 ^ (k - 1) - 1) + 2 : ℕ) : ZMod (3 ^ k)) + ((1 : ℕ) : ZMod (3 ^ k))) = 0 := by
      rw [← Nat.cast_add, hnat, ZMod.natCast_self]
    simp only [Nat.cast_one] at hz
    simpa [Int.cast_neg, Int.cast_one] using eq_neg_of_add_eq_zero_left hz
  rw [hcast] at h
  have hpowR : ((3 ^ k : ℕ) : ℝ) = 3 * ((3 ^ (k - 1) : ℕ) : ℝ) := by
    exact_mod_cast (w3mul_sub_one hk).symm
  rw [hpowR]
  linarith

end ThreeAdicHotSpot

/-!
## 6. Exact `mod 2^r` Collapse Theorem (`γ_{r, k} = γ_{1, k}` for ALL `r ≥ 1, k ≥ 2`)
-/

/-- **Exact Coupled-Modulus `(2^r * 3^k)` Krasikov–Lagarias Dual LP Feasibility** (Report U Note 3):
matches `A_eq(γ) F = 0, F ≥ 0, ∑ F = 1` of `experiments/krasikov_syr_multifractal_probe.py` verbatim! -/
def KLDualFeasible (r k : ℕ) (gamma : ℝ) : Prop :=
  ∃ F : Fin (2 ^ r * 3 ^ k) → ℝ,
    (∀ a, 0 ≤ F a) ∧
    (∑ a : Fin (2 ^ r * 3 ^ k), F a = 1) ∧
    -- Group 1: exact halving equalities for every `h < 2^(r-1) * 3^k` (`a = 2 * h`) when `1 ≤ r`
    (∀ (_hr : 1 ≤ r) (h : Fin (2 ^ (r - 1) * 3 ^ k)),
      F ⟨2 * h.val, by
        have h2 : 2 * (2 ^ (r - 1) * 3 ^ k) = 2 ^ r * 3 ^ k := by
          have : 2 * 2 ^ (r - 1) = 2 ^ r := by conv_rhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
          rw [← this]; ring
        have := h.isLt; omega⟩ =
      (2 : ℝ) ^ (-gamma) *
        (F ⟨h.val, lt_of_lt_of_le h.isLt (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (Nat.sub_le r 1)))⟩ +
         F ⟨h.val + 2 ^ (r - 1) * 3 ^ k, by
           have h2 : 2 * (2 ^ (r - 1) * 3 ^ k) = 2 ^ r * 3 ^ k := by
             have : 2 * 2 ^ (r - 1) = 2 ^ r := by conv_rhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
             rw [← this]; ring
           have := h.isLt; omega⟩)) ∧
    -- Group 2: exact odd-step equalities for every `b < 2^(r-1) * 3^k` with `b % 3 = 2` when `1 ≤ r, 1 ≤ k`
    (∀ (_hr : 1 ≤ r) (_hk : 1 ≤ k) (b : Fin (2 ^ (r - 1) * 3 ^ k)), b.val % 3 = 2 →
      let step3 := 2 ^ r * 3 ^ (k - 1)
      let u0 := ((2 * b.val - 1) / 3) % step3
      (3 / 2 : ℝ) ^ gamma *
        (F ⟨b.val, lt_of_lt_of_le b.isLt (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (Nat.sub_le r 1)))⟩ +
         F ⟨b.val + 2 ^ (r - 1) * 3 ^ k, by
           have h2 : 2 * (2 ^ (r - 1) * 3 ^ k) = 2 ^ r * 3 ^ k := by
             have : 2 * 2 ^ (r - 1) = 2 ^ r := by conv_rhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
             rw [← this]; ring
           have := b.isLt; omega⟩) =
      F ⟨u0, by
        have hstep_pos : 0 < step3 := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
        have hle : step3 ≤ 2 ^ r * 3 ^ k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.sub_le k 1))
        exact lt_of_lt_of_le (Nat.mod_lt _ hstep_pos) hle⟩ +
      F ⟨u0 + step3, by
        have hstep_pos : 0 < step3 := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
        have h3 : 3 * step3 = 2 ^ r * 3 ^ k := by
          have : 3 * 3 ^ (k - 1) = 3 ^ k := by conv_rhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
          dsimp only [step3]; rw [← this]; ring
        have hu : u0 < step3 := Nat.mod_lt ((2 * b.val - 1) / 3) hstep_pos; omega⟩ +
      F ⟨u0 + 2 * step3, by
        have hstep_pos : 0 < step3 := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
        have h3 : 3 * step3 = 2 ^ r * 3 ^ k := by
          have : 3 * 3 ^ (k - 1) = 3 ^ k := by conv_rhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
          dsimp only [step3]; rw [← this]; ring
        have hu : u0 < step3 := Nat.mod_lt ((2 * b.val - 1) / 3) hstep_pos; omega⟩)

section ModTwoPowCollapse

private theorem sum_fin_double {M : ℕ} (f : Fin (2 * M) → ℝ) :
    ∑ x : Fin (2 * M), f x =
      ∑ a : Fin M, (f ⟨a.val, by omega⟩ + f ⟨a.val + M, by omega⟩) := by
  let e : Fin M × Fin 2 ≃ Fin (2 * M) :=
    { toFun := fun p => ⟨p.1.val + p.2.val * M, nat_add_mul_lt p.1.isLt p.2.isLt⟩
      invFun := fun x => (⟨x.val % M, Nat.mod_lt _ (by have := x.isLt; omega)⟩,
        ⟨x.val / M, Nat.div_lt_of_lt_mul (by have := x.isLt; linarith)⟩)
      left_inv := fun ⟨a, s⟩ => by
        have hM : 0 < M := lt_of_le_of_lt (Nat.zero_le _) a.isLt
        ext
        · dsimp only; rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt a.isLt]
        · dsimp only; rw [Nat.add_mul_div_right _ _ hM, Nat.div_eq_of_lt a.isLt, zero_add]
      right_inv := fun x => by
        ext; dsimp only
        have h := Nat.mod_add_div x.val M
        rw [mul_comm M (x.val / M)] at h
        exact h }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro a _
  rw [Fin.sum_univ_two]
  dsimp only [e, Equiv.coe_fn_mk, Fin.val_zero, Fin.val_one]
  simp only [zero_mul, add_zero, one_mul]

/-- **Theorem 5.6(1) — Projection `r + 1 → r`**: summing fibers `F(a) = F'(a) + F'(a + M)`
preserves exact coupled-modulus LP feasibility for all `r ≥ 1, k ≥ 2`! -/
theorem klDualFeasible_proj_succ {r k : ℕ} (hr : 1 ≤ r) (hk : 2 ≤ k) {gamma : ℝ}
    (hF' : KLDualFeasible (r + 1) k gamma) : KLDualFeasible r k gamma := by
  rcases hF' with ⟨F', hF'_nn, hF'_sum, hF'_halve0, hF'_odd0⟩
  have hF'_halve := hF'_halve0 (by omega)
  have hF'_odd := hF'_odd0 (by omega) (by omega)
  set M : ℕ := 2 ^ r * 3 ^ k
  set halfM : ℕ := 2 ^ (r - 1) * 3 ^ k
  set step3 : ℕ := 2 ^ r * 3 ^ (k - 1)
  have hM_eq : 2 * halfM = M := by
    dsimp only [M, halfM]
    have h2r : 2 * 2 ^ (r - 1) = 2 ^ r := by
      conv_rhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
    rw [← h2r]; ring
  have hM'_eq : 2 ^ (r + 1) * 3 ^ k = 2 * M := by dsimp only [M]; rw [pow_succ']; ring
  have hstep_eq : 3 * step3 = M := by
    dsimp only [M, step3]; have h3k := w3mul_sub_one (by omega : 1 ≤ k); rw [← h3k]; ring
  have hstep'_eq : 2 ^ (r + 1) * 3 ^ (k - 1) = 2 * step3 := by dsimp only [step3]; rw [pow_succ']; ring
  let F : Fin M → ℝ := fun a =>
    F' ⟨a.val, by rw [hM'_eq]; omega⟩ + F' ⟨a.val + M, by rw [hM'_eq]; omega⟩
  refine ⟨F, ?_, ?_, ?_, ?_⟩
  · intro a; exact add_nonneg (hF'_nn _) (hF'_nn _)
  · have hsum_re : ∑ x : Fin (2 ^ (r + 1) * 3 ^ k), F' x =
        ∑ x : Fin (2 * M), F' ⟨x.val, by rw [hM'_eq]; exact x.isLt⟩ :=
      Fintype.sum_equiv (finCongr hM'_eq) _ _ fun _ => rfl
    rw [hsum_re, sum_fin_double] at hF'_sum
    exact hF'_sum
  · -- Halving at `h < halfM`: combine `h` and `h + halfM` at level `r + 1`!
    intro _ h
    have hh1 := hF'_halve ⟨h.val, by rw [Nat.add_sub_cancel]; exact lt_of_lt_of_le h.isLt (by omega)⟩
    have hh2 := hF'_halve ⟨h.val + halfM, by rw [Nat.add_sub_cancel]; omega⟩
    dsimp only [F]
    have he2 : (⟨2 * h.val + M, by rw [hM'_eq]; omega⟩ : Fin (2 ^ (r + 1) * 3 ^ k)) =
        ⟨2 * (h.val + halfM), by rw [hM'_eq]; omega⟩ := Fin.ext (by dsimp only; omega)
    have hidx : (⟨h.val + halfM + M, by rw [hM'_eq]; omega⟩ : Fin (2 ^ (r + 1) * 3 ^ k)) =
        ⟨h.val + halfM + 2 ^ (r + 1 - 1) * 3 ^ k, by rw [Nat.add_sub_cancel]; rw [hM'_eq]; omega⟩ :=
      Fin.ext (by simp only [Nat.add_sub_cancel]; rfl)
    have hidx0 : (⟨h.val + M, by rw [hM'_eq]; omega⟩ : Fin (2 ^ (r + 1) * 3 ^ k)) =
        ⟨h.val + 2 ^ (r + 1 - 1) * 3 ^ k, by rw [Nat.add_sub_cancel]; rw [hM'_eq]; omega⟩ :=
      Fin.ext (by simp only [Nat.add_sub_cancel]; rfl)
    rw [he2]
    dsimp only at hh1 hh2
    rw [hidx0, hidx]
    linarith [hh1, hh2]
  · -- Odd-step at `b < halfM` with `b % 3 = 2`: sum `b` and `b + halfM` at level `r + 1`!
    intro _ _ b hb
    have h3half : 3 ∣ halfM := by
      dsimp only [halfM]; have : 3 ∣ 3 ^ k := dvd_pow_self 3 (by omega); exact dvd_mul_of_dvd_right this _
    have hb2_mod : (b.val + halfM) % 3 = 2 := by
      rw [Nat.add_mod, Nat.dvd_iff_mod_eq_zero.mp h3half]; omega
    have ho1 := hF'_odd ⟨b.val, by rw [Nat.add_sub_cancel]; omega⟩ hb
    have ho2 := hF'_odd ⟨b.val + halfM, by rw [Nat.add_sub_cancel]; omega⟩ hb2_mod
    dsimp only [F]
    -- Show the 6 RHS indices of `ho1` + `ho2` are an exact permutation of `{u0 + s*step3, u0 + s*step3 + M}`.
    set u0 : ℕ := ((2 * b.val - 1) / 3) % step3
    set u0' : ℕ := ((2 * b.val - 1) / 3) % (2 * step3)
    set u1' : ℕ := ((2 * (b.val + halfM) - 1) / 3) % (2 * step3)
    have hstep_pos : 0 < step3 := Nat.mul_pos (Nat.pow_pos (by decide)) (w3pow_pos _)
    have h2half_div3 : 2 * halfM / 3 = step3 := by omega
    have hu1'_eq : u1' = (u0' + step3) % (2 * step3) := by
      dsimp only [u1', u0']
      have hdiv_add : (2 * (b.val + halfM) - 1) / 3 = (2 * b.val - 1) / 3 + step3 := by
        have hge1 : 1 ≤ 2 * b.val := by omega
        have hrew : 2 * (b.val + halfM) - 1 = (2 * b.val - 1) + 3 * step3 := by omega
        rw [hrew, Nat.add_mul_div_left _ _ (by decide : 0 < 3)]
      rw [hdiv_add, Nat.add_mod, Nat.mod_eq_of_lt (by omega : step3 < 2 * step3)]
    have hu0'_cases : u0' = u0 ∨ u0' = u0 + step3 := by
      dsimp only [u0', u0]
      have hdm := (Nat.div_add_mod ((2 * b.val - 1) / 3) step3).symm
      set q := ((2 * b.val - 1) / 3) / step3
      let q2 := q / 2
      have hq_mod : q % 2 = 0 ∨ q % 2 = 1 := by omega
      rcases hq_mod with hq0 | hq1
      · left
        have hq_eq : q = 2 * q2 := by dsimp only [q2]; omega
        have hrew : (2 * b.val - 1) / 3 = (2 * step3) * q2 + ((2 * b.val - 1) / 3) % step3 := by
          calc (2 * b.val - 1) / 3 = step3 * q + ((2 * b.val - 1) / 3) % step3 := hdm
            _ = step3 * (2 * q2) + ((2 * b.val - 1) / 3) % step3 := by rw [hq_eq]
            _ = _ := by ring
        conv_lhs => rw [hrew]
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by have := Nat.mod_lt ((2 * b.val - 1) / 3) hstep_pos; omega)]
      · right
        have hq_eq : q = 2 * q2 + 1 := by dsimp only [q2]; omega
        have hrew : (2 * b.val - 1) / 3 = (2 * step3) * q2 + (((2 * b.val - 1) / 3) % step3 + step3) := by
          calc (2 * b.val - 1) / 3 = step3 * q + ((2 * b.val - 1) / 3) % step3 := hdm
            _ = step3 * (2 * q2 + 1) + ((2 * b.val - 1) / 3) % step3 := by rw [hq_eq]
            _ = _ := by ring
        conv_lhs => rw [hrew]
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by have := Nat.mod_lt ((2 * b.val - 1) / 3) hstep_pos; omega)]
    have hu0'_lt : u0' < 2 * step3 := Nat.mod_lt _ (by omega)
    have hu1'_lt : u1' < 2 * step3 := Nat.mod_lt _ (by omega)
    have hlhs_match :
        (3 / 2 : ℝ) ^ gamma * (F' ⟨b.val, by rw [hM'_eq]; omega⟩ + F' ⟨b.val + M, by rw [hM'_eq]; omega⟩ +
          (F' ⟨b.val + halfM, by rw [hM'_eq]; omega⟩ + F' ⟨b.val + halfM + M, by rw [hM'_eq]; omega⟩)) =
        (F' ⟨u0', by rw [hM'_eq]; omega⟩ + F' ⟨u0' + 2 * step3, by rw [hM'_eq]; omega⟩ +
          F' ⟨u0' + 2 * (2 * step3), by rw [hM'_eq]; omega⟩) +
        (F' ⟨u1', by rw [hM'_eq]; omega⟩ + F' ⟨u1' + 2 * step3, by rw [hM'_eq]; omega⟩ +
          F' ⟨u1' + 2 * (2 * step3), by rw [hM'_eq]; omega⟩) := by
      have heq_s : 2 ^ (r + 1) * 3 ^ (k - 1) = 2 * step3 := hstep'_eq
      have hm_eq : 2 ^ (r + 1 - 1) * 3 ^ k = M := by simp only [Nat.add_sub_cancel]; rfl
      have h1 : (3 / 2 : ℝ) ^ gamma * (F' ⟨b.val, by rw [hM'_eq]; omega⟩ + F' ⟨b.val + M, by rw [hM'_eq]; omega⟩) =
          F' ⟨u0', by rw [hM'_eq]; omega⟩ + F' ⟨u0' + 2 * step3, by rw [hM'_eq]; omega⟩ +
          F' ⟨u0' + 2 * (2 * step3), by rw [hM'_eq]; omega⟩ := by
        convert ho1 using 2 <;> simp only [heq_s, hm_eq, u0']
      have h2 : (3 / 2 : ℝ) ^ gamma * (F' ⟨b.val + halfM, by rw [hM'_eq]; omega⟩ + F' ⟨b.val + halfM + M, by rw [hM'_eq]; omega⟩) =
          F' ⟨u1', by rw [hM'_eq]; omega⟩ + F' ⟨u1' + 2 * step3, by rw [hM'_eq]; omega⟩ +
          F' ⟨u1' + 2 * (2 * step3), by rw [hM'_eq]; omega⟩ := by
        convert ho2 using 2 <;> simp only [heq_s, hm_eq, u1']
      linarith
    have hu0_lt : u0 < step3 := Nat.mod_lt _ hstep_pos
    rcases hu0'_cases with hcase | hcase
    · have hu1_val : u1' = u0 + step3 := by
        rw [hu1'_eq, hcase, Nat.mod_eq_of_lt (by omega)]
      -- Match each of the 6 `Fin` indices by `Fin.ext (by dsimp only; omega)`!
      have ha0 : (⟨u0', by rw [hM'_eq]; omega⟩ : Fin (2 ^ (r + 1) * 3 ^ k)) = ⟨u0, by rw [hM'_eq]; omega⟩ := Fin.ext hcase
      have ha1 : (⟨u0' + 2 * step3, by rw [hM'_eq]; omega⟩ : Fin (2 ^ (r + 1) * 3 ^ k)) = ⟨u0 + 2 * step3, by rw [hM'_eq]; omega⟩ := Fin.ext (by dsimp only; omega)
      have ha2 : (⟨u0' + 2 * (2 * step3), by rw [hM'_eq]; omega⟩ : Fin (2 ^ (r + 1) * 3 ^ k)) = ⟨u0 + step3 + M, by rw [hM'_eq]; omega⟩ := Fin.ext (by dsimp only; omega)
      have hb0 : (⟨u1', by rw [hM'_eq]; omega⟩ : Fin (2 ^ (r + 1) * 3 ^ k)) = ⟨u0 + step3, by rw [hM'_eq]; omega⟩ := Fin.ext hu1_val
      have hb1 : (⟨u1' + 2 * step3, by rw [hM'_eq]; omega⟩ : Fin (2 ^ (r + 1) * 3 ^ k)) = ⟨u0 + M, by rw [hM'_eq]; omega⟩ := Fin.ext (by dsimp only; omega)
      have hb2 : (⟨u1' + 2 * (2 * step3), by rw [hM'_eq]; omega⟩ : Fin (2 ^ (r + 1) * 3 ^ k)) = ⟨u0 + 2 * step3 + M, by rw [hM'_eq]; omega⟩ := Fin.ext (by dsimp only; omega)
      rw [ha0, ha1, ha2, hb0, hb1, hb2] at hlhs_match
      linarith
    · have hu1_val : u1' = u0 := by
        rw [hu1'_eq, hcase, show u0 + step3 + step3 = u0 + 2 * step3 by ring, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
      have ha0 : (⟨u0', by rw [hM'_eq]; omega⟩ : Fin (2 ^ (r + 1) * 3 ^ k)) = ⟨u0 + step3, by rw [hM'_eq]; omega⟩ := Fin.ext hcase
      have ha1 : (⟨u0' + 2 * step3, by rw [hM'_eq]; omega⟩ : Fin (2 ^ (r + 1) * 3 ^ k)) = ⟨u0 + M, by rw [hM'_eq]; omega⟩ := Fin.ext (by dsimp only; omega)
      have ha2 : (⟨u0' + 2 * (2 * step3), by rw [hM'_eq]; omega⟩ : Fin (2 ^ (r + 1) * 3 ^ k)) = ⟨u0 + 2 * step3 + M, by rw [hM'_eq]; omega⟩ := Fin.ext (by dsimp only; omega)
      have hb0 : (⟨u1', by rw [hM'_eq]; omega⟩ : Fin (2 ^ (r + 1) * 3 ^ k)) = ⟨u0, by rw [hM'_eq]; omega⟩ := Fin.ext hu1_val
      have hb1 : (⟨u1' + 2 * step3, by rw [hM'_eq]; omega⟩ : Fin (2 ^ (r + 1) * 3 ^ k)) = ⟨u0 + 2 * step3, by rw [hM'_eq]; omega⟩ := Fin.ext (by dsimp only; omega)
      have hb2 : (⟨u1' + 2 * (2 * step3), by rw [hM'_eq]; omega⟩ : Fin (2 ^ (r + 1) * 3 ^ k)) = ⟨u0 + step3 + M, by rw [hM'_eq]; omega⟩ := Fin.ext (by dsimp only; omega)
      rw [ha0, ha1, ha2, hb0, hb1, hb2] at hlhs_match
      linarith

/-- **Theorem 5.6(2) — Constructive Lift `r → r + 1`** (with exact `0/0` boundary fallback):
any feasible `F` at `(r, k)` (`r ≥ 1, k ≥ 2`) lifts explicitly to `(r + 1, k)` at the SAME `gamma`! -/
theorem klDualFeasible_lift_succ {r k : ℕ} (hr : 1 ≤ r) (hk : 2 ≤ k) {gamma : ℝ}
    (hF : KLDualFeasible r k gamma) : KLDualFeasible (r + 1) k gamma := by
  let M : ℕ := 2 ^ r * 3 ^ k
  let halfM : ℕ := 2 ^ (r - 1) * 3 ^ k
  let step3 : ℕ := 2 ^ r * 3 ^ (k - 1)
  rcases hF with ⟨F, hF_nn, hF_sum, hF_halve0, hF_odd0⟩
  have hF_halve := hF_halve0 hr
  have hF_odd := hF_odd0 hr (by omega)
  have hM_pos : 0 < M := Nat.mul_pos (Nat.pow_pos (by decide)) (w3pow_pos k)
  have hM_eq : 2 * halfM = M := by
    dsimp only [M, halfM]
    have h2r : 2 * 2 ^ (r - 1) = 2 ^ r := by
      conv_rhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
    rw [← h2r]; ring
  have hM'_eq : 2 ^ (r + 1) * 3 ^ k = 2 * M := by dsimp only [M]; rw [pow_succ']; ring
  have hstep_pos : 0 < step3 := Nat.mul_pos (Nat.pow_pos (by decide)) (w3pow_pos _)
  have hstep_eq : 3 * step3 = M := by
    dsimp only [M, step3]; have h3k := w3mul_sub_one (by omega : 1 ≤ k); rw [← h3k]; ring
  have hstep'_eq : 2 ^ (r + 1) * 3 ^ (k - 1) = 2 * step3 := by dsimp only [step3]; rw [pow_succ']; ring
  have hM_even : M % 2 = 0 := by omega
  have hstep_even : step3 % 2 = 0 := by
    dsimp only [step3]
    have : 2 ∣ 2 ^ r := dvd_pow_self 2 (by omega)
    exact Nat.dvd_iff_mod_eq_zero.mp (dvd_mul_of_dvd_left this _)
  -- Constructive lift `F'` on `Fin (2^(r+1) * 3^k)`.
  let mIdx : ℕ → Fin M := fun u => ⟨((3 * u + 1) / 2) % M, Nat.mod_lt _ hM_pos⟩
  let mOpp : Fin M → Fin M := fun m => ⟨(m.val + halfM) % M, Nat.mod_lt _ hM_pos⟩
  let F' : Fin (2 ^ (r + 1) * 3 ^ k) → ℝ := fun x =>
    if x.val % 2 = 0 then
      (2 : ℝ) ^ (-gamma) * F ⟨(x.val / 2) % M, Nat.mod_lt _ hM_pos⟩
    else
      let m := mIdx x.val
      let D := F m + F (mOpp m)
      if 0 < D then
        F ⟨x.val % M, Nat.mod_lt _ hM_pos⟩ * (F m / D)
      else
        (1 / 2 : ℝ) * F ⟨x.val % M, Nat.mod_lt _ hM_pos⟩
  -- Key property 1: `0 ≤ F' x` everywhere.
  have hF'_nn : ∀ x, 0 ≤ F' x := by
    intro x; dsimp only [F']
    split_ifs with hev hD
    · exact mul_nonneg (le_of_lt (Real.rpow_pos_of_pos (by norm_num) _)) (hF_nn _)
    · exact mul_nonneg (hF_nn _) (div_nonneg (hF_nn _) (le_of_lt hD))
    · exact mul_nonneg (by norm_num) (hF_nn _)
  -- Key property 2: exact fiber sum `F'(a) + F'(a + M) = F(a)` for EVERY `a : Fin M`!
  have hfiber : ∀ a : Fin M,
      F' ⟨a.val, by rw [hM'_eq]; omega⟩ + F' ⟨a.val + M, by rw [hM'_eq]; omega⟩ = F a := by
    intro a
    by_cases ha_ev : a.val % 2 = 0
    · have haM_ev : (a.val + M) % 2 = 0 := by omega
      dsimp only [F']
      simp only [ha_ev, haM_ev, ↓reduceIte]
      set h : ℕ := a.val / 2
      have hh_lt : h < halfM := by omega
      have ha_eq : a = ⟨2 * h, by omega⟩ := Fin.ext (by dsimp only; omega)
      have hd1 : (a.val / 2) % M = h := Nat.mod_eq_of_lt (by omega)
      have hd2 : ((a.val + M) / 2) % M = h + halfM := by
        have : (a.val + M) / 2 = h + halfM := by omega
        rw [this, Nat.mod_eq_of_lt (by omega)]
      have hh := hF_halve ⟨h, hh_lt⟩
      have heq1 : (⟨(a.val / 2) % M, Nat.mod_lt _ hM_pos⟩ : Fin M) = ⟨h, by omega⟩ := Fin.ext hd1
      have heq2 : (⟨((a.val + M) / 2) % M, Nat.mod_lt _ hM_pos⟩ : Fin M) = ⟨h + halfM, by omega⟩ := Fin.ext hd2
      have hFa : F a = F ⟨2 * h, by omega⟩ := congrArg F ha_eq
      rw [heq1, heq2, hFa]
      dsimp only at hh
      linarith
    · have haM_odd : ¬ ((a.val + M) % 2 = 0) := by omega
      dsimp only [F']
      simp only [ha_ev, haM_odd, ↓reduceIte]
      have hmod1 : (⟨a.val % M, Nat.mod_lt _ hM_pos⟩ : Fin M) = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      have hmod2 : (⟨(a.val + M) % M, Nat.mod_lt _ hM_pos⟩ : Fin M) = a :=
        Fin.ext (by dsimp only; rw [Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt])
      have hm_shift : mIdx (a.val + M) = mOpp (mIdx a.val) := by
        apply Fin.ext; dsimp only [mIdx, mOpp]
        have h1 : (3 * (a.val + M) + 1) / 2 = (3 * a.val + 1) / 2 + halfM + M := by omega
        rw [h1, Nat.add_mod_right, Nat.add_mod, Nat.mod_eq_of_lt (by omega : halfM < M)]
      have hm_invol : mOpp (mOpp (mIdx a.val)) = mIdx a.val := by
        apply Fin.ext; dsimp only [mOpp]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc, show halfM + halfM = M by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (mIdx a.val).isLt]
      rw [hmod1, hmod2, hm_shift, hm_invol]
      set m := mIdx a.val
      have hD_comm : F (mOpp m) + F m = F m + F (mOpp m) := add_comm _ _
      rw [hD_comm]
      split_ifs with hD
      · have hne : F m + F (mOpp m) ≠ 0 := ne_of_gt hD
        field_simp [hne]
      · ring
  -- Key property 3: `∑ x, F' x = 1`.
  have hF'_sum : ∑ x : Fin (2 ^ (r + 1) * 3 ^ k), F' x = 1 := by
    have hre : ∑ x : Fin (2 ^ (r + 1) * 3 ^ k), F' x =
        ∑ x : Fin (2 * M), F' ⟨x.val, by rw [hM'_eq]; exact x.isLt⟩ :=
      Fintype.sum_equiv (finCongr hM'_eq) _ _ fun _ => rfl
    rw [hre, sum_fin_double]
    have hc : ∑ a : Fin M, (F' ⟨a.val, by rw [hM'_eq]; omega⟩ + F' ⟨a.val + M, by rw [hM'_eq]; omega⟩) =
        ∑ a : Fin M, F a := Finset.sum_congr rfl fun a _ => hfiber a
    rw [hc, hF_sum]
  -- Key property 4: halving equalities at `r + 1`.
  have hsubM : 2 ^ (r + 1 - 1) * 3 ^ k = M := by simp only [Nat.add_sub_cancel]; rfl
  have hF'_halve : ∀ h : Fin (2 ^ (r + 1 - 1) * 3 ^ k),
      F' ⟨2 * h.val, by have hh : h.val < M := (by rw [← hsubM]; exact h.isLt); rw [hM'_eq]; omega⟩ =
      (2 : ℝ) ^ (-gamma) *
        (F' ⟨h.val, by have hh : h.val < M := (by rw [← hsubM]; exact h.isLt); rw [hM'_eq]; omega⟩ +
         F' ⟨h.val + 2 ^ (r + 1 - 1) * 3 ^ k, by
           have hh : h.val < M := (by rw [← hsubM]; exact h.isLt)
           have : h.val + 2 ^ (r + 1 - 1) * 3 ^ k = h.val + M := congrArg (h.val + ·) hsubM
           rw [this, hM'_eq]; omega⟩) := by
    intro h
    have hh_lt : h.val < M := by rw [← hsubM]; exact h.isLt
    have hfib := hfiber ⟨h.val, hh_lt⟩
    have hev : (2 * h.val) % 2 = 0 := by omega
    have hd : (2 * h.val / 2) % M = h.val := by rw [Nat.mul_div_right _ (by decide), Nat.mod_eq_of_lt hh_lt]
    have hidx : (⟨h.val + 2 ^ (r + 1 - 1) * 3 ^ k, by
        have : h.val + 2 ^ (r + 1 - 1) * 3 ^ k = h.val + M := congrArg (h.val + ·) hsubM
        rw [this, hM'_eq]; omega⟩ : Fin (2 ^ (r + 1) * 3 ^ k)) =
      ⟨h.val + M, by rw [hM'_eq]; omega⟩ :=
      Fin.ext (by dsimp only; exact congrArg (h.val + ·) hsubM)
    rw [hidx, hfib]
    dsimp only [F']
    simp only [hev, ↓reduceIte]
    congr 2; exact Fin.ext hd
  -- Key property 5: odd-step equalities at `r + 1`.
  have hF'_odd : ∀ b : Fin (2 ^ (r + 1 - 1) * 3 ^ k), b.val % 3 = 2 →
      let step3' := 2 ^ (r + 1) * 3 ^ (k - 1)
      let u0' := ((2 * b.val - 1) / 3) % step3'
      (3 / 2 : ℝ) ^ gamma *
        (F' ⟨b.val, by have hb : b.val < M := (by rw [← hsubM]; exact b.isLt); rw [hM'_eq]; omega⟩ +
         F' ⟨b.val + 2 ^ (r + 1 - 1) * 3 ^ k, by
           have hb : b.val < M := (by rw [← hsubM]; exact b.isLt)
           have : b.val + 2 ^ (r + 1 - 1) * 3 ^ k = b.val + M := congrArg (b.val + ·) hsubM
           rw [this, hM'_eq]; omega⟩) =
      F' ⟨u0', by
        have : 0 < step3' := Nat.mul_pos (Nat.pow_pos (by decide)) (w3pow_pos _)
        have hle : step3' ≤ 2 ^ (r + 1) * 3 ^ k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.sub_le k 1))
        exact lt_of_lt_of_le (Nat.mod_lt _ this) hle⟩ +
      F' ⟨u0' + step3', by
        have : 0 < step3' := Nat.mul_pos (Nat.pow_pos (by decide)) (w3pow_pos _)
        have h3 : 3 * step3' ≤ 2 ^ (r + 1) * 3 ^ k := by dsimp only [step3']; rw [hstep'_eq, hM'_eq]; omega
        have hu : u0' < step3' := Nat.mod_lt ((2 * b.val - 1) / 3) this; omega⟩ +
      F' ⟨u0' + 2 * step3', by
        have : 0 < step3' := Nat.mul_pos (Nat.pow_pos (by decide)) (w3pow_pos _)
        have h3 : 3 * step3' ≤ 2 ^ (r + 1) * 3 ^ k := by dsimp only [step3']; rw [hstep'_eq, hM'_eq]; omega
        have hu : u0' < step3' := Nat.mod_lt ((2 * b.val - 1) / 3) this; omega⟩ := by
    intro b hb
    have hb_lt : b.val < M := by rw [← hsubM]; exact b.isLt
    set bFin : Fin M := ⟨b.val, hb_lt⟩
    set b0 : ℕ := b.val % halfM
    have hb0_lt : b0 < halfM := Nat.mod_lt _ (by omega)
    have h3half : 3 ∣ halfM := by
      dsimp only [halfM]; exact dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega)) _
    have hb0_mod3 : b0 % 3 = 2 := by
      dsimp only [b0]; rw [Nat.mod_mod_of_dvd _ h3half]; exact hb
    set step3' : ℕ := 2 ^ (r + 1) * 3 ^ (k - 1)
    set u0' : ℕ := ((2 * b.val - 1) / 3) % step3'
    set u0 : ℕ := ((2 * b0 - 1) / 3) % step3
    have hu0_lt : u0 < step3 := Nat.mod_lt _ hstep_pos
    have hstep3_eq : 3 * step3' = 2 * M := by rw [hstep'_eq]; omega
    -- All 3 preimages `u_j = u0' + j * step3'` are ODD and have the EXACT SAME `mIdx u_j = bFin`!
    have hstep'_even : step3' % 2 = 0 := by rw [hstep'_eq]; omega
    have hu0'_odd : u0' % 2 = 1 := by
      dsimp only [u0']
      have h2dvd : 2 ∣ step3' := Nat.dvd_iff_mod_eq_zero.mpr hstep'_even
      rw [Nat.mod_mod_of_dvd _ h2dvd]
      have h3div : 3 * ((2 * b.val - 1) / 3) = 2 * b.val - 1 := by omega
      omega
    have hm_common : ∀ j : ℕ, mIdx (u0' + j * step3') = bFin := by
      intro j
      apply Fin.ext; dsimp only [mIdx, bFin]
      have h3u0' : 3 * u0' + 1 ≡ 2 * b.val [MOD 2 * M] := by
        have hdm := (Nat.div_add_mod ((2 * b.val - 1) / 3) step3').symm
        have h3div : 3 * ((2 * b.val - 1) / 3) = 2 * b.val - 1 := by omega
        have hrew : 2 * b.val = (2 * M) * (((2 * b.val - 1) / 3) / step3') + (3 * u0' + 1) := by
          calc 2 * b.val = (2 * b.val - 1) + 1 := by omega
            _ = 3 * ((2 * b.val - 1) / 3) + 1 := by omega
            _ = 3 * (step3' * (((2 * b.val - 1) / 3) / step3') + u0') + 1 := by rw [← hdm]
            _ = (3 * step3') * (((2 * b.val - 1) / 3) / step3') + (3 * u0' + 1) := by ring
            _ = _ := by rw [hstep3_eq]
        rw [Nat.ModEq, hrew, Nat.mul_add_mod]
      have h3uj : 3 * (u0' + j * step3') + 1 ≡ 2 * b.val [MOD 2 * M] := by
        have h1 : 3 * (u0' + j * step3') + 1 = (3 * u0' + 1) + j * (2 * M) := by rw [← hstep3_eq]; ring
        rw [Nat.ModEq, h1, Nat.add_mul_mod_self_right]
        exact h3u0'
      have h2div : ((3 * (u0' + j * step3') + 1) / 2) % M = b.val % M := by
        have h2j : (j * step3') % 2 = 0 := by rw [Nat.mul_mod, hstep'_even]; omega
        have hev_lhs : (3 * (u0' + j * step3') + 1) % 2 = 0 := by omega
        have hmod := h3uj
        rw [Nat.ModEq] at hmod
        have h1 : 2 * (((3 * (u0' + j * step3') + 1) / 2) % M) = (3 * (u0' + j * step3') + 1) % (2 * M) := by
          have : 3 * (u0' + j * step3') + 1 = 2 * ((3 * (u0' + j * step3') + 1) / 2) := by omega
          conv_rhs => rw [this]
          rw [Nat.mul_mod_mul_left]
        have h2 : 2 * (b.val % M) = (2 * b.val) % (2 * M) := by rw [Nat.mul_mod_mul_left]
        omega
      rw [h2div, Nat.mod_eq_of_lt hb_lt]
    -- Show `{u0' % M, (u0' + step3') % M, (u0' + 2*step3') % M}` equals `{u0, u0 + step3, u0 + 2*step3}`!
    have hb_cases : b.val = b0 ∨ b.val = b0 + halfM := by
      have hq_lt : b.val / halfM < 2 := Nat.div_lt_of_lt_mul (by omega : b.val < halfM * 2)
      have hdm := Nat.div_add_mod b.val halfM
      rcases hq : b.val / halfM with _ | _ | n
      · left; rw [hq] at hdm; dsimp only [b0]; omega
      · right; rw [hq] at hdm; dsimp only [b0]; omega
      · omega
    have hu0'_mod_step3 : u0' % step3 = u0 := by
      dsimp only [u0', u0]
      have hdvd : step3 ∣ step3' := by rw [hstep'_eq]; exact dvd_mul_left step3 2
      rw [Nat.mod_mod_of_dvd _ hdvd]
      rcases hb_cases with h | h
      · rw [h]
      · rw [h]
        have hge1 : 1 ≤ 2 * b0 := by omega
        have hrew : 2 * (b0 + halfM) - 1 = (2 * b0 - 1) + 3 * step3 := by omega
        rw [hrew, Nat.add_mul_div_left _ _ (by decide : 0 < 3), Nat.add_mod_right]
    have hsum_F_pre :
        F ⟨u0' % M, Nat.mod_lt _ hM_pos⟩ +
        F ⟨(u0' + step3') % M, Nat.mod_lt _ hM_pos⟩ +
        F ⟨(u0' + 2 * step3') % M, Nat.mod_lt _ hM_pos⟩ =
        F ⟨u0, by omega⟩ + F ⟨u0 + step3, by omega⟩ + F ⟨u0 + 2 * step3, by omega⟩ := by
      have hu0'_lt : u0' < 2 * step3 := by rw [← hstep'_eq]; exact Nat.mod_lt _ (by rw [hstep'_eq]; omega)
      have hu0'_cases : u0' = u0 ∨ u0' = u0 + step3 := by
        have hq_lt : u0' / step3 < 2 := Nat.div_lt_of_lt_mul (by omega : u0' < step3 * 2)
        have hdm := Nat.div_add_mod u0' step3
        rw [hu0'_mod_step3] at hdm
        rcases hq : u0' / step3 with _ | _ | n
        · left; rw [hq] at hdm; omega
        · right; rw [hq] at hdm; omega
        · omega
      rcases hu0'_cases with h | h
      · have h0 : u0' % M = u0 := by rw [h, Nat.mod_eq_of_lt (by omega)]
        have h1 : (u0' + step3') % M = u0 + 2 * step3 := by
          rw [h, hstep'_eq, Nat.mod_eq_of_lt (by omega)]
        have h2 : (u0' + 2 * step3') % M = u0 + step3 := by
          rw [h, hstep'_eq, show u0 + 2 * (2 * step3) = (u0 + step3) + M by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have hf0 : (⟨u0' % M, Nat.mod_lt _ hM_pos⟩ : Fin M) = ⟨u0, by omega⟩ := Fin.ext h0
        have hf1 : (⟨(u0' + step3') % M, Nat.mod_lt _ hM_pos⟩ : Fin M) = ⟨u0 + 2 * step3, by omega⟩ := Fin.ext h1
        have hf2 : (⟨(u0' + 2 * step3') % M, Nat.mod_lt _ hM_pos⟩ : Fin M) = ⟨u0 + step3, by omega⟩ := Fin.ext h2
        rw [hf0, hf1, hf2]; ring
      · have h0 : u0' % M = u0 + step3 := by rw [h, Nat.mod_eq_of_lt (by omega)]
        have h1 : (u0' + step3') % M = u0 := by
          rw [h, hstep'_eq, show u0 + step3 + 2 * step3 = u0 + M by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have h2 : (u0' + 2 * step3') % M = u0 + 2 * step3 := by
          rw [h, hstep'_eq, show u0 + step3 + 2 * (2 * step3) = (u0 + 2 * step3) + M by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have hf0 : (⟨u0' % M, Nat.mod_lt _ hM_pos⟩ : Fin M) = ⟨u0 + step3, by omega⟩ := Fin.ext h0
        have hf1 : (⟨(u0' + step3') % M, Nat.mod_lt _ hM_pos⟩ : Fin M) = ⟨u0, by omega⟩ := Fin.ext h1
        have hf2 : (⟨(u0' + 2 * step3') % M, Nat.mod_lt _ hM_pos⟩ : Fin M) = ⟨u0 + 2 * step3, by omega⟩ := Fin.ext h2
        rw [hf0, hf1, hf2]; ring
    -- Relate `F bFin + F (mOpp bFin)` to `F b0 + F (b0 + halfM)`.
    have hD_eq : F bFin + F (mOpp bFin) =
        F ⟨b0, by omega⟩ + F ⟨b0 + halfM, by omega⟩ := by
      rcases hb_cases with h | h
      · have h1 : bFin = ⟨b0, by omega⟩ := Fin.ext h
        have h2 : mOpp bFin = ⟨b0 + halfM, by omega⟩ := by
          apply Fin.ext; dsimp only [mOpp, bFin]; rw [h, Nat.mod_eq_of_lt (by omega)]
        rw [h2, h1]
      · have h1 : bFin = ⟨b0 + halfM, by omega⟩ := Fin.ext h
        have h2 : mOpp bFin = ⟨b0, by omega⟩ := by
          apply Fin.ext; dsimp only [mOpp, bFin]
          rw [h, add_assoc, show halfM + halfM = M by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [h2, h1, add_comm]
    -- Apply `hF_odd` at `b0`, combine with `hfiber bFin`, and finish both `0 < D` and `D = 0` cases!
    have hodd0 := hF_odd ⟨b0, hb0_lt⟩ hb0_mod3
    have hlhs_fib :
        F' ⟨b.val, by rw [hM'_eq]; omega⟩ +
        F' ⟨b.val + 2 ^ (r + 1 - 1) * 3 ^ k, by
          have : b.val + 2 ^ (r + 1 - 1) * 3 ^ k = b.val + M := congrArg (b.val + ·) hsubM
          rw [this, hM'_eq]; omega⟩ = F bFin := by
      have hidx : (⟨b.val + 2 ^ (r + 1 - 1) * 3 ^ k, by
          have : b.val + 2 ^ (r + 1 - 1) * 3 ^ k = b.val + M := congrArg (b.val + ·) hsubM
          rw [this, hM'_eq]; omega⟩ : Fin (2 ^ (r + 1) * 3 ^ k)) =
        ⟨b.val + M, by rw [hM'_eq]; omega⟩ :=
        Fin.ext (by dsimp only; exact congrArg (b.val + ·) hsubM)
      rw [hidx]; exact hfiber bFin
    dsimp only
    rw [hlhs_fib]
    have hF'_eval : ∀ j : ℕ, (hj : u0' + j * step3' < 2 ^ (r + 1) * 3 ^ k) →
        F' ⟨u0' + j * step3', hj⟩ =
          if 0 < F bFin + F (mOpp bFin) then
            F ⟨(u0' + j * step3') % M, Nat.mod_lt _ hM_pos⟩ * (F bFin / (F bFin + F (mOpp bFin)))
          else
            (1 / 2 : ℝ) * F ⟨(u0' + j * step3') % M, Nat.mod_lt _ hM_pos⟩ := by
      intro j hj
      have h2j : (j * step3') % 2 = 0 := by rw [Nat.mul_mod, hstep'_even]; omega
      have hodd_j : ¬ ((u0' + j * step3') % 2 = 0) := by omega
      dsimp only [F']
      simp only [hodd_j, ↓reduceIte, hm_common j]
    have h0 := hF'_eval 0 (by rw [zero_mul, add_zero, hM'_eq]; have : u0' < step3' := Nat.mod_lt _ (by rw [hstep'_eq]; omega); rw [hstep'_eq] at this; omega)
    have h1 := hF'_eval 1 (by rw [one_mul, hM'_eq]; have : u0' < step3' := Nat.mod_lt _ (by rw [hstep'_eq]; omega); rw [hstep'_eq] at this ⊢; omega)
    have h2 := hF'_eval 2 (by rw [hM'_eq]; have : u0' < step3' := Nat.mod_lt _ (by rw [hstep'_eq]; omega); rw [hstep'_eq] at this ⊢; omega)
    simp only [zero_mul, add_zero, one_mul] at h0 h1
    rw [h0, h1, h2]
    split_ifs with hD
    · rw [← add_mul, ← add_mul, hsum_F_pre, ← hodd0, ← hD_eq]
      have hDne : F bFin + F (mOpp bFin) ≠ 0 := ne_of_gt hD
      field_simp [hDne]
    · have hD0 : F bFin + F (mOpp bFin) = 0 := le_antisymm (not_lt.mp hD) (add_nonneg (hF_nn _) (hF_nn _))
      have hb0_zero : F bFin = 0 := by linarith [hF_nn bFin, hF_nn (mOpp bFin)]
      rw [← mul_add, ← mul_add, hsum_F_pre, ← hodd0, ← hD_eq, hD0, hb0_zero]
      ring
  exact ⟨F', hF'_nn, hF'_sum, fun _ => hF'_halve, fun _ _ => hF'_odd⟩

/-- **Theorem 5.6(3) — Full `mod 2^r` Collapse Equivalence (`γ_{r, k} = γ_{1, k}`)**:
for EVERY `r ≥ 1`, EVERY `k ≥ 2`, and EVERY `gamma : ℝ`:
`KLDualFeasible r k gamma ↔ KLDualFeasible 1 k gamma`! -/
theorem klDualFeasible_iff_one {r k : ℕ} (hr : 1 ≤ r) (hk : 2 ≤ k) (gamma : ℝ) :
    KLDualFeasible r k gamma ↔ KLDualFeasible 1 k gamma := by
  obtain ⟨d, rfl⟩ : ∃ d, r = d + 1 := ⟨r - 1, by omega⟩
  clear hr
  induction d with
  | zero => exact Iff.rfl
  | succ m ih =>
    have hstep : KLDualFeasible (m + 2) k gamma ↔ KLDualFeasible (m + 1) k gamma :=
      ⟨klDualFeasible_proj_succ (by omega) hk, klDualFeasible_lift_succ (by omega) hk⟩
    exact hstep.trans ih

end ModTwoPowCollapse

/-!
## 7. Exact `L^(-q)` Jensen–Hölder Minimax Duality Barrier & `m = 7` Sparse-Resolvent Soundness Engine
-/

/-- Abstract Jensen `L^(-q)` closure matrix `J_{m, q, v}` associated to any nonnegative kernel
`K : Fin (3^m) × Fin (3^(m-1)) → ℝ` (`K v > 0`), acting on `Fin (3^(m-1)) → ℝ`. -/
noncomputable def jensenClosureOp {m : ℕ} (hm : 1 ≤ m) (K : Fin (3 ^ m) → Fin (3 ^ (m - 1)) → ℝ)
    (q : ℝ) (v u : Fin (3 ^ (m - 1)) → ℝ) (r : Fin (3 ^ (m - 1))) : ℝ :=
  ∑ s : Fin 3,
    let i : Fin (3 ^ m) := ⟨r.val + s.val * 3 ^ (m - 1), by
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      have hr : r.val < 3 ^ m' := by simpa only [Nat.add_sub_cancel] using r.isLt
      simp only [Nat.add_sub_cancel]; rw [pow_succ']
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right hr _) (by
        have h1 : 3 ^ m' + s.val * 3 ^ m' = (s.val + 1) * 3 ^ m' := by ring
        rw [h1]; exact Nat.mul_le_mul_right _ s.isLt)⟩
    (∑ r' : Fin (3 ^ (m - 1)), K i r' * v r') ^ (-(1 + q)) *
      ∑ r' : Fin (3 ^ (m - 1)), K i r' * (v r') ^ (1 + q) * u r'

/-- Associated `L^(-q)` power-mean operator `(M_{m, q} w)(r) = (∑_{s=0}^2 ((K w)(r + s*3^(m-1)))^(-q))^(-1/q)`. -/
noncomputable def powerMeanOp {m : ℕ} (hm : 1 ≤ m) (K : Fin (3 ^ m) → Fin (3 ^ (m - 1)) → ℝ)
    (q : ℝ) (w : Fin (3 ^ (m - 1)) → ℝ) (r : Fin (3 ^ (m - 1))) : ℝ :=
  (∑ s : Fin 3,
    let i : Fin (3 ^ m) := ⟨r.val + s.val * 3 ^ (m - 1), by
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      have hr : r.val < 3 ^ m' := by simpa only [Nat.add_sub_cancel] using r.isLt
      simp only [Nat.add_sub_cancel]; rw [pow_succ']
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right hr _) (by
        have h1 : 3 ^ m' + s.val * 3 ^ m' = (s.val + 1) * 3 ^ m' := by ring
        rw [h1]; exact Nat.mul_le_mul_right _ s.isLt)⟩
    (∑ r' : Fin (3 ^ (m - 1)), K i r' * w r') ^ (-q)) ^ (-(1 / q))

section MinimaxDualityAndSparseResolvent

/-- Elementary finite-sum Hölder inequality via `Real.young_inequality_of_nonneg` (zero `NNReal`!). -/
private theorem finset_holder_young {ι : Type*} (s : Finset ι) {p q' : ℝ}
    (hp : 1 < p) (hq : 1 < q') (hpq : 1 / p + 1 / q' = 1)
    {a b : ι → ℝ} (ha : ∀ x ∈ s, 0 ≤ a x) (hb : ∀ x ∈ s, 0 ≤ b x)
    (hA : 0 < ∑ x ∈ s, (a x) ^ p) (hB : 0 < ∑ x ∈ s, (b x) ^ q') :
    ∑ x ∈ s, a x * b x ≤ (∑ x ∈ s, (a x) ^ p) ^ (1 / p) * (∑ x ∈ s, (b x) ^ q') ^ (1 / q') := by
  set A : ℝ := ∑ x ∈ s, (a x) ^ p
  set B : ℝ := ∑ x ∈ s, (b x) ^ q'
  have hAp : 0 < A ^ (1 / p) := Real.rpow_pos_of_pos hA _
  have hBq : 0 < B ^ (1 / q') := Real.rpow_pos_of_pos hB _
  have hconj : p.HolderConjugate q' := Real.holderConjugate_iff.mpr ⟨hp, by simpa only [one_div] using hpq⟩
  have hpt : ∀ x ∈ s,
      (a x / A ^ (1 / p)) * (b x / B ^ (1 / q')) ≤
        (a x / A ^ (1 / p)) ^ p / p + (b x / B ^ (1 / q')) ^ q' / q' := fun x hx =>
    Real.young_inequality_of_nonneg (div_nonneg (ha x hx) (le_of_lt hAp))
      (div_nonneg (hb x hx) (le_of_lt hBq)) hconj
  have hsum := Finset.sum_le_sum hpt
  rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div] at hsum
  have hnormA : ∑ x ∈ s, (a x / A ^ (1 / p)) ^ p = 1 := by
    have hrew : ∀ x ∈ s, (a x / A ^ (1 / p)) ^ p = (a x) ^ p / A := by
      intro x hx
      rw [Real.div_rpow (ha x hx) (le_of_lt hAp), ← Real.rpow_mul (le_of_lt hA),
          one_div_mul_cancel (by linarith : p ≠ 0), Real.rpow_one]
    rw [Finset.sum_congr rfl hrew, ← Finset.sum_div]
    exact div_self (ne_of_gt hA)
  have hnormB : ∑ x ∈ s, (b x / B ^ (1 / q')) ^ q' = 1 := by
    have hrew : ∀ x ∈ s, (b x / B ^ (1 / q')) ^ q' = (b x) ^ q' / B := by
      intro x hx
      rw [Real.div_rpow (hb x hx) (le_of_lt hBq), ← Real.rpow_mul (le_of_lt hB),
          one_div_mul_cancel (by linarith : q' ≠ 0), Real.rpow_one]
    rw [Finset.sum_congr rfl hrew, ← Finset.sum_div]
    exact div_self (ne_of_gt hB)
  rw [hnormA, hnormB, hpq] at hsum
  have hscale : ∑ x ∈ s, (a x / A ^ (1 / p)) * (b x / B ^ (1 / q')) =
      (∑ x ∈ s, a x * b x) / (A ^ (1 / p) * B ^ (1 / q')) := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl; intro x _; ring
  rw [hscale, div_le_one (mul_pos hAp hBq)] at hsum
  exact hsum

/-- **Theorem 5.7A — Exact 6-Line `L^(-q)` Jensen–Hölder Minimax Duality Theorem**:
for EVERY `m ≥ 1`, EVERY nonnegative kernel `K` with strictly positive row sums on positive vectors,
EVERY `q > 0`, and ALL strictly positive `v, w : Fin (3^(m-1)) → (0, ∞)`:
`(J_{m, q, v} (w^(-q))) r ≥ ((M_{m, q} w) r)^(-q) = (J_{m, q, w} (w^(-q))) r`! -/
theorem jensen_holder_minimax_duality {m : ℕ} (hm : 1 ≤ m)
    (K : Fin (3 ^ m) → Fin (3 ^ (m - 1)) → ℝ)
    (hK_nn : ∀ i r', 0 ≤ K i r')
    (hK_pos : ∀ i, ∃ r', 0 < K i r')
    {q : ℝ} (hq : 0 < q)
    {v w : Fin (3 ^ (m - 1)) → ℝ} (hv : ∀ r', 0 < v r') (hw : ∀ r', 0 < w r')
    (r : Fin (3 ^ (m - 1))) :
    (powerMeanOp hm K q w r) ^ (-q) ≤
      jensenClosureOp hm K q v (fun r' => (w r') ^ (-q)) r ∧
    jensenClosureOp hm K q w (fun r' => (w r') ^ (-q)) r = (powerMeanOp hm K q w r) ^ (-q) := by
  have hrow_pos : ∀ (i : Fin (3 ^ m)) (u : Fin (3 ^ (m - 1)) → ℝ), (∀ r', 0 < u r') →
      0 < ∑ r' : Fin (3 ^ (m - 1)), K i r' * u r' := by
    intro i u hu
    obtain ⟨r0, hr0⟩ := hK_pos i
    exact lt_of_lt_of_le (mul_pos hr0 (hu r0))
      (Finset.single_le_sum (fun r' _ => mul_nonneg (hK_nn i r') (le_of_lt (hu r'))) (Finset.mem_univ r0))
  have hpm_eq : (powerMeanOp hm K q w r) ^ (-q) =
      ∑ s : Fin 3,
        let i : Fin (3 ^ m) := ⟨r.val + s.val * 3 ^ (m - 1), by
          obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
          simp only [Nat.add_sub_cancel]; rw [pow_succ']; exact nat_add_mul_lt r.isLt s.isLt⟩
        (∑ r' : Fin (3 ^ (m - 1)), K i r' * w r') ^ (-q) := by
    unfold powerMeanOp
    have hsum_pos : 0 < ∑ s : Fin 3,
        (∑ r' : Fin (3 ^ (m - 1)), K ⟨r.val + s.val * 3 ^ (m - 1), by
          obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
          simp only [Nat.add_sub_cancel]; rw [pow_succ']; exact nat_add_mul_lt r.isLt s.isLt⟩ r' * w r') ^ (-q) :=
      Finset.sum_pos (fun s _ => Real.rpow_pos_of_pos (hrow_pos ⟨r.val + s.val * 3 ^ (m - 1), by
          obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
          simp only [Nat.add_sub_cancel]; rw [pow_succ']; exact nat_add_mul_lt r.isLt s.isLt⟩ w hw) (-q))
        Finset.univ_nonempty
    rw [← Real.rpow_mul (le_of_lt hsum_pos)]
    have hexp : -(1 / q) * (-q) = 1 := by field_simp [ne_of_gt hq]
    rw [hexp, Real.rpow_one]
  constructor
  · rw [hpm_eq]
    unfold jensenClosureOp
    apply Finset.sum_le_sum
    intro s _
    set i : Fin (3 ^ m) := ⟨r.val + s.val * 3 ^ (m - 1), by
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      simp only [Nat.add_sub_cancel]; rw [pow_succ']; exact nat_add_mul_lt r.isLt s.isLt⟩
    set p1 : ℝ := (1 + q) / q
    set p2 : ℝ := 1 + q
    have hp1 : 1 < p1 := by dsimp only [p1]; rw [one_lt_div hq]; linarith
    have hp2 : 1 < p2 := by dsimp only [p2]; linarith
    have hpq : 1 / p1 + 1 / p2 = 1 := by
      dsimp only [p1, p2]
      have h1q : 1 + q ≠ 0 := by linarith
      field_simp [ne_of_gt hq, h1q]; ring
    let a : Fin (3 ^ (m - 1)) → ℝ := fun r' => (K i r' * w r') ^ (1 / p1)
    let b : Fin (3 ^ (m - 1)) → ℝ := fun r' => (K i r' * (v r') ^ (1 + q) * (w r') ^ (-q)) ^ (1 / p2)
    have ha_nn : ∀ r' ∈ Finset.univ, 0 ≤ a r' := fun r' _ => Real.rpow_nonneg (mul_nonneg (hK_nn i r') (le_of_lt (hw r'))) _
    have hb_nn : ∀ r' ∈ Finset.univ, 0 ≤ b r' := fun r' _ =>
      Real.rpow_nonneg (mul_nonneg (mul_nonneg (hK_nn i r') (Real.rpow_nonneg (le_of_lt (hv r')) _))
        (Real.rpow_nonneg (le_of_lt (hw r')) _)) _
    have ha_pow : ∀ r' : Fin (3 ^ (m - 1)), (a r') ^ p1 = K i r' * w r' := fun r' => by
      dsimp only [a]; rw [← Real.rpow_mul (mul_nonneg (hK_nn i r') (le_of_lt (hw r'))),
        one_div_mul_cancel (by linarith), Real.rpow_one]
    have hb_pow : ∀ r' : Fin (3 ^ (m - 1)), (b r') ^ p2 = K i r' * (v r') ^ (1 + q) * (w r') ^ (-q) := fun r' => by
      dsimp only [b]
      rw [← Real.rpow_mul (mul_nonneg (mul_nonneg (hK_nn i r') (Real.rpow_nonneg (le_of_lt (hv r')) _))
        (Real.rpow_nonneg (le_of_lt (hw r')) _)),
        one_div_mul_cancel (by linarith), Real.rpow_one]
    have hab : ∀ r' : Fin (3 ^ (m - 1)), a r' * b r' = K i r' * v r' := by
      intro r'
      have hK := hK_nn i r'
      have hv' := hv r'
      have hw' := hw r'
      dsimp only [a, b]
      rw [Real.mul_rpow hK (le_of_lt hw'),
          Real.mul_rpow (mul_nonneg hK (Real.rpow_nonneg (le_of_lt hv') _)) (Real.rpow_nonneg (le_of_lt hw') _),
          Real.mul_rpow hK (Real.rpow_nonneg (le_of_lt hv') _),
          ← Real.rpow_mul (le_of_lt hv'), ← Real.rpow_mul (le_of_lt hw')]
      have h1q : 1 + q ≠ 0 := by linarith
      have he1 : (1 + q) * (1 / p2) = 1 := by dsimp only [p2]; field_simp [h1q]
      have he2 : (-q) * (1 / p2) = -(1 / p1) := by dsimp only [p1, p2]; field_simp [ne_of_gt hq, h1q]
      rw [he1, he2, Real.rpow_one]
      have hK_comb : (K i r') ^ (1 / p1) * (K i r') ^ (1 / p2) = K i r' := by
        by_cases hK0 : K i r' = 0
        · rw [hK0, Real.zero_rpow (by positivity), zero_mul]
        · rw [← Real.rpow_add (lt_of_le_of_ne hK (Ne.symm hK0)), hpq, Real.rpow_one]
      have hw_comb : (w r') ^ (1 / p1) * (w r') ^ (-(1 / p1)) = 1 := by
        rw [← Real.rpow_add hw', add_neg_cancel, Real.rpow_zero]
      calc (K i r') ^ (1 / p1) * (w r') ^ (1 / p1) * ((K i r') ^ (1 / p2) * v r' * (w r') ^ (-(1 / p1)))
          = ((K i r') ^ (1 / p1) * (K i r') ^ (1 / p2)) * ((w r') ^ (1 / p1) * (w r') ^ (-(1 / p1))) * v r' := by ring
        _ = K i r' * 1 * v r' := by rw [hK_comb, hw_comb]
        _ = K i r' * v r' := by ring
    have hA_pos : 0 < ∑ r' : Fin (3 ^ (m - 1)), (a r') ^ p1 := by
      simp_rw [ha_pow]; exact hrow_pos i w hw
    have hB_pos : 0 < ∑ r' : Fin (3 ^ (m - 1)), (b r') ^ p2 := by
      simp_rw [hb_pow, mul_assoc]
      exact hrow_pos i (fun r' => (v r') ^ (1 + q) * (w r') ^ (-q))
        (fun r' => mul_pos (Real.rpow_pos_of_pos (hv r') _) (Real.rpow_pos_of_pos (hw r') _))
    have hhold := finset_holder_young Finset.univ hp1 hp2 hpq ha_nn hb_nn hA_pos hB_pos
    simp_rw [hab, ha_pow, hb_pow] at hhold
    set Kv : ℝ := ∑ r' : Fin (3 ^ (m - 1)), K i r' * v r'
    set Kw : ℝ := ∑ r' : Fin (3 ^ (m - 1)), K i r' * w r'
    set S : ℝ := ∑ r' : Fin (3 ^ (m - 1)), K i r' * (v r') ^ (1 + q) * (w r') ^ (-q)
    have hKv_pos : 0 < Kv := hrow_pos i v hv
    have hKw_pos : 0 < Kw := hrow_pos i w hw
    have hS_pos : 0 < S := by
      simpa only [hb_pow] using hB_pos
    -- Raise `Kv ≤ Kw^(1/p1) * S^(1/p2)` to power `p2 = 1 + q` and divide by `Kv^(1+q) * Kw^q`!
    have hpow := Real.rpow_le_rpow (le_of_lt hKv_pos) hhold (le_of_lt (by linarith : 0 < p2))
    have h1q' : 1 + q ≠ 0 := by linarith
    rw [Real.mul_rpow (Real.rpow_nonneg (le_of_lt hKw_pos) _) (Real.rpow_nonneg (le_of_lt hS_pos) _),
        ← Real.rpow_mul (le_of_lt hKw_pos), ← Real.rpow_mul (le_of_lt hS_pos),
        one_div_mul_cancel (by linarith : p2 ≠ 0), Real.rpow_one,
        show (1 / p1) * p2 = q by dsimp only [p1, p2]; field_simp [ne_of_gt hq, h1q']] at hpow
    have hmul_inv := mul_le_mul_of_nonneg_left hpow
      (mul_nonneg (Real.rpow_nonneg (le_of_lt hKv_pos) (-(1 + q))) (Real.rpow_nonneg (le_of_lt hKw_pos) (-q)))
    have hL : Kv ^ (-(1 + q)) * Kw ^ (-q) * Kv ^ (1 + q) = Kw ^ (-q) := by
      have : Kv ^ (-(1 + q)) * Kv ^ (1 + q) = 1 := by
        rw [← Real.rpow_add hKv_pos, neg_add_cancel, Real.rpow_zero]
      calc Kv ^ (-(1 + q)) * Kw ^ (-q) * Kv ^ (1 + q) = (Kv ^ (-(1 + q)) * Kv ^ (1 + q)) * Kw ^ (-q) := by ring
        _ = Kw ^ (-q) := by rw [this, one_mul]
    have hR : Kv ^ (-(1 + q)) * Kw ^ (-q) * (Kw ^ q * S) = Kv ^ (-(1 + q)) * S := by
      have : Kw ^ (-q) * Kw ^ q = 1 := by
        rw [← Real.rpow_add hKw_pos, neg_add_cancel, Real.rpow_zero]
      calc Kv ^ (-(1 + q)) * Kw ^ (-q) * (Kw ^ q * S) = Kv ^ (-(1 + q)) * (Kw ^ (-q) * Kw ^ q) * S := by ring
        _ = Kv ^ (-(1 + q)) * S := by rw [this, mul_one]
    dsimp only [p2] at hmul_inv
    rw [hL, hR] at hmul_inv
    exact hmul_inv
  · rw [hpm_eq]
    unfold jensenClosureOp
    apply Finset.sum_congr rfl; intro s _
    dsimp only
    set i : Fin (3 ^ m) := ⟨r.val + s.val * 3 ^ (m - 1), by
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      simp only [Nat.add_sub_cancel]; rw [pow_succ']; exact nat_add_mul_lt r.isLt s.isLt⟩
    have hsimp : ∑ r' : Fin (3 ^ (m - 1)), K i r' * (w r') ^ (1 + q) * (w r') ^ (-q) =
        ∑ r' : Fin (3 ^ (m - 1)), K i r' * w r' := by
      apply Finset.sum_congr rfl; intro r' _
      rw [mul_assoc, ← Real.rpow_add (hw r'), show 1 + q + -q = 1 by ring, Real.rpow_one]
    rw [hsimp, ← Real.rpow_add_one (ne_of_gt (hrow_pos i w hw))]
    congr 1; ring

/-- **Corollary 5.7B — Exact Minimax Ceiling Barrier (`γ < γ_{m+1}` strictly)**:
if `J_{m, q, v} u ≤ u` for ANY `q > 0` and positive `v, u > 0`, then setting `w := u^(-1/q) > 0`
yields a **strict** fiber-minimum sub-eigenvector `∀ r s, w r < (K w)(r + s * 3^(m-1))`! -/
theorem jensen_closure_implies_strict_min_subeig {m : ℕ} (hm : 1 ≤ m)
    (K : Fin (3 ^ m) → Fin (3 ^ (m - 1)) → ℝ)
    (hK_nn : ∀ i r', 0 ≤ K i r')
    (hK_pos : ∀ i, ∃ r', 0 < K i r')
    {q : ℝ} (hq : 0 < q)
    {v u : Fin (3 ^ (m - 1)) → ℝ} (hv : ∀ r', 0 < v r') (hu : ∀ r', 0 < u r')
    (hsub : ∀ r, jensenClosureOp hm K q v u r ≤ u r) :
    let w := fun r' => (u r') ^ (-(1 / q))
    (∀ r', 0 < w r') ∧
    ∀ (r : Fin (3 ^ (m - 1))) (s : Fin 3),
      w r < ∑ r' : Fin (3 ^ (m - 1)),
        K ⟨r.val + s.val * 3 ^ (m - 1), by
          obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
          have hr : r.val < 3 ^ m' := by simpa only [Nat.add_sub_cancel] using r.isLt
          simp only [Nat.add_sub_cancel]; rw [pow_succ']
          exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right hr _) (by
            have h1 : 3 ^ m' + s.val * 3 ^ m' = (s.val + 1) * 3 ^ m' := by ring
            rw [h1]; exact Nat.mul_le_mul_right _ s.isLt)⟩ r' * w r' := by
  intro w
  have hw_pos : ∀ r', 0 < w r' := fun r' => Real.rpow_pos_of_pos (hu r') _
  have hw_inv : (fun r' => (w r') ^ (-q)) = u := by
    funext r'; dsimp only [w]
    rw [← Real.rpow_mul (le_of_lt (hu r')), show -(1 / q) * (-q) = 1 by field_simp [ne_of_gt hq], Real.rpow_one]
  refine ⟨hw_pos, fun r s => ?_⟩
  have hdual := (jensen_holder_minimax_duality hm K hK_nn hK_pos hq hv hw_pos r).1
  rw [hw_inv] at hdual
  have hle_u : (powerMeanOp hm K q w r) ^ (-q) ≤ u r := le_trans hdual (hsub r)
  have hrow_pos : ∀ s' : Fin 3,
      0 < ∑ r' : Fin (3 ^ (m - 1)),
        K ⟨r.val + s'.val * 3 ^ (m - 1), by
          obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
          simp only [Nat.add_sub_cancel]; rw [pow_succ']; exact nat_add_mul_lt r.isLt s'.isLt⟩ r' * w r' := by
    intro s'
    set i' : Fin (3 ^ m) := ⟨r.val + s'.val * 3 ^ (m - 1), by
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      simp only [Nat.add_sub_cancel]; rw [pow_succ']; exact nat_add_mul_lt r.isLt s'.isLt⟩
    obtain ⟨r0, hr0⟩ := hK_pos i'
    exact lt_of_lt_of_le (mul_pos hr0 (hw_pos r0))
      (Finset.single_le_sum (fun r' _ => mul_nonneg (hK_nn i' r') (le_of_lt (hw_pos r'))) (Finset.mem_univ r0))
  -- Strict inequality `(K w)(i_s)^(-q) < ∑_{s'=0}^2 (K w)(i_{s'})^(-q) = (powerMeanOp K q w r)^(-q) ≤ u r`!
  have hpm_eq : (powerMeanOp hm K q w r) ^ (-q) =
      ∑ s' : Fin 3,
        (∑ r' : Fin (3 ^ (m - 1)),
          K ⟨r.val + s'.val * 3 ^ (m - 1), by
            obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
            simp only [Nat.add_sub_cancel]; rw [pow_succ']; exact nat_add_mul_lt r.isLt s'.isLt⟩ r' * w r') ^ (-q) := by
    unfold powerMeanOp
    have hsp : 0 < ∑ s' : Fin 3,
        (∑ r' : Fin (3 ^ (m - 1)), K ⟨r.val + s'.val * 3 ^ (m - 1), by
          obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
          simp only [Nat.add_sub_cancel]; rw [pow_succ']; exact nat_add_mul_lt r.isLt s'.isLt⟩ r' * w r') ^ (-q) :=
      Finset.sum_pos (fun s' _ => Real.rpow_pos_of_pos (hrow_pos s') _) Finset.univ_nonempty
    rw [← Real.rpow_mul (le_of_lt hsp), show -(1 / q) * (-q) = 1 by field_simp [ne_of_gt hq], Real.rpow_one]
  set f : Fin 3 → ℝ := fun s' =>
    (∑ r' : Fin (3 ^ (m - 1)),
      K ⟨r.val + s'.val * 3 ^ (m - 1), by
        obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        simp only [Nat.add_sub_cancel]; rw [pow_succ']; exact nat_add_mul_lt r.isLt s'.isLt⟩ r' * w r') ^ (-q)
  have hf_pos : ∀ s' : Fin 3, 0 < f s' := fun s' => Real.rpow_pos_of_pos (hrow_pos s') _
  have hstrict_sum : f s < ∑ s' : Fin 3, f s' := by
    rw [Fin.sum_univ_three]
    fin_cases s
    · change f 0 < f 0 + f 1 + f 2; linarith [hf_pos 0, hf_pos 1, hf_pos 2]
    · change f 1 < f 0 + f 1 + f 2; linarith [hf_pos 0, hf_pos 1, hf_pos 2]
    · change f 2 < f 0 + f 1 + f 2; linarith [hf_pos 0, hf_pos 1, hf_pos 2]
  have hlt_u : f s < u r := lt_of_lt_of_le (by rwa [← hpm_eq] at hstrict_sum) hle_u
  -- Raise both sides to power `-(1/q) < 0` (strictly order-reversing!).
  have hrev := Real.rpow_lt_rpow_of_neg (hf_pos s) hlt_u (show -(1 / q) < 0 by linarith [one_div_pos.mpr hq])
  have hlhs_cancel : (f s) ^ (-(1 / q)) =
      ∑ r' : Fin (3 ^ (m - 1)),
        K ⟨r.val + s.val * 3 ^ (m - 1), by
          obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
          simp only [Nat.add_sub_cancel]; rw [pow_succ']; exact nat_add_mul_lt r.isLt s.isLt⟩ r' * w r' := by
    dsimp only [f]
    rw [← Real.rpow_mul (le_of_lt (hrow_pos s)),
        show (-q) * -(1 / q) = 1 by field_simp [ne_of_gt hq], Real.rpow_one]
  rw [hlhs_cancel] at hrev
  exact hrev

/-- Uniqueness of the `taoResolventLam` fixed-point equation `f i - lam^(-2) * f (next4 i) = b i`. -/
private theorem taoResolventLam_unique {lam : ℝ} (hlam : 1 < lam) {k : ℕ} (hk : 1 ≤ k)
    (f g : Fin (3 ^ (k - 1)) → ℝ)
    (heq : ∀ i, f i - lam ^ (-2 : ℝ) * f (taoNext4 k i) = g i - lam ^ (-2 : ℝ) * g (taoNext4 k i)) :
    f = g := by
  have hlam_pos : 0 < lam := lt_trans zero_lt_one hlam
  have hw4_pos : 0 < lam ^ (-2 : ℝ) := Real.rpow_pos_of_pos hlam_pos _
  have hw4_lt1 : lam ^ (-2 : ℝ) < 1 := by
    calc lam ^ (-2 : ℝ) < lam ^ (0 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt hlam (by norm_num)
      _ = 1 := Real.rpow_zero lam
  let d : Fin (3 ^ (k - 1)) → ℝ := fun i => f i - g i
  have hd_step : ∀ i, d i = lam ^ (-2 : ℝ) * d (taoNext4 k i) := fun i => by
    dsimp only [d]; linarith [heq i]
  have hd_iter : ∀ (t : ℕ) (i : Fin (3 ^ (k - 1))), d i = (lam ^ (-2 : ℝ)) ^ t * d (((taoNext4 k)^[t]) i) := by
    intro t; induction t with
    | zero => intro i; simp
    | succ t ih =>
      intro i
      rw [hd_step i, ih (taoNext4 k i), Function.iterate_succ_apply, pow_succ']; ring
  funext i
  have hP := hd_iter (3 ^ (k - 1)) i
  rw [taoNext4_iterate_period hk i] at hP
  have hlt1 : (lam ^ (-2 : ℝ)) ^ (3 ^ (k - 1)) < 1 :=
    pow_lt_one₀ (le_of_lt hw4_pos) hw4_lt1 (ne_of_gt (w3pow_pos _))
  have hd0 : d i = 0 := by nlinarith
  dsimp only [d] at hd0
  linarith

/-- Resolvent comparison (lower): `f ≤ lam^(-2) * f ∘ next4 + b` implies `f ≤ taoResolventLam lam (m+1) b`. -/
private theorem taoResolventLam_le_of_sub {m : ℕ} {lam : ℝ} (hlam : 1 < lam)
    (f b : Fin (3 ^ m) → ℝ)
    (hfb : ∀ i : Fin (3 ^ m), f i ≤ lam ^ (-2 : ℝ) * f (taoNext4 (m + 1) i) + b i)
    (i : Fin (3 ^ m)) :
    f i ≤ taoResolventLam lam (m + 1) b i := by
  have hlam_pos : 0 < lam := lt_trans zero_lt_one hlam
  have hw4_pos : 0 < lam ^ (-2 : ℝ) := Real.rpow_pos_of_pos hlam_pos _
  have hw4_lt1 : lam ^ (-2 : ℝ) < 1 := by
    calc lam ^ (-2 : ℝ) < lam ^ (0 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt hlam (by norm_num)
      _ = 1 := Real.rpow_zero lam
  set q : ℝ := lam ^ (-2 : ℝ)
  have hiter : ∀ (t : ℕ) (j : Fin (3 ^ m)),
      f j ≤ q ^ t * f (((taoNext4 (m + 1))^[t]) j) +
        ∑ s ∈ Finset.range t, q ^ s * b (((taoNext4 (m + 1))^[s]) j) := by
    intro t; induction t with
    | zero => intro j; simp
    | succ t ih =>
      intro j
      have h1 := hfb j
      have h2 := ih (taoNext4 (m + 1) j)
      have hmul := mul_le_mul_of_nonneg_left h2 (le_of_lt hw4_pos)
      have hsum_shift :
          q * (∑ s ∈ Finset.range t, q ^ s * b (((taoNext4 (m + 1))^[s]) (taoNext4 (m + 1) j))) + b j =
          ∑ s ∈ Finset.range (t + 1), q ^ s * b (((taoNext4 (m + 1))^[s]) j) := by
        rw [Finset.sum_range_succ', Finset.mul_sum]
        congr 1
        · apply Finset.sum_congr rfl; intro s _
          rw [Function.iterate_succ_apply, pow_succ']; ring
        · simp
      rw [Function.iterate_succ_apply, pow_succ']
      linarith
  have hP := hiter (3 ^ m) i
  have hper : ((taoNext4 (m + 1))^[3 ^ m]) i = i := by
    simpa only [Nat.add_sub_cancel] using taoNext4_iterate_period (k := m + 1) (by omega) i
  rw [hper] at hP
  have hden_pos : 0 < 1 - q ^ (3 ^ m) := by
    have : q ^ (3 ^ m) < 1 := pow_lt_one₀ (le_of_lt hw4_pos) hw4_lt1 (ne_of_gt (w3pow_pos m))
    linarith
  have hsum_fin : ∑ s ∈ Finset.range (3 ^ m), q ^ s * b (((taoNext4 (m + 1))^[s]) i) =
      ∑ r : Fin (3 ^ m), q ^ r.val * b (((taoNext4 (m + 1))^[r.val]) i) :=
    (Fin.sum_univ_eq_sum_range (fun s => q ^ s * b (((taoNext4 (m + 1))^[s]) i)) (3 ^ m)).symm
  rw [hsum_fin] at hP
  unfold taoResolventLam
  simp only [Nat.add_sub_cancel]
  rw [one_div_mul_eq_div, le_div_iff₀ hden_pos]
  have hrew : f i * (1 - q ^ (3 ^ m)) = f i - q ^ (3 ^ m) * f i := by ring
  dsimp only [q] at hP hrew ⊢
  rw [hrew]
  exact sub_le_iff_le_add'.mpr hP

/-- Resolvent comparison (upper): `lam^(-2) * f ∘ next4 + b ≤ f` implies `taoResolventLam lam (m+1) b ≤ f`. -/
private theorem taoResolventLam_ge_of_sup {m : ℕ} {lam : ℝ} (hlam : 1 < lam)
    (f b : Fin (3 ^ m) → ℝ)
    (hfb : ∀ i : Fin (3 ^ m), lam ^ (-2 : ℝ) * f (taoNext4 (m + 1) i) + b i ≤ f i)
    (i : Fin (3 ^ m)) :
    taoResolventLam lam (m + 1) b i ≤ f i := by
  have hneg := taoResolventLam_le_of_sub hlam (fun j => -f j) (fun j => -b j) (fun j => by linarith [hfb j]) i
  unfold taoResolventLam at hneg ⊢
  simp only [Nat.add_sub_cancel, mul_neg, Finset.sum_neg_distrib] at hneg ⊢
  linarith

/-- Fiber projection from `Fin (3 ^ k)` to `Fin (3 ^ m)` (`m ≤ k`). -/
private noncomputable def taoProjM {m k : ℕ} (hk : m ≤ k) (f : Fin (3 ^ k) → ℝ)
    (i0 : Fin (3 ^ m)) : ℝ :=
  (1 / (3 : ℝ) ^ (k - m)) * ∑ s1 : Fin (3 ^ (k - m)),
    f ⟨i0.val + s1.val * 3 ^ m, by
      have hpow_k : 3 ^ (k - m) * 3 ^ m = 3 ^ k := by rw [← pow_add]; congr 1; omega
      rw [← hpow_k]; exact nat_add_mul_lt i0.isLt s1.isLt⟩

/-- Fiber average of `(taoDensityLam lam k)⁻¹` over residues mod `3 ^ (m - 1)`. -/
private noncomputable def taoInvFiberAvg {m k : ℕ} (hm : 2 ≤ m) (hk : m ≤ k) (lam : ℝ)
    (r : Fin (3 ^ (m - 1))) : ℝ :=
  (1 / (3 : ℝ) ^ (k - m)) *
    ∑ s : Fin (3 ^ (k - m)),
      (taoDensityLam lam k ⟨r.val + s.val * 3 ^ (m - 1), by
        have hnat : 3 ^ (k - m) * 3 ^ (m - 1) = 3 ^ (k - 1) := by rw [← pow_add]; congr 1; omega
        rw [← hnat]; exact nat_add_mul_lt r.isLt s.isLt⟩)⁻¹

/-- Pointwise Cauchy–Schwarz lower-to-upper inversion on `taoDensityLam lam (k + 1)`. -/
private theorem taoDensityLam_inv_pt_cs {m k : ℕ} (hm : 2 ≤ m) (hk : m ≤ k)
    {lam : ℝ} (hlam : 1 < lam)
    {v : Fin (3 ^ (m - 1)) → ℝ} {p_lo : Fin (3 ^ m) → ℝ}
    (hv_pos : ∀ r, 0 < v r) (hp_pos : ∀ i, 0 < p_lo i)
    (hp_le_Kv : ∀ i : Fin (3 ^ m),
      p_lo i ≤ taoResolventLam lam (m + 1) (taoBranchOpLam (by omega : 2 ≤ m + 1) lam v) i)
    (i : Fin (3 ^ k)) :
    (taoDensityLam lam (k + 1) i)⁻¹ ≤
      (p_lo ⟨i.val % 3 ^ m, Nat.mod_lt _ (w3pow_pos m)⟩) ^ (-2 : ℝ) *
        taoResolventLam lam (k + 1)
          (taoBranchOpLam (by omega : 2 ≤ k + 1) lam
            (fun j : Fin (3 ^ (k - 1)) =>
              (v ⟨j.val % 3 ^ (m - 1), Nat.mod_lt _ (w3pow_pos _)⟩) ^ 2 *
                (taoDensityLam lam k j)⁻¹)) i := by
  have hlam_pos : 0 < lam := lt_trans zero_lt_one hlam
  have hw4_pos : 0 < lam ^ (-2 : ℝ) := Real.rpow_pos_of_pos hlam_pos _
  have hw1_pos : 0 < lam ^ (Real.log 3 / Real.log 2 - 2) := Real.rpow_pos_of_pos hlam_pos _
  have hw3_pos : 0 < lam ^ (Real.log 3 / Real.log 2 - 1) := Real.rpow_pos_of_pos hlam_pos _
  set i0 : Fin (3 ^ m) := ⟨i.val % 3 ^ m, Nat.mod_lt _ (w3pow_pos m)⟩
  set g_v : Fin (3 ^ k) → ℝ :=
    taoBranchOpLam (by omega : 2 ≤ k + 1) lam
      (fun j' : Fin (3 ^ (k - 1)) => v ⟨j'.val % 3 ^ (m - 1), Nat.mod_lt _ (w3pow_pos _)⟩)
  set g_h : Fin (3 ^ k) → ℝ :=
    taoBranchOpLam (by omega : 2 ≤ k + 1) lam (taoDensityLam lam k)
  set g_q : Fin (3 ^ k) → ℝ :=
    taoBranchOpLam (by omega : 2 ≤ k + 1) lam
      (fun j' : Fin (3 ^ (k - 1)) =>
        (v ⟨j'.val % 3 ^ (m - 1), Nat.mod_lt _ (w3pow_pos _)⟩) ^ 2 * (taoDensityLam lam k j')⁻¹)
  have hgv_compat : ∀ j : Fin (3 ^ k),
      g_v j = taoBranchOpLam (by omega : 2 ≤ m + 1) lam v ⟨j.val % 3 ^ m, Nat.mod_lt _ (w3pow_pos m)⟩ := by
    intro j; dsimp only [g_v]; unfold taoBranchOpLam
    have h3dvd : 3 ∣ 3 ^ m := dvd_pow_self 3 (by omega)
    have hmod3 : (j.val % 3 ^ m) % 3 = j.val % 3 := Nat.mod_mod_of_dvd j.val h3dvd
    have hpow_m : 3 * 3 ^ (m - 1) = 3 ^ m := w3mul_sub_one (by omega)
    have hdiv : (j.val % 3 ^ m) / 3 = (j.val / 3) % 3 ^ (m - 1) := by
      have hdm := (Nat.div_add_mod j.val (3 ^ m)).symm
      have hsplit : j.val = 3 * (j.val / 3 ^ m * 3 ^ (m - 1)) + j.val % 3 ^ m := by
        calc j.val = 3 ^ m * (j.val / 3 ^ m) + j.val % 3 ^ m := hdm
          _ = (3 * 3 ^ (m - 1)) * (j.val / 3 ^ m) + j.val % 3 ^ m := by rw [← hpow_m]
          _ = _ := by ring
      have hdiv_j : j.val / 3 = j.val / 3 ^ m * 3 ^ (m - 1) + (j.val % 3 ^ m) / 3 := by
        conv_lhs => rw [hsplit]; rw [Nat.mul_add_div (by decide : 0 < 3)]
      rw [hdiv_j, Nat.mul_add_mod_self_right]
      symm; apply Nat.mod_eq_of_lt
      have hlt := Nat.mod_lt j.val (w3pow_pos m)
      exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 3)).mpr (by omega)
    have hr1_c : r1 (k + 1) j.val % 3 ^ (m - 1) = r1 (m + 1) (j.val % 3 ^ m) := by
      unfold r1
      rw [show k + 1 - 2 = k - 1 by omega, show m + 1 - 2 = m - 1 by omega]
      have hdvd : 3 ^ (m - 1) ∣ 3 ^ (k - 1) := Nat.pow_dvd_pow 3 (by omega)
      rw [Nat.mod_mod_of_dvd _ hdvd, hdiv, Nat.mul_mod, Nat.mul_mod 4 ((j.val / 3) % 3 ^ (m - 1)), Nat.mod_mod]
    have hr3_c : r3 (k + 1) j.val % 3 ^ (m - 1) = r3 (m + 1) (j.val % 3 ^ m) := by
      unfold r3
      rw [show k + 1 - 2 = k - 1 by omega, show m + 1 - 2 = m - 1 by omega]
      have hdvd : 3 ^ (m - 1) ∣ 3 ^ (k - 1) := Nat.pow_dvd_pow 3 (by omega)
      rw [Nat.mod_mod_of_dvd _ hdvd, hdiv, Nat.add_mod, Nat.mul_mod,
          Nat.add_mod (2 * ((j.val / 3) % 3 ^ (m - 1))), Nat.mul_mod 2, Nat.mod_mod]
    rw [hmod3]
    congr 1
    · split_ifs
      · congr 1; exact congrArg v (Fin.ext hr1_c)
      · rfl
    · split_ifs
      · congr 1; exact congrArg v (Fin.ext hr3_c)
      · rfl
  have hKv_lift :
      taoResolventLam lam (k + 1) g_v i =
        taoResolventLam lam (m + 1) (taoBranchOpLam (by omega : 2 ≤ m + 1) lam v) i0 := by
    let KvM : Fin (3 ^ m) → ℝ := taoResolventLam lam (m + 1) (taoBranchOpLam (by omega : 2 ≤ m + 1) lam v)
    let fLift : Fin (3 ^ (k + 1 - 1)) → ℝ := fun j =>
      KvM ⟨j.val % 3 ^ m, Nat.mod_lt _ (w3pow_pos m)⟩
    have huniq := taoResolventLam_unique hlam (by omega : 1 ≤ k + 1)
      (taoResolventLam lam (k + 1) g_v) fLift (fun j => by
        have h1 := taoResolventLam_spec hlam (by omega : 1 ≤ k + 1) g_v j
        have h2 := taoResolventLam_spec hlam (by omega : 1 ≤ m + 1)
          (taoBranchOpLam (by omega : 2 ≤ m + 1) lam v)
          ⟨j.val % 3 ^ m, Nat.mod_lt _ (w3pow_pos m)⟩
        have hn4 : (taoNext4 (k + 1) j).val % 3 ^ m =
            (taoNext4 (m + 1) ⟨j.val % 3 ^ m, Nat.mod_lt _ (w3pow_pos m)⟩).val := by
          dsimp only [taoNext4, next4]; simp only [Nat.add_sub_cancel]
          have hdvd : 3 ^ m ∣ 3 ^ k := Nat.pow_dvd_pow 3 hk
          rw [Nat.mod_mod_of_dvd _ hdvd, Nat.add_mod, Nat.mul_mod,
              Nat.add_mod (4 * (j.val % 3 ^ m)), Nat.mul_mod 4, Nat.mod_mod]
        have hf_next : fLift (taoNext4 (k + 1) j) =
            KvM (taoNext4 (m + 1) ⟨j.val % 3 ^ m, Nat.mod_lt _ (w3pow_pos m)⟩) := by
          dsimp only [fLift]; exact congrArg KvM (Fin.ext hn4)
        have hgv_j : g_v j = taoBranchOpLam (by omega : 2 ≤ m + 1) lam v ⟨j.val % 3 ^ m, Nat.mod_lt _ (w3pow_pos m)⟩ :=
          hgv_compat j
        rw [hf_next, h1, hgv_j]
        exact h2.symm)
    exact congrFun huniq i
  have hgv_sq : ∀ j : Fin (3 ^ k), (g_v j) ^ 2 = g_h j * g_q j := by
    intro j; dsimp only [g_v, g_h, g_q]; unfold taoBranchOpLam
    have hrc : j.val % 3 = 0 ∨ j.val % 3 = 1 ∨ j.val % 3 = 2 := by omega
    rcases hrc with h0 | h1 | h2
    · simp only [h0, ↓reduceIte, show ¬ ((0 : ℕ) = 2) by decide, add_zero]
      have hpos := taoDensityLam_pos hlam (by omega : 1 ≤ k) ⟨r1 (k + 1) j.val, by
        have hlt := r1_lt (k + 1) j.val; rw [show k + 1 - 2 = k - 1 by omega] at hlt; exact hlt⟩
      have hinv := mul_inv_cancel₀ (ne_of_gt hpos)
      calc (lam ^ (Real.log 3 / Real.log 2 - 2) * v _) ^ 2
          = (lam ^ (Real.log 3 / Real.log 2 - 2) * v _) ^ 2 * 1 := (mul_one _).symm
        _ = (lam ^ (Real.log 3 / Real.log 2 - 2) * v _) ^ 2 * (taoDensityLam lam k _ * (taoDensityLam lam k _)⁻¹) := by rw [hinv]
        _ = (lam ^ (Real.log 3 / Real.log 2 - 2) * taoDensityLam lam k _) *
              (lam ^ (Real.log 3 / Real.log 2 - 2) * (v _ ^ 2 * (taoDensityLam lam k _)⁻¹)) := by ring
    · simp only [h1, show ¬ ((1 : ℕ) = 0) by decide, show ¬ ((1 : ℕ) = 2) by decide, ↓reduceIte,
        add_zero, zero_pow (by decide : 2 ≠ 0), mul_zero]
    · simp only [h2, show ¬ ((2 : ℕ) = 0) by decide, ↓reduceIte, zero_add]
      have hpos := taoDensityLam_pos hlam (by omega : 1 ≤ k) ⟨r3 (k + 1) j.val, by
        have hlt := r3_lt (k + 1) j.val; rw [show k + 1 - 2 = k - 1 by omega] at hlt; exact hlt⟩
      have hinv := mul_inv_cancel₀ (ne_of_gt hpos)
      calc (lam ^ (Real.log 3 / Real.log 2 - 1) * v _) ^ 2
          = (lam ^ (Real.log 3 / Real.log 2 - 1) * v _) ^ 2 * 1 := (mul_one _).symm
        _ = (lam ^ (Real.log 3 / Real.log 2 - 1) * v _) ^ 2 * (taoDensityLam lam k _ * (taoDensityLam lam k _)⁻¹) := by rw [hinv]
        _ = (lam ^ (Real.log 3 / Real.log 2 - 1) * taoDensityLam lam k _) *
              (lam ^ (Real.log 3 / Real.log 2 - 1) * (v _ ^ 2 * (taoDensityLam lam k _)⁻¹)) := by ring
  have hgh_nn : ∀ j : Fin (3 ^ k), 0 ≤ g_h j := fun j => by
    dsimp only [g_h]; unfold taoBranchOpLam
    apply add_nonneg
    · split_ifs
      · exact mul_nonneg (le_of_lt hw1_pos) (le_of_lt (taoDensityLam_pos hlam (by omega : 1 ≤ k) _))
      · exact le_rfl
    · split_ifs
      · exact mul_nonneg (le_of_lt hw3_pos) (le_of_lt (taoDensityLam_pos hlam (by omega : 1 ≤ k) _))
      · exact le_rfl
  have hgq_nn : ∀ j : Fin (3 ^ k), 0 ≤ g_q j := fun j => by
    dsimp only [g_q]; unfold taoBranchOpLam
    apply add_nonneg
    · split_ifs
      · exact mul_nonneg (le_of_lt hw1_pos) (mul_nonneg (sq_nonneg _) (inv_nonneg.mpr (le_of_lt (taoDensityLam_pos hlam (by omega : 1 ≤ k) _))))
      · exact le_rfl
    · split_ifs
      · exact mul_nonneg (le_of_lt hw3_pos) (mul_nonneg (sq_nonneg _) (inv_nonneg.mpr (le_of_lt (taoDensityLam_pos hlam (by omega : 1 ≤ k) _))))
      · exact le_rfl
  have hgv_nn : ∀ j : Fin (3 ^ k), 0 ≤ g_v j := fun j => by
    dsimp only [g_v]; unfold taoBranchOpLam
    apply add_nonneg
    · split_ifs
      · exact mul_nonneg (le_of_lt hw1_pos) (le_of_lt (hv_pos _))
      · exact le_rfl
    · split_ifs
      · exact mul_nonneg (le_of_lt hw3_pos) (le_of_lt (hv_pos _))
      · exact le_rfl
  let x : Fin (3 ^ k) → ℝ := fun t => Real.sqrt ((lam ^ (-2 : ℝ)) ^ t.val * g_h (((taoNext4 (k + 1))^[t.val]) i))
  let y : Fin (3 ^ k) → ℝ := fun t => Real.sqrt ((lam ^ (-2 : ℝ)) ^ t.val * g_q (((taoNext4 (k + 1))^[t.val]) i))
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y
  have hxy : ∀ t : Fin (3 ^ k), x t * y t = (lam ^ (-2 : ℝ)) ^ t.val * g_v (((taoNext4 (k + 1))^[t.val]) i) := by
    intro t; dsimp only [x, y]
    rw [← Real.sqrt_mul (mul_nonneg (pow_nonneg (le_of_lt hw4_pos) _) (hgh_nn _)),
        show (lam ^ (-2 : ℝ)) ^ t.val * g_h (((taoNext4 (k + 1))^[t.val]) i) *
            ((lam ^ (-2 : ℝ)) ^ t.val * g_q (((taoNext4 (k + 1))^[t.val]) i)) =
          ((lam ^ (-2 : ℝ)) ^ t.val * g_v (((taoNext4 (k + 1))^[t.val]) i)) ^ 2 by rw [mul_pow, hgv_sq]; ring,
        Real.sqrt_sq (mul_nonneg (pow_nonneg (le_of_lt hw4_pos) _) (hgv_nn _))]
  have hx2 : ∀ t : Fin (3 ^ k), (x t) ^ 2 = (lam ^ (-2 : ℝ)) ^ t.val * g_h (((taoNext4 (k + 1))^[t.val]) i) :=
    fun t => Real.sq_sqrt (mul_nonneg (pow_nonneg (le_of_lt hw4_pos) _) (hgh_nn _))
  have hy2 : ∀ t : Fin (3 ^ k), (y t) ^ 2 = (lam ^ (-2 : ℝ)) ^ t.val * g_q (((taoNext4 (k + 1))^[t.val]) i) :=
    fun t => Real.sq_sqrt (mul_nonneg (pow_nonneg (le_of_lt hw4_pos) _) (hgq_nn _))
  simp_rw [hxy, hx2, hy2] at hcs
  have hcs_res :
      (taoResolventLam lam (k + 1) g_v i) ^ 2 ≤
      taoResolventLam lam (k + 1) g_h i * taoResolventLam lam (k + 1) g_q i := by
    unfold taoResolventLam
    simp only [Nat.add_sub_cancel]
    rw [mul_pow]
    calc (1 / (1 - (lam ^ (-2 : ℝ)) ^ (3 ^ k))) ^ 2 *
            (∑ r : Fin (3 ^ k), (lam ^ (-2 : ℝ)) ^ r.val * g_v (((taoNext4 (k + 1))^[r.val]) i)) ^ 2
        ≤ (1 / (1 - (lam ^ (-2 : ℝ)) ^ (3 ^ k))) ^ 2 *
            ((∑ r : Fin (3 ^ k), (lam ^ (-2 : ℝ)) ^ r.val * g_h (((taoNext4 (k + 1))^[r.val]) i)) *
             (∑ r : Fin (3 ^ k), (lam ^ (-2 : ℝ)) ^ r.val * g_q (((taoNext4 (k + 1))^[r.val]) i))) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
      _ = (1 / (1 - (lam ^ (-2 : ℝ)) ^ (3 ^ k)) *
            ∑ r : Fin (3 ^ k), (lam ^ (-2 : ℝ)) ^ r.val * g_h (((taoNext4 (k + 1))^[r.val]) i)) *
          (1 / (1 - (lam ^ (-2 : ℝ)) ^ (3 ^ k)) *
            ∑ r : Fin (3 ^ k), (lam ^ (-2 : ℝ)) ^ r.val * g_q (((taoNext4 (k + 1))^[r.val]) i)) := by ring
  have hgh_eq_dens : taoResolventLam lam (k + 1) g_h i = taoDensityLam lam (k + 1) i := by
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rfl
  rw [hKv_lift, hgh_eq_dens] at hcs_res
  have hp_sq_le : (p_lo i0) ^ 2 ≤
      (taoResolventLam lam (m + 1) (taoBranchOpLam (by omega : 2 ≤ m + 1) lam v) i0) ^ 2 :=
    pow_le_pow_left₀ (le_of_lt (hp_pos i0)) (hp_le_Kv i0) 2
  have hdens_pos : 0 < taoDensityLam lam (k + 1) i := taoDensityLam_pos hlam (by omega : 1 ≤ k + 1) i
  have hp2_eq : (p_lo i0) ^ (-2 : ℝ) = ((p_lo i0) ^ 2)⁻¹ := by
    rw [Real.rpow_neg (le_of_lt (hp_pos i0)), Real.rpow_two]
  have hcomb := le_trans hp_sq_le hcs_res
  rw [hp2_eq, inv_eq_one_div, inv_eq_one_div, one_div_mul_eq_div,
      div_le_div_iff₀ hdens_pos (sq_pos_of_pos (hp_pos i0)), one_mul, mul_comm]
  exact hcomb

/-- Fiber projection `taoProjM` commutes identically with `taoResolventLam`. -/
private theorem taoProjM_resolvent_eq {m k : ℕ} (hk : m ≤ k) {lam : ℝ} (hlam : 1 < lam)
    (f : Fin (3 ^ k) → ℝ) (i0 : Fin (3 ^ m)) :
    taoProjM hk (taoResolventLam lam (k + 1) f) i0 =
      taoResolventLam lam (m + 1) (taoProjM hk f) i0 := by
  have hpow_k : 3 ^ (k - m) * 3 ^ m = 3 ^ k := by rw [← pow_add]; congr 1; omega
  have huniq := taoResolventLam_unique hlam (by omega : 1 ≤ m + 1)
    (taoProjM hk (taoResolventLam lam (k + 1) f))
    (taoResolventLam lam (m + 1) (taoProjM hk f))
    (fun j0 => by
      have hspec_m := taoResolventLam_spec hlam (by omega : 1 ≤ m + 1) (taoProjM hk f) j0
      have hspec_k : ∀ s1 : Fin (3 ^ (k - m)),
          taoResolventLam lam (k + 1) f
            ⟨j0.val + s1.val * 3 ^ m, by simp only [Nat.add_sub_cancel]; rw [← hpow_k]; exact nat_add_mul_lt j0.isLt s1.isLt⟩ -
          lam ^ (-2 : ℝ) *
            taoResolventLam lam (k + 1) f
              (taoNext4 (k + 1) ⟨j0.val + s1.val * 3 ^ m, by simp only [Nat.add_sub_cancel]; rw [← hpow_k]; exact nat_add_mul_lt j0.isLt s1.isLt⟩) =
          f ⟨j0.val + s1.val * 3 ^ m, by rw [← hpow_k]; exact nat_add_mul_lt j0.isLt s1.isLt⟩ :=
        fun s1 => taoResolventLam_spec hlam (by omega : 1 ≤ k + 1) f _
      have hproj_next4 : ∀ g : Fin (3 ^ k) → ℝ,
          taoProjM hk (fun j => g (taoNext4 (k + 1) j)) j0 =
          taoProjM hk g (taoNext4 (m + 1) j0) := by
        intro g; unfold taoProjM; congr 1
        let hfn : Fin (3 ^ (k - m)) → ℝ := fun t =>
          g ⟨(4 * j0.val + 2) % 3 ^ m + t.val * 3 ^ m, by
            rw [← hpow_k]; exact nat_add_mul_lt (Nat.mod_lt (4 * j0.val + 2) (w3pow_pos m)) t.isLt⟩
        have hcongr :
            ∑ s1 : Fin (3 ^ (k - m)),
              g (taoNext4 (k + 1) ⟨j0.val + s1.val * 3 ^ m, by simp only [Nat.add_sub_cancel]; rw [← hpow_k]; exact nat_add_mul_lt j0.isLt s1.isLt⟩) =
            ∑ s1 : Fin (3 ^ (k - m)),
              hfn ⟨(4 * s1.val + (4 * j0.val + 2) / 3 ^ m) % 3 ^ (k - m), Nat.mod_lt _ (w3pow_pos _)⟩ := by
          apply Finset.sum_congr rfl; intro s1 _
          dsimp only [hfn]; apply congrArg g; apply Fin.ext; dsimp only [taoNext4, next4]
          simp only [Nat.add_sub_cancel]
          have hdm := (Nat.div_add_mod (4 * j0.val + 2) (3 ^ m)).symm
          have h1 : 4 * (j0.val + s1.val * 3 ^ m) + 2 =
              (4 * j0.val + 2) % 3 ^ m + (4 * s1.val + (4 * j0.val + 2) / 3 ^ m) * 3 ^ m := by
            calc 4 * (j0.val + s1.val * 3 ^ m) + 2
                = (4 * j0.val + 2) + 4 * s1.val * 3 ^ m := by ring
              _ = (3 ^ m * ((4 * j0.val + 2) / 3 ^ m) + (4 * j0.val + 2) % 3 ^ m) + 4 * s1.val * 3 ^ m := by rw [← hdm]
              _ = _ := by ring
          have hdm2 := (Nat.div_add_mod (4 * s1.val + (4 * j0.val + 2) / 3 ^ m) (3 ^ (k - m))).symm
          have hrew : 4 * (j0.val + s1.val * 3 ^ m) + 2 =
              3 ^ k * ((4 * s1.val + (4 * j0.val + 2) / 3 ^ m) / 3 ^ (k - m)) +
                ((4 * j0.val + 2) % 3 ^ m + ((4 * s1.val + (4 * j0.val + 2) / 3 ^ m) % 3 ^ (k - m)) * 3 ^ m) := by
            calc 4 * (j0.val + s1.val * 3 ^ m) + 2
                = (4 * j0.val + 2) % 3 ^ m + (4 * s1.val + (4 * j0.val + 2) / 3 ^ m) * 3 ^ m := h1
              _ = (4 * j0.val + 2) % 3 ^ m +
                    (3 ^ (k - m) * ((4 * s1.val + (4 * j0.val + 2) / 3 ^ m) / 3 ^ (k - m)) +
                      (4 * s1.val + (4 * j0.val + 2) / 3 ^ m) % 3 ^ (k - m)) * 3 ^ m := by rw [← hdm2]
              _ = (3 ^ (k - m) * 3 ^ m) * ((4 * s1.val + (4 * j0.val + 2) / 3 ^ m) / 3 ^ (k - m)) +
                    ((4 * j0.val + 2) % 3 ^ m + ((4 * s1.val + (4 * j0.val + 2) / 3 ^ m) % 3 ^ (k - m)) * 3 ^ m) := by ring
              _ = _ := by rw [hpow_k]
          rw [hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt (by
            rw [← hpow_k]; exact nat_add_mul_lt (Nat.mod_lt (4 * j0.val + 2) (w3pow_pos m))
              (Nat.mod_lt (4 * s1.val + (4 * j0.val + 2) / 3 ^ m) (w3pow_pos (k - m))))]
        rw [hcongr,
            w_sum_fin_affine_bijective 4 ((4 * j0.val + 2) / 3 ^ m) ((by decide : Nat.Coprime 4 3).pow_right (k - m)) hfn]
        apply Finset.sum_congr rfl; intro t _
        dsimp only [hfn]; apply congrArg g; apply Fin.ext; simp [taoNext4, next4]
      have hsum_k :
          taoProjM hk (taoResolventLam lam (k + 1) f) j0 -
          lam ^ (-2 : ℝ) * taoProjM hk (taoResolventLam lam (k + 1) f) (taoNext4 (m + 1) j0) = taoProjM hk f j0 := by
        rw [← hproj_next4]
        unfold taoProjM
        rw [← mul_assoc, mul_comm (lam ^ (-2 : ℝ)) (1 / (3 : ℝ) ^ (k - m)), mul_assoc, ← mul_sub,
            Finset.mul_sum, ← Finset.sum_sub_distrib]
        congr 1
        apply Finset.sum_congr rfl; intro s1 _
        exact hspec_k s1
      linarith [hsum_k, hspec_m])
  exact congrFun huniq i0

/-- Fiber projection `taoProjM` commutes with `taoBranchOpLam` on `v^2 * (taoDensityLam lam k)⁻¹`. -/
private theorem taoProjM_branch_inv_eq {m k : ℕ} (hm : 2 ≤ m) (hk : m ≤ k) (lam : ℝ)
    (v : Fin (3 ^ (m - 1)) → ℝ) (i0 : Fin (3 ^ m)) :
    taoProjM hk
      (taoBranchOpLam (by omega : 2 ≤ k + 1) lam
        (fun j' : Fin (3 ^ (k - 1)) =>
          (v ⟨j'.val % 3 ^ (m - 1), Nat.mod_lt _ (w3pow_pos _)⟩) ^ 2 * (taoDensityLam lam k j')⁻¹)) i0 =
    taoBranchOpLam (by omega : 2 ≤ m + 1) lam (fun r' => (v r') ^ 2 * taoInvFiberAvg hm hk lam r') i0 := by
  have hpow_m : 3 * 3 ^ (m - 1) = 3 ^ m := w3mul_sub_one (by omega)
  have hpow_km : 3 ^ (k - m) * 3 ^ (m - 1) = 3 ^ (k - 1) := by rw [← pow_add]; congr 1; omega
  have h3dvd : 3 ∣ 3 ^ m := dvd_pow_self 3 (by omega)
  have hmod3 : ∀ s1 : Fin (3 ^ (k - m)), (i0.val + s1.val * 3 ^ m) % 3 = i0.val % 3 := fun s1 => by
    rw [Nat.add_mod, Nat.mul_mod, Nat.dvd_iff_mod_eq_zero.mp h3dvd, mul_zero, Nat.zero_mod, add_zero, Nat.mod_mod]
  have hdiv3 : ∀ s1 : Fin (3 ^ (k - m)),
      (i0.val + s1.val * 3 ^ m) / 3 = i0.val / 3 + s1.val * 3 ^ (m - 1) := fun s1 => by
    have hmul : s1.val * 3 ^ m = 3 * (s1.val * 3 ^ (m - 1)) := by rw [← hpow_m]; ring
    have h1 : i0.val + s1.val * 3 ^ m = i0.val + 3 * (s1.val * 3 ^ (m - 1)) := by omega
    rw [h1, Nat.add_mul_div_left _ _ (by decide : 0 < 3)]
  have haff_H : ∀ (a b : ℕ) (hcop : Nat.Coprime a (3 ^ (k - m))),
      (1 / (3 : ℝ) ^ (k - m)) *
        ∑ s1 : Fin (3 ^ (k - m)),
          (v ⟨((a * (i0.val / 3 + s1.val * 3 ^ (m - 1)) + b) % 3 ^ (k - 1)) % 3 ^ (m - 1), Nat.mod_lt _ (w3pow_pos _)⟩) ^ 2 *
          (taoDensityLam lam k ⟨(a * (i0.val / 3 + s1.val * 3 ^ (m - 1)) + b) % 3 ^ (k - 1), Nat.mod_lt _ (w3pow_pos _)⟩)⁻¹ =
      (v ⟨(a * (i0.val / 3) + b) % 3 ^ (m - 1), Nat.mod_lt _ (w3pow_pos _)⟩) ^ 2 *
        taoInvFiberAvg hm hk lam ⟨(a * (i0.val / 3) + b) % 3 ^ (m - 1), Nat.mod_lt _ (w3pow_pos _)⟩ := by
    intro a b hcop
    set r' : Fin (3 ^ (m - 1)) := ⟨(a * (i0.val / 3) + b) % 3 ^ (m - 1), Nat.mod_lt _ (w3pow_pos _)⟩
    have hmod_r' : ∀ s1 : Fin (3 ^ (k - m)),
        ((a * (i0.val / 3 + s1.val * 3 ^ (m - 1)) + b) % 3 ^ (k - 1)) % 3 ^ (m - 1) = r'.val := by
      intro s1; dsimp only [r']
      have hdvd : 3 ^ (m - 1) ∣ 3 ^ (k - 1) := Nat.pow_dvd_pow 3 (by omega)
      rw [Nat.mod_mod_of_dvd _ hdvd,
          show a * (i0.val / 3 + s1.val * 3 ^ (m - 1)) + b = (a * (i0.val / 3) + b) + (a * s1.val) * 3 ^ (m - 1) by ring,
          Nat.add_mul_mod_self_right]
    let hfn : Fin (3 ^ (k - m)) → ℝ := fun t =>
      (taoDensityLam lam k ⟨r'.val + t.val * 3 ^ (m - 1), by rw [← hpow_km]; exact nat_add_mul_lt r'.isLt t.isLt⟩)⁻¹
    have hcongr :
        ∑ s1 : Fin (3 ^ (k - m)),
          (v ⟨((a * (i0.val / 3 + s1.val * 3 ^ (m - 1)) + b) % 3 ^ (k - 1)) % 3 ^ (m - 1), Nat.mod_lt _ (w3pow_pos _)⟩) ^ 2 *
          (taoDensityLam lam k ⟨(a * (i0.val / 3 + s1.val * 3 ^ (m - 1)) + b) % 3 ^ (k - 1), Nat.mod_lt _ (w3pow_pos _)⟩)⁻¹ =
        (v r') ^ 2 * ∑ s1 : Fin (3 ^ (k - m)),
          hfn ⟨(a * s1.val + (a * (i0.val / 3) + b) / 3 ^ (m - 1)) % 3 ^ (k - m), Nat.mod_lt _ (w3pow_pos _)⟩ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro s1 _
      have hf1 : (⟨((a * (i0.val / 3 + s1.val * 3 ^ (m - 1)) + b) % 3 ^ (k - 1)) % 3 ^ (m - 1), Nat.mod_lt _ (w3pow_pos _)⟩ : Fin (3 ^ (m - 1))) = r' :=
        Fin.ext (hmod_r' s1)
      rw [hf1]; congr 1; dsimp only [hfn]; congr 1; apply congrArg (taoDensityLam lam k); apply Fin.ext; dsimp only
      have hdm := (Nat.div_add_mod (a * (i0.val / 3) + b) (3 ^ (m - 1))).symm
      have h1 : a * (i0.val / 3 + s1.val * 3 ^ (m - 1)) + b =
          r'.val + (a * s1.val + (a * (i0.val / 3) + b) / 3 ^ (m - 1)) * 3 ^ (m - 1) := by
        dsimp only [r']
        calc a * (i0.val / 3 + s1.val * 3 ^ (m - 1)) + b
            = (a * (i0.val / 3) + b) + a * s1.val * 3 ^ (m - 1) := by ring
          _ = (3 ^ (m - 1) * ((a * (i0.val / 3) + b) / 3 ^ (m - 1)) + (a * (i0.val / 3) + b) % 3 ^ (m - 1)) +
                a * s1.val * 3 ^ (m - 1) := by rw [← hdm]
          _ = _ := by ring
      have hdm2 := (Nat.div_add_mod (a * s1.val + (a * (i0.val / 3) + b) / 3 ^ (m - 1)) (3 ^ (k - m))).symm
      have hrew : a * (i0.val / 3 + s1.val * 3 ^ (m - 1)) + b =
          3 ^ (k - 1) * ((a * s1.val + (a * (i0.val / 3) + b) / 3 ^ (m - 1)) / 3 ^ (k - m)) +
            (r'.val + ((a * s1.val + (a * (i0.val / 3) + b) / 3 ^ (m - 1)) % 3 ^ (k - m)) * 3 ^ (m - 1)) := by
        calc a * (i0.val / 3 + s1.val * 3 ^ (m - 1)) + b
            = r'.val + (a * s1.val + (a * (i0.val / 3) + b) / 3 ^ (m - 1)) * 3 ^ (m - 1) := h1
          _ = r'.val + (3 ^ (k - m) * ((a * s1.val + (a * (i0.val / 3) + b) / 3 ^ (m - 1)) / 3 ^ (k - m)) +
                (a * s1.val + (a * (i0.val / 3) + b) / 3 ^ (m - 1)) % 3 ^ (k - m)) * 3 ^ (m - 1) := by rw [← hdm2]
          _ = (3 ^ (k - m) * 3 ^ (m - 1)) * ((a * s1.val + (a * (i0.val / 3) + b) / 3 ^ (m - 1)) / 3 ^ (k - m)) +
                (r'.val + ((a * s1.val + (a * (i0.val / 3) + b) / 3 ^ (m - 1)) % 3 ^ (k - m)) * 3 ^ (m - 1)) := by ring
          _ = _ := by rw [hpow_km]
      rw [hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt (by
        rw [← hpow_km]; exact nat_add_mul_lt r'.isLt (Nat.mod_lt (a * s1.val + (a * (i0.val / 3) + b) / 3 ^ (m - 1)) (w3pow_pos (k - m))))]
    rw [hcongr, w_sum_fin_affine_bijective a ((a * (i0.val / 3) + b) / 3 ^ (m - 1)) hcop hfn]
    unfold taoInvFiberAvg; dsimp only [hfn]; ring
  unfold taoProjM taoBranchOpLam
  have hrc : i0.val % 3 = 0 ∨ i0.val % 3 = 1 ∨ i0.val % 3 = 2 := by omega
  rcases hrc with h0 | h1 | h2
  · simp only [hmod3, h0, ↓reduceIte, show ¬ ((0 : ℕ) = 2) by decide, add_zero, ← Finset.mul_sum]
    have hrew :
        (1 / (3 : ℝ) ^ (k - m)) * (lam ^ (Real.log 3 / Real.log 2 - 2) *
          ∑ s1 : Fin (3 ^ (k - m)),
            (v ⟨r1 (k + 1) (i0.val + s1.val * 3 ^ m) % 3 ^ (m - 1), Nat.mod_lt _ (w3pow_pos _)⟩) ^ 2 *
            (taoDensityLam lam k ⟨r1 (k + 1) (i0.val + s1.val * 3 ^ m), by
              have hlt := r1_lt (k + 1) (i0.val + s1.val * 3 ^ m); rw [show k + 1 - 2 = k - 1 by omega] at hlt; exact hlt⟩)⁻¹) =
        lam ^ (Real.log 3 / Real.log 2 - 2) * ((1 / (3 : ℝ) ^ (k - m)) *
          ∑ s1 : Fin (3 ^ (k - m)),
            (v ⟨((4 * (i0.val / 3 + s1.val * 3 ^ (m - 1)) + 0) % 3 ^ (k - 1)) % 3 ^ (m - 1), Nat.mod_lt _ (w3pow_pos _)⟩) ^ 2 *
            (taoDensityLam lam k ⟨(4 * (i0.val / 3 + s1.val * 3 ^ (m - 1)) + 0) % 3 ^ (k - 1), Nat.mod_lt _ (w3pow_pos _)⟩)⁻¹) := by
      rw [← mul_assoc, mul_comm (1 / (3 : ℝ) ^ (k - m)), mul_assoc]; congr 2
      apply Finset.sum_congr rfl; intro s1 _
      have heq_r1 : r1 (k + 1) (i0.val + s1.val * 3 ^ m) =
          (4 * (i0.val / 3 + s1.val * 3 ^ (m - 1)) + 0) % 3 ^ (k - 1) := by
        unfold r1; rw [show k + 1 - 2 = k - 1 by omega, add_zero, hdiv3 s1]
      simp only [heq_r1]
    rw [hrew, haff_H 4 0 ((by decide : Nat.Coprime 4 3).pow_right (k - m))]
    have hr1_m : (4 * (i0.val / 3) + 0) % 3 ^ (m - 1) = r1 (m + 1) i0.val := by
      unfold r1; rw [show m + 1 - 2 = m - 1 by omega, add_zero]
    have hf_r1 : (⟨(4 * (i0.val / 3) + 0) % 3 ^ (m - 1), Nat.mod_lt _ (w3pow_pos _)⟩ : Fin (3 ^ (m - 1))) =
        ⟨r1 (m + 1) i0.val, by have hlt := r1_lt (m + 1) i0.val; rw [show m + 1 - 2 = m - 1 by omega] at hlt; exact hlt⟩ :=
      Fin.ext hr1_m
    rw [hf_r1]
  · simp only [hmod3, h1, show ¬ ((1 : ℕ) = 0) by decide, show ¬ ((1 : ℕ) = 2) by decide, ↓reduceIte,
      add_zero, Finset.sum_const_zero, mul_zero]
  · simp only [hmod3, h2, show ¬ ((2 : ℕ) = 0) by decide, ↓reduceIte, zero_add, ← Finset.mul_sum]
    have hrew :
        (1 / (3 : ℝ) ^ (k - m)) * (lam ^ (Real.log 3 / Real.log 2 - 1) *
          ∑ s1 : Fin (3 ^ (k - m)),
            (v ⟨r3 (k + 1) (i0.val + s1.val * 3 ^ m) % 3 ^ (m - 1), Nat.mod_lt _ (w3pow_pos _)⟩) ^ 2 *
            (taoDensityLam lam k ⟨r3 (k + 1) (i0.val + s1.val * 3 ^ m), by
              have hlt := r3_lt (k + 1) (i0.val + s1.val * 3 ^ m); rw [show k + 1 - 2 = k - 1 by omega] at hlt; exact hlt⟩)⁻¹) =
        lam ^ (Real.log 3 / Real.log 2 - 1) * ((1 / (3 : ℝ) ^ (k - m)) *
          ∑ s1 : Fin (3 ^ (k - m)),
            (v ⟨((2 * (i0.val / 3 + s1.val * 3 ^ (m - 1)) + 1) % 3 ^ (k - 1)) % 3 ^ (m - 1), Nat.mod_lt _ (w3pow_pos _)⟩) ^ 2 *
            (taoDensityLam lam k ⟨(2 * (i0.val / 3 + s1.val * 3 ^ (m - 1)) + 1) % 3 ^ (k - 1), Nat.mod_lt _ (w3pow_pos _)⟩)⁻¹) := by
      rw [← mul_assoc, mul_comm (1 / (3 : ℝ) ^ (k - m)), mul_assoc]; congr 2
      apply Finset.sum_congr rfl; intro s1 _
      have heq_r3 : r3 (k + 1) (i0.val + s1.val * 3 ^ m) =
          (2 * (i0.val / 3 + s1.val * 3 ^ (m - 1)) + 1) % 3 ^ (k - 1) := by
        unfold r3; rw [show k + 1 - 2 = k - 1 by omega, hdiv3 s1]
      simp only [heq_r3]
    rw [hrew, haff_H 2 1 ((by decide : Nat.Coprime 2 3).pow_right (k - m))]
    have hr3_m : (2 * (i0.val / 3) + 1) % 3 ^ (m - 1) = r3 (m + 1) i0.val := by
      unfold r3; rw [show m + 1 - 2 = m - 1 by omega]
    have hf_r3 : (⟨(2 * (i0.val / 3) + 1) % 3 ^ (m - 1), Nat.mod_lt _ (w3pow_pos _)⟩ : Fin (3 ^ (m - 1))) =
        ⟨r3 (m + 1) i0.val, by have hlt := r3_lt (m + 1) i0.val; rw [show m + 1 - 2 = m - 1 by omega] at hlt; exact hlt⟩ :=
      Fin.ext hr3_m
    rw [hf_r3]

/-- One-step contraction of `taoInvFiberAvg` under the sparse resolvent certificate. -/
private theorem taoInvFiberAvg_step_le {m k : ℕ} (hm : 2 ≤ m) (hk : m ≤ k)
    {lam ρ M : ℝ} (hlam : 1 < lam) (hM : 0 ≤ M)
    {v u : Fin (3 ^ (m - 1)) → ℝ} {p_lo q_hi : Fin (3 ^ m) → ℝ}
    (hv_pos : ∀ r, 0 < v r) (hp_pos : ∀ i, 0 < p_lo i)
    (hp_le_Kv : ∀ i : Fin (3 ^ m),
      p_lo i ≤ taoResolventLam lam (m + 1) (taoBranchOpLam (by omega : 2 ≤ m + 1) lam v) i)
    (hKv2u_le_q : ∀ i : Fin (3 ^ m),
      taoResolventLam lam (m + 1) (taoBranchOpLam (by omega : 2 ≤ m + 1) lam (fun r => (v r) ^ 2 * u r)) i ≤ q_hi i)
    (hcontract : ∀ r : Fin (3 ^ (m - 1)),
      (1 / 3 : ℝ) *
        (q_hi ⟨r.val, lt_trans r.isLt (Nat.pow_lt_pow_right (by decide) (by omega))⟩ /
            (p_lo ⟨r.val, lt_trans r.isLt (Nat.pow_lt_pow_right (by decide) (by omega))⟩) ^ 2 +
         q_hi ⟨r.val + 3 ^ (m - 1), by
           have : 3 * 3 ^ (m - 1) = 3 ^ m := by conv_rhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
           have := r.isLt; omega⟩ /
            (p_lo ⟨r.val + 3 ^ (m - 1), by
              have : 3 * 3 ^ (m - 1) = 3 ^ m := by conv_rhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
              have := r.isLt; omega⟩) ^ 2 +
         q_hi ⟨r.val + 2 * 3 ^ (m - 1), by
           have : 3 * 3 ^ (m - 1) = 3 ^ m := by conv_rhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
           have := r.isLt; omega⟩ /
            (p_lo ⟨r.val + 2 * 3 ^ (m - 1), by
              have : 3 * 3 ^ (m - 1) = 3 ^ m := by conv_rhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
              have := r.isLt; omega⟩) ^ 2) ≤
        ρ * u r)
    (hHk : ∀ r : Fin (3 ^ (m - 1)), taoInvFiberAvg hm hk lam r ≤ M * u r)
    (r : Fin (3 ^ (m - 1))) :
    taoInvFiberAvg hm (by omega : m ≤ k + 1) lam r ≤ (M * ρ) * u r := by
  have hlam_pos : 0 < lam := lt_trans zero_lt_one hlam
  have hw4_pos : 0 < lam ^ (-2 : ℝ) := Real.rpow_pos_of_pos hlam_pos _
  have hw4_lt1 : lam ^ (-2 : ℝ) < 1 := by
    calc lam ^ (-2 : ℝ) < lam ^ (0 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt hlam (by norm_num)
      _ = 1 := Real.rpow_zero lam
  have hw1_pos : 0 < lam ^ (Real.log 3 / Real.log 2 - 2) := Real.rpow_pos_of_pos hlam_pos _
  have hw3_pos : 0 < lam ^ (Real.log 3 / Real.log 2 - 1) := Real.rpow_pos_of_pos hlam_pos _
  have hpow_m : 3 * 3 ^ (m - 1) = 3 ^ m := w3mul_sub_one (by omega)
  have hpow_k : 3 ^ (k - m) * 3 ^ m = 3 ^ k := by rw [← pow_add]; congr 1; omega
  let q_fn : Fin (3 ^ k) → ℝ :=
    taoBranchOpLam (by omega : 2 ≤ k + 1) lam
      (fun j' : Fin (3 ^ (k - 1)) =>
        (v ⟨j'.val % 3 ^ (m - 1), Nat.mod_lt _ (w3pow_pos _)⟩) ^ 2 * (taoDensityLam lam k j')⁻¹)
  have hproj_le_Mq : ∀ i0 : Fin (3 ^ m),
      taoProjM hk (taoResolventLam lam (k + 1) q_fn) i0 ≤ M * q_hi i0 := by
    intro i0
    rw [taoProjM_resolvent_eq hk hlam q_fn i0]
    have hbr_le : ∀ j0 : Fin (3 ^ m),
        taoProjM hk q_fn j0 ≤ M * taoBranchOpLam (by omega : 2 ≤ m + 1) lam (fun r' => (v r') ^ 2 * u r') j0 := by
      intro j0; dsimp only [q_fn]; rw [taoProjM_branch_inv_eq hm hk lam v j0]; unfold taoBranchOpLam
      rw [mul_add]
      apply add_le_add
      · split_ifs
        · set idx1 : Fin (3 ^ (m - 1)) := ⟨r1 (m + 1) j0.val, r1_lt (m + 1) j0.val⟩
          have hle := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hHk idx1) (sq_nonneg (v idx1))) (le_of_lt hw1_pos)
          calc _ ≤ _ := hle
            _ = _ := by ring
        · simp
      · split_ifs
        · set idx3 : Fin (3 ^ (m - 1)) := ⟨r3 (m + 1) j0.val, r3_lt (m + 1) j0.val⟩
          have hle := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hHk idx3) (sq_nonneg (v idx3))) (le_of_lt hw3_pos)
          calc _ ≤ _ := hle
            _ = _ := by ring
        · simp
    have hres_mono :
        taoResolventLam lam (m + 1) (taoProjM hk q_fn) i0 ≤
          M * taoResolventLam lam (m + 1) (taoBranchOpLam (by omega : 2 ≤ m + 1) lam (fun r' => (v r') ^ 2 * u r')) i0 := by
      unfold taoResolventLam
      have hden_pos : 0 < 1 - (lam ^ (-2 : ℝ)) ^ (3 ^ (m + 1 - 1)) := by
        have : (lam ^ (-2 : ℝ)) ^ (3 ^ (m + 1 - 1)) < 1 :=
          pow_lt_one₀ (le_of_lt hw4_pos) hw4_lt1 (ne_of_gt (w3pow_pos _))
        linarith
      rw [← mul_assoc, mul_comm M (1 / _), mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum; intro t _
      have hbr := hbr_le (((taoNext4 (m + 1))^[t.val]) i0)
      have hmul := mul_le_mul_of_nonneg_left hbr (pow_nonneg (le_of_lt hw4_pos) t.val)
      calc _ ≤ _ := hmul
        _ = _ := by ring
    exact le_trans hres_mono (mul_le_mul_of_nonneg_left (hKv2u_le_q i0) hM)
  have hlift_le : ∀ i0 : Fin (3 ^ m),
      taoProjM hk (fun j : Fin (3 ^ k) => (taoDensityLam lam (k + 1) j)⁻¹) i0 ≤
        M * (q_hi i0 / (p_lo i0) ^ 2) := by
    intro i0
    have h1 :
        taoProjM hk (fun j : Fin (3 ^ k) => (taoDensityLam lam (k + 1) j)⁻¹) i0 ≤
        (p_lo i0) ^ (-2 : ℝ) * taoProjM hk (taoResolventLam lam (k + 1) q_fn) i0 := by
      unfold taoProjM
      rw [← mul_assoc, mul_comm ((p_lo i0) ^ (-2 : ℝ)), mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum; intro s1 _
      have hcs := taoDensityLam_inv_pt_cs hm hk hlam hv_pos hp_pos hp_le_Kv
        ⟨i0.val + s1.val * 3 ^ m, by rw [← hpow_k]; exact nat_add_mul_lt i0.isLt s1.isLt⟩
      have hmod_i0 : (⟨(i0.val + s1.val * 3 ^ m) % 3 ^ m, Nat.mod_lt _ (w3pow_pos m)⟩ : Fin (3 ^ m)) = i0 :=
        Fin.ext (by dsimp only; rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i0.isLt])
      rw [hmod_i0] at hcs
      exact hcs
    have h2 := mul_le_mul_of_nonneg_left (hproj_le_Mq i0) (Real.rpow_nonneg (le_of_lt (hp_pos i0)) (-2 : ℝ))
    have hp2 : (p_lo i0) ^ (-2 : ℝ) * (M * q_hi i0) = M * (q_hi i0 / (p_lo i0) ^ 2) := by
      rw [Real.rpow_neg (le_of_lt (hp_pos i0)), Real.rpow_two]; ring
    rw [hp2] at h2
    exact le_trans h1 h2
  have hsplit_H :
      taoInvFiberAvg hm (by omega : m ≤ k + 1) lam r =
        (1 / 3 : ℝ) *
          (taoProjM hk (fun j : Fin (3 ^ k) => (taoDensityLam lam (k + 1) j)⁻¹)
              ⟨r.val, lt_trans r.isLt (Nat.pow_lt_pow_right (by decide) (by omega))⟩ +
           taoProjM hk (fun j : Fin (3 ^ k) => (taoDensityLam lam (k + 1) j)⁻¹)
              ⟨r.val + 3 ^ (m - 1), by have := r.isLt; omega⟩ +
           taoProjM hk (fun j : Fin (3 ^ k) => (taoDensityLam lam (k + 1) j)⁻¹)
              ⟨r.val + 2 * 3 ^ (m - 1), by have := r.isLt; omega⟩) := by
    unfold taoInvFiberAvg taoProjM
    have hsub1 : k + 1 - m = (k - m) + 1 := by omega
    have hsum_split :
        ∑ s : Fin (3 ^ (k - m + 1)),
          (taoDensityLam lam (k + 1) ⟨r.val + s.val * 3 ^ (m - 1), by
            have hnat : 3 ^ (k - m + 1) * 3 ^ (m - 1) = 3 ^ k := by rw [← pow_add]; congr 1; omega
            simp only [Nat.add_sub_cancel]; rw [← hnat]; exact nat_add_mul_lt r.isLt s.isLt⟩)⁻¹ =
        (∑ s1 : Fin (3 ^ (k - m)), (taoDensityLam lam (k + 1) ⟨r.val + s1.val * 3 ^ m, by
          simp only [Nat.add_sub_cancel]; rw [← hpow_k]; exact nat_add_mul_lt (lt_trans r.isLt (Nat.pow_lt_pow_right (by decide) (by omega))) s1.isLt⟩)⁻¹) +
        (∑ s1 : Fin (3 ^ (k - m)), (taoDensityLam lam (k + 1) ⟨r.val + 3 ^ (m - 1) + s1.val * 3 ^ m, by
          simp only [Nat.add_sub_cancel]; rw [← hpow_k]; exact nat_add_mul_lt (by have := r.isLt; omega) s1.isLt⟩)⁻¹) +
        (∑ s1 : Fin (3 ^ (k - m)), (taoDensityLam lam (k + 1) ⟨r.val + 2 * 3 ^ (m - 1) + s1.val * 3 ^ m, by
          simp only [Nat.add_sub_cancel]; rw [← hpow_k]; exact nat_add_mul_lt (by have := r.isLt; omega) s1.isLt⟩)⁻¹) := by
      rw [w_sum_fin_mod3_split]
      congr 1
      · congr 1
        · apply Finset.sum_congr rfl; intro s1 _; congr 1; apply congrArg (taoDensityLam lam (k + 1)); apply Fin.ext; dsimp only; rw [← hpow_m]; ring
        · apply Finset.sum_congr rfl; intro s1 _; congr 1; apply congrArg (taoDensityLam lam (k + 1)); apply Fin.ext; dsimp only; rw [← hpow_m]; ring
      · apply Finset.sum_congr rfl; intro s1 _; congr 1; apply congrArg (taoDensityLam lam (k + 1)); apply Fin.ext; dsimp only; rw [← hpow_m]; ring
    have hsum_cast :
        ∑ s : Fin (3 ^ (k + 1 - m)),
          (taoDensityLam lam (k + 1) ⟨r.val + s.val * 3 ^ (m - 1), by
            have hnat : 3 ^ (k + 1 - m) * 3 ^ (m - 1) = 3 ^ (k + 1 - 1) := by rw [← pow_add]; congr 1; omega
            rw [← hnat]; exact nat_add_mul_lt r.isLt s.isLt⟩)⁻¹ =
        ∑ s : Fin (3 ^ (k - m + 1)),
          (taoDensityLam lam (k + 1) ⟨r.val + s.val * 3 ^ (m - 1), by
            have hnat : 3 ^ (k - m + 1) * 3 ^ (m - 1) = 3 ^ k := by rw [← pow_add]; congr 1; omega
            simp only [Nat.add_sub_cancel]; rw [← hnat]; exact nat_add_mul_lt r.isLt s.isLt⟩)⁻¹ :=
      Fintype.sum_equiv (finCongr (by rw [hsub1])) _ _ fun _ => rfl
    rw [hsum_cast, hsum_split, hsub1, pow_succ']
    have h3ne : (3 : ℝ) ^ (k - m) ≠ 0 := by positivity
    field_simp [h3ne]
  rw [hsplit_H]
  have ha := hlift_le ⟨r.val, lt_trans r.isLt (Nat.pow_lt_pow_right (by decide) (by omega))⟩
  have hb := hlift_le ⟨r.val + 3 ^ (m - 1), by have := r.isLt; omega⟩
  have hc := hlift_le ⟨r.val + 2 * 3 ^ (m - 1), by have := r.isLt; omega⟩
  have hsum_inner :
      taoProjM hk (fun j : Fin (3 ^ k) => (taoDensityLam lam (k + 1) j)⁻¹)
          ⟨r.val, lt_trans r.isLt (Nat.pow_lt_pow_right (by decide) (by omega))⟩ +
      taoProjM hk (fun j : Fin (3 ^ k) => (taoDensityLam lam (k + 1) j)⁻¹)
          ⟨r.val + 3 ^ (m - 1), by have := r.isLt; omega⟩ +
      taoProjM hk (fun j : Fin (3 ^ k) => (taoDensityLam lam (k + 1) j)⁻¹)
          ⟨r.val + 2 * 3 ^ (m - 1), by have := r.isLt; omega⟩ ≤
      M * (q_hi ⟨r.val, lt_trans r.isLt (Nat.pow_lt_pow_right (by decide) (by omega))⟩ /
              (p_lo ⟨r.val, lt_trans r.isLt (Nat.pow_lt_pow_right (by decide) (by omega))⟩) ^ 2 +
           q_hi ⟨r.val + 3 ^ (m - 1), by have := r.isLt; omega⟩ /
              (p_lo ⟨r.val + 3 ^ (m - 1), by have := r.isLt; omega⟩) ^ 2 +
           q_hi ⟨r.val + 2 * 3 ^ (m - 1), by have := r.isLt; omega⟩ /
              (p_lo ⟨r.val + 2 * 3 ^ (m - 1), by have := r.isLt; omega⟩) ^ 2) := by
    rw [mul_add, mul_add]; linarith
  calc (1 / 3 : ℝ) * _
      ≤ (1 / 3 : ℝ) * (M * _) := mul_le_mul_of_nonneg_left hsum_inner (by norm_num)
    _ = M * ((1 / 3 : ℝ) * _) := by ring
    _ ≤ M * (ρ * u r) := mul_le_mul_of_nonneg_left (hcontract r) hM
    _ = (M * ρ) * u r := by ring

/-- **Theorem 5.7C — Abstract Sparse-Resolvent `L^(-1)` Contraction Soundness Engine** (Report U Note 4):
to prove unconditional exponential decay `E[(taoDensityLam lam k)^(-1)] ≤ C * ρ^(k - m) → 0` at level `m ≥ 2`
without materializing a `3^(m-1) × 3^(m-1)` dense matrix, it suffices to exhibit four positive vectors
`v, u` on `Fin (3^(m-1))` and `p_lo, q_hi` on `Fin (3^m)` satisfying ONLY `2 * 3^m + 3^(m-1)` sparse
inequalities:
1. `p_lo i ≤ lam^(-2) * p_lo (next4 (m+1) i) + B_λ(v) i` (implying `p_lo ≤ K_λ v`),
2. `lam^(-2) * q_hi (next4 (m+1) i) + B_λ(v^2 * u) i ≤ q_hi i` (implying `K_λ(v^2 * u) ≤ q_hi`),
3. `(1/3) * ∑_{s=0}^2 q_hi(r + s*3^(m-1)) / p_lo(r + s*3^(m-1))^2 ≤ ρ * u r`! -/
theorem taoDensityLam_inv_mean_exp_decay_of_sparse_cert
    {m : ℕ} (hm : 2 ≤ m) {lam ρ : ℝ} (hlam : 1 < lam) (hρ : 0 < ρ)
    {v u : Fin (3 ^ (m - 1)) → ℝ} {p_lo q_hi : Fin (3 ^ m) → ℝ}
    (hv_pos : ∀ r, 0 < v r) (hu_pos : ∀ r, 0 < u r)
    (hp_pos : ∀ i, 0 < p_lo i)
    (hp_sub : ∀ i : Fin (3 ^ m),
      p_lo i ≤ lam ^ (-2 : ℝ) * p_lo (taoNext4 (m + 1) i) +
        taoBranchOpLam (by omega : 2 ≤ m + 1) lam v i)
    (hq_sup : ∀ i : Fin (3 ^ m),
      lam ^ (-2 : ℝ) * q_hi (taoNext4 (m + 1) i) +
        taoBranchOpLam (by omega : 2 ≤ m + 1) lam (fun r => (v r) ^ 2 * u r) i ≤ q_hi i)
    (hcontract : ∀ r : Fin (3 ^ (m - 1)),
      (1 / 3 : ℝ) *
        (q_hi ⟨r.val, lt_trans r.isLt (Nat.pow_lt_pow_right (by decide) (by omega))⟩ /
            (p_lo ⟨r.val, lt_trans r.isLt (Nat.pow_lt_pow_right (by decide) (by omega))⟩) ^ 2 +
         q_hi ⟨r.val + 3 ^ (m - 1), by
           have : 3 * 3 ^ (m - 1) = 3 ^ m := by conv_rhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
           have := r.isLt; omega⟩ /
            (p_lo ⟨r.val + 3 ^ (m - 1), by
              have : 3 * 3 ^ (m - 1) = 3 ^ m := by conv_rhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
              have := r.isLt; omega⟩) ^ 2 +
         q_hi ⟨r.val + 2 * 3 ^ (m - 1), by
           have : 3 * 3 ^ (m - 1) = 3 ^ m := by conv_rhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
           have := r.isLt; omega⟩ /
            (p_lo ⟨r.val + 2 * 3 ^ (m - 1), by
              have : 3 * 3 ^ (m - 1) = 3 ^ m := by conv_rhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
              have := r.isLt; omega⟩) ^ 2) ≤
        ρ * u r) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, m ≤ k →
      taoHaarAvg (fun i : Fin (3 ^ (k - 1)) => (taoDensityLam lam k i)⁻¹) ≤ C * ρ ^ (k - m) := by
  have hp_le_Kv : ∀ i : Fin (3 ^ m),
      p_lo i ≤ taoResolventLam lam (m + 1) (taoBranchOpLam (by omega : 2 ≤ m + 1) lam v) i :=
    taoResolventLam_le_of_sub hlam p_lo _ hp_sub
  have hKv2u_le_q : ∀ i : Fin (3 ^ m),
      taoResolventLam lam (m + 1) (taoBranchOpLam (by omega : 2 ≤ m + 1) lam (fun r => (v r) ^ 2 * u r)) i ≤ q_hi i :=
    taoResolventLam_ge_of_sup hlam q_hi _ hq_sup
  have hne : (Finset.univ : Finset (Fin (3 ^ (m - 1)))).Nonempty := ⟨⟨0, w3pow_pos _⟩, Finset.mem_univ _⟩
  set M₀ : ℝ := Finset.univ.sup' hne (fun r => taoInvFiberAvg hm le_rfl lam r / u r)
  have hM0_pos : 0 < M₀ := by
    have h0 : 0 < taoInvFiberAvg hm le_rfl lam ⟨0, w3pow_pos _⟩ / u ⟨0, w3pow_pos _⟩ := by
      apply div_pos _ (hu_pos _)
      unfold taoInvFiberAvg
      exact mul_pos (by positivity)
        (Finset.sum_pos (fun s _ => inv_pos.mpr (taoDensityLam_pos hlam (by omega : 1 ≤ m) _))
          ⟨⟨0, w3pow_pos _⟩, Finset.mem_univ _⟩)
    exact lt_of_lt_of_le h0 (Finset.le_sup' (f := fun r => taoInvFiberAvg hm le_rfl lam r / u r) (Finset.mem_univ _))
  have hbase : ∀ r : Fin (3 ^ (m - 1)), taoInvFiberAvg hm le_rfl lam r ≤ M₀ * u r := by
    intro r
    have hle := Finset.le_sup' (f := fun r' => taoInvFiberAvg hm le_rfl lam r' / u r') (Finset.mem_univ r)
    exact (div_le_iff₀ (hu_pos r)).mp hle
  have hind : ∀ (d : ℕ) (r : Fin (3 ^ (m - 1))),
      taoInvFiberAvg hm (Nat.le_add_right m d) lam r ≤ (M₀ * ρ ^ d) * u r := by
    intro d; induction d with
    | zero => intro r; simpa only [Nat.add_zero, pow_zero, mul_one] using hbase r
    | succ d ih =>
      intro r
      have hnext := taoInvFiberAvg_step_le hm (Nat.le_add_right m d) hlam
        (mul_nonneg (le_of_lt hM0_pos) (pow_nonneg (le_of_lt hρ) d))
        hv_pos hp_pos hp_le_Kv hKv2u_le_q hcontract ih r
      have hrw : (M₀ * ρ ^ d) * ρ = M₀ * ρ ^ (d + 1) := by rw [pow_succ]; ring
      simpa only [Nat.add_assoc, hrw] using hnext
  set C : ℝ := M₀ * taoHaarAvg u
  have hC_pos : 0 < C := mul_pos hM0_pos (mul_pos (by positivity)
    (Finset.sum_pos (fun r _ => hu_pos r) hne))
  refine ⟨C, hC_pos, fun k hk => ?_⟩
  obtain ⟨d, rfl⟩ : ∃ d, k = m + d := ⟨k - m, by omega⟩
  rw [Nat.add_sub_cancel_left]
  have havg_H : taoHaarAvg (fun i : Fin (3 ^ (m + d - 1)) => (taoDensityLam lam (m + d) i)⁻¹) =
      taoHaarAvg (taoInvFiberAvg hm (Nat.le_add_right m d) lam) := by
    unfold taoHaarAvg
    have hpow_tot : 3 ^ d * 3 ^ (m - 1) = 3 ^ (m + d - 1) := by rw [← pow_add]; congr 1; omega
    let e : Fin (3 ^ (m - 1)) × Fin (3 ^ d) ≃ Fin (3 ^ (m + d - 1)) :=
      { toFun := fun p => ⟨p.1.val + p.2.val * 3 ^ (m - 1), by rw [← hpow_tot]; exact nat_add_mul_lt p.1.isLt p.2.isLt⟩
        invFun := fun i => (⟨i.val % 3 ^ (m - 1), Nat.mod_lt _ (w3pow_pos _)⟩,
          ⟨i.val / 3 ^ (m - 1), Nat.div_lt_of_lt_mul (by rw [mul_comm, hpow_tot]; exact i.isLt)⟩)
        left_inv := fun ⟨r, s⟩ => by
          ext
          · dsimp only; rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt]
          · dsimp only; rw [Nat.add_mul_div_right _ _ (w3pow_pos _), Nat.div_eq_of_lt r.isLt, zero_add]
        right_inv := fun i => by ext; dsimp only; rw [mul_comm, Nat.mod_add_div] }
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    unfold taoInvFiberAvg
    simp only [Nat.add_sub_cancel_left, ← Finset.mul_sum]
    have hpowR : ((3 ^ (m + d - 1) : ℕ) : ℝ) = ((3 ^ (m - 1) : ℕ) : ℝ) * (3 : ℝ) ^ d := by
      have : 3 ^ (m + d - 1) = 3 ^ (m - 1) * 3 ^ d := by rw [← pow_add]; congr 1; omega
      exact_mod_cast this
    rw [hpowR]
    have h3m : ((3 ^ (m - 1) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (w3pow_pos _))
    have h3d : (3 : ℝ) ^ d ≠ 0 := by positivity
    field_simp [h3m, h3d]
    apply Finset.sum_congr rfl; intro r _
    exact Fintype.sum_equiv (finCongr (by rw [Nat.add_sub_cancel_left])) _ _ fun _ => rfl
  rw [havg_H]
  have hsum_le : ∑ r : Fin (3 ^ (m - 1)), taoInvFiberAvg hm (Nat.le_add_right m d) lam r ≤
      (M₀ * ρ ^ d) * ∑ r : Fin (3 ^ (m - 1)), u r := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun r _ => hind d r
  unfold taoHaarAvg
  have hmul := mul_le_mul_of_nonneg_left hsum_le (by positivity : (0 : ℝ) ≤ 1 / ((3 ^ (m - 1) : ℕ) : ℝ))
  dsimp only [C, taoHaarAvg]
  calc (1 / ((3 ^ (m - 1) : ℕ) : ℝ)) * ∑ r, taoInvFiberAvg hm (Nat.le_add_right m d) lam r
      ≤ (1 / ((3 ^ (m - 1) : ℕ) : ℝ)) * ((M₀ * ρ ^ d) * ∑ r, u r) := hmul
    _ = (M₀ * ((1 / ((3 ^ (m - 1) : ℕ) : ℝ)) * ∑ r, u r)) * ρ ^ d := by ring

end MinimaxDualityAndSparseResolvent


/-!
## 7B. Concrete `m = 7` Sparse-Resolvent `TriTree` Certificate & Unconditional `γ = 9/10` Decay
-/

section ConcreteM7Certificate

/-- Target deformation parameter `λ₀ = 2^(9/10)` (`γ = log₂ λ₀ = 9/10 = 0.90`). -/
private noncomputable def wall1Lam0 : ℝ := (2 : ℝ) ^ ((9 : ℝ) / 10)

private theorem wall1Lam0_gt_one : 1 < wall1Lam0 :=
  Real.one_lt_rpow (by norm_num) (by norm_num)

private theorem wall1Lam0_pos : 0 < wall1Lam0 :=
  lt_trans zero_lt_one wall1Lam0_gt_one

private theorem two_rpow_log3_div_log2 : (2 : ℝ) ^ (Real.log 3 / Real.log 2) = 3 := by
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
      mul_div_cancel₀ _ (ne_of_gt (Real.log_pos (by norm_num : (1 : ℝ) < 2))),
      Real.exp_log (by norm_num : (0 : ℝ) < 3)]

/-- Exact 5th-power rational bracket for `w₄ = λ₀^(-2) = 2^(-9/5) ∈ [2871/10000, 2872/10000]`. -/
private theorem wall1Lam0_w4_bounds :
    (2871 / 10000 : ℝ) ≤ wall1Lam0 ^ (-2 : ℝ) ∧ wall1Lam0 ^ (-2 : ℝ) ≤ (2872 / 10000 : ℝ) := by
  have h5 : (wall1Lam0 ^ (-2 : ℝ)) ^ (5 : ℕ) = 1 / 512 := by
    dsimp only [wall1Lam0]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        show (9 / 10 : ℝ) * (-2) * (5 : ℕ) = ((-9 : ℤ) : ℝ) by norm_num,
        Real.rpow_intCast]
    norm_num
  have hnn : 0 ≤ wall1Lam0 ^ (-2 : ℝ) := Real.rpow_nonneg (le_of_lt wall1Lam0_pos) _
  exact ⟨le_of_pow_le_pow_left₀ (by decide : 5 ≠ 0) hnn (by rw [h5]; norm_num),
         le_of_pow_le_pow_left₀ (by decide : 5 ≠ 0) (by norm_num) (by rw [h5]; norm_num)⟩

/-- Exact 10th-power rational bracket for `w₁ = λ₀^(log₂ 3 - 2) = 3^(9/10)/2^(9/5) ∈ [7718/10000, 7719/10000]`. -/
private theorem wall1Lam0_w1_bounds :
    (7718 / 10000 : ℝ) ≤ wall1Lam0 ^ (Real.log 3 / Real.log 2 - 2) ∧
    wall1Lam0 ^ (Real.log 3 / Real.log 2 - 2) ≤ (7719 / 10000 : ℝ) := by
  have h10 : (wall1Lam0 ^ (Real.log 3 / Real.log 2 - 2)) ^ (10 : ℕ) = 19683 / 262144 := by
    dsimp only [wall1Lam0]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        show (9 / 10 : ℝ) * (Real.log 3 / Real.log 2 - 2) * (10 : ℕ) =
          (Real.log 3 / Real.log 2) * (9 : ℕ) + ((-18 : ℤ) : ℝ) by push_cast; ring,
        Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), two_rpow_log3_div_log2,
        Real.rpow_natCast, Real.rpow_intCast]
    norm_num
  have hnn : 0 ≤ wall1Lam0 ^ (Real.log 3 / Real.log 2 - 2) := Real.rpow_nonneg (le_of_lt wall1Lam0_pos) _
  exact ⟨le_of_pow_le_pow_left₀ (by decide : 10 ≠ 0) hnn (by rw [h10]; norm_num),
         le_of_pow_le_pow_left₀ (by decide : 10 ≠ 0) (by norm_num) (by rw [h10]; norm_num)⟩

/-- Exact 10th-power rational bracket for `w₃ = λ₀^(log₂ 3 - 1) = 3^(9/10)/2^(9/10) ∈ [14403/10000, 14404/10000]`. -/
private theorem wall1Lam0_w3_bounds :
    (14403 / 10000 : ℝ) ≤ wall1Lam0 ^ (Real.log 3 / Real.log 2 - 1) ∧
    wall1Lam0 ^ (Real.log 3 / Real.log 2 - 1) ≤ (14404 / 10000 : ℝ) := by
  have h10 : (wall1Lam0 ^ (Real.log 3 / Real.log 2 - 1)) ^ (10 : ℕ) = 19683 / 512 := by
    dsimp only [wall1Lam0]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        show (9 / 10 : ℝ) * (Real.log 3 / Real.log 2 - 1) * (10 : ℕ) =
          (Real.log 3 / Real.log 2) * (9 : ℕ) + ((-9 : ℤ) : ℝ) by push_cast; ring,
        Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), two_rpow_log3_div_log2,
        Real.rpow_natCast, Real.rpow_intCast]
    norm_num
  have hnn : 0 ≤ wall1Lam0 ^ (Real.log 3 / Real.log 2 - 1) := Real.rpow_nonneg (le_of_lt wall1Lam0_pos) _
  exact ⟨le_of_pow_le_pow_left₀ (by decide : 10 ≠ 0) hnn (by rw [h10]; norm_num),
         le_of_pow_le_pow_left₀ (by decide : 10 ≠ 0) (by norm_num) (by rw [h10]; norm_num)⟩

private def w7Mk3 (a b c : ℕ) : TriTree := .node (.leaf a) (.leaf b) (.leaf c)

private def w7CheckRange (p : ℕ → Bool) (base : ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 => p (base + n) && w7CheckRange p base n

private theorem w7CheckRange_spec (p : ℕ → Bool) (base n : ℕ)
    (h : w7CheckRange p base n = true) : ∀ j < n, p (base + j) = true := by
  induction n with
  | zero => intro j hj; omega
  | succ n ih =>
    intro j hj
    simp only [w7CheckRange, Bool.and_eq_true] at h
    by_cases hjn : j = n
    · subst hjn; exact h.1
    · exact ih h.2 j (by omega)

private theorem w7CheckRange_729_at (p : ℕ → Bool) (base : ℕ)
    (h0 : w7CheckRange p (base + 0) 81 = true)
    (h1 : w7CheckRange p (base + 81) 81 = true)
    (h2 : w7CheckRange p (base + 162) 81 = true)
    (h3 : w7CheckRange p (base + 243) 81 = true)
    (h4 : w7CheckRange p (base + 324) 81 = true)
    (h5 : w7CheckRange p (base + 405) 81 = true)
    (h6 : w7CheckRange p (base + 486) 81 = true)
    (h7 : w7CheckRange p (base + 567) 81 = true)
    (h8 : w7CheckRange p (base + 648) 81 = true) :
    ∀ j < 729, p (base + j) = true := by
  intro j hj
  by_cases c0 : j < 81
  · simpa only [Nat.add_zero] using w7CheckRange_spec p (base + 0) 81 h0 j c0
  by_cases c1 : j < 162
  · have := w7CheckRange_spec p (base + 81) 81 h1 (j - 81) (by omega)
    rwa [show base + 81 + (j - 81) = base + j by omega] at this
  by_cases c2 : j < 243
  · have := w7CheckRange_spec p (base + 162) 81 h2 (j - 162) (by omega)
    rwa [show base + 162 + (j - 162) = base + j by omega] at this
  by_cases c3 : j < 324
  · have := w7CheckRange_spec p (base + 243) 81 h3 (j - 243) (by omega)
    rwa [show base + 243 + (j - 243) = base + j by omega] at this
  by_cases c4 : j < 405
  · have := w7CheckRange_spec p (base + 324) 81 h4 (j - 324) (by omega)
    rwa [show base + 324 + (j - 324) = base + j by omega] at this
  by_cases c5 : j < 486
  · have := w7CheckRange_spec p (base + 405) 81 h5 (j - 405) (by omega)
    rwa [show base + 405 + (j - 405) = base + j by omega] at this
  by_cases c6 : j < 567
  · have := w7CheckRange_spec p (base + 486) 81 h6 (j - 486) (by omega)
    rwa [show base + 486 + (j - 486) = base + j by omega] at this
  by_cases c7 : j < 648
  · have := w7CheckRange_spec p (base + 567) 81 h7 (j - 567) (by omega)
    rwa [show base + 567 + (j - 567) = base + j by omega] at this
  · have := w7CheckRange_spec p (base + 648) 81 h8 (j - 648) (by omega)
    rwa [show base + 648 + (j - 648) = base + j by omega] at this

private theorem w7CheckRange_729 (p : ℕ → Bool)
    (h0 : w7CheckRange p 0 81 = true)
    (h1 : w7CheckRange p 81 81 = true)
    (h2 : w7CheckRange p 162 81 = true)
    (h3 : w7CheckRange p 243 81 = true)
    (h4 : w7CheckRange p 324 81 = true)
    (h5 : w7CheckRange p 405 81 = true)
    (h6 : w7CheckRange p 486 81 = true)
    (h7 : w7CheckRange p 567 81 = true)
    (h8 : w7CheckRange p 648 81 = true) :
    ∀ r < 729, p r = true := fun r hr => by
  simpa only [Nat.zero_add] using w7CheckRange_729_at p 0 h0 h1 h2 h3 h4 h5 h6 h7 h8 r hr

private theorem w7CheckRange_2187 (p : ℕ → Bool)
    (b0 : ∀ j < 729, p (0 + j) = true)
    (b1 : ∀ j < 729, p (729 + j) = true)
    (b2 : ∀ j < 729, p (1458 + j) = true) :
    ∀ i < 2187, p i = true := by
  intro i hi
  by_cases c0 : i < 729
  · simpa only [Nat.zero_add] using b0 i c0
  by_cases c1 : i < 1458
  · have := b1 (i - 729) (by omega)
    rwa [show 729 + (i - 729) = i by omega] at this
  · have := b2 (i - 1458) (by omega)
    rwa [show 1458 + (i - 1458) = i by omega] at this

-- Depth-6 certificate tree for `v` (729 entries)
private def wall1M7V_0 : TriTree :=
  .node
    (.node
      (.node (w7Mk3 8015 3210 5424) (w7Mk3 4886 2062 7525) (w7Mk3 11178 1507 11115))
      (.node (w7Mk3 6170 2074 2778) (w7Mk3 6066 2259 11369) (w7Mk3 8427 1596 4248))
      (.node (w7Mk3 7181 3966 5663) (w7Mk3 5057 1960 12785) (w7Mk3 9097 2810 6818)))
    (.node
      (.node (w7Mk3 5313 3641 6177) (w7Mk3 5248 4138 8109) (w7Mk3 12168 2220 19298))
      (.node (w7Mk3 4328 2066 3773) (w7Mk3 4653 3097 9481) (w7Mk3 7223 3177 11113))
      (.node (w7Mk3 26906 1959 6789) (w7Mk3 3843 1670 17297) (w7Mk3 18203 1349 28116)))
    (.node
      (.node (w7Mk3 7867 9138 4451) (w7Mk3 4815 2144 6526) (w7Mk3 32687 1270 13549))
      (.node (w7Mk3 4910 2510 5599) (w7Mk3 5557 1617 28587) (w7Mk3 7112 1201 10410))
      (.node (w7Mk3 8676 3862 3942) (w7Mk3 7407 1156 20918) (w7Mk3 13810 1911 50323)))

private def wall1M7V_1 : TriTree :=
  .node
    (.node
      (.node (w7Mk3 6125 8569 10393) (w7Mk3 4886 3222 7643) (w7Mk3 20656 1906 12908))
      (.node (w7Mk3 6823 2514 2762) (w7Mk3 6554 1975 7076) (w7Mk3 7892 1524 7131))
      (.node (w7Mk3 8361 4685 4036) (w7Mk3 9784 1311 12538) (w7Mk3 11129 1939 12939)))
    (.node
      (.node (w7Mk3 4706 5624 6615) (w7Mk3 4505 3213 8990) (w7Mk3 12677 1214 24085))
      (.node (w7Mk3 5052 3127 3520) (w7Mk3 6632 2788 11191) (w7Mk3 8400 1873 15467))
      (.node (w7Mk3 14411 1992 5239) (w7Mk3 5084 1312 32367) (w7Mk3 8564 1227 19712)))
    (.node
      (.node (w7Mk3 11722 13161 4558) (w7Mk3 7730 2453 12756) (w7Mk3 17158 1488 11226))
      (.node (w7Mk3 4477 2455 4768) (w7Mk3 5104 1299 15613) (w7Mk3 7193 2903 5958))
      (.node (w7Mk3 8321 2180 4159) (w7Mk3 6792 1363 12632) (w7Mk3 28400 1312 16243)))

private def wall1M7V_2 : TriTree :=
  .node
    (.node
      (.node (w7Mk3 10785 3647 6451) (w7Mk3 4380 4845 8438) (w7Mk3 20854 1420 11985))
      (.node (w7Mk3 4467 2388 2883) (w7Mk3 11064 2760 8120) (w7Mk3 8503 1302 5059))
      (.node (w7Mk3 12060 5441 4390) (w7Mk3 4749 1772 14085) (w7Mk3 6820 1452 16675)))
    (.node
      (.node (w7Mk3 7598 3494 3829) (w7Mk3 4410 7727 6808) (w7Mk3 11420 1383 33740))
      (.node (w7Mk3 5814 2042 2704) (w7Mk3 7685 1759 13506) (w7Mk3 9540 1882 6151))
      (.node (w7Mk3 10203 3196 5248) (w7Mk3 4697 1451 27562) (w7Mk3 11479 1460 17576)))
    (.node
      (.node (w7Mk3 16207 4927 3901) (w7Mk3 5848 2390 8527) (w7Mk3 31821 1258 21419))
      (.node (w7Mk3 4708 2442 4841) (w7Mk3 5117 2182 13251) (w7Mk3 13235 2207 8006))
      (.node (w7Mk3 7467 3296 3356) (w7Mk3 5683 1352 30168) (w7Mk3 15230 1632 21629)))

private def wall1M7V_3 : TriTree :=
  .node
    (.node
      (.node (w7Mk3 7832 3625 7375) (w7Mk3 4422 2240 6481) (w7Mk3 12622 1586 12261))
      (.node (w7Mk3 7488 1996 2634) (w7Mk3 7346 2040 7448) (w7Mk3 8739 1305 4765))
      (.node (w7Mk3 7799 3359 6522) (w7Mk3 5469 1627 15067) (w7Mk3 7870 1806 7710)))
    (.node
      (.node (w7Mk3 5632 4276 7475) (w7Mk3 5522 3055 8559) (w7Mk3 13710 2700 17605))
      (.node (w7Mk3 4377 2713 2930) (w7Mk3 4183 2226 10659) (w7Mk3 6952 2545 6171))
      (.node (w7Mk3 15680 2303 9188) (w7Mk3 3482 2104 20956) (w7Mk3 13450 1463 50135)))
    (.node
      (.node (w7Mk3 7105 4934 3976) (w7Mk3 5019 2409 9401) (w7Mk3 26821 1540 20507))
      (.node (w7Mk3 4024 2446 4677) (w7Mk3 4546 1701 17280) (w7Mk3 8796 1179 8035))
      (.node (w7Mk3 9229 3566 4140) (w7Mk3 6655 1298 18180) (w7Mk3 11697 1351 34144)))

private def wall1M7V_4 : TriTree :=
  .node
    (.node
      (.node (w7Mk3 9444 5348 8376) (w7Mk3 6440 3491 8084) (w7Mk3 29840 1476 11298))
      (.node (w7Mk3 5666 3348 2383) (w7Mk3 9136 2595 8435) (w7Mk3 7078 2006 5779))
      (.node (w7Mk3 11221 5885 4283) (w7Mk3 6289 1497 20046) (w7Mk3 7192 1755 10252)))
    (.node
      (.node (w7Mk3 5374 3878 5724) (w7Mk3 6636 3358 7279) (w7Mk3 14890 1925 32327))
      (.node (w7Mk3 4651 4892 3075) (w7Mk3 7147 2302 12648) (w7Mk3 8756 1742 10560))
      (.node (w7Mk3 10636 2613 4036) (w7Mk3 3813 1243 17744) (w7Mk3 10261 1104 17589)))
    (.node
      (.node (w7Mk3 6879 9387 3474) (w7Mk3 9402 2492 9761) (w7Mk3 20506 1403 13251))
      (.node (w7Mk3 4925 2266 3385) (w7Mk3 5307 1351 11333) (w7Mk3 9446 1905 8849))
      (.node (w7Mk3 6670 2459 5997) (w7Mk3 5313 1286 11608) (w7Mk3 16314 1950 11605)))

private def wall1M7V_5 : TriTree :=
  .node
    (.node
      (.node (w7Mk3 7751 5989 6024) (w7Mk3 4320 3463 8220) (w7Mk3 18228 1266 13433))
      (.node (w7Mk3 4566 2740 4053) (w7Mk3 8861 4654 7001) (w7Mk3 9489 1469 5327))
      (.node (w7Mk3 10825 4374 4663) (w7Mk3 6751 2150 10171) (w7Mk3 8019 1571 11858)))
    (.node
      (.node (w7Mk3 6328 3937 3823) (w7Mk3 5085 4503 6098) (w7Mk3 19583 1441 27625))
      (.node (w7Mk3 7327 2526 2906) (w7Mk3 6516 2712 11978) (w7Mk3 7351 2624 7427))
      (.node (w7Mk3 11189 2065 4815) (w7Mk3 5096 1336 48430) (w7Mk3 12555 1095 24358)))
    (.node
      (.node (w7Mk3 11705 5889 4161) (w7Mk3 4227 1916 7440) (w7Mk3 17180 1240 30943))
      (.node (w7Mk3 6895 2725 3033) (w7Mk3 4143 1817 13872) (w7Mk3 10890 1871 6720))
      (.node (w7Mk3 8390 3605 3543) (w7Mk3 4059 1980 18918) (w7Mk3 10874 1166 49434)))

private def wall1M7V_6 : TriTree :=
  .node
    (.node
      (.node (w7Mk3 9707 3334 9583) (w7Mk3 5363 1996 8103) (w7Mk3 11611 1562 12918))
      (.node (w7Mk3 9623 1742 2791) (w7Mk3 6523 2322 8686) (w7Mk3 8518 1395 4149))
      (.node (w7Mk3 6949 3820 5382) (w7Mk3 5772 1240 12145) (w7Mk3 6936 2173 9506)))
    (.node
      (.node (w7Mk3 5924 3395 9692) (w7Mk3 5441 5438 11269) (w7Mk3 9998 1724 21728))
      (.node (w7Mk3 4568 3394 3230) (w7Mk3 4104 2438 7816) (w7Mk3 6065 4541 7902))
      (.node (w7Mk3 18570 2110 5336) (w7Mk3 4274 1582 19189) (w7Mk3 12417 1168 33055)))
    (.node
      (.node (w7Mk3 8085 6812 6532) (w7Mk3 5353 3265 11435) (w7Mk3 45830 1403 17992))
      (.node (w7Mk3 4520 2420 3868) (w7Mk3 4858 1526 21168) (w7Mk3 7640 1336 8163))
      (.node (w7Mk3 8542 5227 4481) (w7Mk3 4704 1410 12850) (w7Mk3 13303 2127 26252)))

private def wall1M7V_7 : TriTree :=
  .node
    (.node
      (.node (w7Mk3 7405 5932 14499) (w7Mk3 5181 2401 11030) (w7Mk3 18624 1294 18084))
      (.node (w7Mk3 4317 2412 2803) (w7Mk3 11776 3366 7429) (w7Mk3 8547 1466 6387))
      (.node (w7Mk3 12155 8156 3048) (w7Mk3 7567 1283 13818) (w7Mk3 8170 1364 10370)))
    (.node
      (.node (w7Mk3 4523 3280 4141) (w7Mk3 5141 2930 8172) (w7Mk3 11821 1679 17024))
      (.node (w7Mk3 6037 3801 3219) (w7Mk3 10110 2249 13257) (w7Mk3 11659 2110 8985))
      (.node (w7Mk3 18936 2260 6477) (w7Mk3 4564 1257 24264) (w7Mk3 7590 1000 16938)))
    (.node
      (.node (w7Mk3 9035 7702 4114) (w7Mk3 6002 2650 16457) (w7Mk3 18856 1849 11897))
      (.node (w7Mk3 4746 2033 3645) (w7Mk3 6984 1543 19354) (w7Mk3 11820 2053 6689))
      (.node (w7Mk3 8381 2947 5960) (w7Mk3 4569 1414 10898) (w7Mk3 20493 1526 18206)))

private def wall1M7V_8 : TriTree :=
  .node
    (.node
      (.node (w7Mk3 8488 5235 5668) (w7Mk3 3945 3109 7494) (w7Mk3 12699 1460 9857))
      (.node (w7Mk3 5211 2111 2667) (w7Mk3 15812 3361 9300) (w7Mk3 12911 1190 4788))
      (.node (w7Mk3 16872 3123 4003) (w7Mk3 6112 2763 12531) (w7Mk3 7347 1658 10116)))
    (.node
      (.node (w7Mk3 6431 2871 4476) (w7Mk3 4946 5333 7008) (w7Mk3 13503 1537 49650))
      (.node (w7Mk3 5509 2194 3393) (w7Mk3 4907 2127 17740) (w7Mk3 8314 3382 6456))
      (.node (w7Mk3 11694 2346 4124) (w7Mk3 4068 1734 33224) (w7Mk3 13398 1311 33562)))
    (.node
      (.node (w7Mk3 9612 5415 4692) (w7Mk3 6705 2407 6923) (w7Mk3 23721 1133 20119))
      (.node (w7Mk3 4905 3708 3438) (w7Mk3 4533 1847 14323) (w7Mk3 17036 1409 6067))
      (.node (w7Mk3 11370 3847 3802) (w7Mk3 4723 1409 20901) (w7Mk3 18946 1356 49995)))

private def wall1M7V : TriTree :=
  .node (.node wall1M7V_0 wall1M7V_1 wall1M7V_2)
        (.node wall1M7V_3 wall1M7V_4 wall1M7V_5)
        (.node wall1M7V_6 wall1M7V_7 wall1M7V_8)

-- Depth-6 certificate tree for `u` (729 entries)
private def wall1M7U_0 : TriTree :=
  .node
    (.node
      (.node (w7Mk3 6278 15677 9279) (w7Mk3 10299 24404 6687) (w7Mk3 4502 33392 4528))
      (.node (w7Mk3 8156 24261 18118) (w7Mk3 8296 22274 4427) (w7Mk3 5972 31535 11846))
      (.node (w7Mk3 7008 12689 8886) (w7Mk3 9950 25681 3936) (w7Mk3 5532 17910 7380)))
    (.node
      (.node (w7Mk3 9472 13823 8146) (w7Mk3 9589 12160 6206) (w7Mk3 4136 22669 2608))
      (.node (w7Mk3 11627 24363 13337) (w7Mk3 10816 16248 5308) (w7Mk3 6967 15838 4528))
      (.node (w7Mk3 1870 25694 7413) (w7Mk3 13093 30139 2909) (w7Mk3 2765 37308 1790)))
    (.node
      (.node (w7Mk3 6397 5507 11305) (w7Mk3 10452 23469 7711) (w7Mk3 1540 39631 3714))
      (.node (w7Mk3 10249 20051 8989) (w7Mk3 9056 31115 1760) (w7Mk3 7076 41888 4834))
      (.node (w7Mk3 5800 13029 12767) (w7Mk3 6794 43550 2406) (w7Mk3 3644 26333 1000)))

private def wall1M7U_1 : TriTree :=
  .node
    (.node
      (.node (w7Mk3 8216 5873 4842) (w7Mk3 10299 15617 6584) (w7Mk3 2436 26406 3899))
      (.node (w7Mk3 7375 20014 18222) (w7Mk3 7678 25475 7112) (w7Mk3 6377 33019 7057))
      (.node (w7Mk3 6019 10741 12467) (w7Mk3 5143 38376 4014) (w7Mk3 4522 25955 3889)))
    (.node
      (.node (w7Mk3 10694 8948 7608) (w7Mk3 11171 15661 5598) (w7Mk3 3970 41460 2089))
      (.node (w7Mk3 9962 16091 14295) (w7Mk3 7588 18052 4497) (w7Mk3 5991 26865 3254))
      (.node (w7Mk3 3492 25265 9606) (w7Mk3 9898 38362 1555) (w7Mk3 5876 40999 2553)))
    (.node
      (.node (w7Mk3 4293 3824 11040) (w7Mk3 6510 20514 3945) (w7Mk3 2933 33822 4483))
      (.node (w7Mk3 11241 20501 10554) (w7Mk3 9859 38744 3223) (w7Mk3 6996 17333 8446))
      (.node (w7Mk3 6047 23087 12099) (w7Mk3 7410 36923 3984) (w7Mk3 1772 38357 3098)))

private def wall1M7U_2 : TriTree :=
  .node
    (.node
      (.node (w7Mk3 4666 13799 7801) (w7Mk3 11490 10386 5964) (w7Mk3 2413 35429 4199))
      (.node (w7Mk3 11264 21076 17457) (w7Mk3 4548 18232 6198) (w7Mk3 5919 38658 9947))
      (.node (w7Mk3 4173 9249 11463) (w7Mk3 10596 28402 3573) (w7Mk3 7379 34650 3018)))
    (.node
      (.node (w7Mk3 6623 14402 13142) (w7Mk3 11412 6513 7392) (w7Mk3 4406 36395 1491))
      (.node (w7Mk3 8655 24639 18613) (w7Mk3 6548 28610 3726) (w7Mk3 5275 26735 8182))
      (.node (w7Mk3 4932 15746 9589) (w7Mk3 10714 34689 1826) (w7Mk3 4384 34466 2863)))
    (.node
      (.node (w7Mk3 3105 10213 12902) (w7Mk3 8605 21058 5902) (w7Mk3 1581 40009 2349))
      (.node (w7Mk3 10689 20610 10395) (w7Mk3 9835 23063 3798) (w7Mk3 3802 22801 6286))
      (.node (w7Mk3 6740 15266 14996) (w7Mk3 8855 37220 1668) (w7Mk3 3304 30834 2327)))

private def wall1M7U_3 : TriTree :=
  .node
    (.node
      (.node (w7Mk3 6426 13883 6824) (w7Mk3 11381 22470 7765) (w7Mk3 3987 31736 4104))
      (.node (w7Mk3 6721 25207 19105) (w7Mk3 6850 24665 6757) (w7Mk3 5758 38548 10561))
      (.node (w7Mk3 6453 14981 7716) (w7Mk3 9201 30927 3340) (w7Mk3 6395 27864 6527)))
    (.node
      (.node (w7Mk3 8935 11769 6732) (w7Mk3 9114 16475 5880) (w7Mk3 3671 18638 2858))
      (.node (w7Mk3 11496 18551 17175) (w7Mk3 12029 22608 4721) (w7Mk3 7239 19775 8154))
      (.node (w7Mk3 3209 21854 5477) (w7Mk3 14452 23915 2401) (w7Mk3 3742 34387 1004)))
    (.node
      (.node (w7Mk3 7083 10200 12657) (w7Mk3 10026 20886 5353) (w7Mk3 1876 32676 2454))
      (.node (w7Mk3 12506 20572 10760) (w7Mk3 11070 29583 2912) (w7Mk3 5721 42699 6263))
      (.node (w7Mk3 5452 14112 12154) (w7Mk3 7562 38772 2768) (w7Mk3 4302 37256 1474)))

private def wall1M7U_4 : TriTree :=
  .node
    (.node
      (.node (w7Mk3 5329 9409 6008) (w7Mk3 7815 14416 6225) (w7Mk3 1686 34084 4454))
      (.node (w7Mk3 8881 15030 21119) (w7Mk3 5508 19395 5966) (w7Mk3 7110 25090 8708))
      (.node (w7Mk3 4485 8551 11748) (w7Mk3 8002 33627 2510) (w7Mk3 6998 28670 4909)))
    (.node
      (.node (w7Mk3 9364 12978 8792) (w7Mk3 7583 14985 6913) (w7Mk3 3380 26136 1557))
      (.node (w7Mk3 10821 10286 16366) (w7Mk3 7041 21863 3979) (w7Mk3 5748 28887 4765))
      (.node (w7Mk3 4731 19262 12467) (w7Mk3 13199 40489 2836) (w7Mk3 4904 45594 2861)))
    (.node
      (.node (w7Mk3 7316 5361 14484) (w7Mk3 5352 20198 5156) (w7Mk3 2454 35862 3798))
      (.node (w7Mk3 10219 22205 14864) (w7Mk3 9482 37239 4440) (w7Mk3 5327 26422 5687))
      (.node (w7Mk3 7544 20462 8392) (w7Mk3 9471 39143 4335) (w7Mk3 3085 25801 4336)))

private def wall1M7U_5 : TriTree :=
  .node
    (.node
      (.node (w7Mk3 6492 8403 8354) (w7Mk3 11650 14531 6122) (w7Mk3 2761 39739 3746))
      (.node (w7Mk3 11020 18369 12415) (w7Mk3 5679 10813 7188) (w7Mk3 5303 34248 9447))
      (.node (w7Mk3 4649 11506 10792) (w7Mk3 7454 23402 4948) (w7Mk3 6276 32039 4244)))
    (.node
      (.node (w7Mk3 7952 12782 13162) (w7Mk3 9897 11176 8252) (w7Mk3 2570 34912 1822))
      (.node (w7Mk3 6868 19923 17318) (w7Mk3 7723 18555 4201) (w7Mk3 6846 19180 6776))
      (.node (w7Mk3 4498 24367 10452) (w7Mk3 9875 37681 1039) (w7Mk3 4008 45961 2066)))
    (.node
      (.node (w7Mk3 4299 8546 12094) (w7Mk3 11906 26271 6763) (w7Mk3 2929 40568 1626))
      (.node (w7Mk3 7298 18467 16590) (w7Mk3 12148 27691 3628) (w7Mk3 4621 26893 7489))
      (.node (w7Mk3 5998 13958 14203) (w7Mk3 12399 25414 2660) (w7Mk3 4628 43174 1018)))

private def wall1M7U_6 : TriTree :=
  .node
    (.node
      (.node (w7Mk3 5184 15093 5251) (w7Mk3 9384 25218 6210) (w7Mk3 4334 32209 3896))
      (.node (w7Mk3 5229 28892 18032) (w7Mk3 7715 21675 5794) (w7Mk3 5908 36069 12130))
      (.node (w7Mk3 7242 13173 9351) (w7Mk3 8719 40590 4144) (w7Mk3 7256 23157 5294)))
    (.node
      (.node (w7Mk3 8495 14824 5192) (w7Mk3 9250 9254 4466) (w7Mk3 5033 29195 2316))
      (.node (w7Mk3 11017 14825 15578) (w7Mk3 12262 20644 6439) (w7Mk3 8297 11083 6368))
      (.node (w7Mk3 2710 23852 9431) (w7Mk3 11774 31808 2623) (w7Mk3 4053 43080 1522)))
    (.node
      (.node (w7Mk3 6225 7387 7704) (w7Mk3 9401 15413 4401) (w7Mk3 1098 35864 2797))
      (.node (w7Mk3 11134 20794 13010) (w7Mk3 10358 32983 2377) (w7Mk3 6587 37662 6165))
      (.node (w7Mk3 5891 9627 11231) (w7Mk3 10699 35689 3916) (w7Mk3 3783 23659 1917)))

private def wall1M7U_7 : TriTree :=
  .node
    (.node
      (.node (w7Mk3 6795 8484 3471) (w7Mk3 9713 20958 4563) (w7Mk3 2702 38899 2783))
      (.node (w7Mk3 11656 20862 17953) (w7Mk3 4274 14949 6773) (w7Mk3 5887 34331 7879))
      (.node (w7Mk3 4140 6170 16510) (w7Mk3 6650 39225 3642) (w7Mk3 6159 36899 4853)))
    (.node
      (.node (w7Mk3 11126 15344 12152) (w7Mk3 9788 17175 6158) (w7Mk3 4257 29965 2956))
      (.node (w7Mk3 8336 13240 15632) (w7Mk3 4978 22375 3796) (w7Mk3 4316 23853 5601))
      (.node (w7Mk3 2658 22267 7770) (w7Mk3 11027 40032 2074) (w7Mk3 6630 50323 2971)))
    (.node
      (.node (w7Mk3 5570 6534 12232) (w7Mk3 8384 18987 3058) (w7Mk3 2669 27212 4230))
      (.node (w7Mk3 10603 24758 13808) (w7Mk3 7205 32608 2600) (w7Mk3 4257 24518 7524))
      (.node (w7Mk3 6005 17077 8443) (w7Mk3 11015 35584 4618) (w7Mk3 2456 32981 2764)))

private def wall1M7U_8 : TriTree :=
  .node
    (.node
      (.node (w7Mk3 5929 9614 8878) (w7Mk3 12756 16188 6715) (w7Mk3 3963 34462 5105))
      (.node (w7Mk3 9657 23839 18867) (w7Mk3 3183 14971 5411) (w7Mk3 3898 42301 10511))
      (.node (w7Mk3 2983 16115 12571) (w7Mk3 8233 18210 4016) (w7Mk3 6850 30360 4974)))
    (.node
      (.node (w7Mk3 7825 17527 11244) (w7Mk3 10174 9436 7181) (w7Mk3 3727 32735 1014))
      (.node (w7Mk3 9134 22938 14831) (w7Mk3 10256 23663 2837) (w7Mk3 6053 14881 7795))
      (.node (w7Mk3 4303 21448 12203) (w7Mk3 12371 29028 1515) (w7Mk3 3756 38397 1499)))
    (.node
      (.node (w7Mk3 5236 9294 10725) (w7Mk3 7506 20909 7269) (w7Mk3 2121 44419 2501))
      (.node (w7Mk3 10260 13572 14636) (w7Mk3 11102 27247 3514) (w7Mk3 2954 35713 8295))
      (.node (w7Mk3 4426 13080 13237) (w7Mk3 10654 35728 2408) (w7Mk3 2656 37099 1007)))

private def wall1M7U : TriTree :=
  .node (.node wall1M7U_0 wall1M7U_1 wall1M7U_2)
        (.node wall1M7U_3 wall1M7U_4 wall1M7U_5)
        (.node wall1M7U_6 wall1M7U_7 wall1M7U_8)

-- Depth-7 certificate tree for `p_lo` (2187 entries)
private def wall1M7PLo_0 : TriTree :=
  .node
    (.node
      (.node (w7Mk3 7685 3011 5224) (w7Mk3 4343 2339 7538) (w7Mk3 10488 1463 11347))
      (.node (w7Mk3 6013 2094 2685) (w7Mk3 6419 2283 9585) (w7Mk3 8430 1504 4390))
      (.node (w7Mk3 8149 3492 5223) (w7Mk3 4917 1744 12688) (w7Mk3 8734 3612 6652)))
    (.node
      (.node (w7Mk3 5190 3781 6609) (w7Mk3 5098 5037 7637) (w7Mk3 14002 1774 18861))
      (.node (w7Mk3 4148 2004 4639) (w7Mk3 5808 4110 9536) (w7Mk3 7297 2593 9242))
      (.node (w7Mk3 26649 1792 6976) (w7Mk3 4175 1837 18069) (w7Mk3 24070 1188 28310)))
    (.node
      (.node (w7Mk3 7954 12369 3662) (w7Mk3 5198 2433 7127) (w7Mk3 45679 1464 14142))
      (.node (w7Mk3 4534 3087 5615) (w7Mk3 5239 1545 39587) (w7Mk3 8066 1357 10460))
      (.node (w7Mk3 9589 3098 3930) (w7Mk3 6927 1231 26685) (w7Mk3 12166 1792 40857)))

private def wall1M7PLo_1 : TriTree :=
  .node
    (.node
      (.node (w7Mk3 5857 6861 13964) (w7Mk3 4696 3302 7341) (w7Mk3 22057 2395 9917))
      (.node (w7Mk3 6077 2962 2719) (w7Mk3 6874 1919 7802) (w7Mk3 7282 1534 8625))
      (.node (w7Mk3 8399 4802 3840) (w7Mk3 12583 1280 12057) (w7Mk3 11214 1859 15558)))
    (.node
      (.node (w7Mk3 4646 4721 6444) (w7Mk3 4302 2960 11113) (w7Mk3 13170 1178 30502))
      (.node (w7Mk3 6026 3125 3751) (w7Mk3 6036 2629 9434) (w7Mk3 8477 1718 15381))
      (.node (w7Mk3 17547 2043 5620) (w7Mk3 4559 1231 30457) (w7Mk3 8734 1347 18898)))
    (.node
      (.node (w7Mk3 11648 17046 4315) (w7Mk3 6180 2442 9813) (w7Mk3 20290 1559 10546))
      (.node (w7Mk3 4152 2373 4120) (w7Mk3 5191 1375 13004) (w7Mk3 6982 3840 6417))
      (.node (w7Mk3 9104 2064 4349) (w7Mk3 6230 1200 16606) (w7Mk3 23363 1341 19090)))

private def wall1M7PLo_2 : TriTree :=
  .node
    (.node
      (.node (w7Mk3 14316 3264 8630) (w7Mk3 5031 6562 7563) (w7Mk3 19795 1317 13453))
      (.node (w7Mk3 4971 2034 2294) (w7Mk3 9034 2645 7911) (w7Mk3 8458 1203 5522))
      (.node (w7Mk3 12985 7181 4953) (w7Mk3 5168 1943 12769) (w7Mk3 6244 1624 23066)))
    (.node
      (.node (w7Mk3 7653 3540 3492) (w7Mk3 4344 6292 7796) (w7Mk3 12777 1463 46940))
      (.node (w7Mk3 6400 2048 3232) (w7Mk3 6687 1895 17895) (w7Mk3 10699 1810 6991))
      (.node (w7Mk3 11680 2660 5143) (w7Mk3 4141 1442 25591) (w7Mk3 14335 1795 16509)))
    (.node
      (.node (w7Mk3 13297 5013 4382) (w7Mk3 6864 2333 7829) (w7Mk3 43084 1157 22965))
      (.node (w7Mk3 4773 2391 5518) (w7Mk3 6192 2598 14998) (w7Mk3 13750 2116 6540))
      (.node (w7Mk3 8477 2759 3197) (w7Mk3 5750 1483 41453) (w7Mk3 16658 1816 23825)))

private def wall1M7PLo_3 : TriTree :=
  .node
    (.node
      (.node (w7Mk3 9598 4685 5844) (w7Mk3 5102 2174 6882) (w7Mk3 10831 1698 12912))
      (.node (w7Mk3 7931 2278 2658) (w7Mk3 7329 2193 7135) (w7Mk3 10753 1405 4463))
      (.node (w7Mk3 6879 3620 5639) (w7Mk3 5870 1365 13127) (w7Mk3 7179 1854 7804)))
    (.node
      (.node (w7Mk3 5382 3756 9196) (w7Mk3 5283 2907 7181) (w7Mk3 12844 3697 20673))
      (.node (w7Mk3 3998 3350 2811) (w7Mk3 4727 2454 12013) (w7Mk3 6154 2375 6025))
      (.node (w7Mk3 17493 2061 12187) (w7Mk3 3542 2478 17313) (w7Mk3 10794 1410 48902)))
    (.node
      (.node (w7Mk3 6392 5313 3621) (w7Mk3 4921 1997 11536) (w7Mk3 29867 1811 19890))
      (.node (w7Mk3 4289 2508 3771) (w7Mk3 4515 1628 16142) (w7Mk3 8443 1307 8672))
      (.node (w7Mk3 8869 3465 3628) (w7Mk3 6243 1215 17006) (w7Mk3 10366 1260 25870)))

private def wall1M7PLo_4 : TriTree :=
  .node
    (.node
      (.node (w7Mk3 10502 4909 7751) (w7Mk3 5545 3302 8765) (w7Mk3 23898 1519 12784))
      (.node (w7Mk3 5849 2797 2449) (w7Mk3 10815 2812 7722) (w7Mk3 7175 2512 7719))
      (.node (w7Mk3 11503 4644 4550) (w7Mk3 6556 1417 20064) (w7Mk3 7010 1934 12082)))
    (.node
      (.node (w7Mk3 7004 4066 5337) (w7Mk3 8343 4595 8713) (w7Mk3 14125 1804 43772))
      (.node (w7Mk3 4321 3984 3340) (w7Mk3 7334 2636 11826) (w7Mk3 10318 1976 11046))
      (.node (w7Mk3 10510 3102 4273) (w7Mk3 3723 1371 18910) (w7Mk3 9900 1032 18053)))
    (.node
      (.node (w7Mk3 6685 7237 3602) (w7Mk3 7689 2544 10924) (w7Mk3 28188 1527 11281))
      (.node (w7Mk3 5033 2504 3334) (w7Mk3 5344 1354 12281) (w7Mk3 10103 1954 9934))
      (.node (w7Mk3 6389 2580 6235) (w7Mk3 5517 1362 11725) (w7Mk3 16726 2427 11477)))

private def wall1M7PLo_5 : TriTree :=
  .node
    (.node
      (.node (w7Mk3 8018 5265 7012) (w7Mk3 4682 4489 8448) (w7Mk3 18550 1286 12755))
      (.node (w7Mk3 4461 2185 4812) (w7Mk3 9727 6317 7054) (w7Mk3 8253 1333 4771))
      (.node (w7Mk3 11212 5174 4098) (w7Mk3 6476 1683 10539) (w7Mk3 10296 1968 9428)))
    (.node
      (.node (w7Mk3 5468 4915 4149) (w7Mk3 5584 4139 5612) (w7Mk3 16447 1505 30549))
      (.node (w7Mk3 7242 3074 3190) (w7Mk3 6366 2867 11493) (w7Mk3 6434 2639 6278))
      (.node (w7Mk3 10313 2281 4902) (w7Mk3 4784 1552 39254) (w7Mk3 14351 1158 29858)))
    (.node
      (.node (w7Mk3 15511 5665 4183) (w7Mk3 4105 1912 6935) (w7Mk3 17112 1304 25261))
      (.node (w7Mk3 5682 3247 2731) (w7Mk3 4115 1788 14598) (w7Mk3 10885 2014 6626))
      (.node (w7Mk3 10729 3481 3269) (w7Mk3 4381 2409 17498) (w7Mk3 10519 1236 49480)))

private def wall1M7PLo_6 : TriTree :=
  .node
    (.node
      (.node (w7Mk3 9160 3858 8168) (w7Mk3 4452 2135 9641) (w7Mk3 10357 1946 12185))
      (.node (w7Mk3 13038 1763 2754) (w7Mk3 5984 2197 8955) (w7Mk3 8712 1435 3760))
      (.node (w7Mk3 6833 3847 5058) (w7Mk3 4798 1149 11429) (w7Mk3 7119 2350 8705)))
    (.node
      (.node (w7Mk3 5661 3413 9942) (w7Mk3 5314 4795 9460) (w7Mk3 9171 1726 29548))
      (.node (w7Mk3 4290 2985 3341) (w7Mk3 4165 2461 8571) (w7Mk3 6638 5947 8594))
      (.node (w7Mk3 19465 2024 5728) (w7Mk3 4695 1693 22013) (w7Mk3 13144 1069 46953)))
    (.node
      (.node (w7Mk3 10475 8680 8154) (w7Mk3 6125 4137 10785) (w7Mk3 59376 1246 18636))
      (.node (w7Mk3 4541 2420 3511) (w7Mk3 4805 1490 16765) (w7Mk3 7559 1667 6557))
      (.node (w7Mk3 8506 6910 5341) (w7Mk3 5107 1301 15222) (w7Mk3 12870 1988 25847)))

private def wall1M7PLo_7 : TriTree :=
  .node
    (.node
      (.node (w7Mk3 8109 6332 14370) (w7Mk3 5433 2411 13909) (w7Mk3 19360 1235 14396))
      (.node (w7Mk3 4668 2433 2607) (w7Mk3 11196 3344 7794) (w7Mk3 8267 1490 5977))
      (.node (w7Mk3 15297 6707 2882) (w7Mk3 9224 1427 14364) (w7Mk3 6622 1483 13211)))
    (.node
      (.node (w7Mk3 4792 3668 4129) (w7Mk3 6385 3353 8066) (w7Mk3 12774 1970 17051))
      (.node (w7Mk3 7300 3947 3600) (w7Mk3 13376 2755 11787) (w7Mk3 11728 2104 9079))
      (.node (w7Mk3 17561 2061 6066) (w7Mk3 4001 1147 26958) (w7Mk3 7191 1016 19752)))
    (.node
      (.node (w7Mk3 7492 8574 4666) (w7Mk3 5646 2546 13111) (w7Mk3 17413 1591 10519))
      (.node (w7Mk3 4180 2059 3449) (w7Mk3 6697 2010 16910) (w7Mk3 15283 2105 7283))
      (.node (w7Mk3 7709 2842 5174) (w7Mk3 4673 1444 11938) (w7Mk3 27832 1583 17775)))

private def wall1M7PLo_8 : TriTree :=
  .node
    (.node
      (.node (w7Mk3 11060 5325 6297) (w7Mk3 3918 3218 7807) (w7Mk3 11371 1603 9215))
      (.node (w7Mk3 4855 1847 2730) (w7Mk3 13510 4453 11102) (w7Mk3 10462 1181 4763))
      (.node (w7Mk3 22857 3020 5013) (w7Mk3 5582 3743 11218) (w7Mk3 7591 1377 11371)))
    (.node
      (.node (w7Mk3 6301 2632 3831) (w7Mk3 4590 5588 7825) (w7Mk3 17384 1758 70111))
      (.node (w7Mk3 4673 2170 3560) (w7Mk3 5490 2328 17550) (w7Mk3 7088 3214 6420))
      (.node (w7Mk3 9641 1901 3812) (w7Mk3 3891 2095 25535) (w7Mk3 13030 1148 44858)))
    (.node
      (.node (w7Mk3 9214 4999 4515) (w7Mk3 5974 2213 6381) (w7Mk3 18668 1124 20440))
      (.node (w7Mk3 5297 3003 3561) (w7Mk3 4191 1809 13688) (w7Mk3 23865 1576 6025))
      (.node (w7Mk3 11309 3740 4287) (w7Mk3 4375 1520 16181) (w7Mk3 25013 1256 71560)))

private def wall1M7PLo_9 : TriTree :=
  .node
    (.node
      (.node (w7Mk3 7578 3267 5342) (w7Mk3 5880 2043 8256) (w7Mk3 11381 1418 12328))
      (.node (w7Mk3 6768 1884 2863) (w7Mk3 5286 2338 14462) (w7Mk3 8396 1910 4327))
      (.node (w7Mk3 7118 5034 6740) (w7Mk3 5659 1854 12811) (w7Mk3 8347 2748 6683)))
    (.node
      (.node (w7Mk3 5739 3593 6528) (w7Mk3 4941 4423 8693) (w7Mk3 12332 2291 17859))
      (.node (w7Mk3 4224 2172 3828) (w7Mk3 4626 3080 9647) (w7Mk3 6565 4249 14383))
      (.node (w7Mk3 21916 2137 8729) (w7Mk3 3905 1651 14904) (w7Mk3 15169 1572 31695)))
    (.node
      (.node (w7Mk3 8146 8587 5627) (w7Mk3 5097 2100 6271) (w7Mk3 34016 1121 11714))
      (.node (w7Mk3 5817 2143 7591) (w7Mk3 6654 1816 27708) (w7Mk3 7134 1073 8421))
      (.node (w7Mk3 7961 5105 3638) (w7Mk3 6744 1079 18437) (w7Mk3 17536 1919 48003)))

private def wall1M7PLo_10 : TriTree :=
  .node
    (.node
      (.node (w7Mk3 6601 11829 11038) (w7Mk3 4814 3527 8218) (w7Mk3 27609 1599 17173))
      (.node (w7Mk3 6458 2136 2740) (w7Mk3 6305 1892 7300) (w7Mk3 8013 1485 6068))
      (.node (w7Mk3 10134 4361 3829) (w7Mk3 9574 1497 12099) (w7Mk3 9267 2465 12240)))
    (.node
      (.node (w7Mk3 4887 5610 8224) (w7Mk3 4567 3183 7131) (w7Mk3 12517 1302 18893))
      (.node (w7Mk3 5023 3574 4246) (w7Mk3 7362 3062 11228) (w7Mk3 7951 2102 21278))
      (.node (w7Mk3 15406 2001 4510) (w7Mk3 6255 1324 27735) (w7Mk3 8235 1186 26367)))
    (.node
      (.node (w7Mk3 9895 10691 4165) (w7Mk3 7983 2655 17440) (w7Mk3 17461 1278 11076))
      (.node (w7Mk3 4704 2948 5354) (w7Mk3 4318 1208 18252) (w7Mk3 7567 2784 5170))
      (.node (w7Mk3 8127 2433 3909) (w7Mk3 6286 1666 12180) (w7Mk3 39345 1328 15292)))

private def wall1M7PLo_11 : TriTree :=
  .node
    (.node
      (.node (w7Mk3 10731 4299 5447) (w7Mk3 4033 3885 8187) (w7Mk3 26643 1665 12179))
      (.node (w7Mk3 4160 2392 3135) (w7Mk3 14800 2819 9347) (w7Mk3 8331 1478 5040))
      (.node (w7Mk3 9472 4657 4234) (w7Mk3 4604 1709 17428) (w7Mk3 7445 1380 13627)))
    (.node
      (.node (w7Mk3 9050 3125 3851) (w7Mk3 4524 10499 7028) (w7Mk3 10589 1252 35320))
      (.node (w7Mk3 5752 1864 2581) (w7Mk3 7372 1758 13865) (w7Mk3 11508 1918 6383))
      (.node (w7Mk3 9050 4096 5883) (w7Mk3 5477 1283 27955) (w7Mk3 9611 1396 17477)))
    (.node
      (.node (w7Mk3 15921 4301 3564) (w7Mk3 6109 2307 10442) (w7Mk3 29911 1235 28266))
      (.node (w7Mk3 5168 2575 4447) (w7Mk3 4891 1911 14267) (w7Mk3 10443 2822 9150))
      (.node (w7Mk3 7315 3368 3708) (w7Mk3 6327 1255 30146) (w7Mk3 12546 1500 26695)))

private def wall1M7PLo_12 : TriTree :=
  .node
    (.node
      (.node (w7Mk3 8379 3503 8046) (w7Mk3 3905 2764 6164) (w7Mk3 16319 1592 11427))
      (.node (w7Mk3 9950 2061 2951) (w7Mk3 9465 2188 8389) (w7Mk3 7465 1256 4184))
      (.node (w7Mk3 7573 3661 6436) (w7Mk3 4396 1999 19212) (w7Mk3 7734 1735 7356)))
    (.node
      (.node (w7Mk3 6328 5471 6464) (w7Mk3 5917 3352 9151) (w7Mk3 12405 2644 18445))
      (.node (w7Mk3 4458 2206 3066) (w7Mk3 3739 2023 10043) (w7Mk3 7938 2565 6849))
      (.node (w7Mk3 15849 2136 8703) (w7Mk3 3492 1890 20137) (w7Mk3 17784 1678 71823)))
    (.node
      (.node (w7Mk3 7641 4738 3954) (w7Mk3 5037 2443 7673) (w7Mk3 25010 1674 25941))
      (.node (w7Mk3 3759 2395 6028) (w7Mk3 4895 1926 18893) (w7Mk3 7920 1083 7192))
      (.node (w7Mk3 11422 3566 4627) (w7Mk3 6685 1424 19724) (w7Mk3 12611 1375 49096)))

private def wall1M7PLo_13 : TriTree :=
  .node
    (.node
      (.node (w7Mk3 8366 5798 8546) (w7Mk3 6271 3110 10024) (w7Mk3 41202 1232 10384))
      (.node (w7Mk3 4757 4275 2386) (w7Mk3 8050 3069 7741) (w7Mk3 7179 1769 5438))
      (.node (w7Mk3 12287 6064 4287) (w7Mk3 6459 1770 25304) (w7Mk3 6896 1806 9262)))
    (.node
      (.node (w7Mk3 5018 3117 6243) (w7Mk3 5571 3260 7215) (w7Mk3 13084 2452 30443))
      (.node (w7Mk3 4483 4738 3283) (w7Mk3 9061 2206 12215) (w7Mk3 7443 1842 8243))
      (.node (w7Mk3 10126 2507 4055) (w7Mk3 3793 1190 17279) (w7Mk3 11427 1198 16350)))
    (.node
      (.node (w7Mk3 6593 13114 3873) (w7Mk3 12878 2753 9090) (w7Mk3 16992 1348 17062))
      (.node (w7Mk3 4831 2090 3677) (w7Mk3 5174 1333 11192) (w7Mk3 11669 1732 8649))
      (.node (w7Mk3 7188 2507 7716) (w7Mk3 4329 1192 13497) (w7Mk3 15192 1788 10204)))

private def wall1M7PLo_14 : TriTree :=
  .node
    (.node
      (.node (w7Mk3 8549 5683 5828) (w7Mk3 3925 3727 8116) (w7Mk3 17079 1247 12099))
      (.node (w7Mk3 5216 3071 3961) (w7Mk3 8274 3817 6903) (w7Mk3 9635 1777 6041))
      (.node (w7Mk3 11576 4782 5805) (w7Mk3 8589 2276 11032) (w7Mk3 7180 1685 16538)))
    (.node
      (.node (w7Mk3 7906 3687 3783) (w7Mk3 4973 5022 6246) (w7Mk3 19543 1412 25432))
      (.node (w7Mk3 8633 2423 2937) (w7Mk3 6378 3015 12278) (w7Mk3 8775 3104 7131))
      (.node (w7Mk3 11090 2012 4255) (w7Mk3 4914 1240 47835) (w7Mk3 11808 1068 19810)))
    (.node
      (.node (w7Mk3 12156 8092 4334) (w7Mk3 4538 1834 8394) (w7Mk3 18508 1344 41543))
      (.node (w7Mk3 7347 2369 3215) (w7Mk3 4174 1569 13684) (w7Mk3 12450 1827 6435))
      (.node (w7Mk3 6958 4120 3291) (w7Mk3 3673 1631 20403) (w7Mk3 11651 1257 72835)))

private def wall1M7PLo_15 : TriTree :=
  .node
    (.node
      (.node (w7Mk3 10668 2973 12848) (w7Mk3 6310 1961 7367) (w7Mk3 11749 1525 11503))
      (.node (w7Mk3 9498 1905 3326) (w7Mk3 7324 3007 11014) (w7Mk3 8738 1379 4456))
      (.node (w7Mk3 6797 3694 4662) (w7Mk3 6689 1340 12326) (w7Mk3 6970 2648 10696)))
    (.node
      (.node (w7Mk3 5672 3667 7880) (w7Mk3 4741 5041 14421) (w7Mk3 10418 1620 18515))
      (.node (w7Mk3 4615 4387 3608) (w7Mk3 4554 3175 7701) (w7Mk3 5656 3878 9866))
      (.node (w7Mk3 25998 2179 5383) (w7Mk3 4131 1341 18927) (w7Mk3 12070 1117 35019)))
    (.node
      (.node (w7Mk3 7059 5359 5365) (w7Mk3 4973 3246 9988) (w7Mk3 37238 1688 16525))
      (.node (w7Mk3 4234 2410 4142) (w7Mk3 4902 1647 22026) (w7Mk3 7160 1328 8765))
      (.node (w7Mk3 9250 4355 4355) (w7Mk3 4392 1670 12856) (w7Mk3 14046 1936 28942)))

private def wall1M7PLo_16 : TriTree :=
  .node
    (.node
      (.node (w7Mk3 7515 7926 19569) (w7Mk3 4453 2909 11563) (w7Mk3 17101 1311 18746))
      (.node (w7Mk3 4447 2282 2717) (w7Mk3 9926 2840 7210) (w7Mk3 10271 1239 7666))
      (.node (w7Mk3 11502 11295 3105) (w7Mk3 6158 1194 11169) (w7Mk3 8702 1321 8977)))
    (.node
      (.node (w7Mk3 4211 3040 3675) (w7Mk3 5293 2598 10150) (w7Mk3 11219 1753 18548))
      (.node (w7Mk3 6413 2998 2856) (w7Mk3 9697 2405 16327) (w7Mk3 9745 2717 9651))
      (.node (w7Mk3 24878 2220 8548) (w7Mk3 5211 1279 30616) (w7Mk3 8476 1002 17743)))
    (.node
      (.node (w7Mk3 9795 7180 4127) (w7Mk3 6579 3279 16344) (w7Mk3 22007 1800 12048))
      (.node (w7Mk3 5806 2061 3616) (w7Mk3 8750 1440 18305) (w7Mk3 11113 2601 6851))
      (.node (w7Mk3 7922 3280 6317) (w7Mk3 4626 1386 10205) (w7Mk3 16177 1242 24530)))

private def wall1M7PLo_17 : TriTree :=
  .node
    (.node
      (.node (w7Mk3 6982 4903 5914) (w7Mk3 3905 3323 7005) (w7Mk3 14975 1427 10210))
      (.node (w7Mk3 4939 2519 2569) (w7Mk3 15203 3489 8900) (w7Mk3 16555 1198 4419))
      (.node (w7Mk3 13535 3345 3387) (w7Mk3 6737 2726 14603) (w7Mk3 7623 1920 9619)))
    (.node
      (.node (w7Mk3 5786 2991 5862) (w7Mk3 5802 7464 7150) (w7Mk3 14165 1427 40182))
      (.node (w7Mk3 6399 2055 3353) (w7Mk3 4903 2157 24178) (w7Mk3 8332 2849 5974))
      (.node (w7Mk3 16005 2498 4315) (w7Mk3 4863 1841 46522) (w7Mk3 12015 1496 31137)))
    (.node
      (.node (w7Mk3 9820 6318 4108) (w7Mk3 6286 2274 7767) (w7Mk3 25842 1121 19495))
      (.node (w7Mk3 3999 4752 4139) (w7Mk3 5149 1661 12897) (w7Mk3 13877 1407 5651))
      (.node (w7Mk3 9643 3449 3761) (w7Mk3 5012 1148 22412) (w7Mk3 16223 1438 31565)))

private def wall1M7PLo_18 : TriTree :=
  .node
    (.node
      (.node (w7Mk3 9184 3468 5894) (w7Mk3 4801 1902 7077) (w7Mk3 12080 1707 10178))
      (.node (w7Mk3 5956 2346 2866) (w7Mk3 6884 2217 11358) (w7Mk3 8686 1479 4149))
      (.node (w7Mk3 6627 3773 5397) (w7Mk3 4810 2467 13215) (w7Mk3 10805 2392 7349)))
    (.node
      (.node (w7Mk3 5187 3646 5655) (w7Mk3 5947 3400 8286) (w7Mk3 10885 2940 22199))
      (.node (w7Mk3 4776 2079 3212) (w7Mk3 3987 2548 9518) (w7Mk3 8174 3171 11135))
      (.node (w7Mk3 36571 2029 5553) (w7Mk3 3595 1583 20229) (w7Mk3 17900 1373 25732)))
    (.node
      (.node (w7Mk3 7725 7803 4604) (w7Mk3 4364 1999 6418) (w7Mk3 25209 1301 15787))
      (.node (w7Mk3 4692 2533 4519) (w7Mk3 5154 1559 23450) (w7Mk3 6494 1238 14035))
      (.node (w7Mk3 8863 3976 4440) (w7Mk3 9187 1197 19838) (w7Mk3 13145 2094 72630)))

private def wall1M7PLo_19 : TriTree :=
  .node
    (.node
      (.node (w7Mk3 6126 8565 8073) (w7Mk3 5322 2969 7628) (w7Mk3 16031 1929 14032))
      (.node (w7Mk3 8593 2650 2905) (w7Mk3 6683 2191 6451) (w7Mk3 8722 1595 7342))
      (.node (w7Mk3 7251 5069 4645) (w7Mk3 8335 1219 13980) (w7Mk3 14269 1693 11935)))
    (.node
      (.node (w7Mk3 4717 7200 5788) (w7Mk3 4790 3652 9954) (w7Mk3 12700 1197 26507))
      (.node (w7Mk3 4472 2846 2919) (w7Mk3 6807 2776 14162) (w7Mk3 9068 1885 12467))
      (.node (w7Mk3 11846 1982 5952) (w7Mk3 4863 1427 43553) (w7Mk3 8988 1192 16673)))
    (.node
      (.node (w7Mk3 14984 13555 5537) (w7Mk3 10242 2345 13545) (w7Mk3 14983 1736 12543))
      (.node (w7Mk3 4745 2216 5149) (w7Mk3 6312 1358 17026) (w7Mk3 7243 2469 6675))
      (.node (w7Mk3 8036 2131 4360) (w7Mk3 8456 1335 10748) (w7Mk3 27422 1300 15324)))

private def wall1M7PLo_20 : TriTree :=
  .node
    (.node
      (.node (w7Mk3 8877 3615 6195) (w7Mk3 4305 4899 10206) (w7Mk3 18342 1360 10914))
      (.node (w7Mk3 4464 2973 3613) (w7Mk3 11047 2900 7532) (w7Mk3 8972 1285 4803))
      (.node (w7Mk3 15636 5191 4180) (w7Mk3 4641 1726 13266) (w7Mk3 7068 1411 16246)))
    (.node
      (.node (w7Mk3 6659 4019 4338) (w7Mk3 4481 7650 6019) (w7Mk3 11406 1492 25976))
      (.node (w7Mk3 5515 2315 2479) (w7Mk3 9830 1681 10855) (w7Mk3 7614 1973 5444))
      (.node (w7Mk3 10493 3219 4944) (w7Mk3 4785 1730 30289) (w7Mk3 11733 1308 19472)))
    (.node
      (.node (w7Mk3 22004 5825 3945) (w7Mk3 5022 2613 7988) (w7Mk3 27180 1444 16701))
      (.node (w7Mk3 4374 2428 4805) (w7Mk3 4646 2197 11413) (w7Mk3 17797 1919 9157))
      (.node (w7Mk3 6965 4115 3291) (w7Mk3 5228 1370 24242) (w7Mk3 18022 1650 17236)))

private def wall1M7PLo_21 : TriTree :=
  .node
    (.node
      (.node (w7Mk3 6405 3109 9279) (w7Mk3 4535 1974 6613) (w7Mk3 12202 1516 12900))
      (.node (w7Mk3 5865 1766 2415) (w7Mk3 6146 1835 7149) (w7Mk3 8825 1296 6212))
      (.node (w7Mk3 9630 2976 8112) (w7Mk3 6857 1679 14474) (w7Mk3 9154 1882 8227)))
    (.node
      (.node (w7Mk3 5431 4055 7443) (w7Mk3 5547 3017 10117) (w7Mk3 17120 2207 15087))
      (.node (w7Mk3 4881 2900 3003) (w7Mk3 4313 2301 10403) (w7Mk3 7179 2792 5888))
      (.node (w7Mk3 14419 2955 7896) (w7Mk3 3505 2079 29028) (w7Mk3 13852 1373 40120)))
    (.node
      (.node (w7Mk3 7623 4912 4570) (w7Mk3 5243 3080 10076) (w7Mk3 26742 1278 17810))
      (.node (w7Mk3 4171 2501 4883) (w7Mk3 4377 1625 17492) (w7Mk3 10708 1195 8642))
      (.node (w7Mk3 8207 3773 4416) (w7Mk3 7295 1303 18510) (w7Mk3 12753 1466 35653)))

private def wall1M7PLo_22 : TriTree :=
  .node
    (.node
      (.node (w7Mk3 9989 5558 9180) (w7Mk3 8201 4391 6497) (w7Mk3 29833 1833 11281))
      (.node (w7Mk3 6964 3367 2377) (w7Mk3 9192 2150 10661) (w7Mk3 7070 1922 4972))
      (.node (w7Mk3 10344 7990 4145) (w7Mk3 6044 1393 16963) (w7Mk3 7948 1602 10074)))
    (.node
      (.node (w7Mk3 4733 4990 5815) (w7Mk3 6722 2767 6447) (w7Mk3 19057 1715 27570))
      (.node (w7Mk3 5408 6851 2753) (w7Mk3 5905 2175 14567) (w7Mk3 9231 1517 14350))
      (.node (w7Mk3 11676 2396 3906) (w7Mk3 4036 1212 17607) (w7Mk3 9877 1121 19057)))
    (.node
      (.node (w7Mk3 7634 9765 3124) (w7Mk3 9210 2285 9704) (w7Mk3 19732 1382 12969))
      (.node (w7Mk3 5048 2300 3261) (w7Mk3 5557 1403 10922) (w7Mk3 7685 2113 8355))
      (.node (w7Mk3 6660 2364 4855) (w7Mk3 6784 1350 10336) (w7Mk3 17658 1804 14072)))

private def wall1M7PLo_23 : TriTree :=
  .node
    (.node
      (.node (w7Mk3 7047 7649 5576) (w7Mk3 4542 2719 8327) (w7Mk3 19739 1298 16590))
      (.node (w7Mk3 4249 3303 3659) (w7Mk3 8935 4570 7241) (w7Mk3 11310 1404 5462))
      (.node (w7Mk3 10092 3601 4517) (w7Mk3 5897 2856 9363) (w7Mk3 7440 1262 11879)))
    (.node
      (.node (w7Mk3 6228 3561 3672) (w7Mk3 4886 4550 6698) (w7Mk3 25080 1446 28118))
      (.node (w7Mk3 6584 2273 2706) (w7Mk3 7017 2401 12537) (w7Mk3 7399 2311 9915))
      (.node (w7Mk3 12722 1979 5597) (w7Mk3 5847 1287 66642) (w7Mk3 12128 1088 26257)))
    (.node
      (.node (w7Mk3 9320 4878 4085) (w7Mk3 4172 2063 7339) (w7Mk3 16504 1126 30846))
      (.node (w7Mk3 8393 2766 3297) (w7Mk3 4250 2269 13744) (w7Mk3 9914 1831 7345))
      (.node (w7Mk3 8512 3390 4354) (w7Mk3 4307 2109 19610) (w7Mk3 10806 1054 38171)))

private def wall1M7PLo_24 : TriTree :=
  .node
    (.node
      (.node (w7Mk3 9670 3373 9090) (w7Mk3 5834 1951 7846) (w7Mk3 13438 1361 16351))
      (.node (w7Mk3 7874 1623 2489) (w7Mk3 6567 2026 7149) (w7Mk3 8343 1407 4418))
      (.node (w7Mk3 7439 4032 7123) (w7Mk3 6358 1276 13125) (w7Mk3 6907 1767 9578)))
    (.node
      (.node (w7Mk3 6710 3220 12607) (w7Mk3 6780 7142 11265) (w7Mk3 10826 1888 20418))
      (.node (w7Mk3 4971 3190 2906) (w7Mk3 3774 2004 7468) (w7Mk3 6142 4364 6308))
      (.node (w7Mk3 14231 2188 5078) (w7Mk3 4155 1837 17645) (w7Mk3 12421 1396 24949)))
    (.node
      (.node (w7Mk3 7654 7419 6838) (w7Mk3 5230 2768 14891) (w7Mk3 47215 1378 19584))
      (.node (w7Mk3 4961 2493 4122) (w7Mk3 4999 1489 28249) (w7Mk3 8527 1144 10239))
      (.node (w7Mk3 8168 5139 4050) (w7Mk3 4790 1347 11379) (w7Mk3 13402 2637 24996)))

private def wall1M7PLo_25 : TriTree :=
  .node
    (.node
      (.node (w7Mk3 6889 4602 11854) (w7Mk3 6049 2081 8994) (w7Mk3 20196 1375 24046))
      (.node (w7Mk3 4005 2603 3232) (w7Mk3 16008 4301 7508) (w7Mk3 7719 1812 5958))
      (.node (w7Mk3 10835 7872 3260) (w7Mk3 8187 1281 17856) (w7Mk3 10204 1332 10039)))
    (.node
      (.node (w7Mk3 4733 3274 4909) (w7Mk3 4294 3012 7077) (w7Mk3 11890 1441 16110))
      (.node (w7Mk3 5010 5109 3379) (w7Mk3 8601 1838 12792) (w7Mk3 14893 1764 8535))
      (.node (w7Mk3 16702 2628 5642) (w7Mk3 4766 1401 18950) (w7Mk3 7424 1006 14591)))
    (.node
      (.node (w7Mk3 10693 7677 3758) (w7Mk3 6012 2356 23148) (w7Mk3 18239 2354 13921))
      (.node (w7Mk3 4650 2029 4007) (w7Mk3 6165 1358 25095) (w7Mk3 10399 1695 6201))
      (.node (w7Mk3 10119 2835 6783) (w7Mk3 4530 1449 10984) (w7Mk3 21125 1947 15088)))

private def wall1M7PLo_26 : TriTree :=
  .node
    (.node
      (.node (w7Mk3 8574 5667 5083) (w7Mk3 4124 2897 7943) (w7Mk3 12592 1402 10508))
      (.node (w7Mk3 6167 2124 2781) (w7Mk3 20717 2675 8526) (w7Mk3 13455 1220 5412))
      (.node (w7Mk3 17066 3102 4031) (w7Mk3 6292 2260 12556) (w7Mk3 7052 1825 9805)))
    (.node
      (.node (w7Mk3 7641 3108 4294) (w7Mk3 4738 4085 6386) (w7Mk3 10858 1501 48248))
      (.node (w7Mk3 5900 2448 3363) (w7Mk3 4546 1977 14441) (w7Mk3 10358 4595 7278))
      (.node (w7Mk3 11357 2929 4406) (w7Mk3 3725 1438 34693) (w7Mk3 16142 1368 29266)))
    (.node
      (.node (w7Mk3 10104 5236 5923) (w7Mk3 8543 2905 6944) (w7Mk3 30234 1184 21031))
      (.node (w7Mk3 5973 3862 2919) (w7Mk3 4479 2193 17549) (w7Mk3 16505 1305 6795))
      (.node (w7Mk3 14413 4634 3532) (w7Mk3 4962 1714 27917) (w7Mk3 18082 1424 72416)))

private def wall1M7PLo : TriTree :=
  .node
    (.node (.node wall1M7PLo_0 wall1M7PLo_1 wall1M7PLo_2)
           (.node wall1M7PLo_3 wall1M7PLo_4 wall1M7PLo_5)
           (.node wall1M7PLo_6 wall1M7PLo_7 wall1M7PLo_8))
    (.node (.node wall1M7PLo_9 wall1M7PLo_10 wall1M7PLo_11)
           (.node wall1M7PLo_12 wall1M7PLo_13 wall1M7PLo_14)
           (.node wall1M7PLo_15 wall1M7PLo_16 wall1M7PLo_17))
    (.node (.node wall1M7PLo_18 wall1M7PLo_19 wall1M7PLo_20)
           (.node wall1M7PLo_21 wall1M7PLo_22 wall1M7PLo_23)
           (.node wall1M7PLo_24 wall1M7PLo_25 wall1M7PLo_26))

-- Depth-7 certificate tree for `q_hi` (2187 entries)
private def wall1M7QHi_0 : TriTree :=
  .node
    (.node
      (.node (w7Mk3 386834905367 151629999658 262978875525) (w7Mk3 218647636046 117815144582 379381579062) (w7Mk3 527959608835 73716812388 571081205079))
      (.node (w7Mk3 302709529786 105502923279 135159465709) (w7Mk3 323205840162 114983471778 482429482913) (w7Mk3 424407605478 75772775373 221029965058))
      (.node (w7Mk3 410219862748 175891662982 262956467607) (w7Mk3 247584437620 87859792163 638626876742) (w7Mk3 439690901799 181916646891 334804579405)))
    (.node
      (.node (w7Mk3 261273253645 190414679298 332696151664) (w7Mk3 256674137839 253645667706 384331545328) (w7Mk3 704835032656 89365405840 949260801279))
      (.node (w7Mk3 208843359167 100951167654 233556241241) (w7Mk3 292450647189 206952053918 480025528400) (w7Mk3 367350011416 130619633908 465102823849))
      (.node (w7Mk3 1341699794856 90274796454 351123141265) (w7Mk3 210202914907 92529464614 909477187822) (w7Mk3 1211278787246 59877330745 1424965118672)))
    (.node
      (.node (w7Mk3 400360277776 622936825200 184383418053) (w7Mk3 261729761427 122561842746 358759407884) (w7Mk3 2299125561793 73778060038 711835361119))
      (.node (w7Mk3 228210293188 155475947255 282619695424) (w7Mk3 263832783330 77812159099 1991992001978) (w7Mk3 406135973336 68352068872 526499557690))
      (.node (w7Mk3 482769275737 156027472279 197917084965) (w7Mk3 348736114498 62011372129 1343217348051) (w7Mk3 612436152442 90267155948 2056422565280)))

private def wall1M7QHi_1 : TriTree :=
  .node
    (.node
      (.node (w7Mk3 294856456467 345515053888 702831047874) (w7Mk3 236428877849 166295543309 369546887207) (w7Mk3 1110043530605 120637310436 499138400971))
      (.node (w7Mk3 305918496389 149162327891 136936414938) (w7Mk3 346101744332 96646005911 392697407725) (w7Mk3 366594473108 77278045281 434168453480))
      (.node (w7Mk3 422823418365 241825144745 193332104286) (w7Mk3 633414508673 64490682707 606868625267) (w7Mk3 564463555708 93643922129 783026009438)))
    (.node
      (.node (w7Mk3 233914307889 237834658945 324371555306) (w7Mk3 216622729694 149087893468 559355492147) (w7Mk3 663003757998 59369123600 1535281454479))
      (.node (w7Mk3 303373916624 157418738379 188875247718) (w7Mk3 303886199587 132440258756 474861786875) (w7Mk3 426728529745 86528467168 774097033393))
      (.node (w7Mk3 883167366663 102926617087 282897090115) (w7Mk3 229519397894 62034304053 1532706315094) (w7Mk3 439681063848 67883113114 951207103070)))
    (.node
      (.node (w7Mk3 586371267662 858735439822 217206425938) (w7Mk3 311160883843 122980040205 493878881317) (w7Mk3 1021359658734 78550576231 530788908629))
      (.node (w7Mk3 209008916872 119526005822 207465893006) (w7Mk3 261348881986 69279224848 654571820425) (w7Mk3 351501280131 193405443988 322953305555))
      (.node (w7Mk3 458270374547 103955766504 219020197340) (w7Mk3 313660422795 60431941847 835807575682) (w7Mk3 1176022602139 67571734219 960736148639)))

private def wall1M7QHi_2 : TriTree :=
  .node
    (.node
      (.node (w7Mk3 720585145954 164383745188 434378017474) (w7Mk3 253318912078 330425188232 380696638469) (w7Mk3 996228747933 66375014310 677121164461))
      (.node (w7Mk3 250268863644 102486285297 115506507280) (w7Mk3 454803739232 133199284410 398243115758) (w7Mk3 425840613681 60610487728 277923761938))
      (.node (w7Mk3 653542795016 361555128437 249364290620) (w7Mk3 260172922701 97842180971 642710117217) (w7Mk3 314327285700 81821621292 1161030615972)))
    (.node
      (.node (w7Mk3 385255236079 178302594431 175831658381) (w7Mk3 218701620093 316760139974 392388425138) (w7Mk3 643213712587 73723574974 2362704754894))
      (.node (w7Mk3 322177801580 103158930869 162739240143) (w7Mk3 336662941798 95436046235 900681311291) (w7Mk3 538606359084 91167945790 351859751844))
      (.node (w7Mk3 587997158996 133987355311 258929865124) (w7Mk3 208486527663 72618594837 1288031106712) (w7Mk3 721612910479 90434832718 830926584561)))
    (.node
      (.node (w7Mk3 669229625490 252444417626 220618589011) (w7Mk3 345543179417 117504005254 394052206950) (w7Mk3 2169000087741 58327723156 1155756268394))
      (.node (w7Mk3 240271576903 120460597705 277754600080) (w7Mk3 311729848989 130823287240 754899592785) (w7Mk3 692215632182 106606225231 329200687213))
      (.node (w7Mk3 426747363319 138961481379 161013701171) (w7Mk3 289446251202 74720589702 2086304739302) (w7Mk3 838445232681 91469921675 1199034332303)))

private def wall1M7QHi_3 : TriTree :=
  .node
    (.node
      (.node (w7Mk3 483209731306 235923350964 294176619343) (w7Mk3 256887395674 109479816997 346420852748) (w7Mk3 545189007353 85561906117 649894672506))
      (.node (w7Mk3 399214710897 114772280771 133791068752) (w7Mk3 369027599098 110470866252 359085502605) (w7Mk3 541350791275 70768254281 224674953655))
      (.node (w7Mk3 346325641913 182312060567 283894171112) (w7Mk3 295575242607 68780790654 660812830609) (w7Mk3 361337157426 93393195696 392825496907)))
    (.node
      (.node (w7Mk3 270933701598 189164386612 462948221681) (w7Mk3 265985835948 146393312798 361440892841) (w7Mk3 646513217758 186178195374 1040511175847))
      (.node (w7Mk3 201303842066 168725746285 141491740000) (w7Mk3 237994668773 123597960215 604633817505) (w7Mk3 309827332464 119636085472 303246108279))
      (.node (w7Mk3 880450210451 103795525787 613453257924) (w7Mk3 178296137604 124800757332 871282397406) (w7Mk3 543271143030 71054889337 2460304281781)))
    (.node
      (.node (w7Mk3 321727982252 267565309462 182253210237) (w7Mk3 247768573348 100600335909 580625261493) (w7Mk3 1503504406025 91224713574 1001061171021))
      (.node (w7Mk3 215917033875 126346859539 189831222360) (w7Mk3 227362329391 82001620025 812441624086) (w7Mk3 425070172763 65851054030 436497774451))
      (.node (w7Mk3 446391844213 174498190150 182703869421) (w7Mk3 314300682267 61221975655 855901830810) (w7Mk3 521827046441 63507613941 1301931745818)))

private def wall1M7QHi_4 : TriTree :=
  .node
    (.node
      (.node (w7Mk3 528678629001 247190345664 390126400495) (w7Mk3 279161670123 166306521196 441160224035) (w7Mk3 1203046845011 76539452594 643492671060))
      (.node (w7Mk3 294415007626 140881922717 123313917988) (w7Mk3 544455979263 141609026479 388692547502) (w7Mk3 361226321612 126520931361 388521473342))
      (.node (w7Mk3 579023479485 233856693521 229078000542) (w7Mk3 330044825467 71403099690 1009743236352) (w7Mk3 352857518807 97400541590 608124660064)))
    (.node
      (.node (w7Mk3 352575228061 204774306193 268616088220) (w7Mk3 420046345527 231388724154 438561821026) (w7Mk3 711023818534 90909458016 2202831446988))
      (.node (w7Mk3 217520572887 200653457126 168174749852) (w7Mk3 369243706154 132762268535 595286444666) (w7Mk3 519367436945 99547374915 556024601459))
      (.node (w7Mk3 529037108410 156214614015 215138176205) (w7Mk3 187450471654 69067927521 951787413818) (w7Mk3 498377604914 51988453730 908545278886)))
    (.node
      (.node (w7Mk3 336511162641 364428221722 181296669677) (w7Mk3 387092134717 128125814141 549764030953) (w7Mk3 1419316206504 76945801235 567818943566))
      (.node (w7Mk3 253390967909 126107441867 167858102918) (w7Mk3 269073973817 68194420196 618182867185) (w7Mk3 508595451321 98439553546 500029162486))
      (.node (w7Mk3 321640890488 129937720834 313951315020) (w7Mk3 277747607248 68594055073 590180396910) (w7Mk3 842009556909 122274544483 577675357423)))

private def wall1M7QHi_5 : TriTree :=
  .node
    (.node
      (.node (w7Mk3 403658520442 265135279972 352967985969) (w7Mk3 235727948662 226027220389 425268046635) (w7Mk3 933716409976 64792933855 642038050932))
      (.node (w7Mk3 224549730871 110074955245 242267738824) (w7Mk3 489691659759 318029400555 355036262409) (w7Mk3 415453752249 67183789018 240149977289))
      (.node (w7Mk3 564371286814 260543292286 206329168416) (w7Mk3 326058224681 84785777674 530480126385) (w7Mk3 518309204152 99131126406 474488362677)))
    (.node
      (.node (w7Mk3 275292701105 247514236128 208906865925) (w7Mk3 281109088054 208440388836 282456211619) (w7Mk3 828115107744 75806465745 1537257026520))
      (.node (w7Mk3 364535301478 154809708026 160590814526) (w7Mk3 320534397495 144419457567 578546248211) (w7Mk3 323899861177 132912946095 316018997235))
      (.node (w7Mk3 519108264163 114913423719 246785470454) (w7Mk3 240866422034 78187902553 1975331048296) (w7Mk3 722388253023 58355889272 1502706277251)))
    (.node
      (.node (w7Mk3 780858469681 285233450901 210560832626) (w7Mk3 206717004177 96290193281 349060364777) (w7Mk3 861360704229 65679066968 1271244604440))
      (.node (w7Mk3 286044562646 163512809431 137581063901) (w7Mk3 207155831617 90053268176 734686868328) (w7Mk3 548115384327 101457405549 333489421536))
      (.node (w7Mk3 540011482720 175340145910 164649294726) (w7Mk3 220557135613 121329991683 880644308042) (w7Mk3 529546764039 62279311037 2490449567935)))

private def wall1M7QHi_6 : TriTree :=
  .node
    (.node
      (.node (w7Mk3 461142962239 194256640286 411110016562) (w7Mk3 224127278697 107554441242 485321738630) (w7Mk3 521320497829 98034306147 613292368273))
      (.node (w7Mk3 656314124355 88811822006 138608074710) (w7Mk3 301282963674 110661247324 450712507065) (w7Mk3 438567642299 72281495976 189303308817))
      (.node (w7Mk3 343989229365 193771627516 254682561261) (w7Mk3 241525858647 57908044683 575287094544) (w7Mk3 358379585955 118361806270 438168957674)))
    (.node
      (.node (w7Mk3 284951854346 171911360382 500485202003) (w7Mk3 267549009435 241448876552 476139253431) (w7Mk3 461680900992 86938085620 1486875079923))
      (.node (w7Mk3 215996880405 150356467469 168206900926) (w7Mk3 209729156936 123952980794 431428099701) (w7Mk3 334155405793 299543176995 432574235871))
      (.node (w7Mk3 979525925190 101945242111 288342279309) (w7Mk3 236361814463 85301301803 1108024584016) (w7Mk3 661658369702 53861817256 2363492293999)))
    (.node
      (.node (w7Mk3 527292081320 436947587501 410436138697) (w7Mk3 308420019981 208359764585 542844181400) (w7Mk3 2990025904672 62795601073 938026696464))
      (.node (w7Mk3 228603296794 121889864294 176780757775) (w7Mk3 241950573771 75037678447 843737578991) (w7Mk3 380556112120 83991825873 330028450974))
      (.node (w7Mk3 428203482607 347879267698 269015263297) (w7Mk3 257097108312 65541996204 766073626625) (w7Mk3 647823114234 100157012084 1300845708412)))

private def wall1M7QHi_7 : TriTree :=
  .node
    (.node
      (.node (w7Mk3 408240088286 318804501990 723268014183) (w7Mk3 273504791888 121434885755 699980691980) (w7Mk3 974594946318 62214047969 724645635494))
      (.node (w7Mk3 235001429993 122556433743 131239921185) (w7Mk3 563587755591 168405828073 392349268740) (w7Mk3 416176900493 75059398907 300867850752))
      (.node (w7Mk3 770102377167 337753691335 145113069539) (w7Mk3 464295264716 71877217639 722893924602) (w7Mk3 333312652952 74721663400 664937238130)))
    (.node
      (.node (w7Mk3 241222927743 184730978255 207843884556) (w7Mk3 321474406236 168872784064 405942815210) (w7Mk3 643003007196 99240001129 858121704026))
      (.node (w7Mk3 367491930149 198804329563 181224936374) (w7Mk3 673417284079 138777834832 593236604784) (w7Mk3 590358052057 105984726461 456988764557))
      (.node (w7Mk3 883823289569 103776031613 305333720353) (w7Mk3 201445310103 57814463442 1356876816887) (w7Mk3 361962975290 51206650720 994043618322)))
    (.node
      (.node (w7Mk3 377132510154 431806465411 234928211238) (w7Mk3 284245934512 128203737658 659857118336) (w7Mk3 876489251748 80175231660 529453256272))
      (.node (w7Mk3 210417624815 103744199567 173617626311) (w7Mk3 337164112550 101259605500 851145475568) (w7Mk3 769372712395 106046792408 366589367888))
      (.node (w7Mk3 388089080831 143134048132 260480128377) (w7Mk3 235277626110 72773885984 600893671424) (w7Mk3 1401074603375 79769112802 894687506969)))

private def wall1M7QHi_8 : TriTree :=
  .node
    (.node
      (.node (w7Mk3 556701460094 268163352946 316986444800) (w7Mk3 197247454491 162087433573 392961735319) (w7Mk3 572366800791 80734530090 463766429264))
      (.node (w7Mk3 244372614530 93024040131 137423643662) (w7Mk3 680068270155 224262552493 558741679763) (w7Mk3 526644530192 59495154841 239793710523))
      (.node (w7Mk3 1150505530054 152085830633 252363315210) (w7Mk3 281055149797 188493416515 564641582089) (w7Mk3 382144338049 69366226604 572366617915)))
    (.node
      (.node (w7Mk3 317233800489 132594754765 192849113634) (w7Mk3 231110774057 281319845715 393883363802) (w7Mk3 875304019453 88578229739 3528200436625))
      (.node (w7Mk3 235233610590 109295715401 179289047795) (w7Mk3 276405750633 117246553356 883261905154) (w7Mk3 356846397271 161862403406 323168984417))
      (.node (w7Mk3 485221528391 95727393928 191970243414) (w7Mk3 195890867979 105543682339 1285084781340) (w7Mk3 655882320474 57855093062 2257186086465)))
    (.node
      (.node (w7Mk3 463785809224 251727713103 227315970023) (w7Mk3 300824122241 111459184015 321243831637) (w7Mk3 939642578498 56649468930 1028794567297))
      (.node (w7Mk3 266625341949 151252309072 179282250968) (w7Mk3 211039302671 91109547501 688948959168) (w7Mk3 1201341528333 79383731582 303293082164))
      (.node (w7Mk3 569202415258 188369402441 215807638086) (w7Mk3 220276182603 76574798208 814400582810) (w7Mk3 1258896686758 63263319644 3601462852599)))

private def wall1M7QHi_9 : TriTree :=
  .node
    (.node
      (.node (w7Mk3 381493371543 164524433213 268912914538) (w7Mk3 296064794438 102918150963 415578706974) (w7Mk3 572856661604 71443173852 620457123609))
      (.node (w7Mk3 340676117584 94920622714 144101428441) (w7Mk3 266103157543 117747509864 727843191506) (w7Mk3 422687658195 96226666543 217853041525))
      (.node (w7Mk3 358350107808 253468440098 339452691066) (w7Mk3 284894224552 93363902407 644822561769) (w7Mk3 420215931463 138418615524 336430720500)))
    (.node
      (.node (w7Mk3 288882999257 180958644245 328574856624) (w7Mk3 248757569120 222729629854 437572776854) (w7Mk3 620830760552 115419507321 898931265945))
      (.node (w7Mk3 212683241926 109425626403 192695542403) (w7Mk3 232864814287 155127309167 485617262086) (w7Mk3 330503560980 213940376276 723880634335))
      (.node (w7Mk3 1102925278460 107617296297 439371393770) (w7Mk3 196601853263 83164695888 750102040456) (w7Mk3 763452640270 79184842072 1595125011383)))
    (.node
      (.node (w7Mk3 409984365820 432291474829 283242681828) (w7Mk3 256697684447 105771929086 315645639587) (w7Mk3 1712291943005 56463817451 589628110046))
      (.node (w7Mk3 292852508249 107935715651 382136922834) (w7Mk3 335051067350 91492283424 1394579954562) (w7Mk3 359188477955 54071643776 423898261126))
      (.node (w7Mk3 400762454690 257069240497 183185784711) (w7Mk3 339517746025 54348756891 927962924552) (w7Mk3 882550278890 96665123255 2415257439889)))

private def wall1M7QHi_10 : TriTree :=
  .node
    (.node
      (.node (w7Mk3 332298211123 595824178820 555581923176) (w7Mk3 242333470968 177635395792 413620440141) (w7Mk3 1389863999031 80564859469 864389068122))
      (.node (w7Mk3 325083225649 107623172234 137952461344) (w7Mk3 317437137150 95322838117 367471438511) (w7Mk3 403419765077 74824446759 305436861702))
      (.node (w7Mk3 510201548986 219582202545 192805172868) (w7Mk3 481958967701 75419216740 609006421063) (w7Mk3 466529788686 124175854768 616099551621)))
    (.node
      (.node (w7Mk3 246037991413 282490159122 413921707807) (w7Mk3 229963111698 160334163705 358947073038) (w7Mk3 630078844862 65629197049 950834776686))
      (.node (w7Mk3 252850260573 179989483501 213760541564) (w7Mk3 370654709264 154227906687 565062559257) (w7Mk3 400281611644 105922155807 1070983899292))
      (.node (w7Mk3 775520995311 100770014876 227064611721) (w7Mk3 314884515034 66721487304 1395858616902) (w7Mk3 414577748168 59735767413 1327105379525)))
    (.node
      (.node (w7Mk3 498074750279 538394390680 209685925552) (w7Mk3 401878507385 133726672681 877871213449) (w7Mk3 878984741037 64397812330 557392854049))
      (.node (w7Mk3 236827398935 148477395816 269604317872) (w7Mk3 217408729126 60886637075 918607962971) (w7Mk3 381008448476 140239768911 260243102940))
      (.node (w7Mk3 409136508543 122541719814 196845102303) (w7Mk3 316432395640 83938301643 612995486271) (w7Mk3 1980118206500 66893018801 769688826571)))

private def wall1M7QHi_11 : TriTree :=
  .node
    (.node
      (.node (w7Mk3 540136870356 216493081687 274216983286) (w7Mk3 203090958061 195692445618 412056573853) (w7Mk3 1340788980222 83899093813 613004000168))
      (.node (w7Mk3 209429789321 120465964272 157805100670) (w7Mk3 744917744691 141975125641 470500081455) (w7Mk3 419431050503 74454799479 253675614357))
      (.node (w7Mk3 476794744080 234512840125 213170392053) (w7Mk3 231809822884 86113894303 877130642038) (w7Mk3 374712034459 69547318662 685913943953)))
    (.node
      (.node (w7Mk3 455512838576 157362934298 193898723852) (w7Mk3 227803388774 528623624155 353746442543) (w7Mk3 533055381848 63108884795 1777629675377))
      (.node (w7Mk3 289570668132 93907613933 129993753758) (w7Mk3 371191592028 88574765965 697879943841) (w7Mk3 579299481882 96636696490 321278825300))
      (.node (w7Mk3 455513703343 206281631108 296239735428) (w7Mk3 275713238412 64667916791 1407033189296) (w7Mk3 483849169146 70317937047 879635468404)))
    (.node
      (.node (w7Mk3 801416348540 216609751097 179444117426) (w7Mk3 307572444825 116182576562 525509449407) (w7Mk3 1505193157482 62252085331 1422479731827))
      (.node (w7Mk3 260169184199 129741374061 223928787751) (w7Mk3 246280413220 96274473447 718226637875) (w7Mk3 525717325300 142144891154 460536535523))
      (.node (w7Mk3 368286661162 169625897677 186725095737) (w7Mk3 318488585218 63247600426 1517448020567) (w7Mk3 631499251328 75583475329 1343498707350)))

private def wall1M7QHi_12 : TriTree :=
  .node
    (.node
      (.node (w7Mk3 421758582912 176419705574 405063457388) (w7Mk3 196601035692 139232008023 310235492698) (w7Mk3 821460135668 80208383717 575124775668))
      (.node (w7Mk3 500929199771 103804512987 148562763994) (w7Mk3 476582399095 110186781386 422260054611) (w7Mk3 375820736945 63289185603 210599328314))
      (.node (w7Mk3 381197134389 184363984670 323984779741) (w7Mk3 221354650124 100679918543 967040228632) (w7Mk3 389317408553 87375170734 370267178035)))
    (.node
      (.node (w7Mk3 318566446462 275501851165 325481341401) (w7Mk3 297917500406 168814084018 460547207592) (w7Mk3 624514896485 133179547043 928328255252))
      (.node (w7Mk3 224449259393 111115684216 154409655804) (w7Mk3 188271740164 101885188873 505476562124) (w7Mk3 399624933046 129215527993 344791294172))
      (.node (w7Mk3 797814511891 107556691761 438069983281) (w7Mk3 175811799193 95195454291 1013559229047) (w7Mk3 895087884737 84523280572 3616222096450)))
    (.node
      (.node (w7Mk3 384647862991 238580686853 199052569141) (w7Mk3 253593283373 123039976416 386213645928) (w7Mk3 1258932465918 84358837274 1305715298972))
      (.node (w7Mk3 189236618700 120626721797 303484969780) (w7Mk3 246407570614 96999033652 950838851903) (w7Mk3 398738861336 54585695596 362094833723))
      (.node (w7Mk3 574979144623 179577740432 233010226692) (w7Mk3 336577727209 71739027394 992694445670) (w7Mk3 634791297236 69255907630 2470240427974)))

private def wall1M7QHi_13 : TriTree :=
  .node
    (.node
      (.node (w7Mk3 421158428079 291941287151 430196377422) (w7Mk3 315693097395 156645849914 504595893634) (w7Mk3 2074596722909 62098357996 522676328060))
      (.node (w7Mk3 239487432639 215318410551 120141643458) (w7Mk3 405327030852 154575636034 389634286764) (w7Mk3 361418935799 89148734463 273703743341))
      (.node (w7Mk3 618507645513 305384317068 215841554083) (w7Mk3 325185221781 89145673007 1273585688898) (w7Mk3 347161064409 90984796775 466192709511)))
    (.node
      (.node (w7Mk3 252627903074 156987950264 314237850257) (w7Mk3 280518312912 164184862512 363124534353) (w7Mk3 658650371211 123538080425 1532337269996))
      (.node (w7Mk3 225661914324 238682592183 165279289627) (w7Mk3 456162021675 111098984822 614750020449) (w7Mk3 374732493850 92824717295 414971121694))
      (.node (w7Mk3 509726019490 126279226997 204145882101) (w7Mk3 190934044338 59979812753 869682477325) (w7Mk3 575265018010 60370277162 822961891712)))
    (.node
      (.node (w7Mk3 331904032439 660308861347 194970112596) (w7Mk3 648252769407 138651335992 457509871005) (w7Mk3 855412740800 67902373719 858855684702))
      (.node (w7Mk3 243183440815 105285932677 185154409600) (w7Mk3 260530803478 67180189226 563349594916) (w7Mk3 587485189013 87276116522 435322037640))
      (.node (w7Mk3 361818592786 126276401538 388733107393) (w7Mk3 217955504151 60027360926 679316323073) (w7Mk3 764561986577 90083273427 513550535927)))

private def wall1M7QHi_14 : TriTree :=
  .node
    (.node
      (.node (w7Mk3 430355014676 286116896407 293387168215) (w7Mk3 197648610193 187697490729 408503406441) (w7Mk3 859728671354 62811105291 608973279512))
      (.node (w7Mk3 262601729593 154687746329 199405392630) (w7Mk3 416560186183 192202748441 347454930282) (w7Mk3 485071259642 89528812630 304090571980))
      (.node (w7Mk3 582690067635 240801470826 292230870225) (w7Mk3 432367182338 114654464970 555284452720) (w7Mk3 361405034077 84889209677 832297700261)))
    (.node
      (.node (w7Mk3 397975774849 185678596141 190489217368) (w7Mk3 250353317233 252865300442 314367050629) (w7Mk3 983600832596 71159134266 1279826932864))
      (.node (w7Mk3 434543026919 122080153618 147909152885) (w7Mk3 321139754658 151836502250 618029606592) (w7Mk3 441786312389 156367757245 358940157802))
      (.node (w7Mk3 558266586716 101340679402 214202681003) (w7Mk3 247405603538 62471908534 2408159957799) (w7Mk3 594422376467 53835775460 996994420140)))
    (.node
      (.node (w7Mk3 611856310629 407627614508 218174145971) (w7Mk3 228513917300 92375263749 422510283551) (w7Mk3 931634085869 67701066856 2090337523542))
      (.node (w7Mk3 369841740041 119318317646 161855983309) (w7Mk3 210158996521 79064063758 688718608531) (w7Mk3 626704329738 92057478961 323935081214))
      (.node (w7Mk3 350279721131 207469906269 165746629304) (w7Mk3 184941969492 82151998392 1026897320904) (w7Mk3 586487818695 63344009349 3665561813622)))

private def wall1M7QHi_15 : TriTree :=
  .node
    (.node
      (.node (w7Mk3 537005246123 149723246977 646666637885) (w7Mk3 317634796565 98793706674 370779437186) (w7Mk3 591409985400 76840075510 578956996468))
      (.node (w7Mk3 478049073059 95969432544 167454326081) (w7Mk3 368809734701 151438285756 554374610690) (w7Mk3 439926391152 69488204788 224351233446))
      (.node (w7Mk3 342188841811 186054798409 234690927841) (w7Mk3 336750016536 67492410694 620468439466) (w7Mk3 350870525331 133345600027 538357170561)))
    (.node
      (.node (w7Mk3 285520961088 184670463667 396680447145) (w7Mk3 238707420249 253834048765 725745198981) (w7Mk3 524442042604 81635432392 931928227723))
      (.node (w7Mk3 232317156350 220963843000 181667456367) (w7Mk3 229286399824 159884659339 387687185198) (w7Mk3 284748617362 195315607189 496614282653))
      (.node (w7Mk3 1308200116331 109751853888 270956849231) (w7Mk3 207993619126 67559092962 952654353402) (w7Mk3 607584227539 56259857284 1762095890369)))
    (.node
      (.node (w7Mk3 355362109759 269865348545 270072017300) (w7Mk3 250382038686 163474933663 502720339224) (w7Mk3 1874632279525 85029808963 831748085152))
      (.node (w7Mk3 213168438909 121395895434 208547909593) (w7Mk3 246812741836 82967197387 1108557276528) (w7Mk3 360488133936 66878774664 441215282714))
      (.node (w7Mk3 465622119362 219263598286 219269771131) (w7Mk3 221126789487 84107240370 647028711841) (w7Mk3 707020077353 97509496659 1456640746164)))

private def wall1M7QHi_16 : TriTree :=
  .node
    (.node
      (.node (w7Mk3 378329664287 399168940522 984976155722) (w7Mk3 224226366050 146529884869 581963581360) (w7Mk3 860690618606 66045405680 943459887418))
      (.node (w7Mk3 223859451688 114960878865 136808063834) (w7Mk3 499757993215 143047068281 362941829782) (w7Mk3 516982575961 62439787005 385876035777))
      (.node (w7Mk3 579061703326 568689948907 156345360382) (w7Mk3 310015013654 60148235493 562153655045) (w7Mk3 438035136465 66575781133 451826240797)))
    (.node
      (.node (w7Mk3 212000825467 153093505667 185009022858) (w7Mk3 266502272260 130823535601 510948398155) (w7Mk3 564746718910 88334806154 933565014345))
      (.node (w7Mk3 322832161124 150986015827 143819820254) (w7Mk3 488300031027 121129065013 821737893731) (w7Mk3 490535942607 136874465021 485790621012))
      (.node (w7Mk3 1251869140541 111811959737 430295414201) (w7Mk3 262313337906 64461827298 1540799785504) (w7Mk3 426677297401 50493148729 893045583179)))
    (.node
      (.node (w7Mk3 493067640941 361565404212 207761086203) (w7Mk3 331250074670 165134010336 822517646909) (w7Mk3 1107717249682 90667057572 606470545109))
      (.node (w7Mk3 292264281484 103799518362 182100391715) (w7Mk3 440532490811 72554733763 921384712603) (w7Mk3 559539374622 131009732626 344866783753))
      (.node (w7Mk3 398795446469 165216113173 318098206528) (w7Mk3 232914410866 69842284203 513661035770) (w7Mk3 814264253204 62596820793 1234615086679)))

private def wall1M7QHi_17 : TriTree :=
  .node
    (.node
      (.node (w7Mk3 351490883908 246914074413 297677642440) (w7Mk3 196609146593 167348587425 352613611795) (w7Mk3 753805994729 71901472710 513933503553))
      (.node (w7Mk3 248618035130 126881028919 129374623314) (w7Mk3 765638019351 175725132413 447935714804) (w7Mk3 833312047609 60357663801 222464540797))
      (.node (w7Mk3 681380381677 168439301530 170507111866) (w7Mk3 339138376007 137295693783 735009223746) (w7Mk3 383732999857 96714604750 484193334231)))
    (.node
      (.node (w7Mk3 291269787301 150619754636 295129270032) (w7Mk3 292127763970 375715073411 359870638729) (w7Mk3 713002458889 71909721511 2022465917574))
      (.node (w7Mk3 322127538127 103532192067 168795417382) (w7Mk3 246863531327 108656279584 1216845630410) (w7Mk3 419449736321 143530495652 300740941499))
      (.node (w7Mk3 805671045104 125803691193 217227547581) (w7Mk3 244870012266 92717396675 2340699738543) (w7Mk3 604764736444 75336390647 1566761792450)))
    (.node
      (.node (w7Mk3 494342359471 318136394109 206843485784) (w7Mk3 316537110081 114534052226 390985587750) (w7Mk3 1300763297198 56466146902 981234174922))
      (.node (w7Mk3 201363296548 239327220074 208346919882) (w7Mk3 259243730774 83652682913 649201984898) (w7Mk3 698654098625 70899206198 284499740988))
      (.node (w7Mk3 485399830902 173688432307 189365791331) (w7Mk3 252312576036 57831538769 1127907828990) (w7Mk3 816548886228 72464171838 1588834524443)))

private def wall1M7QHi_18 : TriTree :=
  .node
    (.node
      (.node (w7Mk3 462264166207 174639034553 296715328508) (w7Mk3 241753578892 95824141306 356234013419) (w7Mk3 608074632843 85999422905 512332907521))
      (.node (w7Mk3 299839464841 118179973848 144329909375) (w7Mk3 346613422403 111669236912 571732670704) (w7Mk3 437266478108 74524362145 208835507924))
      (.node (w7Mk3 333649517080 190047591364 271671188135) (w7Mk3 242156402026 124234513234 665100300800) (w7Mk3 543922750746 120502402620 369876522855)))
    (.node
      (.node (w7Mk3 261132826962 183633698941 284631257338) (w7Mk3 299440887551 171259054096 417041887506) (w7Mk3 547921080422 148111642493 1117268744540))
      (.node (w7Mk3 240487212814 104737790502 161727535058) (w7Mk3 200750619949 128349516814 479092923774) (w7Mk3 411490159635 159705666878 560414725118))
      (.node (w7Mk3 1840611504716 102175428953 279615689795) (w7Mk3 181018292929 79721345343 1018220243247) (w7Mk3 900834832734 69191289259 1294833869765)))
    (.node
      (.node (w7Mk3 388820462785 392938747891 231800361587) (w7Mk3 219738456806 100702023893 322990018285) (w7Mk3 1268900493458 65560082380 794531232009))
      (.node (w7Mk3 236162363772 127591811111 227533295775) (w7Mk3 259485940614 78522678705 1180072917085) (w7Mk3 326976371631 62364181602 706381830219))
      (.node (w7Mk3 446120522775 200238525617 223539604114) (w7Mk3 462467776545 60299706638 998564201224) (w7Mk3 661725596669 105477132851 3656159894642)))

private def wall1M7QHi_19 : TriTree :=
  .node
    (.node
      (.node (w7Mk3 308407959488 431128431856 406364225010) (w7Mk3 267917135216 149548537574 383942140578) (w7Mk3 806910556955 97197646951 706254444781))
      (.node (w7Mk3 432571424909 133460387986 146283959722) (w7Mk3 336478748223 110376112336 324743699790) (w7Mk3 439092764158 80354391140 369596774104))
      (.node (w7Mk3 365048075665 255217355662 233885155679) (w7Mk3 419576610791 61439197583 703670415812) (w7Mk3 718250804691 85247834047 600679531458)))
    (.node
      (.node (w7Mk3 237445752769 362751609139 291373924583) (w7Mk3 241179099126 183934781827 501023020831) (w7Mk3 639393102161 60335587561 1334064745077))
      (.node (w7Mk3 225166841191 143322130311 146976991446) (w7Mk3 342756105660 139804371420 712831189512) (w7Mk3 456543681067 94962753128 627494606526))
      (.node (w7Mk3 596305898662 99855257899 299644855550) (w7Mk3 244839613671 71871773026 2191403709559) (w7Mk3 452429390090 60083600056 839108368999)))
    (.node
      (.node (w7Mk3 754334332237 682552212939 278735687044) (w7Mk3 515709061603 118093886398 681679654366) (w7Mk3 754212225267 87453227324 631309006679))
      (.node (w7Mk3 238837239111 111602651369 259295340140) (w7Mk3 317780122416 68445116989 856977978952) (w7Mk3 364685900076 124378156411 335938220651))
      (.node (w7Mk3 404535433711 107314684686 219584188778) (w7Mk3 425747021178 67219585603 541035733452) (w7Mk3 1380490334214 65502082725 771354923332)))

private def wall1M7QHi_20 : TriTree :=
  .node
    (.node
      (.node (w7Mk3 446899431801 182039405322 311852153053) (w7Mk3 216755171763 246743598881 513684677544) (w7Mk3 923172980401 68498260145 549308555271))
      (.node (w7Mk3 224730274022 149768100299 181870593479) (w7Mk3 556078227288 146055166981 379178656923) (w7Mk3 451745731409 64768399841 241783646838))
      (.node (w7Mk3 787002856507 261419717639 210427834256) (w7Mk3 233649089810 86938176955 667785922670) (w7Mk3 355764028387 71106250485 817620723669)))
    (.node
      (.node (w7Mk3 335217525928 202428621379 218429522474) (w7Mk3 225602137376 385336181083 302987008815) (w7Mk3 574256760556 75168787482 1307341353255))
      (.node (w7Mk3 277581286012 116642251543 124855121571) (w7Mk3 494933465018 84682774298 546423404923) (w7Mk3 383269342775 99400420973 273980068271))
      (.node (w7Mk3 528218853393 162113933200 248976743046) (w7Mk3 240916745329 87128988855 1524381673400) (w7Mk3 590619420879 65917971076 980080102046)))
    (.node
      (.node (w7Mk3 1107344709453 293334493989 198558325827) (w7Mk3 252874816642 131615251570 402019784048) (w7Mk3 1368171127754 72753191549 840465101536))
      (.node (w7Mk3 220221449948 122301424250 241952969239) (w7Mk3 233926841984 110645303802 574406698610) (w7Mk3 896085881499 96689596885 460910505497))
      (.node (w7Mk3 350633787925 207247227890 165745663590) (w7Mk3 263173660615 69005996887 1220230511066) (w7Mk3 907184165341 83128963346 867399295539)))

private def wall1M7QHi_21 : TriTree :=
  .node
    (.node
      (.node (w7Mk3 322409007738 156578282912 467098900865) (w7Mk3 228273267337 99464724358 332921232260) (w7Mk3 614274740854 76391132085 649297231722))
      (.node (w7Mk3 295215103321 88982409884 121551917560) (w7Mk3 309428649343 92400276503 359822707720) (w7Mk3 444261180748 65298461002 312665918830))
      (.node (w7Mk3 484791114286 149868727738 408344122994) (w7Mk3 345164089156 84555990191 728443920746) (w7Mk3 460814794138 94788873875 414111327783)))
    (.node
      (.node (w7Mk3 273407655655 204206040683 374704891402) (w7Mk3 279277102078 151939457536 509174054683) (w7Mk3 861818370916 111172861091 759391836887))
      (.node (w7Mk3 245687235485 146068613620 151215677313) (w7Mk3 217145479114 115930727071 523576663482) (w7Mk3 361436326555 140639444683 296380553820))
      (.node (w7Mk3 725767370598 148858403433 397503562678) (w7Mk3 176497418487 104694538585 1461105684343) (w7Mk3 697209351031 69176836409 2019552783287)))
    (.node
      (.node (w7Mk3 383658709558 247382794255 230067707197) (w7Mk3 263950089639 155091297838 507160495623) (w7Mk3 1346178057764 64369354442 896324727497))
      (.node (w7Mk3 209957195814 125956626869 245872612847) (w7Mk3 220366245133 81838172569 880464120053) (w7Mk3 539031016801 60234213873 435068717409))
      (.node (w7Mk3 413146254644 190028283779 222367849091) (w7Mk3 367260211876 65654866840 931556829348) (w7Mk3 641935879767 73838289508 1794382827430)))

private def wall1M7QHi_22 : TriTree :=
  .node
    (.node
      (.node (w7Mk3 502853264507 279903668583 462101112484) (w7Mk3 412850400367 221173402723 327060581621) (w7Mk3 1501143564955 92327449471 567724682275))
      (.node (w7Mk3 350556819438 169550832551 119652821014) (w7Mk3 462788809521 108312456917 536573231864) (w7Mk3 355914277646 96833533125 250280240509))
      (.node (w7Mk3 520712178182 402388626090 208700089514) (w7Mk3 304231095870 70183814894 853767706218) (w7Mk3 400116377851 80719039022 507052667728)))
    (.node
      (.node (w7Mk3 238268292309 251387314387 292676153278) (w7Mk3 338431918351 139355622954 324556321407) (w7Mk3 959268283998 86396687908 1387515152417))
      (.node (w7Mk3 272242000531 345025286938 138647529241) (w7Mk3 297287375038 109564896308 733145673429) (w7Mk3 464694944239 76424826847 722225628172))
      (.node (w7Mk3 587792771647 120686015517 196686748497) (w7Mk3 203189029497 61082627082 886163304782) (w7Mk3 497229070312 56464052258 959209195787)))
    (.node
      (.node (w7Mk3 384317939888 491770246032 157285664631) (w7Mk3 463717085801 115098976987 488448518204) (w7Mk3 993152684193 69598172863 652791193873))
      (.node (w7Mk3 254137517412 115862156531 164167378086) (w7Mk3 279785484468 70662111134 549764563992) (w7Mk3 386893050889 106452032501 420568098957))
      (.node (w7Mk3 335272260726 119066729274 244523938437) (w7Mk3 341595110695 68016828975 520290447296) (w7Mk3 888639817764 90879384028 708280607364)))

private def wall1M7QHi_23 : TriTree :=
  .node
    (.node
      (.node (w7Mk3 354753443148 385074595120 280707153881) (w7Mk3 228687559079 136935450500 419173133944) (w7Mk3 993593677798 65425133256 835031818500))
      (.node (w7Mk3 213924782670 166374811197 184231450307) (w7Mk3 449914791059 230166775301 364497730143) (w7Mk3 569334294676 70731734677 274923173554))
      (.node (w7Mk3 507966875356 181366584982 227411611699) (w7Mk3 296823934702 143866866175 471253872448) (w7Mk3 374501015879 63573055516 597837713641)))
    (.node
      (.node (w7Mk3 313555947688 179360678271 184870645551) (w7Mk3 245987960285 229132327816 337136401161) (w7Mk3 1263062705914 72831990985 1415416710442))
      (.node (w7Mk3 331460495439 114517800976 136228144045) (w7Mk3 353263946896 120956700545 631103257386) (w7Mk3 372468189678 116409923261 499072723410))
      (.node (w7Mk3 640441440899 99704657699 281753370747) (w7Mk3 294301116195 64810101794 3353797016814) (w7Mk3 610515828375 54836257534 1321509118590)))
    (.node
      (.node (w7Mk3 469110113864 245674539158 205647124562) (w7Mk3 210082129389 103914299849 369346356403) (w7Mk3 830712697955 56764680848 1552203916565))
      (.node (w7Mk3 422458188308 139312465770 165985836062) (w7Mk3 213966952220 114298642537 691766345456) (w7Mk3 499032487154 92231337538 369735301286))
      (.node (w7Mk3 428412174149 170718106522 219271785504) (w7Mk3 216849968790 106218547740 987021563750) (w7Mk3 543918277135 53115333639 1921153964570)))

private def wall1M7QHi_24 : TriTree :=
  .node
    (.node
      (.node (w7Mk3 486784023047 169852947807 457579849005) (w7Mk3 293728542040 98276635369 394930291981) (w7Mk3 676381059490 68556771096 823067460506))
      (.node (w7Mk3 396365000003 81779802907 125339581780) (w7Mk3 330650254622 102059997923 359843650444) (w7Mk3 420009477009 70884619456 222380745848))
      (.node (w7Mk3 374493179811 203056166216 358604045955) (w7Mk3 320069234608 64292434525 660530692029) (w7Mk3 347685438364 89036311922 482085442554)))
    (.node
      (.node (w7Mk3 337740367867 162195257671 634547237228) (w7Mk3 341345077112 359536817164 566982613705) (w7Mk3 544992967393 95135021446 1027683664213))
      (.node (w7Mk3 250249906076 160699708392 146334164222) (w7Mk3 190061614190 100948181859 375912631918) (w7Mk3 309233363528 219891239158 317486785337))
      (.node (w7Mk3 716278257442 110208117559 255638718595) (w7Mk3 209204735569 92515028951 888037136241) (w7Mk3 625270683955 70326667523 1255624120578)))
    (.node
      (.node (w7Mk3 385310749734 373579218956 344263473726) (w7Mk3 263357557962 139406831436 749501783340) (w7Mk3 2376574557587 69431627858 985646905462))
      (.node (w7Mk3 249787699837 125582932513 207546302089) (w7Mk3 251676518022 74997347904 1422008703071) (w7Mk3 429303380535 57655578050 515385120555))
      (.node (w7Mk3 411190412246 258719763962 203960940461) (w7Mk3 241141739658 67825830876 572700542326) (w7Mk3 674692296362 132820745424 1258043255211)))

private def wall1M7QHi_25 : TriTree :=
  .node
    (.node
      (.node (w7Mk3 346827889397 231744711958 596631936287) (w7Mk3 304502880654 104841807331 452682506978) (w7Mk3 1016508659994 69266637269 1210277530717))
      (.node (w7Mk3 201629682042 131119345203 162682317483) (w7Mk3 805780405293 216644820219 377923613284) (w7Mk3 388588618970 91266451158 299967731703))
      (.node (w7Mk3 545424268500 396476823987 164106773935) (w7Mk3 412123280884 64542534700 898633135224) (w7Mk3 513646597839 67104018594 505324068071)))
    (.node
      (.node (w7Mk3 238318652467 164926541632 247126074779) (w7Mk3 216219909455 151704454695 356238394880) (w7Mk3 598577160104 72625647340 810901187203))
      (.node (w7Mk3 252231095116 257355865167 170147095620) (w7Mk3 433071575246 92595867023 643849819869) (w7Mk3 749715914173 88867908092 429579732655))
      (.node (w7Mk3 840699430889 132346008877 284029208942) (w7Mk3 239920118081 70561374032 953842865280) (w7Mk3 373658372862 50690058590 734311881743)))
    (.node
      (.node (w7Mk3 538216002903 386622338190 189194537231) (w7Mk3 302709211767 118655604334 1165143065997) (w7Mk3 918183276821 118570634986 700619884045))
      (.node (w7Mk3 234051481904 102218580540 201849496776) (w7Mk3 310406457042 68430653552 1263144151216) (w7Mk3 523525304557 85380934111 312100242078))
      (.node (w7Mk3 509349601339 142804188994 341478255133) (w7Mk3 228071318678 72988295001 552885085535) (w7Mk3 1063315867226 98106115792 759273680345)))

private def wall1M7QHi_26 : TriTree :=
  .node
    (.node
      (.node (w7Mk3 431591158752 285360104264 255875660366) (w7Mk3 207605966667 145888086603 399813536882) (w7Mk3 633841940533 70647742194 528908590785))
      (.node (w7Mk3 310395797376 106972864076 140024405421) (w7Mk3 1042977635773 134728424702 429135318749) (w7Mk3 677292620665 61451308678 272424365405))
      (.node (w7Mk3 859135093594 156213329194 202983017315) (w7Mk3 316799431666 113836028001 631973657000) (w7Mk3 354962542167 91923884180 493550132438)))
    (.node
      (.node (w7Mk3 384658236989 156521980236 216183102837) (w7Mk3 238503691311 205715115538 321453365132) (w7Mk3 546615425710 75636290647 2428734325394))
      (.node (w7Mk3 297010103770 123295930890 169361685244) (w7Mk3 228901248217 99608969835 726913989094) (w7Mk3 521476672349 231420132401 366303728156))
      (.node (w7Mk3 571674312367 147519302900 221856104515) (w7Mk3 187541146434 72440770518 1745648518693) (w7Mk3 812547272719 68905057913 1472732975290)))
    (.node
      (.node (w7Mk3 508548631547 263702237103 298143034188) (w7Mk3 430146519584 146285205505 349553321351) (w7Mk3 1521405248956 59624433627 1058661756522))
      (.node (w7Mk3 300690680184 194518440655 146989318389) (w7Mk3 225516712538 110473845664 883248818543) (w7Mk3 831067521527 65740438488 342075090341))
      (.node (w7Mk3 725486645489 233363576725 177903026722) (w7Mk3 249813236489 86358363349 1404967469299) (w7Mk3 910235785649 71746361520 3646087349891)))

private def wall1M7QHi : TriTree :=
  .node
    (.node (.node wall1M7QHi_0 wall1M7QHi_1 wall1M7QHi_2)
           (.node wall1M7QHi_3 wall1M7QHi_4 wall1M7QHi_5)
           (.node wall1M7QHi_6 wall1M7QHi_7 wall1M7QHi_8))
    (.node (.node wall1M7QHi_9 wall1M7QHi_10 wall1M7QHi_11)
           (.node wall1M7QHi_12 wall1M7QHi_13 wall1M7QHi_14)
           (.node wall1M7QHi_15 wall1M7QHi_16 wall1M7QHi_17))
    (.node (.node wall1M7QHi_18 wall1M7QHi_19 wall1M7QHi_20)
           (.node wall1M7QHi_21 wall1M7QHi_22 wall1M7QHi_23)
           (.node wall1M7QHi_24 wall1M7QHi_25 wall1M7QHi_26))

private def w7CheckPos729 (r : ℕ) : Bool :=
  Nat.blt 0 (TriTree.get 6 wall1M7V r) && Nat.blt 0 (TriTree.get 6 wall1M7U r)

private def w7CheckPos2187 (i : ℕ) : Bool :=
  Nat.blt 0 (TriTree.get 7 wall1M7PLo i)

private def w7Check1 (i : ℕ) : Bool :=
  let p := TriTree.get 7 wall1M7PLo i
  let p4 := TriTree.get 7 wall1M7PLo ((4 * i + 2) % 2187)
  let b := match i % 3 with
    | 0 => 7718 * TriTree.get 6 wall1M7V ((4 * (i / 3)) % 729)
    | 2 => 14403 * TriTree.get 6 wall1M7V ((2 * (i / 3) + 1) % 729)
    | _ => 0
  Nat.ble (10000 * p) (2871 * p4 + b)

private def w7Check2 (i : ℕ) : Bool :=
  let q := TriTree.get 7 wall1M7QHi i
  let q4 := TriTree.get 7 wall1M7QHi ((4 * i + 2) % 2187)
  let b := match i % 3 with
    | 0 =>
      let r := (4 * (i / 3)) % 729
      let vr := TriTree.get 6 wall1M7V r
      7719 * vr * vr * TriTree.get 6 wall1M7U r
    | 2 =>
      let r := (2 * (i / 3) + 1) % 729
      let vr := TriTree.get 6 wall1M7V r
      14404 * vr * vr * TriTree.get 6 wall1M7U r
    | _ => 0
  Nat.ble (2872 * q4 + b) (10000 * q)

private def w7Check3 (r : ℕ) : Bool :=
  let ur := TriTree.get 6 wall1M7U r
  let p0 := TriTree.get 7 wall1M7PLo r
  let p1 := TriTree.get 7 wall1M7PLo (r + 729)
  let p2 := TriTree.get 7 wall1M7PLo (r + 1458)
  let q0 := TriTree.get 7 wall1M7QHi r
  let q1 := TriTree.get 7 wall1M7QHi (r + 729)
  let q2 := TriTree.get 7 wall1M7QHi (r + 1458)
  let p0s := p0 * p0
  let p1s := p1 * p1
  let p2s := p2 * p2
  Nat.ble (1000 * (q0 * p1s * p2s + q1 * p0s * p2s + q2 * p0s * p1s))
          (2985 * ur * p0s * p1s * p2s)

private theorem w7Pos729_0 : w7CheckRange w7CheckPos729 0 81 = true := rfl
private theorem w7Pos729_1 : w7CheckRange w7CheckPos729 81 81 = true := rfl
private theorem w7Pos729_2 : w7CheckRange w7CheckPos729 162 81 = true := rfl
private theorem w7Pos729_3 : w7CheckRange w7CheckPos729 243 81 = true := rfl
private theorem w7Pos729_4 : w7CheckRange w7CheckPos729 324 81 = true := rfl
private theorem w7Pos729_5 : w7CheckRange w7CheckPos729 405 81 = true := rfl
private theorem w7Pos729_6 : w7CheckRange w7CheckPos729 486 81 = true := rfl
private theorem w7Pos729_7 : w7CheckRange w7CheckPos729 567 81 = true := rfl
private theorem w7Pos729_8 : w7CheckRange w7CheckPos729 648 81 = true := rfl
private theorem w7Pos729_all : ∀ r < 729, w7CheckPos729 r = true :=
  w7CheckRange_729 w7CheckPos729 w7Pos729_0 w7Pos729_1 w7Pos729_2 w7Pos729_3 w7Pos729_4 w7Pos729_5 w7Pos729_6 w7Pos729_7 w7Pos729_8

private theorem w7Pos2187_0 : w7CheckRange w7CheckPos2187 0 81 = true := rfl
private theorem w7Pos2187_1 : w7CheckRange w7CheckPos2187 81 81 = true := rfl
private theorem w7Pos2187_2 : w7CheckRange w7CheckPos2187 162 81 = true := rfl
private theorem w7Pos2187_3 : w7CheckRange w7CheckPos2187 243 81 = true := rfl
private theorem w7Pos2187_4 : w7CheckRange w7CheckPos2187 324 81 = true := rfl
private theorem w7Pos2187_5 : w7CheckRange w7CheckPos2187 405 81 = true := rfl
private theorem w7Pos2187_6 : w7CheckRange w7CheckPos2187 486 81 = true := rfl
private theorem w7Pos2187_7 : w7CheckRange w7CheckPos2187 567 81 = true := rfl
private theorem w7Pos2187_8 : w7CheckRange w7CheckPos2187 648 81 = true := rfl
private theorem w7Pos2187_9 : w7CheckRange w7CheckPos2187 729 81 = true := rfl
private theorem w7Pos2187_10 : w7CheckRange w7CheckPos2187 810 81 = true := rfl
private theorem w7Pos2187_11 : w7CheckRange w7CheckPos2187 891 81 = true := rfl
private theorem w7Pos2187_12 : w7CheckRange w7CheckPos2187 972 81 = true := rfl
private theorem w7Pos2187_13 : w7CheckRange w7CheckPos2187 1053 81 = true := rfl
private theorem w7Pos2187_14 : w7CheckRange w7CheckPos2187 1134 81 = true := rfl
private theorem w7Pos2187_15 : w7CheckRange w7CheckPos2187 1215 81 = true := rfl
private theorem w7Pos2187_16 : w7CheckRange w7CheckPos2187 1296 81 = true := rfl
private theorem w7Pos2187_17 : w7CheckRange w7CheckPos2187 1377 81 = true := rfl
private theorem w7Pos2187_18 : w7CheckRange w7CheckPos2187 1458 81 = true := rfl
private theorem w7Pos2187_19 : w7CheckRange w7CheckPos2187 1539 81 = true := rfl
private theorem w7Pos2187_20 : w7CheckRange w7CheckPos2187 1620 81 = true := rfl
private theorem w7Pos2187_21 : w7CheckRange w7CheckPos2187 1701 81 = true := rfl
private theorem w7Pos2187_22 : w7CheckRange w7CheckPos2187 1782 81 = true := rfl
private theorem w7Pos2187_23 : w7CheckRange w7CheckPos2187 1863 81 = true := rfl
private theorem w7Pos2187_24 : w7CheckRange w7CheckPos2187 1944 81 = true := rfl
private theorem w7Pos2187_25 : w7CheckRange w7CheckPos2187 2025 81 = true := rfl
private theorem w7Pos2187_26 : w7CheckRange w7CheckPos2187 2106 81 = true := rfl
private theorem w7Pos2187_b0 : ∀ j < 729, w7CheckPos2187 (0 + j) = true :=
  w7CheckRange_729_at w7CheckPos2187 0 w7Pos2187_0 w7Pos2187_1 w7Pos2187_2 w7Pos2187_3 w7Pos2187_4 w7Pos2187_5 w7Pos2187_6 w7Pos2187_7 w7Pos2187_8
private theorem w7Pos2187_b1 : ∀ j < 729, w7CheckPos2187 (729 + j) = true :=
  w7CheckRange_729_at w7CheckPos2187 729 w7Pos2187_9 w7Pos2187_10 w7Pos2187_11 w7Pos2187_12 w7Pos2187_13 w7Pos2187_14 w7Pos2187_15 w7Pos2187_16 w7Pos2187_17
private theorem w7Pos2187_b2 : ∀ j < 729, w7CheckPos2187 (1458 + j) = true :=
  w7CheckRange_729_at w7CheckPos2187 1458 w7Pos2187_18 w7Pos2187_19 w7Pos2187_20 w7Pos2187_21 w7Pos2187_22 w7Pos2187_23 w7Pos2187_24 w7Pos2187_25 w7Pos2187_26
private theorem w7Pos2187_all : ∀ i < 2187, w7CheckPos2187 i = true :=
  w7CheckRange_2187 w7CheckPos2187 w7Pos2187_b0 w7Pos2187_b1 w7Pos2187_b2

private theorem w7C1_0 : w7CheckRange w7Check1 0 81 = true := rfl
private theorem w7C1_1 : w7CheckRange w7Check1 81 81 = true := rfl
private theorem w7C1_2 : w7CheckRange w7Check1 162 81 = true := rfl
private theorem w7C1_3 : w7CheckRange w7Check1 243 81 = true := rfl
private theorem w7C1_4 : w7CheckRange w7Check1 324 81 = true := rfl
private theorem w7C1_5 : w7CheckRange w7Check1 405 81 = true := rfl
private theorem w7C1_6 : w7CheckRange w7Check1 486 81 = true := rfl
private theorem w7C1_7 : w7CheckRange w7Check1 567 81 = true := rfl
private theorem w7C1_8 : w7CheckRange w7Check1 648 81 = true := rfl
private theorem w7C1_9 : w7CheckRange w7Check1 729 81 = true := rfl
private theorem w7C1_10 : w7CheckRange w7Check1 810 81 = true := rfl
private theorem w7C1_11 : w7CheckRange w7Check1 891 81 = true := rfl
private theorem w7C1_12 : w7CheckRange w7Check1 972 81 = true := rfl
private theorem w7C1_13 : w7CheckRange w7Check1 1053 81 = true := rfl
private theorem w7C1_14 : w7CheckRange w7Check1 1134 81 = true := rfl
private theorem w7C1_15 : w7CheckRange w7Check1 1215 81 = true := rfl
private theorem w7C1_16 : w7CheckRange w7Check1 1296 81 = true := rfl
private theorem w7C1_17 : w7CheckRange w7Check1 1377 81 = true := rfl
private theorem w7C1_18 : w7CheckRange w7Check1 1458 81 = true := rfl
private theorem w7C1_19 : w7CheckRange w7Check1 1539 81 = true := rfl
private theorem w7C1_20 : w7CheckRange w7Check1 1620 81 = true := rfl
private theorem w7C1_21 : w7CheckRange w7Check1 1701 81 = true := rfl
private theorem w7C1_22 : w7CheckRange w7Check1 1782 81 = true := rfl
private theorem w7C1_23 : w7CheckRange w7Check1 1863 81 = true := rfl
private theorem w7C1_24 : w7CheckRange w7Check1 1944 81 = true := rfl
private theorem w7C1_25 : w7CheckRange w7Check1 2025 81 = true := rfl
private theorem w7C1_26 : w7CheckRange w7Check1 2106 81 = true := rfl
private theorem w7C1_b0 : ∀ j < 729, w7Check1 (0 + j) = true :=
  w7CheckRange_729_at w7Check1 0 w7C1_0 w7C1_1 w7C1_2 w7C1_3 w7C1_4 w7C1_5 w7C1_6 w7C1_7 w7C1_8
private theorem w7C1_b1 : ∀ j < 729, w7Check1 (729 + j) = true :=
  w7CheckRange_729_at w7Check1 729 w7C1_9 w7C1_10 w7C1_11 w7C1_12 w7C1_13 w7C1_14 w7C1_15 w7C1_16 w7C1_17
private theorem w7C1_b2 : ∀ j < 729, w7Check1 (1458 + j) = true :=
  w7CheckRange_729_at w7Check1 1458 w7C1_18 w7C1_19 w7C1_20 w7C1_21 w7C1_22 w7C1_23 w7C1_24 w7C1_25 w7C1_26
private theorem w7C1_all : ∀ i < 2187, w7Check1 i = true :=
  w7CheckRange_2187 w7Check1 w7C1_b0 w7C1_b1 w7C1_b2

private theorem w7C2_0 : w7CheckRange w7Check2 0 81 = true := rfl
private theorem w7C2_1 : w7CheckRange w7Check2 81 81 = true := rfl
private theorem w7C2_2 : w7CheckRange w7Check2 162 81 = true := rfl
private theorem w7C2_3 : w7CheckRange w7Check2 243 81 = true := rfl
private theorem w7C2_4 : w7CheckRange w7Check2 324 81 = true := rfl
private theorem w7C2_5 : w7CheckRange w7Check2 405 81 = true := rfl
private theorem w7C2_6 : w7CheckRange w7Check2 486 81 = true := rfl
private theorem w7C2_7 : w7CheckRange w7Check2 567 81 = true := rfl
private theorem w7C2_8 : w7CheckRange w7Check2 648 81 = true := rfl
private theorem w7C2_9 : w7CheckRange w7Check2 729 81 = true := rfl
private theorem w7C2_10 : w7CheckRange w7Check2 810 81 = true := rfl
private theorem w7C2_11 : w7CheckRange w7Check2 891 81 = true := rfl
private theorem w7C2_12 : w7CheckRange w7Check2 972 81 = true := rfl
private theorem w7C2_13 : w7CheckRange w7Check2 1053 81 = true := rfl
private theorem w7C2_14 : w7CheckRange w7Check2 1134 81 = true := rfl
private theorem w7C2_15 : w7CheckRange w7Check2 1215 81 = true := rfl
private theorem w7C2_16 : w7CheckRange w7Check2 1296 81 = true := rfl
private theorem w7C2_17 : w7CheckRange w7Check2 1377 81 = true := rfl
private theorem w7C2_18 : w7CheckRange w7Check2 1458 81 = true := rfl
private theorem w7C2_19 : w7CheckRange w7Check2 1539 81 = true := rfl
private theorem w7C2_20 : w7CheckRange w7Check2 1620 81 = true := rfl
private theorem w7C2_21 : w7CheckRange w7Check2 1701 81 = true := rfl
private theorem w7C2_22 : w7CheckRange w7Check2 1782 81 = true := rfl
private theorem w7C2_23 : w7CheckRange w7Check2 1863 81 = true := rfl
private theorem w7C2_24 : w7CheckRange w7Check2 1944 81 = true := rfl
private theorem w7C2_25 : w7CheckRange w7Check2 2025 81 = true := rfl
private theorem w7C2_26 : w7CheckRange w7Check2 2106 81 = true := rfl
private theorem w7C2_b0 : ∀ j < 729, w7Check2 (0 + j) = true :=
  w7CheckRange_729_at w7Check2 0 w7C2_0 w7C2_1 w7C2_2 w7C2_3 w7C2_4 w7C2_5 w7C2_6 w7C2_7 w7C2_8
private theorem w7C2_b1 : ∀ j < 729, w7Check2 (729 + j) = true :=
  w7CheckRange_729_at w7Check2 729 w7C2_9 w7C2_10 w7C2_11 w7C2_12 w7C2_13 w7C2_14 w7C2_15 w7C2_16 w7C2_17
private theorem w7C2_b2 : ∀ j < 729, w7Check2 (1458 + j) = true :=
  w7CheckRange_729_at w7Check2 1458 w7C2_18 w7C2_19 w7C2_20 w7C2_21 w7C2_22 w7C2_23 w7C2_24 w7C2_25 w7C2_26
private theorem w7C2_all : ∀ i < 2187, w7Check2 i = true :=
  w7CheckRange_2187 w7Check2 w7C2_b0 w7C2_b1 w7C2_b2

private theorem w7C3_0 : w7CheckRange w7Check3 0 81 = true := rfl
private theorem w7C3_1 : w7CheckRange w7Check3 81 81 = true := rfl
private theorem w7C3_2 : w7CheckRange w7Check3 162 81 = true := rfl
private theorem w7C3_3 : w7CheckRange w7Check3 243 81 = true := rfl
private theorem w7C3_4 : w7CheckRange w7Check3 324 81 = true := rfl
private theorem w7C3_5 : w7CheckRange w7Check3 405 81 = true := rfl
private theorem w7C3_6 : w7CheckRange w7Check3 486 81 = true := rfl
private theorem w7C3_7 : w7CheckRange w7Check3 567 81 = true := rfl
private theorem w7C3_8 : w7CheckRange w7Check3 648 81 = true := rfl
private theorem w7C3_all : ∀ r < 729, w7Check3 r = true :=
  w7CheckRange_729 w7Check3 w7C3_0 w7C3_1 w7C3_2 w7C3_3 w7C3_4 w7C3_5 w7C3_6 w7C3_7 w7C3_8

/-- **Theorem 5.7D — Unconditional `m = 7` Exponential Decay of `E[(taoDensityLam (2^(9/10)) k)^(-1)]`**
(Report U Note 4): certified by 5,103 exact-integer sparse-resolvent `TriTree` checks and 5th/10th-power
weight brackets at `λ₀ = 2^(9/10)` (`γ = 9/10 = 0.90`), giving contraction rate `ρ = 995 / 1000 < 1`! -/
theorem taoDensityLam_inv_mean_exp_decay_gamma_nine_tenths :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 7 ≤ k →
      taoHaarAvg (fun i : Fin (3 ^ (k - 1)) =>
        (taoDensityLam ((2 : ℝ) ^ ((9 : ℝ) / 10)) k i)⁻¹) ≤
      C * (995 / 1000 : ℝ) ^ (k - 7) := by
  let v : Fin (3 ^ (7 - 1)) → ℝ := fun r => (TriTree.get 6 wall1M7V r.val : ℝ)
  let u : Fin (3 ^ (7 - 1)) → ℝ := fun r => (TriTree.get 6 wall1M7U r.val : ℝ)
  let p_lo : Fin (3 ^ 7) → ℝ := fun i => (TriTree.get 7 wall1M7PLo i.val : ℝ)
  let q_hi : Fin (3 ^ 7) → ℝ := fun i => (TriTree.get 7 wall1M7QHi i.val : ℝ)
  have hv_pos : ∀ r : Fin (3 ^ (7 - 1)), 0 < v r := fun r => by
    have h := w7Pos729_all r.val r.isLt
    simp only [w7CheckPos729, Bool.and_eq_true, Nat.blt_eq] at h
    exact Nat.cast_pos.mpr h.1
  have hu_pos : ∀ r : Fin (3 ^ (7 - 1)), 0 < u r := fun r => by
    have h := w7Pos729_all r.val r.isLt
    simp only [w7CheckPos729, Bool.and_eq_true, Nat.blt_eq] at h
    exact Nat.cast_pos.mpr h.2
  have hp_pos : ∀ i : Fin (3 ^ 7), 0 < p_lo i := fun i => by
    have h := w7Pos2187_all i.val i.isLt
    simp only [w7CheckPos2187, Nat.blt_eq] at h
    exact Nat.cast_pos.mpr h
  have hw4 := wall1Lam0_w4_bounds
  have hw1 := wall1Lam0_w1_bounds
  have hw3 := wall1Lam0_w3_bounds
  have hp_sub : ∀ i : Fin (3 ^ 7),
      p_lo i ≤ wall1Lam0 ^ (-2 : ℝ) * p_lo (taoNext4 (7 + 1) i) +
        taoBranchOpLam (by decide : 2 ≤ 7 + 1) wall1Lam0 v i := by
    intro i
    have hc := w7C1_all i.val i.isLt
    unfold w7Check1 at hc
    have hleN := Nat.ble_eq.mp hc
    dsimp only [p_lo, v, taoNext4, next4]
    unfold taoBranchOpLam r1 r3
    have hrc : i.val % 3 = 0 ∨ i.val % 3 = 1 ∨ i.val % 3 = 2 := by omega
    rcases hrc with h0 | h1 | h2
    · rw [h0] at hleN
      simp only [h0, ↓reduceIte, show ¬ ((0 : ℕ) = 2) by decide, add_zero]
      have hR : (10000 : ℝ) * (TriTree.get 7 wall1M7PLo i.val : ℝ) ≤
          (2871 : ℝ) * (TriTree.get 7 wall1M7PLo ((4 * i.val + 2) % 2187) : ℝ) +
          (7718 : ℝ) * (TriTree.get 6 wall1M7V ((4 * (i.val / 3)) % 729) : ℝ) := by
        exact_mod_cast hleN
      have hm4 := mul_le_mul_of_nonneg_right hw4.1 (Nat.cast_nonneg (α := ℝ) (TriTree.get 7 wall1M7PLo ((4 * i.val + 2) % 2187)))
      have hm1 := mul_le_mul_of_nonneg_right hw1.1 (Nat.cast_nonneg (α := ℝ) (TriTree.get 6 wall1M7V ((4 * (i.val / 3)) % 729)))
      linarith
    · rw [h1] at hleN
      simp only [h1, show ¬ ((1 : ℕ) = 0) by decide, show ¬ ((1 : ℕ) = 2) by decide, ↓reduceIte, add_zero]
      change (TriTree.get 7 wall1M7PLo i.val : ℝ) ≤
        wall1Lam0 ^ (-2 : ℝ) * (TriTree.get 7 wall1M7PLo ((4 * i.val + 2) % 2187) : ℝ)
      have hR : (10000 : ℝ) * (TriTree.get 7 wall1M7PLo i.val : ℝ) ≤
          (2871 : ℝ) * (TriTree.get 7 wall1M7PLo ((4 * i.val + 2) % 2187) : ℝ) := by
        exact_mod_cast (by simpa only [add_zero] using hleN :
          10000 * TriTree.get 7 wall1M7PLo i.val ≤ 2871 * TriTree.get 7 wall1M7PLo ((4 * i.val + 2) % 2187))
      have hm4 := mul_le_mul_of_nonneg_right hw4.1 (Nat.cast_nonneg (α := ℝ) (TriTree.get 7 wall1M7PLo ((4 * i.val + 2) % 2187)))
      linarith
    · rw [h2] at hleN
      simp only [h2, show ¬ ((2 : ℕ) = 0) by decide, ↓reduceIte, zero_add]
      have hR : (10000 : ℝ) * (TriTree.get 7 wall1M7PLo i.val : ℝ) ≤
          (2871 : ℝ) * (TriTree.get 7 wall1M7PLo ((4 * i.val + 2) % 2187) : ℝ) +
          (14403 : ℝ) * (TriTree.get 6 wall1M7V ((2 * (i.val / 3) + 1) % 729) : ℝ) := by
        exact_mod_cast hleN
      have hm4 := mul_le_mul_of_nonneg_right hw4.1 (Nat.cast_nonneg (α := ℝ) (TriTree.get 7 wall1M7PLo ((4 * i.val + 2) % 2187)))
      have hm3 := mul_le_mul_of_nonneg_right hw3.1 (Nat.cast_nonneg (α := ℝ) (TriTree.get 6 wall1M7V ((2 * (i.val / 3) + 1) % 729)))
      linarith
  have hq_sup : ∀ i : Fin (3 ^ 7),
      wall1Lam0 ^ (-2 : ℝ) * q_hi (taoNext4 (7 + 1) i) +
        taoBranchOpLam (by decide : 2 ≤ 7 + 1) wall1Lam0 (fun r => (v r) ^ 2 * u r) i ≤ q_hi i := by
    intro i
    have hc := w7C2_all i.val i.isLt
    unfold w7Check2 at hc
    have hleN := Nat.ble_eq.mp hc
    dsimp only [q_hi, v, u, taoNext4, next4]
    unfold taoBranchOpLam r1 r3
    have hrc : i.val % 3 = 0 ∨ i.val % 3 = 1 ∨ i.val % 3 = 2 := by omega
    rcases hrc with h0 | h1 | h2
    · rw [h0] at hleN
      simp only [h0, ↓reduceIte, show ¬ ((0 : ℕ) = 2) by decide, add_zero]
      have hR : (2872 : ℝ) * (TriTree.get 7 wall1M7QHi ((4 * i.val + 2) % 2187) : ℝ) +
          (7719 : ℝ) * ((TriTree.get 6 wall1M7V ((4 * (i.val / 3)) % 729) : ℝ) ^ 2 *
            (TriTree.get 6 wall1M7U ((4 * (i.val / 3)) % 729) : ℝ)) ≤
          (10000 : ℝ) * (TriTree.get 7 wall1M7QHi i.val : ℝ) := by
        have hR0 : (2872 : ℝ) * (TriTree.get 7 wall1M7QHi ((4 * i.val + 2) % 2187) : ℝ) +
            (7719 : ℝ) * (TriTree.get 6 wall1M7V ((4 * (i.val / 3)) % 729) : ℝ) *
              (TriTree.get 6 wall1M7V ((4 * (i.val / 3)) % 729) : ℝ) *
              (TriTree.get 6 wall1M7U ((4 * (i.val / 3)) % 729) : ℝ) ≤
            (10000 : ℝ) * (TriTree.get 7 wall1M7QHi i.val : ℝ) := by exact_mod_cast hleN
        linarith [show (7719 : ℝ) * ((TriTree.get 6 wall1M7V ((4 * (i.val / 3)) % 729) : ℝ) ^ 2 *
            (TriTree.get 6 wall1M7U ((4 * (i.val / 3)) % 729) : ℝ)) =
            (7719 : ℝ) * (TriTree.get 6 wall1M7V ((4 * (i.val / 3)) % 729) : ℝ) *
              (TriTree.get 6 wall1M7V ((4 * (i.val / 3)) % 729) : ℝ) *
              (TriTree.get 6 wall1M7U ((4 * (i.val / 3)) % 729) : ℝ) by ring]
      change wall1Lam0 ^ (-2 : ℝ) * (TriTree.get 7 wall1M7QHi ((4 * i.val + 2) % 2187) : ℝ) +
        wall1Lam0 ^ (Real.log 3 / Real.log 2 - 2) *
          ((TriTree.get 6 wall1M7V ((4 * (i.val / 3)) % 729) : ℝ) ^ 2 *
            (TriTree.get 6 wall1M7U ((4 * (i.val / 3)) % 729) : ℝ)) ≤
        (TriTree.get 7 wall1M7QHi i.val : ℝ)
      have hm4 := mul_le_mul_of_nonneg_right hw4.2 (Nat.cast_nonneg (α := ℝ) (TriTree.get 7 wall1M7QHi ((4 * i.val + 2) % 2187)))
      have hm1 := mul_le_mul_of_nonneg_right hw1.2
        (mul_nonneg (sq_nonneg (TriTree.get 6 wall1M7V ((4 * (i.val / 3)) % 729) : ℝ))
          (Nat.cast_nonneg (α := ℝ) (TriTree.get 6 wall1M7U ((4 * (i.val / 3)) % 729))))
      linarith
    · rw [h1] at hleN
      simp only [h1, show ¬ ((1 : ℕ) = 0) by decide, show ¬ ((1 : ℕ) = 2) by decide, ↓reduceIte, add_zero]
      change wall1Lam0 ^ (-2 : ℝ) * (TriTree.get 7 wall1M7QHi ((4 * i.val + 2) % 2187) : ℝ) ≤
        (TriTree.get 7 wall1M7QHi i.val : ℝ)
      have hR : (2872 : ℝ) * (TriTree.get 7 wall1M7QHi ((4 * i.val + 2) % 2187) : ℝ) ≤
          (10000 : ℝ) * (TriTree.get 7 wall1M7QHi i.val : ℝ) := by
        exact_mod_cast (by simpa only [add_zero] using hleN :
          2872 * TriTree.get 7 wall1M7QHi ((4 * i.val + 2) % 2187) ≤ 10000 * TriTree.get 7 wall1M7QHi i.val)
      have hm4 := mul_le_mul_of_nonneg_right hw4.2 (Nat.cast_nonneg (α := ℝ) (TriTree.get 7 wall1M7QHi ((4 * i.val + 2) % 2187)))
      linarith
    · rw [h2] at hleN
      simp only [h2, show ¬ ((2 : ℕ) = 0) by decide, ↓reduceIte, zero_add]
      have hR : (2872 : ℝ) * (TriTree.get 7 wall1M7QHi ((4 * i.val + 2) % 2187) : ℝ) +
          (14404 : ℝ) * ((TriTree.get 6 wall1M7V ((2 * (i.val / 3) + 1) % 729) : ℝ) ^ 2 *
            (TriTree.get 6 wall1M7U ((2 * (i.val / 3) + 1) % 729) : ℝ)) ≤
          (10000 : ℝ) * (TriTree.get 7 wall1M7QHi i.val : ℝ) := by
        have hR0 : (2872 : ℝ) * (TriTree.get 7 wall1M7QHi ((4 * i.val + 2) % 2187) : ℝ) +
            (14404 : ℝ) * (TriTree.get 6 wall1M7V ((2 * (i.val / 3) + 1) % 729) : ℝ) *
              (TriTree.get 6 wall1M7V ((2 * (i.val / 3) + 1) % 729) : ℝ) *
              (TriTree.get 6 wall1M7U ((2 * (i.val / 3) + 1) % 729) : ℝ) ≤
            (10000 : ℝ) * (TriTree.get 7 wall1M7QHi i.val : ℝ) := by exact_mod_cast hleN
        linarith [show (14404 : ℝ) * ((TriTree.get 6 wall1M7V ((2 * (i.val / 3) + 1) % 729) : ℝ) ^ 2 *
            (TriTree.get 6 wall1M7U ((2 * (i.val / 3) + 1) % 729) : ℝ)) =
            (14404 : ℝ) * (TriTree.get 6 wall1M7V ((2 * (i.val / 3) + 1) % 729) : ℝ) *
              (TriTree.get 6 wall1M7V ((2 * (i.val / 3) + 1) % 729) : ℝ) *
              (TriTree.get 6 wall1M7U ((2 * (i.val / 3) + 1) % 729) : ℝ) by ring]
      change wall1Lam0 ^ (-2 : ℝ) * (TriTree.get 7 wall1M7QHi ((4 * i.val + 2) % 2187) : ℝ) +
        wall1Lam0 ^ (Real.log 3 / Real.log 2 - 1) *
          ((TriTree.get 6 wall1M7V ((2 * (i.val / 3) + 1) % 729) : ℝ) ^ 2 *
            (TriTree.get 6 wall1M7U ((2 * (i.val / 3) + 1) % 729) : ℝ)) ≤
        (TriTree.get 7 wall1M7QHi i.val : ℝ)
      have hm4 := mul_le_mul_of_nonneg_right hw4.2 (Nat.cast_nonneg (α := ℝ) (TriTree.get 7 wall1M7QHi ((4 * i.val + 2) % 2187)))
      have hm3 := mul_le_mul_of_nonneg_right hw3.2
        (mul_nonneg (sq_nonneg (TriTree.get 6 wall1M7V ((2 * (i.val / 3) + 1) % 729) : ℝ))
          (Nat.cast_nonneg (α := ℝ) (TriTree.get 6 wall1M7U ((2 * (i.val / 3) + 1) % 729))))
      linarith
  have hcontract : ∀ r : Fin (3 ^ (7 - 1)),
      (1 / 3 : ℝ) *
        (q_hi ⟨r.val, lt_trans r.isLt (Nat.pow_lt_pow_right (by decide) (by decide))⟩ /
            (p_lo ⟨r.val, lt_trans r.isLt (Nat.pow_lt_pow_right (by decide) (by decide))⟩) ^ 2 +
         q_hi ⟨r.val + 3 ^ (7 - 1), by have := r.isLt; omega⟩ /
            (p_lo ⟨r.val + 3 ^ (7 - 1), by have := r.isLt; omega⟩) ^ 2 +
         q_hi ⟨r.val + 2 * 3 ^ (7 - 1), by have := r.isLt; omega⟩ /
            (p_lo ⟨r.val + 2 * 3 ^ (7 - 1), by have := r.isLt; omega⟩) ^ 2) ≤
        (995 / 1000 : ℝ) * u r := by
    intro r
    have hc := w7C3_all r.val r.isLt
    unfold w7Check3 at hc
    have hleN := Nat.ble_eq.mp hc
    have hP0 : 0 < (TriTree.get 7 wall1M7PLo r.val : ℝ) := hp_pos ⟨r.val, lt_trans r.isLt (by decide)⟩
    have hP1 : 0 < (TriTree.get 7 wall1M7PLo (r.val + 729) : ℝ) := hp_pos ⟨r.val + 729, by have := r.isLt; omega⟩
    have hP2 : 0 < (TriTree.get 7 wall1M7PLo (r.val + 1458) : ℝ) := hp_pos ⟨r.val + 1458, by have := r.isLt; omega⟩
    set P0 : ℝ := (TriTree.get 7 wall1M7PLo r.val : ℝ)
    set P1 : ℝ := (TriTree.get 7 wall1M7PLo (r.val + 729) : ℝ)
    set P2 : ℝ := (TriTree.get 7 wall1M7PLo (r.val + 1458) : ℝ)
    set Q0 : ℝ := (TriTree.get 7 wall1M7QHi r.val : ℝ)
    set Q1 : ℝ := (TriTree.get 7 wall1M7QHi (r.val + 729) : ℝ)
    set Q2 : ℝ := (TriTree.get 7 wall1M7QHi (r.val + 1458) : ℝ)
    set U : ℝ := (TriTree.get 6 wall1M7U r.val : ℝ)
    have hR : (1000 : ℝ) * (Q0 * (P1 * P1) * (P2 * P2) + Q1 * (P0 * P0) * (P2 * P2) + Q2 * (P0 * P0) * (P1 * P1)) ≤
        (2985 : ℝ) * U * (P0 * P0) * (P1 * P1) * (P2 * P2) := by
      have hcast := (Nat.cast_le (α := ℝ)).mpr hleN
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] at hcast
      exact hcast
    have hden : 0 < (3000 : ℝ) * P0 ^ 2 * P1 ^ 2 * P2 ^ 2 := by positivity
    have hdiv := div_le_div_of_nonneg_right hR (le_of_lt hden)
    have hL : (1000 : ℝ) * (Q0 * (P1 * P1) * (P2 * P2) + Q1 * (P0 * P0) * (P2 * P2) + Q2 * (P0 * P0) * (P1 * P1)) /
        ((3000 : ℝ) * P0 ^ 2 * P1 ^ 2 * P2 ^ 2) =
        (1 / 3 : ℝ) * (Q0 / P0 ^ 2 + Q1 / P1 ^ 2 + Q2 / P2 ^ 2) := by
      field_simp [ne_of_gt hP0, ne_of_gt hP1, ne_of_gt hP2]; ring
    have hR2 : (2985 : ℝ) * U * (P0 * P0) * (P1 * P1) * (P2 * P2) /
        ((3000 : ℝ) * P0 ^ 2 * P1 ^ 2 * P2 ^ 2) = (995 / 1000 : ℝ) * U := by
      field_simp [ne_of_gt hP0, ne_of_gt hP1, ne_of_gt hP2]; ring
    rw [hL, hR2] at hdiv
    exact hdiv
  exact taoDensityLam_inv_mean_exp_decay_of_sparse_cert (by decide : 2 ≤ 7)
    wall1Lam0_gt_one (by norm_num : (0 : ℝ) < 995 / 1000) hv_pos hu_pos hp_pos hp_sub hq_sup hcontract

/-- **Corollary 5.7E — Full-Range `k ≥ 1` Unconditional Exponential Decay at `γ = 9/10`**:
absorbing the 6 finite base steps `k = 1, …, 6` into the leading constant yields
`E[(taoDensityLam (2^(9/10)) k)^(-1)] ≤ C * (995 / 1000)^k` for EVERY `k ≥ 1`! -/
theorem taoDensityLam_inv_mean_exp_decay_gamma_nine_tenths_all :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k →
      taoHaarAvg (fun i : Fin (3 ^ (k - 1)) =>
        (taoDensityLam ((2 : ℝ) ^ ((9 : ℝ) / 10)) k i)⁻¹) ≤
      C * (995 / 1000 : ℝ) ^ k := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := taoDensityLam_inv_mean_exp_decay_gamma_nine_tenths
  set ρ : ℝ := 995 / 1000
  have hρ_pos : 0 < ρ := by dsimp only [ρ]; norm_num
  let term : ℕ → ℝ := fun j =>
    taoHaarAvg (fun i : Fin (3 ^ (j - 1)) => (taoDensityLam wall1Lam0 j i)⁻¹) / ρ ^ j
  have hterm_nn : ∀ j : ℕ, 0 ≤ term j := by
    intro j; dsimp only [term]
    apply div_nonneg _ (pow_nonneg (le_of_lt hρ_pos) j)
    unfold taoHaarAvg
    apply mul_nonneg (by positivity)
    apply Finset.sum_nonneg; intro i _
    apply inv_nonneg.mpr
    cases j with
    | zero => simp only [taoDensityLam]; norm_num
    | succ j' => exact le_of_lt (taoDensityLam_pos wall1Lam0_gt_one (by omega) i)
  set S : ℝ := ∑ j ∈ Finset.range 7, term j
  set C : ℝ := max (C₀ / ρ ^ 7) (S + 1)
  have hC_pos : 0 < C := lt_of_lt_of_le (div_pos hC₀_pos (pow_pos hρ_pos 7)) (le_max_left _ _)
  refine ⟨C, hC_pos, fun k hk => ?_⟩
  by_cases h7 : 7 ≤ k
  · have hstep := hC₀ k h7
    obtain ⟨d, rfl⟩ : ∃ d, k = 7 + d := ⟨k - 7, by omega⟩
    rw [Nat.add_sub_cancel_left] at hstep
    have hC0_le : C₀ ≤ C * ρ ^ 7 := (div_le_iff₀ (pow_pos hρ_pos 7)).mp (le_max_left _ _)
    calc taoHaarAvg (fun i : Fin (3 ^ (7 + d - 1)) => (taoDensityLam wall1Lam0 (7 + d) i)⁻¹)
        ≤ C₀ * ρ ^ d := hstep
      _ ≤ (C * ρ ^ 7) * ρ ^ d := mul_le_mul_of_nonneg_right hC0_le (pow_nonneg (le_of_lt hρ_pos) d)
      _ = C * ρ ^ (7 + d) := by rw [pow_add]; ring
  · have hk7 : k ∈ Finset.range 7 := Finset.mem_range.mpr (by omega)
    have hle_S : term k ≤ S := Finset.single_le_sum (fun j _ => hterm_nn j) hk7
    have hle_C : term k ≤ C := le_trans (by linarith) (le_max_right _ _)
    exact (div_le_iff₀ (pow_pos hρ_pos k)).mp hle_C

end ConcreteM7Certificate

end
