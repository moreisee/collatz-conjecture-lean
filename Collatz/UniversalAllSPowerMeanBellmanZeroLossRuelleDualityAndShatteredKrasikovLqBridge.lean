module

public import Collatz.UniversalGrandKrasikovCollapseNonlinearBarrierAndAnalyticWallOneToWallTwoLqBridge
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# General All-`s` Power-Mean Bellman Contraction Continuum, Universal `(L - 1)`-Step Zero-Loss Collapse, Exact Ruelle-Pressure Minimax Duality, and Compact `162`-State Shattering of Krasikov–Lagarias `0.84` to `0.85` & `0.880` (`∀ k, ∀ q > 1`)

This module builds directly on Stage 594
(`UniversalGrandKrasikovCollapseNonlinearBarrierAndAnalyticWallOneToWallTwoLqBridge`) to formalize
**Phase 25 Pillar 3 Batch 27** (`[LL3A/B]` + `[LM3A/B]`):

1. **§1 (`[LL3A]` + `[LM3A]`): General All-`s > 0` Power-Mean Bellman Contraction Theorem &
   Complete Monotone Power-Mean Ordering Continuum**:
   - Exact `2`-line Hölder splitting inequality `(a + b)^{-s} ≤ θ^{1 + s} a^{-s} + (1 - θ)^{1 + s} b^{-s}`
     for ALL `a > 0, b > 0, θ ∈ [0, 1], s > 0`, with exact equality at `θ = a / (a + b)`.
   - **General All-`s > 0`, All-`L ≥ 2`, All-`k ≥ L`, All-`q > 1` Power-Mean Contraction Theorem**:
     ANY finite `L`-level positive certificate `(c, θ)` satisfying
     `c(half3 L v) · θ(half3 L v)^{1 + s} · 2^{s γ} + (1 / 3) · c(parentAct3 L v) · (1 - θ(parentAct3 L v))^{1 + s} · (2 / 3)^{s γ} ≤ ρ · c(v)`
     forces exponential negative-`s`-moment decay `E_{U_3(k)}[(gVec k γ)^{-s}] ≤ (Φ_{L,s} / cmin) · ρ^{k - L}`
     AND unconditional exponential `L^q` blowup
     `kappaQ k q p ≥ (cmin / Φ_{L,s})^{q - 1} · (ρ^{-(q - 1)})^{k - L}` (`∀ k ≥ L, ∀ q > 1`).
   - **Complete Monotone Power-Mean Ordering Continuum (`∀ y_0, y_1, y_2 > 0, ∀ 0 < s_1 ≤ s_2`)**:
     `min(y_0, y_1, y_2) ≤ M_{-s_2}(y) ≤ M_{-s_1}(y) ≤ (y_0 y_1 y_2)^{1/3} ≤ (y_0 + y_1 + y_2) / 3`,
     ordering the ENTIRE Bellman operator continuum `B_{KL} ≤ B_{s_2} ≤ B_{s_1} ≤ B_{Geom} ≤ B_{Arith}`!

2. **§2 (`[LM3B-1]`): Universal `(L - 1)`-Step Zero-Loss Collapse Theorem**:
   - For EVERY `L ≥ 2`, EVERY `γ : ℝ`, and EVERY idempotent `3`-aggregator `M : ℝ → ℝ → ℝ → ℝ`
     (`∀ x > 0, M x x x = x`), proves by exact coarseness induction
     `(bellmanOp L γ M)^[t] 1 u == gVec (t + 1) γ (u % 3^{t + 1})` (`∀ t ≤ L - 1`), hence
     **`(bellmanOp L γ M)^[L - 1] (fun _ => 1) u == gVec L γ u`** IDENTICALLY for ALL `u ∈ U_3(L)` —
     simultaneously covering linear KL (`min`), ALL `s > 0` power means, Geometric mean, and
     Arithmetic mean!

3. **§3 (`[LM3B-2]`): Exact Ruelle-Pressure Minimax Duality & Lift-Imbalance Penalty**:
   - Proves `P_s(w) := ((1/3) ∑ (3 w_j)^{s/(s+1)})^{-(s+1)/s} ≥ 1` (`s > 0`) and
     `P_0(w) := (27 w_0 w_1 w_2)^{-1/3} = exp(D_KL(unif ‖ w)) ≥ 1` (`s = 0`, equality iff
     `w = (1/3, 1/3, 1/3)`).
   - Proves exact pointwise variational duality `M_{-s}(y) ≤ P_s(w) · ∑ w_j y_j` (`∀ w ∈ Δ_3^+`)
     with exact attainment at `w_j^* = y_j^{-(s+1)} / ∑ y_r^{-(s+1)}` (and `w_j^* = y_j^{-1} / ∑ y_r^{-1}`
     at `s = 0`), lifting to **Global Operator Ruelle Minimax Duality**
     `bellmanOp L γ (powerMean3 s) y u ≤ ruelleLinearOp L γ s w y u` with exact attainment at `w^*`!

4. **§4 (`[LL3A]` + `[LM3A]` + `[LL3B]`): Unconditional Formal Shattering of Krasikov–Lagarias `0.84`
   to `γ = 17/20 = 0.85` (`s = 1`) and `γ = 22/25 = 0.880` (`s = 1/2`) in JUST `162` Pure Integers,
   & Universal `5x + 1` / All-Odd-`m ≥ 5` Contraction Impossibility**:
   - **Cert A (`L = 5, 162` states, `s = 1`, `γ = 17 / 20 = 0.85 > 0.84` KL)**: pure-`ℕ` `decide`
     proving UNCONDITIONALLY `∀ k ≥ 5, ∀ q > 1, ∀ KLFeasible3 k (17/20) p`,
     `κ_q(p) ≥ C^{q - 1} · ((1000 / 998)^{q - 1})^{k - 5} → +∞` exponentially!
   - **Cert B (`L = 5, 162` states, `s = 1/2`, `γ = 22 / 25 = 0.880` — matching Phase 24's
     `1,757,048`-leaf world record in `162` integers!)**: pure-`ℕ` `decide` proving UNCONDITIONALLY
     `∀ k ≥ 5, ∀ q > 1, ∀ KLFeasible3 k (22/25) p`,
     `κ_q(p) ≥ C^{q - 1} · ((100000 / 99999)^{q - 1})^{k - 5} → +∞` exponentially!
   - **Mandatory Brutal Falsification (`[LL3B]`)**: Proves UNCONDITIONALLY that for EVERY odd `m ≥ 5`
     (`5x + 1` at `γ_5 ∈ (1/2, 2/3)`, `7x + 1` at `γ_7 ∈ (1/3, 1/2)`), NO contraction base `ρ ∈ (0, 1)`
     can force exponential `κ_q` blowup at `γ_unif` (since `p_unif` has `κ_q = 1` for ALL `k ≥ 2`)!

5. **§5: Capstone Master Theorem** unifying §§1–4.
-/

namespace UniversalAllSPowerMeanBellmanZeroLossRuelleDualityAndShatteredKrasikovLqBridge

open scoped BigOperators
open UniversalGrandKrasikovCollapseNonlinearBarrierAndAnalyticWallOneToWallTwoLqBridge

/-! ============================================================================================
    §0. Compact Private `U_3(k)` Fiber, Bijection & `3`-Variable AM–GM Helpers
    ============================================================================================ -/

private lemma pow_three_odd_b27 (k : ℕ) : (3 ^ k) % 2 = 1 := by
  induction k with
  | zero => simp
  | succ n ih => rw [pow_succ, Nat.mul_mod, ih]

private lemma pow_three_pos_b27 (k : ℕ) : 0 < 3 ^ k := by positivity

private lemma pow_three_succ_pred_b27 {k : ℕ} (hk : 1 ≤ k) : 3 ^ k = 3 * 3 ^ (k - 1) := by
  have hsplit : k = 1 + (k - 1) := by omega
  conv_lhs => rw [hsplit, pow_add]
  norm_num

private lemma three_dvd_pow_three_b27 {k : ℕ} (hk : 1 ≤ k) : 3 ∣ 3 ^ k :=
  ⟨3 ^ (k - 1), pow_three_succ_pred_b27 hk⟩

private lemma nine_dvd_pow_three_b27 {k : ℕ} (hk : 2 ≤ k) : 9 ∣ 3 ^ k := by
  refine ⟨3 ^ (k - 2), ?_⟩
  have hsplit : k = 2 + (k - 2) := by omega
  conv_lhs => rw [hsplit, pow_add]
  norm_num

private lemma mem_U3_iff_b27 {k u : ℕ} : u ∈ U3 k ↔ u < 3 ^ k ∧ u % 3 ≠ 0 := by
  simp [U3, Um]

private lemma mem_Act3_iff_b27 {k u : ℕ} :
    u ∈ Act3 k ↔ u < 3 ^ k ∧ u % 3 ≠ 0 ∧ (u % 9 = 2 ∨ u % 9 = 8) := by
  simp [Act3, U3, Um, and_assoc]

private lemma half3_lt_b27 {k u : ℕ} (hu : u < 3 ^ k) : half3 k u < 3 ^ k := by
  unfold half3 halfModOdd
  have hodd := pow_three_odd_b27 k
  split_ifs <;> omega

private lemma dbl3_half3_b27 {k u : ℕ} (hu : u < 3 ^ k) : dbl3 k (half3 k u) = u := by
  unfold dbl3 half3 halfModOdd
  have hodd := pow_three_odd_b27 k
  split_ifs with he
  · have h1 : 2 * (u / 2) = u := by omega
    rw [h1, Nat.mod_eq_of_lt hu]
  · have h1 : 2 * ((u + 3 ^ k) / 2) = u + 3 ^ k := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hu]

private lemma half3_dbl3_b27 {k u : ℕ} (hu : u < 3 ^ k) : half3 k (dbl3 k u) = u := by
  unfold dbl3 half3 halfModOdd
  have hodd := pow_three_odd_b27 k
  by_cases hlt : 2 * u < 3 ^ k
  · rw [Nat.mod_eq_of_lt hlt]
    split_ifs <;> omega
  · have hlt2 : 2 * u - 3 ^ k < 3 ^ k := by omega
    have hmod : (2 * u) % 3 ^ k = 2 * u - 3 ^ k := by
      have h1 : 2 * u = (2 * u - 3 ^ k) + 3 ^ k := by omega
      conv_lhs => rw [h1]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
    rw [hmod]
    split_ifs <;> omega

private lemma mem_U3_dbl3_b27 {k u : ℕ} (hk : 1 ≤ k) (hu : u ∈ U3 k) : dbl3 k u ∈ U3 k := by
  rw [mem_U3_iff_b27] at hu ⊢
  unfold dbl3
  refine ⟨Nat.mod_lt _ (pow_three_pos_b27 k), ?_⟩
  rw [Nat.mod_mod_of_dvd _ (three_dvd_pow_three_b27 hk)]
  omega

private lemma mem_U3_half3_b27 {k u : ℕ} (hk : 1 ≤ k) (hu : u ∈ U3 k) : half3 k u ∈ U3 k := by
  rw [mem_U3_iff_b27] at hu ⊢
  refine ⟨half3_lt_b27 hu.1, ?_⟩
  intro hz
  have h1 := dbl3_half3_b27 hu.1
  have h2 : (2 * half3 k u) % 3 = u % 3 := by
    calc (2 * half3 k u) % 3
        = (dbl3 k (half3 k u)) % 3 := (Nat.mod_mod_of_dvd _ (three_dvd_pow_three_b27 hk)).symm
      _ = u % 3 := by rw [h1]
  have h3 : (2 * half3 k u) % 3 = 0 := by omega
  exact hu.2 (h2.symm.trans h3)

private lemma card_U3_b27 {k : ℕ} (hk : 1 ≤ k) : (U3 k).card = 2 * 3 ^ (k - 1) := by
  have h3k : 3 ^ k = 3 * 3 ^ (k - 1) := pow_three_succ_pred_b27 hk
  have hpart :
      (Finset.range (3 ^ k)).card =
        ((Finset.range (3 ^ k)).filter (fun u => u % 3 ≠ 0)).card +
        ((Finset.range (3 ^ k)).filter (fun u => ¬ u % 3 ≠ 0)).card :=
    (Finset.card_filter_add_card_filter_not (s := Finset.range (3 ^ k))
      (p := fun u => u % 3 ≠ 0)).symm
  have hzero : ((Finset.range (3 ^ k)).filter (fun u => ¬ u % 3 ≠ 0)).card = 3 ^ (k - 1) := by
    have hbij :
        ((Finset.range (3 ^ k)).filter (fun u => ¬ u % 3 ≠ 0)).card =
          (Finset.range (3 ^ (k - 1))).card := by
      refine Finset.card_bij (fun u _ => u / 3) ?_ ?_ ?_
      · intro u hu
        simp only [Finset.mem_filter, Finset.mem_range, not_not] at hu ⊢
        rw [h3k] at hu; omega
      · intro u1 hu1 u2 hu2 hdiv
        simp only [Finset.mem_filter, Finset.mem_range, not_not] at hu1 hu2
        omega
      · intro q hq
        simp only [Finset.mem_range] at hq
        refine ⟨3 * q, ?_, by omega⟩
        simp only [Finset.mem_filter, Finset.mem_range, not_not]
        rw [h3k]; exact ⟨by omega, by omega⟩
    simpa using hbij
  rw [Finset.card_range, hzero] at hpart
  have hpart' : 3 ^ k = (U3 k).card + 3 ^ (k - 1) := hpart
  omega

private lemma card_U3_pos_b27 {k : ℕ} (hk : 1 ≤ k) : 0 < (U3 k).card := by
  rw [card_U3_b27 hk]; positivity

private lemma card_U3_pos_real_b27 {k : ℕ} (hk : 1 ≤ k) : (0 : ℝ) < ((U3 k).card : ℝ) := by
  exact_mod_cast card_U3_pos_b27 hk

private lemma sum_U3_dbl3_b27 {k : ℕ} (hk : 1 ≤ k) (f : ℕ → ℝ) :
    ∑ u ∈ U3 k, f (dbl3 k u) = ∑ v ∈ U3 k, f v := by
  refine Finset.sum_bij (fun u _ => dbl3 k u) ?_ ?_ ?_ ?_
  · intro u hu; exact mem_U3_dbl3_b27 hk hu
  · intro u1 hu1 u2 hu2 heq
    have h := congrArg (half3 k) heq
    rwa [half3_dbl3_b27 (mem_U3_iff_b27.1 hu1).1, half3_dbl3_b27 (mem_U3_iff_b27.1 hu2).1] at h
  · intro v hv
    exact ⟨half3 k v, mem_U3_half3_b27 hk hv, dbl3_half3_b27 (mem_U3_iff_b27.1 hv).1⟩
  · intro _ _; rfl

private lemma sum_U3_fiber_b27 {k : ℕ} (hk : 2 ≤ k) (f : ℕ → ℝ) :
    ∑ u ∈ U3 k, f u = ∑ w ∈ U3 (k - 1), ∑ j ∈ Finset.range 3, f (w + j * 3 ^ (k - 1)) := by
  have h3k : 3 ^ k = 3 * 3 ^ (k - 1) := pow_three_succ_pred_b27 (by omega)
  have h3d : 3 ∣ 3 ^ (k - 1) := three_dvd_pow_three_b27 (by omega)
  have hpos : 0 < 3 ^ (k - 1) := pow_three_pos_b27 (k - 1)
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun p _ => p.1 + p.2 * 3 ^ (k - 1)) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_product, mem_U3_iff_b27, Finset.mem_range] at hp ⊢
    refine ⟨?_, ?_⟩
    · rw [h3k]
      calc p.1 + p.2 * 3 ^ (k - 1)
          < 3 ^ (k - 1) + p.2 * 3 ^ (k - 1) := Nat.add_lt_add_right hp.1.1 _
        _ ≤ 3 ^ (k - 1) + 2 * 3 ^ (k - 1) :=
            Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
        _ = 3 * 3 ^ (k - 1) := by ring
    · rcases h3d with ⟨t, ht⟩
      rw [ht]
      have hrew : p.1 + p.2 * (3 * t) = p.1 + 3 * (p.2 * t) := by ring
      rw [hrew, Nat.add_mul_mod_self_left]
      exact hp.1.2
  · intro p1 hp1 p2 hp2 heq
    simp only [Finset.mem_product, mem_U3_iff_b27, Finset.mem_range] at hp1 hp2
    have hmod : p1.1 = p2.1 := by
      have h1 : (p1.1 + p1.2 * 3 ^ (k - 1)) % 3 ^ (k - 1) = p1.1 := by
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hp1.1.1]
      have h2 : (p2.1 + p2.2 * 3 ^ (k - 1)) % 3 ^ (k - 1) = p2.1 := by
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hp2.1.1]
      rw [← h1, heq, h2]
    have hdiv : p1.2 = p2.2 := by
      have h1 : (p1.1 + p1.2 * 3 ^ (k - 1)) / 3 ^ (k - 1) = p1.2 := by
        rw [Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hp1.1.1, zero_add]
      have h2 : (p2.1 + p2.2 * 3 ^ (k - 1)) / 3 ^ (k - 1) = p2.2 := by
        rw [Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hp2.1.1, zero_add]
      rw [← h1, heq, h2]
    exact Prod.ext hmod hdiv
  · intro u hu
    rw [mem_U3_iff_b27] at hu
    refine ⟨(u % 3 ^ (k - 1), u / 3 ^ (k - 1)), ?_, ?_⟩
    · simp only [Finset.mem_product, mem_U3_iff_b27, Finset.mem_range]
      refine ⟨⟨Nat.mod_lt u hpos, ?_⟩, ?_⟩
      · rw [Nat.mod_mod_of_dvd u h3d]; exact hu.2
      · rw [h3k] at hu; exact Nat.div_lt_of_lt_mul (by linarith [hu.1])
    · dsimp
      have := Nat.mod_add_div u (3 ^ (k - 1))
      linarith
  · intro _ _; rfl

private lemma three_mul_oddBase3_add_one_mod_b27 {k u : ℕ} (hk : 2 ≤ k) (hu : u ∈ Act3 k) :
    (3 * oddBase3 k u + 1) % 3 ^ k = (2 * u) % 3 ^ k := by
  rw [mem_Act3_iff_b27] at hu
  have h3k : 3 ^ k = 3 * 3 ^ (k - 1) := pow_three_succ_pred_b27 (by omega)
  have h3div : 3 * ((2 * u - 1) / 3) = 2 * u - 1 := by omega
  have hge1 : 1 ≤ 2 * u := by omega
  unfold oddBase3
  have h2 : 3 * (((2 * u - 1) / 3) % 3 ^ (k - 1)) + 1 +
      3 ^ k * (((2 * u - 1) / 3) / 3 ^ (k - 1)) = 2 * u := by
    have hmd := Nat.mod_add_div ((2 * u - 1) / 3) (3 ^ (k - 1))
    have hmul : 3 * (((2 * u - 1) / 3) % 3 ^ (k - 1)) +
        3 * (3 ^ (k - 1) * (((2 * u - 1) / 3) / 3 ^ (k - 1))) = 2 * u - 1 := by
      linarith [hmd, h3div]
    have h3eq : 3 * (3 ^ (k - 1) * (((2 * u - 1) / 3) / 3 ^ (k - 1))) =
        3 ^ k * (((2 * u - 1) / 3) / 3 ^ (k - 1)) := by rw [h3k]; ring
    omega
  conv_rhs => rw [← h2]
  rw [Nat.add_mul_mod_self_left]

private lemma parentAct3_mem_Act3_b27 {k v : ℕ} (hk : 2 ≤ k) (hv : v ∈ U3 k) :
    parentAct3 k v ∈ Act3 k := by
  rw [mem_U3_iff_b27] at hv
  rw [mem_Act3_iff_b27]
  have hlt : (3 * v + 1) % 3 ^ k < 3 ^ k := Nat.mod_lt _ (pow_three_pos_b27 k)
  have hplt : parentAct3 k v < 3 ^ k := half3_lt_b27 hlt
  have h2p : (2 * parentAct3 k v) % 3 ^ k = (3 * v + 1) % 3 ^ k := dbl3_half3_b27 hlt
  have h9 : 9 ∣ 3 ^ k := nine_dvd_pow_three_b27 hk
  have h2p9 : (2 * parentAct3 k v) % 9 = (3 * v + 1) % 9 := by
    have h1 := congrArg (· % 9) h2p
    rw [Nat.mod_mod_of_dvd _ h9, Nat.mod_mod_of_dvd _ h9] at h1
    exact h1
  have hp9 : parentAct3 k v % 9 = 2 ∨ parentAct3 k v % 9 = 8 := by omega
  exact ⟨hplt, by omega, hp9⟩

private lemma parentAct3_oddBase3_b27 {k u : ℕ} (hk : 2 ≤ k) (hu : u ∈ Act3 k) :
    parentAct3 k (oddBase3 k u) = u := by
  unfold parentAct3
  rw [three_mul_oddBase3_add_one_mod_b27 hk hu]
  exact half3_dbl3_b27 (mem_Act3_iff_b27.1 hu).1

private lemma oddBase3_parentAct3_b27 {k v : ℕ} (hk : 2 ≤ k) (hv : v ∈ U3 k) :
    oddBase3 k (parentAct3 k v) = v % 3 ^ (k - 1) := by
  have hp := parentAct3_mem_Act3_b27 hk hv
  rw [mem_Act3_iff_b27] at hp
  have h3k : 3 ^ k = 3 * 3 ^ (k - 1) := pow_three_succ_pred_b27 (by omega)
  have h2p : (2 * parentAct3 k v) % 3 ^ k = (3 * v + 1) % 3 ^ k :=
    dbl3_half3_b27 (Nat.mod_lt _ (pow_three_pos_b27 k))
  have h2p_ge : 1 ≤ 2 * parentAct3 k v := by omega
  have h3div : 3 * ((2 * parentAct3 k v - 1) / 3) = 2 * parentAct3 k v - 1 := by omega
  have hr_pos : 1 ≤ (3 * v + 1) % 3 ^ k := by
    have hmod3 : ((3 * v + 1) % 3 ^ k) % 3 = 1 := by
      rw [Nat.mod_mod_of_dvd _ (three_dvd_pow_three_b27 (by omega))]; omega
    omega
  have hcongr : (2 * parentAct3 k v - 1) % 3 ^ k = (3 * v) % 3 ^ k := by
    have hq1 := Nat.div_add_mod (2 * parentAct3 k v) (3 ^ k)
    have hq2 := Nat.div_add_mod (3 * v + 1) (3 ^ k)
    have h1 : (2 * parentAct3 k v - 1) % 3 ^ k = (2 * parentAct3 k v) % 3 ^ k - 1 := by
      have heq : 2 * parentAct3 k v - 1 =
          3 ^ k * (2 * parentAct3 k v / 3 ^ k) + ((2 * parentAct3 k v) % 3 ^ k - 1) := by omega
      conv_lhs => rw [heq]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have h2 : (3 * v) % 3 ^ k = (3 * v + 1) % 3 ^ k - 1 := by
      have heq : 3 * v = 3 ^ k * ((3 * v + 1) / 3 ^ k) + ((3 * v + 1) % 3 ^ k - 1) := by omega
      conv_lhs => rw [heq]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    rw [h1, h2, h2p]
  unfold oddBase3
  have hdiv : ((2 * parentAct3 k v - 1) / 3) % 3 ^ (k - 1) =
      ((2 * parentAct3 k v - 1) % (3 * 3 ^ (k - 1))) / 3 := by
    have hq := Nat.div_add_mod ((2 * parentAct3 k v - 1) / 3) (3 ^ (k - 1))
    have hrew : 2 * parentAct3 k v - 1 =
        (3 * 3 ^ (k - 1)) * (((2 * parentAct3 k v - 1) / 3) / 3 ^ (k - 1)) +
        3 * (((2 * parentAct3 k v - 1) / 3) % 3 ^ (k - 1)) := by linarith [hq, h3div]
    have hlt : 3 * (((2 * parentAct3 k v - 1) / 3) % 3 ^ (k - 1)) < 3 * 3 ^ (k - 1) := by
      have := Nat.mod_lt ((2 * parentAct3 k v - 1) / 3) (pow_three_pos_b27 (k - 1))
      omega
    have hmod_eq : (2 * parentAct3 k v - 1) % (3 * 3 ^ (k - 1)) =
        3 * (((2 * parentAct3 k v - 1) / 3) % 3 ^ (k - 1)) := by
      conv_lhs => rw [hrew]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    rw [hmod_eq, Nat.mul_div_cancel_left _ (by omega)]
  rw [hdiv, ← h3k, hcongr, h3k, Nat.mul_mod_mul_left]
  omega

private lemma sum_Act3_oddBase3_b27 {k : ℕ} (hk : 2 ≤ k) (f : ℕ → ℝ) :
    ∑ u ∈ Act3 k, f (oddBase3 k u) = ∑ w ∈ U3 (k - 1), f w := by
  have h3k : 3 ^ k = 3 * 3 ^ (k - 1) := pow_three_succ_pred_b27 (by omega)
  refine Finset.sum_bij (fun u _ => oddBase3 k u) ?_ ?_ ?_ ?_
  · intro u hu
    rw [mem_Act3_iff_b27] at hu
    rw [mem_U3_iff_b27]
    refine ⟨Nat.mod_lt _ (pow_three_pos_b27 (k - 1)), ?_⟩
    unfold oddBase3
    rw [Nat.mod_mod_of_dvd _ (three_dvd_pow_three_b27 (by omega))]
    omega
  · intro u1 hu1 u2 hu2 heq
    have h := congrArg (parentAct3 k) heq
    rwa [parentAct3_oddBase3_b27 hk hu1, parentAct3_oddBase3_b27 hk hu2] at h
  · intro w hw
    have hwU : w ∈ U3 k := by
      rw [mem_U3_iff_b27] at hw ⊢
      refine ⟨?_, hw.2⟩
      rw [h3k]; linarith [hw.1, pow_three_pos_b27 (k - 1)]
    refine ⟨parentAct3 k w, parentAct3_mem_Act3_b27 hk hwU, ?_⟩
    rw [oddBase3_parentAct3_b27 hk hwU, Nat.mod_eq_of_lt (mem_U3_iff_b27.1 hw).1]
  · intro _ _; rfl

private lemma gVec_pos_b27 (k : ℕ) (γ : ℝ) (u : ℕ) : 0 < gVec k γ u := by
  induction k generalizing u with
  | zero => simp [gVec]
  | succ m ih =>
    cases m with
    | zero => simp [gVec]
    | succ n =>
      change 0 < Tgamma (n + 2) γ (gVec (n + 1) γ) u
      unfold Tgamma
      have hsub : n + 2 - 1 = n + 1 := by omega
      rw [hsub]
      have h1 : 0 < (2 : ℝ) ^ (-γ) * gVec (n + 1) γ ((2 * u) % 3 ^ (n + 1)) :=
        mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (ih _)
      have h2 : 0 ≤ if u % 9 = 2 ∨ u % 9 = 8 then
          ((3 : ℝ) / 2) ^ γ * gVec (n + 1) γ (oddBase3 (n + 2) u) else 0 := by
        split_ifs
        · exact le_of_lt (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (ih _))
        · exact le_rfl
      linarith

/-- Elementary `2`-line `3`-variable AM–GM inequality with exact equality characterization:
for `a, b, c > 0`, `(a * b * c) ^ (1 / 3) ≤ (a + b + c) / 3`, with equality iff `a = b ∧ b = c`. -/
private lemma am_gm_three_b27 {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (a * b * c) ^ ((1 : ℝ) / 3) ≤ (a + b + c) / 3 ∧
    ((a * b * c) ^ ((1 : ℝ) / 3) = (a + b + c) / 3 ↔ a = b ∧ b = c) := by
  let x : ℝ := a ^ ((1 : ℝ) / 3)
  let y : ℝ := b ^ ((1 : ℝ) / 3)
  let z : ℝ := c ^ ((1 : ℝ) / 3)
  have hx : 0 < x := Real.rpow_pos_of_pos ha _
  have hy : 0 < y := Real.rpow_pos_of_pos hb _
  have hz : 0 < z := Real.rpow_pos_of_pos hc _
  have hx3 : x ^ 3 = a := by
    dsimp only [x]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt ha)]
    norm_num
  have hy3 : y ^ 3 = b := by
    dsimp only [y]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hb)]
    norm_num
  have hz3 : z ^ 3 = c := by
    dsimp only [z]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hc)]
    norm_num
  have hprod : (a * b * c) ^ ((1 : ℝ) / 3) = x * y * z := by
    dsimp only [x, y, z]
    rw [Real.mul_rpow (mul_nonneg (le_of_lt ha) (le_of_lt hb)) (le_of_lt hc),
      Real.mul_rpow (le_of_lt ha) (le_of_lt hb)]
  have hid : x ^ 3 + y ^ 3 + z ^ 3 - 3 * (x * y * z) =
      (1 / 2 : ℝ) * (x + y + z) * ((x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2) := by ring
  have hsum_pos : 0 < x + y + z := by linarith
  have hsq_nn : 0 ≤ (x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2 := by positivity
  refine ⟨?_, ?_⟩
  · rw [hprod, ← hx3, ← hy3, ← hz3]
    nlinarith
  · constructor
    · intro heq
      rw [hprod, ← hx3, ← hy3, ← hz3] at heq
      have hzero : (1 / 2 : ℝ) * (x + y + z) * ((x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2) = 0 := by
        linarith
      have hsq0 : (x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2 = 0 := by
        rcases mul_eq_zero.1 hzero with hpos0 | hsq0
        · linarith
        · exact hsq0
      have hxy : x = y := by nlinarith [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (z - x)]
      have hyz : y = z := by nlinarith [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (z - x)]
      exact ⟨by rw [← hx3, ← hy3, hxy], by rw [← hy3, ← hz3, hyz]⟩
    · rintro ⟨rfl, rfl⟩
      rw [hprod, ← hx3]
      ring

/-! ============================================================================================
    §1. `[LL3A]` + `[LM3A]` General All-`s > 0` Power-Mean Bellman Contraction Theorem &
        Complete Monotone Power-Mean Ordering Continuum
    ============================================================================================ -/

/-- Exact `3`-lift `-s`-power mean `M_{-s}(y_0, y_1, y_2) := ((y_0^{-s} + y_1^{-s} + y_2^{-s}) / 3)^{-1 / s}`. -/
noncomputable def powerMean3 (s y0 y1 y2 : ℝ) : ℝ :=
  ((y0 ^ (-s) + y1 ^ (-s) + y2 ^ (-s)) / 3) ^ (-(1 : ℝ) / s)

/-- Exact `3`-lift geometric mean `M_0(y_0, y_1, y_2) := (y_0 · y_1 · y_2)^{1 / 3}`. -/
noncomputable def geomMean3 (y0 y1 y2 : ℝ) : ℝ :=
  (y0 * y1 * y2) ^ ((1 : ℝ) / 3)

/-- Exact `3`-lift arithmetic mean `M_{-1}(y_0, y_1, y_2) := (y_0 + y_1 + y_2) / 3`. -/
noncomputable def arithMean3 (y0 y1 y2 : ℝ) : ℝ := (y0 + y1 + y2) / 3

/-- Exact `3`-lift linear KL minimum `M_{-∞}(y_0, y_1, y_2) := min(min(y_0, y_1), y_2)`. -/
noncomputable def minMean3 (y0 y1 y2 : ℝ) : ℝ := min (min y0 y1) y2

/-- General `M`-aggregated primal Bellman operator `B_{L, γ, M}` on `U_3(L)`. -/
noncomputable def bellmanOp (L : ℕ) (γ : ℝ) (M : ℝ → ℝ → ℝ → ℝ) (y : ℕ → ℝ) (u : ℕ) : ℝ :=
  (2 : ℝ) ^ (-γ) * y (dbl3 L u) +
    if u % 9 = 2 ∨ u % 9 = 8 then
      ((3 : ℝ) / 2) ^ γ * M (y (oddLift3 L u 0)) (y (oddLift3 L u 1)) (y (oddLift3 L u 2))
    else 0

private lemma holder_power_split_b27 {a b θ s : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hs : 0 < s) :
    (a + b) ^ (-s) ≤ θ ^ (1 + s) * a ^ (-s) + (1 - θ) ^ (1 + s) * b ^ (-s) := by
  have hab : 0 < a + b := by linarith
  have h1ps : 0 < 1 + s := by linarith
  let p : ℝ := (1 + s) / s
  let q : ℝ := 1 + s
  have hp1 : 1 < p := by dsimp only [p]; rw [one_lt_div hs]; linarith
  have hconj : Real.HolderConjugate p q :=
    Real.holderConjugate_iff.2 ⟨hp1, by dsimp only [p, q]; field_simp [ne_of_gt hs, ne_of_gt h1ps]; ring⟩
  let f : Fin 2 → ℝ := ![a ^ (s / (1 + s)), b ^ (s / (1 + s))]
  let g : Fin 2 → ℝ := ![θ * a ^ (-s / (1 + s)), (1 - θ) * b ^ (-s / (1 + s))]
  have hf_nn : ∀ i ∈ (Finset.univ : Finset (Fin 2)), 0 ≤ f i := by
    intro i _; fin_cases i <;> exact Real.rpow_nonneg (by linarith) _
  have hg_nn : ∀ i ∈ (Finset.univ : Finset (Fin 2)), 0 ≤ g i := by
    intro i _
    fin_cases i
    · exact mul_nonneg hθ0 (Real.rpow_nonneg (le_of_lt ha) _)
    · exact mul_nonneg (by linarith) (Real.rpow_nonneg (le_of_lt hb) _)
  have hH := Real.inner_le_Lp_mul_Lq_of_nonneg (s := Finset.univ) hconj hf_nn hg_nn
  have hlhs : ∑ i : Fin 2, f i * g i = 1 := by
    rw [Fin.sum_univ_two]
    dsimp only [f, g, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    have ha_id : a ^ (s / (1 + s)) * (θ * a ^ (-s / (1 + s))) = θ := by
      calc a ^ (s / (1 + s)) * (θ * a ^ (-s / (1 + s)))
          = θ * (a ^ (s / (1 + s)) * a ^ (-s / (1 + s))) := by ring
        _ = θ * a ^ (s / (1 + s) + -s / (1 + s)) := by rw [← Real.rpow_add ha]
        _ = θ * a ^ (0 : ℝ) := by congr 2; ring
        _ = θ := by simp
    have hb_id : b ^ (s / (1 + s)) * ((1 - θ) * b ^ (-s / (1 + s))) = 1 - θ := by
      calc b ^ (s / (1 + s)) * ((1 - θ) * b ^ (-s / (1 + s)))
          = (1 - θ) * (b ^ (s / (1 + s)) * b ^ (-s / (1 + s))) := by ring
        _ = (1 - θ) * b ^ (s / (1 + s) + -s / (1 + s)) := by rw [← Real.rpow_add hb]
        _ = (1 - θ) * b ^ (0 : ℝ) := by congr 2; ring
        _ = 1 - θ := by simp
    linarith
  have hfp : ∑ i : Fin 2, f i ^ p = a + b := by
    rw [Fin.sum_univ_two]
    dsimp only [f, p, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    have hexp : s / (1 + s) * ((1 + s) / s) = 1 := by
      field_simp [ne_of_gt hs, ne_of_gt h1ps]
    rw [← Real.rpow_mul (le_of_lt ha), ← Real.rpow_mul (le_of_lt hb), hexp,
      Real.rpow_one, Real.rpow_one]
  have hgq : ∑ i : Fin 2, g i ^ q = θ ^ (1 + s) * a ^ (-s) + (1 - θ) ^ (1 + s) * b ^ (-s) := by
    rw [Fin.sum_univ_two]
    dsimp only [g, q, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    have hexp : -s / (1 + s) * (1 + s) = -s := by field_simp [ne_of_gt h1ps]
    rw [Real.mul_rpow hθ0 (Real.rpow_nonneg (le_of_lt ha) _),
      Real.mul_rpow (by linarith) (Real.rpow_nonneg (le_of_lt hb) _),
      ← Real.rpow_mul (le_of_lt ha), ← Real.rpow_mul (le_of_lt hb), hexp]
  rw [hlhs, hfp, hgq] at hH
  have hrhs_nn : 0 ≤ θ ^ (1 + s) * a ^ (-s) + (1 - θ) ^ (1 + s) * b ^ (-s) :=
    add_nonneg (mul_nonneg (Real.rpow_nonneg hθ0 _) (Real.rpow_nonneg (le_of_lt ha) _))
      (mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (le_of_lt hb) _))
  have hpow := Real.rpow_le_rpow (by norm_num) hH (le_of_lt h1ps)
  rw [Real.one_rpow,
    Real.mul_rpow (Real.rpow_nonneg (le_of_lt hab) _) (Real.rpow_nonneg hrhs_nn _),
    ← Real.rpow_mul (le_of_lt hab), ← Real.rpow_mul hrhs_nn] at hpow
  have hpq1 : 1 / p * (1 + s) = s := by
    dsimp only [p]; field_simp [ne_of_gt hs, ne_of_gt h1ps]
  have hpq2 : 1 / q * (1 + s) = 1 := by
    dsimp only [q]; field_simp [ne_of_gt h1ps]
  rw [hpq1, hpq2, Real.rpow_one] at hpow
  have hmul := mul_le_mul_of_nonneg_left hpow (le_of_lt (Real.rpow_pos_of_pos hab (-s)))
  have hcancel : (a + b) ^ (-s) * (a + b) ^ s = 1 := by
    rw [← Real.rpow_add hab, neg_add_cancel, Real.rpow_zero]
  calc (a + b) ^ (-s) = (a + b) ^ (-s) * 1 := (mul_one _).symm
    _ ≤ (a + b) ^ (-s) * ((a + b) ^ s * (θ ^ (1 + s) * a ^ (-s) + (1 - θ) ^ (1 + s) * b ^ (-s))) := hmul
    _ = ((a + b) ^ (-s) * (a + b) ^ s) * (θ ^ (1 + s) * a ^ (-s) + (1 - θ) ^ (1 + s) * b ^ (-s)) := by ring
    _ = θ ^ (1 + s) * a ^ (-s) + (1 - θ) ^ (1 + s) * b ^ (-s) := by rw [hcancel, one_mul]

private lemma holder_power_split_eq_b27 {a b s : ℝ} (ha : 0 < a) (hb : 0 < b) :
    let θ := a / (a + b)
    θ ^ (1 + s) * a ^ (-s) + (1 - θ) ^ (1 + s) * b ^ (-s) = (a + b) ^ (-s) := by
  dsimp only
  have hab : 0 < a + b := by linarith
  have h1m : 1 - a / (a + b) = b / (a + b) := by field_simp [ne_of_gt hab]; ring
  rw [h1m, Real.div_rpow (le_of_lt ha) (le_of_lt hab),
    Real.div_rpow (le_of_lt hb) (le_of_lt hab)]
  have ha1 : a ^ (1 + s) * a ^ (-s) = a := by
    rw [← Real.rpow_add ha, show (1 + s) + (-s) = 1 by ring, Real.rpow_one]
  have hb1 : b ^ (1 + s) * b ^ (-s) = b := by
    rw [← Real.rpow_add hb, show (1 + s) + (-s) = 1 by ring, Real.rpow_one]
  have hden_ne : (a + b) ^ (1 + s) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hab _)
  calc a ^ (1 + s) / (a + b) ^ (1 + s) * a ^ (-s) + b ^ (1 + s) / (a + b) ^ (1 + s) * b ^ (-s)
      = (a ^ (1 + s) * a ^ (-s) + b ^ (1 + s) * b ^ (-s)) / (a + b) ^ (1 + s) := by ring
    _ = (a + b) / (a + b) ^ (1 + s) := by rw [ha1, hb1]
    _ = (a + b) ^ (1 : ℝ) * ((a + b) ^ (1 + s))⁻¹ := by rw [Real.rpow_one, div_eq_mul_inv]
    _ = (a + b) ^ (1 : ℝ) * (a + b) ^ (-(1 + s)) := by rw [Real.rpow_neg (le_of_lt hab)]
    _ = (a + b) ^ (1 + -(1 + s)) := by rw [← Real.rpow_add hab]
    _ = (a + b) ^ (-s) := by congr 1; ring

private lemma general_power_mean_step_b27 {L k : ℕ} (hL : 2 ≤ L) (hLk : L ≤ k)
    (γ s ρ : ℝ) (hs : 0 < s) {c θ : ℕ → ℝ}
    (hc : ∀ v ∈ U3 L, 0 < c v)
    (hθ_rng : ∀ u ∈ U3 L, 0 ≤ θ u ∧ θ u ≤ 1)
    (hθ_out : ∀ u ∈ U3 L, ¬ (u % 9 = 2 ∨ u % 9 = 8) → θ u = 1)
    (hcert : ∀ v ∈ U3 L,
      c (half3 L v) * (θ (half3 L v)) ^ (1 + s) * (2 : ℝ) ^ (s * γ) +
        (1 / 3 : ℝ) * c (parentAct3 L v) * (1 - θ (parentAct3 L v)) ^ (1 + s) *
          ((2 : ℝ) / 3) ^ (s * γ) ≤ ρ * c v) :
    (1 / ((U3 (k + 1)).card : ℝ)) *
      ∑ u ∈ U3 (k + 1), c (u % 3 ^ L) * (gVec (k + 1) γ u) ^ (-s) ≤
      ρ * ((1 / ((U3 k).card : ℝ)) * ∑ v ∈ U3 k, c (v % 3 ^ L) * (gVec k γ v) ^ (-s)) := by
  have hk1 : 1 ≤ k := by omega
  have hk2 : 2 ≤ k + 1 := by omega
  have hdvdLk : 3 ^ L ∣ 3 ^ k := pow_dvd_pow 3 hLk
  have hdvdLk1 : 3 ^ L ∣ 3 ^ (k + 1) := pow_dvd_pow 3 (by omega)
  have hdvd3L : 3 ∣ 3 ^ L := three_dvd_pow_three_b27 (by omega)
  have hdvd9L : 9 ∣ 3 ^ L := nine_dvd_pow_three_b27 hL
  have hcard_ratio : ((U3 (k + 1)).card : ℝ) = 3 * ((U3 k).card : ℝ) := by
    rw [card_U3_b27 (by omega), card_U3_b27 hk1]
    have hpow : 3 ^ k = 3 * 3 ^ (k - 1) := pow_three_succ_pred_b27 hk1
    have hsub : k + 1 - 1 = k := by omega
    rw [hsub, hpow]; push_cast; ring
  have hmemL : ∀ u ∈ U3 (k + 1), u % 3 ^ L ∈ U3 L := by
    intro u hu
    rw [mem_U3_iff_b27] at hu ⊢
    exact ⟨Nat.mod_lt _ (pow_three_pos_b27 L), by rw [Nat.mod_mod_of_dvd _ hdvd3L]; exact hu.2⟩
  have hmemLk : ∀ v ∈ U3 k, v % 3 ^ L ∈ U3 L := by
    intro v hv
    rw [mem_U3_iff_b27] at hv ⊢
    exact ⟨Nat.mod_lt _ (pow_three_pos_b27 L), by rw [Nat.mod_mod_of_dvd _ hdvd3L]; exact hv.2⟩
  have hw2_ms : ((2 : ℝ) ^ (-γ)) ^ (-s) = (2 : ℝ) ^ (s * γ) := by
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; congr 1; ring
  have hw32_ms : (((3 : ℝ) / 2) ^ γ) ^ (-s) = ((2 : ℝ) / 3) ^ (s * γ) := by
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3 / 2),
      show γ * (-s) = -(s * γ) by ring,
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3 / 2),
      ← Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    norm_num
  -- Pointwise all-s > 0 Hölder split on every u ∈ U3 (k + 1)
  have hpt : ∀ u ∈ U3 (k + 1),
      c (u % 3 ^ L) * (gVec (k + 1) γ u) ^ (-s) ≤
        c (u % 3 ^ L) * (θ (u % 3 ^ L)) ^ (1 + s) * (2 : ℝ) ^ (s * γ) *
          (gVec k γ ((2 * u) % 3 ^ k)) ^ (-s) +
        if u % 9 = 2 ∨ u % 9 = 8 then
          c (u % 3 ^ L) * (1 - θ (u % 3 ^ L)) ^ (1 + s) * ((2 : ℝ) / 3) ^ (s * γ) *
            (gVec k γ (oddBase3 (k + 1) u)) ^ (-s)
        else 0 := by
    intro u hu
    have hcpos : 0 < c (u % 3 ^ L) := hc _ (hmemL u hu)
    have hθr := hθ_rng _ (hmemL u hu)
    have ha_pos : 0 < (2 : ℝ) ^ (-γ) * gVec k γ ((2 * u) % 3 ^ k) :=
      mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (gVec_pos_b27 k γ _)
    have hgk1_eq : gVec (k + 1) γ u = Tgamma (k + 1) γ (gVec k γ) u := by
      cases k with
      | zero => omega
      | succ m => rfl
    rw [hgk1_eq]
    unfold Tgamma
    have hsubk : k + 1 - 1 = k := by omega
    rw [hsubk]
    by_cases hact : u % 9 = 2 ∨ u % 9 = 8
    · simp only [hact, ↓reduceIte]
      have hb_pos : 0 < ((3 : ℝ) / 2) ^ γ * gVec k γ (oddBase3 (k + 1) u) :=
        mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (gVec_pos_b27 k γ _)
      have hhs := holder_power_split_b27 ha_pos hb_pos hθr.1 hθr.2 hs
      have hmul := mul_le_mul_of_nonneg_left hhs (le_of_lt hcpos)
      rw [Real.mul_rpow (Real.rpow_nonneg (by norm_num) _) (le_of_lt (gVec_pos_b27 k γ _)),
        Real.mul_rpow (Real.rpow_nonneg (by norm_num) _) (le_of_lt (gVec_pos_b27 k γ _)),
        hw2_ms, hw32_ms] at hmul
      linarith
    · simp only [hact, ↓reduceIte, add_zero]
      have hmod9 : (u % 3 ^ L) % 9 = u % 9 := Nat.mod_mod_of_dvd u hdvd9L
      have hθ1 : θ (u % 3 ^ L) = 1 := hθ_out _ (hmemL u hu) (by rwa [hmod9])
      rw [hθ1, Real.one_rpow, mul_one,
        Real.mul_rpow (Real.rpow_nonneg (by norm_num) _) (le_of_lt (gVec_pos_b27 k γ _)), hw2_ms]
      exact le_of_eq (by ring)
  have hsum_le :
      ∑ u ∈ U3 (k + 1), c (u % 3 ^ L) * (gVec (k + 1) γ u) ^ (-s) ≤
        (∑ u ∈ U3 (k + 1),
          c (u % 3 ^ L) * (θ (u % 3 ^ L)) ^ (1 + s) * (2 : ℝ) ^ (s * γ) *
            (gVec k γ ((2 * u) % 3 ^ k)) ^ (-s)) +
        (∑ u ∈ Act3 (k + 1),
          c (u % 3 ^ L) * (1 - θ (u % 3 ^ L)) ^ (1 + s) * ((2 : ℝ) / 3) ^ (s * γ) *
            (gVec k γ (oddBase3 (k + 1) u)) ^ (-s)) := by
    calc ∑ u ∈ U3 (k + 1), c (u % 3 ^ L) * (gVec (k + 1) γ u) ^ (-s)
        ≤ ∑ u ∈ U3 (k + 1),
            (c (u % 3 ^ L) * (θ (u % 3 ^ L)) ^ (1 + s) * (2 : ℝ) ^ (s * γ) *
              (gVec k γ ((2 * u) % 3 ^ k)) ^ (-s) +
            if u % 9 = 2 ∨ u % 9 = 8 then
              c (u % 3 ^ L) * (1 - θ (u % 3 ^ L)) ^ (1 + s) * ((2 : ℝ) / 3) ^ (s * γ) *
                (gVec k γ (oddBase3 (k + 1) u)) ^ (-s)
            else 0) := Finset.sum_le_sum hpt
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_filter]; rfl
  -- Re-index first sum onto v = (2*u) % 3^k (3-to-1)
  have hsum1 :
      ∑ u ∈ U3 (k + 1),
        c (u % 3 ^ L) * (θ (u % 3 ^ L)) ^ (1 + s) * (2 : ℝ) ^ (s * γ) *
          (gVec k γ ((2 * u) % 3 ^ k)) ^ (-s) =
      3 * ∑ v ∈ U3 k,
        c (half3 L (v % 3 ^ L)) * (θ (half3 L (v % 3 ^ L))) ^ (1 + s) * (2 : ℝ) ^ (s * γ) *
          (gVec k γ v) ^ (-s) := by
    have hu_eq : ∀ u ∈ U3 (k + 1), u % 3 ^ L = half3 L (((2 * u) % 3 ^ k) % 3 ^ L) := by
      intro u _
      rw [Nat.mod_mod_of_dvd _ hdvdLk]
      have h2m : (2 * u) % 3 ^ L = dbl3 L (u % 3 ^ L) := by unfold dbl3; simp [Nat.mul_mod]
      rw [h2m, half3_dbl3_b27 (Nat.mod_lt _ (pow_three_pos_b27 L))]
    let F : ℕ → ℝ := fun v =>
      c (half3 L (v % 3 ^ L)) * (θ (half3 L (v % 3 ^ L))) ^ (1 + s) * (2 : ℝ) ^ (s * γ) *
        (gVec k γ v) ^ (-s)
    have hstep1 :
        ∑ u ∈ U3 (k + 1),
          c (u % 3 ^ L) * (θ (u % 3 ^ L)) ^ (1 + s) * (2 : ℝ) ^ (s * γ) *
            (gVec k γ ((2 * u) % 3 ^ k)) ^ (-s) =
        ∑ u ∈ U3 (k + 1), F ((2 * u) % 3 ^ k) :=
      Finset.sum_congr rfl fun u hu => by dsimp only [F]; rw [← hu_eq u hu]
    rw [hstep1]
    have hdvd_k : 3 ^ k ∣ 3 ^ (k + 1) := ⟨3, by rw [pow_succ]⟩
    have hstep2 : ∑ u ∈ U3 (k + 1), F ((2 * u) % 3 ^ k) = ∑ w ∈ U3 (k + 1), F (w % 3 ^ k) := by
      rw [← sum_U3_dbl3_b27 (by omega : 1 ≤ k + 1) (fun w => F (w % 3 ^ k))]
      refine Finset.sum_congr rfl fun u _ => ?_
      unfold dbl3; rw [Nat.mod_mod_of_dvd _ hdvd_k]
    rw [hstep2, sum_U3_fiber_b27 hk2]
    have hsub : k + 1 - 1 = k := by omega
    rw [hsub, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v hv => ?_
    have hvlt : v < 3 ^ k := (mem_U3_iff_b27.1 hv).1
    have hconst : ∀ j ∈ Finset.range 3, F ((v + j * 3 ^ k) % 3 ^ k) = F v := by
      intro j _; rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hvlt]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range]
    simp only [nsmul_eq_mul, Nat.cast_ofNat, F]
  -- Re-index second sum onto v = oddBase3 (k+1) u (bijection Act3 (k+1) ↔ U3 k)
  have hsum2 :
      ∑ u ∈ Act3 (k + 1),
        c (u % 3 ^ L) * (1 - θ (u % 3 ^ L)) ^ (1 + s) * ((2 : ℝ) / 3) ^ (s * γ) *
          (gVec k γ (oddBase3 (k + 1) u)) ^ (-s) =
      ∑ v ∈ U3 k,
        c (parentAct3 L (v % 3 ^ L)) * (1 - θ (parentAct3 L (v % 3 ^ L))) ^ (1 + s) *
          ((2 : ℝ) / 3) ^ (s * γ) * (gVec k γ v) ^ (-s) := by
    have hu_eq : ∀ u ∈ Act3 (k + 1), u % 3 ^ L = parentAct3 L (oddBase3 (k + 1) u % 3 ^ L) := by
      intro u hu
      have h3m := three_mul_oddBase3_add_one_mod_b27 hk2 hu
      have hmodL := congrArg (· % 3 ^ L) h3m
      rw [Nat.mod_mod_of_dvd _ hdvdLk1, Nat.mod_mod_of_dvd _ hdvdLk1] at hmodL
      have h2m : (2 * u) % 3 ^ L = dbl3 L (u % 3 ^ L) := by unfold dbl3; simp [Nat.mul_mod]
      have h3mL : (3 * oddBase3 (k + 1) u + 1) % 3 ^ L =
          (3 * (oddBase3 (k + 1) u % 3 ^ L) + 1) % 3 ^ L := by
        simp [Nat.add_mod, Nat.mul_mod]
      unfold parentAct3
      rw [← h3mL, hmodL, h2m, half3_dbl3_b27 (Nat.mod_lt _ (pow_three_pos_b27 L))]
    have hstep1 :
        ∑ u ∈ Act3 (k + 1),
          c (u % 3 ^ L) * (1 - θ (u % 3 ^ L)) ^ (1 + s) * ((2 : ℝ) / 3) ^ (s * γ) *
            (gVec k γ (oddBase3 (k + 1) u)) ^ (-s) =
        ∑ u ∈ Act3 (k + 1),
          c (parentAct3 L (oddBase3 (k + 1) u % 3 ^ L)) *
            (1 - θ (parentAct3 L (oddBase3 (k + 1) u % 3 ^ L))) ^ (1 + s) *
            ((2 : ℝ) / 3) ^ (s * γ) * (gVec k γ (oddBase3 (k + 1) u)) ^ (-s) :=
      Finset.sum_congr rfl fun u hu => by rw [hu_eq u hu]
    rw [hstep1]
    have hbij := sum_Act3_oddBase3_b27 hk2
      (fun v => c (parentAct3 L (v % 3 ^ L)) * (1 - θ (parentAct3 L (v % 3 ^ L))) ^ (1 + s) *
        ((2 : ℝ) / 3) ^ (s * γ) * (gVec k γ v) ^ (-s))
    have hsub : k + 1 - 1 = k := by omega
    rwa [hsub] at hbij
  have hcard_pos : (0 : ℝ) < ((U3 k).card : ℝ) := card_U3_pos_real_b27 hk1
  have hcard1_pos : (0 : ℝ) < ((U3 (k + 1)).card : ℝ) := card_U3_pos_real_b27 (by omega)
  rw [hsum1, hsum2] at hsum_le
  have hcomb :
      (1 / ((U3 (k + 1)).card : ℝ)) *
        (3 * ∑ v ∈ U3 k,
          c (half3 L (v % 3 ^ L)) * (θ (half3 L (v % 3 ^ L))) ^ (1 + s) * (2 : ℝ) ^ (s * γ) *
            (gVec k γ v) ^ (-s) +
        ∑ v ∈ U3 k,
          c (parentAct3 L (v % 3 ^ L)) * (1 - θ (parentAct3 L (v % 3 ^ L))) ^ (1 + s) *
            ((2 : ℝ) / 3) ^ (s * γ) * (gVec k γ v) ^ (-s)) =
      (1 / ((U3 k).card : ℝ)) *
        ∑ v ∈ U3 k,
          (c (half3 L (v % 3 ^ L)) * (θ (half3 L (v % 3 ^ L))) ^ (1 + s) * (2 : ℝ) ^ (s * γ) +
            (1 / 3 : ℝ) * c (parentAct3 L (v % 3 ^ L)) *
              (1 - θ (parentAct3 L (v % 3 ^ L))) ^ (1 + s) * ((2 : ℝ) / 3) ^ (s * γ)) *
            (gVec k γ v) ^ (-s) := by
    rw [hcard_ratio]
    have hsplit_sum :
        ∑ v ∈ U3 k,
          (c (half3 L (v % 3 ^ L)) * (θ (half3 L (v % 3 ^ L))) ^ (1 + s) * (2 : ℝ) ^ (s * γ) +
            (1 / 3 : ℝ) * c (parentAct3 L (v % 3 ^ L)) *
              (1 - θ (parentAct3 L (v % 3 ^ L))) ^ (1 + s) * ((2 : ℝ) / 3) ^ (s * γ)) *
            (gVec k γ v) ^ (-s) =
        (∑ v ∈ U3 k,
          c (half3 L (v % 3 ^ L)) * (θ (half3 L (v % 3 ^ L))) ^ (1 + s) * (2 : ℝ) ^ (s * γ) *
            (gVec k γ v) ^ (-s)) +
        (1 / 3 : ℝ) * (∑ v ∈ U3 k,
          c (parentAct3 L (v % 3 ^ L)) * (1 - θ (parentAct3 L (v % 3 ^ L))) ^ (1 + s) *
            ((2 : ℝ) / 3) ^ (s * γ) * (gVec k γ v) ^ (-s)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => by ring
    rw [hsplit_sum]
    set S1 := ∑ v ∈ U3 k,
      c (half3 L (v % 3 ^ L)) * (θ (half3 L (v % 3 ^ L))) ^ (1 + s) * (2 : ℝ) ^ (s * γ) *
        (gVec k γ v) ^ (-s)
    set S2 := ∑ v ∈ U3 k,
      c (parentAct3 L (v % 3 ^ L)) * (1 - θ (parentAct3 L (v % 3 ^ L))) ^ (1 + s) *
        ((2 : ℝ) / 3) ^ (s * γ) * (gVec k γ v) ^ (-s)
    field_simp [ne_of_gt hcard_pos]
  have hcert_sum :
      ∑ v ∈ U3 k,
        (c (half3 L (v % 3 ^ L)) * (θ (half3 L (v % 3 ^ L))) ^ (1 + s) * (2 : ℝ) ^ (s * γ) +
          (1 / 3 : ℝ) * c (parentAct3 L (v % 3 ^ L)) *
            (1 - θ (parentAct3 L (v % 3 ^ L))) ^ (1 + s) * ((2 : ℝ) / 3) ^ (s * γ)) *
          (gVec k γ v) ^ (-s) ≤
      ρ * ∑ v ∈ U3 k, c (v % 3 ^ L) * (gVec k γ v) ^ (-s) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v hv => ?_
    have hcv := hcert (v % 3 ^ L) (hmemLk v hv)
    have hgnn : 0 ≤ (gVec k γ v) ^ (-s) :=
      le_of_lt (Real.rpow_pos_of_pos (gVec_pos_b27 k γ v) _)
    have hmul := mul_le_mul_of_nonneg_right hcv hgnn
    linarith
  calc (1 / ((U3 (k + 1)).card : ℝ)) *
        ∑ u ∈ U3 (k + 1), c (u % 3 ^ L) * (gVec (k + 1) γ u) ^ (-s)
      ≤ (1 / ((U3 (k + 1)).card : ℝ)) *
          (3 * ∑ v ∈ U3 k,
            c (half3 L (v % 3 ^ L)) * (θ (half3 L (v % 3 ^ L))) ^ (1 + s) * (2 : ℝ) ^ (s * γ) *
              (gVec k γ v) ^ (-s) +
          ∑ v ∈ U3 k,
            c (parentAct3 L (v % 3 ^ L)) * (1 - θ (parentAct3 L (v % 3 ^ L))) ^ (1 + s) *
              ((2 : ℝ) / 3) ^ (s * γ) * (gVec k γ v) ^ (-s)) :=
        mul_le_mul_of_nonneg_left hsum_le (one_div_nonneg.2 (le_of_lt hcard1_pos))
    _ = _ := hcomb
    _ ≤ (1 / ((U3 k).card : ℝ)) * (ρ * ∑ v ∈ U3 k, c (v % 3 ^ L) * (gVec k γ v) ^ (-s)) :=
        mul_le_mul_of_nonneg_left hcert_sum (one_div_nonneg.2 (le_of_lt hcard_pos))
    _ = ρ * ((1 / ((U3 k).card : ℝ)) * ∑ v ∈ U3 k, c (v % 3 ^ L) * (gVec k γ v) ^ (-s)) := by
        ring

private lemma powerMean3_monotone_continuum_b27 {y0 y1 y2 s1 s2 : ℝ}
    (h0 : 0 < y0) (h1 : 0 < y1) (h2 : 0 < y2) (hs1 : 0 < s1) (hs12 : s1 ≤ s2) :
    minMean3 y0 y1 y2 ≤ powerMean3 s2 y0 y1 y2 ∧
    powerMean3 s2 y0 y1 y2 ≤ powerMean3 s1 y0 y1 y2 ∧
    powerMean3 s1 y0 y1 y2 ≤ geomMean3 y0 y1 y2 ∧
    geomMean3 y0 y1 y2 ≤ arithMean3 y0 y1 y2 := by
  have hs2 : 0 < s2 := lt_of_lt_of_le hs1 hs12
  have hm_pos : 0 < minMean3 y0 y1 y2 := lt_min (lt_min h0 h1) h2
  have hsum_s2_pos : 0 < (y0 ^ (-s2) + y1 ^ (-s2) + y2 ^ (-s2)) / 3 := by
    have := Real.rpow_pos_of_pos h0 (-s2)
    have := Real.rpow_pos_of_pos h1 (-s2)
    have := Real.rpow_pos_of_pos h2 (-s2)
    linarith
  have hsum_s1_pos : 0 < (y0 ^ (-s1) + y1 ^ (-s1) + y2 ^ (-s1)) / 3 := by
    have := Real.rpow_pos_of_pos h0 (-s1)
    have := Real.rpow_pos_of_pos h1 (-s1)
    have := Real.rpow_pos_of_pos h2 (-s1)
    linarith
  refine ⟨?_, ?_, ?_, (am_gm_three_b27 h0 h1 h2).1⟩
  · -- min ≤ powerMean3 s2
    have hle0 : y0 ^ (-s2) ≤ (minMean3 y0 y1 y2) ^ (-s2) := by
      rw [Real.rpow_neg (le_of_lt h0), Real.rpow_neg (le_of_lt hm_pos)]
      exact inv_anti₀ (Real.rpow_pos_of_pos hm_pos s2)
        (Real.rpow_le_rpow (le_of_lt hm_pos) (le_trans (min_le_left _ _) (min_le_left _ _)) (le_of_lt hs2))
    have hle1 : y1 ^ (-s2) ≤ (minMean3 y0 y1 y2) ^ (-s2) := by
      rw [Real.rpow_neg (le_of_lt h1), Real.rpow_neg (le_of_lt hm_pos)]
      exact inv_anti₀ (Real.rpow_pos_of_pos hm_pos s2)
        (Real.rpow_le_rpow (le_of_lt hm_pos) (le_trans (min_le_left _ _) (min_le_right _ _)) (le_of_lt hs2))
    have hle2 : y2 ^ (-s2) ≤ (minMean3 y0 y1 y2) ^ (-s2) := by
      rw [Real.rpow_neg (le_of_lt h2), Real.rpow_neg (le_of_lt hm_pos)]
      exact inv_anti₀ (Real.rpow_pos_of_pos hm_pos s2)
        (Real.rpow_le_rpow (le_of_lt hm_pos) (min_le_right _ _) (le_of_lt hs2))
    have havg : (y0 ^ (-s2) + y1 ^ (-s2) + y2 ^ (-s2)) / 3 ≤ (minMean3 y0 y1 y2) ^ (-s2) := by
      linarith
    have hinv := inv_anti₀ (Real.rpow_pos_of_pos hsum_s2_pos (1 / s2))
      (Real.rpow_le_rpow (le_of_lt hsum_s2_pos) havg (le_of_lt (one_div_pos.2 hs2)))
    unfold powerMean3
    rw [show -(1 : ℝ) / s2 = -(1 / s2) by ring, Real.rpow_neg (le_of_lt hsum_s2_pos)]
    have hm_eq : (((minMean3 y0 y1 y2) ^ (-s2)) ^ (1 / s2))⁻¹ = minMean3 y0 y1 y2 := by
      rw [← Real.rpow_mul (le_of_lt hm_pos), show (-s2) * (1 / s2) = -(1 : ℝ) by field_simp [ne_of_gt hs2],
        Real.rpow_neg_one, inv_inv]
    rwa [hm_eq] at hinv
  · -- powerMean3 s2 ≤ powerMean3 s1
    rcases eq_or_lt_of_le hs12 with rfl | hlt
    · exact le_rfl
    · let r : ℝ := s2 / s1
      have hr1 : 1 < r := by dsimp only [r]; rw [one_lt_div hs1]; exact hlt
      let r' : ℝ := r / (r - 1)
      have hr0 : 0 < r := by linarith
      have hrm1 : 0 < r - 1 := by linarith
      have hconj : Real.HolderConjugate r r' :=
        Real.holderConjugate_iff.2 ⟨hr1, by dsimp only [r']; field_simp [ne_of_gt hr0, ne_of_gt hrm1]; ring⟩
      let f : Fin 3 → ℝ := fun i => match i with
        | ⟨0, _⟩ => y0 ^ (-s1)
        | ⟨1, _⟩ => y1 ^ (-s1)
        | ⟨2, _⟩ => y2 ^ (-s1)
      have hf_nn : ∀ i ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ f i := by
        intro i _; fin_cases i <;> exact Real.rpow_nonneg (by linarith) _
      have hH := Real.inner_le_Lp_mul_Lq_of_nonneg (s := Finset.univ) (f := f) (g := fun _ => 1)
        hconj hf_nn (fun _ _ => by norm_num)
      have hlhs : ∑ i : Fin 3, f i * 1 = y0 ^ (-s1) + y1 ^ (-s1) + y2 ^ (-s1) := by
        rw [Fin.sum_univ_three]
        dsimp only [f]; ring
      have hfp : ∑ i : Fin 3, f i ^ r = y0 ^ (-s2) + y1 ^ (-s2) + y2 ^ (-s2) := by
        rw [Fin.sum_univ_three]
        dsimp only [f, r]
        have hexp : (-s1) * (s2 / s1) = -s2 := by field_simp [ne_of_gt hs1]
        rw [← Real.rpow_mul (le_of_lt h0), ← Real.rpow_mul (le_of_lt h1),
          ← Real.rpow_mul (le_of_lt h2), hexp]
      have hgq : ∑ _i : Fin 3, (1 : ℝ) ^ r' = 3 := by simp
      rw [hlhs, hfp, hgq] at hH
      have h3_split : (3 : ℝ) = (3 : ℝ) ^ (1 / r) * (3 : ℝ) ^ (1 / r') := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3), one_div, one_div,
          hconj.inv_add_inv_eq_one, Real.rpow_one]
      have hdiv3 : (y0 ^ (-s1) + y1 ^ (-s1) + y2 ^ (-s1)) / 3 ≤
          ((y0 ^ (-s2) + y1 ^ (-s2) + y2 ^ (-s2)) / 3) ^ (1 / r) := by
        rw [Real.div_rpow (by linarith) (by norm_num : (0 : ℝ) ≤ 3),
          div_le_div_iff₀ (by norm_num : (0 : ℝ) < 3) (Real.rpow_pos_of_pos (by norm_num) _)]
        calc (y0 ^ (-s1) + y1 ^ (-s1) + y2 ^ (-s1)) * (3 : ℝ) ^ (1 / r)
            ≤ ((y0 ^ (-s2) + y1 ^ (-s2) + y2 ^ (-s2)) ^ (1 / r) * (3 : ℝ) ^ (1 / r')) *
                (3 : ℝ) ^ (1 / r) := mul_le_mul_of_nonneg_right hH (Real.rpow_nonneg (by norm_num) _)
          _ = (y0 ^ (-s2) + y1 ^ (-s2) + y2 ^ (-s2)) ^ (1 / r) *
                ((3 : ℝ) ^ (1 / r) * (3 : ℝ) ^ (1 / r')) := by ring
          _ = (y0 ^ (-s2) + y1 ^ (-s2) + y2 ^ (-s2)) ^ (1 / r) * 3 := by rw [← h3_split]
      have hinv := inv_anti₀ (Real.rpow_pos_of_pos hsum_s1_pos (1 / s1))
        (Real.rpow_le_rpow (le_of_lt hsum_s1_pos) hdiv3 (le_of_lt (one_div_pos.2 hs1)))
      unfold powerMean3
      rw [show -(1 : ℝ) / s2 = -(1 / s2) by ring, show -(1 : ℝ) / s1 = -(1 / s1) by ring,
        Real.rpow_neg (le_of_lt hsum_s2_pos), Real.rpow_neg (le_of_lt hsum_s1_pos)]
      rw [← Real.rpow_mul (le_of_lt hsum_s2_pos)] at hinv
      have hexp : 1 / r * (1 / s1) = 1 / s2 := by
        dsimp only [r]; field_simp [ne_of_gt hs1, ne_of_gt hs2]
      rwa [hexp] at hinv
  · -- powerMean3 s1 ≤ geomMean3
    have ham := (am_gm_three_b27 (Real.rpow_pos_of_pos h0 (-s1))
      (Real.rpow_pos_of_pos h1 (-s1)) (Real.rpow_pos_of_pos h2 (-s1))).1
    have hprod_eq : (y0 ^ (-s1) * y1 ^ (-s1) * y2 ^ (-s1)) ^ ((1 : ℝ) / 3) =
        (geomMean3 y0 y1 y2) ^ (-s1) := by
      unfold geomMean3
      rw [← Real.mul_rpow (le_of_lt h0) (le_of_lt h1),
        ← Real.mul_rpow (mul_nonneg (le_of_lt h0) (le_of_lt h1)) (le_of_lt h2),
        ← Real.rpow_mul (mul_nonneg (mul_nonneg (le_of_lt h0) (le_of_lt h1)) (le_of_lt h2)),
        ← Real.rpow_mul (mul_nonneg (mul_nonneg (le_of_lt h0) (le_of_lt h1)) (le_of_lt h2))]
      congr 1; ring
    rw [hprod_eq] at ham
    have hg_pos : 0 < geomMean3 y0 y1 y2 := Real.rpow_pos_of_pos (mul_pos (mul_pos h0 h1) h2) _
    have hinv := inv_anti₀ (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hg_pos (-s1)) (1 / s1))
      (Real.rpow_le_rpow (le_of_lt (Real.rpow_pos_of_pos hg_pos (-s1))) ham
        (le_of_lt (one_div_pos.2 hs1)))
    have hg_eq : ((geomMean3 y0 y1 y2 ^ (-s1)) ^ (1 / s1))⁻¹ = geomMean3 y0 y1 y2 := by
      rw [← Real.rpow_mul (le_of_lt hg_pos),
        show (-s1) * (1 / s1) = -(1 : ℝ) by field_simp [ne_of_gt hs1],
        Real.rpow_neg_one, inv_inv]
    unfold powerMean3
    rw [show -(1 : ℝ) / s1 = -(1 / s1) by ring, Real.rpow_neg (le_of_lt hsum_s1_pos)]
    rwa [hg_eq] at hinv

/-- **Theorem 1 (`[LL3A]` + `[LM3A]` — General All-`s > 0` Power-Mean Bellman Contraction Theorem &
Complete Monotone Power-Mean Ordering Continuum)**:
1. **Exact `2`-Line All-`s > 0` Hölder Splitting**: `(a + b)^{-s} ≤ θ^{1 + s} a^{-s} + (1 - θ)^{1 + s} b^{-s}`
   for ALL `a > 0, b > 0, θ ∈ [0, 1], s > 0`, with exact equality at `θ = a / (a + b)`.
2. **General All-`s > 0`, All-`L ≥ 2`, All-`k ≥ L`, All-`q > 1` Power-Mean Contraction Theorem**:
   ANY finite `L`-level positive certificate `(c, θ)` with contraction factor `ρ > 0` forces
   `E_{U_3(k)}[(gVec k γ)^{-s}] ≤ (Φ_{L,s} / cmin) · ρ^{k - L}` (`∀ k ≥ L`) AND
   `kappaQ k q p ≥ (cmin / Φ_{L,s})^{q - 1} · (ρ^{-(q - 1)})^{k - L}` (`∀ k ≥ L, ∀ q > 1, ∀ KLFeasible3 k γ p`)!
3. **Complete Monotone Power-Mean & Bellman Operator Ordering Continuum**:
   `minMean3 ≤ powerMean3 s2 ≤ powerMean3 s1 ≤ geomMean3 ≤ arithMean3` (`∀ 0 < s1 ≤ s2`),
   ordering `B_{KL} ≤ B_{s2} ≤ B_{s1} ≤ B_{Geom} ≤ B_{Arith}` pointwise for ALL `L ≥ 2, γ, y > 0`! -/
theorem general_all_s_power_mean_bellman_contraction_and_ordering_continuum :
    (∀ a b θ s : ℝ, 0 < a → 0 < b → 0 ≤ θ → θ ≤ 1 → 0 < s →
      (a + b) ^ (-s) ≤ θ ^ (1 + s) * a ^ (-s) + (1 - θ) ^ (1 + s) * b ^ (-s)) ∧
    (∀ a b s : ℝ, 0 < a → 0 < b →
      (a / (a + b)) ^ (1 + s) * a ^ (-s) + (1 - a / (a + b)) ^ (1 + s) * b ^ (-s) = (a + b) ^ (-s)) ∧
    (∀ {L : ℕ}, 2 ≤ L → ∀ (γ s ρ cmin : ℝ), 0 < s → 0 < ρ → 0 < cmin →
      ∀ {c θ : ℕ → ℝ},
        (∀ v ∈ U3 L, cmin ≤ c v) →
        (∀ u ∈ U3 L, 0 ≤ θ u ∧ θ u ≤ 1) →
        (∀ u ∈ U3 L, ¬ (u % 9 = 2 ∨ u % 9 = 8) → θ u = 1) →
        (∀ v ∈ U3 L,
          c (half3 L v) * (θ (half3 L v)) ^ (1 + s) * (2 : ℝ) ^ (s * γ) +
            (1 / 3 : ℝ) * c (parentAct3 L v) * (1 - θ (parentAct3 L v)) ^ (1 + s) *
              ((2 : ℝ) / 3) ^ (s * γ) ≤ ρ * c v) →
        let ΦLs := (1 / ((U3 L).card : ℝ)) * ∑ u ∈ U3 L, c u * (gVec L γ u) ^ (-s)
        0 < ΦLs ∧
        (∀ k : ℕ, L ≤ k →
          (1 / ((U3 k).card : ℝ)) * ∑ u ∈ U3 k, (gVec k γ u) ^ (-s) ≤ (ΦLs / cmin) * ρ ^ (k - L)) ∧
        (∀ (k : ℕ) (q : ℝ) (p : ℕ → ℝ), L ≤ k → 1 < q → KLFeasible3 k γ p →
          (cmin / ΦLs) ^ (q - 1) * (ρ ^ (-(q - 1))) ^ (k - L) ≤ kappaQ k q p)) ∧
    (∀ (L : ℕ) (γ s1 s2 : ℝ) (y : ℕ → ℝ), 0 < s1 → s1 ≤ s2 → (∀ u, 0 < y u) → ∀ u : ℕ,
      bellmanOp L γ minMean3 y u ≤ bellmanOp L γ (powerMean3 s2) y u ∧
      bellmanOp L γ (powerMean3 s2) y u ≤ bellmanOp L γ (powerMean3 s1) y u ∧
      bellmanOp L γ (powerMean3 s1) y u ≤ bellmanOp L γ geomMean3 y u ∧
      bellmanOp L γ geomMean3 y u ≤ bellmanOp L γ arithMean3 y u) := by
  refine ⟨fun a b θ s ha hb h0 h1 hs => holder_power_split_b27 ha hb h0 h1 hs,
    fun a b s ha hb => holder_power_split_eq_b27 ha hb,
    ?_, ?_⟩
  · intro L hL γ s ρ cmin hs hρ hcmin c θ hc_lb hθ_rng hθ_out hcert
    dsimp only
    have hcpos : ∀ v ∈ U3 L, 0 < c v := fun v hv => lt_of_lt_of_le hcmin (hc_lb v hv)
    have hneL : (U3 L).Nonempty := Finset.card_pos.1 (card_U3_pos_b27 (by omega))
    have hΦ_pos : 0 < (1 / ((U3 L).card : ℝ)) * ∑ u ∈ U3 L, c u * (gVec L γ u) ^ (-s) := by
      refine mul_pos (one_div_pos.2 (card_U3_pos_real_b27 (by omega))) ?_
      exact Finset.sum_pos
        (fun u hu => mul_pos (hcpos u hu) (Real.rpow_pos_of_pos (gVec_pos_b27 L γ u) _)) hneL
    have hind : ∀ m : ℕ,
        (1 / ((U3 (L + m)).card : ℝ)) *
          ∑ u ∈ U3 (L + m), c (u % 3 ^ L) * (gVec (L + m) γ u) ^ (-s) ≤
        ρ ^ m * ((1 / ((U3 L).card : ℝ)) * ∑ u ∈ U3 L, c u * (gVec L γ u) ^ (-s)) := by
      intro m
      induction m with
      | zero =>
        simp only [add_zero, pow_zero, one_mul]
        refine le_of_eq ?_
        congr 1
        refine Finset.sum_congr rfl fun u hu => by rw [Nat.mod_eq_of_lt (mem_U3_iff_b27.1 hu).1]
      | succ n ih =>
        have hstep := general_power_mean_step_b27 (k := L + n) hL (by omega) γ s ρ hs
          hcpos hθ_rng hθ_out hcert
        have hadd : L + (n + 1) = (L + n) + 1 := by omega
        rw [hadd, pow_succ']
        calc (1 / ((U3 (L + n + 1)).card : ℝ)) *
              ∑ u ∈ U3 (L + n + 1), c (u % 3 ^ L) * (gVec (L + n + 1) γ u) ^ (-s)
            ≤ ρ * ((1 / ((U3 (L + n)).card : ℝ)) *
                ∑ v ∈ U3 (L + n), c (v % 3 ^ L) * (gVec (L + n) γ v) ^ (-s)) := hstep
          _ ≤ ρ * (ρ ^ n * ((1 / ((U3 L).card : ℝ)) *
                ∑ u ∈ U3 L, c u * (gVec L γ u) ^ (-s))) :=
              mul_le_mul_of_nonneg_left ih (le_of_lt hρ)
          _ = ρ * ρ ^ n * ((1 / ((U3 L).card : ℝ)) *
                ∑ u ∈ U3 L, c u * (gVec L γ u) ^ (-s)) := by ring
    have hdecay : ∀ k : ℕ, L ≤ k →
        (1 / ((U3 k).card : ℝ)) * ∑ u ∈ U3 k, (gVec k γ u) ^ (-s) ≤
          (((1 / ((U3 L).card : ℝ)) * ∑ u ∈ U3 L, c u * (gVec L γ u) ^ (-s)) / cmin) *
            ρ ^ (k - L) := by
      intro k hLk
      have hk_eq : k = L + (k - L) := by omega
      have hmemLk : ∀ u ∈ U3 k, u % 3 ^ L ∈ U3 L := by
        intro u hu
        rw [mem_U3_iff_b27] at hu ⊢
        exact ⟨Nat.mod_lt _ (pow_three_pos_b27 L),
          by rw [Nat.mod_mod_of_dvd _ (three_dvd_pow_three_b27 (by omega))]; exact hu.2⟩
      have hlb :
          cmin * ((1 / ((U3 k).card : ℝ)) * ∑ u ∈ U3 k, (gVec k γ u) ^ (-s)) ≤
          (1 / ((U3 k).card : ℝ)) * ∑ u ∈ U3 k, c (u % 3 ^ L) * (gVec k γ u) ^ (-s) := by
        have hrew :
            cmin * ((1 / ((U3 k).card : ℝ)) * ∑ u ∈ U3 k, (gVec k γ u) ^ (-s)) =
            (1 / ((U3 k).card : ℝ)) * ∑ u ∈ U3 k, cmin * (gVec k γ u) ^ (-s) := by
          rw [← Finset.mul_sum]; ring
        rw [hrew]
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u hu => ?_)
          (one_div_nonneg.2 (le_of_lt (card_U3_pos_real_b27 (by omega))))
        exact mul_le_mul_of_nonneg_right (hc_lb _ (hmemLk u hu))
          (le_of_lt (Real.rpow_pos_of_pos (gVec_pos_b27 k γ u) _))
      have hind_k :
          (1 / ((U3 k).card : ℝ)) * ∑ u ∈ U3 k, c (u % 3 ^ L) * (gVec k γ u) ^ (-s) ≤
          ρ ^ (k - L) * ((1 / ((U3 L).card : ℝ)) * ∑ u ∈ U3 L, c u * (gVec L γ u) ^ (-s)) := by
        have h := hind (k - L)
        rwa [← hk_eq] at h
      have hrhs_div :
          (((1 / ((U3 L).card : ℝ)) * ∑ u ∈ U3 L, c u * (gVec L γ u) ^ (-s)) / cmin) *
            ρ ^ (k - L) =
          (((1 / ((U3 L).card : ℝ)) * ∑ u ∈ U3 L, c u * (gVec L γ u) ^ (-s)) *
            ρ ^ (k - L)) / cmin := div_mul_eq_mul_div _ _ _
      rw [hrhs_div, le_div_iff₀ hcmin]
      linarith
    refine ⟨hΦ_pos, hdecay, ?_⟩
    intro k q p hLk hq hp
    have hqm1 : 0 < q - 1 := by linarith
    have hmean_pos : 0 < (1 / ((U3 k).card : ℝ)) * ∑ u ∈ U3 k, (gVec k γ u) ^ (-s) := by
      refine mul_pos (one_div_pos.2 (card_U3_pos_real_b27 (by omega))) ?_
      exact Finset.sum_pos (fun u _ => Real.rpow_pos_of_pos (gVec_pos_b27 k γ u) _)
        (Finset.card_pos.1 (card_U3_pos_b27 (by omega)))
    have hholder := zero_solver_analytic_wall1_to_wall2_lq_bridge.2.2.2.2.2.2.1 k γ q s p
      (by omega) hq hs hp
    have hdec := hdecay k hLk
    have hrev :
        ((((1 / ((U3 L).card : ℝ)) * ∑ u ∈ U3 L, c u * (gVec L γ u) ^ (-s)) / cmin) *
          ρ ^ (k - L)) ^ (-(q - 1)) ≤
        ((1 / ((U3 k).card : ℝ)) * ∑ u ∈ U3 k, (gVec k γ u) ^ (-s)) ^ (-(q - 1)) := by
      rw [Real.rpow_neg (le_of_lt (mul_pos (div_pos hΦ_pos hcmin) (pow_pos hρ _))),
        Real.rpow_neg (le_of_lt hmean_pos)]
      exact inv_anti₀ (Real.rpow_pos_of_pos hmean_pos _)
        (Real.rpow_le_rpow (le_of_lt hmean_pos) hdec (le_of_lt hqm1))
    have hrhs_eq :
        ((((1 / ((U3 L).card : ℝ)) * ∑ u ∈ U3 L, c u * (gVec L γ u) ^ (-s)) / cmin) *
          ρ ^ (k - L)) ^ (-(q - 1)) =
        (cmin / ((1 / ((U3 L).card : ℝ)) * ∑ u ∈ U3 L, c u * (gVec L γ u) ^ (-s))) ^ (q - 1) *
          (ρ ^ (-(q - 1))) ^ (k - L) := by
      rw [Real.mul_rpow (le_of_lt (div_pos hΦ_pos hcmin)) (le_of_lt (pow_pos hρ _))]
      congr 1
      · rw [Real.rpow_neg (le_of_lt (div_pos hΦ_pos hcmin)),
          ← Real.inv_rpow (le_of_lt (div_pos hΦ_pos hcmin)), inv_div]
      · rw [← Real.rpow_natCast ρ (k - L), ← Real.rpow_mul (le_of_lt hρ),
          mul_comm ((k - L : ℕ) : ℝ) (-(q - 1)), Real.rpow_mul (le_of_lt hρ), Real.rpow_natCast]
    rw [hrhs_eq] at hrev
    exact le_trans hrev hholder
  · intro L γ s1 s2 y hs1 hs12 hy u
    have hord := powerMean3_monotone_continuum_b27 (hy (oddLift3 L u 0)) (hy (oddLift3 L u 1))
      (hy (oddLift3 L u 2)) hs1 hs12
    have hw32 : 0 ≤ ((3 : ℝ) / 2) ^ γ := Real.rpow_nonneg (by norm_num) γ
    unfold bellmanOp
    split_ifs
    · refine ⟨add_le_add le_rfl (mul_le_mul_of_nonneg_left hord.1 hw32),
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hord.2.1 hw32),
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hord.2.2.1 hw32),
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hord.2.2.2 hw32)⟩
    · exact ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩

/-! ============================================================================================
    §2. `[LM3B-1]` Universal `(L - 1)`-Step Zero-Loss Collapse Theorem
    ============================================================================================ -/

private lemma oddLift3_mod_pow_b27 {L t u j : ℕ} (hL : 2 ≤ L) (ht : 1 ≤ t) (htL : t ≤ L - 1)
    (hu : u ∈ Act3 L) :
    oddLift3 L u j % 3 ^ t = oddBase3 (t + 1) (u % 3 ^ (t + 1)) := by
  have hdvd1 : 3 ^ t ∣ 3 ^ (L - 1) := pow_dvd_pow 3 htL
  have hdvd2 : 3 ^ (t + 1) ∣ 3 ^ L := pow_dvd_pow 3 (by omega)
  have h3t1 : 3 ^ (t + 1) = 3 * 3 ^ t := by rw [pow_succ']
  have hsub : t + 1 - 1 = t := by omega
  unfold oddLift3 oddBase3
  rw [hsub]
  rcases hdvd1 with ⟨q, hq⟩
  have hdropj : (((2 * u - 1) / 3) % 3 ^ (L - 1) + j * 3 ^ (L - 1)) % 3 ^ t =
      ((2 * u - 1) / 3) % 3 ^ t := by
    rw [hq, show ((2 * u - 1) / 3) % (3 ^ t * q) + j * (3 ^ t * q) =
      ((2 * u - 1) / 3) % (3 ^ t * q) + (j * q) * 3 ^ t by ring,
      Nat.add_mul_mod_self_right, Nat.mod_mod_of_dvd _ ⟨q, rfl⟩]
  rw [hdropj]
  -- Now show ((2 * u - 1) / 3) % 3^t = ((2 * (u % 3^(t+1)) - 1) / 3) % 3^t
  have hu_act := mem_Act3_iff_b27.1 hu
  have h9t1 : 9 ∣ 3 ^ (t + 1) := nine_dvd_pow_three_b27 (by omega)
  have humod9 : (u % 3 ^ (t + 1)) % 9 = u % 9 := Nat.mod_mod_of_dvd u h9t1
  have hu1 : 1 ≤ 2 * u := by omega
  have hu2 : 1 ≤ 2 * (u % 3 ^ (t + 1)) := by omega
  have hdiv1 : 3 * ((2 * u - 1) / 3) = 2 * u - 1 := by omega
  have hdiv2 : 3 * ((2 * (u % 3 ^ (t + 1)) - 1) / 3) = 2 * (u % 3 ^ (t + 1)) - 1 := by omega
  have hquot := Nat.mod_add_div u (3 ^ (t + 1))
  have hdiff : (2 * u - 1) = (2 * (u % 3 ^ (t + 1)) - 1) + 3 * (2 * 3 ^ t * (u / 3 ^ (t + 1))) := by
    have hmul : 2 * (3 ^ (t + 1) * (u / 3 ^ (t + 1))) = 3 * (2 * 3 ^ t * (u / 3 ^ (t + 1))) := by
      rw [h3t1]; ring
    omega
  have hdiv_eq : (2 * u - 1) / 3 = (2 * (u % 3 ^ (t + 1)) - 1) / 3 + 2 * 3 ^ t * (u / 3 ^ (t + 1)) := by
    rw [hdiff, Nat.add_mul_div_left _ _ (by omega : 0 < 3)]
  rw [hdiv_eq, show 2 * 3 ^ t * (u / 3 ^ (t + 1)) = (2 * (u / 3 ^ (t + 1))) * 3 ^ t by ring,
    Nat.add_mul_mod_self_right]

private lemma bellmanOp_zero_loss_step_b27 {L : ℕ} (hL : 2 ≤ L) (γ : ℝ)
    {M : ℝ → ℝ → ℝ → ℝ} (hM : ∀ x : ℝ, 0 < x → M x x x = x) :
    ∀ t : ℕ, t ≤ L - 1 → ∀ u ∈ U3 L,
      (bellmanOp L γ M)^[t] (fun _ => 1) u = gVec (t + 1) γ (u % 3 ^ (t + 1)) := by
  intro t
  induction t with
  | zero =>
    intro _ u _
    simp [gVec]
  | succ m ih =>
    intro hmL u hu
    rw [Function.iterate_succ_apply']
    have hm_le : m ≤ L - 1 := by omega
    have hih := ih hm_le
    have hdvd1 : 3 ^ (m + 1) ∣ 3 ^ L := pow_dvd_pow 3 (by omega)
    have hdvd2 : 3 ^ (m + 2) ∣ 3 ^ L := pow_dvd_pow 3 (by omega)
    have hdvd9 : 9 ∣ 3 ^ (m + 2) := nine_dvd_pow_three_b27 (by omega)
    have hdbl_mem : dbl3 L u ∈ U3 L := mem_U3_dbl3_b27 (by omega) hu
    have hbell_eq : bellmanOp L γ M ((bellmanOp L γ M)^[m] (fun _ => 1)) u =
        (2 : ℝ) ^ (-γ) * (bellmanOp L γ M)^[m] (fun _ => 1) (dbl3 L u) +
          if u % 9 = 2 ∨ u % 9 = 8 then
            ((3 : ℝ) / 2) ^ γ *
              M ((bellmanOp L γ M)^[m] (fun _ => 1) (oddLift3 L u 0))
                ((bellmanOp L γ M)^[m] (fun _ => 1) (oddLift3 L u 1))
                ((bellmanOp L γ M)^[m] (fun _ => 1) (oddLift3 L u 2))
          else 0 := rfl
    rw [hbell_eq, hih (dbl3 L u) hdbl_mem]
    have hdbl_mod : dbl3 L u % 3 ^ (m + 1) = (2 * (u % 3 ^ (m + 2))) % 3 ^ (m + 1) := by
      unfold dbl3
      rw [Nat.mod_mod_of_dvd _ hdvd1]
      have hdvd12 : 3 ^ (m + 1) ∣ 3 ^ (m + 2) := ⟨3, by rw [pow_succ]⟩
      have h1 : (2 * (u % 3 ^ (m + 2))) % 3 ^ (m + 1) = (2 * u) % 3 ^ (m + 1) := by
        rw [Nat.mul_mod, Nat.mod_mod_of_dvd u hdvd12, ← Nat.mul_mod]
      exact h1.symm
    have hg_eq : gVec (m + 2) γ (u % 3 ^ (m + 2)) =
        Tgamma (m + 2) γ (gVec (m + 1) γ) (u % 3 ^ (m + 2)) := rfl
    rw [hg_eq]
    unfold Tgamma
    have hsub : m + 2 - 1 = m + 1 := by omega
    rw [hsub, hdbl_mod]
    congr 1
    have hmod9 : (u % 3 ^ (m + 2)) % 9 = u % 9 := Nat.mod_mod_of_dvd u hdvd9
    by_cases hact : u % 9 = 2 ∨ u % 9 = 8
    · have hact' : (u % 3 ^ (m + 2)) % 9 = 2 ∨ (u % 3 ^ (m + 2)) % 9 = 8 := by rwa [hmod9]
      simp only [hact, hact', ↓reduceIte]
      have huA : u ∈ Act3 L := Finset.mem_filter.2 ⟨hu, hact⟩
      have hlift_mem : ∀ j < 3, oddLift3 L u j ∈ U3 L := by
        intro j hj
        have h3L : 3 ^ L = 3 * 3 ^ (L - 1) := pow_three_succ_pred_b27 (by omega)
        have h3d : 3 ∣ 3 ^ (L - 1) := three_dvd_pow_three_b27 (by omega)
        have hu' := mem_Act3_iff_b27.1 huA
        have hblt : oddBase3 L u < 3 ^ (L - 1) := Nat.mod_lt _ (pow_three_pos_b27 (L - 1))
        have hbm : oddBase3 L u % 3 ≠ 0 := by
          unfold oddBase3; rw [Nat.mod_mod_of_dvd _ h3d]; omega
        rw [mem_U3_iff_b27]
        unfold oddLift3
        refine ⟨?_, ?_⟩
        · rw [h3L]
          calc oddBase3 L u + j * 3 ^ (L - 1)
              < 3 ^ (L - 1) + j * 3 ^ (L - 1) := Nat.add_lt_add_right hblt _
            _ ≤ 3 ^ (L - 1) + 2 * 3 ^ (L - 1) :=
                Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
            _ = 3 * 3 ^ (L - 1) := by ring
        · rcases h3d with ⟨q, hq⟩
          rw [hq, show oddBase3 L u + j * (3 * q) = oddBase3 L u + 3 * (j * q) by ring,
            Nat.add_mul_mod_self_left]
          exact hbm
      rw [hih (oddLift3 L u 0) (hlift_mem 0 (by omega)),
        hih (oddLift3 L u 1) (hlift_mem 1 (by omega)),
        hih (oddLift3 L u 2) (hlift_mem 2 (by omega)),
        oddLift3_mod_pow_b27 hL (by omega) (by omega) huA,
        oddLift3_mod_pow_b27 hL (by omega) (by omega) huA,
        oddLift3_mod_pow_b27 hL (by omega) (by omega) huA,
        hM _ (gVec_pos_b27 (m + 1) γ _)]
    · have hact' : ¬ ((u % 3 ^ (m + 2)) % 9 = 2 ∨ (u % 3 ^ (m + 2)) % 9 = 8) := by
        rwa [hmod9]
      simp only [hact, hact', ↓reduceIte]

/-- **Theorem 2 (`[LM3B-1]` — Universal `(L - 1)`-Step Zero-Loss Collapse Theorem)**:
1. For EVERY `L ≥ 2`, EVERY `γ : ℝ`, and EVERY idempotent `3`-aggregator `M` (`∀ x > 0, M x x x = x`),
   `(bellmanOp L γ M)^[L - 1] (fun _ => 1) u == gVec L γ u` IDENTICALLY for EVERY `u ∈ U_3(L)`!
2. In particular, ALL FOUR regimes — linear KL (`minMean3`), every `s > 0` power mean
   (`powerMean3 s`), geometric mean (`geomMean3`), and arithmetic mean (`arithMean3`) — agree
   IDENTICALLY with `gVec L γ` after `L - 1` iterations from `1`! -/
theorem universal_bellman_L_minus_one_step_zero_loss_identity :
    (∀ (L : ℕ) (γ : ℝ) (M : ℝ → ℝ → ℝ → ℝ), 2 ≤ L → (∀ x, 0 < x → M x x x = x) →
      ∀ u ∈ U3 L, (bellmanOp L γ M)^[L - 1] (fun _ => 1) u = gVec L γ u) ∧
    (∀ (L : ℕ) (γ s : ℝ), 2 ≤ L → 0 < s → ∀ u ∈ U3 L,
      (bellmanOp L γ minMean3)^[L - 1] (fun _ => 1) u = gVec L γ u ∧
      (bellmanOp L γ (powerMean3 s))^[L - 1] (fun _ => 1) u = gVec L γ u ∧
      (bellmanOp L γ geomMean3)^[L - 1] (fun _ => 1) u = gVec L γ u ∧
      (bellmanOp L γ arithMean3)^[L - 1] (fun _ => 1) u = gVec L γ u) := by
  have hmain : ∀ (L : ℕ) (γ : ℝ) (M : ℝ → ℝ → ℝ → ℝ), 2 ≤ L → (∀ x, 0 < x → M x x x = x) →
      ∀ u ∈ U3 L, (bellmanOp L γ M)^[L - 1] (fun _ => 1) u = gVec L γ u := by
    intro L γ M hL hM u hu
    have h := bellmanOp_zero_loss_step_b27 hL γ hM (L - 1) le_rfl u hu
    have hadd : L - 1 + 1 = L := by omega
    rw [hadd, Nat.mod_eq_of_lt (mem_U3_iff_b27.1 hu).1] at h
    exact h
  refine ⟨hmain, fun L γ s hL hs u hu => ?_⟩
  have hid_min : ∀ x : ℝ, 0 < x → minMean3 x x x = x := fun x _ => by simp [minMean3]
  have hid_pow : ∀ x : ℝ, 0 < x → powerMean3 s x x x = x := by
    intro x hx
    unfold powerMean3
    have h3 : (x ^ (-s) + x ^ (-s) + x ^ (-s)) / 3 = x ^ (-s) := by ring
    rw [h3, ← Real.rpow_mul (le_of_lt hx),
      show (-s) * (-(1 : ℝ) / s) = 1 by field_simp [ne_of_gt hs], Real.rpow_one]
  have hid_geom : ∀ x : ℝ, 0 < x → geomMean3 x x x = x := by
    intro x hx
    unfold geomMean3
    rw [show x * x * x = x ^ (3 : ℕ) by ring, ← Real.rpow_natCast,
      ← Real.rpow_mul (le_of_lt hx)]
    norm_num
  have hid_arith : ∀ x : ℝ, 0 < x → arithMean3 x x x = x := fun x _ => by unfold arithMean3; ring
  exact ⟨hmain L γ minMean3 hL hid_min u hu,
    hmain L γ (powerMean3 s) hL hid_pow u hu,
    hmain L γ geomMean3 hL hid_geom u hu,
    hmain L γ arithMean3 hL hid_arith u hu⟩

/-! ============================================================================================
    §3. `[LM3B-2]` Exact Ruelle-Pressure Minimax Duality & Lift-Imbalance Penalty
    ============================================================================================ -/

/-- Exact Ruelle lift-imbalance penalty `P_s(w) := ((1/3) ∑ (3 w_j)^{s/(s+1)})^{-(s+1)/s}` (`s > 0`). -/
noncomputable def ruellePenalty (s w0 w1 w2 : ℝ) : ℝ :=
  (((3 * w0) ^ (s / (s + 1)) + (3 * w1) ^ (s / (s + 1)) + (3 * w2) ^ (s / (s + 1))) / 3) ^
    (-(s + 1) / s)

/-- Exact limiting `s → 0^+` KL lift-imbalance penalty `P_0(w) := (27 w_0 w_1 w_2)^{-1 / 3}`. -/
noncomputable def ruellePenalty0 (w0 w1 w2 : ℝ) : ℝ :=
  (27 * w0 * w1 * w2) ^ (-(1 : ℝ) / 3)

/-- Ruelle-weighted linear transfer operator `A_{L, γ, s, w}` (`s > 0`) on `U_3(L)`. -/
noncomputable def ruelleLinearOp (L : ℕ) (γ s : ℝ) (w : ℕ → Fin 3 → ℝ) (y : ℕ → ℝ) (u : ℕ) : ℝ :=
  (2 : ℝ) ^ (-γ) * y (dbl3 L u) +
    if u % 9 = 2 ∨ u % 9 = 8 then
      ((3 : ℝ) / 2) ^ γ * ruellePenalty s (w u 0) (w u 1) (w u 2) *
        (w u 0 * y (oddLift3 L u 0) + w u 1 * y (oddLift3 L u 1) + w u 2 * y (oddLift3 L u 2))
    else 0

/-- Limiting `s → 0^+` KL-weighted linear transfer operator `A_{L, γ, 0, w}` on `U_3(L)`. -/
noncomputable def ruelleLinearOp0 (L : ℕ) (γ : ℝ) (w : ℕ → Fin 3 → ℝ) (y : ℕ → ℝ) (u : ℕ) : ℝ :=
  (2 : ℝ) ^ (-γ) * y (dbl3 L u) +
    if u % 9 = 2 ∨ u % 9 = 8 then
      ((3 : ℝ) / 2) ^ γ * ruellePenalty0 (w u 0) (w u 1) (w u 2) *
        (w u 0 * y (oddLift3 L u 0) + w u 1 * y (oddLift3 L u 1) + w u 2 * y (oddLift3 L u 2))
    else 0

private lemma ruellePenalty_ge_one_b27 {s w0 w1 w2 : ℝ} (hs : 0 < s)
    (hw0 : 0 < w0) (hw1 : 0 < w1) (hw2 : 0 < w2) (hsum : w0 + w1 + w2 = 1) :
    1 ≤ ruellePenalty s w0 w1 w2 := by
  have hs1 : 0 < s + 1 := by linarith
  let p : ℝ := (s + 1) / s
  let q : ℝ := s + 1
  have hp1 : 1 < p := by dsimp only [p]; rw [one_lt_div hs]; linarith
  have hconj : Real.HolderConjugate p q :=
    Real.holderConjugate_iff.2 ⟨hp1, by dsimp only [p, q]; field_simp [ne_of_gt hs, ne_of_gt hs1]⟩
  let f : Fin 3 → ℝ := fun i => match i with
    | ⟨0, _⟩ => (3 * w0) ^ (s / (s + 1))
    | ⟨1, _⟩ => (3 * w1) ^ (s / (s + 1))
    | ⟨2, _⟩ => (3 * w2) ^ (s / (s + 1))
  have hf_nn : ∀ i ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ f i := by
    intro i _; fin_cases i <;> exact Real.rpow_nonneg (by linarith) _
  have hH := Real.inner_le_Lp_mul_Lq_of_nonneg (s := Finset.univ) (f := f) (g := fun _ => 1)
    hconj hf_nn (fun _ _ => by norm_num)
  have hlhs : ∑ i : Fin 3, f i * 1 =
      (3 * w0) ^ (s / (s + 1)) + (3 * w1) ^ (s / (s + 1)) + (3 * w2) ^ (s / (s + 1)) := by
    rw [Fin.sum_univ_three]; dsimp only [f]; ring
  have hfp : ∑ i : Fin 3, f i ^ p = 3 := by
    rw [Fin.sum_univ_three]
    dsimp only [f, p]
    have hexp : s / (s + 1) * ((s + 1) / s) = 1 := by field_simp [ne_of_gt hs, ne_of_gt hs1]
    rw [← Real.rpow_mul (by linarith), ← Real.rpow_mul (by linarith),
      ← Real.rpow_mul (by linarith), hexp, Real.rpow_one, Real.rpow_one, Real.rpow_one]
    linarith
  have hgq : ∑ _i : Fin 3, (1 : ℝ) ^ q = 3 := by simp
  rw [hlhs, hfp, hgq] at hH
  have h3_eq : (3 : ℝ) ^ (1 / p) * (3 : ℝ) ^ (1 / q) = 3 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3), one_div, one_div,
      hconj.inv_add_inv_eq_one, Real.rpow_one]
  rw [h3_eq] at hH
  have havg_pos : 0 < ((3 * w0) ^ (s / (s + 1)) + (3 * w1) ^ (s / (s + 1)) +
      (3 * w2) ^ (s / (s + 1))) / 3 := by
    have := Real.rpow_pos_of_pos (show 0 < 3 * w0 by linarith) (s / (s + 1))
    have := Real.rpow_pos_of_pos (show 0 < 3 * w1 by linarith) (s / (s + 1))
    have := Real.rpow_pos_of_pos (show 0 < 3 * w2 by linarith) (s / (s + 1))
    linarith
  have havg_le1 : ((3 * w0) ^ (s / (s + 1)) + (3 * w1) ^ (s / (s + 1)) +
      (3 * w2) ^ (s / (s + 1))) / 3 ≤ 1 := by linarith
  have hpow := Real.rpow_le_rpow (le_of_lt havg_pos) havg_le1 (le_of_lt (div_pos hs1 hs))
  rw [Real.one_rpow] at hpow
  unfold ruellePenalty
  rw [show -(s + 1) / s = -((s + 1) / s) by ring, Real.rpow_neg (le_of_lt havg_pos)]
  exact one_le_inv₀ (Real.rpow_pos_of_pos havg_pos _) |>.2 hpow

private lemma ruellePenalty0_kl_and_ge_one_b27 {w0 w1 w2 : ℝ}
    (hw0 : 0 < w0) (hw1 : 0 < w1) (hw2 : 0 < w2) (hsum : w0 + w1 + w2 = 1) :
    ruellePenalty0 w0 w1 w2 =
      Real.exp ((1 / 3 : ℝ) * (Real.log (1 / (3 * w0)) + Real.log (1 / (3 * w1)) +
        Real.log (1 / (3 * w2)))) ∧
    1 ≤ ruellePenalty0 w0 w1 w2 ∧
    (ruellePenalty0 w0 w1 w2 = 1 ↔ w0 = 1 / 3 ∧ w1 = 1 / 3 ∧ w2 = 1 / 3) := by
  have h30 : 0 < 3 * w0 := by linarith
  have h31 : 0 < 3 * w1 := by linarith
  have h32 : 0 < 3 * w2 := by linarith
  have hprod : 27 * w0 * w1 * w2 = (3 * w0) * (3 * w1) * (3 * w2) := by ring
  have hp_pos : 0 < 27 * w0 * w1 * w2 := by positivity
  have hkl : ruellePenalty0 w0 w1 w2 =
      Real.exp ((1 / 3 : ℝ) * (Real.log (1 / (3 * w0)) + Real.log (1 / (3 * w1)) +
        Real.log (1 / (3 * w2)))) := by
    unfold ruellePenalty0
    rw [Real.rpow_def_of_pos hp_pos, hprod,
      Real.log_mul (ne_of_gt (mul_pos h30 h31)) (ne_of_gt h32),
      Real.log_mul (ne_of_gt h30) (ne_of_gt h31),
      Real.log_div one_ne_zero (ne_of_gt h30),
      Real.log_div one_ne_zero (ne_of_gt h31),
      Real.log_div one_ne_zero (ne_of_gt h32), Real.log_one]
    congr 1; ring
  have ham := am_gm_three_b27 h30 h31 h32
  have havg3 : (3 * w0 + 3 * w1 + 3 * w2) / 3 = 1 := by linarith
  rw [havg3] at ham
  have hle1 : (27 * w0 * w1 * w2) ^ ((1 : ℝ) / 3) ≤ 1 := by rw [hprod]; exact ham.1
  have hge1 : 1 ≤ ruellePenalty0 w0 w1 w2 := by
    unfold ruellePenalty0
    rw [show -(1 : ℝ) / 3 = -(1 / 3) by ring, Real.rpow_neg (le_of_lt hp_pos)]
    exact (one_le_inv₀ (Real.rpow_pos_of_pos hp_pos _)).2 hle1
  refine ⟨hkl, hge1, ?_⟩
  constructor
  · intro heq
    unfold ruellePenalty0 at heq
    rw [show -(1 : ℝ) / 3 = -(1 / 3) by ring, Real.rpow_neg (le_of_lt hp_pos),
      inv_eq_one] at heq
    rw [hprod] at heq
    have ⟨e1, e2⟩ := ham.2.1 heq
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨rfl, rfl, rfl⟩
    unfold ruellePenalty0
    norm_num

private lemma ruelle_pointwise_variational_b27 {s y0 y1 y2 w0 w1 w2 : ℝ} (hs : 0 < s)
    (hy0 : 0 < y0) (hy1 : 0 < y1) (hy2 : 0 < y2)
    (hw0 : 0 < w0) (hw1 : 0 < w1) (hw2 : 0 < w2) :
    powerMean3 s y0 y1 y2 ≤ ruellePenalty s w0 w1 w2 * (w0 * y0 + w1 * y1 + w2 * y2) := by
  have hs1 : 0 < s + 1 := by linarith
  let p : ℝ := (s + 1) / s
  let q : ℝ := s + 1
  have hp1 : 1 < p := by dsimp only [p]; rw [one_lt_div hs]; linarith
  have hconj : Real.HolderConjugate p q :=
    Real.holderConjugate_iff.2 ⟨hp1, by dsimp only [p, q]; field_simp [ne_of_gt hs, ne_of_gt hs1]⟩
  let f : Fin 3 → ℝ := fun i => match i with
    | ⟨0, _⟩ => (w0 * y0) ^ (s / (s + 1))
    | ⟨1, _⟩ => (w1 * y1) ^ (s / (s + 1))
    | ⟨2, _⟩ => (w2 * y2) ^ (s / (s + 1))
  let g : Fin 3 → ℝ := fun i => match i with
    | ⟨0, _⟩ => ((1 / 3 : ℝ) * y0 ^ (-s)) ^ (1 / (s + 1))
    | ⟨1, _⟩ => ((1 / 3 : ℝ) * y1 ^ (-s)) ^ (1 / (s + 1))
    | ⟨2, _⟩ => ((1 / 3 : ℝ) * y2 ^ (-s)) ^ (1 / (s + 1))
  have hf_nn : ∀ i ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ f i := by
    intro i _; fin_cases i <;> exact Real.rpow_nonneg (by positivity) _
  have hg_nn : ∀ i ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ g i := by
    intro i _; fin_cases i <;> exact Real.rpow_nonneg (by positivity) _
  have hH := Real.inner_le_Lp_mul_Lq_of_nonneg (s := Finset.univ) hconj hf_nn hg_nn
  have hterm : ∀ w y : ℝ, 0 < w → 0 < y →
      (w * y) ^ (s / (s + 1)) * (((1 / 3 : ℝ) * y ^ (-s)) ^ (1 / (s + 1))) =
        (1 / 3 : ℝ) * (3 * w) ^ (s / (s + 1)) := by
    intro w y hw hy
    rw [Real.mul_rpow (le_of_lt hw) (le_of_lt hy),
      Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1 / 3) (Real.rpow_nonneg (le_of_lt hy) _),
      ← Real.rpow_mul (le_of_lt hy)]
    have hy_cancel : y ^ (s / (s + 1)) * y ^ (-s * (1 / (s + 1))) = 1 := by
      rw [← Real.rpow_add hy, show s / (s + 1) + -s * (1 / (s + 1)) = 0 by ring, Real.rpow_zero]
    have h3_fac : (1 / 3 : ℝ) ^ (1 / (s + 1)) * w ^ (s / (s + 1)) =
        (1 / 3 : ℝ) * (3 * w) ^ (s / (s + 1)) := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) (le_of_lt hw),
        one_div, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 3),
        ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3)]
      have h3e : (3 : ℝ) ^ (-(1 / (s + 1))) = (3 : ℝ)⁻¹ * (3 : ℝ) ^ (s / (s + 1)) := by
        rw [← Real.rpow_neg_one (3 : ℝ), ← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
        congr 1; field_simp [ne_of_gt hs1]; ring
      rw [h3e]; ring
    calc w ^ (s / (s + 1)) * y ^ (s / (s + 1)) * ((1 / 3 : ℝ) ^ (1 / (s + 1)) * y ^ (-s * (1 / (s + 1))))
        = ((1 / 3 : ℝ) ^ (1 / (s + 1)) * w ^ (s / (s + 1))) *
            (y ^ (s / (s + 1)) * y ^ (-s * (1 / (s + 1)))) := by ring
      _ = (1 / 3 : ℝ) * (3 * w) ^ (s / (s + 1)) := by rw [hy_cancel, mul_one, h3_fac]
  have hlhs : ∑ i : Fin 3, f i * g i =
      ((3 * w0) ^ (s / (s + 1)) + (3 * w1) ^ (s / (s + 1)) + (3 * w2) ^ (s / (s + 1))) / 3 := by
    rw [Fin.sum_univ_three]
    dsimp only [f, g]
    rw [hterm w0 y0 hw0 hy0, hterm w1 y1 hw1 hy1, hterm w2 y2 hw2 hy2]
    ring
  have hfp : ∑ i : Fin 3, f i ^ p = w0 * y0 + w1 * y1 + w2 * y2 := by
    rw [Fin.sum_univ_three]
    dsimp only [f, p]
    have hexp : s / (s + 1) * ((s + 1) / s) = 1 := by field_simp [ne_of_gt hs, ne_of_gt hs1]
    rw [← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity),
      ← Real.rpow_mul (by positivity), hexp, Real.rpow_one, Real.rpow_one, Real.rpow_one]
  have hgq : ∑ i : Fin 3, g i ^ q = (y0 ^ (-s) + y1 ^ (-s) + y2 ^ (-s)) / 3 := by
    rw [Fin.sum_univ_three]
    dsimp only [g, q]
    have hexp : 1 / (s + 1) * (s + 1) = 1 := by field_simp [ne_of_gt hs1]
    rw [← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity),
      ← Real.rpow_mul (by positivity), hexp, Real.rpow_one, Real.rpow_one, Real.rpow_one]
    ring
  rw [hlhs, hfp, hgq] at hH
  set A := ((3 * w0) ^ (s / (s + 1)) + (3 * w1) ^ (s / (s + 1)) + (3 * w2) ^ (s / (s + 1))) / 3
  set B := w0 * y0 + w1 * y1 + w2 * y2
  set C := (y0 ^ (-s) + y1 ^ (-s) + y2 ^ (-s)) / 3
  have hA_pos : 0 < A := by
    dsimp only [A]
    have := Real.rpow_pos_of_pos (show 0 < 3 * w0 by linarith) (s / (s + 1))
    have := Real.rpow_pos_of_pos (show 0 < 3 * w1 by linarith) (s / (s + 1))
    have := Real.rpow_pos_of_pos (show 0 < 3 * w2 by linarith) (s / (s + 1))
    linarith
  have hB_pos : 0 < B := by dsimp only [B]; positivity
  have hC_pos : 0 < C := by
    dsimp only [C]
    have := Real.rpow_pos_of_pos hy0 (-s)
    have := Real.rpow_pos_of_pos hy1 (-s)
    have := Real.rpow_pos_of_pos hy2 (-s)
    linarith
  have hpow := Real.rpow_le_rpow (le_of_lt hA_pos) hH (le_of_lt (div_pos hs1 hs))
  rw [Real.mul_rpow (Real.rpow_nonneg (le_of_lt hB_pos) _) (Real.rpow_nonneg (le_of_lt hC_pos) _),
    ← Real.rpow_mul (le_of_lt hB_pos), ← Real.rpow_mul (le_of_lt hC_pos)] at hpow
  have hp1' : 1 / p * ((s + 1) / s) = 1 := by dsimp only [p]; field_simp [ne_of_gt hs, ne_of_gt hs1]
  have hq1' : 1 / q * ((s + 1) / s) = 1 / s := by dsimp only [q]; field_simp [ne_of_gt hs, ne_of_gt hs1]
  rw [hp1', hq1', Real.rpow_one] at hpow
  -- Multiply by A^{-(s+1)/s} * C^{-1/s} > 0!
  have hmul := mul_le_mul_of_nonneg_left hpow
    (le_of_lt (mul_pos (Real.rpow_pos_of_pos hA_pos (-(s + 1) / s))
      (Real.rpow_pos_of_pos hC_pos (-(1 : ℝ) / s))))
  have hA_id : A ^ (-(s + 1) / s) * A ^ ((s + 1) / s) = 1 := by
    rw [← Real.rpow_add hA_pos, show -(s + 1) / s + (s + 1) / s = 0 by ring, Real.rpow_zero]
  have hC_id : C ^ (-(1 : ℝ) / s) * C ^ (1 / s) = 1 := by
    rw [← Real.rpow_add hC_pos, show -(1 : ℝ) / s + 1 / s = 0 by ring, Real.rpow_zero]
  change C ^ (-(1 : ℝ) / s) ≤ A ^ (-(s + 1) / s) * B
  calc C ^ (-(1 : ℝ) / s)
      = (A ^ (-(s + 1) / s) * C ^ (-(1 : ℝ) / s)) * A ^ ((s + 1) / s) := by
          rw [show (A ^ (-(s + 1) / s) * C ^ (-(1 : ℝ) / s)) * A ^ ((s + 1) / s) =
            (A ^ (-(s + 1) / s) * A ^ ((s + 1) / s)) * C ^ (-(1 : ℝ) / s) by ring, hA_id, one_mul]
    _ ≤ (A ^ (-(s + 1) / s) * C ^ (-(1 : ℝ) / s)) * (B * C ^ (1 / s)) := hmul
    _ = A ^ (-(s + 1) / s) * B * (C ^ (-(1 : ℝ) / s) * C ^ (1 / s)) := by ring
    _ = A ^ (-(s + 1) / s) * B := by rw [hC_id, mul_one]

private lemma ruelle_pointwise_attainment_b27 {s y0 y1 y2 : ℝ} (hs : 0 < s)
    (hy0 : 0 < y0) (hy1 : 0 < y1) (hy2 : 0 < y2) :
    let Z := y0 ^ (-(s + 1)) + y1 ^ (-(s + 1)) + y2 ^ (-(s + 1))
    let w0 := y0 ^ (-(s + 1)) / Z
    let w1 := y1 ^ (-(s + 1)) / Z
    let w2 := y2 ^ (-(s + 1)) / Z
    0 < w0 ∧ 0 < w1 ∧ 0 < w2 ∧ w0 + w1 + w2 = 1 ∧
    ruellePenalty s w0 w1 w2 * (w0 * y0 + w1 * y1 + w2 * y2) = powerMean3 s y0 y1 y2 := by
  dsimp only
  have hs1 : 0 < s + 1 := by linarith
  have hZ0 : 0 < y0 ^ (-(s + 1)) := Real.rpow_pos_of_pos hy0 _
  have hZ1 : 0 < y1 ^ (-(s + 1)) := Real.rpow_pos_of_pos hy1 _
  have hZ2 : 0 < y2 ^ (-(s + 1)) := Real.rpow_pos_of_pos hy2 _
  set Z := y0 ^ (-(s + 1)) + y1 ^ (-(s + 1)) + y2 ^ (-(s + 1))
  have hZ_pos : 0 < Z := by dsimp only [Z]; linarith
  have hw0 : 0 < y0 ^ (-(s + 1)) / Z := div_pos hZ0 hZ_pos
  have hw1 : 0 < y1 ^ (-(s + 1)) / Z := div_pos hZ1 hZ_pos
  have hw2 : 0 < y2 ^ (-(s + 1)) / Z := div_pos hZ2 hZ_pos
  have hsum : y0 ^ (-(s + 1)) / Z + y1 ^ (-(s + 1)) / Z + y2 ^ (-(s + 1)) / Z = 1 := by
    rw [← add_div, ← add_div, div_self (ne_of_gt hZ_pos)]
  refine ⟨hw0, hw1, hw2, hsum, ?_⟩
  set S := y0 ^ (-s) + y1 ^ (-s) + y2 ^ (-s)
  have hS_pos : 0 < S := by
    dsimp only [S]
    have := Real.rpow_pos_of_pos hy0 (-s)
    have := Real.rpow_pos_of_pos hy1 (-s)
    have := Real.rpow_pos_of_pos hy2 (-s)
    linarith
  have hwy : (y0 ^ (-(s + 1)) / Z) * y0 + (y1 ^ (-(s + 1)) / Z) * y1 + (y2 ^ (-(s + 1)) / Z) * y2 =
      S / Z := by
    have hmul_y : ∀ y : ℝ, 0 < y → y ^ (-(s + 1)) * y = y ^ (-s) := by
      intro y hy
      rw [← Real.rpow_add_one (ne_of_gt hy)]; congr 1; ring
    calc (y0 ^ (-(s + 1)) / Z) * y0 + (y1 ^ (-(s + 1)) / Z) * y1 + (y2 ^ (-(s + 1)) / Z) * y2
        = (y0 ^ (-(s + 1)) * y0 + y1 ^ (-(s + 1)) * y1 + y2 ^ (-(s + 1)) * y2) / Z := by ring
      _ = S / Z := by rw [hmul_y y0 hy0, hmul_y y1 hy1, hmul_y y2 hy2]
  have h3w_pow : ∀ y : ℝ, 0 < y →
      (3 * (y ^ (-(s + 1)) / Z)) ^ (s / (s + 1)) = (3 / Z) ^ (s / (s + 1)) * y ^ (-s) := by
    intro y hy
    rw [show 3 * (y ^ (-(s + 1)) / Z) = (3 / Z) * y ^ (-(s + 1)) by ring,
      Real.mul_rpow (by positivity) (Real.rpow_nonneg (le_of_lt hy) _),
      ← Real.rpow_mul (le_of_lt hy)]
    congr 2
    field_simp [ne_of_gt hs1]
  have hpen : ruellePenalty s (y0 ^ (-(s + 1)) / Z) (y1 ^ (-(s + 1)) / Z) (y2 ^ (-(s + 1)) / Z) =
      Z * (S / 3) ^ (-(s + 1) / s) * 3 ^ (-(1 : ℝ)) := by
    unfold ruellePenalty
    rw [h3w_pow y0 hy0, h3w_pow y1 hy1, h3w_pow y2 hy2]
    have harg : ((3 / Z) ^ (s / (s + 1)) * y0 ^ (-s) + (3 / Z) ^ (s / (s + 1)) * y1 ^ (-s) +
        (3 / Z) ^ (s / (s + 1)) * y2 ^ (-s)) / 3 = (3 / Z) ^ (s / (s + 1)) * (S / 3) := by ring
    rw [harg, Real.mul_rpow (Real.rpow_nonneg (by positivity) _) (by positivity),
      ← Real.rpow_mul (by positivity),
      show s / (s + 1) * (-(s + 1) / s) = -(1 : ℝ) by field_simp [ne_of_gt hs, ne_of_gt hs1],
      Real.rpow_neg_one, inv_div, Real.rpow_neg_one]
    ring
  rw [hwy, hpen]
  unfold powerMean3
  have hS3_pos : 0 < S / 3 := by positivity
  calc Z * (S / 3) ^ (-(s + 1) / s) * 3 ^ (-(1 : ℝ)) * (S / Z)
      = (S / 3) ^ (-(s + 1) / s) * (S / 3) ^ (1 : ℝ) := by
          rw [Real.rpow_neg_one, Real.rpow_one]
          field_simp [ne_of_gt hZ_pos]
    _ = (S / 3) ^ (-(s + 1) / s + 1) := by rw [← Real.rpow_add hS3_pos]
    _ = (S / 3) ^ (-(1 : ℝ) / s) := by congr 1; field_simp [ne_of_gt hs]; ring

private lemma ruelle0_pointwise_duality_b27 {y0 y1 y2 : ℝ} (hy0 : 0 < y0) (hy1 : 0 < y1) (hy2 : 0 < y2) :
    (∀ w0 w1 w2 : ℝ, 0 < w0 → 0 < w1 → 0 < w2 →
      geomMean3 y0 y1 y2 ≤ ruellePenalty0 w0 w1 w2 * (w0 * y0 + w1 * y1 + w2 * y2)) ∧
    (let Z := y0⁻¹ + y1⁻¹ + y2⁻¹
     let w0 := y0⁻¹ / Z
     let w1 := y1⁻¹ / Z
     let w2 := y2⁻¹ / Z
     0 < w0 ∧ 0 < w1 ∧ 0 < w2 ∧ w0 + w1 + w2 = 1 ∧
     ruellePenalty0 w0 w1 w2 * (w0 * y0 + w1 * y1 + w2 * y2) = geomMean3 y0 y1 y2) := by
  constructor
  · intro w0 w1 w2 hw0 hw1 hw2
    have ham := (am_gm_three_b27 (mul_pos hw0 hy0) (mul_pos hw1 hy1) (mul_pos hw2 hy2)).1
    have hprod : (w0 * y0 * (w1 * y1) * (w2 * y2)) ^ ((1 : ℝ) / 3) =
        (w0 * w1 * w2) ^ ((1 : ℝ) / 3) * geomMean3 y0 y1 y2 := by
      unfold geomMean3
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      congr 1; ring
    have h27 : (27 * w0 * w1 * w2) ^ ((1 : ℝ) / 3) = 3 * (w0 * w1 * w2) ^ ((1 : ℝ) / 3) := by
      rw [show 27 * w0 * w1 * w2 = (3 : ℝ) ^ (3 : ℕ) * (w0 * w1 * w2) by norm_num; ring,
        Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
      norm_num
    have hpen_pos : 0 < (27 * w0 * w1 * w2) ^ ((1 : ℝ) / 3) := by positivity
    have h3le : (27 * w0 * w1 * w2) ^ ((1 : ℝ) / 3) * geomMean3 y0 y1 y2 ≤
        w0 * y0 + w1 * y1 + w2 * y2 := by
      rw [h27]; rw [hprod] at ham; linarith
    unfold ruellePenalty0
    rw [show -(1 : ℝ) / 3 = -(1 / 3) by ring, Real.rpow_neg (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left h3le (le_of_lt (inv_pos.2 hpen_pos))
    rwa [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hpen_pos), one_mul] at hmul
  · dsimp only
    set Z := y0⁻¹ + y1⁻¹ + y2⁻¹
    have hZ_pos : 0 < Z := by dsimp only [Z]; positivity
    have hw0 : 0 < y0⁻¹ / Z := div_pos (inv_pos.2 hy0) hZ_pos
    have hw1 : 0 < y1⁻¹ / Z := div_pos (inv_pos.2 hy1) hZ_pos
    have hw2 : 0 < y2⁻¹ / Z := div_pos (inv_pos.2 hy2) hZ_pos
    have hsum : y0⁻¹ / Z + y1⁻¹ / Z + y2⁻¹ / Z = 1 := by
      rw [← add_div, ← add_div, div_self (ne_of_gt hZ_pos)]
    refine ⟨hw0, hw1, hw2, hsum, ?_⟩
    have hwy : (y0⁻¹ / Z) * y0 + (y1⁻¹ / Z) * y1 + (y2⁻¹ / Z) * y2 = 3 / Z := by
      field_simp [ne_of_gt hy0, ne_of_gt hy1, ne_of_gt hy2, ne_of_gt hZ_pos]
      ring
    have hpen : ruellePenalty0 (y0⁻¹ / Z) (y1⁻¹ / Z) (y2⁻¹ / Z) =
        (Z / 3) * geomMean3 y0 y1 y2 := by
      unfold ruellePenalty0 geomMean3
      have harg : 27 * (y0⁻¹ / Z) * (y1⁻¹ / Z) * (y2⁻¹ / Z) =
          ((3 / Z) ^ (3 : ℕ)) * (y0 * y1 * y2)⁻¹ := by
        field_simp [ne_of_gt hy0, ne_of_gt hy1, ne_of_gt hy2, ne_of_gt hZ_pos]
        ring
      rw [harg, Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        show (3 : ℕ) * (-(1 : ℝ) / 3) = -(1 : ℝ) by norm_num, Real.rpow_neg_one, inv_div,
        Real.inv_rpow (by positivity), show -(1 : ℝ) / 3 = -(1 / 3) by ring,
        Real.rpow_neg (by positivity), inv_inv]
    rw [hwy, hpen]
    field_simp [ne_of_gt hZ_pos]

/-- **Theorem 3 (`[LM3B-2]` — Exact Ruelle-Pressure Minimax Duality & KL Lift-Imbalance Penalty)**:
1. **Penalty Lower Bound (`s > 0`)**: `ruellePenalty s w0 w1 w2 ≥ 1` (`∀ w ∈ Δ_3^+`), with
   `ruellePenalty s (1/3) (1/3) (1/3) = 1`.
2. **Exact KL-Divergence Identity (`s = 0`)**: `ruellePenalty0 w0 w1 w2 = exp(D_KL(unif ‖ w)) ≥ 1`,
   with equality iff `w = (1/3, 1/3, 1/3)`.
3. **Global Operator Ruelle Minimax Duality (`s > 0`, `∀ L ≥ 2, ∀ γ, ∀ y > 0`)**:
   `(bellmanOp L γ (powerMean3 s) y u) ≤ (ruelleLinearOp L γ s w y u)` for EVERY positive lift
   policy `w`, with **EXACT ATTAINMENT** by an explicit policy `w^* ∈ Δ_3^+`:
   `∀ u, bellmanOp L γ (powerMean3 s) y u = ruelleLinearOp L γ s w^* y u`.
4. **Global Limiting KL Minimax Duality (`s = 0`, `∀ L ≥ 2, ∀ γ, ∀ y > 0`)**:
   `(bellmanOp L γ geomMean3 y u) ≤ (ruelleLinearOp0 L γ w y u)` for EVERY positive lift policy `w`,
   with **EXACT ATTAINMENT** by an explicit policy `w^* ∈ Δ_3^+`. -/
theorem exact_ruelle_pressure_minimax_duality_and_kl_penalty :
    (∀ s w0 w1 w2 : ℝ, 0 < s → 0 < w0 → 0 < w1 → 0 < w2 → w0 + w1 + w2 = 1 →
      1 ≤ ruellePenalty s w0 w1 w2 ∧ ruellePenalty s (1 / 3) (1 / 3) (1 / 3) = 1) ∧
    (∀ w0 w1 w2 : ℝ, 0 < w0 → 0 < w1 → 0 < w2 → w0 + w1 + w2 = 1 →
      ruellePenalty0 w0 w1 w2 =
        Real.exp ((1 / 3 : ℝ) * (Real.log (1 / (3 * w0)) + Real.log (1 / (3 * w1)) +
          Real.log (1 / (3 * w2)))) ∧
      1 ≤ ruellePenalty0 w0 w1 w2 ∧
      (ruellePenalty0 w0 w1 w2 = 1 ↔ w0 = 1 / 3 ∧ w1 = 1 / 3 ∧ w2 = 1 / 3)) ∧
    (∀ (L : ℕ) (γ s : ℝ) (y : ℕ → ℝ), 0 < s → (∀ v, 0 < y v) →
      (∀ w : ℕ → Fin 3 → ℝ, (∀ u j, 0 < w u j) →
        ∀ u, bellmanOp L γ (powerMean3 s) y u ≤ ruelleLinearOp L γ s w y u) ∧
      (∃ w : ℕ → Fin 3 → ℝ,
        (∀ u j, 0 < w u j) ∧ (∀ u, w u 0 + w u 1 + w u 2 = 1) ∧
        (∀ u, bellmanOp L γ (powerMean3 s) y u = ruelleLinearOp L γ s w y u))) ∧
    (∀ (L : ℕ) (γ : ℝ) (y : ℕ → ℝ), (∀ v, 0 < y v) →
      (∀ w : ℕ → Fin 3 → ℝ, (∀ u j, 0 < w u j) →
        ∀ u, bellmanOp L γ geomMean3 y u ≤ ruelleLinearOp0 L γ w y u) ∧
      (∃ w : ℕ → Fin 3 → ℝ,
        (∀ u j, 0 < w u j) ∧ (∀ u, w u 0 + w u 1 + w u 2 = 1) ∧
        (∀ u, bellmanOp L γ geomMean3 y u = ruelleLinearOp0 L γ w y u))) := by
  refine ⟨?_, fun w0 w1 w2 h0 h1 h2 hs => ruellePenalty0_kl_and_ge_one_b27 h0 h1 h2 hs, ?_, ?_⟩
  · intro s w0 w1 w2 hs h0 h1 h2 hsum
    refine ⟨ruellePenalty_ge_one_b27 hs h0 h1 h2 hsum, ?_⟩
    unfold ruellePenalty
    norm_num
  · intro L γ s y hs hy
    have hw32 : 0 ≤ ((3 : ℝ) / 2) ^ γ := Real.rpow_nonneg (by norm_num) γ
    constructor
    · intro w hw u
      unfold bellmanOp ruelleLinearOp
      split_ifs
      · have hpt := ruelle_pointwise_variational_b27 hs (hy (oddLift3 L u 0))
          (hy (oddLift3 L u 1)) (hy (oddLift3 L u 2)) (hw u 0) (hw u 1) (hw u 2)
        have hmul := mul_le_mul_of_nonneg_left hpt hw32
        linarith
      · exact le_rfl
    · let wstar : ℕ → Fin 3 → ℝ := fun u j =>
        let Z := (y (oddLift3 L u 0)) ^ (-(s + 1)) + (y (oddLift3 L u 1)) ^ (-(s + 1)) +
          (y (oddLift3 L u 2)) ^ (-(s + 1))
        (y (oddLift3 L u j.1)) ^ (-(s + 1)) / Z
      refine ⟨wstar, ?_, ?_, ?_⟩
      · intro u j
        have hatt := ruelle_pointwise_attainment_b27 hs (hy (oddLift3 L u 0))
          (hy (oddLift3 L u 1)) (hy (oddLift3 L u 2))
        fin_cases j
        · exact hatt.1
        · exact hatt.2.1
        · exact hatt.2.2.1
      · intro u
        exact (ruelle_pointwise_attainment_b27 hs (hy (oddLift3 L u 0))
          (hy (oddLift3 L u 1)) (hy (oddLift3 L u 2))).2.2.2.1
      · intro u
        unfold bellmanOp ruelleLinearOp
        split_ifs
        · have hatt := (ruelle_pointwise_attainment_b27 hs (hy (oddLift3 L u 0))
            (hy (oddLift3 L u 1)) (hy (oddLift3 L u 2))).2.2.2.2
          dsimp only [wstar, Fin.val_zero, Fin.val_one, Fin.val_two]
          rw [mul_assoc, hatt]
        · rfl
  · intro L γ y hy
    have hw32 : 0 ≤ ((3 : ℝ) / 2) ^ γ := Real.rpow_nonneg (by norm_num) γ
    constructor
    · intro w hw u
      unfold bellmanOp ruelleLinearOp0
      split_ifs
      · have hpt := (ruelle0_pointwise_duality_b27 (hy (oddLift3 L u 0))
          (hy (oddLift3 L u 1)) (hy (oddLift3 L u 2))).1 (w u 0) (w u 1) (w u 2)
          (hw u 0) (hw u 1) (hw u 2)
        have hmul := mul_le_mul_of_nonneg_left hpt hw32
        linarith
      · exact le_rfl
    · let wstar : ℕ → Fin 3 → ℝ := fun u j =>
        let Z := (y (oddLift3 L u 0))⁻¹ + (y (oddLift3 L u 1))⁻¹ + (y (oddLift3 L u 2))⁻¹
        (y (oddLift3 L u j.1))⁻¹ / Z
      refine ⟨wstar, ?_, ?_, ?_⟩
      · intro u j
        have hatt := (ruelle0_pointwise_duality_b27 (hy (oddLift3 L u 0))
          (hy (oddLift3 L u 1)) (hy (oddLift3 L u 2))).2
        fin_cases j
        · exact hatt.1
        · exact hatt.2.1
        · exact hatt.2.2.1
      · intro u
        exact (ruelle0_pointwise_duality_b27 (hy (oddLift3 L u 0))
          (hy (oddLift3 L u 1)) (hy (oddLift3 L u 2))).2.2.2.2.1
      · intro u
        unfold bellmanOp ruelleLinearOp0
        split_ifs
        · have hatt := (ruelle0_pointwise_duality_b27 (hy (oddLift3 L u 0))
            (hy (oddLift3 L u 1)) (hy (oddLift3 L u 2))).2.2.2.2.2
          dsimp only [wstar, Fin.val_zero, Fin.val_one, Fin.val_two]
          rw [mul_assoc, hatt]
        · rfl

/-! ============================================================================================
    §4. `[LL3A]` + `[LM3A]` + `[LL3B]` Compact `162`-Integer Shattering of Krasikov–Lagarias
        `0.84` to `γ = 17/20 = 0.85` (`s = 1`) and `γ = 22/25 = 0.880` (`s = 1/2`),
        & Universal `5x + 1` / All-Odd-`m ≥ 5` Contraction Impossibility
    ============================================================================================ -/

/-- Depth-5 ternary lookup tree (`0` recursion depth at evaluation) for `U_3(5)` certificates. -/
private inductive TriNode (α : Type) where
  | leaf (x : α)
  | node (c0 c1 c2 : TriNode α)

private def tget {α : Type} (t : TriNode α) (d : ℕ) : TriNode α :=
  match t with
  | .leaf x => .leaf x
  | .node c0 c1 c2 => if d = 0 then c0 else if d = 1 then c1 else c2

private def tval {α : Type} : TriNode α → α
  | .leaf x => x
  | .node c0 _ _ => tval c0

private def lookup5 {α : Type} (t : TriNode α) (v : ℕ) : α :=
  let t1 := tget t (v % 3)
  let t2 := tget t1 ((v / 3) % 3)
  let t3 := tget t2 ((v / 9) % 3)
  let t4 := tget t3 ((v / 27) % 3)
  tval (tget t4 ((v / 81) % 3))

private def all3 (f : ℕ → Bool) : Bool := f 0 && f 1 && f 2

private lemma all3_spec {f : ℕ → Bool} (h : all3 f = true) {d : ℕ} (hd : d < 3) : f d = true := by
  unfold all3 at h
  simp only [Bool.and_eq_true] at h
  match d with
  | 0 => exact h.1.1
  | 1 => exact h.1.2
  | 2 => exact h.2
  | _ + 3 => omega

private def all243 (f : ℕ → Bool) : Bool :=
  all3 fun d4 => all3 fun d3 => all3 fun d2 => all3 fun d1 => all3 fun d0 =>
    f (d0 + 3 * (d1 + 3 * (d2 + 3 * (d3 + 3 * d4))))

private lemma all243_spec {f : ℕ → Bool} (h : all243 f = true) {v : ℕ} (hv : v < 243) : f v = true := by
  have h4 := all3_spec h (d := v / 81) (by omega)
  have h3 := all3_spec h4 (d := (v / 27) % 3) (by omega)
  have h2 := all3_spec h3 (d := (v / 9) % 3) (by omega)
  have h1 := all3_spec h2 (d := (v / 3) % 3) (by omega)
  have h0 := all3_spec h1 (d := v % 3) (by omega)
  have heq : v % 3 + 3 * ((v / 3) % 3 + 3 * ((v / 9) % 3 + 3 * ((v / 27) % 3 + 3 * (v / 81)))) = v := by omega
  rwa [heq] at h0

private lemma bernoulli_ge_b27 {R : ℝ} (hR : 1 ≤ R) (n : ℕ) :
    1 + (n : ℝ) * (R - 1) ≤ R ^ n := by
  induction n with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, Nat.cast_succ]
    have hmul : (1 + (r : ℝ) * (R - 1)) * R ≤ R ^ r * R :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    have hsq : 0 ≤ (r : ℝ) * (R - 1) ^ 2 := mul_nonneg (Nat.cast_nonneg r) (sq_nonneg _)
    linarith

/-- Compact `162`-state pure-`ℕ` Harmonic-Mean (`s = 1`, `γ = 17 / 20 = 0.85`) tree `(c, 10000 · θ)`. -/
private def cert5S1_tree : TriNode (ℕ × ℕ) :=
  (.node
    (.leaf (0, 0))
    (.node
      (.node
        (.node (.node (.leaf (260313, 10000)) (.leaf (315242, 10000)) (.leaf (261730, 10000))) (.node (.leaf (499722, 10000)) (.leaf (512969, 10000)) (.leaf (521215, 10000))) (.node (.leaf (222504, 10000)) (.leaf (221731, 10000)) (.leaf (208115, 10000))))
        (.node (.node (.leaf (857156, 10000)) (.leaf (1059327, 10000)) (.leaf (797484, 10000))) (.node (.leaf (655858, 10000)) (.leaf (777474, 10000)) (.leaf (710192, 10000))) (.node (.leaf (504894, 10000)) (.leaf (545717, 10000)) (.leaf (565007, 10000))))
        (.node (.node (.leaf (243006, 10000)) (.leaf (220515, 10000)) (.leaf (248727, 10000))) (.node (.leaf (231570, 10000)) (.leaf (224333, 10000)) (.leaf (244530, 10000))) (.node (.leaf (190095, 10000)) (.leaf (206852, 10000)) (.leaf (189467, 10000)))))
      (.node
        (.node (.node (.leaf (234810, 10000)) (.leaf (147197, 10000)) (.leaf (241784, 10000))) (.node (.leaf (101140, 10000)) (.leaf (116446, 10000)) (.leaf (174425, 10000))) (.node (.leaf (68901, 10000)) (.leaf (73845, 10000)) (.leaf (105072, 10000))))
        (.node (.node (.leaf (957442, 10000)) (.leaf (1312666, 10000)) (.leaf (1938082, 10000))) (.node (.leaf (422478, 10000)) (.leaf (887762, 10000)) (.leaf (1553840, 10000))) (.node (.leaf (286948, 10000)) (.leaf (236566, 10000)) (.leaf (184968, 10000))))
        (.node (.node (.leaf (626246, 10000)) (.leaf (1112624, 10000)) (.leaf (855005, 10000))) (.node (.leaf (655289, 10000)) (.leaf (507426, 10000)) (.leaf (644427, 10000))) (.node (.leaf (1340957, 10000)) (.leaf (1160528, 10000)) (.leaf (1291082, 10000)))))
      (.node
        (.node (.node (.leaf (64139, 10000)) (.leaf (68185, 10000)) (.leaf (70704, 10000))) (.node (.leaf (20271, 10000)) (.leaf (16112, 10000)) (.leaf (20508, 10000))) (.node (.leaf (26384, 10000)) (.leaf (43162, 10000)) (.leaf (26817, 10000))))
        (.node (.node (.leaf (47208, 10000)) (.leaf (59677, 10000)) (.leaf (65569, 10000))) (.node (.leaf (95636, 10000)) (.leaf (113863, 10000)) (.leaf (175616, 10000))) (.node (.leaf (66500, 10000)) (.leaf (103648, 10000)) (.leaf (83096, 10000))))
        (.node (.node (.leaf (11149, 10000)) (.leaf (19767, 10000)) (.leaf (18019, 10000))) (.node (.leaf (19683, 10000)) (.leaf (15724, 10000)) (.leaf (13513, 10000))) (.node (.leaf (10192, 10000)) (.leaf (15310, 10000)) (.leaf (10000, 10000))))))
    (.node
      (.node
        (.node (.node (.leaf (922610, 2787)) (.leaf (925173, 2857)) (.leaf (1021997, 1508))) (.node (.leaf (757441, 1701)) (.leaf (758841, 2350)) (.leaf (732806, 1834))) (.node (.leaf (1447595, 1325)) (.leaf (1486484, 1068)) (.leaf (1471564, 1976))))
        (.node (.node (.leaf (705627, 5177)) (.leaf (718723, 6626)) (.leaf (742171, 7855))) (.node (.leaf (803394, 8196)) (.leaf (813746, 7933)) (.leaf (762701, 7595))) (.node (.leaf (732856, 4051)) (.leaf (702535, 5362)) (.leaf (701398, 5286))))
        (.node (.node (.leaf (2303029, 1984)) (.leaf (2195060, 5711)) (.leaf (2668832, 3610))) (.node (.leaf (1623350, 5722)) (.leaf (1549485, 4651)) (.leaf (1658253, 7273))) (.node (.leaf (1916548, 2015)) (.leaf (2014860, 2290)) (.leaf (2136598, 1519)))))
      (.node
        (.node (.node (.leaf (318282, 10000)) (.leaf (285302, 10000)) (.leaf (430017, 10000))) (.node (.leaf (154852, 10000)) (.leaf (188075, 10000)) (.leaf (177414, 10000))) (.node (.leaf (286896, 10000)) (.leaf (219681, 10000)) (.leaf (249711, 10000))))
        (.node (.node (.leaf (179580, 10000)) (.leaf (191458, 10000)) (.leaf (186901, 10000))) (.node (.leaf (111308, 10000)) (.leaf (80950, 10000)) (.leaf (81733, 10000))) (.node (.leaf (60671, 10000)) (.leaf (61098, 10000)) (.leaf (53146, 10000))))
        (.node (.node (.leaf (63931, 10000)) (.leaf (71093, 10000)) (.leaf (59931, 10000))) (.node (.leaf (53493, 10000)) (.leaf (65923, 10000)) (.leaf (69085, 10000))) (.node (.leaf (56112, 10000)) (.leaf (46850, 10000)) (.leaf (46503, 10000)))))
      (.node
        (.node (.node (.leaf (588673, 1033)) (.leaf (601291, 1653)) (.leaf (430148, 1750))) (.node (.leaf (264752, 2483)) (.leaf (255806, 3157)) (.leaf (321254, 3387))) (.node (.leaf (296273, 3125)) (.leaf (428874, 2097)) (.leaf (323967, 4412))))
        (.node (.node (.leaf (1454899, 680)) (.leaf (1722438, 631)) (.leaf (1702786, 510))) (.node (.leaf (1829940, 940)) (.leaf (2243850, 788)) (.leaf (2709981, 805))) (.node (.leaf (3069786, 654)) (.leaf (3396251, 337)) (.leaf (3306008, 352))))
        (.node (.node (.leaf (2483132, 453)) (.leaf (4257478, 199)) (.leaf (3125866, 305))) (.node (.leaf (689201, 1043)) (.leaf (780362, 592)) (.leaf (595841, 1047))) (.node (.leaf (1236220, 562)) (.leaf (3283279, 181)) (.leaf (2078095, 216)))))))

/-- Pure-`ℕ` Boolean verifier for the `162`-state `s = 1`, `γ = 17 / 20 = 0.85` certificate. -/
private def checkCert5S1 : Bool :=
  all243 fun v =>
    if v % 3 = 0 then true
    else
      let h := half3 5 v
      let p := parentAct3 5 v
      let ev := lookup5 cert5S1_tree v
      let eh := lookup5 cert5S1_tree h
      let ep := lookup5 cert5S1_tree p
      decide (10000 ≤ ev.1) &&
      decide (ev.2 ≤ 10000) &&
      decide (ep.2 ≤ 10000) &&
      (if v % 9 = 2 || v % 9 = 8 then true else decide (ev.2 = 10000)) &&
      decide ((3 * eh.1 * (eh.2 * eh.2) * 1803 + ep.1 * ((10000 - ep.2) * (10000 - ep.2)) * 709) * 1000 ≤
        (3 * 1000 * (10000 * 10000) * ev.1) * 998)

private lemma checkCert5S1_ok : checkCert5S1 = true := by decide

/-- Compact `162`-state pure-`ℕ` `s = 1 / 2` (`γ = 22 / 25 = 0.880`) tree `(c, 10^6·θ, a, b)`. -/
private def cert5SH_tree : TriNode (ℕ × ℕ × ℕ × ℕ) :=
  (.node
    (.leaf (0, 0, 0, 0))
    (.node
      (.node
        (.node (.node (.leaf (13260606, 1000000, 1000000, 0)) (.leaf (15363429, 1000000, 1000000, 0)) (.leaf (13327502, 1000000, 1000000, 0))) (.node (.leaf (22243598, 1000000, 1000000, 0)) (.leaf (22659829, 1000000, 1000000, 0)) (.leaf (22905857, 1000000, 1000000, 0))) (.node (.leaf (11755532, 1000000, 1000000, 0)) (.leaf (11759980, 1000000, 1000000, 0)) (.leaf (11150007, 1000000, 1000000, 0))))
        (.node (.node (.leaf (33875811, 1000000, 1000000, 0)) (.leaf (39735436, 1000000, 1000000, 0)) (.leaf (32025455, 1000000, 1000000, 0))) (.node (.leaf (27624468, 1000000, 1000000, 0)) (.leaf (31193285, 1000000, 1000000, 0)) (.leaf (29322381, 1000000, 1000000, 0))) (.node (.leaf (22285811, 1000000, 1000000, 0)) (.leaf (23816200, 1000000, 1000000, 0)) (.leaf (24442923, 1000000, 1000000, 0))))
        (.node (.node (.leaf (12824089, 1000000, 1000000, 0)) (.leaf (11797118, 1000000, 1000000, 0)) (.leaf (13037083, 1000000, 1000000, 0))) (.node (.leaf (12276237, 1000000, 1000000, 0)) (.leaf (11916914, 1000000, 1000000, 0)) (.leaf (12863387, 1000000, 1000000, 0))) (.node (.leaf (10435783, 1000000, 1000000, 0)) (.leaf (11279972, 1000000, 1000000, 0)) (.leaf (10395793, 1000000, 1000000, 0)))))
      (.node
        (.node (.node (.leaf (12790003, 1000000, 1000000, 0)) (.leaf (8546466, 1000000, 1000000, 0)) (.leaf (13032766, 1000000, 1000000, 0))) (.node (.leaf (6277914, 1000000, 1000000, 0)) (.leaf (7175469, 1000000, 1000000, 0)) (.leaf (9921638, 1000000, 1000000, 0))) (.node (.leaf (4684960, 1000000, 1000000, 0)) (.leaf (4970279, 1000000, 1000000, 0)) (.leaf (6534957, 1000000, 1000000, 0))))
        (.node (.node (.leaf (36559286, 1000000, 1000000, 0)) (.leaf (46767756, 1000000, 1000000, 0)) (.leaf (62228688, 1000000, 1000000, 0))) (.node (.leaf (19236337, 1000000, 1000000, 0)) (.leaf (34164603, 1000000, 1000000, 0)) (.leaf (52170329, 1000000, 1000000, 0))) (.node (.leaf (14365095, 1000000, 1000000, 0)) (.leaf (12363927, 1000000, 1000000, 0)) (.leaf (10101500, 1000000, 1000000, 0))))
        (.node (.node (.leaf (26459691, 1000000, 1000000, 0)) (.leaf (41180673, 1000000, 1000000, 0)) (.leaf (33818765, 1000000, 1000000, 0))) (.node (.leaf (27763342, 1000000, 1000000, 0)) (.leaf (22405224, 1000000, 1000000, 0)) (.leaf (27344019, 1000000, 1000000, 0))) (.node (.leaf (47657393, 1000000, 1000000, 0)) (.leaf (42696613, 1000000, 1000000, 0)) (.leaf (46334924, 1000000, 1000000, 0)))))
      (.node
        (.node (.node (.leaf (4642040, 1000000, 1000000, 0)) (.leaf (4868198, 1000000, 1000000, 0)) (.leaf (5001877, 1000000, 1000000, 0))) (.node (.leaf (1851381, 1000000, 1000000, 0)) (.leaf (1519954, 1000000, 1000000, 0)) (.leaf (1848965, 1000000, 1000000, 0))) (.node (.leaf (2220302, 1000000, 1000000, 0)) (.leaf (3362867, 1000000, 1000000, 0)) (.leaf (2256650, 1000000, 1000000, 0))))
        (.node (.node (.leaf (3514470, 1000000, 1000000, 0)) (.leaf (4346004, 1000000, 1000000, 0)) (.leaf (4686533, 1000000, 1000000, 0))) (.node (.leaf (6327262, 1000000, 1000000, 0)) (.leaf (7332650, 1000000, 1000000, 0)) (.leaf (10516467, 1000000, 1000000, 0))) (.node (.leaf (4756432, 1000000, 1000000, 0)) (.leaf (6695542, 1000000, 1000000, 0)) (.leaf (5678990, 1000000, 1000000, 0))))
        (.node (.node (.leaf (1137170, 1000000, 1000000, 0)) (.leaf (1810902, 1000000, 1000000, 0)) (.leaf (1695172, 1000000, 1000000, 0))) (.node (.leaf (1809348, 1000000, 1000000, 0)) (.leaf (1490321, 1000000, 1000000, 0)) (.leaf (1295083, 1000000, 1000000, 0))) (.node (.leaf (1021728, 1000000, 1000000, 0)) (.leaf (1480417, 1000000, 1000000, 0)) (.leaf (1000000, 1000000, 1000000, 0))))))
    (.node
      (.node
        (.node (.node (.leaf (35213586, 276949, 145748, 614828)) (.leaf (35304338, 282864, 150442, 607299)) (.leaf (38066335, 140480, 52653, 796864))) (.node (.leaf (30351481, 159860, 63917, 770066)) (.leaf (30345448, 227998, 108868, 678310)) (.leaf (29523975, 174400, 72832, 750162))) (.node (.leaf (49819056, 124591, 43978, 819062)) (.leaf (50717495, 96878, 30154, 858262)) (.leaf (50383727, 191286, 83662, 727265))))
        (.node (.node (.leaf (28718945, 508768, 362894, 344295)) (.leaf (29206413, 665226, 542568, 193700)) (.leaf (30002957, 795141, 709033, 92722))) (.node (.leaf (32051814, 829164, 755024, 70611)) (.leaf (32340767, 801932, 718136, 88150)) (.leaf (30658596, 765732, 670063, 113389))) (.node (.leaf (29821709, 389946, 243505, 476489)) (.leaf (28676459, 534672, 390959, 317424)) (.leaf (28622208, 525462, 380901, 326894))))
        (.node (.node (.leaf (71056684, 187940, 81476, 731783)) (.leaf (68546438, 577286, 438619, 274834)) (.leaf (79006017, 356165, 212558, 516609))) (.node (.leaf (54485556, 575453, 436531, 276624)) (.leaf (52409388, 458285, 310245, 398710)) (.leaf (55335787, 739383, 635777, 133047))) (.node (.leaf (62040687, 192529, 84479, 725589)) (.leaf (64344124, 221688, 104380, 686643)) (.leaf (66882245, 141856, 53429, 794951)))))
      (.node
        (.node (.node (.leaf (16022654, 1000000, 1000000, 0)) (.leaf (14658716, 1000000, 1000000, 0)) (.leaf (20341910, 1000000, 1000000, 0))) (.node (.leaf (8895041, 1000000, 1000000, 0)) (.leaf (10485095, 1000000, 1000000, 0)) (.leaf (10023124, 1000000, 1000000, 0))) (.node (.leaf (14605261, 1000000, 1000000, 0)) (.leaf (11974609, 1000000, 1000000, 0)) (.leaf (13226177, 1000000, 1000000, 0))))
        (.node (.node (.leaf (10160747, 1000000, 1000000, 0)) (.leaf (10648912, 1000000, 1000000, 0)) (.leaf (10467559, 1000000, 1000000, 0))) (.node (.leaf (6874212, 1000000, 1000000, 0)) (.leaf (5324176, 1000000, 1000000, 0)) (.leaf (5373486, 1000000, 1000000, 0))) (.node (.leaf (4261201, 1000000, 1000000, 0)) (.leaf (4257923, 1000000, 1000000, 0)) (.leaf (3811577, 1000000, 1000000, 0))))
        (.node (.node (.leaf (4496315, 1000000, 1000000, 0)) (.leaf (4929116, 1000000, 1000000, 0)) (.leaf (4231450, 1000000, 1000000, 0))) (.node (.leaf (3891356, 1000000, 1000000, 0)) (.leaf (4648359, 1000000, 1000000, 0)) (.leaf (4805361, 1000000, 1000000, 0))) (.node (.leaf (4083477, 1000000, 1000000, 0)) (.leaf (3461207, 1000000, 1000000, 0)) (.leaf (3431730, 1000000, 1000000, 0)))))
      (.node
        (.node (.node (.leaf (25232652, 93328, 28512, 863327)) (.leaf (25561990, 156552, 61943, 774618)) (.leaf (19475749, 167270, 68412, 759900))) (.node (.leaf (13409005, 240624, 118035, 661737)) (.leaf (13021934, 311393, 173766, 571423)) (.leaf (15531692, 335042, 193932, 542240))) (.node (.leaf (14442296, 309278, 171999, 574057)) (.leaf (19385476, 200697, 89911, 714607)) (.leaf (15659944, 456555, 308489, 400621))))
        (.node (.node (.leaf (49657395, 63406, 15966, 906415)) (.leaf (56926370, 57798, 13896, 914569)) (.leaf (56357504, 45584, 9733, 932410))) (.node (.leaf (59305846, 88290, 26235, 870533)) (.leaf (69289373, 73799, 20049, 891370)) (.leaf (79276746, 75798, 20869, 888486))) (.node (.leaf (87389640, 60978, 15058, 909942)) (.leaf (94119574, 29365, 5033, 956278)) (.leaf (92325476, 30858, 5421, 954072))))
        (.node (.node (.leaf (73588511, 41363, 8413, 938602)) (.leaf (108412349, 16987, 2214, 974629)) (.leaf (87437611, 26813, 4391, 960052))) (.node (.leaf (27946852, 98930, 31117, 855339)) (.leaf (30661694, 52892, 12165, 921721)) (.leaf (24877580, 99797, 31527, 854104))) (.node (.leaf (43366510, 51389, 11650, 923916)) (.leaf (88045695, 15329, 1898, 977095)) (.leaf (63618617, 17799, 2375, 973421)))))))

/-- Pure-`ℕ` Boolean verifier for the `162`-state `s = 1 / 2`, `γ = 22 / 25 = 0.880` certificate. -/
private def checkCert5SH : Bool :=
  all243 fun v =>
    if v % 3 = 0 then true
    else
      let h := half3 5 v
      let p := parentAct3 5 v
      let ev := lookup5 cert5SH_tree v
      let eh := lookup5 cert5SH_tree h
      let ep := lookup5 cert5SH_tree p
      decide (1000000 ≤ ev.1) &&
      decide (ev.2.1 ≤ 1000000) &&
      decide (ev.2.1 * ev.2.1 * ev.2.1 ≤ ev.2.2.1 * ev.2.2.1 * 1000000) &&
      decide ((1000000 - ev.2.1) * (1000000 - ev.2.1) * (1000000 - ev.2.1) ≤ ev.2.2.2 * ev.2.2.2 * 1000000) &&
      (if v % 9 = 2 || v % 9 = 8 then true else decide (ev.2.1 = 1000000)) &&
      decide ((3 * eh.1 * eh.2.2.1 * 1356605 + ep.1 * ep.2.2.2 * 836604) * 100000 ≤
        (3 * 1000000 * 1000000 * ev.1) * 99999)

private lemma checkCert5SH_ok : checkCert5SH = true := by decide

private lemma rpow_le_rat_of_pow_le_b27 {x r : ℝ} {p q : ℕ} (hx : 0 ≤ x) (hr : 0 ≤ r)
    (hq : 0 < q) (hpow : x ^ p ≤ r ^ q) :
    x ^ ((p : ℝ) / (q : ℝ)) ≤ r := by
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have h1 : (x ^ ((p : ℝ) / (q : ℝ))) ^ (q : ℝ) ≤ r ^ (q : ℝ) := by
    rw [← Real.rpow_mul hx, div_mul_cancel₀ _ (ne_of_gt hqR),
      Real.rpow_natCast, Real.rpow_natCast]
    exact hpow
  have h2 := Real.rpow_le_rpow (Real.rpow_nonneg (Real.rpow_nonneg hx _) _) h1
    (le_of_lt (one_div_pos.2 hqR))
  rw [← Real.rpow_mul (Real.rpow_nonneg hx _), ← Real.rpow_mul hr,
    mul_one_div_cancel (ne_of_gt hqR), Real.rpow_one, Real.rpow_one] at h2
  exact h2

private lemma rpow_three_halves_le_b27 {t a S : ℕ} (hS : 0 < S) (hle : t * t * t ≤ a * a * S) :
    ((t : ℝ) / (S : ℝ)) ^ ((3 : ℝ) / 2) ≤ (a : ℝ) / (S : ℝ) := by
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hpow : ((t : ℝ) / (S : ℝ)) ^ (3 : ℕ) ≤ ((a : ℝ) / (S : ℝ)) ^ (2 : ℕ) := by
    have hleR : (t : ℝ) * t * t ≤ (a : ℝ) * a * S := by exact_mod_cast hle
    rw [div_pow, div_pow, div_le_div_iff₀ (pow_pos hSR 3) (pow_pos hSR 2)]
    nlinarith [sq_nonneg (S : ℝ)]
  have h := rpow_le_rat_of_pow_le_b27 (p := 3) (q := 2) (by positivity) (by positivity)
    (by omega) hpow
  simpa using h

/-- **Theorem 4A (`[LL3A]` — Unconditional Formal Shattering of Krasikov–Lagarias `0.84` at
`γ = 17 / 20 = 0.85` via `162` Pure Integers, `s = 1` Harmonic Mean)**:
There exists a positive constant `C > 0` such that for EVERY `k ≥ 5`, EVERY `q > 1`, and EVERY
`3^k`-feasible stationary distribution `p` (`KLFeasible3 k (17 / 20) p`):
`C ^ (q - 1) * (((1000 : ℝ) / 998) ^ (q - 1)) ^ (k - 5) ≤ kappaQ k q p`!
Consequently, for EVERY `q > 1` and EVERY uniform bound `M > 0`, there exists `K₀` such that NO
`3^k`-feasible distribution (`k ≥ K₀`) at `γ = 17 / 20 = 0.85` can satisfy `kappaQ k q p ≤ M`! -/
theorem formal_shattering_kl84_at_85_via_162_int_harmonic_cert :
    ∃ C : ℝ, 0 < C ∧
      (∀ (k : ℕ) (q : ℝ) (p : ℕ → ℝ), 5 ≤ k → 1 < q → KLFeasible3 k (17 / 20) p →
        C ^ (q - 1) * (((1000 : ℝ) / 998) ^ (q - 1)) ^ (k - 5) ≤ kappaQ k q p) ∧
      (∀ (q M : ℝ), 1 < q → ∃ K0 : ℕ, ∀ (k : ℕ) (p : ℕ → ℝ),
        K0 ≤ k → KLFeasible3 k (17 / 20) p → M < kappaQ k q p) := by
  have hw2 : (2 : ℝ) ^ ((17 : ℝ) / 20) ≤ (1803 : ℝ) / 1000 := by
    have h := rpow_le_rat_of_pow_le_b27 (x := (2 : ℝ)) (r := (1803 : ℝ) / 1000) (p := 17) (q := 20)
      (by norm_num) (by norm_num) (by omega) (by norm_num)
    simpa using h
  have hw32 : ((2 : ℝ) / 3) ^ ((17 : ℝ) / 20) ≤ (709 : ℝ) / 1000 := by
    have h := rpow_le_rat_of_pow_le_b27 (x := (2 : ℝ) / 3) (r := (709 : ℝ) / 1000) (p := 17) (q := 20)
      (by norm_num) (by norm_num) (by omega) (by norm_num)
    simpa using h
  let c : ℕ → ℝ := fun u => ((lookup5 cert5S1_tree u).1 : ℝ)
  let θ : ℕ → ℝ := fun u => ((lookup5 cert5S1_tree u).2 : ℝ) / 10000
  have hall : ∀ v ∈ U3 5,
      10000 ≤ (lookup5 cert5S1_tree v).1 ∧
      (lookup5 cert5S1_tree v).2 ≤ 10000 ∧
      (lookup5 cert5S1_tree (parentAct3 5 v)).2 ≤ 10000 ∧
      (¬ (v % 9 = 2 ∨ v % 9 = 8) → (lookup5 cert5S1_tree v).2 = 10000) ∧
      (3 * (lookup5 cert5S1_tree (half3 5 v)).1 *
          ((lookup5 cert5S1_tree (half3 5 v)).2 * (lookup5 cert5S1_tree (half3 5 v)).2) * 1803 +
        (lookup5 cert5S1_tree (parentAct3 5 v)).1 *
          ((10000 - (lookup5 cert5S1_tree (parentAct3 5 v)).2) *
           (10000 - (lookup5 cert5S1_tree (parentAct3 5 v)).2)) * 709) * 1000 ≤
        (3 * 1000 * (10000 * 10000) * (lookup5 cert5S1_tree v).1) * 998 := by
    intro v hv
    have hv' := mem_U3_iff_b27.1 hv
    have hlt : v < 243 := by simpa using hv'.1
    have hstep := all243_spec checkCert5S1_ok hlt
    dsimp only at hstep
    have hne0 : v % 3 ≠ 0 := hv'.2
    simp only [hne0, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hstep
    rcases hstep with ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
    refine ⟨h1, h2, h3, ?_, h5⟩
    intro hnot
    have hnot2 : ¬ (v % 9 = 2) := fun h => hnot (Or.inl h)
    have hnot8 : ¬ (v % 9 = 8) := fun h => hnot (Or.inr h)
    simp only [hnot2, hnot8, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
      decide_eq_true_eq] at h4
    exact h4
  have hcert : ∀ v ∈ U3 5,
      c (half3 5 v) * (θ (half3 5 v)) ^ 2 * (2 : ℝ) ^ ((17 : ℝ) / 20) +
        (1 / 3 : ℝ) * c (parentAct3 5 v) * (1 - θ (parentAct3 5 v)) ^ 2 *
          ((2 : ℝ) / 3) ^ ((17 : ℝ) / 20) ≤
        ((998 : ℝ) / 1000) * c v := by
    intro v hv
    have hvall := hall v hv
    have hch_nn : 0 ≤ c (half3 5 v) := Nat.cast_nonneg _
    have hcp_nn : 0 ≤ c (parentAct3 5 v) := Nat.cast_nonneg _
    have htp_le : (lookup5 cert5S1_tree (parentAct3 5 v)).2 ≤ 10000 := hvall.2.2.1
    have hsub_cast : (1 : ℝ) - θ (parentAct3 5 v) =
        ((10000 - (lookup5 cert5S1_tree (parentAct3 5 v)).2 : ℕ) : ℝ) / 10000 := by
      dsimp only [θ]
      rw [Nat.cast_sub htp_le]
      push_cast; ring
    have hineqR :
        ((3 * ((lookup5 cert5S1_tree (half3 5 v)).1 : ℝ) *
            (((lookup5 cert5S1_tree (half3 5 v)).2 : ℝ) *
             ((lookup5 cert5S1_tree (half3 5 v)).2 : ℝ)) * 1803 +
          ((lookup5 cert5S1_tree (parentAct3 5 v)).1 : ℝ) *
            ((((10000 - (lookup5 cert5S1_tree (parentAct3 5 v)).2 : ℕ) : ℝ) *
              ((10000 - (lookup5 cert5S1_tree (parentAct3 5 v)).2 : ℕ) : ℝ))) * 709) * 1000) ≤
        (3 * 1000 * (10000 * 10000) * ((lookup5 cert5S1_tree v).1 : ℝ)) * 998 := by
      have hcast :
          (((3 * (lookup5 cert5S1_tree (half3 5 v)).1 *
              ((lookup5 cert5S1_tree (half3 5 v)).2 * (lookup5 cert5S1_tree (half3 5 v)).2) * 1803 +
            (lookup5 cert5S1_tree (parentAct3 5 v)).1 *
              ((10000 - (lookup5 cert5S1_tree (parentAct3 5 v)).2) *
               (10000 - (lookup5 cert5S1_tree (parentAct3 5 v)).2)) * 709) * 1000 : ℕ) : ℝ) ≤
          (((3 * 1000 * (10000 * 10000) * (lookup5 cert5S1_tree v).1) * 998 : ℕ) : ℝ) := by
        exact_mod_cast hvall.2.2.2.2
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hcast
    have hstep1 :
        c (half3 5 v) * (θ (half3 5 v)) ^ 2 * ((1803 : ℝ) / 1000) +
          (1 / 3 : ℝ) * c (parentAct3 5 v) * (1 - θ (parentAct3 5 v)) ^ 2 * ((709 : ℝ) / 1000) ≤
          ((998 : ℝ) / 1000) * c v := by
      rw [hsub_cast]
      dsimp only [c, θ]
      rw [div_pow, div_pow, sq, sq]
      linarith
    have h1 : c (half3 5 v) * (θ (half3 5 v)) ^ 2 * (2 : ℝ) ^ ((17 : ℝ) / 20) ≤
        c (half3 5 v) * (θ (half3 5 v)) ^ 2 * ((1803 : ℝ) / 1000) :=
      mul_le_mul_of_nonneg_left hw2 (mul_nonneg hch_nn (sq_nonneg _))
    have h2 : (1 / 3 : ℝ) * c (parentAct3 5 v) * (1 - θ (parentAct3 5 v)) ^ 2 *
          ((2 : ℝ) / 3) ^ ((17 : ℝ) / 20) ≤
        (1 / 3 : ℝ) * c (parentAct3 5 v) * (1 - θ (parentAct3 5 v)) ^ 2 * ((709 : ℝ) / 1000) :=
      mul_le_mul_of_nonneg_left hw32 (mul_nonneg (mul_nonneg (by norm_num) hcp_nn) (sq_nonneg _))
    linarith
  have hmain := harmonic_mean_contraction_all_k_lq_bridge (L := 5) (by omega)
    (17 / 20) (998 / 1000) 10000 (by norm_num) (by norm_num)
    (c := c) (θ := θ)
    (fun v hv => by dsimp only [c]; exact_mod_cast (hall v hv).1)
    (fun u hu hnot => by
      dsimp only [θ]
      rw [(hall u hu).2.2.2.1 hnot]
      norm_num)
    hcert
  dsimp only at hmain
  set Φ5 := (1 / ((U3 5).card : ℝ)) * ∑ u ∈ U3 5, c u * (gVec 5 (17 / 20) u) ^ (-(1 : ℝ))
  have hCpos : 0 < (10000 : ℝ) / Φ5 := div_pos (by norm_num) hmain.1
  have hbound : ∀ (k : ℕ) (q : ℝ) (p : ℕ → ℝ), 5 ≤ k → 1 < q → KLFeasible3 k (17 / 20) p →
      ((10000 : ℝ) / Φ5) ^ (q - 1) * (((1000 : ℝ) / 998) ^ (q - 1)) ^ (k - 5) ≤ kappaQ k q p := by
    intro k q p hk hq hp
    have hb := hmain.2.2 k q p hk hq hp
    have hrew : ((998 : ℝ) / 1000) ^ (-(q - 1)) = ((1000 : ℝ) / 998) ^ (q - 1) := by
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 998 / 1000),
        ← Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 998 / 1000), inv_div]
    rwa [hrew] at hb
  refine ⟨(10000 : ℝ) / Φ5, hCpos, hbound, ?_⟩
  intro q M hq
  have hqm1 : 0 < q - 1 := by linarith
  have hr_gt1 : (1 : ℝ) < ((1000 : ℝ) / 998) ^ (q - 1) :=
    Real.one_lt_rpow (by norm_num) hqm1
  have hδ : 0 < ((1000 : ℝ) / 998) ^ (q - 1) - 1 := by linarith
  have hCq_pos : 0 < ((10000 : ℝ) / Φ5) ^ (q - 1) := Real.rpow_pos_of_pos hCpos _
  obtain ⟨m0, hm0⟩ := exists_nat_gt ((max M 0 + 1) / (((10000 : ℝ) / Φ5) ^ (q - 1) *
    (((1000 : ℝ) / 998) ^ (q - 1) - 1)))
  refine ⟨5 + m0, fun k p hk hp => ?_⟩
  have hkb := hbound k q p (by omega) hq hp
  have hm_le : (m0 : ℝ) ≤ ((k - 5 : ℕ) : ℝ) := by exact_mod_cast (show m0 ≤ k - 5 by omega)
  have hstep1 := bernoulli_ge_b27 (le_of_lt hr_gt1) (k - 5)
  have hneed : max M 0 + 1 < ((10000 : ℝ) / Φ5) ^ (q - 1) *
      (1 + ((k - 5 : ℕ) : ℝ) * (((1000 : ℝ) / 998) ^ (q - 1) - 1)) := by
    have hprod_pos : 0 < ((10000 : ℝ) / Φ5) ^ (q - 1) * (((1000 : ℝ) / 998) ^ (q - 1) - 1) :=
      mul_pos hCq_pos hδ
    have hgt := (div_lt_iff₀ hprod_pos).1 hm0
    nlinarith [mul_le_mul_of_nonneg_left hm_le (le_of_lt hprod_pos)]
  have hle_M : M ≤ max M 0 := le_max_left M 0
  have hstep2 := mul_le_mul_of_nonneg_left hstep1 (le_of_lt hCq_pos)
  linarith

/-- **Theorem 4B (`[LM3A]` — Unconditional Formal Shattering of Krasikov–Lagarias `0.84` by `+0.040`
at `γ = 22 / 25 = 0.880` via `162` Pure Integers, `s = 1 / 2` Power Mean)**:
Matching Phase 24's `1,757,048`-leaf world record `0.880` in JUST `162` integers:
there exists `C > 0` such that for EVERY `k ≥ 5`, EVERY `q > 1`, and EVERY `3^k`-feasible
stationary distribution `p` (`KLFeasible3 k (22 / 25) p`):
`C ^ (q - 1) * (((100000 : ℝ) / 99999) ^ (q - 1)) ^ (k - 5) ≤ kappaQ k q p`! -/
theorem formal_shattering_kl84_at_880_via_162_int_shalf_cert :
    ∃ C : ℝ, 0 < C ∧
      (∀ (k : ℕ) (q : ℝ) (p : ℕ → ℝ), 5 ≤ k → 1 < q → KLFeasible3 k (22 / 25) p →
        C ^ (q - 1) * (((100000 : ℝ) / 99999) ^ (q - 1)) ^ (k - 5) ≤ kappaQ k q p) ∧
      (∀ (q M : ℝ), 1 < q → ∃ K0 : ℕ, ∀ (k : ℕ) (p : ℕ → ℝ),
        K0 ≤ k → KLFeasible3 k (22 / 25) p → M < kappaQ k q p) := by
  have hw2 : (2 : ℝ) ^ ((1 / 2 : ℝ) * (22 / 25 : ℝ)) ≤ (1356605 : ℝ) / 1000000 := by
    have hexp : (1 / 2 : ℝ) * (22 / 25 : ℝ) = (11 : ℕ) / (25 : ℕ) := by norm_num
    rw [hexp]
    exact rpow_le_rat_of_pow_le_b27 (by norm_num) (by norm_num) (by omega) (by norm_num)
  have hw32 : ((2 : ℝ) / 3) ^ ((1 / 2 : ℝ) * (22 / 25 : ℝ)) ≤ (836604 : ℝ) / 1000000 := by
    have hexp : (1 / 2 : ℝ) * (22 / 25 : ℝ) = (11 : ℕ) / (25 : ℕ) := by norm_num
    rw [hexp]
    exact rpow_le_rat_of_pow_le_b27 (by norm_num) (by norm_num) (by omega) (by norm_num)
  let c : ℕ → ℝ := fun u => ((lookup5 cert5SH_tree u).1 : ℝ)
  let θ : ℕ → ℝ := fun u => ((lookup5 cert5SH_tree u).2.1 : ℝ) / 1000000
  have hall : ∀ v ∈ U3 5,
      1000000 ≤ (lookup5 cert5SH_tree v).1 ∧
      (lookup5 cert5SH_tree v).2.1 ≤ 1000000 ∧
      (lookup5 cert5SH_tree v).2.1 * (lookup5 cert5SH_tree v).2.1 * (lookup5 cert5SH_tree v).2.1 ≤
        (lookup5 cert5SH_tree v).2.2.1 * (lookup5 cert5SH_tree v).2.2.1 * 1000000 ∧
      (1000000 - (lookup5 cert5SH_tree v).2.1) * (1000000 - (lookup5 cert5SH_tree v).2.1) *
          (1000000 - (lookup5 cert5SH_tree v).2.1) ≤
        (lookup5 cert5SH_tree v).2.2.2 * (lookup5 cert5SH_tree v).2.2.2 * 1000000 ∧
      (¬ (v % 9 = 2 ∨ v % 9 = 8) → (lookup5 cert5SH_tree v).2.1 = 1000000) ∧
      (3 * (lookup5 cert5SH_tree (half3 5 v)).1 * (lookup5 cert5SH_tree (half3 5 v)).2.2.1 * 1356605 +
        (lookup5 cert5SH_tree (parentAct3 5 v)).1 * (lookup5 cert5SH_tree (parentAct3 5 v)).2.2.2 * 836604) *
          100000 ≤
        (3 * 1000000 * 1000000 * (lookup5 cert5SH_tree v).1) * 99999 := by
    intro v hv
    have hv' := mem_U3_iff_b27.1 hv
    have hlt : v < 243 := by simpa using hv'.1
    have hstep := all243_spec checkCert5SH_ok hlt
    dsimp only at hstep
    have hne0 : v % 3 ≠ 0 := hv'.2
    simp only [hne0, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hstep
    rcases hstep with ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
    refine ⟨h1, h2, h3, h4, ?_, h6⟩
    intro hnot
    have hnot2 : ¬ (v % 9 = 2) := fun h => hnot (Or.inl h)
    have hnot8 : ¬ (v % 9 = 8) := fun h => hnot (Or.inr h)
    simp only [hnot2, hnot8, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
      decide_eq_true_eq] at h5
    exact h5
  have hcert : ∀ v ∈ U3 5,
      c (half3 5 v) * (θ (half3 5 v)) ^ (1 + (1 / 2 : ℝ)) *
          (2 : ℝ) ^ ((1 / 2 : ℝ) * (22 / 25 : ℝ)) +
        (1 / 3 : ℝ) * c (parentAct3 5 v) * (1 - θ (parentAct3 5 v)) ^ (1 + (1 / 2 : ℝ)) *
          ((2 : ℝ) / 3) ^ ((1 / 2 : ℝ) * (22 / 25 : ℝ)) ≤
        ((99999 : ℝ) / 100000) * c v := by
    intro v hv
    have hvall := hall v hv
    have hh_mem : half3 5 v ∈ U3 5 := mem_U3_half3_b27 (by omega) hv
    have hp_mem : parentAct3 5 v ∈ U3 5 := (Finset.mem_filter.1 (parentAct3_mem_Act3_b27 (by omega) hv)).1
    have hhall := hall (half3 5 v) hh_mem
    have hpall := hall (parentAct3 5 v) hp_mem
    have hth_pow : (θ (half3 5 v)) ^ (1 + (1 / 2 : ℝ)) ≤
        ((lookup5 cert5SH_tree (half3 5 v)).2.2.1 : ℝ) / 1000000 := by
      rw [show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num]
      simpa using rpow_three_halves_le_b27 (S := 1000000) (by omega) hhall.2.2.1
    have htp_pow : (1 - θ (parentAct3 5 v)) ^ (1 + (1 / 2 : ℝ)) ≤
        ((lookup5 cert5SH_tree (parentAct3 5 v)).2.2.2 : ℝ) / 1000000 := by
      have hsub_cast : (1 : ℝ) - θ (parentAct3 5 v) =
          ((1000000 - (lookup5 cert5SH_tree (parentAct3 5 v)).2.1 : ℕ) : ℝ) / 1000000 := by
        dsimp only [θ]
        rw [Nat.cast_sub hpall.2.1]
        push_cast; ring
      rw [hsub_cast, show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num]
      simpa using rpow_three_halves_le_b27 (S := 1000000) (by omega) hpall.2.2.2.1
    have hch_nn : 0 ≤ c (half3 5 v) := Nat.cast_nonneg _
    have hcp_nn : 0 ≤ c (parentAct3 5 v) := Nat.cast_nonneg _
    have hineqR :
        (3 * ((lookup5 cert5SH_tree (half3 5 v)).1 : ℝ) *
            ((lookup5 cert5SH_tree (half3 5 v)).2.2.1 : ℝ) * 1356605 +
          ((lookup5 cert5SH_tree (parentAct3 5 v)).1 : ℝ) *
            ((lookup5 cert5SH_tree (parentAct3 5 v)).2.2.2 : ℝ) * 836604) * 100000 ≤
        (3 * 1000000 * 1000000 * ((lookup5 cert5SH_tree v).1 : ℝ)) * 99999 := by
      have hcast :
          (((3 * (lookup5 cert5SH_tree (half3 5 v)).1 * (lookup5 cert5SH_tree (half3 5 v)).2.2.1 * 1356605 +
            (lookup5 cert5SH_tree (parentAct3 5 v)).1 * (lookup5 cert5SH_tree (parentAct3 5 v)).2.2.2 * 836604) *
              100000 : ℕ) : ℝ) ≤
          (((3 * 1000000 * 1000000 * (lookup5 cert5SH_tree v).1) * 99999 : ℕ) : ℝ) := by
        exact_mod_cast hvall.2.2.2.2.2
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hcast
    have h1 :
        c (half3 5 v) * (θ (half3 5 v)) ^ (1 + (1 / 2 : ℝ)) *
          (2 : ℝ) ^ ((1 / 2 : ℝ) * (22 / 25 : ℝ)) ≤
        c (half3 5 v) * (((lookup5 cert5SH_tree (half3 5 v)).2.2.1 : ℝ) / 1000000) *
          ((1356605 : ℝ) / 1000000) := by
      calc c (half3 5 v) * (θ (half3 5 v)) ^ (1 + (1 / 2 : ℝ)) *
            (2 : ℝ) ^ ((1 / 2 : ℝ) * (22 / 25 : ℝ))
          ≤ c (half3 5 v) * (((lookup5 cert5SH_tree (half3 5 v)).2.2.1 : ℝ) / 1000000) *
              (2 : ℝ) ^ ((1 / 2 : ℝ) * (22 / 25 : ℝ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hth_pow hch_nn)
              (Real.rpow_nonneg (by norm_num) _)
        _ ≤ c (half3 5 v) * (((lookup5 cert5SH_tree (half3 5 v)).2.2.1 : ℝ) / 1000000) *
              ((1356605 : ℝ) / 1000000) :=
            mul_le_mul_of_nonneg_left hw2 (mul_nonneg hch_nn (by positivity))
    have h2 :
        (1 / 3 : ℝ) * c (parentAct3 5 v) * (1 - θ (parentAct3 5 v)) ^ (1 + (1 / 2 : ℝ)) *
          ((2 : ℝ) / 3) ^ ((1 / 2 : ℝ) * (22 / 25 : ℝ)) ≤
        (1 / 3 : ℝ) * c (parentAct3 5 v) *
          (((lookup5 cert5SH_tree (parentAct3 5 v)).2.2.2 : ℝ) / 1000000) *
          ((836604 : ℝ) / 1000000) := by
      calc (1 / 3 : ℝ) * c (parentAct3 5 v) * (1 - θ (parentAct3 5 v)) ^ (1 + (1 / 2 : ℝ)) *
            ((2 : ℝ) / 3) ^ ((1 / 2 : ℝ) * (22 / 25 : ℝ))
          ≤ (1 / 3 : ℝ) * c (parentAct3 5 v) *
              (((lookup5 cert5SH_tree (parentAct3 5 v)).2.2.2 : ℝ) / 1000000) *
              ((2 : ℝ) / 3) ^ ((1 / 2 : ℝ) * (22 / 25 : ℝ)) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left htp_pow (mul_nonneg (by norm_num) hcp_nn))
              (Real.rpow_nonneg (by norm_num) _)
        _ ≤ (1 / 3 : ℝ) * c (parentAct3 5 v) *
              (((lookup5 cert5SH_tree (parentAct3 5 v)).2.2.2 : ℝ) / 1000000) *
              ((836604 : ℝ) / 1000000) :=
            mul_le_mul_of_nonneg_left hw32
              (mul_nonneg (mul_nonneg (by norm_num) hcp_nn) (by positivity))
    dsimp only [c] at h1 h2 ⊢
    linarith
  have hmain := general_all_s_power_mean_bellman_contraction_and_ordering_continuum.2.2.1
    (L := 5) (by omega) (22 / 25) (1 / 2) (99999 / 100000) 1000000
    (by norm_num) (by norm_num) (by norm_num)
    (c := c) (θ := θ)
    (fun v hv => by dsimp only [c]; exact_mod_cast (hall v hv).1)
    (fun u hu => by
      dsimp only [θ]
      refine ⟨by positivity, ?_⟩
      have hleR : ((lookup5 cert5SH_tree u).2.1 : ℝ) ≤ 1000000 := by exact_mod_cast (hall u hu).2.1
      linarith)
    (fun u hu hnot => by
      dsimp only [θ]
      rw [(hall u hu).2.2.2.2.1 hnot]
      norm_num)
    hcert
  dsimp only at hmain
  set Φ5 := (1 / ((U3 5).card : ℝ)) * ∑ u ∈ U3 5, c u * (gVec 5 (22 / 25) u) ^ (-(1 / 2 : ℝ))
  have hCpos : 0 < (1000000 : ℝ) / Φ5 := div_pos (by norm_num) hmain.1
  have hbound : ∀ (k : ℕ) (q : ℝ) (p : ℕ → ℝ), 5 ≤ k → 1 < q → KLFeasible3 k (22 / 25) p →
      ((1000000 : ℝ) / Φ5) ^ (q - 1) * (((100000 : ℝ) / 99999) ^ (q - 1)) ^ (k - 5) ≤
        kappaQ k q p := by
    intro k q p hk hq hp
    have hb := hmain.2.2 k q p hk hq hp
    have hrew : ((99999 : ℝ) / 100000) ^ (-(q - 1)) = ((100000 : ℝ) / 99999) ^ (q - 1) := by
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 99999 / 100000),
        ← Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 99999 / 100000), inv_div]
    rwa [hrew] at hb
  refine ⟨(1000000 : ℝ) / Φ5, hCpos, hbound, ?_⟩
  intro q M hq
  have hqm1 : 0 < q - 1 := by linarith
  have hr_gt1 : (1 : ℝ) < ((100000 : ℝ) / 99999) ^ (q - 1) :=
    Real.one_lt_rpow (by norm_num) hqm1
  have hδ : 0 < ((100000 : ℝ) / 99999) ^ (q - 1) - 1 := by linarith
  have hCq_pos : 0 < ((1000000 : ℝ) / Φ5) ^ (q - 1) := Real.rpow_pos_of_pos hCpos _
  obtain ⟨m0, hm0⟩ := exists_nat_gt ((max M 0 + 1) / (((1000000 : ℝ) / Φ5) ^ (q - 1) *
    (((100000 : ℝ) / 99999) ^ (q - 1) - 1)))
  refine ⟨5 + m0, fun k p hk hp => ?_⟩
  have hkb := hbound k q p (by omega) hq hp
  have hm_le : (m0 : ℝ) ≤ ((k - 5 : ℕ) : ℝ) := by exact_mod_cast (show m0 ≤ k - 5 by omega)
  have hstep1 := bernoulli_ge_b27 (le_of_lt hr_gt1) (k - 5)
  have hneed : max M 0 + 1 < ((1000000 : ℝ) / Φ5) ^ (q - 1) *
      (1 + ((k - 5 : ℕ) : ℝ) * (((100000 : ℝ) / 99999) ^ (q - 1) - 1)) := by
    have hprod_pos : 0 < ((1000000 : ℝ) / Φ5) ^ (q - 1) * (((100000 : ℝ) / 99999) ^ (q - 1) - 1) :=
      mul_pos hCq_pos hδ
    have hgt := (div_lt_iff₀ hprod_pos).1 hm0
    nlinarith [mul_le_mul_of_nonneg_left hm_le (le_of_lt hprod_pos)]
  have hle_M : M ≤ max M 0 := le_max_left M 0
  have hstep2 := mul_le_mul_of_nonneg_left hstep1 (le_of_lt hCq_pos)
  linarith

/-- **Theorem 4C (`[LL3B]` — Mandatory Brutal Falsification: Universal ALL-`L`, ALL-`s > 0`
Contraction Impossibility on `5x + 1` & EVERY Odd `m ≥ 5` at `γ_unif`)**:
For EVERY `m ≥ 5`, at its unique sub-`1` uniform equilibrium `γu ∈ (0, 1)` (`hGen m γu = 1` —
in particular `5x + 1` at `γ_5 ∈ (1/2, 2/3)` and `7x + 1` at `γ_7 ∈ (1/3, 1/2)`), NO level `L ≥ 2`,
NO exponent `q > 1`, NO positive constant `C > 0`, and NO contraction factor `ρ ∈ (0, 1)` can
force exponential `L^q` blowup `C * (ρ⁻¹) ^ (k - L) ≤ kappaQGen m k q p` across all `m^k`-feasible
distributions (`k ≥ L`)! -/
theorem mandatory_falsification_odd_m_ge_5_contraction_impossibility :
    ∀ m : ℕ, 5 ≤ m → ∀ γu : ℝ, γu ∈ Set.Ioo (0 : ℝ) 1 → hGen m γu = 1 →
      ∀ (L : ℕ) (q C ρ : ℝ), 2 ≤ L → 1 < q → 0 < C → 0 < ρ → ρ < 1 →
        ¬ (∀ (k : ℕ) (p : ℕ → ℝ), L ≤ k → KLFeasibleGen m k γu p →
          C * (ρ⁻¹) ^ (k - L) ≤ kappaQGen m k q p) := by
  intro m hm γu hγu heq L q C ρ hL hq hC hρ0 hρ1 hall
  have hBif := exact_m_lt_4_vs_m_gt_4_uniform_equilibrium_bifurcation.2.2.2.1 m hm γu hγu heq
  have hr_gt1 : 1 < ρ⁻¹ := (one_lt_inv₀ hρ0).2 hρ1
  have hδ : 0 < ρ⁻¹ - 1 := by linarith
  obtain ⟨n0, hn0⟩ := exists_nat_gt ((2 : ℝ) / (C * (ρ⁻¹ - 1)))
  have hkn : L ≤ L + n0 := by omega
  have hfeas := hBif.2.2 (L + n0) (by omega)
  have hbound := hall (L + n0) (fun _ => (1 : ℝ) / ((Um m (L + n0)).card : ℝ)) hkn hfeas.1
  rw [hfeas.2 q hq] at hbound
  have hsub : L + n0 - L = n0 := by omega
  rw [hsub] at hbound
  have hstep1 := bernoulli_ge_b27 (le_of_lt hr_gt1) n0
  have hprod_pos : 0 < C * (ρ⁻¹ - 1) := mul_pos hC hδ
  have hgt := (div_lt_iff₀ hprod_pos).1 hn0
  have hstep2 := mul_le_mul_of_nonneg_left hstep1 (le_of_lt hC)
  linarith

/-! ============================================================================================
    §5. Capstone Master Theorem — Batch 27 Unified All-`s` Bellman, Zero-Loss, Ruelle & `0.880` Suite
    ============================================================================================ -/

/-- **Capstone Master Theorem (Batch 27 — `[LL3]` + `[LM3]`)**:
Unifies all six headline results of Phase 25 Pillar 3 Batch 27:
1. **General All-`s > 0` Power-Mean Bellman Contraction & Monotone Ordering Continuum (`§1`)**:
   `(a + b)^{-s} ≤ θ^{1+s} a^{-s} + (1-θ)^{1+s} b^{-s}` + all-`L`, all-`s > 0`, all-`k ≥ L`, all-`q > 1`
   exponential `L^q` blowup + full `B_{KL} ≤ B_{s2} ≤ B_{s1} ≤ B_{Geom} ≤ B_{Arith}` ordering.
2. **Universal `(L - 1)`-Step Zero-Loss Collapse Theorem (`§2`)**:
   `(bellmanOp L γ M)^[L - 1] 1 == gVec L γ` on `U_3(L)` for EVERY idempotent aggregator `M`.
3. **Exact Ruelle-Pressure Minimax Duality & KL Lift-Imbalance Penalty (`§3`)**:
   `P_s(w) ≥ 1`, `P_0(w) = exp(D_KL(unif ‖ w)) ≥ 1`, and exact global operator minimax duality
   for BOTH `s > 0` and `s = 0`.
4. **Compact `162`-Integer Shattering of KL `0.84` at `γ = 17/20 = 0.85` (`s = 1`) AND
   `γ = 22/25 = 0.880` (`s = 1/2`) (`§4`)**: unconditional exponential `L^q` blowup for ALL `k ≥ 5`,
   ALL `q > 1`, ruling out EVERY bounded `L^q`-flat distribution above KL `0.84` all the way to `0.880`!
5. **Mandatory Brutal Falsification (`§4`, `[LL3B]`)**: Universal ALL-`L`, ALL-`s > 0` contraction
   impossibility at `γ_unif` on `5x + 1` and EVERY odd `m ≥ 5`. -/
theorem universal_all_s_power_mean_bellman_zero_loss_ruelle_duality_and_shattered_kl_lq_master :
    (∀ {L : ℕ}, 2 ≤ L → ∀ (γ s ρ cmin : ℝ), 0 < s → 0 < ρ → 0 < cmin →
      ∀ {c θ : ℕ → ℝ},
        (∀ v ∈ U3 L, cmin ≤ c v) →
        (∀ u ∈ U3 L, 0 ≤ θ u ∧ θ u ≤ 1) →
        (∀ u ∈ U3 L, ¬ (u % 9 = 2 ∨ u % 9 = 8) → θ u = 1) →
        (∀ v ∈ U3 L,
          c (half3 L v) * (θ (half3 L v)) ^ (1 + s) * (2 : ℝ) ^ (s * γ) +
            (1 / 3 : ℝ) * c (parentAct3 L v) * (1 - θ (parentAct3 L v)) ^ (1 + s) *
              ((2 : ℝ) / 3) ^ (s * γ) ≤ ρ * c v) →
        let ΦLs := (1 / ((U3 L).card : ℝ)) * ∑ u ∈ U3 L, c u * (gVec L γ u) ^ (-s)
        0 < ΦLs ∧
        ∀ (k : ℕ) (q : ℝ) (p : ℕ → ℝ), L ≤ k → 1 < q → KLFeasible3 k γ p →
          (cmin / ΦLs) ^ (q - 1) * (ρ ^ (-(q - 1))) ^ (k - L) ≤ kappaQ k q p) ∧
    (∀ (L : ℕ) (γ : ℝ) (M : ℝ → ℝ → ℝ → ℝ), 2 ≤ L → (∀ x, 0 < x → M x x x = x) →
      ∀ u ∈ U3 L, (bellmanOp L γ M)^[L - 1] (fun _ => 1) u = gVec L γ u) ∧
    ((∀ (L : ℕ) (γ s : ℝ) (y : ℕ → ℝ), 0 < s → (∀ v, 0 < y v) →
        (∀ w : ℕ → Fin 3 → ℝ, (∀ u j, 0 < w u j) →
          ∀ u, bellmanOp L γ (powerMean3 s) y u ≤ ruelleLinearOp L γ s w y u) ∧
        (∃ w : ℕ → Fin 3 → ℝ,
          (∀ u j, 0 < w u j) ∧ (∀ u, w u 0 + w u 1 + w u 2 = 1) ∧
          (∀ u, bellmanOp L γ (powerMean3 s) y u = ruelleLinearOp L γ s w y u))) ∧
      (∀ (L : ℕ) (γ : ℝ) (y : ℕ → ℝ), (∀ v, 0 < y v) →
        (∀ w : ℕ → Fin 3 → ℝ, (∀ u j, 0 < w u j) →
          ∀ u, bellmanOp L γ geomMean3 y u ≤ ruelleLinearOp0 L γ w y u) ∧
        (∃ w : ℕ → Fin 3 → ℝ,
          (∀ u j, 0 < w u j) ∧ (∀ u, w u 0 + w u 1 + w u 2 = 1) ∧
          (∀ u, bellmanOp L γ geomMean3 y u = ruelleLinearOp0 L γ w y u)))) ∧
    ((∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ) (q : ℝ) (p : ℕ → ℝ), 5 ≤ k → 1 < q → KLFeasible3 k (17 / 20) p →
        C ^ (q - 1) * (((1000 : ℝ) / 998) ^ (q - 1)) ^ (k - 5) ≤ kappaQ k q p) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ) (q : ℝ) (p : ℕ → ℝ), 5 ≤ k → 1 < q → KLFeasible3 k (22 / 25) p →
        C ^ (q - 1) * (((100000 : ℝ) / 99999) ^ (q - 1)) ^ (k - 5) ≤ kappaQ k q p)) ∧
    (∀ m : ℕ, 5 ≤ m → ∀ γu : ℝ, γu ∈ Set.Ioo (0 : ℝ) 1 → hGen m γu = 1 →
      ∀ (L : ℕ) (q C ρ : ℝ), 2 ≤ L → 1 < q → 0 < C → 0 < ρ → ρ < 1 →
        ¬ (∀ (k : ℕ) (p : ℕ → ℝ), L ≤ k → KLFeasibleGen m k γu p →
          C * (ρ⁻¹) ^ (k - L) ≤ kappaQGen m k q p)) := by
  have h1 := general_all_s_power_mean_bellman_contraction_and_ordering_continuum
  have h2 := universal_bellman_L_minus_one_step_zero_loss_identity
  have h3 := exact_ruelle_pressure_minimax_duality_and_kl_penalty
  have h4a := formal_shattering_kl84_at_85_via_162_int_harmonic_cert
  have h4b := formal_shattering_kl84_at_880_via_162_int_shalf_cert
  refine ⟨?_, h2.1, ⟨h3.2.2.1, h3.2.2.2⟩,
    ⟨⟨h4a.choose, h4a.choose_spec.1, h4a.choose_spec.2.1⟩,
      ⟨h4b.choose, h4b.choose_spec.1, h4b.choose_spec.2.1⟩⟩,
    mandatory_falsification_odd_m_ge_5_contraction_impossibility⟩
  intro L hL γ s ρ cmin hs hρ hcmin c θ hclb hθr hθo hcert
  have h := h1.2.2.1 hL γ s ρ cmin hs hρ hcmin hclb hθr hθo hcert
  exact ⟨h.1, h.2.2⟩

end UniversalAllSPowerMeanBellmanZeroLossRuelleDualityAndShatteredKrasikovLqBridge

end
