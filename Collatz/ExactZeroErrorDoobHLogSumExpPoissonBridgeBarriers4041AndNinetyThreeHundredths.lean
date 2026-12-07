module

public import Collatz.UniversalGrandKrasikovCollapseNonlinearBarrierAndAnalyticWallOneToWallTwoLqBridge
public import Collatz.UniversalAllSPowerMeanBellmanZeroLossRuelleDualityAndShatteredKrasikovLqBridge
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Phase 25 Pillar 3 (Batch 29 — `[LP3B]` + `[LQ3]` + `[LR3]` + `[LS3]`): Exact Zero-Error
# `P_B` Log-Sum-Exp Doob-`h` Poisson Bridge, Primal `geomMean3 → kappaQ` Blowup Bridge,
# All-`L ≥ 2` Analytic Formal Barriers `#40` & `#41`, Brutal `5x + 1` Falsification,
# Zero-Bellman `54`/`162`-State Certs (`0.850`/`0.900`), and World-Record `L = 7`
# (`1,458`-State) Certifications Shattering KL `0.84` at `0.915` (`s = 1/2`) & `0.930` (`+0.090`!)

This module formalizes the complete Pillar-3 Doob-`h` / `P_B` theory from Reports `LP`, `LQ`, `LR`,
and `LS` together with the primal `bellmanOp` to `kappaQ` exponential `L^q` blowup bridge and a
pure-integer world-record ladder shattering Krasikov–Lagarias `0.84` all the way to **`γ = 93/100`**:

1. **`§1` — Exact Primal-Bellman (`s > 0` & `s = 0^+` `geomMean3`) `⇒` Unconditional `L^q` Blowup**:
   - Elementary zero-limit quantitative bound: `exp(-2 s M^2) * geomMean3 y0 y1 y2 ≤ powerMean3 s y0 y1 y2`
     whenever `s * M ≤ 1/2`.
   - Exact fiber-averaging primal induction: ANY positive level-`L` `bellmanOp L γ (powerMean3 s)`
     sub-eigenvector with `λ > 1` unconditionally forces `E_{U_3(k)}[(gVec k γ)^{-s}] ≤ C · (λ^{-s})^{k-L}`
     and `kappaQ k q p ≥ C^{-(q-1)} · (λ^{s(q-1)})^{k-L}` for ALL `k ≥ L, q > 1, KLFeasible3 k γ p`.
   - Exact `s → 0^+` transfer: ANY positive level-`L` `bellmanOp L γ geomMean3` sub-eigenvector with
     `λ > 1` yields explicit `s > 0, C > 0, r > 1` forcing unconditional exponential `kappaQ` blowup!

2. **`§2` (`[LQ3]`) — Formal Barrier `#40` (All-`L ≥ 2`, All-`γ ∈ [21/25, 1]`, Zero-Table Analytic Spike)**:
   - Proves for EVERY `L ≥ 2`, EVERY `γ ∈ [21/25, 1]`, EVERY positive right eigenvector `z` of
     `bellmanOp L γ arithMean3` with eigenvalue `h_3(γ)`, and EVERY `s > 0`:
     `bellmanOp L γ (powerMean3 s) z (3^L - 1) ≤ bellmanOp L γ geomMean3 z (3^L - 1) < z (3^L - 1)`!

3. **`§3` (`[LR3A]`) — Formal Barrier `#41` (All-`L ≥ 2` Exact `⟨2⟩`-Orbit Wake Obstruction)**:
   - Exact wake identity `log(y u / z u) - log(y (dbl3 L u) / z (dbl3 L u)) = log(h_3(γ) / λ)` on all
     inactive states, exact power-damping `z^β` inactive law & impossibility below `β_crit(γ)`, and
     the exact `u_1 = (3^L - 1) / 2` (`u_1 % 9 = 4`, `3 ∤ (u_1 + 1)`, `dbl3 L u_1 = 3^L - 1`)
     obstruction ruling out clamping and pure `v_3(u + 1)`-damping for ALL `L ≥ 2`!

4. **`§4` (`[LS3A]`) — 5-Line Exact ZERO-ERROR `P_B` Log-Sum-Exp Doob-`h` Poisson Bridge (`∀ L ≥ 2, γ`)**:
   - Pointwise defect bounds `0 ≤ pbDefect ≤ p_act · log(AM_3 / GM_3)` (`0` on all `2/3` inactive states).
   - Literal zero-error theorem: `(I - P_B) φ ≤ dbar - d_B` forces `bellmanOp L γ geomMean3 (z · e^φ) u ≥ h_3(γ) · e^{-dbar} · (z · e^φ) u`
     with exact equality on inactive states — and whenever `1 < h_3(γ) e^{-dbar}`, immediately triggers
     unconditional exponential `L^q` blowup `kappaQ k q p → +∞` via `§1`!

5. **`§5` (`[LS3C]`) — Brutal `5x + 1` Falsification (`20`-State PASS at `9/20` vs IMPOSSIBILITY at `3/5`)**:
   - Proves `1 < hGen 5 (9/20)` AND `1 < hGen 5 (3/5)`, certifies a `20`-state pure-`ℕ` `d^5` PASS at
     `γ = 9/20 = 0.45` (`≥ 1005/1000`), and certifies via a `20`-state `d^5` supereigenvector (`≤ 98/100`)
     that NO positive `bellmanOp5 2 (3/5) geomMean5` certificate exists at `γ = 3/5 = 0.60` despite `h_5(3/5) > 1`!

6. **`§6`–`§7` (`[LP3B]` + `[LS3A]` + `[LS3B]`) — Pure-`ℕ` Zero-Bellman / `P_B`-Newton World-Record Ladder**:
   - `L = 4` (`54` single ints, 1-step Zero-Bellman `P_B`): **`γ = 17/20 = 0.850`** (`+0.010` above KL `0.84`).
   - `L = 5` (`162` single ints, 1-step Zero-Bellman `P_B`): **`γ = 9/10 = 0.900`** (`3×` fewer states than Batch 28!).
   - `L = 7` (`1,458` pairs, `[LP3B]` explicit `s = 1/2` Pythagorean): **`γ = 183/200 = 0.915`** (`+0.075` above KL `0.84`).
   - `L = 7` (`1,458` single ints, `2`-step `P_B` Newton): **`γ = 93/100 = 0.930`** (**`+0.090` ABOVE KL `0.84` — NEW ALL-TIME RECORD!**).
-/

namespace ExactZeroErrorDoobHLogSumExpPoissonBridgeBarriers4041AndNinetyThreeHundredths

open UniversalGrandKrasikovCollapseNonlinearBarrierAndAnalyticWallOneToWallTwoLqBridge
open UniversalAllSPowerMeanBellmanZeroLossRuelleDualityAndShatteredKrasikovLqBridge

@[expose] public section

/-! ============================================================================================
    §0. Public Definitions (`P_B` Kernel, Defect, & `5x + 1` Geometric-Mean Bellman Operator)
    ============================================================================================ -/

/-- Doubling branch weight `a_B(u) := 2^{-γ} z(2u mod 3^L)` of `B_{L, γ, 0^+}` at `z`. -/
noncomputable def pbDoubleWeight (L : ℕ) (γ : ℝ) (z : ℕ → ℝ) (u : ℕ) : ℝ :=
  (2 : ℝ) ^ (-γ) * z (dbl3 L u)

/-- Active geometric-mean branch weight `b_B(u) := 1_{Act}(u) · (3/2)^γ · GM_3(z(oddLift3 L u ·))`. -/
noncomputable def pbActWeight (L : ℕ) (γ : ℝ) (z : ℕ → ℝ) (u : ℕ) : ℝ :=
  if u % 9 = 2 ∨ u % 9 = 8 then
    ((3 : ℝ) / 2) ^ γ *
      geomMean3 (z (oddLift3 L u 0)) (z (oddLift3 L u 1)) (z (oddLift3 L u 2))
  else 0

/-- Exact `B_{L, γ, 0^+}`-derivative Markov kernel `P_B` built from weights `(a_B, b_B) / (a_B + b_B)`. -/
noncomputable def pbKernelOp (L : ℕ) (γ : ℝ) (z f : ℕ → ℝ) (u : ℕ) : ℝ :=
  let a := pbDoubleWeight L γ z u
  let b := pbActWeight L γ z u
  let tot := a + b
  (a / tot) * f (dbl3 L u) +
    if u % 9 = 2 ∨ u % 9 = 8 then
      (b / tot) * ((f (oddLift3 L u 0) + f (oddLift3 L u 1) + f (oddLift3 L u 2)) / 3)
    else 0

/-- Pointwise geometric-mean defect `d_B(u) := log h_3(γ) - log(B_{L, γ, 0^+}(z)(u) / z(u))`. -/
noncomputable def pbDefect (L : ℕ) (γ : ℝ) (z : ℕ → ℝ) (u : ℕ) : ℝ :=
  Real.log (h3 γ) - Real.log (bellmanOp L γ geomMean3 z u / z u)

/-- Units modulo `5^L`: `U_5(L) = {u < 5^L : 5 ∤ u}`. -/
def U5 (L : ℕ) : Finset ℕ :=
  (Finset.range (5 ^ L)).filter (fun u => u % 5 ≠ 0)

/-- Doubling map modulo `5^L`. -/
def dbl5 (L u : ℕ) : ℕ := (2 * u) % 5 ^ L

/-- `j`-th `5`-adic lift (`j ∈ {0, 1, 2, 3, 4}`) of the odd predecessor `((2u - 1) / 5) mod 5^{L-1}`. -/
def oddLift5 (L u j : ℕ) : ℕ :=
  ((2 * u - 1) / 5) % 5 ^ (L - 1) + j * 5 ^ (L - 1)

/-- `5`-point geometric mean `(y0 * y1 * y2 * y3 * y4)^{1/5}`. -/
noncomputable def geomMean5 (y0 y1 y2 y3 y4 : ℝ) : ℝ :=
  (y0 * y1 * y2 * y3 * y4) ^ ((1 : ℝ) / 5)

/-- `5x + 1` level-`L` Bellman transfer operator with `5`-point fiber mean `M`. -/
noncomputable def bellmanOp5 (L : ℕ) (γ : ℝ) (M : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (y : ℕ → ℝ) (u : ℕ) : ℝ :=
  (2 : ℝ) ^ (-γ) * y (dbl5 L u) +
    if u % 5 = 3 ∧ u % 25 ≠ 13 then
      ((5 : ℝ) / 2) ^ γ *
        M (y (oddLift5 L u 0)) (y (oddLift5 L u 1)) (y (oddLift5 L u 2))
          (y (oddLift5 L u 3)) (y (oddLift5 L u 4))
    else 0

/-! ============================================================================================
    §0B. Shared Elementary `3`-Adic, `exp`, and `rpow` Helpers
    ============================================================================================ -/

private lemma pow_three_pos_b29 (n : ℕ) : 0 < 3 ^ n := pow_pos (by norm_num) n

private lemma three_dvd_pow_three_b29 {n : ℕ} (hn : 1 ≤ n) : 3 ∣ 3 ^ n := by
  rcases Nat.exists_eq_add_of_le' hn with ⟨m, rfl⟩
  exact ⟨3 ^ m, by rw [pow_succ']⟩

private lemma nine_dvd_pow_three_b29 {n : ℕ} (hn : 2 ≤ n) : 9 ∣ 3 ^ n := by
  rcases Nat.exists_eq_add_of_le' hn with ⟨m, rfl⟩
  exact ⟨3 ^ m, by rw [show m + 2 = 2 + m by omega, pow_add]; norm_num⟩

private lemma mem_U3_iff_b29 {k u : ℕ} : u ∈ U3 k ↔ u < 3 ^ k ∧ u % 3 ≠ 0 := by
  simp [U3, Um]

private lemma mem_Act3_iff_b29 {k u : ℕ} :
    u ∈ Act3 k ↔ u < 3 ^ k ∧ u % 3 ≠ 0 ∧ (u % 9 = 2 ∨ u % 9 = 8) := by
  simp [Act3, U3, Um, and_assoc]

private lemma mem_U3_dbl3_b29 {k u : ℕ} (hk : 1 ≤ k) (hu : u ∈ U3 k) : dbl3 k u ∈ U3 k := by
  rw [mem_U3_iff_b29] at hu ⊢
  refine ⟨Nat.mod_lt _ (pow_three_pos_b29 k), ?_⟩
  unfold dbl3
  rw [Nat.mod_mod_of_dvd _ (three_dvd_pow_three_b29 hk)]
  omega

private lemma pow_three_odd_b29 (k : ℕ) : (3 ^ k) % 2 = 1 := by
  induction k with
  | zero => simp
  | succ n ih => rw [pow_succ, Nat.mul_mod, ih]

private lemma half3_dbl3_b29 {k u : ℕ} (hu : u < 3 ^ k) : half3 k (dbl3 k u) = u := by
  have hodd := pow_three_odd_b29 k
  unfold half3 halfModOdd dbl3
  by_cases hlt : 2 * u < 3 ^ k
  · rw [Nat.mod_eq_of_lt hlt]
    have hev : (2 * u) % 2 = 0 := by omega
    simp only [hev, ↓reduceIte]
    omega
  · have hmod : (2 * u) % 3 ^ k = 2 * u - 3 ^ k := by
      have hlt2 : 2 * u - 3 ^ k < 3 ^ k := by omega
      have hadd : 2 * u = (2 * u - 3 ^ k) + 3 ^ k := by omega
      conv_lhs => rw [hadd]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
    rw [hmod]
    have hnot : ¬ (2 * u - 3 ^ k) % 2 = 0 := by omega
    simp only [hnot, ↓reduceIte]
    omega

private lemma dbl3_half3_b29 {k v : ℕ} (hv : v < 3 ^ k) : dbl3 k (half3 k v) = v := by
  have hodd := pow_three_odd_b29 k
  unfold half3 halfModOdd dbl3
  by_cases hev : v % 2 = 0
  · simp only [hev, ↓reduceIte]
    rw [show 2 * (v / 2) = v by omega, Nat.mod_eq_of_lt hv]
  · simp only [hev, ↓reduceIte]
    rw [show 2 * ((v + 3 ^ k) / 2) = v + 3 ^ k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hv]

private lemma half3_lt_b29 {k v : ℕ} (hv : v < 3 ^ k) : half3 k v < 3 ^ k := by
  have hodd := pow_three_odd_b29 k
  unfold half3 halfModOdd
  split_ifs <;> omega

private lemma mem_U3_half3_b29 {k v : ℕ} (hk : 1 ≤ k) (hv : v ∈ U3 k) : half3 k v ∈ U3 k := by
  rw [mem_U3_iff_b29] at hv ⊢
  refine ⟨half3_lt_b29 hv.1, ?_⟩
  have hdv : (2 * half3 k v) % 3 ^ k = v := dbl3_half3_b29 hv.1
  have hm3 : (2 * half3 k v) % 3 = v % 3 := by
    rw [← Nat.mod_mod_of_dvd (2 * half3 k v) (three_dvd_pow_three_b29 hk), hdv]
  omega

private lemma mem_U3_oddLift3_b29 {L u : ℕ} (j : ℕ) (hL : 2 ≤ L) (hu : u ∈ Act3 L) (hj : j < 3) :
    oddLift3 L u j ∈ U3 L := by
  rw [mem_Act3_iff_b29] at hu
  rw [mem_U3_iff_b29]
  have h3L : 3 ^ L = 3 * 3 ^ (L - 1) := by
    rcases Nat.exists_eq_add_of_le' (by omega : 1 ≤ L) with ⟨m, rfl⟩
    simp [pow_succ']
  have hlt1 : ((2 * u - 1) / 3) % 3 ^ (L - 1) < 3 ^ (L - 1) :=
    Nat.mod_lt _ (pow_three_pos_b29 (L - 1))
  refine ⟨?_, ?_⟩
  · unfold oddLift3 oddBase3
    have hmul : j * 3 ^ (L - 1) ≤ 2 * 3 ^ (L - 1) := Nat.mul_le_mul_right _ (by omega)
    omega
  · unfold oddLift3 oddBase3
    have h3d : 3 ∣ 3 ^ (L - 1) := three_dvd_pow_three_b29 (by omega)
    rcases h3d with ⟨q, hq⟩
    have hmod_j : (((2 * u - 1) / 3) % 3 ^ (L - 1) + j * 3 ^ (L - 1)) % 3 =
        ((2 * u - 1) / 3) % 3 := by
      rw [hq, show ((2 * u - 1) / 3) % (3 * q) + j * (3 * q) =
        ((2 * u - 1) / 3) % (3 * q) + 3 * (j * q) by ring,
        Nat.add_mul_mod_self_left, Nat.mod_mod_of_dvd _ ⟨q, rfl⟩]
    rw [hmod_j]
    have hmod9 := hu.2.2
    omega

private lemma mem_U3_oddBase3_b29 {k u : ℕ} (hk : 2 ≤ k) (hu : u ∈ Act3 k) :
    oddBase3 k u ∈ U3 (k - 1) := by
  rw [mem_Act3_iff_b29] at hu
  rw [mem_U3_iff_b29]
  refine ⟨Nat.mod_lt _ (pow_three_pos_b29 (k - 1)), ?_⟩
  unfold oddBase3
  rw [Nat.mod_mod_of_dvd _ (three_dvd_pow_three_b29 (by omega))]
  omega

private lemma three_mul_oddBase3_add_one_mod_b29 {k u : ℕ} (hk : 2 ≤ k) (hu : u ∈ Act3 k) :
    (3 * oddBase3 k u + 1) % 3 ^ k = (2 * u) % 3 ^ k := by
  rw [mem_Act3_iff_b29] at hu
  have h3k : 3 ^ k = 3 * 3 ^ (k - 1) := by
    rcases Nat.exists_eq_add_of_le' (by omega : 1 ≤ k) with ⟨m, rfl⟩
    simp [pow_succ']
  have hdiv : 3 * ((2 * u - 1) / 3) = 2 * u - 1 := by omega
  have hq := Nat.mod_add_div ((2 * u - 1) / 3) (3 ^ (k - 1))
  have hrel : 2 * u = (3 * oddBase3 k u + 1) + 3 ^ k * (((2 * u - 1) / 3) / 3 ^ (k - 1)) := by
    unfold oddBase3
    have hmul : 3 * (3 ^ (k - 1) * (((2 * u - 1) / 3) / 3 ^ (k - 1))) =
        3 ^ k * (((2 * u - 1) / 3) / 3 ^ (k - 1)) := by rw [h3k]; ring
    omega
  rw [hrel, Nat.add_mul_mod_self_left]

private lemma mem_Act3_parentAct3_b29 {k v : ℕ} (hk : 2 ≤ k) (hv : v ∈ U3 (k - 1)) :
    parentAct3 k v ∈ Act3 k := by
  rw [mem_U3_iff_b29] at hv
  rw [mem_Act3_iff_b29]
  have hlt : parentAct3 k v < 3 ^ k := half3_lt_b29 (Nat.mod_lt _ (pow_three_pos_b29 k))
  have hdbl : (2 * parentAct3 k v) % 3 ^ k = (3 * v + 1) % 3 ^ k :=
    dbl3_half3_b29 (Nat.mod_lt _ (pow_three_pos_b29 k))
  have h9k : 9 ∣ 3 ^ k := nine_dvd_pow_three_b29 hk
  have hm9 : (2 * parentAct3 k v) % 9 = (3 * v + 1) % 9 := by
    have h1 := congrArg (· % 9) hdbl
    rwa [Nat.mod_mod_of_dvd _ h9k, Nat.mod_mod_of_dvd _ h9k] at h1
  refine ⟨hlt, ?_, ?_⟩ <;> omega

private lemma oddBase3_parentAct3_b29 {k v : ℕ} (hk : 2 ≤ k) (hv : v ∈ U3 (k - 1)) :
    oddBase3 k (parentAct3 k v) = v := by
  have hp := mem_Act3_parentAct3_b29 hk hv
  have h1 := three_mul_oddBase3_add_one_mod_b29 hk hp
  have h2 : (2 * parentAct3 k v) % 3 ^ k = (3 * v + 1) % 3 ^ k :=
    dbl3_half3_b29 (Nat.mod_lt _ (pow_three_pos_b29 k))
  rw [h2] at h1
  have h3k : 3 ^ k = 3 * 3 ^ (k - 1) := by
    rcases Nat.exists_eq_add_of_le' (by omega : 1 ≤ k) with ⟨m, rfl⟩
    simp [pow_succ']
  have hvlt : v < 3 ^ (k - 1) := (mem_U3_iff_b29.1 hv).1
  have holt : oddBase3 k (parentAct3 k v) < 3 ^ (k - 1) :=
    Nat.mod_lt _ (pow_three_pos_b29 (k - 1))
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1
  omega

private lemma parentAct3_oddBase3_b29 {k u : ℕ} (hk : 2 ≤ k) (hu : u ∈ Act3 k) :
    parentAct3 k (oddBase3 k u) = u := by
  have h1 := three_mul_oddBase3_add_one_mod_b29 hk hu
  unfold parentAct3
  rw [h1]
  exact half3_dbl3_b29 (mem_Act3_iff_b29.1 hu).1

private lemma card_U3_eq_b29 {k : ℕ} (hk : 1 ≤ k) : (U3 k).card = 2 * 3 ^ (k - 1) := by
  have h3k : 3 ^ k = 3 * 3 ^ (k - 1) := by
    rcases Nat.exists_eq_add_of_le' hk with ⟨m, rfl⟩
    simp [pow_succ']
  have hpart := Finset.card_filter_add_card_filter_not (s := Finset.range (3 ^ k))
    (p := fun u => u % 3 ≠ 0)
  have hzero : ((Finset.range (3 ^ k)).filter (fun u => ¬ u % 3 ≠ 0)).card = 3 ^ (k - 1) := by
    have hbij : ((Finset.range (3 ^ k)).filter (fun u => ¬ u % 3 ≠ 0)).card =
        (Finset.range (3 ^ (k - 1))).card := by
      refine Finset.card_bij (fun u _ => u / 3) ?_ ?_ ?_
      · intro u hu
        simp only [Finset.mem_filter, Finset.mem_range, not_not] at hu ⊢
        omega
      · intro u1 hu1 u2 hu2 heq
        simp only [Finset.mem_filter, Finset.mem_range, not_not] at hu1 hu2
        omega
      · intro q hq
        simp only [Finset.mem_range] at hq
        refine ⟨3 * q, ?_, by omega⟩
        simp only [Finset.mem_filter, Finset.mem_range, not_not]
        rw [h3k]; exact ⟨by omega, by omega⟩
    simpa using hbij
  rw [Finset.card_range, hzero] at hpart
  have hcardU : (U3 k).card = ((Finset.range (3 ^ k)).filter (fun u => u % 3 ≠ 0)).card := rfl
  omega

private lemma card_U3_pos_real_b29 {k : ℕ} (hk : 1 ≤ k) : (0 : ℝ) < ((U3 k).card : ℝ) := by
  rw [card_U3_eq_b29 hk]
  positivity

private lemma gVec_pos_b29 (k : ℕ) (γ : ℝ) (u : ℕ) : 0 < gVec k γ u := by
  induction k generalizing u with
  | zero => simp [gVec]
  | succ n ih =>
    cases n with
    | zero => simp [gVec]
    | succ m =>
      change 0 < Tgamma (m + 2) γ (gVec (m + 1) γ) u
      unfold Tgamma
      have h1 : 0 < (2 : ℝ) ^ (-γ) * gVec (m + 1) γ ((2 * u) % 3 ^ (m + 2 - 1)) :=
        mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (ih _)
      split_ifs
      · have h2 : 0 < ((3 : ℝ) / 2) ^ γ * gVec (m + 1) γ (oddBase3 (m + 2) u) :=
          mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (ih _)
        linarith
      · linarith

/-- Elementary 4-line `2`-point convexity of `Real.exp` using ONLY `Real.add_one_le_exp`. -/
private lemma exp_convex_two_b29 {p1 p2 x y : ℝ} (hp1 : 0 ≤ p1) (hp2 : 0 ≤ p2)
    (hsum : p1 + p2 = 1) :
    Real.exp (p1 * x + p2 * y) ≤ p1 * Real.exp x + p2 * Real.exp y := by
  set m := p1 * x + p2 * y
  have h1 : 1 + (x - m) ≤ Real.exp (x - m) := by linarith [Real.add_one_le_exp (x - m)]
  have h2 : 1 + (y - m) ≤ Real.exp (y - m) := by linarith [Real.add_one_le_exp (y - m)]
  have hm1 := mul_le_mul_of_nonneg_left h1 hp1
  have hm2 := mul_le_mul_of_nonneg_left h2 hp2
  have hcomb : 1 ≤ p1 * Real.exp (x - m) + p2 * Real.exp (y - m) := by
    have hlin : p1 * (1 + (x - m)) + p2 * (1 + (y - m)) = 1 := by
      dsimp only [m]
      have hid : p1 * (1 + (x - (p1 * x + p2 * y))) + p2 * (1 + (y - (p1 * x + p2 * y))) =
          (p1 + p2) + (1 - (p1 + p2)) * (p1 * x + p2 * y) := by ring
      rw [hid, hsum]
      ring
    linarith
  have hmul := mul_le_mul_of_nonneg_right hcomb (le_of_lt (Real.exp_pos m))
  have hex : (p1 * Real.exp (x - m) + p2 * Real.exp (y - m)) * Real.exp m =
      p1 * Real.exp x + p2 * Real.exp y := by
    rw [add_mul, mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add, sub_add_cancel, sub_add_cancel]
  linarith

/-- Elementary 4-line upper bound `exp t ≤ 1 + t + 2 * t^2` for all `t ≤ 1/2` (ZERO Taylor imports). -/
private lemma exp_le_quad_b29 {t : ℝ} (ht : t ≤ 1 / 2) :
    Real.exp t ≤ 1 + t + 2 * t ^ 2 := by
  have h1t : 0 < 1 - t := by linarith
  have h12t : 0 ≤ 1 - 2 * t := by linarith
  have hlb : 1 - t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
  have hprod_le : (1 - t) * Real.exp t ≤ 1 := by
    have hmul := mul_le_mul_of_nonneg_right hlb (le_of_lt (Real.exp_pos t))
    rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
  have hprod_ge : 1 ≤ (1 - t) * (1 + t + 2 * t ^ 2) := by
    have hid : (1 - t) * (1 + t + 2 * t ^ 2) = 1 + t ^ 2 * (1 - 2 * t) := by ring
    rw [hid]
    nlinarith [sq_nonneg t]
  nlinarith

/-- Elementary `3`-point AM-GM `geomMean3 ≤ arithMean3` directly from `exp_convex_two_b29`. -/
private lemma geomMean3_le_arithMean3_b29 {y0 y1 y2 : ℝ} (h0 : 0 < y0) (h1 : 0 < y1) (h2 : 0 < y2) :
    geomMean3 y0 y1 y2 ≤ arithMean3 y0 y1 y2 :=
  (general_all_s_power_mean_bellman_contraction_and_ordering_continuum.2.2.2 2 1 1 1
    (fun _ => 1) zero_lt_one le_rfl (fun _ => zero_lt_one) 0).2.2.2 |> fun _ => by
      have hG_pos : 0 < geomMean3 y0 y1 y2 := by
        unfold geomMean3; exact Real.rpow_pos_of_pos (mul_pos (mul_pos h0 h1) h2) _
      have hlog : Real.log y0 + Real.log y1 + Real.log y2 = 3 * Real.log (geomMean3 y0 y1 y2) := by
        unfold geomMean3
        rw [Real.log_rpow (mul_pos (mul_pos h0 h1) h2), Real.log_mul (ne_of_gt (mul_pos h0 h1)) (ne_of_gt h2),
          Real.log_mul (ne_of_gt h0) (ne_of_gt h1)]
        ring
      have hle : ∀ y : ℝ, 0 < y → 1 + (Real.log y - Real.log (geomMean3 y0 y1 y2)) ≤ y / geomMean3 y0 y1 y2 := by
        intro y hy
        have h := Real.add_one_le_exp (Real.log y - Real.log (geomMean3 y0 y1 y2))
        rw [Real.exp_sub, Real.exp_log hy, Real.exp_log hG_pos] at h
        linarith
      have hsum : (3 : ℝ) ≤ (y0 + y1 + y2) / geomMean3 y0 y1 y2 := by
        have h0' := hle y0 h0
        have h1' := hle y1 h1
        have h2' := hle y2 h2
        have : (y0 + y1 + y2) / geomMean3 y0 y1 y2 =
            y0 / geomMean3 y0 y1 y2 + y1 / geomMean3 y0 y1 y2 + y2 / geomMean3 y0 y1 y2 := by ring
        linarith
      unfold arithMean3
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 3)]
      have hmul := mul_le_mul_of_nonneg_right hsum (le_of_lt hG_pos)
      rw [div_mul_cancel₀ _ (ne_of_gt hG_pos)] at hmul
      linarith

private lemma h3_pos_b29 (γ : ℝ) : 0 < h3 γ := by
  unfold h3 hGen
  have h1 : 0 < (2 : ℝ) ^ (-γ) := Real.rpow_pos_of_pos (by norm_num) _
  have h2 : 0 < ((3 : ℝ) / 2) ^ γ := Real.rpow_pos_of_pos (by norm_num) _
  linarith

/-! ============================================================================================
    §1. Exact Primal-Bellman (`s > 0` & `s = 0^+` `geomMean3`) `⇒` Unconditional `L^q` Blowup
    ============================================================================================ -/

/-- Quantitative `s → 0^+` `powerMean3` lower bound (ZERO limits, ZERO derivatives!). -/
private lemma powerMean3_ge_exp_mul_geomMean3_b29 {y0 y1 y2 s : ℝ}
    (h0 : 0 < y0) (h1 : 0 < y1) (h2 : 0 < y2) (hs : 0 < s)
    (hM : s * max (|Real.log (y0 / geomMean3 y0 y1 y2)|)
      (max (|Real.log (y1 / geomMean3 y0 y1 y2)|) (|Real.log (y2 / geomMean3 y0 y1 y2)|)) ≤ 1 / 2) :
    let G := geomMean3 y0 y1 y2
    let M := max (|Real.log (y0 / G)|) (max (|Real.log (y1 / G)|) (|Real.log (y2 / G)|))
    Real.exp (-2 * s * M ^ 2) * G ≤ powerMean3 s y0 y1 y2 := by
  dsimp only
  set G := geomMean3 y0 y1 y2
  set x0 := Real.log (y0 / G)
  set x1 := Real.log (y1 / G)
  set x2 := Real.log (y2 / G)
  set M := max (|x0|) (max (|x1|) (|x2|))
  have hG_pos : 0 < G := by
    dsimp only [G]; unfold geomMean3; exact Real.rpow_pos_of_pos (mul_pos (mul_pos h0 h1) h2) _
  have hxsum : x0 + x1 + x2 = 0 := by
    dsimp only [x0, x1, x2, G]
    rw [Real.log_div (ne_of_gt h0) (ne_of_gt hG_pos), Real.log_div (ne_of_gt h1) (ne_of_gt hG_pos),
      Real.log_div (ne_of_gt h2) (ne_of_gt hG_pos)]
    have hlogG : 3 * Real.log (geomMean3 y0 y1 y2) = Real.log y0 + Real.log y1 + Real.log y2 := by
      unfold geomMean3
      rw [Real.log_rpow (mul_pos (mul_pos h0 h1) h2),
        Real.log_mul (ne_of_gt (mul_pos h0 h1)) (ne_of_gt h2),
        Real.log_mul (ne_of_gt h0) (ne_of_gt h1)]
      ring
    linarith
  have hM0 : |x0| ≤ M := le_max_left _ _
  have hM1 : |x1| ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have hM2 : |x2| ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  have hM_nn : 0 ≤ M := le_trans (abs_nonneg x0) hM0
  have hterm : ∀ x : ℝ, |x| ≤ M → Real.exp (-s * x) ≤ 1 - s * x + 2 * s ^ 2 * M ^ 2 := by
    intro x hxM
    have hle_half : -s * x ≤ 1 / 2 := by
      have h1 : -s * x ≤ s * |x| := by
        have hnx : -x ≤ |x| := neg_le_abs x
        nlinarith
      have h2 : s * |x| ≤ s * M := mul_le_mul_of_nonneg_left hxM (le_of_lt hs)
      linarith
    have hq := exp_le_quad_b29 hle_half
    have hsq : (-s * x) ^ 2 ≤ s ^ 2 * M ^ 2 := by
      have hab : x ^ 2 ≤ M ^ 2 := by
        rw [← sq_abs x]
        exact pow_le_pow_left₀ (abs_nonneg x) hxM 2
      have hsq_eq : (-s * x) ^ 2 = s ^ 2 * x ^ 2 := by ring
      rw [hsq_eq]
      exact mul_le_mul_of_nonneg_left hab (sq_nonneg s)
    linarith
  have hy_eq : ∀ y : ℝ, 0 < y → y ^ (-s) = G ^ (-s) * Real.exp (-s * Real.log (y / G)) := by
    intro y hy
    have hyG : y = G * Real.exp (Real.log (y / G)) := by
      rw [Real.exp_log (div_pos hy hG_pos), mul_div_cancel₀ _ (ne_of_gt hG_pos)]
    conv_lhs => rw [hyG]
    rw [Real.mul_rpow (le_of_lt hG_pos) (le_of_lt (Real.exp_pos _)), ← Real.exp_mul]
    congr 2; ring
  have havg_le :
      (Real.exp (-s * x0) + Real.exp (-s * x1) + Real.exp (-s * x2)) / 3 ≤
        Real.exp (2 * s ^ 2 * M ^ 2) := by
    have h0' := hterm x0 hM0
    have h1' := hterm x1 hM1
    have h2' := hterm x2 hM2
    have hlin : (Real.exp (-s * x0) + Real.exp (-s * x1) + Real.exp (-s * x2)) / 3 ≤
        1 + 2 * s ^ 2 * M ^ 2 := by
      have hcancel : s * x0 + s * x1 + s * x2 = 0 := by
        rw [show s * x0 + s * x1 + s * x2 = s * (x0 + x1 + x2) by ring, hxsum, mul_zero]
      linarith
    exact le_trans hlin (by linarith [Real.add_one_le_exp (2 * s ^ 2 * M ^ 2)])
  have hsum_pos : 0 < (Real.exp (-s * x0) + Real.exp (-s * x1) + Real.exp (-s * x2)) / 3 := by
    have := Real.exp_pos (-s * x0)
    have := Real.exp_pos (-s * x1)
    have := Real.exp_pos (-s * x2)
    linarith
  have hpow_le := Real.rpow_le_rpow (le_of_lt hsum_pos) havg_le (le_of_lt (one_div_pos.2 hs))
  have hinv_ge := inv_anti₀ (Real.rpow_pos_of_pos hsum_pos (1 / s)) hpow_le
  have hexp_inv : ((Real.exp (2 * s ^ 2 * M ^ 2)) ^ (1 / s))⁻¹ = Real.exp (-2 * s * M ^ 2) := by
    rw [← Real.exp_mul, ← Real.exp_neg]
    congr 1
    field_simp [ne_of_gt hs]
  rw [hexp_inv] at hinv_ge
  have hpm_eq : powerMean3 s y0 y1 y2 =
      (((Real.exp (-s * x0) + Real.exp (-s * x1) + Real.exp (-s * x2)) / 3) ^ (1 / s))⁻¹ * G := by
    unfold powerMean3
    rw [hy_eq y0 h0, hy_eq y1 h1, hy_eq y2 h2]
    have hfac : (G ^ (-s) * Real.exp (-s * x0) + G ^ (-s) * Real.exp (-s * x1) +
        G ^ (-s) * Real.exp (-s * x2)) / 3 =
        G ^ (-s) * ((Real.exp (-s * x0) + Real.exp (-s * x1) + Real.exp (-s * x2)) / 3) := by ring
    rw [hfac, Real.mul_rpow (le_of_lt (Real.rpow_pos_of_pos hG_pos _)) (le_of_lt hsum_pos),
      ← Real.rpow_mul (le_of_lt hG_pos),
      show (-s) * (-(1 : ℝ) / s) = 1 by field_simp [ne_of_gt hs], Real.rpow_one,
      show -(1 : ℝ) / s = -(1 / s) by ring, Real.rpow_neg (le_of_lt hsum_pos), mul_comm]
  rw [hpm_eq]
  exact mul_le_mul_of_nonneg_right hinv_ge (le_of_lt hG_pos)

/-- Conditional fiber average `μ_k(u_0) := 3^{-(k-L)} ∑_{u ∈ U3 k, u % 3^L = u_0} (gVec k γ u)^{-s}`. -/
private noncomputable def fiberAvgNegS_b29 (L k : ℕ) (γ s : ℝ) (u0 : ℕ) : ℝ :=
  (1 / ((3 : ℝ) ^ (k - L))) *
    ∑ u ∈ (U3 k).filter (fun u => u % 3 ^ L = u0), (gVec k γ u) ^ (-s)

/-- Doubling fiber sum identity: `∑_{u ∈ F(k+1, u0)} f((2u)%3^k) = 3 * ∑_{v ∈ F(k, dbl3 L u0)} f v`. -/
private lemma sum_fiber_dbl_b29 {L k u0 : ℕ} (hL : 2 ≤ L) (hLk : L ≤ k) (hu0 : u0 ∈ U3 L)
    (f : ℕ → ℝ) :
    ∑ u ∈ (U3 (k + 1)).filter (fun u => u % 3 ^ L = u0), f ((2 * u) % 3 ^ k) =
      3 * ∑ v ∈ (U3 k).filter (fun v => v % 3 ^ L = dbl3 L u0), f v := by
  have hdvdLk : 3 ^ L ∣ 3 ^ k := pow_dvd_pow 3 hLk
  have hdvdLk1 : 3 ^ L ∣ 3 ^ (k + 1) := pow_dvd_pow 3 (by omega)
  have hdvd_k : 3 ^ k ∣ 3 ^ (k + 1) := ⟨3, by rw [pow_succ]⟩
  have hu0_lt : u0 < 3 ^ L := (mem_U3_iff_b29.1 hu0).1
  -- Step 1: Reindex via bijection u ↦ dbl3 (k+1) u from F(k+1, u0) to F(k+1, dbl3 L u0)
  have hbij :
      ∑ u ∈ (U3 (k + 1)).filter (fun u => u % 3 ^ L = u0), f ((2 * u) % 3 ^ k) =
      ∑ w ∈ (U3 (k + 1)).filter (fun w => w % 3 ^ L = dbl3 L u0), f (w % 3 ^ k) := by
    refine Finset.sum_nbij' (fun u => dbl3 (k + 1) u) (fun w => half3 (k + 1) w)
      ?_ ?_ ?_ ?_ ?_
    · intro u hu
      simp only [Finset.mem_filter] at hu ⊢
      refine ⟨mem_U3_dbl3_b29 (by omega) hu.1, ?_⟩
      unfold dbl3
      rw [Nat.mod_mod_of_dvd _ hdvdLk1]
      have h2m : (2 * u) % 3 ^ L = (2 * (u % 3 ^ L)) % 3 ^ L := by simp [Nat.mul_mod]
      rw [h2m, hu.2]
    · intro w hw
      simp only [Finset.mem_filter] at hw ⊢
      refine ⟨mem_U3_half3_b29 (by omega) hw.1, ?_⟩
      have hdw : (2 * half3 (k + 1) w) % 3 ^ (k + 1) = w :=
        dbl3_half3_b29 (mem_U3_iff_b29.1 hw.1).1
      have hmodL : dbl3 L (half3 (k + 1) w % 3 ^ L) = dbl3 L u0 := by
        have h1 := congrArg (· % 3 ^ L) hdw
        rw [Nat.mod_mod_of_dvd _ hdvdLk1, hw.2] at h1
        unfold dbl3
        calc (2 * (half3 (k + 1) w % 3 ^ L)) % 3 ^ L
            = (2 * half3 (k + 1) w) % 3 ^ L := by simp [Nat.mul_mod]
          _ = (2 * u0) % 3 ^ L := h1
      have hhalf := congrArg (half3 L) hmodL
      rwa [half3_dbl3_b29 (Nat.mod_lt _ (pow_three_pos_b29 L)), half3_dbl3_b29 hu0_lt] at hhalf
    · intro u hu
      simp only [Finset.mem_filter] at hu
      exact half3_dbl3_b29 (mem_U3_iff_b29.1 hu.1).1
    · intro w hw
      simp only [Finset.mem_filter] at hw
      exact dbl3_half3_b29 (mem_U3_iff_b29.1 hw.1).1
    · intro u _
      unfold dbl3
      rw [Nat.mod_mod_of_dvd _ hdvd_k]
  rw [hbij]
  -- Step 2: 3-to-1 fiber projection w ↦ w % 3^k onto F(k, dbl3 L u0)
  have hpart :
      ∑ w ∈ (U3 (k + 1)).filter (fun w => w % 3 ^ L = dbl3 L u0), f (w % 3 ^ k) =
      ∑ v ∈ (U3 k).filter (fun v => v % 3 ^ L = dbl3 L u0),
        ∑ w ∈ ((U3 (k + 1)).filter (fun w => w % 3 ^ L = dbl3 L u0)).filter (fun w => w % 3 ^ k = v),
          f (w % 3 ^ k) := by
    symm
    refine Finset.sum_fiberwise_of_maps_to (fun w hw => ?_) _
    simp only [Finset.mem_filter, mem_U3_iff_b29] at hw ⊢
    refine ⟨⟨Nat.mod_lt _ (pow_three_pos_b29 k), ?_⟩, ?_⟩
    · rw [Nat.mod_mod_of_dvd _ (three_dvd_pow_three_b29 (by omega))]; exact hw.1.2
    · rw [Nat.mod_mod_of_dvd _ hdvdLk]; exact hw.2
  rw [hpart, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v hv => ?_
  simp only [Finset.mem_filter, mem_U3_iff_b29] at hv
  have hfib_eq :
      ∑ w ∈ ((U3 (k + 1)).filter (fun w => w % 3 ^ L = dbl3 L u0)).filter (fun w => w % 3 ^ k = v),
        f (w % 3 ^ k) =
      ∑ j ∈ Finset.range 3, f ((v + j * 3 ^ k) % 3 ^ k) := by
    refine Finset.sum_nbij' (fun w => w / 3 ^ k) (fun j => v + j * 3 ^ k) ?_ ?_ ?_ ?_ ?_
    · intro w hw
      simp only [Finset.mem_filter, mem_U3_iff_b29, Finset.mem_range] at hw ⊢
      have h3k1 : 3 ^ (k + 1) = 3 ^ k * 3 := by rw [pow_succ]
      exact Nat.div_lt_of_lt_mul (by rw [← h3k1]; exact hw.1.1.1)
    · intro j hj
      simp only [Finset.mem_range, Finset.mem_filter, mem_U3_iff_b29] at hj ⊢
      have h3k1 : 3 ^ (k + 1) = 3 * 3 ^ k := by rw [pow_succ']
      have hlt : v + j * 3 ^ k < 3 ^ (k + 1) := by
        have hm : j * 3 ^ k ≤ 2 * 3 ^ k := Nat.mul_le_mul_right _ (by omega)
        omega
      rcases three_dvd_pow_three_b29 (by omega : 1 ≤ k) with ⟨q3, hq3⟩
      rcases hdvdLk with ⟨qL, hqL⟩
      refine ⟨⟨⟨hlt, ?_⟩, ?_⟩, ?_⟩
      · rw [hq3, show v + j * (3 * q3) = v + 3 * (j * q3) by ring, Nat.add_mul_mod_self_left]
        exact hv.1.2
      · rw [hqL, show v + j * (3 ^ L * qL) = v + (j * qL) * 3 ^ L by ring,
          Nat.add_mul_mod_self_right, hv.2]
      · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hv.1.1]
    · intro w hw
      simp only [Finset.mem_filter] at hw
      have hdiv := Nat.mod_add_div w (3 ^ k)
      rw [hw.2] at hdiv
      linarith
    · intro j _
      rw [Nat.add_mul_div_right _ _ (pow_three_pos_b29 k), Nat.div_eq_of_lt hv.1.1, zero_add]
    · intro w hw
      simp only [Finset.mem_filter] at hw
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hv.1.1, hw.2]
  rw [hfib_eq]
  have hconst : ∀ j ∈ Finset.range 3, f ((v + j * 3 ^ k) % 3 ^ k) = f v := by
    intro j _; rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hv.1.1]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_ofNat]

/-- Active `oddBase3` fiber sum identity onto the `3` `oddLift3` fibers at level `k`. -/
private lemma sum_fiber_oddBase_b29 {L k u0 : ℕ} (hL : 2 ≤ L) (hLk : L ≤ k) (hu0 : u0 ∈ Act3 L)
    (f : ℕ → ℝ) :
    ∑ u ∈ (U3 (k + 1)).filter (fun u => u % 3 ^ L = u0), f (oddBase3 (k + 1) u) =
      (∑ v ∈ (U3 k).filter (fun v => v % 3 ^ L = oddLift3 L u0 0), f v) +
      (∑ v ∈ (U3 k).filter (fun v => v % 3 ^ L = oddLift3 L u0 1), f v) +
      (∑ v ∈ (U3 k).filter (fun v => v % 3 ^ L = oddLift3 L u0 2), f v) := by
  have hdvdLk : 3 ^ L ∣ 3 ^ k := pow_dvd_pow 3 hLk
  have hdvdLk1 : 3 ^ L ∣ 3 ^ (k + 1) := pow_dvd_pow 3 (by omega)
  have hdvd9L : 9 ∣ 3 ^ L := nine_dvd_pow_three_b29 hL
  have h3L : 3 ^ L = 3 * 3 ^ (L - 1) := by
    rcases Nat.exists_eq_add_of_le' (by omega : 1 ≤ L) with ⟨m, rfl⟩
    simp [pow_succ']
  have hu0_act := mem_Act3_iff_b29.1 hu0
  -- Step 1: Bijection u ↦ oddBase3 (k+1) u onto {v ∈ U3 k | v % 3^(L-1) = oddBase3 L u0}
  have hbij :
      ∑ u ∈ (U3 (k + 1)).filter (fun u => u % 3 ^ L = u0), f (oddBase3 (k + 1) u) =
      ∑ v ∈ (U3 k).filter (fun v => v % 3 ^ (L - 1) = oddBase3 L u0), f v := by
    refine Finset.sum_nbij' (fun u => oddBase3 (k + 1) u) (fun v => parentAct3 (k + 1) v)
      ?_ ?_ ?_ ?_ ?_
    · intro u hu
      simp only [Finset.mem_filter] at hu ⊢
      have hu_act : u ∈ Act3 (k + 1) := by
        rw [mem_Act3_iff_b29]
        have huU := mem_U3_iff_b29.1 hu.1
        refine ⟨huU.1, huU.2, ?_⟩
        rw [← Nat.mod_mod_of_dvd u hdvd9L, hu.2]
        exact hu0_act.2.2
      have hvU : oddBase3 (k + 1) u ∈ U3 k := by
        have h := mem_U3_oddBase3_b29 (by omega : 2 ≤ k + 1) hu_act
        simpa using h
      refine ⟨hvU, ?_⟩
      have h3m := three_mul_oddBase3_add_one_mod_b29 (by omega : 2 ≤ k + 1) hu_act
      have hmodL := congrArg (· % 3 ^ L) h3m
      rw [Nat.mod_mod_of_dvd _ hdvdLk1, Nat.mod_mod_of_dvd _ hdvdLk1] at hmodL
      have h2m : (2 * u) % 3 ^ L = (2 * u0) % 3 ^ L := by
        calc (2 * u) % 3 ^ L
            = (2 % 3 ^ L * (u % 3 ^ L)) % 3 ^ L := Nat.mul_mod _ _ _
          _ = (2 % 3 ^ L * (u0 % 3 ^ L)) % 3 ^ L := by rw [hu.2, Nat.mod_eq_of_lt hu0_act.1]
          _ = (2 * u0) % 3 ^ L := (Nat.mul_mod _ _ _).symm
      rw [h2m, ← three_mul_oddBase3_add_one_mod_b29 hL hu0] at hmodL
      have h3v_mod : (3 * oddBase3 (k + 1) u + 1) % 3 ^ L =
          (3 * (oddBase3 (k + 1) u % 3 ^ (L - 1)) + 1) % 3 ^ L := by
        have hq := Nat.mod_add_div (oddBase3 (k + 1) u) (3 ^ (L - 1))
        have hrew : 3 * oddBase3 (k + 1) u + 1 =
            (3 * (oddBase3 (k + 1) u % 3 ^ (L - 1)) + 1) +
              3 ^ L * (oddBase3 (k + 1) u / 3 ^ (L - 1)) := by
          rw [h3L]; linarith
        rw [hrew, Nat.add_mul_mod_self_left]
      rw [h3v_mod] at hmodL
      have hlt1 : 3 * (oddBase3 (k + 1) u % 3 ^ (L - 1)) + 1 < 3 ^ L := by
        have := Nat.mod_lt (oddBase3 (k + 1) u) (pow_three_pos_b29 (L - 1)); omega
      have hlt2 : 3 * oddBase3 L u0 + 1 < 3 ^ L := by
        have := Nat.mod_lt ((2 * u0 - 1) / 3) (pow_three_pos_b29 (L - 1))
        unfold oddBase3; omega
      rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hmodL
      omega
    · intro v hv
      simp only [Finset.mem_filter] at hv ⊢
      have hp_act : parentAct3 (k + 1) v ∈ Act3 (k + 1) := by
        have h := mem_Act3_parentAct3_b29 (by omega : 2 ≤ k + 1) (by simpa using hv.1)
        exact h
      refine ⟨(Finset.mem_filter.1 hp_act).1, ?_⟩
      have hdw : (2 * parentAct3 (k + 1) v) % 3 ^ (k + 1) = (3 * v + 1) % 3 ^ (k + 1) :=
        dbl3_half3_b29 (Nat.mod_lt _ (pow_three_pos_b29 (k + 1)))
      have hmodL := congrArg (· % 3 ^ L) hdw
      rw [Nat.mod_mod_of_dvd _ hdvdLk1, Nat.mod_mod_of_dvd _ hdvdLk1] at hmodL
      have h3v_mod : (3 * v + 1) % 3 ^ L = (3 * (v % 3 ^ (L - 1)) + 1) % 3 ^ L := by
        have hq := Nat.mod_add_div v (3 ^ (L - 1))
        have hrew : 3 * v + 1 = (3 * (v % 3 ^ (L - 1)) + 1) + 3 ^ L * (v / 3 ^ (L - 1)) := by
          rw [h3L]; linarith
        rw [hrew, Nat.add_mul_mod_self_left]
      rw [h3v_mod, hv.2, three_mul_oddBase3_add_one_mod_b29 hL hu0] at hmodL
      have h2m : dbl3 L (parentAct3 (k + 1) v % 3 ^ L) = dbl3 L u0 := by
        unfold dbl3
        calc (2 * (parentAct3 (k + 1) v % 3 ^ L)) % 3 ^ L
            = (2 * parentAct3 (k + 1) v) % 3 ^ L := by simp [Nat.mul_mod]
          _ = (2 * u0) % 3 ^ L := hmodL
      have hhalf := congrArg (half3 L) h2m
      rwa [half3_dbl3_b29 (Nat.mod_lt _ (pow_three_pos_b29 L)), half3_dbl3_b29 hu0_act.1] at hhalf
    · intro u hu
      simp only [Finset.mem_filter] at hu
      have hu_act : u ∈ Act3 (k + 1) := by
        rw [mem_Act3_iff_b29]
        have huU := mem_U3_iff_b29.1 hu.1
        exact ⟨huU.1, huU.2, by rw [← Nat.mod_mod_of_dvd u hdvd9L, hu.2]; exact hu0_act.2.2⟩
      exact parentAct3_oddBase3_b29 (by omega : 2 ≤ k + 1) hu_act
    · intro v hv
      simp only [Finset.mem_filter] at hv
      exact oddBase3_parentAct3_b29 (by omega : 2 ≤ k + 1) (by simpa using hv.1)
    · intro _ _; rfl
  rw [hbij]
  -- Step 2: Partition by j = (v % 3^L) / 3^(L-1) ∈ {0, 1, 2}
  have hpart :
      ∑ v ∈ (U3 k).filter (fun v => v % 3 ^ (L - 1) = oddBase3 L u0), f v =
      ∑ j ∈ Finset.range 3,
        ∑ v ∈ ((U3 k).filter (fun v => v % 3 ^ (L - 1) = oddBase3 L u0)).filter
            (fun v => (v % 3 ^ L) / 3 ^ (L - 1) = j), f v := by
    symm
    refine Finset.sum_fiberwise_of_maps_to (fun v _ => ?_) _
    rw [Finset.mem_range]
    have hlt := Nat.mod_lt v (pow_three_pos_b29 L)
    exact Nat.div_lt_of_lt_mul (by rw [mul_comm, ← h3L]; exact hlt)
  rw [hpart, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  have hfib : ∀ j : ℕ, j < 3 →
      ((U3 k).filter (fun v => v % 3 ^ (L - 1) = oddBase3 L u0)).filter
        (fun v => (v % 3 ^ L) / 3 ^ (L - 1) = j) =
      (U3 k).filter (fun v => v % 3 ^ L = oddLift3 L u0 j) := by
    intro j hj
    ext v
    simp only [Finset.mem_filter]
    have hdvd_L1L : 3 ^ (L - 1) ∣ 3 ^ L := ⟨3, by rw [h3L]; ring⟩
    constructor
    · rintro ⟨⟨hvU, hv1⟩, hv2⟩
      refine ⟨hvU, ?_⟩
      have hq := Nat.mod_add_div (v % 3 ^ L) (3 ^ (L - 1))
      rw [Nat.mod_mod_of_dvd _ hdvd_L1L, hv1, hv2] at hq
      unfold oddLift3 oddBase3 at *
      linarith
    · rintro ⟨hvU, hvL⟩
      have hlt_b : oddBase3 L u0 < 3 ^ (L - 1) := Nat.mod_lt _ (pow_three_pos_b29 (L - 1))
      refine ⟨⟨hvU, ?_⟩, ?_⟩
      · rw [← Nat.mod_mod_of_dvd v hdvd_L1L, hvL]
        unfold oddLift3 oddBase3 at *
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt_b]
      · rw [hvL]
        unfold oddLift3 oddBase3 at *
        rw [Nat.add_mul_div_right _ _ (pow_three_pos_b29 (L - 1)),
          Nat.div_eq_of_lt hlt_b, zero_add]
  rw [hfib 0 (by omega), hfib 1 (by omega), hfib 2 (by omega)]

/-- One-step primal `bellmanOp L γ (powerMean3 s)` contraction on conditional fibers `fiberAvgNegS_b29`. -/
private lemma primal_powerMean_fiber_step_b29 {L k : ℕ} (hL : 2 ≤ L) (hLk : L ≤ k)
    (γ s lam A : ℝ) (hs : 0 < s) (hA : 0 < A) (hlam : 0 < lam)
    {y : ℕ → ℝ} (hy_pos : ∀ u ∈ U3 L, 0 < y u)
    (hbell : ∀ u ∈ U3 L, lam * y u ≤ bellmanOp L γ (powerMean3 s) y u)
    (hIH : ∀ v ∈ U3 L, fiberAvgNegS_b29 L k γ s v ≤ A * (y v) ^ (-s)) :
    ∀ u0 ∈ U3 L, fiberAvgNegS_b29 L (k + 1) γ s u0 ≤ (lam ^ (-s) * A) * (y u0) ^ (-s) := by
  intro u0 hu0
  have hdvd9L : 9 ∣ 3 ^ L := nine_dvd_pow_three_b29 hL
  have h3pow_eq : (3 : ℝ) ^ (k + 1 - L) = 3 * (3 : ℝ) ^ (k - L) := by
    rw [show k + 1 - L = (k - L) + 1 by omega, pow_succ']
  have h3pow_pos : (0 : ℝ) < (3 : ℝ) ^ (k - L) := pow_pos (by norm_num) _
  have h3pow1_pos : (0 : ℝ) < (3 : ℝ) ^ (k + 1 - L) := pow_pos (by norm_num) _
  have hdbl_mem : dbl3 L u0 ∈ U3 L := mem_U3_dbl3_b29 (by omega) hu0
  have ha_pos : 0 < (2 : ℝ) ^ (-γ) * y (dbl3 L u0) :=
    mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (hy_pos _ hdbl_mem)
  have hhold := general_all_s_power_mean_bellman_contraction_and_ordering_continuum.1
  have hhold_eq := general_all_s_power_mean_bellman_contraction_and_ordering_continuum.2.1
  by_cases hact : u0 % 9 = 2 ∨ u0 % 9 = 8
  · have hu0_act : u0 ∈ Act3 L := Finset.mem_filter.2 ⟨hu0, hact⟩
    have hl0 : oddLift3 L u0 0 ∈ U3 L := mem_U3_oddLift3_b29 0 hL hu0_act (by omega)
    have hl1 : oddLift3 L u0 1 ∈ U3 L := mem_U3_oddLift3_b29 1 hL hu0_act (by omega)
    have hl2 : oddLift3 L u0 2 ∈ U3 L := mem_U3_oddLift3_b29 2 hL hu0_act (by omega)
    set pm := powerMean3 s (y (oddLift3 L u0 0)) (y (oddLift3 L u0 1)) (y (oddLift3 L u0 2))
    have hpm_pos : 0 < pm := by
      dsimp only [pm]; unfold powerMean3
      refine Real.rpow_pos_of_pos ?_ _
      have := Real.rpow_pos_of_pos (hy_pos _ hl0) (-s)
      have := Real.rpow_pos_of_pos (hy_pos _ hl1) (-s)
      have := Real.rpow_pos_of_pos (hy_pos _ hl2) (-s)
      linarith
    set aY := (2 : ℝ) ^ (-γ) * y (dbl3 L u0)
    set bY := ((3 : ℝ) / 2) ^ γ * pm
    have hb_pos : 0 < bY := mul_pos (Real.rpow_pos_of_pos (by norm_num) _) hpm_pos
    set θ := aY / (aY + bY)
    have hθ0 : 0 ≤ θ := le_of_lt (div_pos ha_pos (add_pos ha_pos hb_pos))
    have hθ1 : θ ≤ 1 := by
      dsimp only [θ]; rw [div_le_one (add_pos ha_pos hb_pos)]; linarith
    have hpt : ∀ u ∈ (U3 (k + 1)).filter (fun u => u % 3 ^ L = u0),
        (gVec (k + 1) γ u) ^ (-s) ≤
          θ ^ (1 + s) * (2 : ℝ) ^ (s * γ) * (gVec k γ ((2 * u) % 3 ^ k)) ^ (-s) +
          (1 - θ) ^ (1 + s) * ((2 : ℝ) / 3) ^ (s * γ) * (gVec k γ (oddBase3 (k + 1) u)) ^ (-s) := by
      intro u hu
      simp only [Finset.mem_filter] at hu
      have hu_act9 : u % 9 = 2 ∨ u % 9 = 8 := by
        rw [← Nat.mod_mod_of_dvd u hdvd9L, hu.2]; exact hact
      have hg_eq : gVec (k + 1) γ u =
          (2 : ℝ) ^ (-γ) * gVec k γ ((2 * u) % 3 ^ k) +
          ((3 : ℝ) / 2) ^ γ * gVec k γ (oddBase3 (k + 1) u) := by
        have hgk1 : gVec (k + 1) γ u = Tgamma (k + 1) γ (gVec k γ) u := by
          cases k with
          | zero => omega
          | succ m => rfl
        rw [hgk1]; unfold Tgamma
        rw [show k + 1 - 1 = k by omega]
        simp only [hu_act9, ↓reduceIte]
      rw [hg_eq]
      have hg1_pos : 0 < (2 : ℝ) ^ (-γ) * gVec k γ ((2 * u) % 3 ^ k) :=
        mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (gVec_pos_b29 k γ _)
      have hg2_pos : 0 < ((3 : ℝ) / 2) ^ γ * gVec k γ (oddBase3 (k + 1) u) :=
        mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (gVec_pos_b29 k γ _)
      have hsp := hhold _ _ θ s hg1_pos hg2_pos hθ0 hθ1 hs
      have hw1 : ((2 : ℝ) ^ (-γ)) ^ (-s) = (2 : ℝ) ^ (s * γ) := by
        rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; congr 1; ring
      have hw2 : (((3 : ℝ) / 2) ^ γ) ^ (-s) = ((2 : ℝ) / 3) ^ (s * γ) := by
        rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3 / 2),
          show γ * -s = -(s * γ) by ring, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3 / 2),
          ← Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 3 / 2), inv_div]
      rw [Real.mul_rpow (le_of_lt (Real.rpow_pos_of_pos (by norm_num) _))
            (le_of_lt (gVec_pos_b29 k γ _)),
        Real.mul_rpow (le_of_lt (Real.rpow_pos_of_pos (by norm_num) _))
            (le_of_lt (gVec_pos_b29 k γ _)),
        hw1, hw2] at hsp
      linarith
    have hsum_le := Finset.sum_le_sum hpt
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      sum_fiber_dbl_b29 hL hLk hu0 (fun v => (gVec k γ v) ^ (-s)),
      sum_fiber_oddBase_b29 hL hLk hu0_act (fun v => (gVec k γ v) ^ (-s))] at hsum_le
    -- Divide by 3^(k+1-L) = 3 * 3^(k-L)
    have havg_le :
        fiberAvgNegS_b29 L (k + 1) γ s u0 ≤
          θ ^ (1 + s) * (2 : ℝ) ^ (s * γ) * fiberAvgNegS_b29 L k γ s (dbl3 L u0) +
          (1 - θ) ^ (1 + s) * ((2 : ℝ) / 3) ^ (s * γ) *
            ((fiberAvgNegS_b29 L k γ s (oddLift3 L u0 0) +
              fiberAvgNegS_b29 L k γ s (oddLift3 L u0 1) +
              fiberAvgNegS_b29 L k γ s (oddLift3 L u0 2)) / 3) := by
      unfold fiberAvgNegS_b29
      have hmul := mul_le_mul_of_nonneg_left hsum_le (one_div_nonneg.2 (le_of_lt h3pow1_pos))
      have hrhs_eq :
          (1 / (3 : ℝ) ^ (k + 1 - L)) *
            (θ ^ (1 + s) * (2 : ℝ) ^ (s * γ) *
                (3 * ∑ v ∈ (U3 k).filter (fun v => v % 3 ^ L = dbl3 L u0), (gVec k γ v) ^ (-s)) +
             (1 - θ) ^ (1 + s) * ((2 : ℝ) / 3) ^ (s * γ) *
                ((∑ v ∈ (U3 k).filter (fun v => v % 3 ^ L = oddLift3 L u0 0), (gVec k γ v) ^ (-s)) +
                 (∑ v ∈ (U3 k).filter (fun v => v % 3 ^ L = oddLift3 L u0 1), (gVec k γ v) ^ (-s)) +
                 (∑ v ∈ (U3 k).filter (fun v => v % 3 ^ L = oddLift3 L u0 2), (gVec k γ v) ^ (-s)))) =
          θ ^ (1 + s) * (2 : ℝ) ^ (s * γ) *
            ((1 / (3 : ℝ) ^ (k - L)) *
              ∑ v ∈ (U3 k).filter (fun v => v % 3 ^ L = dbl3 L u0), (gVec k γ v) ^ (-s)) +
          (1 - θ) ^ (1 + s) * ((2 : ℝ) / 3) ^ (s * γ) *
            (((1 / (3 : ℝ) ^ (k - L)) *
                ∑ v ∈ (U3 k).filter (fun v => v % 3 ^ L = oddLift3 L u0 0), (gVec k γ v) ^ (-s) +
              (1 / (3 : ℝ) ^ (k - L)) *
                ∑ v ∈ (U3 k).filter (fun v => v % 3 ^ L = oddLift3 L u0 1), (gVec k γ v) ^ (-s) +
              (1 / (3 : ℝ) ^ (k - L)) *
                ∑ v ∈ (U3 k).filter (fun v => v % 3 ^ L = oddLift3 L u0 2), (gVec k γ v) ^ (-s)) / 3) := by
        rw [h3pow_eq]
        field_simp [ne_of_gt h3pow_pos]
      linarith
    -- Plug IH into both terms!
    have hpm_neg : ((y (oddLift3 L u0 0)) ^ (-s) + (y (oddLift3 L u0 1)) ^ (-s) +
        (y (oddLift3 L u0 2)) ^ (-s)) / 3 = pm ^ (-s) := by
      dsimp only [pm]; unfold powerMean3
      have harg_pos : 0 < ((y (oddLift3 L u0 0)) ^ (-s) + (y (oddLift3 L u0 1)) ^ (-s) +
          (y (oddLift3 L u0 2)) ^ (-s)) / 3 := by
        have := Real.rpow_pos_of_pos (hy_pos _ hl0) (-s)
        have := Real.rpow_pos_of_pos (hy_pos _ hl1) (-s)
        have := Real.rpow_pos_of_pos (hy_pos _ hl2) (-s)
        linarith
      rw [← Real.rpow_mul (le_of_lt harg_pos),
        show -(1 : ℝ) / s * -s = 1 by field_simp [ne_of_gt hs], Real.rpow_one]
    have ht1 : θ ^ (1 + s) * (2 : ℝ) ^ (s * γ) * fiberAvgNegS_b29 L k γ s (dbl3 L u0) ≤
        A * (θ ^ (1 + s) * aY ^ (-s)) := by
      have hih := hIH _ hdbl_mem
      have hnn : 0 ≤ θ ^ (1 + s) * (2 : ℝ) ^ (s * γ) :=
        mul_nonneg (Real.rpow_nonneg hθ0 _) (Real.rpow_nonneg (by norm_num) _)
      have hmul := mul_le_mul_of_nonneg_left hih hnn
      have ha_pow : aY ^ (-s) = (2 : ℝ) ^ (s * γ) * (y (dbl3 L u0)) ^ (-s) := by
        dsimp only [aY]
        rw [Real.mul_rpow (le_of_lt (Real.rpow_pos_of_pos (by norm_num) _))
              (le_of_lt (hy_pos _ hdbl_mem)),
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        congr 2; ring
      rw [ha_pow]; linarith
    have ht2 : (1 - θ) ^ (1 + s) * ((2 : ℝ) / 3) ^ (s * γ) *
          ((fiberAvgNegS_b29 L k γ s (oddLift3 L u0 0) +
            fiberAvgNegS_b29 L k γ s (oddLift3 L u0 1) +
            fiberAvgNegS_b29 L k γ s (oddLift3 L u0 2)) / 3) ≤
        A * ((1 - θ) ^ (1 + s) * bY ^ (-s)) := by
      have hih0 := hIH _ hl0
      have hih1 := hIH _ hl1
      have hih2 := hIH _ hl2
      have havg3 : (fiberAvgNegS_b29 L k γ s (oddLift3 L u0 0) +
            fiberAvgNegS_b29 L k γ s (oddLift3 L u0 1) +
            fiberAvgNegS_b29 L k γ s (oddLift3 L u0 2)) / 3 ≤ A * pm ^ (-s) := by
        rw [← hpm_neg]; linarith
      have hnn : 0 ≤ (1 - θ) ^ (1 + s) * ((2 : ℝ) / 3) ^ (s * γ) :=
        mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (by norm_num) _)
      have hmul := mul_le_mul_of_nonneg_left havg3 hnn
      have hb_pow : bY ^ (-s) = ((2 : ℝ) / 3) ^ (s * γ) * pm ^ (-s) := by
        dsimp only [bY]
        rw [Real.mul_rpow (le_of_lt (Real.rpow_pos_of_pos (by norm_num) _)) (le_of_lt hpm_pos),
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3 / 2),
          show γ * -s = -(s * γ) by ring, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3 / 2),
          ← Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 3 / 2), inv_div]
      rw [hb_pow]; linarith
    have heq_ab : θ ^ (1 + s) * aY ^ (-s) + (1 - θ) ^ (1 + s) * bY ^ (-s) = (aY + bY) ^ (-s) :=
      hhold_eq aY bY s ha_pos hb_pos
    have hbell_u : lam * y u0 ≤ aY + bY := by
      have h := hbell u0 hu0
      unfold bellmanOp at h
      simp only [hact, ↓reduceIte] at h
      exact h
    have hpow_bell : (aY + bY) ^ (-s) ≤ lam ^ (-s) * (y u0) ^ (-s) := by
      rw [Real.rpow_neg (le_of_lt (add_pos ha_pos hb_pos)),
        ← Real.mul_rpow (le_of_lt hlam) (le_of_lt (hy_pos u0 hu0)),
        Real.rpow_neg (le_of_lt (mul_pos hlam (hy_pos u0 hu0)))]
      exact inv_anti₀ (Real.rpow_pos_of_pos (mul_pos hlam (hy_pos u0 hu0)) s)
        (Real.rpow_le_rpow (le_of_lt (mul_pos hlam (hy_pos u0 hu0))) hbell_u (le_of_lt hs))
    have hfin := mul_le_mul_of_nonneg_left hpow_bell (le_of_lt hA)
    calc fiberAvgNegS_b29 L (k + 1) γ s u0
        ≤ A * (θ ^ (1 + s) * aY ^ (-s) + (1 - θ) ^ (1 + s) * bY ^ (-s)) := by linarith
      _ = A * (aY + bY) ^ (-s) := by rw [heq_ab]
      _ ≤ A * (lam ^ (-s) * (y u0) ^ (-s)) := hfin
      _ = (lam ^ (-s) * A) * (y u0) ^ (-s) := by ring
  · -- Inactive state u0: exact doubling branch only!
    have hpt : ∀ u ∈ (U3 (k + 1)).filter (fun u => u % 3 ^ L = u0),
        (gVec (k + 1) γ u) ^ (-s) =
          (2 : ℝ) ^ (s * γ) * (gVec k γ ((2 * u) % 3 ^ k)) ^ (-s) := by
      intro u hu
      simp only [Finset.mem_filter] at hu
      have hu_inact : ¬ (u % 9 = 2 ∨ u % 9 = 8) := by
        rw [← Nat.mod_mod_of_dvd u hdvd9L, hu.2]; exact hact
      have hg_eq : gVec (k + 1) γ u = (2 : ℝ) ^ (-γ) * gVec k γ ((2 * u) % 3 ^ k) := by
        have hgk1 : gVec (k + 1) γ u = Tgamma (k + 1) γ (gVec k γ) u := by
          cases k with
          | zero => omega
          | succ m => rfl
        rw [hgk1]; unfold Tgamma
        rw [show k + 1 - 1 = k by omega]
        simp only [hu_inact, ↓reduceIte, add_zero]
      rw [hg_eq, Real.mul_rpow (le_of_lt (Real.rpow_pos_of_pos (by norm_num) _))
            (le_of_lt (gVec_pos_b29 k γ _)),
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 2; ring
    have havg_eq : fiberAvgNegS_b29 L (k + 1) γ s u0 =
        (2 : ℝ) ^ (s * γ) * fiberAvgNegS_b29 L k γ s (dbl3 L u0) := by
      unfold fiberAvgNegS_b29
      rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum,
        sum_fiber_dbl_b29 hL hLk hu0 (fun v => (gVec k γ v) ^ (-s)), h3pow_eq]
      field_simp [ne_of_gt h3pow_pos]
    rw [havg_eq]
    have hih := hIH _ hdbl_mem
    have hmul := mul_le_mul_of_nonneg_left hih (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (s * γ))
    have hbell_u : lam * y u0 ≤ (2 : ℝ) ^ (-γ) * y (dbl3 L u0) := by
      have h := hbell u0 hu0
      unfold bellmanOp at h
      simp only [hact, ↓reduceIte, add_zero] at h
      exact h
    have ha_pow : ((2 : ℝ) ^ (-γ) * y (dbl3 L u0)) ^ (-s) =
        (2 : ℝ) ^ (s * γ) * (y (dbl3 L u0)) ^ (-s) := by
      rw [Real.mul_rpow (le_of_lt (Real.rpow_pos_of_pos (by norm_num) _))
            (le_of_lt (hy_pos _ hdbl_mem)),
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 2; ring
    have hpow_bell : ((2 : ℝ) ^ (-γ) * y (dbl3 L u0)) ^ (-s) ≤ lam ^ (-s) * (y u0) ^ (-s) := by
      rw [Real.rpow_neg (le_of_lt ha_pos),
        ← Real.mul_rpow (le_of_lt hlam) (le_of_lt (hy_pos u0 hu0)),
        Real.rpow_neg (le_of_lt (mul_pos hlam (hy_pos u0 hu0)))]
      exact inv_anti₀ (Real.rpow_pos_of_pos (mul_pos hlam (hy_pos u0 hu0)) s)
        (Real.rpow_le_rpow (le_of_lt (mul_pos hlam (hy_pos u0 hu0))) hbell_u (le_of_lt hs))
    rw [ha_pow] at hpow_bell
    have hfin := mul_le_mul_of_nonneg_left hpow_bell (le_of_lt hA)
    calc (2 : ℝ) ^ (s * γ) * fiberAvgNegS_b29 L k γ s (dbl3 L u0)
        ≤ (2 : ℝ) ^ (s * γ) * (A * (y (dbl3 L u0)) ^ (-s)) := hmul
      _ = A * ((2 : ℝ) ^ (s * γ) * (y (dbl3 L u0)) ^ (-s)) := by ring
      _ ≤ A * (lam ^ (-s) * (y u0) ^ (-s)) := hfin
      _ = (lam ^ (-s) * A) * (y u0) ^ (-s) := by ring

/-- Global mean equals average over `U3 L` of `fiberAvgNegS_b29`. -/
private lemma global_mean_eq_avg_fiberAvg_b29 {L k : ℕ} (hL : 2 ≤ L) (hLk : L ≤ k) (γ s : ℝ) :
    (1 / ((U3 k).card : ℝ)) * ∑ u ∈ U3 k, (gVec k γ u) ^ (-s) =
      (1 / ((U3 L).card : ℝ)) * ∑ u0 ∈ U3 L, fiberAvgNegS_b29 L k γ s u0 := by
  have hdvdLk : 3 ^ L ∣ 3 ^ k := pow_dvd_pow 3 hLk
  have hpart :
      ∑ u ∈ U3 k, (gVec k γ u) ^ (-s) =
      ∑ u0 ∈ U3 L, ∑ u ∈ (U3 k).filter (fun u => u % 3 ^ L = u0), (gVec k γ u) ^ (-s) := by
    symm
    refine Finset.sum_fiberwise_of_maps_to (fun u hu => ?_) _
    rw [mem_U3_iff_b29] at hu ⊢
    exact ⟨Nat.mod_lt _ (pow_three_pos_b29 L),
      by rw [Nat.mod_mod_of_dvd _ (three_dvd_pow_three_b29 (by omega))]; exact hu.2⟩
  have hcard : ((U3 k).card : ℝ) = ((U3 L).card : ℝ) * (3 : ℝ) ^ (k - L) := by
    rw [card_U3_eq_b29 (by omega), card_U3_eq_b29 (by omega)]
    push_cast
    rw [mul_assoc, ← pow_add, show L - 1 + (k - L) = k - 1 by omega]
  unfold fiberAvgNegS_b29
  rw [← Finset.mul_sum, ← hpart, hcard]
  have hLpos := card_U3_pos_real_b29 (by omega : 1 ≤ L)
  have h3pos : (0 : ℝ) < (3 : ℝ) ^ (k - L) := pow_pos (by norm_num) _
  field_simp [ne_of_gt hLpos, ne_of_gt h3pos]

/-- Primal `bellmanOp L γ (powerMean3 s)` (`s > 0`, `λ > 1`) implies unconditional exponential
`E[(gVec k γ)^{-s}]` decay AND unconditional exponential `kappaQ k q p` blowup for ALL `q > 1`. -/
private lemma primal_powerMean_to_kappaQ_b29 {L : ℕ} (hL : 2 ≤ L) (γ s lam : ℝ)
    (hs : 0 < s) (hlam : 1 < lam) {y : ℕ → ℝ} (hy_pos : ∀ u ∈ U3 L, 0 < y u)
    (hbell : ∀ u ∈ U3 L, lam * y u ≤ bellmanOp L γ (powerMean3 s) y u) :
    ∃ C > 0,
      (∀ k : ℕ, L ≤ k →
        (1 / ((U3 k).card : ℝ)) * ∑ u ∈ U3 k, (gVec k γ u) ^ (-s) ≤ C * (lam ^ (-s)) ^ (k - L)) ∧
      (∀ (k : ℕ) (q : ℝ) (p : ℕ → ℝ), L ≤ k → 1 < q → KLFeasible3 k γ p →
        C ^ (-(q - 1)) * (lam ^ (s * (q - 1))) ^ (k - L) ≤ kappaQ k q p) := by
  have hlam0 : 0 < lam := by linarith
  set A0 : ℝ := 1 + ∑ u ∈ U3 L, (y u / gVec L γ u) ^ s
  have hA0_pos : 0 < A0 := by
    have hnn : 0 ≤ ∑ u ∈ U3 L, (y u / gVec L γ u) ^ s :=
      Finset.sum_nonneg fun u hu => le_of_lt (Real.rpow_pos_of_pos (div_pos (hy_pos u hu) (gVec_pos_b29 L γ u)) s)
    dsimp only [A0]; linarith
  have hbase : ∀ u0 ∈ U3 L, fiberAvgNegS_b29 L L γ s u0 ≤ A0 * (y u0) ^ (-s) := by
    intro u0 hu0
    have hfib_eq : (U3 L).filter (fun u => u % 3 ^ L = u0) = {u0} := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hu, hmod⟩
        rwa [Nat.mod_eq_of_lt (mem_U3_iff_b29.1 hu).1] at hmod
      · rintro rfl
        exact ⟨hu0, Nat.mod_eq_of_lt (mem_U3_iff_b29.1 hu0).1⟩
    have hf0 : fiberAvgNegS_b29 L L γ s u0 = (gVec L γ u0) ^ (-s) := by
      unfold fiberAvgNegS_b29
      rw [Nat.sub_self, pow_zero, div_one, one_mul, hfib_eq, Finset.sum_singleton]
    rw [hf0]
    have hle_A0 : (y u0 / gVec L γ u0) ^ s ≤ A0 := by
      have hterm := Finset.single_le_sum
        (fun u hu => le_of_lt (Real.rpow_pos_of_pos (div_pos (hy_pos u hu) (gVec_pos_b29 L γ u)) s)) hu0
      dsimp only [A0]; linarith
    have hmul := mul_le_mul_of_nonneg_right hle_A0 (le_of_lt (Real.rpow_pos_of_pos (hy_pos u0 hu0) (-s)))
    have hcancel : (y u0 / gVec L γ u0) ^ s * (y u0) ^ (-s) = (gVec L γ u0) ^ (-s) := by
      rw [Real.div_rpow (le_of_lt (hy_pos u0 hu0)) (le_of_lt (gVec_pos_b29 L γ u0)),
        div_mul_eq_mul_div, ← Real.rpow_add (hy_pos u0 hu0), add_neg_cancel, Real.rpow_zero,
        one_div, Real.rpow_neg (le_of_lt (gVec_pos_b29 L γ u0))]
    linarith
  have hind : ∀ m : ℕ, ∀ u0 ∈ U3 L,
      fiberAvgNegS_b29 L (L + m) γ s u0 ≤ ((lam ^ (-s)) ^ m * A0) * (y u0) ^ (-s) := by
    intro m
    induction m with
    | zero => simpa using hbase
    | succ n ih =>
      intro u0 hu0
      have hstep := primal_powerMean_fiber_step_b29 (k := L + n) hL (by omega) γ s lam
        ((lam ^ (-s)) ^ n * A0) hs (mul_pos (pow_pos (Real.rpow_pos_of_pos hlam0 _) _) hA0_pos)
        hlam0 hy_pos hbell ih u0 hu0
      have hadd : L + (n + 1) = (L + n) + 1 := by omega
      rw [hadd, pow_succ']
      linarith
  set Ymean : ℝ := (1 / ((U3 L).card : ℝ)) * ∑ u0 ∈ U3 L, (y u0) ^ (-s)
  have hYmean_pos : 0 < Ymean := by
    refine mul_pos (one_div_pos.2 (card_U3_pos_real_b29 (by omega))) ?_
    refine Finset.sum_pos (fun u0 hu0 => Real.rpow_pos_of_pos (hy_pos u0 hu0) (-s)) ?_
    exact Finset.card_pos.1 (by rw [card_U3_eq_b29 (by omega)]; positivity)
  set C : ℝ := A0 * Ymean
  have hC_pos : 0 < C := mul_pos hA0_pos hYmean_pos
  have hdec : ∀ k : ℕ, L ≤ k →
      (1 / ((U3 k).card : ℝ)) * ∑ u ∈ U3 k, (gVec k γ u) ^ (-s) ≤ C * (lam ^ (-s)) ^ (k - L) := by
    intro k hLk
    rw [global_mean_eq_avg_fiberAvg_b29 hL hLk γ s]
    have hsum_le : ∑ u0 ∈ U3 L, fiberAvgNegS_b29 L k γ s u0 ≤
        ((lam ^ (-s)) ^ (k - L) * A0) * ∑ u0 ∈ U3 L, (y u0) ^ (-s) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun u0 hu0 => ?_
      have h := hind (k - L) u0 hu0
      rwa [show L + (k - L) = k by omega] at h
    have hmul := mul_le_mul_of_nonneg_left hsum_le
      (one_div_nonneg.2 (le_of_lt (card_U3_pos_real_b29 (k := L) (by omega))))
    dsimp only [C, Ymean]
    linarith
  refine ⟨C, hC_pos, hdec, ?_⟩
  intro k q p hLk hq hp
  have hqm1 : 0 < q - 1 := by linarith
  have hmean_pos : 0 < (1 / ((U3 k).card : ℝ)) * ∑ u ∈ U3 k, (gVec k γ u) ^ (-s) := by
    refine mul_pos (one_div_pos.2 (card_U3_pos_real_b29 (by omega))) ?_
    refine Finset.sum_pos (fun u _ => Real.rpow_pos_of_pos (gVec_pos_b29 k γ u) _) ?_
    exact Finset.card_pos.1 (by rw [card_U3_eq_b29 (by omega)]; positivity)
  have hholder := zero_solver_analytic_wall1_to_wall2_lq_bridge.2.2.2.2.2.2.1 k γ q s p
    (by omega) hq hs hp
  have hdk := hdec k hLk
  have hCr_pos : 0 < C * (lam ^ (-s)) ^ (k - L) :=
    mul_pos hC_pos (pow_pos (Real.rpow_pos_of_pos hlam0 _) _)
  have hrev : (C * (lam ^ (-s)) ^ (k - L)) ^ (-(q - 1)) ≤
      ((1 / ((U3 k).card : ℝ)) * ∑ u ∈ U3 k, (gVec k γ u) ^ (-s)) ^ (-(q - 1)) := by
    rw [Real.rpow_neg (le_of_lt hCr_pos), Real.rpow_neg (le_of_lt hmean_pos)]
    exact inv_anti₀ (Real.rpow_pos_of_pos hmean_pos _)
      (Real.rpow_le_rpow (le_of_lt hmean_pos) hdk (le_of_lt hqm1))
  have hrhs_eq : (C * (lam ^ (-s)) ^ (k - L)) ^ (-(q - 1)) =
      C ^ (-(q - 1)) * (lam ^ (s * (q - 1))) ^ (k - L) := by
    rw [Real.mul_rpow (le_of_lt hC_pos) (le_of_lt (pow_pos (Real.rpow_pos_of_pos hlam0 _) _))]
    congr 1
    rw [← Real.rpow_natCast (lam ^ (-s)) (k - L),
      ← Real.rpow_mul (le_of_lt (Real.rpow_pos_of_pos hlam0 _)),
      ← Real.rpow_mul (le_of_lt hlam0),
      show (-s) * (((k - L : ℕ) : ℝ) * -(q - 1)) = (s * (q - 1)) * ((k - L : ℕ) : ℝ) by ring,
      Real.rpow_mul (le_of_lt hlam0), Real.rpow_natCast]
  rw [hrhs_eq] at hrev
  exact le_trans hrev hholder

/-- Primal `bellmanOp L γ geomMean3` (`s = 0^+`, `λ > 1`) implies unconditional exponential
`kappaQ k q p` blowup for ALL `q > 1` via quantitative `s → 0^+` continuity! -/
private lemma primal_geomMean_to_kappaQ_b29 {L : ℕ} (hL : 2 ≤ L) (γ lam : ℝ)
    (hlam : 1 < lam) {y : ℕ → ℝ} (hy_pos : ∀ u ∈ U3 L, 0 < y u)
    (hbell : ∀ u ∈ U3 L, lam * y u ≤ bellmanOp L γ geomMean3 y u) :
    ∃ s : ℝ, 0 < s ∧ ∃ C : ℝ, 0 < C ∧ ∃ r : ℝ, 1 < r ∧
      (∀ k : ℕ, L ≤ k →
        (1 / ((U3 k).card : ℝ)) * ∑ u ∈ U3 k, (gVec k γ u) ^ (-s) ≤ C * (r⁻¹) ^ (k - L)) ∧
      (∀ (k : ℕ) (q : ℝ) (p : ℕ → ℝ), L ≤ k → 1 < q → KLFeasible3 k γ p →
        C ^ (-(q - 1)) * (r ^ (q - 1)) ^ (k - L) ≤ kappaQ k q p) := by
  let fM : ℕ → ℝ := fun u =>
    if u % 9 = 2 ∨ u % 9 = 8 then
      let G := geomMean3 (y (oddLift3 L u 0)) (y (oddLift3 L u 1)) (y (oddLift3 L u 2))
      max (|Real.log (y (oddLift3 L u 0) / G)|)
        (max (|Real.log (y (oddLift3 L u 1) / G)|) (|Real.log (y (oddLift3 L u 2) / G)|))
    else 0
  have hfM_nn : ∀ u ∈ U3 L, 0 ≤ fM u := by
    intro u _
    dsimp only [fM]
    split_ifs
    · exact le_trans (abs_nonneg _) (le_max_left _ _)
    · exact le_rfl
  set M : ℝ := 1 + ∑ u ∈ U3 L, fM u
  have hM_ge1 : 1 ≤ M := by
    dsimp only [M]; linarith [Finset.sum_nonneg hfM_nn]
  have hM_pos : 0 < M := by linarith
  set lam' : ℝ := (1 + lam) / 2
  have hlam'_gt1 : 1 < lam' := by dsimp only [lam']; linarith
  have hlam'_lt : lam' < lam := by dsimp only [lam']; linarith
  have hratio_gt1 : 1 < lam / lam' := by
    rw [one_lt_div (by linarith)]; exact hlam'_lt
  have hlog_pos : 0 < Real.log (lam / lam') := Real.log_pos hratio_gt1
  set s : ℝ := min (1 / (2 * M)) (Real.log (lam / lam') / (2 * M ^ 2))
  have hs_pos : 0 < s := lt_min (by positivity) (div_pos hlog_pos (by positivity))
  have hs_le1 : s ≤ 1 / (2 * M) := min_le_left _ _
  have hs_le2 : s ≤ Real.log (lam / lam') / (2 * M ^ 2) := min_le_right _ _
  have hbell_s : ∀ u ∈ U3 L, lam' * y u ≤ bellmanOp L γ (powerMean3 s) y u := by
    intro u hu
    have hbu := hbell u hu
    unfold bellmanOp at hbu ⊢
    by_cases hact : u % 9 = 2 ∨ u % 9 = 8
    · simp only [hact, ↓reduceIte] at hbu ⊢
      have hu_act : u ∈ Act3 L := Finset.mem_filter.2 ⟨hu, hact⟩
      have h0 := hy_pos _ (mem_U3_oddLift3_b29 0 hL hu_act (by omega))
      have h1 := hy_pos _ (mem_U3_oddLift3_b29 1 hL hu_act (by omega))
      have h2 := hy_pos _ (mem_U3_oddLift3_b29 2 hL hu_act (by omega))
      have hMu_le : fM u ≤ M := by
        have hs1 := Finset.single_le_sum hfM_nn hu
        dsimp only [M]; linarith
      have hMu_eq : fM u =
          max (|Real.log (y (oddLift3 L u 0) /
                geomMean3 (y (oddLift3 L u 0)) (y (oddLift3 L u 1)) (y (oddLift3 L u 2)))|)
            (max (|Real.log (y (oddLift3 L u 1) /
                  geomMean3 (y (oddLift3 L u 0)) (y (oddLift3 L u 1)) (y (oddLift3 L u 2)))|)
              (|Real.log (y (oddLift3 L u 2) /
                geomMean3 (y (oddLift3 L u 0)) (y (oddLift3 L u 1)) (y (oddLift3 L u 2)))|)) := by
        dsimp only [fM]; simp only [hact, ↓reduceIte]
      have hsMu : s * fM u ≤ 1 / 2 := by
        calc s * fM u ≤ s * M := mul_le_mul_of_nonneg_left hMu_le (le_of_lt hs_pos)
          _ ≤ (1 / (2 * M)) * M := mul_le_mul_of_nonneg_right hs_le1 (le_of_lt hM_pos)
          _ = 1 / 2 := by field_simp [ne_of_gt hM_pos]
      have hpm_lb := powerMean3_ge_exp_mul_geomMean3_b29 h0 h1 h2 hs_pos (by rwa [← hMu_eq])
      have hexp_lb : lam' / lam ≤ Real.exp (-2 * s * (fM u) ^ 2) := by
        have hsq : (fM u) ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (hfM_nn u hu) hMu_le 2
        have h2s : 2 * s * (fM u) ^ 2 ≤ Real.log (lam / lam') := by
          calc 2 * s * (fM u) ^ 2 ≤ 2 * s * M ^ 2 := by nlinarith
            _ ≤ 2 * (Real.log (lam / lam') / (2 * M ^ 2)) * M ^ 2 := by nlinarith
            _ = Real.log (lam / lam') := by field_simp [ne_of_gt hM_pos]
        have hneg : -Real.log (lam / lam') ≤ -2 * s * (fM u) ^ 2 := by linarith
        have hexp := Real.exp_le_exp.2 hneg
        rw [Real.exp_neg, Real.exp_log (div_pos (by linarith) (by linarith)), inv_div] at hexp
        exact hexp
      have hgm_nn : 0 ≤ geomMean3 (y (oddLift3 L u 0)) (y (oddLift3 L u 1)) (y (oddLift3 L u 2)) := by
        unfold geomMean3; exact Real.rpow_nonneg (by positivity) _
      have hpm_ge : (lam' / lam) *
          geomMean3 (y (oddLift3 L u 0)) (y (oddLift3 L u 1)) (y (oddLift3 L u 2)) ≤
          powerMean3 s (y (oddLift3 L u 0)) (y (oddLift3 L u 1)) (y (oddLift3 L u 2)) := by
        dsimp only at hpm_lb
        rw [← hMu_eq] at hpm_lb
        exact le_trans (mul_le_mul_of_nonneg_right hexp_lb hgm_nn) hpm_lb
      have hdbl_nn : 0 ≤ (2 : ℝ) ^ (-γ) * y (dbl3 L u) :=
        mul_nonneg (Real.rpow_nonneg (by norm_num) _) (le_of_lt (hy_pos _ (mem_U3_dbl3_b29 (by omega) hu)))
      have hrat_le1 : lam' / lam ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      have hdbl_ge : (lam' / lam) * ((2 : ℝ) ^ (-γ) * y (dbl3 L u)) ≤
          (2 : ℝ) ^ (-γ) * y (dbl3 L u) := by nlinarith
      have hw32_nn : 0 ≤ ((3 : ℝ) / 2) ^ γ := Real.rpow_nonneg (by norm_num) _
      have hmul32 := mul_le_mul_of_nonneg_left hpm_ge hw32_nn
      have hcomb : (lam' / lam) * ((2 : ℝ) ^ (-γ) * y (dbl3 L u) +
          ((3 : ℝ) / 2) ^ γ * geomMean3 (y (oddLift3 L u 0)) (y (oddLift3 L u 1)) (y (oddLift3 L u 2))) ≤
          (2 : ℝ) ^ (-γ) * y (dbl3 L u) +
          ((3 : ℝ) / 2) ^ γ * powerMean3 s (y (oddLift3 L u 0)) (y (oddLift3 L u 1)) (y (oddLift3 L u 2)) := by
        linarith
      have hmul_bu := mul_le_mul_of_nonneg_left hbu
        (le_of_lt (div_pos (by linarith : (0 : ℝ) < lam') (by linarith : (0 : ℝ) < lam)))
      have hcancel : (lam' / lam) * (lam * y u) = lam' * y u := by
        field_simp [ne_of_gt (by linarith : (0 : ℝ) < lam)]
      linarith
    · simp only [hact, ↓reduceIte, add_zero] at hbu ⊢
      have hy_pos_u := hy_pos u hu
      nlinarith
  rcases primal_powerMean_to_kappaQ_b29 hL γ s lam' hs_pos hlam'_gt1 hy_pos hbell_s with
    ⟨C, hC_pos, hdec, hkap⟩
  set r : ℝ := lam' ^ s
  have hr_gt1 : 1 < r := Real.one_lt_rpow hlam'_gt1 hs_pos
  have hr_inv : lam' ^ (-s) = r⁻¹ := by
    dsimp only [r]; rw [Real.rpow_neg (by linarith)]
  have hr_pow : ∀ q : ℝ, lam' ^ (s * (q - 1)) = r ^ (q - 1) := by
    intro q; dsimp only [r]; rw [← Real.rpow_mul (by linarith)]
  refine ⟨s, hs_pos, C, hC_pos, r, hr_gt1, ?_, ?_⟩
  · intro k hLk; rw [← hr_inv]; exact hdec k hLk
  · intro k q p hLk hq hp; rw [← hr_pow q]; exact hkap k q p hLk hq hp

/-- **Theorem 1 (Exact Primal-Bellman `s > 0` & `s = 0^+` `geomMean3` `⇒` Unconditional `L^q` Blowup)**:
1. **Zero-Limit Quantitative `s → 0^+` Lower Bound**: `exp(-2 s M^2) * geomMean3 ≤ powerMean3 s`
   whenever `s * M ≤ 1 / 2`.
2. **Primal `powerMean3 s` (`s > 0`) `⇒` Exponential `kappaQ` Blowup (`∀ L ≥ 2, γ, s > 0, λ > 1`)**.
3. **Primal `geomMean3` (`s = 0^+`) `⇒` Exponential `kappaQ` Blowup (`∀ L ≥ 2, γ, λ > 1`)**:
   EVERY positive level-`L` geometric-mean Bellman sub-eigenvector (`λ > 1`) unconditionally proves
   exponential `kappaQ k q p → +∞` blowup for ALL `q > 1, k ≥ L, KLFeasible3 k γ p`! -/
theorem primal_power_mean_and_geom_mean_bellman_to_unconditional_lq_blowup_bridge :
    (∀ y0 y1 y2 s : ℝ, 0 < y0 → 0 < y1 → 0 < y2 → 0 < s →
      let G := geomMean3 y0 y1 y2
      let M := max (|Real.log (y0 / G)|) (max (|Real.log (y1 / G)|) (|Real.log (y2 / G)|))
      s * M ≤ 1 / 2 → Real.exp (-2 * s * M ^ 2) * G ≤ powerMean3 s y0 y1 y2) ∧
    (∀ {L : ℕ}, 2 ≤ L → ∀ (γ s lam : ℝ), 0 < s → 1 < lam → ∀ {y : ℕ → ℝ},
      (∀ u ∈ U3 L, 0 < y u) →
      (∀ u ∈ U3 L, lam * y u ≤ bellmanOp L γ (powerMean3 s) y u) →
      ∃ C : ℝ, 0 < C ∧
        (∀ k : ℕ, L ≤ k →
          (1 / ((U3 k).card : ℝ)) * ∑ u ∈ U3 k, (gVec k γ u) ^ (-s) ≤ C * (lam ^ (-s)) ^ (k - L)) ∧
        (∀ (k : ℕ) (q : ℝ) (p : ℕ → ℝ), L ≤ k → 1 < q → KLFeasible3 k γ p →
          C ^ (-(q - 1)) * (lam ^ (s * (q - 1))) ^ (k - L) ≤ kappaQ k q p)) ∧
    (∀ {L : ℕ}, 2 ≤ L → ∀ (γ lam : ℝ), 1 < lam → ∀ {y : ℕ → ℝ},
      (∀ u ∈ U3 L, 0 < y u) →
      (∀ u ∈ U3 L, lam * y u ≤ bellmanOp L γ geomMean3 y u) →
      ∃ s : ℝ, 0 < s ∧ ∃ C : ℝ, 0 < C ∧ ∃ r : ℝ, 1 < r ∧
        (∀ k : ℕ, L ≤ k →
          (1 / ((U3 k).card : ℝ)) * ∑ u ∈ U3 k, (gVec k γ u) ^ (-s) ≤ C * (r⁻¹) ^ (k - L)) ∧
        (∀ (k : ℕ) (q : ℝ) (p : ℕ → ℝ), L ≤ k → 1 < q → KLFeasible3 k γ p →
          C ^ (-(q - 1)) * (r ^ (q - 1)) ^ (k - L) ≤ kappaQ k q p)) :=
  ⟨fun _ _ _ _ h0 h1 h2 hs hM => powerMean3_ge_exp_mul_geomMean3_b29 h0 h1 h2 hs hM,
   fun hL γ s lam hs hlam _ hy hbell => primal_powerMean_to_kappaQ_b29 hL γ s lam hs hlam hy hbell,
   fun hL γ lam hlam _ hy hbell => primal_geomMean_to_kappaQ_b29 hL γ lam hlam hy hbell⟩

/-! ============================================================================================
    §2. `[LQ3]` Formal Barrier `#40` — All-`L ≥ 2`, All-`γ ∈ [21/25, 1]`, Zero-Table Analytic
    `u = 3^L - 1` Fixed-Point Spike Obstruction
    ============================================================================================ -/

private lemma minus_one_geometry_b29 {L : ℕ} (hL : 2 ≤ L) :
    3 ^ L - 1 ∈ U3 L ∧ 3 ^ L - 1 ∈ Act3 L ∧ oddLift3 L (3 ^ L - 1) 2 = 3 ^ L - 1 := by
  have h9L : 9 ∣ 3 ^ L := nine_dvd_pow_three_b29 hL
  have h3L_ge9 : 9 ≤ 3 ^ L := Nat.le_of_dvd (pow_three_pos_b29 L) h9L
  have h3L : 3 ^ L = 3 * 3 ^ (L - 1) := by
    rcases Nat.exists_eq_add_of_le' (by omega : 1 ≤ L) with ⟨m, rfl⟩
    simp [pow_succ']
  have hmod9 : (3 ^ L - 1) % 9 = 8 := by
    rcases h9L with ⟨q, hq⟩
    have hq1 : 1 ≤ q := by omega
    rw [hq, show 9 * q - 1 = 8 + 9 * (q - 1) by omega, Nat.add_mul_mod_self_left]
  have hmod3 : (3 ^ L - 1) % 3 = 2 := by
    have := Nat.mod_mod_of_dvd (3 ^ L - 1) (by decide : 3 ∣ 9)
    omega
  have hu_U3 : 3 ^ L - 1 ∈ U3 L := mem_U3_iff_b29.2 ⟨by omega, by omega⟩
  have hu_Act : 3 ^ L - 1 ∈ Act3 L := mem_Act3_iff_b29.2 ⟨by omega, by omega, Or.inr hmod9⟩
  refine ⟨hu_U3, hu_Act, ?_⟩
  unfold oddLift3 oddBase3
  have hnum : (2 * (3 ^ L - 1) - 1) / 3 = 2 * 3 ^ (L - 1) - 1 := by omega
  have hpos1 : 1 ≤ 3 ^ (L - 1) := pow_three_pos_b29 (L - 1)
  have hmod_b : (2 * 3 ^ (L - 1) - 1) % 3 ^ (L - 1) = 3 ^ (L - 1) - 1 := by
    rw [show 2 * 3 ^ (L - 1) - 1 = (3 ^ (L - 1) - 1) + 3 ^ (L - 1) by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  rw [hnum, hmod_b]
  omega

private lemma r_spike_eq_b29 (γ : ℝ) :
    ((3 : ℝ) / 2) ^ γ / h3 γ = 3 / (1 + (3 : ℝ) ^ (1 - γ)) := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (-γ) := Real.rpow_pos_of_pos (by norm_num) _
  have h3pos : (0 : ℝ) < (3 : ℝ) ^ (1 - γ) := Real.rpow_pos_of_pos (by norm_num) _
  have hh3_pos := h3_pos_b29 γ
  have h32 : ((3 : ℝ) / 2) ^ γ = (3 : ℝ) ^ γ * (2 : ℝ) ^ (-γ) := by
    rw [Real.div_rpow (by norm_num) (by norm_num), div_eq_mul_inv,
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
  have h3mul : (3 : ℝ) ^ γ * (3 : ℝ) ^ (1 - γ) = 3 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3), add_sub_cancel, Real.rpow_one]
  have hden_pos : (0 : ℝ) < 1 + (3 : ℝ) ^ (1 - γ) := by linarith
  rw [div_eq_div_iff (ne_of_gt hh3_pos) (ne_of_gt hden_pos)]
  unfold h3 hGen
  norm_num
  rw [h32]
  have hcalc : (3 : ℝ) ^ γ * (2 : ℝ) ^ (-γ) * (1 + (3 : ℝ) ^ (1 - γ)) =
      3 * ((2 : ℝ) ^ (-γ) + (3 : ℝ) ^ γ * (2 : ℝ) ^ (-γ) / 3) := by
    have : (3 : ℝ) ^ γ * (2 : ℝ) ^ (-γ) * (1 + (3 : ℝ) ^ (1 - γ)) =
        (3 : ℝ) ^ γ * (2 : ℝ) ^ (-γ) + ((3 : ℝ) ^ γ * (3 : ℝ) ^ (1 - γ)) * (2 : ℝ) ^ (-γ) := by ring
    rw [this, h3mul]
    ring
  exact hcalc

private lemma barrier40_cubic_bound_b29 {L : ℕ} (hL : 2 ≤ L) {γ : ℝ}
    {z : ℕ → ℝ} (hz_pos : ∀ u ∈ U3 L, 0 < z u)
    (heig : ∀ u ∈ U3 L, bellmanOp L γ arithMean3 z u = h3 γ * z u)
    (hr_gt1 : 1 < ((3 : ℝ) / 2) ^ γ / h3 γ)
    (hr_le2 : ((3 : ℝ) / 2) ^ γ / h3 γ ≤ 2) :
    let r0 := ((3 : ℝ) / 2) ^ γ / h3 γ
    bellmanOp L γ geomMean3 z (3 ^ L - 1) ≤
      h3 γ * (1 - (r0 - 1) ^ 2 * (4 - r0) / 12) * z (3 ^ L - 1) := by
  dsimp only
  set u := 3 ^ L - 1
  set r0 := ((3 : ℝ) / 2) ^ γ / h3 γ
  have hgeo := minus_one_geometry_b29 hL
  have huU : u ∈ U3 L := hgeo.1
  have huAct : u ∈ Act3 L := hgeo.2.1
  have hfix : oddLift3 L u 2 = u := hgeo.2.2
  have hact_cond : u % 9 = 2 ∨ u % 9 = 8 := (mem_Act3_iff_b29.1 huAct).2.2
  have hl0 : oddLift3 L u 0 ∈ U3 L := mem_U3_oddLift3_b29 0 hL huAct (by omega)
  have hl1 : oddLift3 L u 1 ∈ U3 L := mem_U3_oddLift3_b29 1 hL huAct (by omega)
  have hzu : 0 < z u := hz_pos u huU
  have hz0 : 0 < z (oddLift3 L u 0) := hz_pos _ hl0
  have hz1 : 0 < z (oddLift3 L u 1) := hz_pos _ hl1
  have hzdbl : 0 < (2 : ℝ) ^ (-γ) * z (dbl3 L u) :=
    mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (hz_pos _ (mem_U3_dbl3_b29 (by omega) huU))
  set A := arithMean3 (z (oddLift3 L u 0)) (z (oddLift3 L u 1)) (z u)
  set G := geomMean3 (z (oddLift3 L u 0)) (z (oddLift3 L u 1)) (z u)
  have hA_pos : 0 < A := by dsimp only [A]; unfold arithMean3; linarith
  have hG_pos : 0 < G := by
    dsimp only [G]; unfold geomMean3; exact Real.rpow_pos_of_pos (mul_pos (mul_pos hz0 hz1) hzu) _
  have heig_u : (2 : ℝ) ^ (-γ) * z (dbl3 L u) + ((3 : ℝ) / 2) ^ γ * A = h3 γ * z u := by
    have h := heig u huU
    unfold bellmanOp at h
    simp only [hact_cond, ↓reduceIte, hfix] at h
    exact h
  have hbell_gm : bellmanOp L γ geomMean3 z u = h3 γ * z u - ((3 : ℝ) / 2) ^ γ * (A - G) := by
    unfold bellmanOp
    simp only [hact_cond, ↓reduceIte, hfix]
    linarith
  set r := z u / A
  have hr_lt3 : r < 3 := by
    dsimp only [r, A]; unfold arithMean3
    rw [div_lt_iff₀ (by linarith)]
    linarith
  have hr_gt_r0 : r0 < r := by
    dsimp only [r0, r]
    rw [div_lt_div_iff₀ (h3_pos_b29 γ) hA_pos]
    linarith
  -- Step 1: GM_3 / A ≤ (r * ((3 - r)/2)^2)^(1/3)
  have hprod_le : z (oddLift3 L u 0) * z (oddLift3 L u 1) * z u ≤
      (r * ((3 - r) / 2) ^ 2) * A ^ 3 := by
    have hsum01 : z (oddLift3 L u 0) + z (oddLift3 L u 1) = (3 - r) * A := by
      have hzu_eq : z u = r * A := (div_mul_cancel₀ _ (ne_of_gt hA_pos)).symm
      dsimp only [A] at *
      unfold arithMean3 at *
      linarith
    have h2am : z (oddLift3 L u 0) * z (oddLift3 L u 1) ≤ ((3 - r) / 2) ^ 2 * A ^ 2 := by
      have hsq : 0 ≤ (z (oddLift3 L u 0) - z (oddLift3 L u 1)) ^ 2 := sq_nonneg _
      nlinarith
    have hzu_eq : z u = r * A := (div_mul_cancel₀ _ (ne_of_gt hA_pos)).symm
    have hmul := mul_le_mul_of_nonneg_right h2am (le_of_lt hzu)
    rw [hzu_eq] at hmul ⊢
    linarith
  set t := r * ((3 - r) / 2) ^ 2
  have ht_pos : 0 < t := mul_pos (by linarith) (sq_pos_of_pos (by linarith))
  have h1_sub_t : 1 - t = (r - 1) ^ 2 * (4 - r) / 4 := by dsimp only [t]; ring
  have hGA_cube : (G / A) ^ (3 : ℕ) ≤ t := by
    have hG3 : G ^ (3 : ℕ) = z (oddLift3 L u 0) * z (oddLift3 L u 1) * z u := by
      dsimp only [G]; unfold geomMean3
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    rw [div_pow, hG3, div_le_iff₀ (pow_pos hA_pos 3)]
    exact hprod_le
  -- Step 2: 1 - G/A ≥ (1 - (G/A)^3) / 3 ≥ (1 - t) / 3 = (r - 1)^2 * (4 - r) / 12
  have hGA_le1 : G / A ≤ 1 := by
    rw [div_le_one hA_pos]; exact geomMean3_le_arithMean3_b29 hz0 hz1 hzu
  have hGA_nn : 0 ≤ G / A := le_of_lt (div_pos hG_pos hA_pos)
  have h1mGA : (r - 1) ^ 2 * (4 - r) / 12 ≤ 1 - G / A := by
    have hcub : 1 - (G / A) ^ (3 : ℕ) = (1 - G / A) * (1 + G / A + (G / A) ^ 2) := by ring
    have hfac_le3 : 1 + G / A + (G / A) ^ 2 ≤ 3 := by nlinarith
    have h3le : 1 - t ≤ 3 * (1 - G / A) := by nlinarith
    linarith
  -- Step 3: Monotonicity ((r - 1)^2 * (4 - r)) / r ≥ ((r0 - 1)^2 * (4 - r0)) / r0 for r0 < r < 3, r0 ≤ 2!
  have hmon : (r0 - 1) ^ 2 * (4 - r0) / r0 ≤ (r - 1) ^ 2 * (4 - r) / r := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    have hdiff : (r - 1) ^ 2 * (4 - r) * r0 - (r0 - 1) ^ 2 * (4 - r0) * r =
        (r - r0) * (r * r0 * (6 - r - r0) - 4) := by ring
    have hquad_pos : 0 ≤ r * r0 * (6 - r - r0) - 4 := by
      have h1 : 0 ≤ (r - r0) * (3 - r) := mul_nonneg (by linarith) (by linarith)
      -- At r = r0: r0^2*(6 - 2*r0) - 4 = 2*(r0 - 1)*(2 + 2*r0 - r0^2) > 0 since 1 < r0 ≤ 2
      -- At r = 3:  3*r0*(3 - r0) - 4 = -3*r0^2 + 9*r0 - 4 > 0 since 1 < r0 ≤ 2
      nlinarith
    nlinarith
  -- Step 4: Combine into bellmanOp L γ geomMean3 z u ≤ h3 γ * (1 - (r0 - 1)^2 * (4 - r0) / 12) * z u!
  have hAG_lb : ((r0 - 1) ^ 2 * (4 - r0) / (12 * r0)) * z u ≤ A - G := by
    have h1 : ((r - 1) ^ 2 * (4 - r) / 12) * A ≤ A - G := by
      have hm := mul_le_mul_of_nonneg_right h1mGA (le_of_lt hA_pos)
      have heq : (1 - G / A) * A = A - G := by field_simp [ne_of_gt hA_pos]
      linarith
    have h2 : ((r0 - 1) ^ 2 * (4 - r0) / (12 * r0)) * z u ≤ ((r - 1) ^ 2 * (4 - r) / 12) * A := by
      have hzu_eq : z u = r * A := (div_mul_cancel₀ _ (ne_of_gt hA_pos)).symm
      rw [hzu_eq]
      have hm := mul_le_mul_of_nonneg_right hmon (by positivity : 0 ≤ A * r / 12)
      have hl : (r0 - 1) ^ 2 * (4 - r0) / r0 * (A * r / 12) =
          (r0 - 1) ^ 2 * (4 - r0) / (12 * r0) * (r * A) := by ring
      have hr' : (r - 1) ^ 2 * (4 - r) / r * (A * r / 12) =
          (r - 1) ^ 2 * (4 - r) / 12 * A := by field_simp [ne_of_gt (by linarith : 0 < r)]
      linarith
    linarith
  have hw32_eq : ((3 : ℝ) / 2) ^ γ = r0 * h3 γ := by
    dsimp only [r0]; field_simp [ne_of_gt (h3_pos_b29 γ)]
  have hmul32 := mul_le_mul_of_nonneg_left hAG_lb (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2) γ)
  have hrhs_simp : ((3 : ℝ) / 2) ^ γ * (((r0 - 1) ^ 2 * (4 - r0) / (12 * r0)) * z u) =
      h3 γ * ((r0 - 1) ^ 2 * (4 - r0) / 12) * z u := by
    rw [hw32_eq]
    field_simp [ne_of_gt (by linarith : 0 < r0)]
  linarith

private lemma pow_le_rat_bound_b29 {a b c d : ℕ} {p q : ℕ} (hb : 0 < b) (hd : 0 < d) (hq : 0 < q)
    (h : a ^ p * d ^ q ≤ b ^ p * c ^ q) :
    ((a : ℝ) / (b : ℝ)) ^ ((p : ℝ) / (q : ℝ)) ≤ (c : ℝ) / (d : ℝ) := by
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.2 hq
  have hlhs_nn : 0 ≤ ((a : ℝ) / (b : ℝ)) ^ ((p : ℝ) / (q : ℝ)) :=
    Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _
  have hrhs_nn : 0 ≤ (c : ℝ) / (d : ℝ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hpow_le : (((a : ℝ) / (b : ℝ)) ^ ((p : ℝ) / (q : ℝ))) ^ (q : ℕ) ≤ ((c : ℝ) / (d : ℝ)) ^ (q : ℕ) := by
    conv_lhs =>
      rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)),
        div_mul_cancel₀ _ (ne_of_gt hqR), Real.rpow_natCast]
    rw [div_pow, div_pow,
      div_le_div_iff₀ (pow_pos (Nat.cast_pos.2 hb) p) (pow_pos (Nat.cast_pos.2 hd) q)]
    have hR : ((a ^ p * d ^ q : ℕ) : ℝ) ≤ ((b ^ p * c ^ q : ℕ) : ℝ) := Nat.cast_le.2 h
    push_cast at hR
    linarith
  by_contra hlt
  have hgt : (c : ℝ) / (d : ℝ) < ((a : ℝ) / (b : ℝ)) ^ ((p : ℝ) / (q : ℝ)) := lt_of_not_ge hlt
  have hstrict := pow_lt_pow_left₀ hgt hrhs_nn (Nat.ne_of_gt hq)
  linarith

private lemma rat_le_pow_bound_b29 {a b c d : ℕ} {p q : ℕ} (hb : 0 < b) (hd : 0 < d) (hq : 0 < q)
    (h : c ^ q * b ^ p ≤ d ^ q * a ^ p) :
    (c : ℝ) / (d : ℝ) ≤ ((a : ℝ) / (b : ℝ)) ^ ((p : ℝ) / (q : ℝ)) := by
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.2 hq
  have hlhs_nn : 0 ≤ (c : ℝ) / (d : ℝ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hrhs_nn : 0 ≤ ((a : ℝ) / (b : ℝ)) ^ ((p : ℝ) / (q : ℝ)) :=
    Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _
  have hpow_le : ((c : ℝ) / (d : ℝ)) ^ (q : ℕ) ≤ (((a : ℝ) / (b : ℝ)) ^ ((p : ℝ) / (q : ℝ))) ^ (q : ℕ) := by
    conv_rhs =>
      rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)),
        div_mul_cancel₀ _ (ne_of_gt hqR), Real.rpow_natCast]
    rw [div_pow, div_pow,
      div_le_div_iff₀ (pow_pos (Nat.cast_pos.2 hd) q) (pow_pos (Nat.cast_pos.2 hb) p)]
    have hR : ((c ^ q * b ^ p : ℕ) : ℝ) ≤ ((d ^ q * a ^ p : ℕ) : ℝ) := Nat.cast_le.2 h
    push_cast at hR
    linarith
  by_contra hlt
  have hgt : ((a : ℝ) / (b : ℝ)) ^ ((p : ℝ) / (q : ℝ)) < (c : ℝ) / (d : ℝ) := lt_of_not_ge hlt
  have hstrict := pow_lt_pow_left₀ hgt hrhs_nn (Nat.ne_of_gt hq)
  linarith

private lemma two_neg_rpow_le_rat_b29 {c d p q : ℕ} (hd : 0 < d) (hq : 0 < q)
    (h : d ^ q ≤ 2 ^ p * c ^ q) :
    (2 : ℝ) ^ (-((p : ℝ) / (q : ℝ))) ≤ (c : ℝ) / (d : ℝ) := by
  have hnat : 1 ^ p * d ^ q ≤ 2 ^ p * c ^ q := by simpa using h
  have h0 := pow_le_rat_bound_b29 (a := 1) (b := 2) (c := c) (d := d) (p := p) (q := q)
    (by omega) hd hq hnat
  have heq : ((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) = (2 : ℝ)⁻¹ := by norm_num
  rw [heq, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)] at h0
  exact h0

private lemma rat_le_two_neg_rpow_b29 {c d p q : ℕ} (hd : 0 < d) (hq : 0 < q)
    (h : c ^ q * 2 ^ p ≤ d ^ q) :
    (c : ℝ) / (d : ℝ) ≤ (2 : ℝ) ^ (-((p : ℝ) / (q : ℝ))) := by
  have hnat : c ^ q * 2 ^ p ≤ d ^ q * 1 ^ p := by simpa using h
  have h0 := rat_le_pow_bound_b29 (a := 1) (b := 2) (c := c) (d := d) (p := p) (q := q)
    (by omega) hd hq hnat
  have heq : ((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) = (2 : ℝ)⁻¹ := by norm_num
  rw [heq, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)] at h0
  exact h0

private lemma barrier40_interval_factor_lt_one_b29 {γ : ℝ}
    (hlo : (21 : ℝ) / 25 ≤ γ) (hhi : γ ≤ 1) :
    1 < ((3 : ℝ) / 2) ^ γ / h3 γ ∧
    ((3 : ℝ) / 2) ^ γ / h3 γ ≤ 2 ∧
    h3 γ * (1 - (((3 : ℝ) / 2) ^ γ / h3 γ - 1) ^ 2 * (4 - ((3 : ℝ) / 2) ^ γ / h3 γ) / 12) < 1 := by
  -- Bound 3^(4/25) ≤ 1193/1000, 2^(-21/25) ≤ 5587/10000, (3/2)^(21/25) ≤ 14059/10000
  have h3_4_25 : (3 : ℝ) ^ ((4 : ℝ) / 25) ≤ 1193 / 1000 := by
    have hnat : 3 ^ 4 * 1000 ^ 25 ≤ 1 ^ 4 * 1193 ^ 25 := by decide
    simpa using pow_le_rat_bound_b29 (a := 3) (b := 1) (c := 1193) (d := 1000) (p := 4) (q := 25)
      (by omega) (by omega) (by omega) hnat
  have h2_m21 : (2 : ℝ) ^ (-((21 : ℝ) / 25)) ≤ 5587 / 10000 := by
    have hnat : 10000 ^ 25 ≤ 2 ^ 21 * 5587 ^ 25 := by decide
    simpa using two_neg_rpow_le_rat_b29 (c := 5587) (d := 10000) (p := 21) (q := 25)
      (by omega) (by omega) hnat
  have h32_21 : ((3 : ℝ) / 2) ^ ((21 : ℝ) / 25) ≤ 14059 / 10000 := by
    have hnat : 3 ^ 21 * 10000 ^ 25 ≤ 2 ^ 21 * 14059 ^ 25 := by decide
    simpa using pow_le_rat_bound_b29 (a := 3) (b := 2) (c := 14059) (d := 10000) (p := 21) (q := 25)
      (by omega) (by omega) (by omega) hnat
  have hh3_21 : h3 ((21 : ℝ) / 25) ≤ 1028 / 1000 := by
    unfold h3 hGen
    norm_num at *
    linarith
  have hh3_1 : h3 1 = 1 := by
    unfold h3 hGen; norm_num
  -- Convexity of h3 on [21/25, 1] via exp_convex_two_b29!
  have hh3_le : h3 γ ≤ 1028 / 1000 := by
    set t : ℝ := (γ - 21 / 25) / (1 - 21 / 25)
    have ht0 : 0 ≤ t := div_nonneg (by linarith) (by norm_num)
    have ht1 : t ≤ 1 := by dsimp only [t]; rw [div_le_one (by norm_num)]; linarith
    have hγ_eq : γ = (1 - t) * (21 / 25 : ℝ) + t * 1 := by
      dsimp only [t]; field_simp; ring
    have hrpow_conv : ∀ a : ℝ, 0 < a → a ^ γ ≤ (1 - t) * a ^ ((21 : ℝ) / 25) + t * a ^ (1 : ℝ) := by
      intro a ha
      have h1 : a ^ γ = Real.exp ((1 - t) * ((21 / 25 : ℝ) * Real.log a) + t * ((1 : ℝ) * Real.log a)) := by
        rw [Real.rpow_def_of_pos ha, hγ_eq]; congr 1; ring
      have h2 : a ^ ((21 : ℝ) / 25) = Real.exp ((21 / 25 : ℝ) * Real.log a) := by
        rw [Real.rpow_def_of_pos ha]; congr 1; ring
      have h3' : a ^ (1 : ℝ) = Real.exp ((1 : ℝ) * Real.log a) := by
        rw [Real.rpow_def_of_pos ha]; congr 1; ring
      rw [h1, h2, h3']
      exact exp_convex_two_b29 (by linarith) ht0 (by ring)
    have hc1 := hrpow_conv ((1 : ℝ) / 2) (by norm_num)
    have hc2 := hrpow_conv ((3 : ℝ) / 2) (by norm_num)
    have h2eq : ∀ x : ℝ, ((1 : ℝ) / 2) ^ x = (2 : ℝ) ^ (-x) := by
      intro x; rw [one_div, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    rw [h2eq γ, h2eq (21 / 25 : ℝ), h2eq 1] at hc1
    have hh3_conv : h3 γ ≤ (1 - t) * h3 (21 / 25) + t * h3 1 := by
      unfold h3 hGen; norm_num at *; linarith
    rw [hh3_1] at hh3_conv
    nlinarith
  -- Monotonicity of r0 = 3 / (1 + 3^(1 - γ)) on [21/25, 1]: 1367/1000 ≤ r0 ≤ 3/2!
  set r0 := ((3 : ℝ) / 2) ^ γ / h3 γ
  have hr0_eq : r0 = 3 / (1 + (3 : ℝ) ^ (1 - γ)) := r_spike_eq_b29 γ
  have h3pow_ge1 : (1 : ℝ) ≤ (3 : ℝ) ^ (1 - γ) := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) (by linarith : (0 : ℝ) ≤ 1 - γ)
  have h3pow_le : (3 : ℝ) ^ (1 - γ) ≤ 1193 / 1000 := le_trans
    (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) (by linarith : 1 - γ ≤ (4 : ℝ) / 25))
    h3_4_25
  have hr0_ge : (1367 : ℝ) / 1000 ≤ r0 := by
    rw [hr0_eq, le_div_iff₀ (by linarith)]
    linarith
  have hr0_le : r0 ≤ 3 / 2 := by
    rw [hr0_eq, div_le_iff₀ (by linarith)]
    linarith
  refine ⟨by linarith, by linarith, ?_⟩
  -- Monotonicity of (r - 1)^2 * (4 - r) on [1, 3] via exact 1-line ring identity!
  have hcubic_ge : ((1367 : ℝ) / 1000 - 1) ^ 2 * (4 - 1367 / 1000) ≤ (r0 - 1) ^ 2 * (4 - r0) := by
    set a : ℝ := 1367 / 1000
    have ha_eq : a = 1367 / 1000 := rfl
    have hid : 2 * ((r0 - 1) ^ 2 * (4 - r0) - (a - 1) ^ 2 * (4 - a)) =
        (r0 - a) * (3 * (a - 1) * (3 - a) + 3 * (r0 - 1) * (3 - r0) + (a - r0) ^ 2) := by ring
    have hpos_fac : 0 ≤ 3 * (a - 1) * (3 - a) + 3 * (r0 - 1) * (3 - r0) + (a - r0) ^ 2 := by
      have ha1 : 0 ≤ (a - 1) * (3 - a) := by rw [ha_eq]; norm_num
      have ha_ge1 : (1 : ℝ) ≤ a := by rw [ha_eq]; norm_num
      have hr1 : 0 ≤ (r0 - 1) * (3 - r0) :=
        mul_nonneg (by linarith only [ha_ge1, hr0_ge]) (by linarith only [hr0_le])
      linarith only [ha1, hr1, sq_nonneg (a - r0)]
    have hdiff_nn : 0 ≤ 2 * ((r0 - 1) ^ 2 * (4 - r0) - (a - 1) ^ 2 * (4 - a)) := by
      rw [hid]; exact mul_nonneg (by linarith only [hr0_ge, ha_eq]) hpos_fac
    linarith
  have hfac_le : 1 - (r0 - 1) ^ 2 * (4 - r0) / 12 ≤
      1 - ((1367 : ℝ) / 1000 - 1) ^ 2 * (4 - 1367 / 1000) / 12 := by linarith
  have hfac_pos : 0 ≤ 1 - (r0 - 1) ^ 2 * (4 - r0) / 12 := by nlinarith
  have hprod : h3 γ * (1 - (r0 - 1) ^ 2 * (4 - r0) / 12) ≤
      (1028 / 1000 : ℝ) * (1 - ((1367 : ℝ) / 1000 - 1) ^ 2 * (4 - 1367 / 1000) / 12) := by
    calc h3 γ * (1 - (r0 - 1) ^ 2 * (4 - r0) / 12)
        ≤ (1028 / 1000 : ℝ) * (1 - (r0 - 1) ^ 2 * (4 - r0) / 12) :=
            mul_le_mul_of_nonneg_right hh3_le hfac_pos
      _ ≤ (1028 / 1000 : ℝ) * (1 - ((1367 : ℝ) / 1000 - 1) ^ 2 * (4 - 1367 / 1000) / 12) :=
            mul_le_mul_of_nonneg_left hfac_le (by norm_num)
  have hnum_lt1 : (1028 / 1000 : ℝ) * (1 - ((1367 : ℝ) / 1000 - 1) ^ 2 * (4 - 1367 / 1000) / 12) < 1 := by
    norm_num
  linarith

/-- **Theorem 2 (`[LQ3]` — Formal Barrier `#40`: All-`L ≥ 2`, All-`γ ∈ [21/25, 1]`, Zero-Table
Analytic `u = 3^L - 1` Fixed-Point Spike Obstruction)**:
1. For EVERY `L ≥ 2`, `3^L - 1 ∈ U3 L`, `3^L - 1 ∈ Act3 L`, and `oddLift3 L (3^L - 1) 2 = 3^L - 1`.
2. For EVERY `L ≥ 2`, EVERY `γ : ℝ` with `r_0 := (3/2)^γ / h_3(γ) ∈ (1, 2]`, and EVERY positive
   right eigenvector `z` of `bellmanOp L γ arithMean3` with eigenvalue `h_3(γ)`:
   `bellmanOp L γ geomMean3 z (3^L - 1) ≤ h_3(γ) * (1 - (r_0 - 1)^2 * (4 - r_0) / 12) * z (3^L - 1)`.
3. Across the ENTIRE continuous super-KL interval **`γ ∈ [21/25, 1]`**, for EVERY `L ≥ 2` to
   infinity, EVERY positive `Aunif3`-eigenvector `z`, and EVERY `s > 0`:
   `bellmanOp L γ (powerMean3 s) z (3^L - 1) ≤ bellmanOp L γ geomMean3 z (3^L - 1) < z (3^L - 1)`
   (while on ALL inactive states `u ∈ U3 L \ Act3 L`, `bellmanOp L γ geomMean3 z u = h_3(γ) * z u`)! -/
theorem formal_barrier_40_all_L_analytic_minus_one_fixed_point_spike :
    (∀ {L : ℕ}, 2 ≤ L →
      3 ^ L - 1 ∈ U3 L ∧ 3 ^ L - 1 ∈ Act3 L ∧ oddLift3 L (3 ^ L - 1) 2 = 3 ^ L - 1) ∧
    (∀ {L : ℕ}, 2 ≤ L → ∀ (γ : ℝ) {z : ℕ → ℝ},
      (∀ u ∈ U3 L, 0 < z u) →
      (∀ u ∈ U3 L, bellmanOp L γ arithMean3 z u = h3 γ * z u) →
      1 < ((3 : ℝ) / 2) ^ γ / h3 γ → ((3 : ℝ) / 2) ^ γ / h3 γ ≤ 2 →
      let r0 := ((3 : ℝ) / 2) ^ γ / h3 γ
      bellmanOp L γ geomMean3 z (3 ^ L - 1) ≤
        h3 γ * (1 - (r0 - 1) ^ 2 * (4 - r0) / 12) * z (3 ^ L - 1)) ∧
    (∀ {L : ℕ}, 2 ≤ L → ∀ (γ : ℝ), (21 : ℝ) / 25 ≤ γ → γ ≤ 1 → ∀ {z : ℕ → ℝ},
      (∀ u ∈ U3 L, 0 < z u) →
      (∀ u ∈ U3 L, bellmanOp L γ arithMean3 z u = h3 γ * z u) →
      bellmanOp L γ geomMean3 z (3 ^ L - 1) < z (3 ^ L - 1) ∧
      (∀ s : ℝ, 0 < s → bellmanOp L γ (powerMean3 s) z (3 ^ L - 1) < z (3 ^ L - 1)) ∧
      (∀ u ∈ U3 L, ¬ (u % 9 = 2 ∨ u % 9 = 8) → bellmanOp L γ geomMean3 z u = h3 γ * z u)) := by
  refine ⟨fun hL => minus_one_geometry_b29 hL,
    fun hL γ _ hz heig hr1 hr2 => barrier40_cubic_bound_b29 hL hz heig hr1 hr2, ?_⟩
  intro L hL γ hlo hhi z hz heig
  have hfac := barrier40_interval_factor_lt_one_b29 hlo hhi
  have hcub := barrier40_cubic_bound_b29 hL hz heig hfac.1 hfac.2.1
  have hgeo := minus_one_geometry_b29 hL
  have hzu : 0 < z (3 ^ L - 1) := hz _ hgeo.1
  have hgm_lt : bellmanOp L γ geomMean3 z (3 ^ L - 1) < z (3 ^ L - 1) := by
    have hmul := mul_lt_mul_of_pos_right hfac.2.2 hzu
    linarith
  refine ⟨hgm_lt, ?_, ?_⟩
  · intro s hs
    -- Extend z to positive everywhere via z' so Stage 599 ordering lemma applies directly!
    let z' : ℕ → ℝ := fun v => if v ∈ U3 L then z v else 1
    have hz'_pos : ∀ v, 0 < z' v := fun v => by
      dsimp only [z']; split_ifs with hv
      · exact hz v hv
      · exact zero_lt_one
    have hord := (general_all_s_power_mean_bellman_contraction_and_ordering_continuum.2.2.2
      L γ s s z' hs le_rfl hz'_pos (3 ^ L - 1)).2.2.1
    have hact_cond : (3 ^ L - 1) % 9 = 2 ∨ (3 ^ L - 1) % 9 = 8 := (mem_Act3_iff_b29.1 hgeo.2.1).2.2
    have hpm_eq : bellmanOp L γ (powerMean3 s) z' (3 ^ L - 1) =
        bellmanOp L γ (powerMean3 s) z (3 ^ L - 1) := by
      unfold bellmanOp
      simp only [hact_cond, ↓reduceIte, z',
        mem_U3_dbl3_b29 (by omega : 1 ≤ L) hgeo.1,
        mem_U3_oddLift3_b29 0 hL hgeo.2.1 (by omega),
        mem_U3_oddLift3_b29 1 hL hgeo.2.1 (by omega),
        mem_U3_oddLift3_b29 2 hL hgeo.2.1 (by omega)]
    have hgm_eq : bellmanOp L γ geomMean3 z' (3 ^ L - 1) =
        bellmanOp L γ geomMean3 z (3 ^ L - 1) := by
      unfold bellmanOp
      simp only [hact_cond, ↓reduceIte, z',
        mem_U3_dbl3_b29 (by omega : 1 ≤ L) hgeo.1,
        mem_U3_oddLift3_b29 0 hL hgeo.2.1 (by omega),
        mem_U3_oddLift3_b29 1 hL hgeo.2.1 (by omega),
        mem_U3_oddLift3_b29 2 hL hgeo.2.1 (by omega)]
    rw [hpm_eq, hgm_eq] at hord
    exact lt_of_le_of_lt hord hgm_lt
  · intro u hu hnot
    have heu := heig u hu
    unfold bellmanOp at heu ⊢
    simp only [hnot, ↓reduceIte, add_zero] at heu ⊢
    exact heu

/-! ============================================================================================
    §3. `[LR3A]` Formal Barrier `#41` — All-`L ≥ 2` Exact `⟨2⟩`-Orbit Wake Obstruction
    ============================================================================================ -/

private lemma u1_half_minus_one_geometry_b29 {L : ℕ} (hL : 2 ≤ L) :
    let u1 := (3 ^ L - 1) / 2
    u1 ∈ U3 L ∧ u1 % 9 = 4 ∧ ¬ (u1 % 9 = 2 ∨ u1 % 9 = 8) ∧
      ¬ (3 ∣ u1 + 1) ∧ dbl3 L u1 = 3 ^ L - 1 := by
  dsimp only
  have h9L : 9 ∣ 3 ^ L := nine_dvd_pow_three_b29 hL
  have h3L_ge9 : 9 ≤ 3 ^ L := Nat.le_of_dvd (pow_three_pos_b29 L) h9L
  have hodd : 3 ^ L % 2 = 1 := pow_three_odd_b29 L
  have h2u1 : 2 * ((3 ^ L - 1) / 2) = 3 ^ L - 1 := by omega
  have hmod9_m1 : (3 ^ L - 1) % 9 = 8 := by
    rcases h9L with ⟨q, hq⟩
    have hq1 : 1 ≤ q := by omega
    rw [hq, show 9 * q - 1 = 8 + 9 * (q - 1) by omega, Nat.add_mul_mod_self_left]
  have hu1_mod9 : ((3 ^ L - 1) / 2) % 9 = 4 := by omega
  have hu1_mod3 : ((3 ^ L - 1) / 2) % 3 = 1 := by omega
  refine ⟨mem_U3_iff_b29.2 ⟨by omega, by omega⟩, hu1_mod9, by omega, ?_, ?_⟩
  · intro hd
    rcases hd with ⟨k, hk⟩
    omega
  · unfold dbl3
    rw [h2u1, Nat.mod_eq_of_lt (by omega)]

/-- **Theorem 3 (`[LR3A]` — Formal Barrier `#41`: All-`L ≥ 2` Exact `⟨2⟩`-Orbit Wake Obstruction
Killing `z^β`, Clamping, & Pure `v_3(u + 1)`-Damping)**:
For EVERY `L ≥ 2`, EVERY `γ : ℝ`, EVERY positive `z` solving `bellmanOp L γ arithMean3 z u = h3 γ * z u`
on `U3 L`, and EVERY fiber mean `M`:
1. **Exact `⟨2⟩`-Orbit Wake Identity**: If `bellmanOp L γ M y u = lam * y u` (`lam > 0, y > 0`) on
   inactive `u ∈ U3 L \ Act3 L`, then `log(y u / z u) - log(y (dbl3 L u) / z (dbl3 L u)) = log(h3 γ / lam)`.
2. **Power-Damping `z^β` Exact Inactive Law & Impossibility**:
   `bellmanOp L γ M (fun v => (z v) ^ β) u = 2^{-γ(1 - β)} · h3(γ)^β · (z u)^β` on EVERY inactive
   `u ∈ U3 L \ Act3 L`, which is STRICTLY `< (z u)^β` whenever `0 < γ`, `1 < h3 γ`, and
   `β < (γ * log 2) / (γ * log 2 + log (h3 γ))`!
3. **Exact `u_1 = (3^L - 1) / 2` Clamping & `v_3(u + 1)`-Damping Obstruction**:
   `u_1 = (3^L - 1)/2 ∈ U3 L` satisfies `u_1 % 9 = 4` (inactive), `3 ∤ (u_1 + 1)` (`v_3(u_1 + 1) = 0`),
   and `dbl3 L u_1 = 3^L - 1`; hence ANY damping `c v = z v * exp(-δ v)` with `δ u_1 = 0` and
   `log (h3 γ) < δ (3^L - 1)` satisfies `bellmanOp L γ M c u_1 = h3 γ * exp(-δ (3^L - 1)) * c u_1 < c u_1`! -/
theorem formal_barrier_41_all_L_two_orbit_wake_obstruction :
    (∀ {L : ℕ}, 2 ≤ L → ∀ (γ lam : ℝ) (M : ℝ → ℝ → ℝ → ℝ) {z y : ℕ → ℝ},
      0 < lam → (∀ u ∈ U3 L, 0 < z u) → (∀ u ∈ U3 L, 0 < y u) →
      (∀ u ∈ U3 L, bellmanOp L γ arithMean3 z u = h3 γ * z u) →
      ∀ u ∈ U3 L, ¬ (u % 9 = 2 ∨ u % 9 = 8) → bellmanOp L γ M y u = lam * y u →
      Real.log (y u / z u) - Real.log (y (dbl3 L u) / z (dbl3 L u)) = Real.log (h3 γ / lam)) ∧
    (∀ {L : ℕ}, 2 ≤ L → ∀ (γ β : ℝ) (M : ℝ → ℝ → ℝ → ℝ) {z : ℕ → ℝ},
      (∀ u ∈ U3 L, 0 < z u) →
      (∀ u ∈ U3 L, bellmanOp L γ arithMean3 z u = h3 γ * z u) →
      ∀ u ∈ U3 L, ¬ (u % 9 = 2 ∨ u % 9 = 8) →
      bellmanOp L γ M (fun v => (z v) ^ β) u =
        (2 : ℝ) ^ (-γ * (1 - β)) * (h3 γ) ^ β * (z u) ^ β ∧
      (0 < γ → 1 < h3 γ →
        β < (γ * Real.log 2) / (γ * Real.log 2 + Real.log (h3 γ)) →
        bellmanOp L γ M (fun v => (z v) ^ β) u < (z u) ^ β)) ∧
    (∀ {L : ℕ}, 2 ≤ L → ∀ (γ : ℝ) (M : ℝ → ℝ → ℝ → ℝ) {z δ : ℕ → ℝ},
      (∀ u ∈ U3 L, 0 < z u) →
      (∀ u ∈ U3 L, bellmanOp L γ arithMean3 z u = h3 γ * z u) →
      let u1 := (3 ^ L - 1) / 2
      u1 ∈ U3 L ∧ u1 % 9 = 4 ∧ ¬ (3 ∣ u1 + 1) ∧ dbl3 L u1 = 3 ^ L - 1 ∧
      (δ u1 = 0 →
        bellmanOp L γ M (fun v => z v * Real.exp (-δ v)) u1 =
          h3 γ * Real.exp (-δ (3 ^ L - 1)) * (z u1 * Real.exp (-δ u1)) ∧
        (Real.log (h3 γ) < δ (3 ^ L - 1) →
          bellmanOp L γ M (fun v => z v * Real.exp (-δ v)) u1 < z u1 * Real.exp (-δ u1)))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro L hL γ lam M z y hlam hz hy heig u hu hnot hyu
    have hz_inact : (2 : ℝ) ^ (-γ) * z (dbl3 L u) = h3 γ * z u := by
      have h := heig u hu; unfold bellmanOp at h; simpa [hnot] using h
    have hy_inact : (2 : ℝ) ^ (-γ) * y (dbl3 L u) = lam * y u := by
      unfold bellmanOp at hyu; simpa [hnot] using hyu
    have hzd := hz _ (mem_U3_dbl3_b29 (by omega) hu)
    have hyd := hy _ (mem_U3_dbl3_b29 (by omega) hu)
    have hzu := hz u hu
    have hyu_pos := hy u hu
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (-γ) := Real.rpow_pos_of_pos (by norm_num) _
    have hrat : (y u / z u) / (y (dbl3 L u) / z (dbl3 L u)) = h3 γ / lam := by
      field_simp [ne_of_gt hzu, ne_of_gt hyd, ne_of_gt hzd, ne_of_gt hlam]
      have hmul : (2 : ℝ) ^ (-γ) * (y u * z (dbl3 L u) * lam) =
          (2 : ℝ) ^ (-γ) * (z u * y (dbl3 L u) * h3 γ) := by
        calc (2 : ℝ) ^ (-γ) * (y u * z (dbl3 L u) * lam)
            = ((2 : ℝ) ^ (-γ) * z (dbl3 L u)) * (lam * y u) := by ring
          _ = (h3 γ * z u) * ((2 : ℝ) ^ (-γ) * y (dbl3 L u)) := by rw [hz_inact, hy_inact]
          _ = (2 : ℝ) ^ (-γ) * (z u * y (dbl3 L u) * h3 γ) := by ring
      exact mul_left_cancel₀ (ne_of_gt h2pos) hmul
    rw [← Real.log_div (ne_of_gt (div_pos hyu_pos hzu)) (ne_of_gt (div_pos hyd hzd)), hrat]
  · intro L hL γ β M z hz heig u hu hnot
    have hz_inact : (2 : ℝ) ^ (-γ) * z (dbl3 L u) = h3 γ * z u := by
      have h := heig u hu; unfold bellmanOp at h; simpa [hnot] using h
    have hzu := hz u hu
    have hzd := hz _ (mem_U3_dbl3_b29 (by omega) hu)
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (-γ) := Real.rpow_pos_of_pos (by norm_num) _
    have hz_dbl_eq : z (dbl3 L u) = (2 : ℝ) ^ γ * h3 γ * z u := by
      have hmul := congrArg (fun x => (2 : ℝ) ^ γ * x) hz_inact
      have h2id : (2 : ℝ) ^ γ * (2 : ℝ) ^ (-γ) = 1 := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_neg_cancel, Real.rpow_zero]
      rw [← mul_assoc, h2id, one_mul] at hmul
      linarith
    have hformula : bellmanOp L γ M (fun v => (z v) ^ β) u =
        (2 : ℝ) ^ (-γ * (1 - β)) * (h3 γ) ^ β * (z u) ^ β := by
      unfold bellmanOp
      simp only [hnot, ↓reduceIte, add_zero]
      rw [hz_dbl_eq,
        Real.mul_rpow (le_of_lt (mul_pos (Real.rpow_pos_of_pos (by norm_num) γ) (h3_pos_b29 γ)))
          (le_of_lt hzu),
        Real.mul_rpow (le_of_lt (Real.rpow_pos_of_pos (by norm_num) γ)) (le_of_lt (h3_pos_b29 γ)),
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← mul_assoc, ← mul_assoc,
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 2; congr 1; ring
    refine ⟨hformula, ?_⟩
    intro hγ hh3_gt1 hβ_lt
    rw [hformula]
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlogh : 0 < Real.log (h3 γ) := Real.log_pos hh3_gt1
    have hden_pos : 0 < γ * Real.log 2 + Real.log (h3 γ) := by nlinarith
    have hlog_neg : -γ * (1 - β) * Real.log 2 + β * Real.log (h3 γ) < 0 := by
      have hmul := (lt_div_iff₀ hden_pos).1 hβ_lt
      nlinarith
    have hfac_lt1 : (2 : ℝ) ^ (-γ * (1 - β)) * (h3 γ) ^ β < 1 := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
        Real.rpow_def_of_pos (h3_pos_b29 γ), ← Real.exp_add]
      have hexp : Real.exp (Real.log 2 * (-γ * (1 - β)) + Real.log (h3 γ) * β) < Real.exp 0 :=
        Real.exp_lt_exp.2 (by linarith)
      simpa using hexp
    have hzb_pos : 0 < (z u) ^ β := Real.rpow_pos_of_pos hzu β
    nlinarith
  · intro L hL γ M z δ hz heig
    dsimp only
    have hgeo := u1_half_minus_one_geometry_b29 hL
    set u1 := (3 ^ L - 1) / 2
    refine ⟨hgeo.1, hgeo.2.1, hgeo.2.2.2.1, hgeo.2.2.2.2, ?_⟩
    intro hδ0
    have hz_inact : (2 : ℝ) ^ (-γ) * z (3 ^ L - 1) = h3 γ * z u1 := by
      have h := heig u1 hgeo.1
      unfold bellmanOp at h
      simp only [hgeo.2.2.1, ↓reduceIte, add_zero, hgeo.2.2.2.2] at h
      exact h
    have hform : bellmanOp L γ M (fun v => z v * Real.exp (-δ v)) u1 =
        h3 γ * Real.exp (-δ (3 ^ L - 1)) * (z u1 * Real.exp (-δ u1)) := by
      unfold bellmanOp
      simp only [hgeo.2.2.1, ↓reduceIte, add_zero, hgeo.2.2.2.2, hδ0, neg_zero, Real.exp_zero, mul_one]
      calc (2 : ℝ) ^ (-γ) * (z (3 ^ L - 1) * Real.exp (-δ (3 ^ L - 1)))
          = ((2 : ℝ) ^ (-γ) * z (3 ^ L - 1)) * Real.exp (-δ (3 ^ L - 1)) := by ring
        _ = (h3 γ * z u1) * Real.exp (-δ (3 ^ L - 1)) := by rw [hz_inact]
        _ = h3 γ * Real.exp (-δ (3 ^ L - 1)) * z u1 := by ring
    refine ⟨hform, ?_⟩
    intro hδ_gt
    rw [hform]
    have hfac_lt1 : h3 γ * Real.exp (-δ (3 ^ L - 1)) < 1 := by
      have hexp := Real.exp_lt_exp.2 (show -δ (3 ^ L - 1) < -Real.log (h3 γ) by linarith)
      rw [Real.exp_neg, Real.exp_neg, Real.exp_log (h3_pos_b29 γ)] at hexp
      have hmul := mul_lt_mul_of_pos_left hexp (h3_pos_b29 γ)
      rwa [mul_inv_cancel₀ (ne_of_gt (h3_pos_b29 γ)), ← Real.exp_neg] at hmul
    have hc_pos : 0 < z u1 * Real.exp (-δ u1) := mul_pos (hz u1 hgeo.1) (Real.exp_pos _)
    nlinarith

/-! ============================================================================================
    §4. `[LS3A]` Crown-Jewel 5-Line Exact ZERO-ERROR `P_B` Log-Sum-Exp Doob-`h` Poisson Bridge
    ============================================================================================ -/

private lemma pb_sum_weights_eq_bellman_b29 (L : ℕ) (γ : ℝ) (z : ℕ → ℝ) (u : ℕ) :
    pbDoubleWeight L γ z u + pbActWeight L γ z u = bellmanOp L γ geomMean3 z u := rfl

private lemma pb_pointwise_defect_bounds_b29 {L : ℕ} (hL : 2 ≤ L) (γ : ℝ) {z : ℕ → ℝ}
    (hz_pos : ∀ u ∈ U3 L, 0 < z u)
    (heig : ∀ u ∈ U3 L, bellmanOp L γ arithMean3 z u = h3 γ * z u) :
    (∀ u ∈ U3 L, 0 ≤ pbDefect L γ z u) ∧
    (∀ u ∈ U3 L, ¬ (u % 9 = 2 ∨ u % 9 = 8) → pbDefect L γ z u = 0) ∧
    (∀ u ∈ Act3 L,
      let A := arithMean3 (z (oddLift3 L u 0)) (z (oddLift3 L u 1)) (z (oddLift3 L u 2))
      let G := geomMean3 (z (oddLift3 L u 0)) (z (oddLift3 L u 1)) (z (oddLift3 L u 2))
      let pAct := (((3 : ℝ) / 2) ^ γ * A) / (h3 γ * z u)
      pbDefect L γ z u ≤ pAct * Real.log (A / G)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro u hu
    unfold pbDefect
    have hzu := hz_pos u hu
    have hgm_pos : 0 < bellmanOp L γ geomMean3 z u := by
      unfold bellmanOp
      have ha : 0 < (2 : ℝ) ^ (-γ) * z (dbl3 L u) :=
        mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (hz_pos _ (mem_U3_dbl3_b29 (by omega) hu))
      split_ifs with hact
      · have hu_act : u ∈ Act3 L := Finset.mem_filter.2 ⟨hu, hact⟩
        have hb : 0 < ((3 : ℝ) / 2) ^ γ *
            geomMean3 (z (oddLift3 L u 0)) (z (oddLift3 L u 1)) (z (oddLift3 L u 2)) := by
          refine mul_pos (Real.rpow_pos_of_pos (by norm_num) _) ?_
          unfold geomMean3
          exact Real.rpow_pos_of_pos (mul_pos (mul_pos
            (hz_pos _ (mem_U3_oddLift3_b29 0 hL hu_act (by omega)))
            (hz_pos _ (mem_U3_oddLift3_b29 1 hL hu_act (by omega))))
            (hz_pos _ (mem_U3_oddLift3_b29 2 hL hu_act (by omega)))) _
        linarith
      · linarith
    have hle_am : bellmanOp L γ geomMean3 z u ≤ bellmanOp L γ arithMean3 z u := by
      unfold bellmanOp
      split_ifs with hact
      · have hu_act : u ∈ Act3 L := Finset.mem_filter.2 ⟨hu, hact⟩
        have ham := geomMean3_le_arithMean3_b29
          (hz_pos _ (mem_U3_oddLift3_b29 0 hL hu_act (by omega)))
          (hz_pos _ (mem_U3_oddLift3_b29 1 hL hu_act (by omega)))
          (hz_pos _ (mem_U3_oddLift3_b29 2 hL hu_act (by omega)))
        have hmul := mul_le_mul_of_nonneg_left ham (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2) γ)
        linarith
      · exact le_rfl
    have hdiv_le : bellmanOp L γ geomMean3 z u / z u ≤ h3 γ := by
      rw [div_le_iff₀ hzu, ← heig u hu]; exact hle_am
    linarith [Real.log_le_log (div_pos hgm_pos hzu) hdiv_le]
  · intro u hu hnot
    unfold pbDefect
    have heu := heig u hu
    unfold bellmanOp at heu ⊢
    simp only [hnot, ↓reduceIte, add_zero] at heu ⊢
    rw [heu, mul_div_cancel_right₀ _ (ne_of_gt (hz_pos u hu)), sub_self]
  · intro u hu_act
    dsimp only
    have hu : u ∈ U3 L := (Finset.mem_filter.1 hu_act).1
    have hact : u % 9 = 2 ∨ u % 9 = 8 := (Finset.mem_filter.1 hu_act).2
    have hzu := hz_pos u hu
    have h0 := hz_pos _ (mem_U3_oddLift3_b29 0 hL hu_act (by omega))
    have h1 := hz_pos _ (mem_U3_oddLift3_b29 1 hL hu_act (by omega))
    have h2 := hz_pos _ (mem_U3_oddLift3_b29 2 hL hu_act (by omega))
    set A := arithMean3 (z (oddLift3 L u 0)) (z (oddLift3 L u 1)) (z (oddLift3 L u 2))
    set G := geomMean3 (z (oddLift3 L u 0)) (z (oddLift3 L u 1)) (z (oddLift3 L u 2))
    have hA_pos : 0 < A := by dsimp only [A]; unfold arithMean3; linarith
    have hG_pos : 0 < G := by
      dsimp only [G]; unfold geomMean3; exact Real.rpow_pos_of_pos (mul_pos (mul_pos h0 h1) h2) _
    have hden_pos : 0 < h3 γ * z u := mul_pos (h3_pos_b29 γ) hzu
    set p1 := ((2 : ℝ) ^ (-γ) * z (dbl3 L u)) / (h3 γ * z u)
    set p2 := (((3 : ℝ) / 2) ^ γ * A) / (h3 γ * z u)
    have hp1_nn : 0 ≤ p1 := le_of_lt (div_pos
      (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (hz_pos _ (mem_U3_dbl3_b29 (by omega) hu)))
      hden_pos)
    have hp2_nn : 0 ≤ p2 := le_of_lt (div_pos
      (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) hA_pos) hden_pos)
    have hsum1 : p1 + p2 = 1 := by
      dsimp only [p1, p2]
      rw [← add_div]
      have heu := heig u hu
      unfold bellmanOp at heu
      simp only [hact, ↓reduceIte] at heu
      rw [heu, div_self (ne_of_gt hden_pos)]
    have hratio_eq : bellmanOp L γ geomMean3 z u / (h3 γ * z u) =
        p1 * Real.exp 0 + p2 * Real.exp (-Real.log (A / G)) := by
      unfold bellmanOp
      simp only [hact, ↓reduceIte, Real.exp_zero, mul_one, Real.exp_neg,
        Real.exp_log (div_pos hA_pos hG_pos), inv_div]
      change ((2 : ℝ) ^ (-γ) * z (dbl3 L u) + ((3 : ℝ) / 2) ^ γ * G) / (h3 γ * z u) =
        p1 + p2 * (G / A)
      dsimp only [p1, p2]
      field_simp [ne_of_gt hA_pos, ne_of_gt hden_pos]
    have hconv := exp_convex_two_b29 hp1_nn hp2_nn hsum1 (x := 0) (y := -Real.log (A / G))
    rw [mul_zero, zero_add, ← hratio_eq] at hconv
    have hlog := Real.log_le_log (Real.exp_pos _) hconv
    rw [Real.log_exp] at hlog
    have hdef_eq : pbDefect L γ z u = -Real.log (bellmanOp L γ geomMean3 z u / (h3 γ * z u)) := by
      unfold pbDefect
      have hgm_pos : 0 < bellmanOp L γ geomMean3 z u := by
        unfold bellmanOp
        simp only [hact, ↓reduceIte]
        have ha := mul_pos (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-γ))
          (hz_pos _ (mem_U3_dbl3_b29 (by omega) hu))
        have hb := mul_pos (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3 / 2) γ) hG_pos
        linarith
      rw [show bellmanOp L γ geomMean3 z u / (h3 γ * z u) =
            (bellmanOp L γ geomMean3 z u / z u) / h3 γ by ring,
        Real.log_div (ne_of_gt (div_pos hgm_pos hzu)) (ne_of_gt (h3_pos_b29 γ))]
      ring
    rw [hdef_eq]
    linarith

private lemma zero_error_pb_lse_step_b29 {L : ℕ} (hL : 2 ≤ L) (γ dbar : ℝ) {z φ : ℕ → ℝ}
    (hz_pos : ∀ u ∈ U3 L, 0 < z u)
    (hpois : ∀ u ∈ U3 L, φ u - pbKernelOp L γ z φ u ≤ dbar - pbDefect L γ z u) :
    (∀ u ∈ U3 L,
      h3 γ * Real.exp (-dbar) * (z u * Real.exp (φ u)) ≤
        bellmanOp L γ geomMean3 (fun v => z v * Real.exp (φ v)) u) ∧
    (∀ u ∈ U3 L, ¬ (u % 9 = 2 ∨ u % 9 = 8) →
      φ u - pbKernelOp L γ z φ u = dbar - pbDefect L γ z u →
      bellmanOp L γ geomMean3 (fun v => z v * Real.exp (φ v)) u =
        h3 γ * Real.exp (-dbar) * (z u * Real.exp (φ u))) := by
  have hgm_exp : ∀ x0 x1 x2 y0 y1 y2 : ℝ, 0 < x0 → 0 < x1 → 0 < x2 →
      geomMean3 (x0 * Real.exp y0) (x1 * Real.exp y1) (x2 * Real.exp y2) =
        geomMean3 x0 x1 x2 * Real.exp ((y0 + y1 + y2) / 3) := by
    intro x0 x1 x2 y0 y1 y2 hx0 hx1 hx2
    unfold geomMean3
    have hprod : (x0 * Real.exp y0) * (x1 * Real.exp y1) * (x2 * Real.exp y2) =
        (x0 * x1 * x2) * Real.exp (y0 + y1 + y2) := by
      rw [Real.exp_add, Real.exp_add]; ring
    rw [hprod, Real.mul_rpow (le_of_lt (mul_pos (mul_pos hx0 hx1) hx2)) (le_of_lt (Real.exp_pos _)),
      ← Real.exp_mul]
    congr 2; ring
  constructor
  · intro u hu
    have hzu := hz_pos u hu
    set a := pbDoubleWeight L γ z u
    set b := pbActWeight L γ z u
    set tot := a + b
    have ha_pos : 0 < a := mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
      (hz_pos _ (mem_U3_dbl3_b29 (by omega) hu))
    have htot_eq : tot = bellmanOp L γ geomMean3 z u := pb_sum_weights_eq_bellman_b29 L γ z u
    have hp := hpois u hu
    by_cases hact : u % 9 = 2 ∨ u % 9 = 8
    · have hu_act : u ∈ Act3 L := Finset.mem_filter.2 ⟨hu, hact⟩
      have h0 := hz_pos _ (mem_U3_oddLift3_b29 0 hL hu_act (by omega))
      have h1 := hz_pos _ (mem_U3_oddLift3_b29 1 hL hu_act (by omega))
      have h2 := hz_pos _ (mem_U3_oddLift3_b29 2 hL hu_act (by omega))
      have hb_pos : 0 < b := by
        dsimp only [b]; unfold pbActWeight; simp only [hact, ↓reduceIte]
        refine mul_pos (Real.rpow_pos_of_pos (by norm_num) _) ?_
        unfold geomMean3; exact Real.rpow_pos_of_pos (mul_pos (mul_pos h0 h1) h2) _
      have htot_pos : 0 < tot := add_pos ha_pos hb_pos
      have hbell_c : bellmanOp L γ geomMean3 (fun v => z v * Real.exp (φ v)) u =
          tot * ((a / tot) * Real.exp (φ (dbl3 L u)) +
            (b / tot) * Real.exp ((φ (oddLift3 L u 0) + φ (oddLift3 L u 1) + φ (oddLift3 L u 2)) / 3)) := by
        unfold bellmanOp
        simp only [hact, ↓reduceIte]
        rw [hgm_exp _ _ _ _ _ _ h0 h1 h2]
        dsimp only [a, b, pbDoubleWeight, pbActWeight]
        simp only [hact, ↓reduceIte]
        field_simp [ne_of_gt htot_pos]
      have hconv := exp_convex_two_b29
        (le_of_lt (div_pos ha_pos htot_pos)) (le_of_lt (div_pos hb_pos htot_pos))
        (by rw [← add_div, div_self (ne_of_gt htot_pos)])
        (x := φ (dbl3 L u))
        (y := (φ (oddLift3 L u 0) + φ (oddLift3 L u 1) + φ (oddLift3 L u 2)) / 3)
      have hker : pbKernelOp L γ z φ u =
          (a / tot) * φ (dbl3 L u) +
            (b / tot) * ((φ (oddLift3 L u 0) + φ (oddLift3 L u 1) + φ (oddLift3 L u 2)) / 3) := by
        unfold pbKernelOp; simp only [hact, ↓reduceIte]; rfl
      rw [← hker] at hconv
      have hdef_exp : tot * Real.exp (pbKernelOp L γ z φ u) ≥
          h3 γ * Real.exp (-dbar) * (z u * Real.exp (φ u)) := by
        have h1' : -dbar + φ u + Real.log (h3 γ) ≤ pbKernelOp L γ z φ u + Real.log (tot / z u) := by
          unfold pbDefect at hp; rw [← htot_eq] at hp; linarith
        have hexp := Real.exp_le_exp.2 h1'
        rw [Real.exp_add, Real.exp_add, Real.exp_add,
          Real.exp_log (h3_pos_b29 γ), Real.exp_log (div_pos htot_pos hzu)] at hexp
        have hmul := mul_le_mul_of_nonneg_right hexp (le_of_lt hzu)
        have hl : Real.exp (-dbar) * Real.exp (φ u) * h3 γ * z u =
            h3 γ * Real.exp (-dbar) * (z u * Real.exp (φ u)) := by ring
        have hr : Real.exp (pbKernelOp L γ z φ u) * (tot / z u) * z u =
            tot * Real.exp (pbKernelOp L γ z φ u) := by
          field_simp [ne_of_gt hzu]
        linarith
      rw [hbell_c]
      exact le_trans hdef_exp (mul_le_mul_of_nonneg_left hconv (le_of_lt htot_pos))
    · have hb0 : b = 0 := by dsimp only [b]; unfold pbActWeight; simp only [hact, ↓reduceIte]
      have htot_a : tot = a := by dsimp only [tot]; rw [hb0, add_zero]
      have hker : pbKernelOp L γ z φ u = φ (dbl3 L u) := by
        unfold pbKernelOp
        simp only [hact, ↓reduceIte, add_zero]
        change (a / tot) * φ (dbl3 L u) = φ (dbl3 L u)
        rw [htot_a, div_self (ne_of_gt ha_pos), one_mul]
      have hbell_c : bellmanOp L γ geomMean3 (fun v => z v * Real.exp (φ v)) u =
          tot * Real.exp (φ (dbl3 L u)) := by
        unfold bellmanOp
        simp only [hact, ↓reduceIte, add_zero]
        rw [htot_a]; dsimp only [a, pbDoubleWeight]; ring
      rw [hbell_c]
      have h1' : -dbar + φ u + Real.log (h3 γ) ≤ φ (dbl3 L u) + Real.log (tot / z u) := by
        unfold pbDefect at hp; rw [← htot_eq, hker] at hp; linarith
      have hexp := Real.exp_le_exp.2 h1'
      rw [Real.exp_add, Real.exp_add, Real.exp_add,
        Real.exp_log (h3_pos_b29 γ), Real.exp_log (div_pos (by rwa [htot_a]) hzu)] at hexp
      have hmul := mul_le_mul_of_nonneg_right hexp (le_of_lt hzu)
      have hl : Real.exp (-dbar) * Real.exp (φ u) * h3 γ * z u =
          h3 γ * Real.exp (-dbar) * (z u * Real.exp (φ u)) := by ring
      have hr : Real.exp (φ (dbl3 L u)) * (tot / z u) * z u =
          tot * Real.exp (φ (dbl3 L u)) := by field_simp [ne_of_gt hzu]
      linarith
  · intro u hu hnot hpeq
    have hzu := hz_pos u hu
    set a := pbDoubleWeight L γ z u
    have ha_pos : 0 < a := mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
      (hz_pos _ (mem_U3_dbl3_b29 (by omega) hu))
    have hbell_z : bellmanOp L γ geomMean3 z u = a := by
      unfold bellmanOp; simp only [hnot, ↓reduceIte, add_zero]; rfl
    have hker : pbKernelOp L γ z φ u = φ (dbl3 L u) := by
      unfold pbKernelOp
      simp only [hnot, ↓reduceIte, add_zero]
      have hb0 : pbActWeight L γ z u = 0 := by unfold pbActWeight; simp only [hnot, ↓reduceIte]
      change (a / (a + pbActWeight L γ z u)) * φ (dbl3 L u) = φ (dbl3 L u)
      rw [hb0, add_zero, div_self (ne_of_gt ha_pos), one_mul]
    have hbell_c : bellmanOp L γ geomMean3 (fun v => z v * Real.exp (φ v)) u =
        a * Real.exp (φ (dbl3 L u)) := by
      unfold bellmanOp; simp only [hnot, ↓reduceIte, add_zero]; dsimp only [a, pbDoubleWeight]; ring
    rw [hbell_c]
    have h1' : φ (dbl3 L u) + Real.log (a / z u) = -dbar + φ u + Real.log (h3 γ) := by
      unfold pbDefect at hpeq; rw [hbell_z, hker] at hpeq; linarith
    have hexp := congrArg Real.exp h1'
    rw [Real.exp_add, Real.exp_add, Real.exp_add,
      Real.exp_log (div_pos ha_pos hzu), Real.exp_log (h3_pos_b29 γ)] at hexp
    have hmul := congrArg (fun x => x * z u) hexp
    have hl : Real.exp (φ (dbl3 L u)) * (a / z u) * z u = a * Real.exp (φ (dbl3 L u)) := by
      field_simp [ne_of_gt hzu]
    have hr : Real.exp (-dbar) * Real.exp (φ u) * h3 γ * z u =
        h3 γ * Real.exp (-dbar) * (z u * Real.exp (φ u)) := by ring
    linarith

/-- **Theorem 4 (`[LS3A]` — Crown-Jewel 5-Line Exact ZERO-ERROR `P_B` Log-Sum-Exp Doob-`h`
Poisson Bridge Theorem, ALL `L ≥ 2`, ALL `γ : ℝ`)**:
1. **Exact Pointwise Defect Bounds**: For any positive `Aunif3`-eigenvector `z` (`B_arith z = h_3 z`),
   `0 ≤ pbDefect L γ z u` on `U3 L`, `pbDefect L γ z u = 0` on ALL `2/3` inactive states, and
   `pbDefect L γ z u ≤ p_act(u) * log(AM_3(z) / GM_3(z))` on ALL active states `u ∈ Act3 L`.
2. **Literal Zero-Error Log-Sum-Exp Doob-`h` Theorem**: For ANY positive `z`, ANY `φ`, and ANY
   `dbar` satisfying `(I - P_B) φ ≤ dbar - d_B` on `U3 L`, setting `c u := z u * exp(φ u)` gives
   `h_3(γ) * exp(-dbar) * c u ≤ bellmanOp L γ geomMean3 c u` on ALL `u ∈ U3 L`, with **EXACT EQUALITY**
   on every inactive state where `(I - P_B) φ = dbar - d_B`!
3. **End-to-End Unconditional `L^q` Blowup Bridge**: Whenever `1 < h_3(γ) * exp(-dbar)` (equivalently
   `dbar < log(h_3(γ))`), combining Part (2) with Theorem 1 unconditionally produces `s > 0, C > 0, r > 1`
   forcing `E_{U_3(k)}[(gVec k γ)^{-s}] ≤ C · (r⁻¹)^{k-L}` AND `kappaQ k q p ≥ C^{-(q-1)} · (r^{q-1})^{k-L}`
   for ALL `k ≥ L, q > 1, KLFeasible3 k γ p`! -/
theorem exact_zero_error_pb_log_sum_exp_doob_h_poisson_bridge :
    (∀ {L : ℕ}, 2 ≤ L → ∀ (γ : ℝ) {z : ℕ → ℝ},
      (∀ u ∈ U3 L, 0 < z u) →
      (∀ u ∈ U3 L, bellmanOp L γ arithMean3 z u = h3 γ * z u) →
      (∀ u ∈ U3 L, 0 ≤ pbDefect L γ z u) ∧
      (∀ u ∈ U3 L, ¬ (u % 9 = 2 ∨ u % 9 = 8) → pbDefect L γ z u = 0) ∧
      (∀ u ∈ Act3 L,
        let A := arithMean3 (z (oddLift3 L u 0)) (z (oddLift3 L u 1)) (z (oddLift3 L u 2))
        let G := geomMean3 (z (oddLift3 L u 0)) (z (oddLift3 L u 1)) (z (oddLift3 L u 2))
        let pAct := (((3 : ℝ) / 2) ^ γ * A) / (h3 γ * z u)
        pbDefect L γ z u ≤ pAct * Real.log (A / G))) ∧
    (∀ {L : ℕ}, 2 ≤ L → ∀ (γ dbar : ℝ) {z φ : ℕ → ℝ},
      (∀ u ∈ U3 L, 0 < z u) →
      (∀ u ∈ U3 L, φ u - pbKernelOp L γ z φ u ≤ dbar - pbDefect L γ z u) →
      (∀ u ∈ U3 L,
        h3 γ * Real.exp (-dbar) * (z u * Real.exp (φ u)) ≤
          bellmanOp L γ geomMean3 (fun v => z v * Real.exp (φ v)) u) ∧
      (∀ u ∈ U3 L, ¬ (u % 9 = 2 ∨ u % 9 = 8) →
        φ u - pbKernelOp L γ z φ u = dbar - pbDefect L γ z u →
        bellmanOp L γ geomMean3 (fun v => z v * Real.exp (φ v)) u =
          h3 γ * Real.exp (-dbar) * (z u * Real.exp (φ u)))) ∧
    (∀ {L : ℕ}, 2 ≤ L → ∀ (γ dbar : ℝ) {z φ : ℕ → ℝ},
      (∀ u ∈ U3 L, 0 < z u) →
      (∀ u ∈ U3 L, φ u - pbKernelOp L γ z φ u ≤ dbar - pbDefect L γ z u) →
      1 < h3 γ * Real.exp (-dbar) →
      ∃ s : ℝ, 0 < s ∧ ∃ C : ℝ, 0 < C ∧ ∃ r : ℝ, 1 < r ∧
        (∀ k : ℕ, L ≤ k →
          (1 / ((U3 k).card : ℝ)) * ∑ u ∈ U3 k, (gVec k γ u) ^ (-s) ≤ C * (r⁻¹) ^ (k - L)) ∧
        (∀ (k : ℕ) (q : ℝ) (p : ℕ → ℝ), L ≤ k → 1 < q → KLFeasible3 k γ p →
          C ^ (-(q - 1)) * (r ^ (q - 1)) ^ (k - L) ≤ kappaQ k q p)) := by
  refine ⟨fun hL γ _ hz heig => pb_pointwise_defect_bounds_b29 hL γ hz heig,
    fun hL γ dbar _ _ hz hpois => zero_error_pb_lse_step_b29 hL γ dbar hz hpois, ?_⟩
  intro L hL γ dbar z φ hz hpois hlam
  have hstep := (zero_error_pb_lse_step_b29 hL γ dbar hz hpois).1
  exact primal_geomMean_to_kappaQ_b29 hL γ (h3 γ * Real.exp (-dbar)) hlam
    (fun u hu => mul_pos (hz u hu) (Real.exp_pos _)) hstep

/-! ============================================================================================
    §5. `[LS3C]` Brutal `5x + 1` Falsification (`20`-State PASS at `9/20` vs Certified
    UNCONDITIONAL IMPOSSIBILITY at `3/5` Despite `hGen 5 (3/5) > 1`!)
    ============================================================================================ -/

private def d5Pass_b29 (u : ℕ) : ℕ :=
  match u with
  | 1 => 2467 | 2 => 2630 | 3 => 2640 | 4 => 2804
  | 6 => 2337 | 7 => 2322 | 8 => 2990 | 9 => 2465
  | 11 => 1908 | 12 => 2492 | 13 => 2313 | 14 => 2476
  | 16 => 2178 | 17 => 2312 | 18 => 2629 | 19 => 2169
  | 21 => 2168 | 22 => 2035 | 23 => 2833 | 24 => 2657
  | _ => 1

private def d5Fail_b29 (u : ℕ) : ℕ :=
  match u with
  | 1 => 490 | 2 => 529 | 3 => 524 | 4 => 571
  | 6 => 459 | 7 => 450 | 8 => 616 | 9 => 491
  | 11 => 361 | 12 => 495 | 13 => 454 | 14 => 485
  | 16 => 417 | 17 => 455 | 18 => 530 | 19 => 421
  | 21 => 421 | 22 => 390 | 23 => 577 | 24 => 535
  | _ => 1

private def check5Pass_step_b29 (u : ℕ) : Bool :=
  if u % 5 == 0 then true else
  let du := d5Pass_b29 u
  let dd := d5Pass_b29 ((2 * u) % 25)
  let actTerm :=
    if u % 5 == 3 && u % 25 != 13 then
      let b := ((2 * u - 1) / 5) % 5
      15103 * d5Pass_b29 b * d5Pass_b29 (b + 5) * d5Pass_b29 (b + 10) *
        d5Pass_b29 (b + 15) * d5Pass_b29 (b + 20)
    else 0
  decide (0 < du) && decide (1005 * 10000 * du ^ 5 ≤ 1000 * (7320 * dd ^ 5 + actTerm))

private def check5Fail_step_b29 (u : ℕ) : Bool :=
  if u % 5 == 0 then true else
  let du := d5Fail_b29 u
  let dd := d5Fail_b29 ((2 * u) % 25)
  let actTerm :=
    if u % 5 == 3 && u % 25 != 13 then
      let b := ((2 * u - 1) / 5) % 5
      17329 * d5Fail_b29 b * d5Fail_b29 (b + 5) * d5Fail_b29 (b + 10) *
        d5Fail_b29 (b + 15) * d5Fail_b29 (b + 20)
    else 0
  decide (0 < du) && decide (100 * (6598 * dd ^ 5 + actTerm) ≤ 98 * 10000 * du ^ 5)

private lemma check5Pass_all_b29 : ∀ u : Fin 25, check5Pass_step_b29 u.1 = true := by decide

private lemma check5Fail_all_b29 : ∀ u : Fin 25, check5Fail_step_b29 u.1 = true := by decide

private lemma geomMean5_pow5_b29 {a0 a1 a2 a3 a4 : ℝ}
    (h0 : 0 ≤ a0) (h1 : 0 ≤ a1) (h2 : 0 ≤ a2) (h3 : 0 ≤ a3) (h4 : 0 ≤ a4) :
    geomMean5 (a0 ^ (5 : ℕ)) (a1 ^ (5 : ℕ)) (a2 ^ (5 : ℕ)) (a3 ^ (5 : ℕ)) (a4 ^ (5 : ℕ)) =
      a0 * a1 * a2 * a3 * a4 := by
  unfold geomMean5
  have hprod : a0 ^ (5 : ℕ) * a1 ^ (5 : ℕ) * a2 ^ (5 : ℕ) * a3 ^ (5 : ℕ) * a4 ^ (5 : ℕ) =
      (a0 * a1 * a2 * a3 * a4) ^ (5 : ℕ) := by ring
  rw [hprod, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  norm_num

private lemma bellmanOp5_impossibility_of_supereig_b29 {γ lam : ℝ} (hlam : lam < 1)
    {v : ℕ → ℝ} (hv_pos : ∀ u ∈ U5 2, 0 < v u)
    (hsup : ∀ u ∈ U5 2, bellmanOp5 2 γ geomMean5 v u ≤ lam * v u) :
    ¬ ∃ y : ℕ → ℝ, (∀ u ∈ U5 2, 0 < y u) ∧ (∀ u ∈ U5 2, y u ≤ bellmanOp5 2 γ geomMean5 y u) := by
  rintro ⟨y, hy_pos, hy_sub⟩
  have hne : (U5 2).Nonempty := ⟨1, by unfold U5; simp⟩
  rcases Finset.exists_max_image (U5 2) (fun u => y u / v u) hne with ⟨u0, hu0, hmax⟩
  set R := y u0 / v u0
  have hR_pos : 0 < R := div_pos (hy_pos u0 hu0) (hv_pos u0 hu0)
  have hle_R : ∀ w ∈ U5 2, y w ≤ R * v w := by
    intro w hw
    have hm := hmax w hw
    rwa [div_le_iff₀ (hv_pos w hw)] at hm
  have hdbl_mem : dbl5 2 u0 ∈ U5 2 := by
    unfold U5 at hu0 ⊢
    unfold dbl5
    simp only [Finset.mem_filter, Finset.mem_range] at hu0 ⊢
    exact ⟨Nat.mod_lt _ (by norm_num), by omega⟩
  have hbell_le : bellmanOp5 2 γ geomMean5 y u0 ≤ R * bellmanOp5 2 γ geomMean5 v u0 := by
    unfold bellmanOp5
    have hd_le : (2 : ℝ) ^ (-γ) * y (dbl5 2 u0) ≤ R * ((2 : ℝ) ^ (-γ) * v (dbl5 2 u0)) := by
      have hm := mul_le_mul_of_nonneg_left (hle_R _ hdbl_mem)
        (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-γ))
      linarith
    split_ifs with hact
    · have hlift_mem : ∀ j : ℕ, j < 5 → oddLift5 2 u0 j ∈ U5 2 := by
        intro j hj
        unfold U5 at hu0 ⊢
        unfold oddLift5
        simp only [Finset.mem_filter, Finset.mem_range] at hu0 ⊢
        omega
      have hl0 := hle_R _ (hlift_mem 0 (by omega))
      have hl1 := hle_R _ (hlift_mem 1 (by omega))
      have hl2 := hle_R _ (hlift_mem 2 (by omega))
      have hl3 := hle_R _ (hlift_mem 3 (by omega))
      have hl4 := hle_R _ (hlift_mem 4 (by omega))
      have hgm_le :
          geomMean5 (y (oddLift5 2 u0 0)) (y (oddLift5 2 u0 1)) (y (oddLift5 2 u0 2))
            (y (oddLift5 2 u0 3)) (y (oddLift5 2 u0 4)) ≤
          R * geomMean5 (v (oddLift5 2 u0 0)) (v (oddLift5 2 u0 1)) (v (oddLift5 2 u0 2))
            (v (oddLift5 2 u0 3)) (v (oddLift5 2 u0 4)) := by
        have hprod_le :
            y (oddLift5 2 u0 0) * y (oddLift5 2 u0 1) * y (oddLift5 2 u0 2) *
              y (oddLift5 2 u0 3) * y (oddLift5 2 u0 4) ≤
            (R ^ (5 : ℕ)) * (v (oddLift5 2 u0 0) * v (oddLift5 2 u0 1) * v (oddLift5 2 u0 2) *
              v (oddLift5 2 u0 3) * v (oddLift5 2 u0 4)) := by
          have p1 : y (oddLift5 2 u0 0) * y (oddLift5 2 u0 1) ≤
              (R * v (oddLift5 2 u0 0)) * (R * v (oddLift5 2 u0 1)) :=
            mul_le_mul hl0 hl1 (le_of_lt (hy_pos _ (hlift_mem 1 (by omega))))
              (le_of_lt (mul_pos hR_pos (hv_pos _ (hlift_mem 0 (by omega)))))
          have p2 : y (oddLift5 2 u0 0) * y (oddLift5 2 u0 1) * y (oddLift5 2 u0 2) ≤
              ((R * v (oddLift5 2 u0 0)) * (R * v (oddLift5 2 u0 1))) * (R * v (oddLift5 2 u0 2)) :=
            mul_le_mul p1 hl2 (le_of_lt (hy_pos _ (hlift_mem 2 (by omega))))
              (mul_nonneg (le_of_lt (mul_pos hR_pos (hv_pos _ (hlift_mem 0 (by omega)))))
                (le_of_lt (mul_pos hR_pos (hv_pos _ (hlift_mem 1 (by omega))))))
          have p3 : y (oddLift5 2 u0 0) * y (oddLift5 2 u0 1) * y (oddLift5 2 u0 2) * y (oddLift5 2 u0 3) ≤
              (((R * v (oddLift5 2 u0 0)) * (R * v (oddLift5 2 u0 1))) * (R * v (oddLift5 2 u0 2))) *
                (R * v (oddLift5 2 u0 3)) :=
            mul_le_mul p2 hl3 (le_of_lt (hy_pos _ (hlift_mem 3 (by omega)))) (by
              have := hv_pos _ (hlift_mem 0 (by omega))
              have := hv_pos _ (hlift_mem 1 (by omega))
              have := hv_pos _ (hlift_mem 2 (by omega))
              positivity)
          have p4 := mul_le_mul p3 hl4 (le_of_lt (hy_pos _ (hlift_mem 4 (by omega)))) (by
            have := hv_pos _ (hlift_mem 0 (by omega))
            have := hv_pos _ (hlift_mem 1 (by omega))
            have := hv_pos _ (hlift_mem 2 (by omega))
            have := hv_pos _ (hlift_mem 3 (by omega))
            positivity)
          linarith
        have hpy_nn : 0 ≤ y (oddLift5 2 u0 0) * y (oddLift5 2 u0 1) * y (oddLift5 2 u0 2) *
            y (oddLift5 2 u0 3) * y (oddLift5 2 u0 4) := by
          have := hy_pos _ (hlift_mem 0 (by omega))
          have := hy_pos _ (hlift_mem 1 (by omega))
          have := hy_pos _ (hlift_mem 2 (by omega))
          have := hy_pos _ (hlift_mem 3 (by omega))
          have := hy_pos _ (hlift_mem 4 (by omega))
          positivity
        have hpv_nn : 0 ≤ v (oddLift5 2 u0 0) * v (oddLift5 2 u0 1) * v (oddLift5 2 u0 2) *
            v (oddLift5 2 u0 3) * v (oddLift5 2 u0 4) := by
          have := hv_pos _ (hlift_mem 0 (by omega))
          have := hv_pos _ (hlift_mem 1 (by omega))
          have := hv_pos _ (hlift_mem 2 (by omega))
          have := hv_pos _ (hlift_mem 3 (by omega))
          have := hv_pos _ (hlift_mem 4 (by omega))
          positivity
        unfold geomMean5
        have hrpow := Real.rpow_le_rpow hpy_nn hprod_le (by norm_num : (0 : ℝ) ≤ 1 / 5)
        rw [Real.mul_rpow (pow_nonneg (le_of_lt hR_pos) 5) hpv_nn,
          ← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hR_pos)] at hrpow
        norm_num at hrpow
        exact hrpow
      have hmul5 := mul_le_mul_of_nonneg_left hgm_le
        (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 5 / 2) γ)
      linarith
    · linarith
  have hsup_u0 := mul_le_mul_of_nonneg_left (hsup u0 hu0) (le_of_lt hR_pos)
  have hRv : R * v u0 = y u0 := div_mul_cancel₀ _ (ne_of_gt (hv_pos u0 hu0))
  have hcontra : y u0 ≤ lam * y u0 := by
    calc y u0 ≤ bellmanOp5 2 γ geomMean5 y u0 := hy_sub u0 hu0
      _ ≤ R * bellmanOp5 2 γ geomMean5 v u0 := hbell_le
      _ ≤ R * (lam * v u0) := hsup_u0
      _ = lam * (R * v u0) := by ring
      _ = lam * y u0 := by rw [hRv]
  have hy0_pos := hy_pos u0 hu0
  nlinarith

/-- **Theorem 5 (`[LS3C]` — Brutal `5x + 1` Falsification: Certified `20`-State PASS at `γ = 9/20`
vs Certified `20`-State UNCONDITIONAL IMPOSSIBILITY at `γ = 3/5` Despite `hGen 5 (3/5) > 1`!)**:
1. BOTH `1 < hGen 5 (9 / 20)` AND `1 < hGen 5 (3 / 5)` hold unconditionally!
2. At `γ = 9 / 20 = 0.45` (`< γ_crit^{(5)}`), an explicit `20`-state pure-`ℕ` `d^5` certificate
   satisfies `∀ u ∈ U5 2, (1005 / 1000) * y u ≤ bellmanOp5 2 (9 / 20) geomMean5 y u`!
3. At `γ = 3 / 5 = 0.60` (`> γ_crit^{(5)}`), an explicit `20`-state pure-`ℕ` `d^5` supereigenvector
   satisfies `∀ u ∈ U5 2, bellmanOp5 2 (3 / 5) geomMean5 v u ≤ (98 / 100) * v u`, proving
   UNCONDITIONALLY `¬ ∃ y, (∀ u ∈ U5 2, 0 < y u) ∧ (∀ u ∈ U5 2, y u ≤ bellmanOp5 2 (3 / 5) geomMean5 y u)`
   despite `hGen 5 (3 / 5) > 1`! -/
theorem brutal_5x_plus_1_geom_mean_bellman_pass_at_45_vs_impossibility_at_60 :
    1 < hGen 5 ((9 : ℝ) / 20) ∧
    1 < hGen 5 ((3 : ℝ) / 5) ∧
    (∃ y : ℕ → ℝ, (∀ u ∈ U5 2, 0 < y u) ∧
      ∀ u ∈ U5 2, (1005 / 1000 : ℝ) * y u ≤ bellmanOp5 2 ((9 : ℝ) / 20) geomMean5 y u) ∧
    (∃ v : ℕ → ℝ, (∀ u ∈ U5 2, 0 < v u) ∧
      ∀ u ∈ U5 2, bellmanOp5 2 ((3 : ℝ) / 5) geomMean5 v u ≤ (98 / 100 : ℝ) * v u) ∧
    (¬ ∃ y : ℕ → ℝ, (∀ u ∈ U5 2, 0 < y u) ∧
      ∀ u ∈ U5 2, y u ≤ bellmanOp5 2 ((3 : ℝ) / 5) geomMean5 y u) := by
  -- 1. Pure-integer weight bounds for γ = 9/20 and γ = 3/5
  have h2_45 : (7320 : ℝ) / 10000 ≤ (2 : ℝ) ^ (-((9 : ℝ) / 20)) := by
    have hnat : 7320 ^ 20 * 2 ^ 9 ≤ 10000 ^ 20 := by decide
    simpa using rat_le_two_neg_rpow_b29 (c := 7320) (d := 10000) (p := 9) (q := 20)
      (by omega) (by omega) hnat
  have h52_45 : (15103 : ℝ) / 10000 ≤ ((5 : ℝ) / 2) ^ ((9 : ℝ) / 20) := by
    have hnat : 15103 ^ 20 * 2 ^ 9 ≤ 10000 ^ 20 * 5 ^ 9 := by decide
    simpa using rat_le_pow_bound_b29 (a := 5) (b := 2) (c := 15103) (d := 10000) (p := 9) (q := 20)
      (by omega) (by omega) (by omega) hnat
  have h2_60_lo : (6597 : ℝ) / 10000 ≤ (2 : ℝ) ^ (-((3 : ℝ) / 5)) := by
    have hnat : 6597 ^ 5 * 2 ^ 3 ≤ 10000 ^ 5 := by decide
    simpa using rat_le_two_neg_rpow_b29 (c := 6597) (d := 10000) (p := 3) (q := 5)
      (by omega) (by omega) hnat
  have h52_60_lo : (17328 : ℝ) / 10000 ≤ ((5 : ℝ) / 2) ^ ((3 : ℝ) / 5) := by
    have hnat : 17328 ^ 5 * 2 ^ 3 ≤ 10000 ^ 5 * 5 ^ 3 := by decide
    simpa using rat_le_pow_bound_b29 (a := 5) (b := 2) (c := 17328) (d := 10000) (p := 3) (q := 5)
      (by omega) (by omega) (by omega) hnat
  have h2_60_hi : (2 : ℝ) ^ (-((3 : ℝ) / 5)) ≤ 6598 / 10000 := by
    have hnat : 10000 ^ 5 ≤ 2 ^ 3 * 6598 ^ 5 := by decide
    simpa using two_neg_rpow_le_rat_b29 (c := 6598) (d := 10000) (p := 3) (q := 5)
      (by omega) (by omega) hnat
  have h52_60_hi : ((5 : ℝ) / 2) ^ ((3 : ℝ) / 5) ≤ 17329 / 10000 := by
    have hnat : 5 ^ 3 * 10000 ^ 5 ≤ 2 ^ 3 * 17329 ^ 5 := by decide
    simpa using pow_le_rat_bound_b29 (a := 5) (b := 2) (c := 17329) (d := 10000) (p := 3) (q := 5)
      (by omega) (by omega) (by omega) hnat
  have hh5_45 : 1 < hGen 5 ((9 : ℝ) / 20) := by
    unfold hGen; norm_num at *; linarith
  have hh5_60 : 1 < hGen 5 ((3 : ℝ) / 5) := by
    unfold hGen; norm_num at *; linarith
  -- 2. PASS at γ = 9/20
  let yPass : ℕ → ℝ := fun u => ((d5Pass_b29 u : ℝ)) ^ (5 : ℕ)
  have hyPass_pos : ∀ u ∈ U5 2, 0 < yPass u := by
    intro u hu
    unfold U5 at hu; simp only [Finset.mem_filter, Finset.mem_range] at hu
    have hchk := check5Pass_all_b29 ⟨u, hu.1⟩
    unfold check5Pass_step_b29 at hchk
    have h5 : (u % 5 == 0) = false := beq_false_of_ne hu.2
    simp only [h5, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hchk
    exact pow_pos (Nat.cast_pos.2 hchk.1) 5
  have hyPass_cert : ∀ u ∈ U5 2, (1005 / 1000 : ℝ) * yPass u ≤ bellmanOp5 2 ((9 : ℝ) / 20) geomMean5 yPass u := by
    intro u hu
    unfold U5 at hu; simp only [Finset.mem_filter, Finset.mem_range] at hu
    have hchk := check5Pass_all_b29 ⟨u, hu.1⟩
    unfold check5Pass_step_b29 at hchk
    have h5 : (u % 5 == 0) = false := beq_false_of_ne hu.2
    simp only [h5, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hchk
    unfold bellmanOp5 dbl5
    dsimp only [yPass]
    rw [show (5 : ℕ) ^ 2 = 25 by norm_num]
    have hd_nn : 0 ≤ ((d5Pass_b29 ((2 * u) % 25) : ℝ)) ^ (5 : ℕ) := by positivity
    have hterm1 := mul_le_mul_of_nonneg_right h2_45 hd_nn
    by_cases hact : u % 5 = 3 ∧ u % 25 ≠ 13
    · have hstep := hchk.2
      simp only [beq_iff_eq, bne_iff_ne] at hstep
      simp only [eq_true hact, ↓reduceIte] at hstep
      have hnat_R : ((1005 * 10000 * d5Pass_b29 u ^ 5 : ℕ) : ℝ) ≤
          ((1000 * (7320 * d5Pass_b29 (2 * u % 25) ^ 5 +
            15103 * d5Pass_b29 ((2 * u - 1) / 5 % 5) * d5Pass_b29 ((2 * u - 1) / 5 % 5 + 5) *
              d5Pass_b29 ((2 * u - 1) / 5 % 5 + 10) * d5Pass_b29 ((2 * u - 1) / 5 % 5 + 15) *
              d5Pass_b29 ((2 * u - 1) / 5 % 5 + 20)) : ℕ) : ℝ) := Nat.cast_le.2 hstep
      push_cast at hnat_R
      simp only [eq_true hact, ↓reduceIte]
      have hgm_eq :
          geomMean5 ((d5Pass_b29 (oddLift5 2 u 0) : ℝ) ^ (5 : ℕ))
            ((d5Pass_b29 (oddLift5 2 u 1) : ℝ) ^ (5 : ℕ))
            ((d5Pass_b29 (oddLift5 2 u 2) : ℝ) ^ (5 : ℕ))
            ((d5Pass_b29 (oddLift5 2 u 3) : ℝ) ^ (5 : ℕ))
            ((d5Pass_b29 (oddLift5 2 u 4) : ℝ) ^ (5 : ℕ)) =
          (d5Pass_b29 (((2 * u - 1) / 5) % 5) : ℝ) *
          (d5Pass_b29 (((2 * u - 1) / 5) % 5 + 5) : ℝ) *
          (d5Pass_b29 (((2 * u - 1) / 5) % 5 + 10) : ℝ) *
          (d5Pass_b29 (((2 * u - 1) / 5) % 5 + 15) : ℝ) *
          (d5Pass_b29 (((2 * u - 1) / 5) % 5 + 20) : ℝ) := by
        rw [geomMean5_pow5_b29 (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
          (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
        unfold oddLift5; norm_num
      rw [hgm_eq]
      have hterm2 := mul_le_mul_of_nonneg_right h52_45 (by positivity :
        0 ≤ (d5Pass_b29 (((2 * u - 1) / 5) % 5) : ℝ) *
          (d5Pass_b29 (((2 * u - 1) / 5) % 5 + 5) : ℝ) *
          (d5Pass_b29 (((2 * u - 1) / 5) % 5 + 10) : ℝ) *
          (d5Pass_b29 (((2 * u - 1) / 5) % 5 + 15) : ℝ) *
          (d5Pass_b29 (((2 * u - 1) / 5) % 5 + 20) : ℝ))
      linarith
    · have hstep := hchk.2
      simp only [beq_iff_eq, bne_iff_ne, hact, ↓reduceIte, add_zero] at hstep
      have hnat_R : ((1005 * 10000 * d5Pass_b29 u ^ 5 : ℕ) : ℝ) ≤
          ((1000 * (7320 * d5Pass_b29 (2 * u % 25) ^ 5) : ℕ) : ℝ) := Nat.cast_le.2 hstep
      push_cast at hnat_R
      simp only [hact, ↓reduceIte, add_zero]
      linarith
  -- 3. FAIL / UNCONDITIONAL IMPOSSIBILITY at γ = 3/5
  let vFail : ℕ → ℝ := fun u => ((d5Fail_b29 u : ℝ)) ^ (5 : ℕ)
  have hvFail_pos : ∀ u ∈ U5 2, 0 < vFail u := by
    intro u hu
    unfold U5 at hu; simp only [Finset.mem_filter, Finset.mem_range] at hu
    have hchk := check5Fail_all_b29 ⟨u, hu.1⟩
    unfold check5Fail_step_b29 at hchk
    have h5 : (u % 5 == 0) = false := beq_false_of_ne hu.2
    simp only [h5, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hchk
    exact pow_pos (Nat.cast_pos.2 hchk.1) 5
  have hvFail_sup : ∀ u ∈ U5 2, bellmanOp5 2 ((3 : ℝ) / 5) geomMean5 vFail u ≤ (98 / 100 : ℝ) * vFail u := by
    intro u hu
    unfold U5 at hu; simp only [Finset.mem_filter, Finset.mem_range] at hu
    have hchk := check5Fail_all_b29 ⟨u, hu.1⟩
    unfold check5Fail_step_b29 at hchk
    have h5 : (u % 5 == 0) = false := beq_false_of_ne hu.2
    simp only [h5, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hchk
    unfold bellmanOp5 dbl5
    dsimp only [vFail]
    rw [show (5 : ℕ) ^ 2 = 25 by norm_num]
    have hd_nn : 0 ≤ ((d5Fail_b29 ((2 * u) % 25) : ℝ)) ^ (5 : ℕ) := by positivity
    have hterm1 := mul_le_mul_of_nonneg_right h2_60_hi hd_nn
    by_cases hact : u % 5 = 3 ∧ u % 25 ≠ 13
    · have hstep := hchk.2
      simp only [beq_iff_eq, bne_iff_ne] at hstep
      simp only [eq_true hact, ↓reduceIte] at hstep
      have hnat_R : ((100 * (6598 * d5Fail_b29 (2 * u % 25) ^ 5 +
            17329 * d5Fail_b29 ((2 * u - 1) / 5 % 5) * d5Fail_b29 ((2 * u - 1) / 5 % 5 + 5) *
              d5Fail_b29 ((2 * u - 1) / 5 % 5 + 10) * d5Fail_b29 ((2 * u - 1) / 5 % 5 + 15) *
              d5Fail_b29 ((2 * u - 1) / 5 % 5 + 20)) : ℕ) : ℝ) ≤
          ((98 * 10000 * d5Fail_b29 u ^ 5 : ℕ) : ℝ) := Nat.cast_le.2 hstep
      push_cast at hnat_R
      simp only [eq_true hact, ↓reduceIte]
      have hgm_eq :
          geomMean5 ((d5Fail_b29 (oddLift5 2 u 0) : ℝ) ^ (5 : ℕ))
            ((d5Fail_b29 (oddLift5 2 u 1) : ℝ) ^ (5 : ℕ))
            ((d5Fail_b29 (oddLift5 2 u 2) : ℝ) ^ (5 : ℕ))
            ((d5Fail_b29 (oddLift5 2 u 3) : ℝ) ^ (5 : ℕ))
            ((d5Fail_b29 (oddLift5 2 u 4) : ℝ) ^ (5 : ℕ)) =
          (d5Fail_b29 (((2 * u - 1) / 5) % 5) : ℝ) *
          (d5Fail_b29 (((2 * u - 1) / 5) % 5 + 5) : ℝ) *
          (d5Fail_b29 (((2 * u - 1) / 5) % 5 + 10) : ℝ) *
          (d5Fail_b29 (((2 * u - 1) / 5) % 5 + 15) : ℝ) *
          (d5Fail_b29 (((2 * u - 1) / 5) % 5 + 20) : ℝ) := by
        rw [geomMean5_pow5_b29 (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
          (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
        unfold oddLift5; norm_num
      rw [hgm_eq]
      have hterm2 := mul_le_mul_of_nonneg_right h52_60_hi (by positivity :
        0 ≤ (d5Fail_b29 (((2 * u - 1) / 5) % 5) : ℝ) *
          (d5Fail_b29 (((2 * u - 1) / 5) % 5 + 5) : ℝ) *
          (d5Fail_b29 (((2 * u - 1) / 5) % 5 + 10) : ℝ) *
          (d5Fail_b29 (((2 * u - 1) / 5) % 5 + 15) : ℝ) *
          (d5Fail_b29 (((2 * u - 1) / 5) % 5 + 20) : ℝ))
      linarith
    · have hstep := hchk.2
      simp only [beq_iff_eq, bne_iff_ne, hact, ↓reduceIte, add_zero] at hstep
      have hnat_R : ((100 * (6598 * d5Fail_b29 (2 * u % 25) ^ 5) : ℕ) : ℝ) ≤
          ((98 * 10000 * d5Fail_b29 u ^ 5 : ℕ) : ℝ) := Nat.cast_le.2 hstep
      push_cast at hnat_R
      simp only [hact, ↓reduceIte, add_zero]
      linarith
  exact ⟨hh5_45, hh5_60, ⟨yPass, hyPass_pos, hyPass_cert⟩, ⟨vFail, hvFail_pos, hvFail_sup⟩,
    bellmanOp5_impossibility_of_supereig_b29 (by norm_num) hvFail_pos hvFail_sup⟩

/-! ============================================================================================
    §6. Pure-`ℕ` `TriNodeB29` Machinery & Generic Cubed `geomMean3` / Pythagorean Step Lemmas
    ============================================================================================ -/

private inductive TriNodeB29 (α : Type) where
  | l : α → TriNodeB29 α
  | n : TriNodeB29 α → TriNodeB29 α → TriNodeB29 α → TriNodeB29 α

private def triStepB29 {α : Type} (t : TriNodeB29 α) (d : ℕ) : TriNodeB29 α :=
  match t with
  | .l _ => t
  | .n a b c => if d = 0 then a else if d = 1 then b else c

private def triValB29 {α : Type} (defVal : α) : TriNodeB29 α → α
  | .l x => x
  | .n _ _ _ => defVal

private def lookup4B29 (t : TriNodeB29 ℕ) (u : ℕ) : ℕ :=
  let t1 := triStepB29 t (u % 3); let u1 := u / 3
  let t2 := triStepB29 t1 (u1 % 3); let u2 := u1 / 3
  let t3 := triStepB29 t2 (u2 % 3); let u3 := u2 / 3
  triValB29 1 (triStepB29 t3 (u3 % 3))

private def lookup5B29 (t : TriNodeB29 ℕ) (u : ℕ) : ℕ :=
  let t1 := triStepB29 t (u % 3); let u1 := u / 3
  let t2 := triStepB29 t1 (u1 % 3); let u2 := u1 / 3
  let t3 := triStepB29 t2 (u2 % 3); let u3 := u2 / 3
  let t4 := triStepB29 t3 (u3 % 3); let u4 := u3 / 3
  triValB29 1 (triStepB29 t4 (u4 % 3))

private def lookup7B29 (t : TriNodeB29 ℕ) (u : ℕ) : ℕ :=
  let t1 := triStepB29 t (u % 3); let u1 := u / 3
  let t2 := triStepB29 t1 (u1 % 3); let u2 := u1 / 3
  let t3 := triStepB29 t2 (u2 % 3); let u3 := u2 / 3
  let t4 := triStepB29 t3 (u3 % 3); let u4 := u3 / 3
  let t5 := triStepB29 t4 (u4 % 3); let u5 := u4 / 3
  let t6 := triStepB29 t5 (u5 % 3); let u6 := u5 / 3
  triValB29 1 (triStepB29 t6 (u6 % 3))

private def lookup7PairB29 (t : TriNodeB29 (ℕ × ℕ)) (u : ℕ) : ℕ × ℕ :=
  let t1 := triStepB29 t (u % 3); let u1 := u / 3
  let t2 := triStepB29 t1 (u1 % 3); let u2 := u1 / 3
  let t3 := triStepB29 t2 (u2 % 3); let u3 := u2 / 3
  let t4 := triStepB29 t3 (u3 % 3); let u4 := u3 / 3
  let t5 := triStepB29 t4 (u4 % 3); let u5 := u4 / 3
  let t6 := triStepB29 t5 (u5 % 3); let u6 := u5 / 3
  triValB29 (1, 0) (triStepB29 t6 (u6 % 3))

private def all3B29 (P : ℕ → Bool) (base : ℕ) : Bool :=
  P base && P (base + 1) && P (base + 2)

private def all9B29 (P : ℕ → Bool) (base : ℕ) : Bool :=
  all3B29 P base && all3B29 P (base + 3) && all3B29 P (base + 6)

private def all27B29 (P : ℕ → Bool) (base : ℕ) : Bool :=
  all9B29 P base && all9B29 P (base + 9) && all9B29 P (base + 18)

private def all81B29 (P : ℕ → Bool) (base : ℕ) : Bool :=
  all27B29 P base && all27B29 P (base + 27) && all27B29 P (base + 54)

private def all243B29 (P : ℕ → Bool) (base : ℕ) : Bool :=
  all81B29 P base && all81B29 P (base + 81) && all81B29 P (base + 162)

private def all729B29 (P : ℕ → Bool) (base : ℕ) : Bool :=
  all243B29 P base && all243B29 P (base + 243) && all243B29 P (base + 486)

private def all2187B29 (P : ℕ → Bool) : Bool :=
  all729B29 P 0 && all729B29 P 729 && all729B29 P 1458

private lemma all3B29_spec {P : ℕ → Bool} {base u : ℕ}
    (h : all3B29 P base = true) (hlo : base ≤ u) (hhi : u < base + 3) : P u = true := by
  unfold all3B29 at h
  simp only [Bool.and_eq_true] at h
  have hcases : u = base ∨ u = base + 1 ∨ u = base + 2 := by omega
  rcases hcases with rfl | rfl | rfl
  · exact h.1.1
  · exact h.1.2
  · exact h.2

private lemma all9B29_spec {P : ℕ → Bool} {base u : ℕ}
    (h : all9B29 P base = true) (hlo : base ≤ u) (hhi : u < base + 9) : P u = true := by
  unfold all9B29 at h; simp only [Bool.and_eq_true] at h
  by_cases h1 : u < base + 3
  · exact all3B29_spec h.1.1 hlo h1
  · by_cases h2 : u < base + 6
    · exact all3B29_spec h.1.2 (by omega) h2
    · exact all3B29_spec h.2 (by omega) (by omega)

private lemma all27B29_spec {P : ℕ → Bool} {base u : ℕ}
    (h : all27B29 P base = true) (hlo : base ≤ u) (hhi : u < base + 27) : P u = true := by
  unfold all27B29 at h; simp only [Bool.and_eq_true] at h
  by_cases h1 : u < base + 9
  · exact all9B29_spec h.1.1 hlo h1
  · by_cases h2 : u < base + 18
    · exact all9B29_spec h.1.2 (by omega) h2
    · exact all9B29_spec h.2 (by omega) (by omega)

private lemma all81B29_spec {P : ℕ → Bool} {base u : ℕ}
    (h : all81B29 P base = true) (hlo : base ≤ u) (hhi : u < base + 81) : P u = true := by
  unfold all81B29 at h; simp only [Bool.and_eq_true] at h
  by_cases h1 : u < base + 27
  · exact all27B29_spec h.1.1 hlo h1
  · by_cases h2 : u < base + 54
    · exact all27B29_spec h.1.2 (by omega) h2
    · exact all27B29_spec h.2 (by omega) (by omega)

private lemma all243B29_spec {P : ℕ → Bool} {base u : ℕ}
    (h : all243B29 P base = true) (hlo : base ≤ u) (hhi : u < base + 243) : P u = true := by
  unfold all243B29 at h; simp only [Bool.and_eq_true] at h
  by_cases h1 : u < base + 81
  · exact all81B29_spec h.1.1 hlo h1
  · by_cases h2 : u < base + 162
    · exact all81B29_spec h.1.2 (by omega) h2
    · exact all81B29_spec h.2 (by omega) (by omega)

private lemma all729B29_spec {P : ℕ → Bool} {base u : ℕ}
    (h : all729B29 P base = true) (hlo : base ≤ u) (hhi : u < base + 729) : P u = true := by
  unfold all729B29 at h; simp only [Bool.and_eq_true] at h
  by_cases h1 : u < base + 243
  · exact all243B29_spec h.1.1 hlo h1
  · by_cases h2 : u < base + 486
    · exact all243B29_spec h.1.2 (by omega) h2
    · exact all243B29_spec h.2 (by omega) (by omega)

private lemma all2187B29_spec {P : ℕ → Bool} {u : ℕ}
    (h : all2187B29 P = true) (hu : u < 2187) : P u = true := by
  unfold all2187B29 at h; simp only [Bool.and_eq_true] at h
  by_cases h1 : u < 729
  · exact all729B29_spec h.1.1 (Nat.zero_le u) h1
  · by_cases h2 : u < 1458
    · exact all729B29_spec h.1.2 (by omega) (by omega)
    · exact all729B29_spec h.2 (by omega) (by omega)

private lemma geomMean3_cube_b29 {a0 a1 a2 : ℝ} (h0 : 0 ≤ a0) (h1 : 0 ≤ a1) (h2 : 0 ≤ a2) :
    geomMean3 (a0 ^ (3 : ℕ)) (a1 ^ (3 : ℕ)) (a2 ^ (3 : ℕ)) = a0 * a1 * a2 := by
  unfold geomMean3
  have hprod : a0 ^ (3 : ℕ) * a1 ^ (3 : ℕ) * a2 ^ (3 : ℕ) = (a0 * a1 * a2) ^ (3 : ℕ) := by ring
  rw [hprod, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  norm_num

/-- Generic polymorphic real-cast step lemma for cubed `c(u) = (d u)^3` `geomMean3` certificates! -/
private lemma cubed_geomMean3_step_real_b29 {L W2 W32 Wden lamN lamD : ℕ} {γ : ℝ}
    (hWden : 0 < Wden) (hlamD : 0 < lamD)
    (hW2 : (W2 : ℝ) / (Wden : ℝ) ≤ (2 : ℝ) ^ (-γ))
    (hW32 : (W32 : ℝ) / (Wden : ℝ) ≤ ((3 : ℝ) / 2) ^ γ)
    {d : ℕ → ℕ} {u : ℕ}
    (hnat : lamN * Wden * (d u) ^ 3 ≤
      lamD * (W2 * (d (dbl3 L u)) ^ 3 +
        if u % 9 = 2 ∨ u % 9 = 8 then
          W32 * d (oddLift3 L u 0) * d (oddLift3 L u 1) * d (oddLift3 L u 2)
        else 0)) :
    ((lamN : ℝ) / (lamD : ℝ)) * ((d u : ℝ) ^ (3 : ℕ)) ≤
      bellmanOp L γ geomMean3 (fun v => (d v : ℝ) ^ (3 : ℕ)) u := by
  have hWdenR : (0 : ℝ) < (Wden : ℝ) := Nat.cast_pos.2 hWden
  have hlamDR : (0 : ℝ) < (lamD : ℝ) := Nat.cast_pos.2 hlamD
  have hR : ((lamN * Wden * (d u) ^ 3 : ℕ) : ℝ) ≤
      ((lamD * (W2 * (d (dbl3 L u)) ^ 3 +
        if u % 9 = 2 ∨ u % 9 = 8 then
          W32 * d (oddLift3 L u 0) * d (oddLift3 L u 1) * d (oddLift3 L u 2)
        else 0) : ℕ) : ℝ) := Nat.cast_le.2 hnat
  unfold bellmanOp
  have hd_nn : 0 ≤ (d (dbl3 L u) : ℝ) ^ (3 : ℕ) := by positivity
  have ht1 := mul_le_mul_of_nonneg_right hW2 hd_nn
  by_cases hact : u % 9 = 2 ∨ u % 9 = 8
  · simp only [hact, ↓reduceIte] at hR ⊢
    rw [geomMean3_cube_b29 (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    have ht2 := mul_le_mul_of_nonneg_right hW32
      (by positivity : 0 ≤ (d (oddLift3 L u 0) : ℝ) * (d (oddLift3 L u 1) : ℝ) * (d (oddLift3 L u 2) : ℝ))
    push_cast at hR
    have hdiv : ((lamN : ℝ) / (lamD : ℝ)) * ((d u : ℝ) ^ (3 : ℕ)) ≤
        ((W2 : ℝ) / (Wden : ℝ)) * ((d (dbl3 L u) : ℝ) ^ (3 : ℕ)) +
        ((W32 : ℝ) / (Wden : ℝ)) *
          ((d (oddLift3 L u 0) : ℝ) * (d (oddLift3 L u 1) : ℝ) * (d (oddLift3 L u 2) : ℝ)) := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div,
        div_le_div_iff₀ hlamDR hWdenR]
      linarith
    linarith
  · simp only [hact, ↓reduceIte, add_zero] at hR ⊢
    push_cast at hR
    have hdiv : ((lamN : ℝ) / (lamD : ℝ)) * ((d u : ℝ) ^ (3 : ℕ)) ≤
        ((W2 : ℝ) / (Wden : ℝ)) * ((d (dbl3 L u) : ℝ) ^ (3 : ℕ)) := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ hlamDR hWdenR]
      linarith
    linarith

/-- Generic polymorphic real-cast step lemma for `[LP3B]` Pythagorean `s = 1/2` certificates! -/
private lemma pythag_cert_step_real_b29 {Q W2N W32N Wden ρN ρD c1 p1 c2 p2 cv : ℕ}
    (hQ : 0 < Q) (hWden : 0 < Wden) (hρD : 0 < ρD)
    (hp1 : p1 < Q) (_hp2 : p2 < Q)
    (hnat : 3 * c1 * (Q * Q - p1 * p1) ^ 3 * W2N * (Q * Q + p2 * p2) ^ 3 * ρD +
        c2 * (2 * p2 * Q) ^ 3 * W32N * (Q * Q + p1 * p1) ^ 3 * ρD ≤
      3 * ρN * Wden * cv * (Q * Q + p1 * p1) ^ 3 * (Q * Q + p2 * p2) ^ 3) :
    let d1 : ℝ := (Q : ℝ) ^ 2 + (p1 : ℝ) ^ 2
    let d2 : ℝ := (Q : ℝ) ^ 2 + (p2 : ℝ) ^ 2
    let t1 : ℝ := ((Q : ℝ) ^ 2 - (p1 : ℝ) ^ 2) / d1
    let r2 : ℝ := (2 * (p2 : ℝ) * (Q : ℝ)) / d2
    (c1 : ℝ) * t1 ^ (3 : ℕ) * ((W2N : ℝ) / (Wden : ℝ)) +
      (1 / 3 : ℝ) * (c2 : ℝ) * r2 ^ (3 : ℕ) * ((W32N : ℝ) / (Wden : ℝ)) ≤
      ((ρN : ℝ) / (ρD : ℝ)) * (cv : ℝ) := by
  dsimp only
  have hQpos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.2 hQ
  have hd1_pos : (0 : ℝ) < (Q : ℝ) ^ 2 + (p1 : ℝ) ^ 2 := by positivity
  have hd2_pos : (0 : ℝ) < (Q : ℝ) ^ 2 + (p2 : ℝ) ^ 2 := by positivity
  have hWdenR : (0 : ℝ) < (Wden : ℝ) := Nat.cast_pos.2 hWden
  have hρDR : (0 : ℝ) < (ρD : ℝ) := Nat.cast_pos.2 hρD
  have hp1_sq : p1 * p1 ≤ Q * Q := Nat.mul_le_mul (Nat.le_of_lt hp1) (Nat.le_of_lt hp1)
  have hR : ((3 * c1 * (Q * Q - p1 * p1) ^ 3 * W2N * (Q * Q + p2 * p2) ^ 3 * ρD +
      c2 * (2 * p2 * Q) ^ 3 * W32N * (Q * Q + p1 * p1) ^ 3 * ρD : ℕ) : ℝ) ≤
    ((3 * ρN * Wden * cv * (Q * Q + p1 * p1) ^ 3 * (Q * Q + p2 * p2) ^ 3 : ℕ) : ℝ) :=
    Nat.cast_le.2 hnat
  push_cast [hp1_sq] at hR
  have hden_pos : (0 : ℝ) <
      3 * ((Q : ℝ) ^ 2 + (p1 : ℝ) ^ 2) ^ (3 : ℕ) * ((Q : ℝ) ^ 2 + (p2 : ℝ) ^ 2) ^ (3 : ℕ) *
        (Wden : ℝ) * (ρD : ℝ) := by positivity
  have hgoal_mul :
      ((c1 : ℝ) * (((Q : ℝ) ^ 2 - (p1 : ℝ) ^ 2) / ((Q : ℝ) ^ 2 + (p1 : ℝ) ^ 2)) ^ (3 : ℕ) *
          ((W2N : ℝ) / (Wden : ℝ)) +
        (1 / 3 : ℝ) * (c2 : ℝ) * ((2 * (p2 : ℝ) * (Q : ℝ)) / ((Q : ℝ) ^ 2 + (p2 : ℝ) ^ 2)) ^ (3 : ℕ) *
          ((W32N : ℝ) / (Wden : ℝ))) *
        (3 * ((Q : ℝ) ^ 2 + (p1 : ℝ) ^ 2) ^ (3 : ℕ) * ((Q : ℝ) ^ 2 + (p2 : ℝ) ^ 2) ^ (3 : ℕ) *
          (Wden : ℝ) * (ρD : ℝ)) ≤
      (((ρN : ℝ) / (ρD : ℝ)) * (cv : ℝ)) *
        (3 * ((Q : ℝ) ^ 2 + (p1 : ℝ) ^ 2) ^ (3 : ℕ) * ((Q : ℝ) ^ 2 + (p2 : ℝ) ^ 2) ^ (3 : ℕ) *
          (Wden : ℝ) * (ρD : ℝ)) := by
    have hlhs :
        ((c1 : ℝ) * (((Q : ℝ) ^ 2 - (p1 : ℝ) ^ 2) / ((Q : ℝ) ^ 2 + (p1 : ℝ) ^ 2)) ^ (3 : ℕ) *
            ((W2N : ℝ) / (Wden : ℝ)) +
          (1 / 3 : ℝ) * (c2 : ℝ) * ((2 * (p2 : ℝ) * (Q : ℝ)) / ((Q : ℝ) ^ 2 + (p2 : ℝ) ^ 2)) ^ (3 : ℕ) *
            ((W32N : ℝ) / (Wden : ℝ))) *
          (3 * ((Q : ℝ) ^ 2 + (p1 : ℝ) ^ 2) ^ (3 : ℕ) * ((Q : ℝ) ^ 2 + (p2 : ℝ) ^ 2) ^ (3 : ℕ) *
            (Wden : ℝ) * (ρD : ℝ)) =
        3 * (c1 : ℝ) * ((Q : ℝ) * (Q : ℝ) - (p1 : ℝ) * (p1 : ℝ)) ^ (3 : ℕ) * (W2N : ℝ) *
          ((Q : ℝ) * (Q : ℝ) + (p2 : ℝ) * (p2 : ℝ)) ^ (3 : ℕ) * (ρD : ℝ) +
        (c2 : ℝ) * (2 * (p2 : ℝ) * (Q : ℝ)) ^ (3 : ℕ) * (W32N : ℝ) *
          ((Q : ℝ) * (Q : ℝ) + (p1 : ℝ) * (p1 : ℝ)) ^ (3 : ℕ) * (ρD : ℝ) := by
      field_simp [ne_of_gt hd1_pos, ne_of_gt hd2_pos, ne_of_gt hWdenR]
    have hrhs :
        (((ρN : ℝ) / (ρD : ℝ)) * (cv : ℝ)) *
          (3 * ((Q : ℝ) ^ 2 + (p1 : ℝ) ^ 2) ^ (3 : ℕ) * ((Q : ℝ) ^ 2 + (p2 : ℝ) ^ 2) ^ (3 : ℕ) *
            (Wden : ℝ) * (ρD : ℝ)) =
        3 * (ρN : ℝ) * (Wden : ℝ) * (cv : ℝ) *
          ((Q : ℝ) * (Q : ℝ) + (p1 : ℝ) * (p1 : ℝ)) ^ (3 : ℕ) *
          ((Q : ℝ) * (Q : ℝ) + (p2 : ℝ) * (p2 : ℝ)) ^ (3 : ℕ) := by
      field_simp [ne_of_gt hρDR]
    rw [hlhs, hrhs]
    exact hR
  exact le_of_mul_le_mul_right hgoal_mul hden_pos

private lemma pythag_rpow_three_halves_b29 {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (2 : ℕ)) ^ ((1 : ℝ) + 1 / 2) = x ^ (3 : ℕ) := by
  rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx,
    show ((2 : ℕ) : ℝ) * (1 + 1 / 2) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

/-! ============================================================================================
    §7. Embedded Pure-`ℕ` `TriNodeB29` Certificate Tables (`L = 4` `0.850`, `L = 5` `0.900`,
    `L = 7` `0.930` World Record, & `L = 7` `[LP3B]` `0.915` `s = 1/2` Pythagorean)
    ============================================================================================ -/

-- d4_850 (81 leaves)
private def cert4_850 : TriNodeB29 ℕ :=
  .n
    (.n
      (.n (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)))
      (.n (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)))
      (.n (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1))))
    (.n
      (.n (.n (.l 9099) (.l 10106) (.l 8143)) (.n (.l 11634) (.l 10384) (.l 9526)) (.n (.l 8637) (.l 8067) (.l 8074)))
      (.n (.n (.l 8297) (.l 7747) (.l 7006)) (.n (.l 11927) (.l 12326) (.l 8843)) (.n (.l 10466) (.l 9432) (.l 11898)))
      (.n (.n (.l 6797) (.l 5477) (.l 6120)) (.n (.l 6407) (.l 7825) (.l 6984)) (.n (.l 5809) (.l 5426) (.l 5430))))
    (.n
      (.n (.n (.l 11095) (.l 9929) (.l 12323)) (.n (.l 9836) (.l 10531) (.l 9844)) (.n (.l 14186) (.l 11616) (.l 12661)))
      (.n (.n (.l 9542) (.l 7812) (.l 8516)) (.n (.l 8288) (.l 7463) (.l 6678)) (.n (.l 6616) (.l 7083) (.l 6621)))
      (.n (.n (.l 10117) (.l 8542) (.l 9446)) (.n (.l 11501) (.l 12762) (.l 14508)) (.n (.l 14543) (.l 10783) (.l 15030))))

-- d5_900 (243 leaves)
private def cert5_900 : TriNodeB29 ℕ :=
  .n
    (.n
      (.n
        (.n (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)))
        (.n (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)))
        (.n (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1))))
      (.n
        (.n (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)))
        (.n (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)))
        (.n (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1))))
      (.n
        (.n (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)))
        (.n (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)))
        (.n (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)))))
    (.n
      (.n
        (.n (.n (.l 90749) (.l 95845) (.l 80492)) (.n (.l 97370) (.l 91980) (.l 110632)) (.n (.l 77920) (.l 81420) (.l 76457)))
        (.n (.n (.l 115951) (.l 130200) (.l 105970)) (.n (.l 90482) (.l 114056) (.l 102180)) (.n (.l 90694) (.l 92549) (.l 97628)))
        (.n (.n (.l 93204) (.l 77555) (.l 82109)) (.n (.l 77550) (.l 75969) (.l 81870)) (.n (.l 73041) (.l 82733) (.l 78810))))
      (.n
        (.n (.n (.l 89742) (.l 73937) (.l 80040)) (.n (.l 74767) (.l 72489) (.l 79781)) (.n (.l 65799) (.l 63865) (.l 71641)))
        (.n (.n (.l 105403) (.l 116939) (.l 134550)) (.n (.l 99065) (.l 139440) (.l 134265)) (.n (.l 92953) (.l 78255) (.l 88344)))
        (.n (.n (.l 91366) (.l 115447) (.l 102738)) (.n (.l 89828) (.l 90416) (.l 96243)) (.n (.l 133238) (.l 107801) (.l 116015))))
      (.n
        (.n (.n (.l 64236) (.l 60680) (.l 72985)) (.n (.l 53714) (.l 50439) (.l 51405)) (.n (.l 59868) (.l 63230) (.l 53101)))
        (.n (.n (.l 59831) (.l 61055) (.l 64406)) (.n (.l 69909) (.l 76494) (.l 85894)) (.n (.l 59692) (.l 75244) (.l 67409)))
        (.n (.n (.l 51164) (.l 54168) (.l 61487)) (.n (.l 54010) (.l 51160) (.l 50118)) (.n (.l 48186) (.l 54579) (.l 51992)))))
    (.n
      (.n
        (.n (.n (.l 111729) (.l 99100) (.l 118003)) (.n (.l 100243) (.l 95934) (.l 94133)) (.n (.l 119880) (.l 136209) (.l 113245)))
        (.n (.n (.l 93532) (.l 95479) (.l 100797)) (.n (.l 114751) (.l 101091) (.l 95485)) (.n (.l 101859) (.l 89927) (.l 97030)))
        (.n (.n (.l 142757) (.l 130468) (.l 160300)) (.n (.l 113945) (.l 111661) (.l 120198)) (.n (.l 111400) (.l 125803) (.l 140424))))
      (.n
        (.n (.n (.l 94178) (.l 86071) (.l 105751)) (.n (.l 73664) (.l 79296) (.l 75170)) (.n (.l 92639) (.l 73491) (.l 82993)))
        (.n (.n (.l 79086) (.l 89858) (.l 74709)) (.n (.l 77847) (.l 73709) (.l 65377)) (.n (.l 66131) (.l 63289) (.l 62100)))
        (.n (.n (.l 62988) (.l 66497) (.l 61704)) (.n (.l 62992) (.l 75702) (.l 66691)) (.n (.l 67197) (.l 59326) (.l 64011))))
      (.n
        (.n (.n (.l 110489) (.l 98544) (.l 91030)) (.n (.l 78630) (.l 81010) (.l 88204)) (.n (.l 92053) (.l 98225) (.l 89247)))
        (.n (.n (.l 111319) (.l 110595) (.l 118493)) (.n (.l 112489) (.l 126490) (.l 142136)) (.n (.l 132723) (.l 164041) (.l 142836)))
        (.n (.n (.l 129771) (.l 165656) (.l 143973)) (.n (.l 96347) (.l 114443) (.l 108768)) (.n (.l 121967) (.l 165305) (.l 171676)))))

-- d7_930 (2187 leaves, split into 9 depth-5 subtrees)
private def cert7_930_00 : TriNodeB29 ℕ :=
  .n
    (.n
      (.n
        (.n (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)))
        (.n (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)))
        (.n (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1))))
      (.n
        (.n (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)))
        (.n (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)))
        (.n (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1))))
      (.n
        (.n (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)))
        (.n (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)))
        (.n (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)))))
    (.n
      (.n
        (.n (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)))
        (.n (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)))
        (.n (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1))))
      (.n
        (.n (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)))
        (.n (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)))
        (.n (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1))))
      (.n
        (.n (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)))
        (.n (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)))
        (.n (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)))))
    (.n
      (.n
        (.n (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)))
        (.n (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)))
        (.n (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1))))
      (.n
        (.n (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)))
        (.n (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)))
        (.n (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1))))
      (.n
        (.n (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)))
        (.n (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)))
        (.n (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)))))

private def cert7_930_01 : TriNodeB29 ℕ :=
  .n
    (.n
      (.n
        (.n (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)))
        (.n (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)))
        (.n (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1))))
      (.n
        (.n (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)))
        (.n (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)))
        (.n (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1))))
      (.n
        (.n (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)))
        (.n (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)))
        (.n (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)))))
    (.n
      (.n
        (.n (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)))
        (.n (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)))
        (.n (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1))))
      (.n
        (.n (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)))
        (.n (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)))
        (.n (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1))))
      (.n
        (.n (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)))
        (.n (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)))
        (.n (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)))))
    (.n
      (.n
        (.n (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)))
        (.n (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)))
        (.n (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1))))
      (.n
        (.n (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)))
        (.n (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)))
        (.n (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1))))
      (.n
        (.n (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)))
        (.n (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)))
        (.n (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)))))

private def cert7_930_02 : TriNodeB29 ℕ :=
  .n
    (.n
      (.n
        (.n (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)))
        (.n (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)))
        (.n (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1))))
      (.n
        (.n (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)))
        (.n (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)))
        (.n (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1))))
      (.n
        (.n (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)))
        (.n (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)))
        (.n (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)))))
    (.n
      (.n
        (.n (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)))
        (.n (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)))
        (.n (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1))))
      (.n
        (.n (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)))
        (.n (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)))
        (.n (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1))))
      (.n
        (.n (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)))
        (.n (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)))
        (.n (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)))))
    (.n
      (.n
        (.n (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)))
        (.n (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)))
        (.n (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1))))
      (.n
        (.n (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)))
        (.n (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)))
        (.n (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1))))
      (.n
        (.n (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)))
        (.n (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)))
        (.n (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)) (.n (.l 1) (.l 1) (.l 1)))))

private def cert7_930_10 : TriNodeB29 ℕ :=
  .n
    (.n
      (.n
        (.n (.n (.l 87670) (.l 93998) (.l 86996)) (.n (.l 98881) (.l 90116) (.l 86567)) (.n (.l 93191) (.l 79619) (.l 84847)))
        (.n (.n (.l 86814) (.l 88678) (.l 83890)) (.n (.l 114908) (.l 93826) (.l 101458)) (.n (.l 82917) (.l 101530) (.l 91982)))
        (.n (.n (.l 72412) (.l 71428) (.l 76699)) (.n (.l 77241) (.l 75495) (.l 78685)) (.n (.l 80771) (.l 86565) (.l 81268))))
      (.n
        (.n (.n (.l 84149) (.l 83217) (.l 87182)) (.n (.l 102430) (.l 116405) (.l 97408)) (.n (.l 98927) (.l 88824) (.l 102537)))
        (.n (.n (.l 89860) (.l 89329) (.l 92430)) (.n (.l 85281) (.l 100689) (.l 89694)) (.n (.l 81765) (.l 88874) (.l 89440)))
        (.n (.n (.l 108178) (.l 120485) (.l 97025)) (.n (.l 111867) (.l 137247) (.l 120264)) (.n (.l 98586) (.l 95558) (.l 101619))))
      (.n
        (.n (.n (.l 70155) (.l 71720) (.l 70783)) (.n (.l 78396) (.l 77138) (.l 85278)) (.n (.l 72134) (.l 74730) (.l 79521)))
        (.n (.n (.l 83585) (.l 70387) (.l 77917)) (.n (.l 86735) (.l 80131) (.l 95248)) (.n (.l 71680) (.l 71302) (.l 75594)))
        (.n (.n (.l 71217) (.l 73273) (.l 73736)) (.n (.l 68491) (.l 74120) (.l 71781)) (.n (.l 84336) (.l 72497) (.l 74186)))))
    (.n
      (.n
        (.n (.n (.l 98442) (.l 99919) (.l 103946)) (.n (.l 123999) (.l 103042) (.l 116722)) (.n (.l 142218) (.l 123973) (.l 118185)))
        (.n (.n (.l 146930) (.l 164909) (.l 134155)) (.n (.l 144945) (.l 129497) (.l 114869)) (.n (.l 124038) (.l 115205) (.l 118146)))
        (.n (.n (.l 102285) (.l 100381) (.l 109796)) (.n (.l 106629) (.l 101423) (.l 94553)) (.n (.l 121661) (.l 99453) (.l 106189))))
      (.n
        (.n (.n (.l 92035) (.l 82693) (.l 87143)) (.n (.l 82668) (.l 84692) (.l 88403)) (.n (.l 84141) (.l 99813) (.l 88735)))
        (.n (.n (.l 106675) (.l 104205) (.l 99955)) (.n (.l 110219) (.l 120412) (.l 97545)) (.n (.l 112981) (.l 139925) (.l 123828)))
        (.n (.n (.l 89027) (.l 85735) (.l 95335)) (.n (.l 106122) (.l 118952) (.l 102019)) (.n (.l 102728) (.l 99792) (.l 105707))))
      (.n
        (.n (.n (.l 84387) (.l 79067) (.l 83475)) (.n (.l 93794) (.l 89581) (.l 84968)) (.n (.l 90709) (.l 89097) (.l 101222)))
        (.n (.n (.l 86801) (.l 89824) (.l 83226)) (.n (.l 90810) (.l 88799) (.l 89392)) (.n (.l 93024) (.l 89168) (.l 105020)))
        (.n (.n (.l 84162) (.l 101696) (.l 93414)) (.n (.l 90763) (.l 83937) (.l 85928)) (.n (.l 97904) (.l 106110) (.l 116854)))))
    (.n
      (.n
        (.n (.n (.l 79691) (.l 81641) (.l 85903)) (.n (.l 99652) (.l 113463) (.l 91619)) (.n (.l 91809) (.l 81842) (.l 102270)))
        (.n (.n (.l 77196) (.l 73359) (.l 71436)) (.n (.l 75303) (.l 71947) (.l 69250)) (.n (.l 75694) (.l 75188) (.l 84595)))
        (.n (.n (.l 82100) (.l 96799) (.l 84937)) (.n (.l 69688) (.l 72920) (.l 69338)) (.n (.l 81746) (.l 87410) (.l 73499))))
      (.n
        (.n (.n (.l 75308) (.l 76968) (.l 76694)) (.n (.l 70677) (.l 74219) (.l 74502)) (.n (.l 83071) (.l 71480) (.l 75337)))
        (.n (.n (.l 73686) (.l 75342) (.l 82333)) (.n (.l 71127) (.l 74118) (.l 76622)) (.n (.l 70415) (.l 70822) (.l 67955)))
        (.n (.n (.l 87648) (.l 79478) (.l 94971)) (.n (.l 74168) (.l 73156) (.l 76111)) (.n (.l 69795) (.l 78751) (.l 83312))))
      (.n
        (.n (.n (.l 67583) (.l 70071) (.l 64860)) (.n (.l 72546) (.l 69135) (.l 75034)) (.n (.l 67445) (.l 75256) (.l 72088)))
        (.n (.n (.l 95597) (.l 86694) (.l 80721)) (.n (.l 77300) (.l 74418) (.l 78757)) (.n (.l 83618) (.l 73036) (.l 79621)))
        (.n (.n (.l 83414) (.l 71833) (.l 76473)) (.n (.l 82032) (.l 85975) (.l 72642)) (.n (.l 68620) (.l 77894) (.l 72881)))))

private def cert7_930_11 : TriNodeB29 ℕ :=
  .n
    (.n
      (.n
        (.n (.n (.l 76963) (.l 95599) (.l 86294)) (.n (.l 82530) (.l 77910) (.l 79734)) (.n (.l 90088) (.l 98093) (.l 110823)))
        (.n (.n (.l 72087) (.l 83154) (.l 68664)) (.n (.l 68066) (.l 73266) (.l 69717)) (.n (.l 65443) (.l 72519) (.l 69840)))
        (.n (.n (.l 83083) (.l 69579) (.l 78459)) (.n (.l 86199) (.l 80262) (.l 95689)) (.n (.l 67692) (.l 67777) (.l 72355))))
      (.n
        (.n (.n (.l 78146) (.l 76925) (.l 82627)) (.n (.l 71139) (.l 68983) (.l 73354)) (.n (.l 70377) (.l 69011) (.l 62328)))
        (.n (.n (.l 68531) (.l 72033) (.l 69565)) (.n (.l 64658) (.l 67463) (.l 66259)) (.n (.l 80616) (.l 69663) (.l 79692)))
        (.n (.n (.l 75958) (.l 82740) (.l 68833)) (.n (.l 94087) (.l 83710) (.l 76532)) (.n (.l 73672) (.l 75727) (.l 69479))))
      (.n
        (.n (.n (.l 68130) (.l 63892) (.l 61737)) (.n (.l 59801) (.l 64984) (.l 61404)) (.n (.l 62647) (.l 66022) (.l 63761)))
        (.n (.n (.l 60478) (.l 60939) (.l 57099)) (.n (.l 59364) (.l 60480) (.l 60874)) (.n (.l 69855) (.l 61861) (.l 59523)))
        (.n (.n (.l 73735) (.l 66531) (.l 64766)) (.n (.l 73320) (.l 78914) (.l 68135)) (.n (.l 62394) (.l 73879) (.l 65508)))))
    (.n
      (.n
        (.n (.n (.l 98205) (.l 104609) (.l 101520)) (.n (.l 101292) (.l 93960) (.l 106026)) (.n (.l 98924) (.l 105008) (.l 119086)))
        (.n (.n (.l 105175) (.l 116827) (.l 123399)) (.n (.l 125355) (.l 121013) (.l 143641)) (.n (.l 105482) (.l 98575) (.l 100565)))
        (.n (.n (.l 130337) (.l 114532) (.l 145613)) (.n (.l 116061) (.l 119285) (.l 126018)) (.n (.l 136187) (.l 148038) (.l 170501))))
      (.n
        (.n (.n (.l 82804) (.l 93605) (.l 86306)) (.n (.l 116073) (.l 95531) (.l 102247)) (.n (.l 95908) (.l 104746) (.l 96505)))
        (.n (.n (.l 171828) (.l 133962) (.l 148830)) (.n (.l 126081) (.l 177844) (.l 171203)) (.n (.l 100105) (.l 113108) (.l 119268)))
        (.n (.n (.l 122276) (.l 114545) (.l 115708)) (.n (.l 171381) (.l 137070) (.l 147312)) (.n (.l 130716) (.l 115736) (.l 147312))))
      (.n
        (.n (.n (.l 99773) (.l 88207) (.l 80220)) (.n (.l 80208) (.l 81382) (.l 86439)) (.n (.l 98660) (.l 113378) (.l 91852)))
        (.n (.n (.l 85113) (.l 81022) (.l 78655)) (.n (.l 73693) (.l 70083) (.l 69529)) (.n (.l 76194) (.l 74560) (.l 73013)))
        (.n (.n (.l 78799) (.l 82576) (.l 91468)) (.n (.l 87752) (.l 97851) (.l 89026)) (.n (.l 82387) (.l 88532) (.l 79495)))))
    (.n
      (.n
        (.n (.n (.l 100397) (.l 90677) (.l 85172)) (.n (.l 87896) (.l 92565) (.l 83027)) (.n (.l 89670) (.l 83690) (.l 85035)))
        (.n (.n (.l 140283) (.l 124704) (.l 115179)) (.n (.l 104566) (.l 107851) (.l 105899)) (.n (.l 98735) (.l 111319) (.l 121020)))
        (.n (.n (.l 98693) (.l 105511) (.l 102919)) (.n (.l 96895) (.l 92380) (.l 86548)) (.n (.l 100764) (.l 106328) (.l 118108))))
      (.n
        (.n (.n (.l 88295) (.l 100067) (.l 90244)) (.n (.l 82906) (.l 83555) (.l 79089)) (.n (.l 84621) (.l 91863) (.l 88770)))
        (.n (.n (.l 85939) (.l 99741) (.l 88576)) (.n (.l 80918) (.l 85864) (.l 88480)) (.n (.l 88236) (.l 89527) (.l 85229)))
        (.n (.n (.l 104798) (.l 115430) (.l 94316)) (.n (.l 93255) (.l 81557) (.l 100493)) (.n (.l 85135) (.l 90107) (.l 83264))))
      (.n
        (.n (.n (.l 115198) (.l 119103) (.l 124594)) (.n (.l 136151) (.l 147248) (.l 168560)) (.n (.l 116067) (.l 145697) (.l 130511)))
        (.n (.n (.l 102256) (.l 107086) (.l 122730)) (.n (.l 109938) (.l 103038) (.l 100833)) (.n (.l 94971) (.l 107492) (.l 103023)))
        (.n (.n (.l 103864) (.l 97643) (.l 99811)) (.n (.l 117256) (.l 124162) (.l 103090)) (.n (.l 118393) (.l 142646) (.l 124455)))))

private def cert7_930_12 : TriNodeB29 ℕ :=
  .n
    (.n
      (.n
        (.n (.n (.l 54743) (.l 54137) (.l 56717)) (.n (.l 75727) (.l 63369) (.l 66636)) (.n (.l 66705) (.l 64357) (.l 57784)))
        (.n (.n (.l 55480) (.l 65503) (.l 58350)) (.n (.l 57817) (.l 58185) (.l 53192)) (.n (.l 58459) (.l 58113) (.l 60131)))
        (.n (.n (.l 64135) (.l 62165) (.l 66108)) (.n (.l 63120) (.l 70375) (.l 78381)) (.n (.l 72775) (.l 89286) (.l 78237))))
      (.n
        (.n (.n (.l 54376) (.l 45790) (.l 50689)) (.n (.l 52129) (.l 61964) (.l 56426)) (.n (.l 49177) (.l 46631) (.l 46386)))
        (.n (.n (.l 44557) (.l 48218) (.l 46697)) (.n (.l 47163) (.l 48262) (.l 54865)) (.n (.l 46330) (.l 47668) (.l 47969)))
        (.n (.n (.l 46657) (.l 46048) (.l 45639)) (.n (.l 55478) (.l 51000) (.l 50182)) (.n (.l 46927) (.l 48615) (.l 51732))))
      (.n
        (.n (.n (.l 64327) (.l 58625) (.l 56316)) (.n (.l 51796) (.l 55197) (.l 60625)) (.n (.l 57033) (.l 61150) (.l 56595)))
        (.n (.n (.l 53941) (.l 66050) (.l 59839)) (.n (.l 54575) (.l 56477) (.l 57689)) (.n (.l 74753) (.l 61038) (.l 66003)))
        (.n (.n (.l 46468) (.l 49897) (.l 47107)) (.n (.l 51189) (.l 50249) (.l 49114)) (.n (.l 52546) (.l 56315) (.l 52869)))))
    (.n
      (.n
        (.n (.n (.l 54898) (.l 51437) (.l 54305)) (.n (.l 58277) (.l 55276) (.l 61018)) (.n (.l 65850) (.l 59011) (.l 57962)))
        (.n (.n (.l 59077) (.l 57768) (.l 58154)) (.n (.l 58008) (.l 68321) (.l 60517)) (.n (.l 56468) (.l 58435) (.l 54143)))
        (.n (.n (.l 63691) (.l 69030) (.l 76019)) (.n (.l 60770) (.l 54752) (.l 66158)) (.n (.l 59046) (.l 54605) (.l 55901))))
      (.n
        (.n (.n (.l 66542) (.l 65303) (.l 71428)) (.n (.l 65981) (.l 61511) (.l 69367)) (.n (.l 69081) (.l 79146) (.l 64699)))
        (.n (.n (.l 92520) (.l 80651) (.l 76885)) (.n (.l 67622) (.l 64041) (.l 65003)) (.n (.l 80668) (.l 67034) (.l 75933)))
        (.n (.n (.l 107282) (.l 87274) (.l 95585)) (.n (.l 74728) (.l 94294) (.l 84245)) (.n (.l 80693) (.l 74947) (.l 76860))))
      (.n
        (.n (.n (.l 53780) (.l 55096) (.l 57510)) (.n (.l 64933) (.l 57726) (.l 54738)) (.n (.l 59874) (.l 53796) (.l 56691)))
        (.n (.n (.l 73500) (.l 91028) (.l 80556)) (.n (.l 65026) (.l 69397) (.l 67791)) (.n (.l 71703) (.l 78334) (.l 63458)))
        (.n (.n (.l 55775) (.l 62020) (.l 57916)) (.n (.l 66369) (.l 69038) (.l 77384)) (.n (.l 66829) (.l 64920) (.l 68768)))))
    (.n
      (.n
        (.n (.n (.l 50220) (.l 47724) (.l 46473)) (.n (.l 46805) (.l 45050) (.l 48989)) (.n (.l 55033) (.l 49243) (.l 48914)))
        (.n (.n (.l 45336) (.l 47438) (.l 45108)) (.n (.l 56865) (.l 47814) (.l 53180)) (.n (.l 53410) (.l 62973) (.l 55256)))
        (.n (.n (.l 53112) (.l 55884) (.l 51843)) (.n (.l 59603) (.l 64829) (.l 73813)) (.n (.l 59727) (.l 53242) (.l 66532))))
      (.n
        (.n (.n (.l 57019) (.l 51704) (.l 61784)) (.n (.l 47592) (.l 49514) (.l 48250)) (.n (.l 54199) (.l 45405) (.l 51231)))
        (.n (.n (.l 54042) (.l 46501) (.l 49010)) (.n (.l 49893) (.l 48992) (.l 50071)) (.n (.l 45979) (.l 48283) (.l 48467)))
        (.n (.n (.l 49014) (.l 53561) (.l 47937)) (.n (.l 49846) (.l 46272) (.l 48218)) (.n (.l 45809) (.l 46073) (.l 44208))))
      (.n
        (.n (.n (.l 47194) (.l 44976) (.l 48814)) (.n (.l 48958) (.l 46897) (.l 43876)) (.n (.l 43966) (.l 45584) (.l 42194)))
        (.n (.n (.l 54398) (.l 47514) (.l 51797)) (.n (.l 52513) (.l 62190) (.l 56399)) (.n (.l 50287) (.l 48413) (.l 51236)))
        (.n (.n (.l 46731) (.l 49749) (.l 54265)) (.n (.l 47257) (.l 53366) (.l 55931)) (.n (.l 44641) (.l 50674) (.l 47413)))))

private def cert7_930_20 : TriNodeB29 ℕ :=
  .n
    (.n
      (.n
        (.n (.n (.l 108695) (.l 107860) (.l 116540)) (.n (.l 98713) (.l 115540) (.l 105195)) (.n (.l 122595) (.l 107327) (.l 111727)))
        (.n (.n (.l 93601) (.l 95765) (.l 97556)) (.n (.l 89777) (.l 95093) (.l 88558)) (.n (.l 107325) (.l 100142) (.l 100757)))
        (.n (.n (.l 107634) (.l 104009) (.l 109945)) (.n (.l 125879) (.l 102802) (.l 114042)) (.n (.l 142465) (.l 125790) (.l 116327))))
      (.n
        (.n (.n (.l 99348) (.l 107536) (.l 118091)) (.n (.l 103631) (.l 96603) (.l 87267)) (.n (.l 88402) (.l 88870) (.l 93723)))
        (.n (.n (.l 86980) (.l 87758) (.l 88920)) (.n (.l 92651) (.l 89434) (.l 98592)) (.n (.l 97197) (.l 105730) (.l 95637)))
        (.n (.n (.l 91895) (.l 84917) (.l 88995)) (.n (.l 88297) (.l 91419) (.l 90845)) (.n (.l 89883) (.l 104562) (.l 91978))))
      (.n
        (.n (.n (.l 104330) (.l 108091) (.l 103174)) (.n (.l 110126) (.l 122652) (.l 127128)) (.n (.l 126995) (.l 120769) (.l 144322)))
        (.n (.n (.l 170162) (.l 138695) (.l 149106)) (.n (.l 134122) (.l 120294) (.l 149380)) (.n (.l 118475) (.l 122230) (.l 125989)))
        (.n (.n (.l 111411) (.l 114597) (.l 110753)) (.n (.l 110188) (.l 101374) (.l 110889)) (.n (.l 105734) (.l 111205) (.l 124836)))))
    (.n
      (.n
        (.n (.n (.l 91893) (.l 88185) (.l 94997)) (.n (.l 91358) (.l 102078) (.l 93411)) (.n (.l 87807) (.l 87303) (.l 84253)))
        (.n (.n (.l 93369) (.l 95086) (.l 95426)) (.n (.l 88622) (.l 102993) (.l 93404)) (.n (.l 87627) (.l 92369) (.l 92018)))
        (.n (.n (.l 90701) (.l 91956) (.l 94364)) (.n (.l 108668) (.l 117748) (.l 98539)) (.n (.l 97637) (.l 86534) (.l 103292))))
      (.n
        (.n (.n (.l 98802) (.l 106504) (.l 101221)) (.n (.l 101469) (.l 113827) (.l 126796)) (.n (.l 123551) (.l 113592) (.l 140674)))
        (.n (.n (.l 90407) (.l 86401) (.l 85967)) (.n (.l 101790) (.l 105307) (.l 120014)) (.n (.l 108373) (.l 101350) (.l 91125)))
        (.n (.n (.l 95710) (.l 88568) (.l 90953)) (.n (.l 93220) (.l 93847) (.l 104883)) (.n (.l 93363) (.l 85858) (.l 89201))))
      (.n
        (.n (.n (.l 92265) (.l 95838) (.l 97645)) (.n (.l 118523) (.l 100079) (.l 107485)) (.n (.l 90552) (.l 103672) (.l 98716)))
        (.n (.n (.l 83791) (.l 80414) (.l 86875)) (.n (.l 93304) (.l 83620) (.l 89376)) (.n (.l 89944) (.l 93029) (.l 85716)))
        (.n (.n (.l 106593) (.l 101706) (.l 90064)) (.n (.l 103418) (.l 94813) (.l 89060)) (.n (.l 96574) (.l 85077) (.l 90360)))))
    (.n
      (.n
        (.n (.n (.l 122050) (.l 128875) (.l 123882)) (.n (.l 153705) (.l 176325) (.l 146528)) (.n (.l 153737) (.l 144715) (.l 127754)))
        (.n (.n (.l 125747) (.l 132201) (.l 117228)) (.n (.l 126816) (.l 136128) (.l 124455)) (.n (.l 123304) (.l 150838) (.l 131655)))
        (.n (.n (.l 182167) (.l 166328) (.l 204459)) (.n (.l 142834) (.l 153786) (.l 146480)) (.n (.l 179706) (.l 142417) (.l 160554))))
      (.n
        (.n (.n (.l 110095) (.l 112589) (.l 110830)) (.n (.l 107618) (.l 103186) (.l 111366)) (.n (.l 110552) (.l 115333) (.l 130206)))
        (.n (.n (.l 104625) (.l 103494) (.l 98029)) (.n (.l 110465) (.l 112463) (.l 125497)) (.n (.l 116288) (.l 105345) (.l 111064)))
        (.n (.n (.l 104067) (.l 112531) (.l 106536)) (.n (.l 104346) (.l 115817) (.l 126085)) (.n (.l 131558) (.l 121384) (.l 144878))))
      (.n
        (.n (.n (.l 114108) (.l 108042) (.l 102525)) (.n (.l 123751) (.l 104320) (.l 110015)) (.n (.l 102494) (.l 109604) (.l 105003)))
        (.n (.n (.l 147480) (.l 131573) (.l 126486)) (.n (.l 110377) (.l 118199) (.l 106297)) (.n (.l 123725) (.l 127364) (.l 131058)))
        (.n (.n (.l 132258) (.l 123927) (.l 129196)) (.n (.l 173482) (.l 140076) (.l 153524)) (.n (.l 136652) (.l 120939) (.l 149290)))))

private def cert7_930_21 : TriNodeB29 ℕ :=
  .n
    (.n
      (.n
        (.n (.n (.l 79400) (.l 83840) (.l 80592)) (.n (.l 114708) (.l 95324) (.l 99993)) (.n (.l 83110) (.l 100014) (.l 94144)))
        (.n (.n (.l 82500) (.l 88558) (.l 80964)) (.n (.l 98128) (.l 85648) (.l 80216)) (.n (.l 81804) (.l 86003) (.l 76263)))
        (.n (.n (.l 116908) (.l 92649) (.l 104448)) (.n (.l 133010) (.l 118509) (.l 108205)) (.n (.l 92921) (.l 100045) (.l 95293))))
      (.n
        (.n (.n (.l 68064) (.l 67328) (.l 63773)) (.n (.l 73163) (.l 81642) (.l 71863)) (.n (.l 72253) (.l 75651) (.l 68532)))
        (.n (.n (.l 67882) (.l 75345) (.l 82025)) (.n (.l 78966) (.l 94250) (.l 85585)) (.n (.l 67701) (.l 73207) (.l 69307)))
        (.n (.n (.l 73244) (.l 72101) (.l 71622)) (.n (.l 72449) (.l 70011) (.l 67128)) (.n (.l 71920) (.l 75030) (.l 84705))))
      (.n
        (.n (.n (.l 86040) (.l 80620) (.l 84049)) (.n (.l 91127) (.l 99875) (.l 112859)) (.n (.l 97120) (.l 88899) (.l 78677)))
        (.n (.n (.l 66677) (.l 71303) (.l 68310)) (.n (.l 66697) (.l 74233) (.l 70286)) (.n (.l 80506) (.l 67865) (.l 71570)))
        (.n (.n (.l 85595) (.l 82285) (.l 95943)) (.n (.l 69151) (.l 71806) (.l 76894)) (.n (.l 80489) (.l 82857) (.l 85260)))))
    (.n
      (.n
        (.n (.n (.l 67872) (.l 70318) (.l 67120)) (.n (.l 79791) (.l 82703) (.l 71642)) (.n (.l 93888) (.l 82616) (.l 78566)))
        (.n (.n (.l 87253) (.l 78257) (.l 97179)) (.n (.l 79516) (.l 81962) (.l 77074)) (.n (.l 110699) (.l 90228) (.l 97001)))
        (.n (.n (.l 68785) (.l 72344) (.l 81212)) (.n (.l 72050) (.l 72478) (.l 74551)) (.n (.l 71682) (.l 65949) (.l 72139))))
      (.n
        (.n (.n (.l 70021) (.l 67663) (.l 71525)) (.n (.l 66878) (.l 74190) (.l 81890)) (.n (.l 75677) (.l 92681) (.l 81833)))
        (.n (.n (.l 79754) (.l 69822) (.l 72684)) (.n (.l 75815) (.l 70711) (.l 70168)) (.n (.l 64218) (.l 75165) (.l 68434)))
        (.n (.n (.l 62300) (.l 63465) (.l 60892)) (.n (.l 57611) (.l 58405) (.l 61863)) (.n (.l 69820) (.l 65147) (.l 65548))))
      (.n
        (.n (.n (.l 67417) (.l 62845) (.l 56772)) (.n (.l 57814) (.l 60971) (.l 57510)) (.n (.l 64631) (.l 69958) (.l 76824)))
        (.n (.n (.l 63231) (.l 68783) (.l 62217)) (.n (.l 57847) (.l 56585) (.l 57091)) (.n (.l 60274) (.l 58181) (.l 64139)))
        (.n (.n (.l 55243) (.l 57896) (.l 59782)) (.n (.l 59099) (.l 57441) (.l 59473)) (.n (.l 58473) (.l 68023) (.l 59836)))))
    (.n
      (.n
        (.n (.n (.l 60741) (.l 61858) (.l 62080)) (.n (.l 67002) (.l 60764) (.l 57653)) (.n (.l 59862) (.l 57006) (.l 60090)))
        (.n (.n (.l 70694) (.l 76601) (.l 64104)) (.n (.l 56294) (.l 67197) (.l 63518)) (.n (.l 59005) (.l 59822) (.l 61389)))
        (.n (.n (.l 57369) (.l 61800) (.l 59781)) (.n (.l 60769) (.l 59433) (.l 66407)) (.n (.l 57123) (.l 56795) (.l 54811))))
      (.n
        (.n (.n (.l 62264) (.l 57618) (.l 59169)) (.n (.l 61052) (.l 68232) (.l 60644)) (.n (.l 58030) (.l 60737) (.l 55855)))
        (.n (.n (.l 80376) (.l 73897) (.l 91516)) (.n (.l 65849) (.l 64276) (.l 69286)) (.n (.l 66011) (.l 74050) (.l 82487)))
        (.n (.n (.l 56208) (.l 55926) (.l 58814)) (.n (.l 78075) (.l 66219) (.l 68508)) (.n (.l 70502) (.l 65933) (.l 59281))))
      (.n
        (.n (.n (.l 77105) (.l 65107) (.l 69924)) (.n (.l 67444) (.l 64220) (.l 58908)) (.n (.l 60023) (.l 62348) (.l 63523)))
        (.n (.n (.l 58513) (.l 60520) (.l 55762)) (.n (.l 56517) (.l 54510) (.l 52314)) (.n (.l 60699) (.l 54399) (.l 58143)))
        (.n (.n (.l 66165) (.l 58591) (.l 69344)) (.n (.l 57938) (.l 67279) (.l 61680)) (.n (.l 62826) (.l 55347) (.l 58784)))))

private def cert7_930_22 : TriNodeB29 ℕ :=
  .n
    (.n
      (.n
        (.n (.n (.l 95420) (.l 106989) (.l 118526)) (.n (.l 121618) (.l 111694) (.l 137400)) (.n (.l 102322) (.l 98856) (.l 96595)))
        (.n (.n (.l 99510) (.l 106872) (.l 118638)) (.n (.l 103008) (.l 97275) (.l 86266)) (.n (.l 84031) (.l 83926) (.l 89707)))
        (.n (.n (.l 89375) (.l 85131) (.l 103096)) (.n (.l 89911) (.l 81138) (.l 86589)) (.n (.l 84390) (.l 86437) (.l 90837))))
      (.n
        (.n (.n (.l 74984) (.l 73601) (.l 75472)) (.n (.l 74982) (.l 70793) (.l 75553)) (.n (.l 76697) (.l 86608) (.l 73797)))
        (.n (.n (.l 84470) (.l 76542) (.l 79215)) (.n (.l 81855) (.l 77672) (.l 79052)) (.n (.l 74143) (.l 76130) (.l 80569)))
        (.n (.n (.l 97840) (.l 90904) (.l 84475)) (.n (.l 91418) (.l 80298) (.l 82487)) (.n (.l 91597) (.l 77357) (.l 81219))))
      (.n
        (.n (.n (.l 96888) (.l 102443) (.l 95373)) (.n (.l 85561) (.l 87255) (.l 77276)) (.n (.l 88200) (.l 90946) (.l 85526)))
        (.n (.n (.l 103786) (.l 116652) (.l 94886)) (.n (.l 94175) (.l 85340) (.l 102583)) (.n (.l 93888) (.l 91340) (.l 86141)))
        (.n (.n (.l 84966) (.l 86248) (.l 89308)) (.n (.l 86370) (.l 99950) (.l 98804)) (.n (.l 80165) (.l 82150) (.l 83642)))))
    (.n
      (.n
        (.n (.n (.l 106456) (.l 100324) (.l 109700)) (.n (.l 106549) (.l 109819) (.l 123661)) (.n (.l 110997) (.l 109397) (.l 105669)))
        (.n (.n (.l 109470) (.l 111887) (.l 124065)) (.n (.l 113894) (.l 104915) (.l 110060)) (.n (.l 102789) (.l 98057) (.l 103594)))
        (.n (.n (.l 101116) (.l 115619) (.l 124594)) (.n (.l 129931) (.l 116936) (.l 143113)) (.n (.l 111717) (.l 105552) (.l 103233))))
      (.n
        (.n (.n (.l 124474) (.l 105598) (.l 112423)) (.n (.l 103760) (.l 111175) (.l 105428)) (.n (.l 108976) (.l 102938) (.l 114765)))
        (.n (.n (.l 114535) (.l 120132) (.l 107305)) (.n (.l 122362) (.l 127601) (.l 130815)) (.n (.l 131828) (.l 124929) (.l 146433)))
        (.n (.n (.l 173926) (.l 142801) (.l 154611)) (.n (.l 138016) (.l 122413) (.l 150044)) (.n (.l 129643) (.l 131296) (.l 133716))))
      (.n
        (.n (.n (.l 127749) (.l 136303) (.l 125015)) (.n (.l 126779) (.l 152163) (.l 132768)) (.n (.l 133271) (.l 117747) (.l 127731)))
        (.n (.n (.l 142825) (.l 154474) (.l 147666)) (.n (.l 180638) (.l 143903) (.l 161811)) (.n (.l 168803) (.l 208984) (.l 182562)))
        (.n (.n (.l 153939) (.l 145377) (.l 127813)) (.n (.l 128773) (.l 123748) (.l 121061)) (.n (.l 176856) (.l 146787) (.l 154303)))))
    (.n
      (.n
        (.n (.n (.l 121757) (.l 125867) (.l 129696)) (.n (.l 130192) (.l 122648) (.l 147646)) (.n (.l 125584) (.l 131454) (.l 116493)))
        (.n (.n (.l 147893) (.l 143895) (.l 156240)) (.n (.l 161595) (.l 180535) (.l 142000)) (.n (.l 183541) (.l 168848) (.l 211391)))
        (.n (.n (.l 130398) (.l 152993) (.l 144845)) (.n (.l 122215) (.l 130779) (.l 124683)) (.n (.l 155418) (.l 178090) (.l 150035))))
      (.n
        (.n (.n (.l 86891) (.l 91366) (.l 86204)) (.n (.l 105525) (.l 97518) (.l 100453)) (.n (.l 92442) (.l 94467) (.l 90523)))
        (.n (.n (.l 123701) (.l 99459) (.l 109361)) (.n (.l 140569) (.l 122321) (.l 113880)) (.n (.l 99444) (.l 107169) (.l 100900)))
        (.n (.n (.l 121318) (.l 108797) (.l 110376)) (.n (.l 97697) (.l 113404) (.l 102379)) (.n (.l 109764) (.l 102145) (.l 98560))))
      (.n
        (.n (.n (.l 102662) (.l 107004) (.l 116053)) (.n (.l 129867) (.l 118909) (.l 119649)) (.n (.l 143910) (.l 126768) (.l 118441)))
        (.n (.n (.l 169943) (.l 212483) (.l 182641)) (.n (.l 151600) (.l 143457) (.l 142015)) (.n (.l 143492) (.l 162065) (.l 182641)))
        (.n (.n (.l 213037) (.l 184523) (.l 166090)) (.n (.l 140234) (.l 124113) (.l 147872)) (.n (.l 156319) (.l 212262) (.l 220495)))))

private def cert7_930 : TriNodeB29 ℕ :=
  .n (.n cert7_930_00 cert7_930_01 cert7_930_02) (.n cert7_930_10 cert7_930_11 cert7_930_12) (.n cert7_930_20 cert7_930_21 cert7_930_22)

-- pairs7_915 (2187 leaves, split into 9 depth-5 subtrees)
private def cert7_915_pyth_00 : TriNodeB29 (ℕ × ℕ) :=
  .n
    (.n
      (.n
        (.n (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0))))
        (.n (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0))))
        (.n (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0)))))
      (.n
        (.n (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0))))
        (.n (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0))))
        (.n (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0)))))
      (.n
        (.n (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0))))
        (.n (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0))))
        (.n (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0))))))
    (.n
      (.n
        (.n (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0))))
        (.n (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0))))
        (.n (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0)))))
      (.n
        (.n (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0))))
        (.n (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0))))
        (.n (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0)))))
      (.n
        (.n (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0))))
        (.n (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0))))
        (.n (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0))))))
    (.n
      (.n
        (.n (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0))))
        (.n (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0))))
        (.n (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0)))))
      (.n
        (.n (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0))))
        (.n (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0))))
        (.n (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0)))))
      (.n
        (.n (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0))))
        (.n (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0))))
        (.n (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0))))))

private def cert7_915_pyth_01 : TriNodeB29 (ℕ × ℕ) :=
  .n
    (.n
      (.n
        (.n (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0))))
        (.n (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0))))
        (.n (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0)))))
      (.n
        (.n (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0))))
        (.n (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0))))
        (.n (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0)))))
      (.n
        (.n (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0))))
        (.n (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0))))
        (.n (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0))))))
    (.n
      (.n
        (.n (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0))))
        (.n (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0))))
        (.n (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0)))))
      (.n
        (.n (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0))))
        (.n (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0))))
        (.n (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0)))))
      (.n
        (.n (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0))))
        (.n (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0))))
        (.n (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0))))))
    (.n
      (.n
        (.n (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0))))
        (.n (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0))))
        (.n (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0)))))
      (.n
        (.n (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0))))
        (.n (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0))))
        (.n (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0)))))
      (.n
        (.n (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0))))
        (.n (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0))))
        (.n (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0))))))

private def cert7_915_pyth_02 : TriNodeB29 (ℕ × ℕ) :=
  .n
    (.n
      (.n
        (.n (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0))))
        (.n (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0))))
        (.n (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0)))))
      (.n
        (.n (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0))))
        (.n (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0))))
        (.n (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0)))))
      (.n
        (.n (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0))))
        (.n (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0))))
        (.n (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0))))))
    (.n
      (.n
        (.n (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0))))
        (.n (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0))))
        (.n (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0)))))
      (.n
        (.n (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0))))
        (.n (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0))))
        (.n (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0)))))
      (.n
        (.n (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0))))
        (.n (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0))))
        (.n (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0))))))
    (.n
      (.n
        (.n (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0))))
        (.n (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0))))
        (.n (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0)))))
      (.n
        (.n (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0))))
        (.n (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0))))
        (.n (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0)))))
      (.n
        (.n (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0))))
        (.n (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0))))
        (.n (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0))) (.n (.l (1,0)) (.l (1,0)) (.l (1,0))))))

private def cert7_915_pyth_10 : TriNodeB29 (ℕ × ℕ) :=
  .n
    (.n
      (.n
        (.n (.n (.l (496934357,0)) (.l (539758345,0)) (.l (509737464,0))) (.n (.l (596147708,0)) (.l (504089025,0)) (.l (515770161,0))) (.n (.l (494462565,0)) (.l (472727108,0)) (.l (479760839,0))))
        (.n (.n (.l (554578600,0)) (.l (574060466,0)) (.l (579934227,0))) (.n (.l (962919501,0)) (.l (790072951,0)) (.l (768288812,0))) (.n (.l (597150051,0)) (.l (710890384,0)) (.l (613156448,0))))
        (.n (.n (.l (351637347,0)) (.l (345716357,0)) (.l (351996240,0))) (.n (.l (347617240,0)) (.l (321914774,0)) (.l (319565695,0))) (.n (.l (335530413,0)) (.l (321396538,0)) (.l (330676974,0)))))
      (.n
        (.n (.n (.l (637804170,0)) (.l (644797586,0)) (.l (642006967,0))) (.n (.l (951935105,0)) (.l (1114842634,0)) (.l (974036944,0))) (.n (.l (905135350,0)) (.l (829385865,0)) (.l (957453711,0))))
        (.n (.n (.l (771375720,0)) (.l (752947782,0)) (.l (764534582,0))) (.n (.l (696827572,0)) (.l (793972258,0)) (.l (761031992,0))) (.n (.l (649401442,0)) (.l (719243496,0)) (.l (696483344,0))))
        (.n (.n (.l (1138804059,0)) (.l (1285724960,0)) (.l (1068581778,0))) (.n (.l (1468614811,0)) (.l (1826156070,0)) (.l (1527916281,0))) (.n (.l (1077692346,0)) (.l (989041247,0)) (.l (983666567,0)))))
      (.n
        (.n (.n (.l (274966469,0)) (.l (285111942,0)) (.l (265089267,0))) (.n (.l (419739841,0)) (.l (410450456,0)) (.l (473419445,0))) (.n (.l (304819443,0)) (.l (318836467,0)) (.l (338483640,0))))
        (.n (.n (.l (317207927,0)) (.l (265441686,0)) (.l (298815519,0))) (.n (.l (414092560,0)) (.l (372136863,0)) (.l (431408869,0))) (.n (.l (237258095,0)) (.l (248718137,0)) (.l (266738526,0))))
        (.n (.n (.l (331409017,0)) (.l (322743222,0)) (.l (339640752,0))) (.n (.l (294375261,0)) (.l (292800952,0)) (.l (279322072,0))) (.n (.l (348976815,0)) (.l (347023933,0)) (.l (318415538,0))))))
    (.n
      (.n
        (.n (.n (.l (1174988020,0)) (.l (1203492122,0)) (.l (1205082890,0))) (.n (.l (1609762084,0)) (.l (1463115342,0)) (.l (1506383062,0))) (.n (.l (2030970449,0)) (.l (1745588830,0)) (.l (1622531840,0))))
        (.n (.n (.l (2466266218,0)) (.l (2870161701,0)) (.l (2449540477,0))) (.n (.l (2481294480,0)) (.l (2207549790,0)) (.l (2046158161,0))) (.n (.l (1958310546,0)) (.l (1931940578,0)) (.l (1912771493,0))))
        (.n (.n (.l (1318467589,0)) (.l (1261789711,0)) (.l (1269681692,0))) (.n (.l (1085904521,0)) (.l (1095849910,0)) (.l (1087500804,0))) (.n (.l (1486996242,0)) (.l (1302652597,0)) (.l (1338605837,0)))))
      (.n
        (.n (.n (.l (817053179,0)) (.l (772061387,0)) (.l (810780381,0))) (.n (.l (699118330,0)) (.l (714147779,0)) (.l (729358638,0))) (.n (.l (722122528,0)) (.l (731127588,0)) (.l (736692301,0))))
        (.n (.n (.l (1269997090,0)) (.l (1201297185,0)) (.l (1170631521,0))) (.n (.l (1278846445,0)) (.l (1238859101,0)) (.l (1161175918,0))) (.n (.l (1610530267,0)) (.l (1863218610,0)) (.l (1724153193,0))))
        (.n (.n (.l (872150190,0)) (.l (844097914,0)) (.l (881364550,0))) (.n (.l (1320400328,0)) (.l (1398687983,0)) (.l (1253314878,0))) (.n (.l (1116237447,0)) (.l (1092280244,0)) (.l (1128641381,0)))))
      (.n
        (.n (.n (.l (623003979,0)) (.l (569231536,0)) (.l (596063223,0))) (.n (.l (683901963,0)) (.l (662780974,0)) (.l (643694577,0))) (.n (.l (700993529,0)) (.l (746460156,0)) (.l (768413595,0))))
        (.n (.n (.l (717655615,0)) (.l (738240105,0)) (.l (686002104,0))) (.n (.l (807194113,0)) (.l (760718902,0)) (.l (785962842,0))) (.n (.l (901527829,0)) (.l (876609466,0)) (.l (879008402,0))))
        (.n (.n (.l (843549973,0)) (.l (914842095,0)) (.l (897914955,0))) (.n (.l (729319483,0)) (.l (747126061,0)) (.l (722743160,0))) (.n (.l (989408803,0)) (.l (977396174,0)) (.l (1096726979,0))))))
    (.n
      (.n
        (.n (.n (.l (447650789,0)) (.l (443174651,0)) (.l (479149814,0))) (.n (.l (657471713,0)) (.l (739060829,0)) (.l (597918161,0))) (.n (.l (550989365,0)) (.l (503959930,0)) (.l (583733586,0))))
        (.n (.n (.l (328691387,0)) (.l (316015774,0)) (.l (323907953,0))) (.n (.l (319055852,0)) (.l (283592917,0)) (.l (290764190,0))) (.n (.l (340008753,0)) (.l (341212238,0)) (.l (355697785,0))))
        (.n (.n (.l (362645782,0)) (.l (437959100,0)) (.l (385931797,0))) (.n (.l (275817527,0)) (.l (283275616,0)) (.l (267706444,0))) (.n (.l (383295906,0)) (.l (378757542,0)) (.l (352853048,0)))))
      (.n
        (.n (.n (.l (371578973,0)) (.l (370060405,0)) (.l (386658824,0))) (.n (.l (325814258,0)) (.l (340557801,0)) (.l (345427305,0))) (.n (.l (397357572,0)) (.l (373846719,0)) (.l (384420599,0))))
        (.n (.n (.l (384140167,0)) (.l (382641893,0)) (.l (388956659,0))) (.n (.l (306161572,0)) (.l (302286142,0)) (.l (319468009,0))) (.n (.l (300723162,0)) (.l (315426470,0)) (.l (291411423,0))))
        (.n (.n (.l (468963735,0)) (.l (432709036,0)) (.l (479302914,0))) (.n (.l (392776027,0)) (.l (371360485,0)) (.l (382789027,0))) (.n (.l (349580053,0)) (.l (389584284,0)) (.l (386764865,0)))))
      (.n
        (.n (.n (.l (248608756,0)) (.l (259264323,0)) (.l (240811378,0))) (.n (.l (303841211,0)) (.l (297408647,0)) (.l (315483432,0))) (.n (.l (275921083,0)) (.l (296982520,0)) (.l (286637326,0))))
        (.n (.n (.l (453790460,0)) (.l (459572544,0)) (.l (446120484,0))) (.n (.l (347327970,0)) (.l (346058975,0)) (.l (355598267,0))) (.n (.l (398041724,0)) (.l (358470216,0)) (.l (376599962,0))))
        (.n (.n (.l (331727688,0)) (.l (332199896,0)) (.l (323801319,0))) (.n (.l (328638656,0)) (.l (325563514,0)) (.l (304056278,0))) (.n (.l (267290569,0)) (.l (281809122,0)) (.l (266151316,0))))))

private def cert7_915_pyth_11 : TriNodeB29 (ℕ × ℕ) :=
  .n
    (.n
      (.n
        (.n (.n (.l (410422619,0)) (.l (557369880,0)) (.l (520490115,0))) (.n (.l (434853891,0)) (.l (322304723,0)) (.l (377871718,0))) (.n (.l (751781766,0)) (.l (792078003,0)) (.l (859316185,0))))
        (.n (.n (.l (337333266,0)) (.l (313605991,0)) (.l (258980211,0))) (.n (.l (271097224,0)) (.l (300788739,0)) (.l (305406303,0))) (.n (.l (184804381,0)) (.l (187110221,0)) (.l (232554144,0))))
        (.n (.n (.l (466034830,0)) (.l (303490294,0)) (.l (398285608,0))) (.n (.l (486866804,0)) (.l (371489994,0)) (.l (614636894,0))) (.n (.l (240367644,0)) (.l (248119158,0)) (.l (245868578,0)))))
      (.n
        (.n (.n (.l (394288040,0)) (.l (320164075,0)) (.l (311497284,0))) (.n (.l (172043743,0)) (.l (186425233,0)) (.l (227209888,0))) (.n (.l (207644709,0)) (.l (209220747,0)) (.l (152633202,0))))
        (.n (.n (.l (250054570,0)) (.l (290221865,0)) (.l (240052358,0))) (.n (.l (176942493,0)) (.l (174326445,0)) (.l (144307662,0))) (.n (.l (341153671,0)) (.l (175524898,0)) (.l (254863485,0))))
        (.n (.n (.l (409120628,0)) (.l (425023458,0)) (.l (286489589,0))) (.n (.l (695262493,0)) (.l (520975402,0)) (.l (414365125,0))) (.n (.l (333528802,0)) (.l (385102288,0)) (.l (253629737,0)))))
      (.n
        (.n (.n (.l (179952576,0)) (.l (118177702,0)) (.l (128947556,0))) (.n (.l (165684704,0)) (.l (199578718,0)) (.l (162540593,0))) (.n (.l (103022370,0)) (.l (170777237,0)) (.l (122492214,0))))
        (.n (.n (.l (142848416,0)) (.l (155845064,0)) (.l (128406510,0))) (.n (.l (129279062,0)) (.l (142499949,0)) (.l (162721913,0))) (.n (.l (150060444,0)) (.l (159635954,0)) (.l (137287137,0))))
        (.n (.n (.l (283578102,0)) (.l (204940178,0)) (.l (195444481,0))) (.n (.l (204626812,0)) (.l (301606351,0)) (.l (209162837,0))) (.n (.l (124351680,0)) (.l (175435084,0)) (.l (156258599,0))))))
    (.n
      (.n
        (.n (.n (.l (1117014251,0)) (.l (1346389269,0)) (.l (994595974,0))) (.n (.l (1268585274,0)) (.l (1200554955,0)) (.l (1440335984,0))) (.n (.l (1277175247,0)) (.l (1184669173,0)) (.l (1798154834,0))))
        (.n (.n (.l (1381506211,0)) (.l (1824206632,0)) (.l (2072049626,0))) (.n (.l (2329849609,0)) (.l (2363261909,0)) (.l (2425136767,0))) (.n (.l (1412438151,0)) (.l (1133718519,0)) (.l (1371881798,0))))
        (.n (.n (.l (2653044106,0)) (.l (2405677388,0)) (.l (2893012748,0))) (.n (.l (2181228251,0)) (.l (2180443896,0)) (.l (2189032808,0))) (.n (.l (2937390483,0)) (.l (2943611800,0)) (.l (3549171747,0)))))
      (.n
        (.n (.n (.l (440045411,0)) (.l (602635592,0)) (.l (436432118,0))) (.n (.l (1123683868,0)) (.l (714118536,0)) (.l (1107556394,0))) (.n (.l (601792293,0)) (.l (767496220,0)) (.l (510512989,0))))
        (.n (.n (.l (4546657343,0)) (.l (2691305513,0)) (.l (3309324568,0))) (.n (.l (1344692464,0)) (.l (2380760152,0)) (.l (3718568702,0))) (.n (.l (883997557,0)) (.l (748928437,0)) (.l (1042976927,0))))
        (.n (.n (.l (2133771032,0)) (.l (2152634000,0)) (.l (1694647974,0))) (.n (.l (4061652038,0)) (.l (3592249840,0)) (.l (3684972748,0))) (.n (.l (2676464309,0)) (.l (2009836908,0)) (.l (3050863403,0)))))
      (.n
        (.n (.n (.l (800433803,0)) (.l (686458611,0)) (.l (593111696,0))) (.n (.l (382004695,0)) (.l (476629780,0)) (.l (503620640,0))) (.n (.l (796822711,0)) (.l (1225494728,0)) (.l (661064986,0))))
        (.n (.n (.l (392262757,0)) (.l (460233246,0)) (.l (362653540,0))) (.n (.l (296714522,0)) (.l (306103824,0)) (.l (283409773,0))) (.n (.l (243044518,0)) (.l (304506018,0)) (.l (325342816,0))))
        (.n (.n (.l (378046258,0)) (.l (314728447,0)) (.l (428620486,0))) (.n (.l (600327845,0)) (.l (757609842,0)) (.l (676770297,0))) (.n (.l (424428636,0)) (.l (382096576,0)) (.l (260078799,0))))))
    (.n
      (.n
        (.n (.n (.l (979941245,0)) (.l (709581765,0)) (.l (721933056,0))) (.n (.l (785336170,0)) (.l (886313718,0)) (.l (740267505,0))) (.n (.l (848181501,0)) (.l (705964086,0)) (.l (627294797,0))))
        (.n (.n (.l (2068655572,0)) (.l (1848323073,0)) (.l (1891543112,0))) (.n (.l (1546473151,0)) (.l (1527386394,0)) (.l (1572482714,0))) (.n (.l (1491893213,0)) (.l (1540543035,0)) (.l (1654313843,0))))
        (.n (.n (.l (1036281541,0)) (.l (1159072124,0)) (.l (1113828160,0))) (.n (.l (882164391,0)) (.l (873138073,0)) (.l (676410990,0))) (.n (.l (1328247398,0)) (.l (1341215280,0)) (.l (1385334641,0)))))
      (.n
        (.n (.n (.l (914156846,0)) (.l (969175415,0)) (.l (830006318,0))) (.n (.l (711021952,0)) (.l (678554055,0)) (.l (700175733,0))) (.n (.l (690881339,0)) (.l (869245616,0)) (.l (889510229,0))))
        (.n (.n (.l (783276895,0)) (.l (977420644,0)) (.l (772396459,0))) (.n (.l (571767958,0)) (.l (793148521,0)) (.l (712890098,0))) (.n (.l (575829901,0)) (.l (681291440,0)) (.l (703664680,0))))
        (.n (.n (.l (1189300807,0)) (.l (1234555061,0)) (.l (1070789572,0))) (.n (.l (678801987,0)) (.l (709619294,0)) (.l (870646724,0))) (.n (.l (797978439,0)) (.l (696106892,0)) (.l (671230268,0)))))
      (.n
        (.n (.n (.l (2099158023,0)) (.l (2150795554,0)) (.l (2164857838,0))) (.n (.l (2734937573,0)) (.l (2779500500,0)) (.l (2952909587,0))) (.n (.l (2126020297,0)) (.l (2262491512,0)) (.l (2203811577,0))))
        (.n (.n (.l (1304844160,0)) (.l (1478787379,0)) (.l (1577287733,0))) (.n (.l (1409256662,0)) (.l (1341300540,0)) (.l (1368376148,0))) (.n (.l (1212712231,0)) (.l (1375792522,0)) (.l (1338633331,0))))
        (.n (.n (.l (1358002706,0)) (.l (1303229034,0)) (.l (1368599439,0))) (.n (.l (1573031280,0)) (.l (1527735761,0)) (.l (1444969758,0))) (.n (.l (1711259749,0)) (.l (1926115226,0)) (.l (1814937012,0))))))

private def cert7_915_pyth_12 : TriNodeB29 (ℕ × ℕ) :=
  .n
    (.n
      (.n
        (.n (.n (.l (75903821,0)) (.l (79612109,0)) (.l (78132372,0))) (.n (.l (261086322,0)) (.l (186423533,0)) (.l (174703943,0))) (.n (.l (184018834,0)) (.l (156276811,0)) (.l (116110339,0))))
        (.n (.n (.l (100244505,0)) (.l (151755870,0)) (.l (134289160,0))) (.n (.l (126461155,0)) (.l (114392492,0)) (.l (89427122,0))) (.n (.l (142539102,0)) (.l (132767613,0)) (.l (138911561,0))))
        (.n (.n (.l (194332053,0)) (.l (147324447,0)) (.l (144474501,0))) (.n (.l (152511053,0)) (.l (189746703,0)) (.l (267652107,0))) (.n (.l (280688319,0)) (.l (470276023,0)) (.l (312133164,0)))))
      (.n
        (.n (.n (.l (59918189,0)) (.l (32468929,0)) (.l (50165540,0))) (.n (.l (59465166,0)) (.l (90894388,0)) (.l (81712344,0))) (.n (.l (53061404,0)) (.l (37429286,0)) (.l (43506019,0))))
        (.n (.n (.l (43155083,0)) (.l (42320300,0)) (.l (35173069,0))) (.n (.l (59418633,0)) (.l (44248915,0)) (.l (60454156,0))) (.n (.l (51343795,0)) (.l (46748723,0)) (.l (55708706,0))))
        (.n (.n (.l (53707095,0)) (.l (43089990,0)) (.l (48327417,0))) (.n (.l (99126814,0)) (.l (70662986,0)) (.l (65737252,0))) (.n (.l (39454627,0)) (.l (46887211,0)) (.l (57305205,0)))))
      (.n
        (.n (.n (.l (122832198,0)) (.l (74017707,0)) (.l (80211677,0))) (.n (.l (65903243,0)) (.l (69632907,0)) (.l (77428557,0))) (.n (.l (58859168,0)) (.l (81566761,0)) (.l (65648067,0))))
        (.n (.n (.l (95276190,0)) (.l (155587463,0)) (.l (103763647,0))) (.n (.l (107608205,0)) (.l (94163281,0)) (.l (104493619,0))) (.n (.l (245561910,0)) (.l (153909325,0)) (.l (142358197,0))))
        (.n (.n (.l (50824040,0)) (.l (54153973,0)) (.l (53963669,0))) (.n (.l (43101497,0)) (.l (57975943,0)) (.l (44347106,0))) (.n (.l (47831325,0)) (.l (40336780,0)) (.l (45257769,0))))))
    (.n
      (.n
        (.n (.n (.l (98704543,0)) (.l (70191487,0)) (.l (84419098,0))) (.n (.l (95133186,0)) (.l (85012547,0)) (.l (106332677,0))) (.n (.l (130404596,0)) (.l (94654832,0)) (.l (118763695,0))))
        (.n (.n (.l (133164408,0)) (.l (108520739,0)) (.l (121906440,0))) (.n (.l (139511823,0)) (.l (140783869,0)) (.l (152724886,0))) (.n (.l (125629708,0)) (.l (136544718,0)) (.l (108845306,0))))
        (.n (.n (.l (177655336,0)) (.l (171285591,0)) (.l (234561234,0))) (.n (.l (151323230,0)) (.l (122495978,0)) (.l (160298915,0))) (.n (.l (109643857,0)) (.l (119085867,0)) (.l (106156735,0)))))
      (.n
        (.n (.n (.l (244071196,0)) (.l (214017521,0)) (.l (218202277,0))) (.n (.l (162221257,0)) (.l (157794109,0)) (.l (156947673,0))) (.n (.l (234306014,0)) (.l (312990629,0)) (.l (215241662,0))))
        (.n (.n (.l (503047789,0)) (.l (351723027,0)) (.l (286471558,0))) (.n (.l (184381587,0)) (.l (168423659,0)) (.l (183538076,0))) (.n (.l (328829954,0)) (.l (251069923,0)) (.l (274012808,0))))
        (.n (.n (.l (690462952,0)) (.l (467426840,0)) (.l (476295732,0))) (.n (.l (356635159,0)) (.l (587367960,0)) (.l (442213726,0))) (.n (.l (342646191,0)) (.l (328663408,0)) (.l (318498923,0)))))
      (.n
        (.n (.n (.l (88145230,0)) (.l (96114657,0)) (.l (104180276,0))) (.n (.l (94686346,0)) (.l (97637057,0)) (.l (89911376,0))) (.n (.l (131241388,0)) (.l (107384308,0)) (.l (127915212,0))))
        (.n (.n (.l (306367469,0)) (.l (440356488,0)) (.l (366616486,0))) (.n (.l (178786613,0)) (.l (231475610,0)) (.l (195047206,0))) (.n (.l (229023359,0)) (.l (207819907,0)) (.l (166628084,0))))
        (.n (.n (.l (105987020,0)) (.l (125747805,0)) (.l (120861853,0))) (.n (.l (209756565,0)) (.l (245328897,0)) (.l (286841244,0))) (.n (.l (186438530,0)) (.l (173735126,0)) (.l (193015766,0))))))
    (.n
      (.n
        (.n (.n (.l (43026057,0)) (.l (36304762,0)) (.l (40489622,0))) (.n (.l (32560123,0)) (.l (36362720,0)) (.l (51364489,0))) (.n (.l (54562393,0)) (.l (46243220,0)) (.l (46881372,0))))
        (.n (.n (.l (34571879,0)) (.l (38526561,0)) (.l (30270945,0))) (.n (.l (52296157,0)) (.l (38560194,0)) (.l (54702643,0))) (.n (.l (40042538,0)) (.l (79977730,0)) (.l (52390042,0))))
        (.n (.n (.l (55909527,0)) (.l (74985503,0)) (.l (58283018,0))) (.n (.l (72656561,0)) (.l (104235074,0)) (.l (147498034,0))) (.n (.l (83610763,0)) (.l (58673214,0)) (.l (100973520,0)))))
      (.n
        (.n (.n (.l (91036399,0)) (.l (71812197,0)) (.l (96518791,0))) (.n (.l (43730213,0)) (.l (49790244,0)) (.l (55085891,0))) (.n (.l (48396562,0)) (.l (28679164,0)) (.l (49891570,0))))
        (.n (.n (.l (57661023,0)) (.l (45194298,0)) (.l (50801140,0))) (.n (.l (55256677,0)) (.l (47260524,0)) (.l (46455298,0))) (.n (.l (35227166,0)) (.l (43044990,0)) (.l (45627064,0))))
        (.n (.n (.l (55305304,0)) (.l (58653734,0)) (.l (56099770,0))) (.n (.l (37073961,0)) (.l (30018169,0)) (.l (27963206,0))) (.n (.l (31569815,0)) (.l (39366304,0)) (.l (26632227,0)))))
      (.n
        (.n (.n (.l (36554196,0)) (.l (33143303,0)) (.l (42727531,0))) (.n (.l (40349110,0)) (.l (34863529,0)) (.l (29181198,0))) (.n (.l (28771400,0)) (.l (34421557,0)) (.l (24636809,0))))
        (.n (.n (.l (57122608,0)) (.l (36139655,0)) (.l (45753027,0))) (.n (.l (49176385,0)) (.l (53243421,0)) (.l (56309394,0))) (.n (.l (42504195,0)) (.l (41831306,0)) (.l (46889554,0))))
        (.n (.n (.l (35202443,0)) (.l (30749064,0)) (.l (34952053,0))) (.n (.l (19449319,0)) (.l (32484225,0)) (.l (30853618,0))) (.n (.l (18881579,0)) (.l (26580100,0)) (.l (18277485,0))))))

private def cert7_915_pyth_20 : TriNodeB29 (ℕ × ℕ) :=
  .n
    (.n
      (.n
        (.n (.n (.l (1353570997,3755)) (.l (1371153203,3370)) (.l (1412380175,3288))) (.n (.l (1288129885,2864)) (.l (1317978677,2661)) (.l (1297789142,2783))) (.n (.l (1504555567,4039)) (.l (1394174969,3519)) (.l (1378133539,3723))))
        (.n (.n (.l (894868403,2986)) (.l (930164996,3277)) (.l (891642468,3725))) (.n (.l (904764761,3564)) (.l (905257619,3535)) (.l (896633603,3516))) (.n (.l (944503519,3569)) (.l (963913239,3100)) (.l (957248124,2698))))
        (.n (.n (.l (1488183711,4068)) (.l (1523004000,3909)) (.l (1514937701,3927))) (.n (.l (1727513059,3953)) (.l (1571316129,3796)) (.l (1593297338,4179))) (.n (.l (2125481708,4532)) (.l (1858199951,4489)) (.l (1888115597,4194)))))
      (.n
        (.n (.n (.l (1065944157,3861)) (.l (1123560931,4281)) (.l (1147341012,4405))) (.n (.l (855512785,4162)) (.l (830254922,3954)) (.l (784423421,3562))) (.n (.l (776589962,3652)) (.l (760852155,3904)) (.l (801336939,3965))))
        (.n (.n (.l (813383951,3174)) (.l (799819820,3623)) (.l (827316491,3588))) (.n (.l (897786704,3887)) (.l (878537453,3657)) (.l (924767706,3584))) (.n (.l (1091945562,3337)) (.l (1165662503,3810)) (.l (1079188668,3734))))
        (.n (.n (.l (806110858,4001)) (.l (808272819,3729)) (.l (787600629,3868))) (.n (.l (836778327,3838)) (.l (848082776,3952)) (.l (824877795,4070))) (.n (.l (934441005,3849)) (.l (937122850,3920)) (.l (895153767,3994)))))
      (.n
        (.n (.n (.l (1696256738,3969)) (.l (1702028340,4016)) (.l (1705860632,3812))) (.n (.l (2013464154,3705)) (.l (2117489144,4012)) (.l (2189336721,4393))) (.n (.l (2226481482,4456)) (.l (2256833418,4446)) (.l (2450198568,4721))))
        (.n (.n (.l (3619425912,4859)) (.l (3128422892,4474)) (.l (3209860210,4710))) (.n (.l (2556455056,4300)) (.l (2460020447,4005)) (.l (2758218083,4377))) (.n (.l (2309409941,4259)) (.l (2431152416,4293)) (.l (2302029019,4585))))
        (.n (.n (.l (1890637846,3199)) (.l (1881243071,3916)) (.l (1865331191,3578))) (.n (.l (1710160815,3587)) (.l (1614248362,3593)) (.l (1678904833,4100))) (.n (.l (1752860745,3727)) (.l (1841031169,3943)) (.l (1886267263,4349))))))
    (.n
      (.n
        (.n (.n (.l (845465812,1873)) (.l (850787849,2558)) (.l (869061267,2618))) (.n (.l (950869296,2495)) (.l (957483672,3164)) (.l (948811751,2890))) (.n (.l (789482021,2096)) (.l (769290313,2348)) (.l (756502720,2466))))
        (.n (.n (.l (861560809,2070)) (.l (882269616,1918)) (.l (859475396,1768))) (.n (.l (881096870,1544)) (.l (913383773,1481)) (.l (895617731,1545))) (.n (.l (829280291,2089)) (.l (856214427,2111)) (.l (849527253,2665))))
        (.n (.n (.l (975829432,1422)) (.l (1005238894,1428)) (.l (991523981,1496))) (.n (.l (1197249118,1457)) (.l (1211447671,1071)) (.l (1147461391,1284))) (.n (.l (1005396869,1518)) (.l (950459997,1512)) (.l (1001525026,1264)))))
      (.n
        (.n (.n (.l (1263569877,1312)) (.l (1306826748,1276)) (.l (1257422901,1208))) (.n (.l (1386233440,1485)) (.l (1450817860,1461)) (.l (1495784731,1439))) (.n (.l (1623102192,1062)) (.l (1541318697,982)) (.l (1735146610,995))))
        (.n (.n (.l (822872233,1455)) (.l (812630214,1401)) (.l (801491455,1545))) (.n (.l (1006035150,1322)) (.l (1038013289,1167)) (.l (1109461162,1096))) (.n (.l (941765551,1468)) (.l (947997979,1379)) (.l (906191517,1581))))
        (.n (.n (.l (931304233,1452)) (.l (924735256,1531)) (.l (913897111,1570))) (.n (.l (914906644,1459)) (.l (913253927,1852)) (.l (934799306,1274))) (.n (.l (867319005,1434)) (.l (828466730,1750)) (.l (818618589,1407)))))
      (.n
        (.n (.n (.l (1018443571,2740)) (.l (1020186252,2771)) (.l (1031543657,2291))) (.n (.l (1197995044,3546)) (.l (1187462046,3110)) (.l (1205935444,3189))) (.n (.l (1009413488,2666)) (.l (1063756112,3409)) (.l (1034310643,2910))))
        (.n (.n (.l (746064308,2458)) (.l (735356352,2476)) (.l (760697347,2586))) (.n (.l (835768611,1995)) (.l (806845433,2086)) (.l (821561798,2338))) (.n (.l (837023597,2280)) (.l (853011586,2828)) (.l (828189908,2212))))
        (.n (.n (.l (958587477,2994)) (.l (962810498,2459)) (.l (929052095,2865))) (.n (.l (967581448,1712)) (.l (956696353,1790)) (.l (968229920,2066))) (.n (.l (817020064,2732)) (.l (797082076,2389)) (.l (795517568,2789))))))
    (.n
      (.n
        (.n (.n (.l (2797903742,3875)) (.l (2839232321,3893)) (.l (2837047757,3558))) (.n (.l (3685593695,4084)) (.l (4077501575,4380)) (.l (3516602418,3735))) (.n (.l (3468639671,4096)) (.l (3326671687,3375)) (.l (3267253142,3381))))
        (.n (.n (.l (2714862233,2546)) (.l (2701204463,2988)) (.l (2703396602,2524))) (.n (.l (3035518864,2236)) (.l (2968522338,1937)) (.l (2957684464,2745))) (.n (.l (3010339378,1738)) (.l (3263494180,1573)) (.l (3059713119,1703))))
        (.n (.n (.l (5011067959,3805)) (.l (4988098891,2260)) (.l (5565728146,3047))) (.n (.l (4162424644,2702)) (.l (4198637902,1719)) (.l (4136100190,2330))) (.n (.l (4955058446,4056)) (.l (4357495950,3772)) (.l (4579131288,3610)))))
      (.n
        (.n (.n (.l (1866786160,2618)) (.l (1930609476,1849)) (.l (1901453070,2098))) (.n (.l (1769453094,2503)) (.l (1725984071,2531)) (.l (1797721292,2941))) (.n (.l (2043255786,1846)) (.l (2077475589,1906)) (.l (2046550189,1786))))
        (.n (.n (.l (1615804515,2556)) (.l (1578807407,2275)) (.l (1541960081,2612))) (.n (.l (1857820544,2678)) (.l (1795382293,3004)) (.l (1887968688,3280))) (.n (.l (1748704972,2883)) (.l (1693489112,2700)) (.l (1719700012,2012))))
        (.n (.n (.l (1753681568,1710)) (.l (1729228213,1676)) (.l (1720197102,1677))) (.n (.l (2012538259,1825)) (.l (2087196413,1638)) (.l (2110442057,1419))) (.n (.l (2243056487,1638)) (.l (2259553148,1657)) (.l (2406930680,1225)))))
      (.n
        (.n (.n (.l (1995207253,3600)) (.l (1986592968,3675)) (.l (1933421082,3415))) (.n (.l (1869505094,4114)) (.l (1857138657,3789)) (.l (1877146984,3867))) (.n (.l (1805271501,3852)) (.l (1846799806,3901)) (.l (1825911091,3945))))
        (.n (.n (.l (2892863991,4397)) (.l (2785353392,3966)) (.l (2693226518,4021))) (.n (.l (2120822923,3377)) (.l (2133476787,3176)) (.l (2082299390,3563))) (.n (.l (2487424661,2869)) (.l (2520324525,3493)) (.l (2537358557,3779))))
        (.n (.n (.l (2803163744,3930)) (.l (2666707339,3720)) (.l (2708819776,3572))) (.n (.l (3708706805,4650)) (.l (3361695835,4337)) (.l (3517731531,4202))) (.n (.l (2857550180,4015)) (.l (2695956007,3869)) (.l (2802636499,4442))))))

private def cert7_915_pyth_21 : TriNodeB29 (ℕ × ℕ) :=
  .n
    (.n
      (.n
        (.n (.n (.l (464884417,0)) (.l (486799064,0)) (.l (485640690,0))) (.n (.l (998673758,0)) (.l (701254701,0)) (.l (790863012,0))) (.n (.l (627665173,0)) (.l (734451199,0)) (.l (659172098,0))))
        (.n (.n (.l (544445780,0)) (.l (508920600,0)) (.l (503173773,0))) (.n (.l (665811498,0)) (.l (557755763,0)) (.l (531575136,0))) (.n (.l (406214409,0)) (.l (398972321,0)) (.l (400134711,0))))
        (.n (.n (.l (1213544350,0)) (.l (896684410,0)) (.l (1014207447,0))) (.n (.l (1406943833,0)) (.l (1112833016,0)) (.l (1100653575,0))) (.n (.l (851420403,0)) (.l (870622630,0)) (.l (837461754,0)))))
      (.n
        (.n (.n (.l (230667232,0)) (.l (211049365,0)) (.l (191510921,0))) (.n (.l (236695618,0)) (.l (285789930,0)) (.l (269803754,0))) (.n (.l (246942057,0)) (.l (262322055,0)) (.l (233043621,0))))
        (.n (.n (.l (327141678,0)) (.l (366729467,0)) (.l (379055564,0))) (.n (.l (393987456,0)) (.l (472134991,0)) (.l (385240035,0))) (.n (.l (289417004,0)) (.l (276450513,0)) (.l (271661730,0))))
        (.n (.n (.l (331634269,0)) (.l (316173967,0)) (.l (297791697,0))) (.n (.l (319345402,0)) (.l (304356075,0)) (.l (281306449,0))) (.n (.l (347351008,0)) (.l (365496198,0)) (.l (349097879,0)))))
      (.n
        (.n (.n (.l (526305499,0)) (.l (453948936,0)) (.l (476279227,0))) (.n (.l (719129742,0)) (.l (801868304,0)) (.l (903133718,0))) (.n (.l (508221168,0)) (.l (537339371,0)) (.l (451653404,0))))
        (.n (.n (.l (253901808,0)) (.l (275922360,0)) (.l (264846034,0))) (.n (.l (295600015,0)) (.l (328362383,0)) (.l (323794623,0))) (.n (.l (261211597,0)) (.l (254654244,0)) (.l (265263740,0))))
        (.n (.n (.l (579028870,0)) (.l (530178220,0)) (.l (636036801,0))) (.n (.l (324479299,0)) (.l (344906559,0)) (.l (351616322,0))) (.n (.l (458386869,0)) (.l (475832155,0)) (.l (484864520,0))))))
    (.n
      (.n
        (.n (.n (.l (230642594,0)) (.l (233703010,0)) (.l (235735098,0))) (.n (.l (393972195,0)) (.l (432069664,0)) (.l (338812521,0))) (.n (.l (541585508,0)) (.l (422958615,0)) (.l (439052852,0))))
        (.n (.n (.l (498431895,0)) (.l (447297051,0)) (.l (605417559,0))) (.n (.l (469398451,0)) (.l (400930245,0)) (.l (404844009,0))) (.n (.l (948346374,0)) (.l (687990028,0)) (.l (731172496,0))))
        (.n (.n (.l (272302318,0)) (.l (319055043,0)) (.l (343041666,0))) (.n (.l (307709518,0)) (.l (321128475,0)) (.l (316146858,0))) (.n (.l (288679790,0)) (.l (237821822,0)) (.l (272106178,0)))))
      (.n
        (.n (.n (.l (216929686,0)) (.l (235393285,0)) (.l (231116098,0))) (.n (.l (234927282,0)) (.l (246582908,0)) (.l (317751339,0))) (.n (.l (334037538,0)) (.l (459901883,0)) (.l (318174645,0))))
        (.n (.n (.l (263559910,0)) (.l (205030149,0)) (.l (196524116,0))) (.n (.l (194464777,0)) (.l (163280972,0)) (.l (172604008,0))) (.n (.l (172060799,0)) (.l (187888242,0)) (.l (177182659,0))))
        (.n (.n (.l (136692285,0)) (.l (116265558,0)) (.l (117976123,0))) (.n (.l (129656922,0)) (.l (133968501,0)) (.l (134229842,0))) (.n (.l (125811874,0)) (.l (136103957,0)) (.l (132569753,0)))))
      (.n
        (.n (.n (.l (125528094,0)) (.l (112135009,0)) (.l (87832669,0))) (.n (.l (91960757,0)) (.l (113427977,0)) (.l (100305792,0))) (.n (.l (141748607,0)) (.l (172300135,0)) (.l (184909620,0))))
        (.n (.n (.l (176216442,0)) (.l (215305150,0)) (.l (169452047,0))) (.n (.l (116001427,0)) (.l (108613641,0)) (.l (101421205,0))) (.n (.l (120461120,0)) (.l (110254126,0)) (.l (134767906,0))))
        (.n (.n (.l (94305099,0)) (.l (83343586,0)) (.l (93158710,0))) (.n (.l (111466860,0)) (.l (117777165,0)) (.l (123771395,0))) (.n (.l (130530813,0)) (.l (131952872,0)) (.l (109698595,0))))))
    (.n
      (.n
        (.n (.n (.l (137956574,0)) (.l (148937503,0)) (.l (136850776,0))) (.n (.l (155929534,0)) (.l (146509018,0)) (.l (138809273,0))) (.n (.l (121730444,0)) (.l (110994410,0)) (.l (125276345,0))))
        (.n (.n (.l (196363473,0)) (.l (203892313,0)) (.l (169963328,0))) (.n (.l (112832544,0)) (.l (139909984,0)) (.l (141963044,0))) (.n (.l (128917463,0)) (.l (144511950,0)) (.l (137239561,0))))
        (.n (.n (.l (102943317,0)) (.l (112632871,0)) (.l (100121285,0))) (.n (.l (150747056,0)) (.l (151838077,0)) (.l (155345377,0))) (.n (.l (112191478,0)) (.l (101484743,0)) (.l (94704070,0)))))
      (.n
        (.n (.n (.l (122099442,0)) (.l (118616215,0)) (.l (112869244,0))) (.n (.l (121790922,0)) (.l (133215447,0)) (.l (122667282,0))) (.n (.l (96759313,0)) (.l (122582906,0)) (.l (101981330,0))))
        (.n (.n (.l (277831951,0)) (.l (234465920,0)) (.l (337243958,0))) (.n (.l (160670331,0)) (.l (163929790,0)) (.l (186866922,0))) (.n (.l (175408173,0)) (.l (209654324,0)) (.l (233498189,0))))
        (.n (.n (.l (93815745,0)) (.l (87909373,0)) (.l (99246617,0))) (.n (.l (177158407,0)) (.l (122316344,0)) (.l (139272882,0))) (.n (.l (145894002,0)) (.l (149198772,0)) (.l (127030726,0)))))
      (.n
        (.n (.n (.l (156184513,0)) (.l (150599348,0)) (.l (160394942,0))) (.n (.l (132688940,0)) (.l (117075360,0)) (.l (103873543,0))) (.n (.l (116986802,0)) (.l (117910866,0)) (.l (123933176,0))))
        (.n (.n (.l (107191190,0)) (.l (115668886,0)) (.l (102507090,0))) (.n (.l (96135567,0)) (.l (88376338,0)) (.l (82698401,0))) (.n (.l (104469965,0)) (.l (89133333,0)) (.l (96936745,0))))
        (.n (.n (.l (112014704,0)) (.l (94114174,0)) (.l (109775430,0))) (.n (.l (104287527,0)) (.l (103943672,0)) (.l (98171806,0))) (.n (.l (80818967,0)) (.l (70246768,0)) (.l (69417181,0))))))

private def cert7_915_pyth_22 : TriNodeB29 (ℕ × ℕ) :=
  .n
    (.n
      (.n
        (.n (.n (.l (993586238,4299)) (.l (1144739347,4547)) (.l (1195385462,4811))) (.n (.l (1685871838,4423)) (.l (1630533960,4508)) (.l (1778208454,4824))) (.n (.l (979067881,4416)) (.l (900815601,4247)) (.l (824506750,4076))))
        (.n (.n (.l (946402633,4039)) (.l (1104846900,3758)) (.l (1280310566,4261))) (.n (.l (1029647458,4300)) (.l (936609042,4291)) (.l (806428862,4066))) (.n (.l (682883438,3986)) (.l (672238465,3701)) (.l (679792770,3637))))
        (.n (.n (.l (732621215,3986)) (.l (625020802,3754)) (.l (700037105,3945))) (.n (.l (487826602,4015)) (.l (484660047,3682)) (.l (550233676,3900))) (.n (.l (637480270,3832)) (.l (684596122,3992)) (.l (678254930,4199)))))
      (.n
        (.n (.n (.l (367523264,3717)) (.l (349367330,3456)) (.l (395293612,3653))) (.n (.l (357097845,3375)) (.l (337265114,3369)) (.l (374945836,3727))) (.n (.l (390722515,3570)) (.l (377572691,3583)) (.l (360031409,3614))))
        (.n (.n (.l (389742998,3927)) (.l (319699001,3547)) (.l (304909013,3439))) (.n (.l (407886397,3281)) (.l (314840228,2988)) (.l (341577707,3263))) (.n (.l (398264212,2777)) (.l (393946479,3034)) (.l (444810066,2632))))
        (.n (.n (.l (635855852,3907)) (.l (502676128,3579)) (.l (508905344,3276))) (.n (.l (611618501,2454)) (.l (490586668,2844)) (.l (503626885,2550))) (.n (.l (443647878,3118)) (.l (373496240,2793)) (.l (417313262,3434)))))
      (.n
        (.n (.n (.l (769995018,2673)) (.l (656300416,3556)) (.l (668202317,3166))) (.n (.l (484118618,2721)) (.l (481954282,3051)) (.l (406408270,3065))) (.n (.l (421048049,3676)) (.l (496806422,3610)) (.l (440797812,3531))))
        (.n (.n (.l (1077340316,4048)) (.l (1316684686,4201)) (.l (930934923,3996))) (.n (.l (873669505,3810)) (.l (705263177,3456)) (.l (895508488,3797))) (.n (.l (791408218,3198)) (.l (720583561,3555)) (.l (610860051,3574))))
        (.n (.n (.l (559445943,2997)) (.l (545710140,2543)) (.l (614606747,2121))) (.n (.l (458104717,2372)) (.l (685558824,2045)) (.l (567058536,2581))) (.n (.l (391818464,2753)) (.l (347001816,2522)) (.l (388225907,2816))))))
    (.n
      (.n
        (.n (.n (.l (1738107989,4558)) (.l (1434091256,4578)) (.l (1627890979,4886))) (.n (.l (1827628700,4738)) (.l (1812686853,4869)) (.l (2094241755,5023))) (.n (.l (1534917519,4386)) (.l (1390089664,4681)) (.l (1565642165,4476))))
        (.n (.n (.l (2095436238,4861)) (.l (1979874292,4922)) (.l (2170991947,5045))) (.n (.l (1962546950,4904)) (.l (1717603474,4623)) (.l (1990375866,4803))) (.n (.l (1714405162,4605)) (.l (1699510304,4357)) (.l (1669817761,4648))))
        (.n (.n (.l (1707943959,4715)) (.l (1665623275,4692)) (.l (1929079150,4994))) (.n (.l (2620395140,5050)) (.l (2457646443,5017)) (.l (2682541745,5196))) (.n (.l (1722378902,4858)) (.l (1862276707,4816)) (.l (1688216420,4720)))))
      (.n
        (.n (.n (.l (2165425177,4775)) (.l (1811108586,4399)) (.l (1794146849,4279))) (.n (.l (1698265397,4353)) (.l (1893569236,4432)) (.l (1590230708,4395))) (.n (.l (1890171534,4464)) (.l (1828279795,4362)) (.l (2028841632,4717))))
        (.n (.n (.l (2086136407,3988)) (.l (2098532037,4390)) (.l (1815975721,4247))) (.n (.l (2486121835,4796)) (.l (2592614787,4850)) (.l (2654747260,4835))) (.n (.l (2999254961,4626)) (.l (2981446472,4472)) (.l (3059843045,4964))))
        (.n (.n (.l (4188685016,5068)) (.l (3945460632,4417)) (.l (3886107567,4752))) (.n (.l (3414038799,4772)) (.l (3347229142,4502)) (.l (3570277580,4809))) (.n (.l (3430936423,3888)) (.l (3466654745,4391)) (.l (3404725028,4274)))))
      (.n
        (.n (.n (.l (3164866212,4877)) (.l (3258188760,4814)) (.l (3202048509,4496))) (.n (.l (3113473748,4273)) (.l (3487614113,4833)) (.l (3352345889,4735))) (.n (.l (3211424709,4863)) (.l (2987470372,4727)) (.l (3160394864,4772))))
        (.n (.n (.l (4553463012,5081)) (.l (4643687025,4983)) (.l (4624375621,5049))) (.n (.l (4793045837,5211)) (.l (4605633121,4800)) (.l (4712462060,5130))) (.n (.l (5675728401,5089)) (.l (5975064252,5368)) (.l (5736925623,5256))))
        (.n (.n (.l (3623974108,5185)) (.l (3686177382,5169)) (.l (3510313499,4981))) (.n (.l (3285299361,4997)) (.l (3299851606,5039)) (.l (3210079963,4992))) (.n (.l (4271301969,5231)) (.l (3976245986,5106)) (.l (4118623537,5149))))))
    (.n
      (.n
        (.n (.n (.l (2552563936,4720)) (.l (2384449790,4647)) (.l (2867559265,4956))) (.n (.l (2816168980,4898)) (.l (2943205400,4897)) (.l (3658654440,5259))) (.n (.l (2924585177,4978)) (.l (3160446396,5084)) (.l (2831160737,4905))))
        (.n (.n (.l (4926904293,5197)) (.l (4927981429,5187)) (.l (4938699245,5157))) (.n (.l (5621141476,5347)) (.l (5950684780,5462)) (.l (5281438567,5217))) (.n (.l (6176015972,5442)) (.l (6167472383,5315)) (.l (7007617235,5514))))
        (.n (.n (.l (3359767361,5018)) (.l (4308074427,5204)) (.l (3967717459,5171))) (.n (.l (2758487894,5024)) (.l (3141247023,4914)) (.l (3085551935,4984))) (.n (.l (4812378598,5259)) (.l (4943234215,5420)) (.l (4858262925,5223)))))
      (.n
        (.n (.n (.l (700311738,4508)) (.l (687417630,4602)) (.l (669146531,4405))) (.n (.l (895762459,4555)) (.l (855100816,4337)) (.l (989104737,4112))) (.n (.l (705119074,4519)) (.l (620715439,4201)) (.l (733733759,4254))))
        (.n (.n (.l (1651560942,5022)) (.l (1366850358,4622)) (.l (1495041486,4904))) (.n (.l (2237388354,5146)) (.l (1648703133,4909)) (.l (1462270235,4921))) (.n (.l (924628600,4607)) (.l (1091640922,4539)) (.l (1054575008,4650))))
        (.n (.n (.l (1448642893,4610)) (.l (1232651217,3925)) (.l (1337627843,4262))) (.n (.l (832096805,4326)) (.l (901549206,4701)) (.l (745143941,4567))) (.n (.l (866708950,4625)) (.l (924842575,4271)) (.l (699144801,3923)))))
      (.n
        (.n (.n (.l (1144786614,4490)) (.l (1139824564,4657)) (.l (1368067894,4916))) (.n (.l (1549154217,5000)) (.l (1321596903,4847)) (.l (1196245177,4935))) (.n (.l (2143486695,4844)) (.l (2121339213,4896)) (.l (1581040236,4689))))
        (.n (.n (.l (7122538103,5339)) (.l (7767157126,5576)) (.l (7249872297,5429))) (.n (.l (4394155894,5302)) (.l (3791118504,5205)) (.l (4420059965,5154))) (.n (.l (4459444304,5241)) (.l (5374908069,5385)) (.l (5889061558,5506))))
        (.n (.n (.l (7985122043,5531)) (.l (6285921982,5286)) (.l (5437210918,5231))) (.n (.l (1857301023,5116)) (.l (2042788275,5038)) (.l (2261110913,5073))) (.n (.l (3082286538,5215)) (.l (6342275064,5563)) (.l (4505093979,5539))))))

private def cert7_915_pyth : TriNodeB29 (ℕ × ℕ) :=
  .n (.n cert7_915_pyth_00 cert7_915_pyth_01 cert7_915_pyth_02) (.n cert7_915_pyth_10 cert7_915_pyth_11 cert7_915_pyth_12) (.n cert7_915_pyth_20 cert7_915_pyth_21 cert7_915_pyth_22)



/-! ============================================================================================
    §8. Certified `decide` Checkers & Public Theorems 6, 7, and 8 (Master Unification!)
    ============================================================================================ -/

private def check4_850_step_b29 (u : ℕ) : Bool :=
  if u % 3 == 0 then true else
  let du := lookup4B29 cert4_850 u
  let dd := lookup4B29 cert4_850 ((2 * u) % 81)
  let actTerm :=
    if u % 9 == 2 || u % 9 == 8 then
      let b := ((2 * u - 1) / 3) % 27
      141148 * lookup4B29 cert4_850 b * lookup4B29 cert4_850 (b + 27) * lookup4B29 cert4_850 (b + 54)
    else 0
  decide (0 < du) && decide (1005 * 100000 * du ^ 3 ≤ 1000 * (55478 * dd ^ 3 + actTerm))

private def check5_900_step_b29 (u : ℕ) : Bool :=
  if u % 3 == 0 then true else
  let du := lookup5B29 cert5_900 u
  let dd := lookup5B29 cert5_900 ((2 * u) % 243)
  let actTerm :=
    if u % 9 == 2 || u % 9 == 8 then
      let b := ((2 * u - 1) / 3) % 81
      144039 * lookup5B29 cert5_900 b * lookup5B29 cert5_900 (b + 81) * lookup5B29 cert5_900 (b + 162)
    else 0
  decide (0 < du) && decide (100004 * 100000 * du ^ 3 ≤ 100000 * (53588 * dd ^ 3 + actTerm))

private def check7_930_step_b29 (u : ℕ) : Bool :=
  if u % 3 == 0 then true else
  let du := lookup7B29 cert7_930 u
  let dd := lookup7B29 cert7_930 ((2 * u) % 2187)
  let actTerm :=
    if u % 9 == 2 || u % 9 == 8 then
      let b := ((2 * u - 1) / 3) % 729
      145802 * lookup7B29 cert7_930 b * lookup7B29 cert7_930 (b + 729) * lookup7B29 cert7_930 (b + 1458)
    else 0
  decide (0 < du) && decide (10002 * 100000 * du ^ 3 ≤ 10000 * (52485 * dd ^ 3 + actTerm))

private def check7_915_pyth_step_b29 (v : ℕ) : Bool :=
  if v % 3 == 0 then true else
  let u1 := if v % 2 == 0 then v / 2 else (v + 2187) / 2
  let s3 := (3 * v + 1) % 2187
  let u2 := if s3 % 2 == 0 then s3 / 2 else (s3 + 2187) / 2
  let cpv := lookup7PairB29 cert7_915_pyth v
  let cp1 := lookup7PairB29 cert7_915_pyth u1
  let cp2 := lookup7PairB29 cert7_915_pyth u2
  let cv := cpv.1; let pv := cpv.2
  let c1 := cp1.1; let p1 := cp1.2
  let c2 := cp2.1; let p2 := cp2.2
  let q2 := 36000000
  let d1 := q2 + p1 * p1
  let d2 := q2 + p2 * p2
  let t1 := q2 - p1 * p1
  let r2 := 12000 * p2
  let inactOk := if v % 9 == 2 || v % 9 == 8 then true else decide (pv == 0)
  decide (1 ≤ cv) && decide (pv < 6000) && decide (p1 < 6000) && decide (p2 < 6000) && inactOk &&
    decide (3 * c1 * t1 ^ 3 * 137317 * d2 ^ 3 * 100000 + c2 * r2 ^ 3 * 83069 * d1 ^ 3 * 100000 ≤
      3 * 99995 * 100000 * cv * d1 ^ 3 * d2 ^ 3)

private lemma check4_850_all_b29 : all81B29 check4_850_step_b29 0 = true := by decide

private lemma check5_900_all_b29 : all243B29 check5_900_step_b29 0 = true := by decide

private lemma check7_930_all_b29 : all2187B29 check7_930_step_b29 = true := by decide

private lemma check7_915_pyth_all_b29 : all2187B29 check7_915_pyth_step_b29 = true := by decide

/-- **Theorem 6 (`[LS3A]` — Zero-Bellman 1-Step `P_B` Doob-`h` Pure-`ℕ` Cubed Certifications at
`γ = 17/20 = 0.850` (`54` states, `L = 4`) & `γ = 9/10 = 0.900` (`162` states, `L = 5` — `3×`
Smaller Than Batch 28!))**:
1. **`L = 4` (`54` single integers, `γ = 17/20 = 0.850`)**: Certifies
   `bellmanOp 4 (17/20) geomMean3 y u ≥ (1005/1000) * y u` and unconditionally proves exponential
   `L^q` blowup `kappaQ k q p ≥ C^{-(q-1)} · (r^{q-1})^{k-4}` for ALL `k ≥ 4, q > 1, KLFeasible3 k (17/20) p`!
2. **`L = 5` (`162` single integers, `γ = 9/10 = 0.900`)**: Certifies
   `bellmanOp 5 (9/10) geomMean3 y u ≥ (100004/100000) * y u` and unconditionally proves exponential
   `L^q` blowup `kappaQ k q p ≥ C^{-(q-1)} · (r^{q-1})^{k-5}` for ALL `k ≥ 5, q > 1, KLFeasible3 k (9/10) p`! -/
theorem formal_zero_bellman_doob_h_cubed_certs_at_850_in_54_states_and_900_in_162_states :
    (∃ y : ℕ → ℝ, (∀ u ∈ U3 4, 0 < y u) ∧
      (∀ u ∈ U3 4, (1005 / 1000 : ℝ) * y u ≤ bellmanOp 4 ((17 : ℝ) / 20) geomMean3 y u) ∧
      ∃ s : ℝ, 0 < s ∧ ∃ C : ℝ, 0 < C ∧ ∃ r : ℝ, 1 < r ∧
        (∀ k : ℕ, 4 ≤ k →
          (1 / ((U3 k).card : ℝ)) * ∑ u ∈ U3 k, (gVec k ((17 : ℝ) / 20) u) ^ (-s) ≤
            C * (r⁻¹) ^ (k - 4)) ∧
        (∀ (k : ℕ) (q : ℝ) (p : ℕ → ℝ), 4 ≤ k → 1 < q → KLFeasible3 k ((17 : ℝ) / 20) p →
          C ^ (-(q - 1)) * (r ^ (q - 1)) ^ (k - 4) ≤ kappaQ k q p)) ∧
    (∃ y : ℕ → ℝ, (∀ u ∈ U3 5, 0 < y u) ∧
      (∀ u ∈ U3 5, (100004 / 100000 : ℝ) * y u ≤ bellmanOp 5 ((9 : ℝ) / 10) geomMean3 y u) ∧
      ∃ s : ℝ, 0 < s ∧ ∃ C : ℝ, 0 < C ∧ ∃ r : ℝ, 1 < r ∧
        (∀ k : ℕ, 5 ≤ k →
          (1 / ((U3 k).card : ℝ)) * ∑ u ∈ U3 k, (gVec k ((9 : ℝ) / 10) u) ^ (-s) ≤
            C * (r⁻¹) ^ (k - 5)) ∧
        (∀ (k : ℕ) (q : ℝ) (p : ℕ → ℝ), 5 ≤ k → 1 < q → KLFeasible3 k ((9 : ℝ) / 10) p →
          C ^ (-(q - 1)) * (r ^ (q - 1)) ^ (k - 5) ≤ kappaQ k q p)) := by
  constructor
  · -- L = 4, γ = 17/20 = 0.850
    have hW2 : (55478 : ℝ) / 100000 ≤ (2 : ℝ) ^ (-((17 : ℝ) / 20)) := by
      have hnat : 55478 ^ 20 * 2 ^ 17 ≤ 100000 ^ 20 := by decide
      simpa using rat_le_two_neg_rpow_b29 (c := 55478) (d := 100000) (p := 17) (q := 20)
        (by omega) (by omega) hnat
    have hW32 : (141148 : ℝ) / 100000 ≤ ((3 : ℝ) / 2) ^ ((17 : ℝ) / 20) := by
      have hnat : 141148 ^ 20 * 2 ^ 17 ≤ 100000 ^ 20 * 3 ^ 17 := by decide
      simpa using rat_le_pow_bound_b29 (a := 3) (b := 2) (c := 141148) (d := 100000) (p := 17) (q := 20)
        (by omega) (by omega) (by omega) hnat
    let y : ℕ → ℝ := fun u => (lookup4B29 cert4_850 u : ℝ) ^ (3 : ℕ)
    have hy_pos : ∀ u ∈ U3 4, 0 < y u := by
      intro u hu
      have huU := mem_U3_iff_b29.1 hu
      have hchk := all81B29_spec check4_850_all_b29 (Nat.zero_le u) (by norm_num at huU ⊢; exact huU.1)
      unfold check4_850_step_b29 at hchk
      have h3 : (u % 3 == 0) = false := beq_false_of_ne huU.2
      simp only [h3, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hchk
      exact pow_pos (Nat.cast_pos.2 hchk.1) 3
    have hy_bell : ∀ u ∈ U3 4, (1005 / 1000 : ℝ) * y u ≤ bellmanOp 4 ((17 : ℝ) / 20) geomMean3 y u := by
      intro u hu
      have huU := mem_U3_iff_b29.1 hu
      have hchk := all81B29_spec check4_850_all_b29 (Nat.zero_le u) (by norm_num at huU ⊢; exact huU.1)
      unfold check4_850_step_b29 at hchk
      have h3 : (u % 3 == 0) = false := beq_false_of_ne huU.2
      simp only [h3, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hchk
      have hnat : 1005 * 100000 * (lookup4B29 cert4_850 u) ^ 3 ≤
          1000 * (55478 * (lookup4B29 cert4_850 (dbl3 4 u)) ^ 3 +
            if u % 9 = 2 ∨ u % 9 = 8 then
              141148 * lookup4B29 cert4_850 (oddLift3 4 u 0) *
                lookup4B29 cert4_850 (oddLift3 4 u 1) * lookup4B29 cert4_850 (oddLift3 4 u 2)
            else 0) := by
        have hstep := hchk.2
        unfold dbl3 oddLift3 oddBase3
        by_cases hact : u % 9 = 2 ∨ u % 9 = 8
        · have hb : (u % 9 == 2 || u % 9 == 8) = true := by
            rcases hact with h | h <;> simp [h]
          simp only [hb, hact, ↓reduceIte] at hstep ⊢
          simpa using hstep
        · have hb : (u % 9 == 2 || u % 9 == 8) = false := by
            cases h1 : (u % 9 == 2)
            · cases h2 : (u % 9 == 8)
              · rfl
              · exfalso; exact hact (Or.inr (beq_iff_eq.1 h2))
            · exfalso; exact hact (Or.inl (beq_iff_eq.1 h1))
          simp only [hb, hact, ↓reduceIte] at hstep ⊢
          simpa using hstep
      simpa [y] using cubed_geomMean3_step_real_b29 (L := 4) (W2 := 55478) (W32 := 141148)
        (Wden := 100000) (lamN := 1005) (lamD := 1000) (γ := (17 : ℝ) / 20)
        (by omega) (by omega) hW2 hW32 hnat
    exact ⟨y, hy_pos, hy_bell,
      primal_geomMean_to_kappaQ_b29 (L := 4) (by omega) ((17 : ℝ) / 20) (1005 / 1000) (by norm_num)
        hy_pos hy_bell⟩
  · -- L = 5, γ = 9/10 = 0.900
    have hW2 : (53588 : ℝ) / 100000 ≤ (2 : ℝ) ^ (-((9 : ℝ) / 10)) := by
      have hnat : 53588 ^ 10 * 2 ^ 9 ≤ 100000 ^ 10 := by decide
      simpa using rat_le_two_neg_rpow_b29 (c := 53588) (d := 100000) (p := 9) (q := 10)
        (by omega) (by omega) hnat
    have hW32 : (144039 : ℝ) / 100000 ≤ ((3 : ℝ) / 2) ^ ((9 : ℝ) / 10) := by
      have hnat : 144039 ^ 10 * 2 ^ 9 ≤ 100000 ^ 10 * 3 ^ 9 := by decide
      simpa using rat_le_pow_bound_b29 (a := 3) (b := 2) (c := 144039) (d := 100000) (p := 9) (q := 10)
        (by omega) (by omega) (by omega) hnat
    let y : ℕ → ℝ := fun u => (lookup5B29 cert5_900 u : ℝ) ^ (3 : ℕ)
    have hy_pos : ∀ u ∈ U3 5, 0 < y u := by
      intro u hu
      have huU := mem_U3_iff_b29.1 hu
      have hchk := all243B29_spec check5_900_all_b29 (Nat.zero_le u) (by norm_num at huU ⊢; exact huU.1)
      unfold check5_900_step_b29 at hchk
      have h3 : (u % 3 == 0) = false := beq_false_of_ne huU.2
      simp only [h3, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hchk
      exact pow_pos (Nat.cast_pos.2 hchk.1) 3
    have hy_bell : ∀ u ∈ U3 5, (100004 / 100000 : ℝ) * y u ≤ bellmanOp 5 ((9 : ℝ) / 10) geomMean3 y u := by
      intro u hu
      have huU := mem_U3_iff_b29.1 hu
      have hchk := all243B29_spec check5_900_all_b29 (Nat.zero_le u) (by norm_num at huU ⊢; exact huU.1)
      unfold check5_900_step_b29 at hchk
      have h3 : (u % 3 == 0) = false := beq_false_of_ne huU.2
      simp only [h3, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hchk
      have hnat : 100004 * 100000 * (lookup5B29 cert5_900 u) ^ 3 ≤
          100000 * (53588 * (lookup5B29 cert5_900 (dbl3 5 u)) ^ 3 +
            if u % 9 = 2 ∨ u % 9 = 8 then
              144039 * lookup5B29 cert5_900 (oddLift3 5 u 0) *
                lookup5B29 cert5_900 (oddLift3 5 u 1) * lookup5B29 cert5_900 (oddLift3 5 u 2)
            else 0) := by
        have hstep := hchk.2
        unfold dbl3 oddLift3 oddBase3
        by_cases hact : u % 9 = 2 ∨ u % 9 = 8
        · have hb : (u % 9 == 2 || u % 9 == 8) = true := by
            rcases hact with h | h <;> simp [h]
          simp only [hb, hact, ↓reduceIte] at hstep ⊢
          simpa using hstep
        · have hb : (u % 9 == 2 || u % 9 == 8) = false := by
            cases h1 : (u % 9 == 2)
            · cases h2 : (u % 9 == 8)
              · rfl
              · exfalso; exact hact (Or.inr (beq_iff_eq.1 h2))
            · exfalso; exact hact (Or.inl (beq_iff_eq.1 h1))
          simp only [hb, hact, ↓reduceIte] at hstep ⊢
          simpa using hstep
      simpa [y] using cubed_geomMean3_step_real_b29 (L := 5) (W2 := 53588) (W32 := 144039)
        (Wden := 100000) (lamN := 100004) (lamD := 100000) (γ := (9 : ℝ) / 10)
        (by omega) (by omega) hW2 hW32 hnat
    exact ⟨y, hy_pos, hy_bell,
      primal_geomMean_to_kappaQ_b29 (L := 5) (by omega) ((9 : ℝ) / 10) (100004 / 100000) (by norm_num)
        hy_pos hy_bell⟩

/-- **Theorem 7 (`[LP3B]` + `[LS3A]`/`[LS3B]` — ALL-TIME WORLD RECORD `L = 7` (`1,458`-State)
Dual Certifications Shattering KL `0.84` at `γ = 183/200 = 0.915` (`s = 1/2` Explicit) AND
`γ = 93/100 = 0.930` (`+0.090` ABOVE KL `0.84`!))**:
1. **`[LP3B]` Explicit `s = 1/2` Pythagorean Cert at `γ = 183/200 = 0.915` (`+0.075` above KL `0.84`)**:
   Certifies `ρ = 99995/100000 < 1` in `1,458` exact integer pairs, proving explicit `s = 1/2`
   exponential decay `E[(gVec k (183/200))^{-1/2}] ≤ C · (99995/100000)^{k-7}` AND
   `kappaQ k q p ≥ C' · ((100000/99995)^{q-1})^{k-7}` for ALL `k ≥ 7, q > 1, KLFeasible3 k (183/200) p`!
2. **NEW ALL-TIME FORMALIZED WORLD RECORD `γ = 93/100 = 0.930` (`+0.090` ABOVE KL `0.84`!)**:
   Certifies `bellmanOp 7 (93/100) geomMean3 y u ≥ (10002/10000) * y u` in ONLY `1,458` single
   integers (`c = d^3`, `2`-step `P_B` Newton, ZERO `θ`/`p` arrays!), and unconditionally proves
   `∃ s > 0, ∃ C > 0, ∃ r > 1` forcing `E[(gVec k (93/100))^{-s}] ≤ C · (r⁻¹)^{k-7}` AND
   `kappaQ k q p ≥ C^{-(q-1)} · (r^{q-1})^{k-7}` for ALL `k ≥ 7, q > 1, KLFeasible3 k (93/100) p`! -/
theorem formal_world_record_L7_shattering_kl84_at_915_shalf_and_930_geom_mean :
    (∃ C : ℝ, 0 < C ∧ ∃ C' : ℝ, 0 < C' ∧
      (∀ k : ℕ, 7 ≤ k →
        (1 / ((U3 k).card : ℝ)) * ∑ u ∈ U3 k, (gVec k ((183 : ℝ) / 200) u) ^ (-(1 : ℝ) / 2) ≤
          C * ((99995 : ℝ) / 100000) ^ (k - 7)) ∧
      (∀ (k : ℕ) (q : ℝ) (p : ℕ → ℝ), 7 ≤ k → 1 < q → KLFeasible3 k ((183 : ℝ) / 200) p →
        C' ^ (q - 1) * (((99995 : ℝ) / 100000) ^ (-(q - 1))) ^ (k - 7) ≤ kappaQ k q p)) ∧
    (∃ y : ℕ → ℝ, (∀ u ∈ U3 7, 0 < y u) ∧
      (∀ u ∈ U3 7, (10002 / 10000 : ℝ) * y u ≤ bellmanOp 7 ((93 : ℝ) / 100) geomMean3 y u) ∧
      ∃ s : ℝ, 0 < s ∧ ∃ C : ℝ, 0 < C ∧ ∃ r : ℝ, 1 < r ∧
        (∀ k : ℕ, 7 ≤ k →
          (1 / ((U3 k).card : ℝ)) * ∑ u ∈ U3 k, (gVec k ((93 : ℝ) / 100) u) ^ (-s) ≤
            C * (r⁻¹) ^ (k - 7)) ∧
        (∀ (k : ℕ) (q : ℝ) (p : ℕ → ℝ), 7 ≤ k → 1 < q → KLFeasible3 k ((93 : ℝ) / 100) p →
          C ^ (-(q - 1)) * (r ^ (q - 1)) ^ (k - 7) ≤ kappaQ k q p)) := by
  constructor
  · -- Part 1: [LP3B] L = 7, γ = 183/200 = 0.915, explicit s = 1/2 Pythagorean cert!
    have hW2_nat : 2 ^ 183 * ((100000 ^ 200) ^ 2) ≤ 1 ^ 183 * ((137317 ^ 200) ^ 2) := by decide
    have hW32_nat : 2 ^ 183 * ((100000 ^ 200) ^ 2) ≤ 3 ^ 183 * ((83069 ^ 200) ^ 2) := by decide
    have hW2 : (2 : ℝ) ^ ((1 : ℝ) / 2 * ((183 : ℝ) / 200)) ≤ 137317 / 100000 := by
      have hnat : 2 ^ 183 * 100000 ^ 400 ≤ 1 ^ 183 * 137317 ^ 400 := by
        have e1 : 100000 ^ 400 = (100000 ^ 200) ^ 2 := by rw [← pow_mul]
        have e2 : 137317 ^ 400 = (137317 ^ 200) ^ 2 := by rw [← pow_mul]
        rw [e1, e2]; exact hW2_nat
      have h := pow_le_rat_bound_b29 (a := 2) (b := 1) (c := 137317) (d := 100000) (p := 183) (q := 400)
        (by omega) (by omega) (by omega) hnat
      have heq : ((1 : ℝ) / 2) * ((183 : ℝ) / 200) = (183 : ℝ) / 400 := by ring
      rw [heq]; simpa using h
    have hW32 : ((2 : ℝ) / 3) ^ ((1 : ℝ) / 2 * ((183 : ℝ) / 200)) ≤ 83069 / 100000 := by
      have hnat : 2 ^ 183 * 100000 ^ 400 ≤ 3 ^ 183 * 83069 ^ 400 := by
        have e1 : 100000 ^ 400 = (100000 ^ 200) ^ 2 := by rw [← pow_mul]
        have e2 : 83069 ^ 400 = (83069 ^ 200) ^ 2 := by rw [← pow_mul]
        rw [e1, e2]; exact hW32_nat
      have h := pow_le_rat_bound_b29 (a := 2) (b := 3) (c := 83069) (d := 100000) (p := 183) (q := 400)
        (by omega) (by omega) (by omega) hnat
      have heq : ((1 : ℝ) / 2) * ((183 : ℝ) / 200) = (183 : ℝ) / 400 := by ring
      rw [heq]; simpa using h
    let cF : ℕ → ℝ := fun u => ((lookup7PairB29 cert7_915_pyth u).1 : ℝ)
    let tF : ℕ → ℝ := fun u =>
      let p := ((lookup7PairB29 cert7_915_pyth u).2 : ℝ)
      ((6000 : ℝ) ^ 2 - p ^ 2) / ((6000 : ℝ) ^ 2 + p ^ 2)
    let rF : ℕ → ℝ := fun u =>
      let p := ((lookup7PairB29 cert7_915_pyth u).2 : ℝ)
      (2 * p * 6000) / ((6000 : ℝ) ^ 2 + p ^ 2)
    let θF : ℕ → ℝ := fun u => (tF u) ^ (2 : ℕ)
    have h1mθ : ∀ u : ℕ, 1 - θF u = (rF u) ^ (2 : ℕ) := by
      intro u
      dsimp only [θF, tF, rF]
      set p := ((lookup7PairB29 cert7_915_pyth u).2 : ℝ)
      have hden : (0 : ℝ) < (6000 : ℝ) ^ 2 + p ^ 2 := by positivity
      field_simp [ne_of_gt hden]; ring
    have hc_lb : ∀ v ∈ U3 7, (1 : ℝ) ≤ cF v := by
      intro v hv
      have hvU := mem_U3_iff_b29.1 hv
      have hchk := all2187B29_spec check7_915_pyth_all_b29 (by norm_num at hvU ⊢; exact hvU.1)
      unfold check7_915_pyth_step_b29 at hchk
      have h3 : (v % 3 == 0) = false := beq_false_of_ne hvU.2
      simp only [h3, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hchk
      dsimp only [cF]
      exact_mod_cast hchk.1.1.1.1.1
    have hθ_rng : ∀ u ∈ U3 7, 0 ≤ θF u ∧ θF u ≤ 1 := by
      intro u _
      refine ⟨sq_nonneg _, ?_⟩
      have h := h1mθ u
      nlinarith [sq_nonneg (rF u)]
    have hθ_out : ∀ u ∈ U3 7, ¬ (u % 9 = 2 ∨ u % 9 = 8) → θF u = 1 := by
      intro u hu hnot
      have huU := mem_U3_iff_b29.1 hu
      have hchk := all2187B29_spec check7_915_pyth_all_b29 (by norm_num at huU ⊢; exact huU.1)
      unfold check7_915_pyth_step_b29 at hchk
      have h3 : (u % 3 == 0) = false := beq_false_of_ne huU.2
      have hb : (u % 9 == 2 || u % 9 == 8) = false := by
        cases h1 : (u % 9 == 2)
        · cases h2 : (u % 9 == 8)
          · rfl
          · exfalso; exact hnot (Or.inr (beq_iff_eq.1 h2))
        · exfalso; exact hnot (Or.inl (beq_iff_eq.1 h1))
      simp only [h3, hb, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
        beq_iff_eq] at hchk
      have hp0 : (lookup7PairB29 cert7_915_pyth u).2 = 0 := hchk.1.2
      dsimp only [θF, tF]; rw [hp0]; norm_num
    have hcert : ∀ v ∈ U3 7,
        cF (half3 7 v) * (θF (half3 7 v)) ^ ((1 : ℝ) + 1 / 2) *
            (2 : ℝ) ^ ((1 : ℝ) / 2 * ((183 : ℝ) / 200)) +
          (1 / 3 : ℝ) * cF (parentAct3 7 v) * (1 - θF (parentAct3 7 v)) ^ ((1 : ℝ) + 1 / 2) *
            ((2 : ℝ) / 3) ^ ((1 : ℝ) / 2 * ((183 : ℝ) / 200)) ≤
          ((99995 : ℝ) / 100000) * cF v := by
      intro v hv
      have hvU := mem_U3_iff_b29.1 hv
      have hchk := all2187B29_spec check7_915_pyth_all_b29 (by norm_num at hvU ⊢; exact hvU.1)
      unfold check7_915_pyth_step_b29 at hchk
      have h3 : (v % 3 == 0) = false := beq_false_of_ne hvU.2
      simp only [h3, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hchk
      have hp1_lt : (lookup7PairB29 cert7_915_pyth (half3 7 v)).2 < 6000 := by
        have h := hchk.1.1.1.2
        unfold half3 halfModOdd; simpa using h
      have hp2_lt : (lookup7PairB29 cert7_915_pyth (parentAct3 7 v)).2 < 6000 := by
        have h := hchk.1.1.2
        unfold parentAct3 half3 halfModOdd; simpa using h
      have ht1_nn : 0 ≤ tF (half3 7 v) := by
        dsimp only [tF]
        have hpR : ((lookup7PairB29 cert7_915_pyth (half3 7 v)).2 : ℝ) < 6000 := by
          exact_mod_cast hp1_lt
        refine div_nonneg ?_ (by positivity)
        nlinarith
      have hr2_nn : 0 ≤ rF (parentAct3 7 v) := by dsimp only [rF]; positivity
      have hθ1_pow : (θF (half3 7 v)) ^ ((1 : ℝ) + 1 / 2) = (tF (half3 7 v)) ^ (3 : ℕ) :=
        pythag_rpow_three_halves_b29 ht1_nn
      have hθ2_pow : (1 - θF (parentAct3 7 v)) ^ ((1 : ℝ) + 1 / 2) = (rF (parentAct3 7 v)) ^ (3 : ℕ) := by
        rw [h1mθ]; exact pythag_rpow_three_halves_b29 hr2_nn
      rw [hθ1_pow, hθ2_pow]
      have hstep_nat :
          3 * (lookup7PairB29 cert7_915_pyth (half3 7 v)).1 *
              (6000 * 6000 - (lookup7PairB29 cert7_915_pyth (half3 7 v)).2 *
                (lookup7PairB29 cert7_915_pyth (half3 7 v)).2) ^ 3 * 137317 *
              (6000 * 6000 + (lookup7PairB29 cert7_915_pyth (parentAct3 7 v)).2 *
                (lookup7PairB29 cert7_915_pyth (parentAct3 7 v)).2) ^ 3 * 100000 +
          (lookup7PairB29 cert7_915_pyth (parentAct3 7 v)).1 *
              (2 * (lookup7PairB29 cert7_915_pyth (parentAct3 7 v)).2 * 6000) ^ 3 * 83069 *
              (6000 * 6000 + (lookup7PairB29 cert7_915_pyth (half3 7 v)).2 *
                (lookup7PairB29 cert7_915_pyth (half3 7 v)).2) ^ 3 * 100000 ≤
          3 * 99995 * 100000 * (lookup7PairB29 cert7_915_pyth v).1 *
              (6000 * 6000 + (lookup7PairB29 cert7_915_pyth (half3 7 v)).2 *
                (lookup7PairB29 cert7_915_pyth (half3 7 v)).2) ^ 3 *
              (6000 * 6000 + (lookup7PairB29 cert7_915_pyth (parentAct3 7 v)).2 *
                (lookup7PairB29 cert7_915_pyth (parentAct3 7 v)).2) ^ 3 := by
        have h := hchk.2
        unfold parentAct3 half3 halfModOdd
        have hr2 : ∀ x : ℕ, 2 * x * 6000 = 12000 * x := fun x => by ring
        rw [hr2]
        simpa using h
      have hreal := pythag_cert_step_real_b29 (Q := 6000) (W2N := 137317) (W32N := 83069)
        (Wden := 100000) (ρN := 99995) (ρD := 100000)
        (by omega) (by omega) (by omega) hp1_lt hp2_lt hstep_nat
      dsimp only at hreal
      push_cast at hreal
      have ht1_le := mul_le_mul_of_nonneg_left hW2
        (mul_nonneg (Nat.cast_nonneg (lookup7PairB29 cert7_915_pyth (half3 7 v)).1) (pow_nonneg ht1_nn 3))
      have ht2_le := mul_le_mul_of_nonneg_left hW32
        (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3)
          (Nat.cast_nonneg (lookup7PairB29 cert7_915_pyth (parentAct3 7 v)).1)) (pow_nonneg hr2_nn 3))
      dsimp only [cF, tF, rF] at ht1_le ht2_le ⊢
      linarith
    have hmain := general_all_s_power_mean_bellman_contraction_and_ordering_continuum.2.2.1
      (L := 7) (by omega) ((183 : ℝ) / 200) ((1 : ℝ) / 2) ((99995 : ℝ) / 100000) (1 : ℝ)
      (by norm_num) (by norm_num) (by norm_num) hc_lb hθ_rng hθ_out hcert
    dsimp only at hmain
    set Φ := (1 / ((U3 7).card : ℝ)) * ∑ u ∈ U3 7, cF u * (gVec 7 ((183 : ℝ) / 200) u) ^ (-((1 : ℝ) / 2))
    refine ⟨Φ / 1, div_pos hmain.1 zero_lt_one, 1 / Φ, div_pos zero_lt_one hmain.1, ?_, ?_⟩
    · intro k hk
      simpa [show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring] using hmain.2.1 k hk
    · intro k q p hk hq hp
      exact hmain.2.2 k q p hk hq hp
  · -- Part 2: ALL-TIME WORLD RECORD L = 7, γ = 93/100 = 0.930 (+0.090 ABOVE KL 0.84!), geomMean3!
    have hW2 : (52485 : ℝ) / 100000 ≤ (2 : ℝ) ^ (-((93 : ℝ) / 100)) := by
      have hnat : 52485 ^ 100 * 2 ^ 93 ≤ 100000 ^ 100 := by decide
      simpa using rat_le_two_neg_rpow_b29 (c := 52485) (d := 100000) (p := 93) (q := 100)
        (by omega) (by omega) hnat
    have hW32 : (145802 : ℝ) / 100000 ≤ ((3 : ℝ) / 2) ^ ((93 : ℝ) / 100) := by
      have hnat : 145802 ^ 100 * 2 ^ 93 ≤ 100000 ^ 100 * 3 ^ 93 := by decide
      simpa using rat_le_pow_bound_b29 (a := 3) (b := 2) (c := 145802) (d := 100000) (p := 93) (q := 100)
        (by omega) (by omega) (by omega) hnat
    let y : ℕ → ℝ := fun u => (lookup7B29 cert7_930 u : ℝ) ^ (3 : ℕ)
    have hy_pos : ∀ u ∈ U3 7, 0 < y u := by
      intro u hu
      have huU := mem_U3_iff_b29.1 hu
      have hchk := all2187B29_spec check7_930_all_b29 (by norm_num at huU ⊢; exact huU.1)
      unfold check7_930_step_b29 at hchk
      have h3 : (u % 3 == 0) = false := beq_false_of_ne huU.2
      simp only [h3, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hchk
      exact pow_pos (Nat.cast_pos.2 hchk.1) 3
    have hy_bell : ∀ u ∈ U3 7, (10002 / 10000 : ℝ) * y u ≤ bellmanOp 7 ((93 : ℝ) / 100) geomMean3 y u := by
      intro u hu
      have huU := mem_U3_iff_b29.1 hu
      have hchk := all2187B29_spec check7_930_all_b29 (by norm_num at huU ⊢; exact huU.1)
      unfold check7_930_step_b29 at hchk
      have h3 : (u % 3 == 0) = false := beq_false_of_ne huU.2
      simp only [h3, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hchk
      have hnat : 10002 * 100000 * (lookup7B29 cert7_930 u) ^ 3 ≤
          10000 * (52485 * (lookup7B29 cert7_930 (dbl3 7 u)) ^ 3 +
            if u % 9 = 2 ∨ u % 9 = 8 then
              145802 * lookup7B29 cert7_930 (oddLift3 7 u 0) *
                lookup7B29 cert7_930 (oddLift3 7 u 1) * lookup7B29 cert7_930 (oddLift3 7 u 2)
            else 0) := by
        have hstep := hchk.2
        unfold dbl3 oddLift3 oddBase3
        by_cases hact : u % 9 = 2 ∨ u % 9 = 8
        · have hb : (u % 9 == 2 || u % 9 == 8) = true := by
            rcases hact with h | h <;> simp [h]
          simp only [hb, hact, ↓reduceIte] at hstep ⊢
          simpa using hstep
        · have hb : (u % 9 == 2 || u % 9 == 8) = false := by
            cases h1 : (u % 9 == 2)
            · cases h2 : (u % 9 == 8)
              · rfl
              · exfalso; exact hact (Or.inr (beq_iff_eq.1 h2))
            · exfalso; exact hact (Or.inl (beq_iff_eq.1 h1))
          simp only [hb, hact, ↓reduceIte] at hstep ⊢
          simpa using hstep
      simpa [y] using cubed_geomMean3_step_real_b29 (L := 7) (W2 := 52485) (W32 := 145802)
        (Wden := 100000) (lamN := 10002) (lamD := 10000) (γ := (93 : ℝ) / 100)
        (by omega) (by omega) hW2 hW32 hnat
    exact ⟨y, hy_pos, hy_bell,
      primal_geomMean_to_kappaQ_b29 (L := 7) (by omega) ((93 : ℝ) / 100) (10002 / 10000) (by norm_num)
        hy_pos hy_bell⟩

/-- **Theorem 8 (Batch 29 Master Unification — Exact Zero-Error `P_B` Log-Sum-Exp Doob-`h` Bridge,
Primal `geomMean3 → kappaQ` Blowup Bridge, All-`L ≥ 2` Formal Barriers `#40` & `#41`, Brutal
`5x + 1` Falsification, Zero-Bellman `54`/`162`-State Certs, and `L = 7` World Records at `0.915`
& `0.930`!)**. -/
theorem exact_zero_error_doob_h_bridge_barriers4041_5x1_falsification_and_930_record_master :
    (∀ {L : ℕ}, 2 ≤ L → ∀ (γ lam : ℝ), 1 < lam → ∀ {y : ℕ → ℝ},
      (∀ u ∈ U3 L, 0 < y u) →
      (∀ u ∈ U3 L, lam * y u ≤ bellmanOp L γ geomMean3 y u) →
      ∃ s : ℝ, 0 < s ∧ ∃ C : ℝ, 0 < C ∧ ∃ r : ℝ, 1 < r ∧
        (∀ k : ℕ, L ≤ k →
          (1 / ((U3 k).card : ℝ)) * ∑ u ∈ U3 k, (gVec k γ u) ^ (-s) ≤ C * (r⁻¹) ^ (k - L)) ∧
        (∀ (k : ℕ) (q : ℝ) (p : ℕ → ℝ), L ≤ k → 1 < q → KLFeasible3 k γ p →
          C ^ (-(q - 1)) * (r ^ (q - 1)) ^ (k - L) ≤ kappaQ k q p)) ∧
    (∀ {L : ℕ}, 2 ≤ L → ∀ (γ : ℝ), (21 : ℝ) / 25 ≤ γ → γ ≤ 1 → ∀ {z : ℕ → ℝ},
      (∀ u ∈ U3 L, 0 < z u) →
      (∀ u ∈ U3 L, bellmanOp L γ arithMean3 z u = h3 γ * z u) →
      bellmanOp L γ geomMean3 z (3 ^ L - 1) < z (3 ^ L - 1)) ∧
    (∀ {L : ℕ}, 2 ≤ L → ∀ (γ dbar : ℝ) {z φ : ℕ → ℝ},
      (∀ u ∈ U3 L, 0 < z u) →
      (∀ u ∈ U3 L, φ u - pbKernelOp L γ z φ u ≤ dbar - pbDefect L γ z u) →
      1 < h3 γ * Real.exp (-dbar) →
      ∃ s : ℝ, 0 < s ∧ ∃ C : ℝ, 0 < C ∧ ∃ r : ℝ, 1 < r ∧
        (∀ k : ℕ, L ≤ k →
          (1 / ((U3 k).card : ℝ)) * ∑ u ∈ U3 k, (gVec k γ u) ^ (-s) ≤ C * (r⁻¹) ^ (k - L)) ∧
        (∀ (k : ℕ) (q : ℝ) (p : ℕ → ℝ), L ≤ k → 1 < q → KLFeasible3 k γ p →
          C ^ (-(q - 1)) * (r ^ (q - 1)) ^ (k - L) ≤ kappaQ k q p)) ∧
    (1 < hGen 5 ((3 : ℝ) / 5) ∧
      ¬ ∃ y : ℕ → ℝ, (∀ u ∈ U5 2, 0 < y u) ∧
        ∀ u ∈ U5 2, y u ≤ bellmanOp5 2 ((3 : ℝ) / 5) geomMean5 y u) ∧
    (∃ s : ℝ, 0 < s ∧ ∃ C : ℝ, 0 < C ∧ ∃ r : ℝ, 1 < r ∧
      ∀ (k : ℕ) (q : ℝ) (p : ℕ → ℝ), 7 ≤ k → 1 < q → KLFeasible3 k ((93 : ℝ) / 100) p →
        C ^ (-(q - 1)) * (r ^ (q - 1)) ^ (k - 7) ≤ kappaQ k q p) := by
  refine ⟨primal_power_mean_and_geom_mean_bellman_to_unconditional_lq_blowup_bridge.2.2,
    fun hL γ hlo hhi _ hz heig =>
      (formal_barrier_40_all_L_analytic_minus_one_fixed_point_spike.2.2 hL γ hlo hhi hz heig).1,
    exact_zero_error_pb_log_sum_exp_doob_h_poisson_bridge.2.2,
    ⟨brutal_5x_plus_1_geom_mean_bellman_pass_at_45_vs_impossibility_at_60.2.1,
      brutal_5x_plus_1_geom_mean_bellman_pass_at_45_vs_impossibility_at_60.2.2.2.2⟩,
    ?_⟩
  rcases formal_world_record_L7_shattering_kl84_at_915_shalf_and_930_geom_mean.2 with
    ⟨_, _, _, s, hs, C, hC, r, hr, _, hkap⟩
  exact ⟨s, hs, C, hC, r, hr, hkap⟩

end

end ExactZeroErrorDoobHLogSumExpPoissonBridgeBarriers4041AndNinetyThreeHundredths
