module

public import Collatz.UniversalGrandKrasikovCollapseNonlinearBarrierAndAnalyticWallOneToWallTwoLqBridge
public import Collatz.UniversalAllSPowerMeanBellmanZeroLossRuelleDualityAndShatteredKrasikovLqBridge
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Phase 25 Pillar 3 (Batch 28 — `[LO1]` + `[LN3]` + `[LO3]`): Grand Exact Pointwise Wall-1 `≡` Wall-2
# Unification, Exact `3`-Adic Haar-Wavelet Bidiagonalization & `ρ_shell(γ) = 3^{γ+1}/(6 + 3^γ)`,
# `5`-Line Zero-Table Conditional Knockout, Formal Barriers `#37` & `#38` (`⟨2⟩`-Coherent Wave Packet),
# and Ultra-Compact Pure-Integer Pythagorean `54`-State (`0.845`) & `486`-State (`0.900`) Certificates

This module formalizes the crown-jewel unification of Wall 1 (Tao's Syracuse `3`-adic density) and
Wall 2 (Krasikov–Lagarias `3`-adic transfer operators), together with the complete Haar-wavelet
shell theory, Barriers `#37` & `#38`, and pure-integer Pythagorean certificates shattering KL `0.84`
all the way to `γ = 9 / 10 = 0.900`:

1. **`§1` (`[LO1]` — Grand Exact Pointwise Wall-1 `≡` Wall-2 Unification Theorem)**:
   - Proves Tao's Wall-1 Syracuse pushforward `syrStep N f` equals the exact infinite geometric
     `tsum` `∑' v : ℕ, if (2^(v+1) * u) % 3 = 1 then 3 * (1/2)^(v+1) * f (((2^(v+1) * u - 1)/3) % 3^(N-1)) else 0`.
   - Proves the exact `3`-line telescoping functional equation
     `syrDens N u - (1 / 2) * syrDens N (dbl3 N u) = (3 / 2) * 1_{u % 9 ∈ {2, 8}} * syrDens (N - 1) (oddBase3 N u)`
     for EVERY `N ≥ 2` and EVERY `u ∈ U_3(N)`.
   - Proves existence, martingale consistency, and UNIQUENESS of the mean-`1` right Perron
     eigenvector `perronZ γ N` of `Aunif3 N γ` for EVERY `N ≥ 2` and EVERY `γ : ℝ`.
   - Proves **EXACT ALL-`N ≥ 1` POINTWISE WALL-1 `≡` WALL-2 UNIFICATION**:
     `syrDens N u = (3 / 2) * perronZ 1 N u` (`∀ u ∈ U_3(N)`), `syrDens N u = 0` (`3 ∣ u`),
     `shellL2 N = (3 / 2) * l2SqU3 N (shellZ 1 N)` (`∀ N ≥ 2`), and `syrStep N f = liftOpR N 1 f`!

2. **`§2` (`[LN3A]` — Exact Orthogonal `3`-Adic Haar-Wavelet Bidiagonalization, Top-Trit Fiber
   Variance Law, & Parseval Shell Ratio `ρ_shell(γ)` vs `5x + 1` Falsification)**:
   - Proves exact orthogonal Parseval decomposition `l2SqU3 k f = l2SqU3 k (coarseProj k f) + fvarU3 k f`
     and multi-shell orthogonality `l2SqU3 N (perronZ γ N) = l2SqU3 1 (perronZ γ 1) + ∑_{j=2}^N l2SqU3 j (shellZ γ j)`.
   - Proves exact bidiagonalization `coarseProj (k+1) (Tgamma (k+1) γ f) = Aunif3 k γ f` and exact
     wavelet-shell recursion `shellZ γ j = liftOpR j γ (shellZ γ (j - 1))` (`∀ j ≥ 3`).
   - Proves the **Exact Top-Trit Fiber Variance Contraction Law**:
     `fvarU3 k (Z_k) = ((9 / 4)^γ / (3 * h_3(γ)^2))^{k - 2} * fvarU3 2 (Z_2)` (`∀ k ≥ 2, ∀ γ`).
   - Proves the **Exact Parseval Shell Ratio** `rhoShell 3 γ = 3^{γ+1} / (6 + 3^γ)` (`< 1` iff `γ < 1`,
     `= 1` at `γ = 1`) and **Mandatory `5x + 1` Falsification** (`rhoShell 5 (3 / 5) > 1`,
     `rhoShell 5 1 = 5 / 3 > 1`, `FVar_ratio^{(5)}(1) = 5 / 4 > 1`)!

3. **`§3` (`[LN3B]` + `[LO3B]` — `5`-Line Zero-Table Conditional Analytic Knockout & Formal
   Barriers `#37` & `#38`)**:
   - Proves the `5`-line sublevel-measure Hölder inequality `(1 - 1 / M)^q ≤ α^{q - 1} · kappaQ k q p`,
     the Zero-Table Conditional Analytic Knockout (`Z_k` tight away from `0` ⇒ `kappaQ k q p → +∞`
     for ALL `γ < 1, q > 1`), and exact discrete `2`-invariance zero-set dichotomy on `U_3(k)`.
   - Proves **FORMAL BARRIERS `#37` & `#38`** via explicit `⟨2⟩`-coherent wave packets
     `Ψ_{j, M} ∈ W_{j-1}`: for EVERY `k ≥ 1`, EVERY `γ : ℝ`, and EVERY `ε > 0`, for all sufficiently
     large `j`, `‖K_γ^{(j+k-1)} ⋯ K_γ^{(j)} Ψ‖_2 / ‖Ψ‖_2 ≥ ‖P_{k+1} Z_∞(γ)‖_2 / ‖P_1 Z_∞(γ)‖_2 - ε`,
     with strict excess `‖P_{k+1} Z_∞(γ)‖_2 / ‖P_1 Z_∞(γ)‖_2 ≥ ‖P_2 Z_∞(γ)‖_2 / ‖P_1 Z_∞(γ)‖_2 > 1`!

4. **`§4` (`[LN3D]` — Exact SOS Pythagorean `s = 1 / 2` Splitting + `54`-State `0.845` &
   `486`-State `0.900` Pure-Integer Certificates)**:
   - Proves the exact 1-line SOS polynomial identity yielding `(√(a+b))⁻¹ ≤ t³ (√a)⁻¹ + r³ (√b)⁻¹`
     (`t² + r² = 1`) with exact equality iff `√b · t = √a · r`.
   - Proves unconditional exponential `L^q` blowup (`∀ q > 1`, all `k ≥ L`) shattering KL `0.84`
     at **`γ = 169 / 200 = 0.845`** in JUST **`54` pure integers** (`L = 4`) AND at
     **`γ = 9 / 10 = 0.900`** (`+0.060` ABOVE KL `0.84`!) in JUST **`486` pure integers** (`L = 6`)!
-/

@[expose] public section

namespace GrandWallOneWallTwoUnificationHaarWaveletBarriers3738AndPythagoreanNineTenths

open BigOperators
open UniversalGrandKrasikovCollapseNonlinearBarrierAndAnalyticWallOneToWallTwoLqBridge
open UniversalAllSPowerMeanBellmanZeroLossRuelleDualityAndShatteredKrasikovLqBridge

/-! ============================================================================================
    §0. Compact Modular Arithmetic, `U_3(k)` Fibers, & Primitive-Root Helpers
    ============================================================================================ -/

private lemma pow_three_pos_b28 (k : ℕ) : 0 < 3 ^ k := Nat.pow_pos (by omega)

private lemma pow_three_succ_pred_b28 {k : ℕ} (hk : 1 ≤ k) : 3 ^ k = 3 * 3 ^ (k - 1) := by
  conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']

private lemma three_dvd_pow_three_b28 {k : ℕ} (hk : 1 ≤ k) : 3 ∣ 3 ^ k :=
  ⟨3 ^ (k - 1), pow_three_succ_pred_b28 hk⟩

private lemma nine_dvd_pow_three_b28 {k : ℕ} (hk : 2 ≤ k) : 9 ∣ 3 ^ k := by
  refine ⟨3 ^ (k - 2), ?_⟩
  calc 3 ^ k = 3 ^ (2 + (k - 2)) := by congr 1; omega
    _ = 3 ^ 2 * 3 ^ (k - 2) := pow_add 3 2 (k - 2)
    _ = 9 * 3 ^ (k - 2) := by norm_num

private lemma pow_three_mod_two_b28 (k : ℕ) : 3 ^ k % 2 = 1 := by
  induction k with
  | zero => rfl
  | succ m ih => rw [pow_succ, Nat.mul_mod, ih]

private lemma two_pow_mod_three_ne_zero_b28 (n : ℕ) : 2 ^ n % 3 ≠ 0 := by
  induction n with
  | zero => decide
  | succ m ih =>
    rw [pow_succ, Nat.mul_mod]
    have hlt : 2 ^ m % 3 < 3 := Nat.mod_lt _ (by omega)
    omega

private lemma mul_mod_three_ne_zero_b28 {a b : ℕ} (ha : a % 3 ≠ 0) (hb : b % 3 ≠ 0) :
    (a * b) % 3 ≠ 0 := by
  rw [Nat.mul_mod]
  have ha' : a % 3 = 1 ∨ a % 3 = 2 := by omega
  have hb' : b % 3 = 1 ∨ b % 3 = 2 := by omega
  rcases ha' with h1 | h1 <;> rcases hb' with h2 | h2 <;> simp [h1, h2]

private lemma mem_U3_iff_b28 {k u : ℕ} : u ∈ U3 k ↔ u < 3 ^ k ∧ u % 3 ≠ 0 := by
  simp [U3, Um]

private lemma mem_Act3_iff_b28 {k u : ℕ} :
    u ∈ Act3 k ↔ u < 3 ^ k ∧ (u % 9 = 2 ∨ u % 9 = 8) := by
  simp only [Act3, U3, Um, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨⟨hlt, _⟩, h9⟩; exact ⟨hlt, h9⟩
  · rintro ⟨hlt, h9⟩; exact ⟨⟨hlt, by omega⟩, h9⟩

private lemma card_U3_b28 {k : ℕ} (hk : 1 ≤ k) : (U3 k).card = 2 * 3 ^ (k - 1) := by
  have h3k : 3 ^ k = 3 * 3 ^ (k - 1) := pow_three_succ_pred_b28 hk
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
      · intro m hm
        simp only [Finset.mem_range] at hm
        refine ⟨3 * m, ?_, by omega⟩
        simp only [Finset.mem_filter, Finset.mem_range, not_not]
        rw [h3k]; omega
    simpa [Finset.card_range] using hbij
  rw [Finset.card_range, hzero] at hpart
  change ((Finset.range (3 ^ k)).filter (fun u => u % 3 ≠ 0)).card = 2 * 3 ^ (k - 1)
  omega

private lemma card_U3_pos_b28 {k : ℕ} (hk : 1 ≤ k) : 0 < (U3 k).card := by
  rw [card_U3_b28 hk]; exact Nat.mul_pos (by omega) (pow_three_pos_b28 _)

private lemma card_U3_pos_real_b28 {k : ℕ} (hk : 1 ≤ k) : (0 : ℝ) < ((U3 k).card : ℝ) := by
  exact_mod_cast card_U3_pos_b28 hk

private lemma dbl3_lt_b28 {k u : ℕ} : dbl3 k u < 3 ^ k :=
  Nat.mod_lt _ (pow_three_pos_b28 k)

private lemma mem_U3_dbl3_b28 {k u : ℕ} (hk : 1 ≤ k) (hu : u ∈ U3 k) : dbl3 k u ∈ U3 k := by
  rw [mem_U3_iff_b28] at hu ⊢
  unfold dbl3
  refine ⟨Nat.mod_lt _ (pow_three_pos_b28 k), ?_⟩
  rw [Nat.mod_mod_of_dvd _ (three_dvd_pow_three_b28 hk)]
  omega

private lemma half3_lt_b28 {k u : ℕ} (hu : u < 3 ^ k) : half3 k u < 3 ^ k := by
  unfold half3 halfModOdd
  split_ifs <;> omega

private lemma dbl3_half3_b28 {k u : ℕ} (hu : u < 3 ^ k) : dbl3 k (half3 k u) = u := by
  have hodd : 3 ^ k % 2 = 1 := pow_three_mod_two_b28 k
  unfold dbl3 half3 halfModOdd
  split_ifs with hev
  · have h2 : 2 * (u / 2) = u := by omega
    rw [h2, Nat.mod_eq_of_lt hu]
  · have h2 : 2 * ((u + 3 ^ k) / 2) = u + 3 ^ k := by omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hu]

private lemma half3_dbl3_b28 {k u : ℕ} (hu : u < 3 ^ k) : half3 k (dbl3 k u) = u := by
  have hodd : 3 ^ k % 2 = 1 := pow_three_mod_two_b28 k
  unfold half3 halfModOdd dbl3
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

private lemma mem_U3_half3_b28 {k u : ℕ} (hk : 1 ≤ k) (hu : u ∈ U3 k) : half3 k u ∈ U3 k := by
  rw [mem_U3_iff_b28] at hu ⊢
  refine ⟨half3_lt_b28 hu.1, ?_⟩
  intro hz
  have h1 := dbl3_half3_b28 hu.1
  have h2 : (2 * half3 k u) % 3 = u % 3 := by
    calc (2 * half3 k u) % 3
        = (dbl3 k (half3 k u)) % 3 := (Nat.mod_mod_of_dvd _ (three_dvd_pow_three_b28 hk)).symm
      _ = u % 3 := by rw [h1]
  have h3 : (2 * half3 k u) % 3 = 0 := by omega
  exact hu.2 (h2.symm.trans h3)

private lemma sum_U3_dbl3_b28 {α : Type*} [AddCommMonoid α] {k : ℕ} (hk : 1 ≤ k) (f : ℕ → α) :
    ∑ u ∈ U3 k, f (dbl3 k u) = ∑ v ∈ U3 k, f v := by
  refine Finset.sum_bij (fun u _ => dbl3 k u) ?_ ?_ ?_ ?_
  · intro u hu; exact mem_U3_dbl3_b28 hk hu
  · intro u1 hu1 u2 hu2 h
    have h1 := half3_dbl3_b28 (mem_U3_iff_b28.1 hu1).1
    have h2 := half3_dbl3_b28 (mem_U3_iff_b28.1 hu2).1
    rw [h] at h1; exact h1.symm.trans h2
  · intro v hv
    exact ⟨half3 k v, mem_U3_half3_b28 hk hv, dbl3_half3_b28 (mem_U3_iff_b28.1 hv).1⟩
  · intro _ _; rfl

private lemma sum_U3_fiber_b28 {α : Type*} [AddCommMonoid α] {k : ℕ} (hk : 2 ≤ k) (f : ℕ → α) :
    ∑ u ∈ U3 k, f u = ∑ v ∈ U3 (k - 1), ∑ j ∈ Finset.range 3, f (v + j * 3 ^ (k - 1)) := by
  have h3k : 3 ^ k = 3 * 3 ^ (k - 1) := pow_three_succ_pred_b28 (by omega)
  have h3d : 3 ∣ 3 ^ (k - 1) := three_dvd_pow_three_b28 (by omega)
  rw [← Finset.sum_product']
  refine Finset.sum_bij (fun u _ => (u % 3 ^ (k - 1), u / 3 ^ (k - 1))) ?_ ?_ ?_ ?_
  · intro u hu
    rw [mem_U3_iff_b28] at hu
    rw [Finset.mem_product, mem_U3_iff_b28, Finset.mem_range]
    refine ⟨⟨Nat.mod_lt _ (pow_three_pos_b28 _), ?_⟩, ?_⟩
    · rw [Nat.mod_mod_of_dvd _ h3d]; exact hu.2
    · exact Nat.div_lt_of_lt_mul (by rw [mul_comm, ← h3k]; exact hu.1)
  · intro u1 _ u2 _ h
    simp only [Prod.mk.injEq] at h
    have h1 := Nat.mod_add_div u1 (3 ^ (k - 1))
    have h2 := Nat.mod_add_div u2 (3 ^ (k - 1))
    rw [← h1, ← h2, h.1, h.2]
  · rintro ⟨v, j⟩ hvj
    rw [Finset.mem_product, mem_U3_iff_b28, Finset.mem_range] at hvj
    refine ⟨v + j * 3 ^ (k - 1), ?_, ?_⟩
    · rw [mem_U3_iff_b28]
      refine ⟨?_, ?_⟩
      · rw [h3k]
        calc v + j * 3 ^ (k - 1) < 3 ^ (k - 1) + j * 3 ^ (k - 1) := Nat.add_lt_add_right hvj.1.1 _
          _ ≤ 3 ^ (k - 1) + 2 * 3 ^ (k - 1) :=
              Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
          _ = 3 * 3 ^ (k - 1) := by ring
      · rcases h3d with ⟨q, hq⟩
        rw [hq, show v + j * (3 * q) = v + 3 * (j * q) by ring, Nat.add_mul_mod_self_left]
        exact hvj.1.2
    · simp only [Prod.mk.injEq]
      refine ⟨by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hvj.1.1], ?_⟩
      rw [Nat.add_mul_div_right _ _ (pow_three_pos_b28 _), Nat.div_eq_of_lt hvj.1.1, zero_add]
  · intro u _
    dsimp only
    have h := Nat.mod_add_div u (3 ^ (k - 1))
    rw [show u / 3 ^ (k - 1) * 3 ^ (k - 1) = 3 ^ (k - 1) * (u / 3 ^ (k - 1)) by ring, h]

private lemma oddBase3_mem_U3_b28 {k u : ℕ} (hk : 2 ≤ k) (hu : u ∈ Act3 k) :
    oddBase3 k u ∈ U3 (k - 1) := by
  have hu' := mem_Act3_iff_b28.1 hu
  rw [mem_U3_iff_b28]
  unfold oddBase3
  refine ⟨Nat.mod_lt _ (pow_three_pos_b28 _), ?_⟩
  rw [Nat.mod_mod_of_dvd _ (three_dvd_pow_three_b28 (by omega))]
  omega

private lemma oddLift3_mem_U3_b28 {k u j : ℕ} (hk : 2 ≤ k) (hu : u ∈ Act3 k) (hj : j < 3) :
    oddLift3 k u j ∈ U3 k := by
  have h3k : 3 ^ k = 3 * 3 ^ (k - 1) := pow_three_succ_pred_b28 (by omega)
  have h3d : 3 ∣ 3 ^ (k - 1) := three_dvd_pow_three_b28 (by omega)
  have hb := mem_U3_iff_b28.1 (oddBase3_mem_U3_b28 hk hu)
  rw [mem_U3_iff_b28]
  unfold oddLift3
  refine ⟨?_, ?_⟩
  · rw [h3k]
    calc oddBase3 k u + j * 3 ^ (k - 1)
        < 3 ^ (k - 1) + j * 3 ^ (k - 1) := Nat.add_lt_add_right hb.1 _
      _ ≤ 3 ^ (k - 1) + 2 * 3 ^ (k - 1) :=
          Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
      _ = 3 * 3 ^ (k - 1) := by ring
  · rcases h3d with ⟨q, hq⟩
    rw [hq, show oddBase3 k u + j * (3 * q) = oddBase3 k u + 3 * (j * q) by ring,
      Nat.add_mul_mod_self_left]
    exact hb.2

private lemma three_mul_oddBase3_add_one_mod_b28 {k u : ℕ} (hk : 2 ≤ k) (hu : u ∈ Act3 k) :
    (3 * oddBase3 k u + 1) % 3 ^ k = (2 * u) % 3 ^ k := by
  have hu' := mem_Act3_iff_b28.1 hu
  have h3k : 3 ^ k = 3 * 3 ^ (k - 1) := pow_three_succ_pred_b28 (by omega)
  have hdiv : 3 * ((2 * u - 1) / 3) = 2 * u - 1 := by omega
  have h1 : 1 ≤ 2 * u := by omega
  unfold oddBase3
  have hmod : 3 * (((2 * u - 1) / 3) % 3 ^ (k - 1)) = (2 * u - 1) % 3 ^ k := by
    rw [h3k, ← Nat.mul_mod_mul_left, hdiv]
  have hlt : (2 * u - 1) % 3 ^ k < 3 ^ k := Nat.mod_lt _ (pow_three_pos_b28 k)
  rw [hmod]
  have hstep : ((2 * u - 1) % 3 ^ k + 1) % 3 ^ k = ((2 * u - 1) + 1) % 3 ^ k := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  rw [hstep, show 2 * u - 1 + 1 = 2 * u by omega]

private lemma parentAct3_mem_Act3_b28 {k v : ℕ} (hk : 2 ≤ k) (hv : v ∈ U3 k) :
    parentAct3 k v ∈ Act3 k := by
  have hv' := mem_U3_iff_b28.1 hv
  have hmod_lt : (3 * v + 1) % 3 ^ k < 3 ^ k := Nat.mod_lt _ (pow_three_pos_b28 k)
  have h2p : (2 * parentAct3 k v) % 3 ^ k = (3 * v + 1) % 3 ^ k := by
    have h := dbl3_half3_b28 hmod_lt
    exact h
  have h9d : 9 ∣ 3 ^ k := nine_dvd_pow_three_b28 hk
  have h2p9 : (2 * parentAct3 k v) % 9 = (3 * v + 1) % 9 := by
    calc (2 * parentAct3 k v) % 9
        = ((2 * parentAct3 k v) % 3 ^ k) % 9 := (Nat.mod_mod_of_dvd _ h9d).symm
      _ = ((3 * v + 1) % 3 ^ k) % 9 := by rw [h2p]
      _ = (3 * v + 1) % 9 := Nat.mod_mod_of_dvd _ h9d
  rw [mem_Act3_iff_b28]
  refine ⟨half3_lt_b28 hmod_lt, ?_⟩
  have hv3 := hv'.2
  omega

private lemma sum_Act3_oddBase3_b28 {α : Type*} [AddCommMonoid α] {k : ℕ} (hk : 2 ≤ k) (f : ℕ → α) :
    ∑ u ∈ Act3 k, f (oddBase3 k u) = ∑ v ∈ U3 (k - 1), f v := by
  have h3k : 3 ^ k = 3 * 3 ^ (k - 1) := pow_three_succ_pred_b28 (by omega)
  refine Finset.sum_bij (fun u _ => oddBase3 k u) ?_ ?_ ?_ ?_
  · intro u hu; exact oddBase3_mem_U3_b28 hk hu
  · intro u1 hu1 u2 hu2 heq
    have h1 := three_mul_oddBase3_add_one_mod_b28 hk hu1
    have h2 := three_mul_oddBase3_add_one_mod_b28 hk hu2
    rw [heq] at h1
    have hdbl : dbl3 k u1 = dbl3 k u2 := h1.symm.trans h2
    have h1' := half3_dbl3_b28 (mem_Act3_iff_b28.1 hu1).1
    have h2' := half3_dbl3_b28 (mem_Act3_iff_b28.1 hu2).1
    rw [hdbl] at h1'
    exact h1'.symm.trans h2'
  · intro v hv
    have hv' := mem_U3_iff_b28.1 hv
    have hv_lt_k : v < 3 ^ k := by rw [h3k]; omega
    have hv_U3k : v ∈ U3 k := mem_U3_iff_b28.2 ⟨hv_lt_k, hv'.2⟩
    refine ⟨parentAct3 k v, parentAct3_mem_Act3_b28 hk hv_U3k, ?_⟩
    have h3v_lt : 3 * v + 1 < 3 ^ k := by rw [h3k]; omega
    have h2p : (2 * parentAct3 k v) % 3 ^ k = 3 * v + 1 := by
      have h := dbl3_half3_b28 (k := k) (u := (3 * v + 1) % 3 ^ k)
        (Nat.mod_lt _ (pow_three_pos_b28 k))
      change (2 * parentAct3 k v) % 3 ^ k = (3 * v + 1) % 3 ^ k at h
      rwa [Nat.mod_eq_of_lt h3v_lt] at h
    have h2p_eq : 3 * oddBase3 k (parentAct3 k v) + 1 = 3 * v + 1 := by
      have hm := three_mul_oddBase3_add_one_mod_b28 hk (parentAct3_mem_Act3_b28 hk hv_U3k)
      rw [h2p] at hm
      have hob_lt : 3 * oddBase3 k (parentAct3 k v) + 1 < 3 ^ k := by
        have hlt : oddBase3 k (parentAct3 k v) < 3 ^ (k - 1) :=
          Nat.mod_lt _ (pow_three_pos_b28 _)
        rw [h3k]; omega
      rwa [Nat.mod_eq_of_lt hob_lt] at hm
    omega
  · intro _ _; rfl

/-- Exact primitive-root lifting: `2 ^ (2 * 3 ^ (N - 1)) = 1 + 3 ^ N * c` with `3 ∤ c` (`∀ N ≥ 1`). -/
private lemma two_pow_totient_three_exact_b28 {N : ℕ} (hN : 1 ≤ N) :
    ∃ c : ℕ, 2 ^ (2 * 3 ^ (N - 1)) = 1 + 3 ^ N * c ∧ c % 3 ≠ 0 := by
  induction N with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => exact ⟨1, by norm_num, by omega⟩
    | succ r =>
      obtain ⟨c, hc, hnc⟩ := ih (by omega)
      have hsub1 : r + 1 + 1 - 1 = (r + 1 - 1) + 1 := by omega
      have hpow : 2 ^ (2 * 3 ^ (r + 1 + 1 - 1)) = (2 ^ (2 * 3 ^ (r + 1 - 1))) ^ 3 := by
        rw [hsub1, pow_succ, show 2 * (3 ^ (r + 1 - 1) * 3) = (2 * 3 ^ (r + 1 - 1)) * 3 by ring,
          pow_mul]
      rw [hpow, hc]
      refine ⟨c + 3 ^ (r + 1) * c ^ 2 + 3 ^ (2 * r + 1) * c ^ 3, ?_, ?_⟩
      · have h3p : 3 ^ (r + 1 + 1) * 3 ^ (2 * r + 1) = (3 ^ (r + 1)) ^ 3 := by
          rw [← pow_add, ← pow_mul]; congr 1; omega
        have h3q : 3 ^ (r + 1 + 1) * 3 ^ (r + 1) = 3 * (3 ^ (r + 1)) ^ 2 := by
          rw [pow_succ', mul_assoc, sq]
        have h3r : 3 ^ (r + 1 + 1) = 3 * 3 ^ (r + 1) := by rw [pow_succ']
        calc (1 + 3 ^ (r + 1) * c) ^ 3
            = 1 + 3 * 3 ^ (r + 1) * c + 3 * (3 ^ (r + 1)) ^ 2 * c ^ 2 + (3 ^ (r + 1)) ^ 3 * c ^ 3 := by ring
          _ = 1 + 3 ^ (r + 1 + 1) * c + 3 ^ (r + 1 + 1) * 3 ^ (r + 1) * c ^ 2 +
                3 ^ (r + 1 + 1) * 3 ^ (2 * r + 1) * c ^ 3 := by rw [← h3r, ← h3q, ← h3p]
          _ = 1 + 3 ^ (r + 1 + 1) * (c + 3 ^ (r + 1) * c ^ 2 + 3 ^ (2 * r + 1) * c ^ 3) := by ring
      · have h3d1 : 3 ∣ 3 ^ (r + 1) := three_dvd_pow_three_b28 (by omega)
        have h3d2 : 3 ∣ 3 ^ (2 * r + 1) := three_dvd_pow_three_b28 (by omega)
        rcases h3d1 with ⟨q1, hq1⟩
        rcases h3d2 with ⟨q2, hq2⟩
        rw [hq1, hq2,
          show c + 3 * q1 * c ^ 2 + 3 * q2 * c ^ 3 = c + 3 * (q1 * c ^ 2 + q2 * c ^ 3) by ring,
          Nat.add_mul_mod_self_left]
        exact hnc

private lemma two_pow_totient_three_mod_b28 {N : ℕ} (hN : 1 ≤ N) :
    2 ^ (2 * 3 ^ (N - 1)) % 3 ^ N = 1 := by
  obtain ⟨c, hc, _⟩ := two_pow_totient_three_exact_b28 hN
  rw [hc, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt]
  have h1 : 1 < 3 ^ 1 := by norm_num
  exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) hN)

private lemma two_pow_half_totient_three_mod_b28 {N : ℕ} (hN : 1 ≤ N) :
    2 ^ (3 ^ (N - 1)) % 3 ^ N = 3 ^ N - 1 := by
  induction N with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => decide
    | succ r =>
      have hih := ih (by omega)
      have h3r_pos : 1 ≤ 3 ^ (r + 1) := pow_three_pos_b28 _
      have hge1 : 1 ≤ 2 ^ (3 ^ (r + 1 - 1)) := Nat.one_le_pow _ _ (by omega)
      have hdvd : 3 ^ (r + 1) ∣ 2 ^ (3 ^ (r + 1 - 1)) + 1 := by
        have hmod : (2 ^ (3 ^ (r + 1 - 1)) + 1) % 3 ^ (r + 1) = 0 := by
          rw [Nat.add_mod, hih]
          have hadd : 3 ^ (r + 1) - 1 + 1 % 3 ^ (r + 1) = 3 ^ (r + 1) := by
            have h1 : 1 < 3 ^ (r + 1) := by
              calc 1 < 3 ^ 1 := by norm_num
                _ ≤ 3 ^ (r + 1) := Nat.pow_le_pow_right (by omega) (by omega)
            rw [Nat.mod_eq_of_lt h1]; omega
          rw [hadd, Nat.mod_self]
        exact Nat.dvd_of_mod_eq_zero hmod
      rcases hdvd with ⟨q, hq⟩
      have hsub : r + 1 + 1 - 1 = (r + 1 - 1) + 1 := by omega
      have hpow : 2 ^ (3 ^ (r + 1 + 1 - 1)) = (2 ^ (3 ^ (r + 1 - 1))) ^ 3 := by
        rw [hsub, pow_succ, pow_mul]
      have hcub : 3 ^ (r + 1 + 1) ∣ 2 ^ (3 ^ (r + 1 + 1 - 1)) + 1 := by
        rw [hpow]
        have hfact : ∀ a : ℕ, 2 ≤ a →
            a ^ 3 + 1 = (a + 1) * ((a + 1) ^ 2 - 3 * (a + 1) + 3) := by
          intro a ha
          have ha2 : 3 * (a + 1) ≤ (a + 1) ^ 2 := by nlinarith
          zify [ha2]
          ring
        have ha_ge2 : 2 ≤ 2 ^ (3 ^ (r + 1 - 1)) := by
          have : 1 ≤ 3 ^ (r + 1 - 1) := pow_three_pos_b28 _
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ (3 ^ (r + 1 - 1)) := Nat.pow_le_pow_right (by omega) this
        rw [hfact _ ha_ge2, hq]
        have h3d : 3 ∣ (3 ^ (r + 1) * q) ^ 2 - 3 * (3 ^ (r + 1) * q) + 3 := by
          have h3_dvd_p : 3 ∣ 3 ^ (r + 1) := three_dvd_pow_three_b28 (by omega)
          rcases h3_dvd_p with ⟨t, ht⟩
          rw [ht]
          have hq_ge : 3 ≤ 3 * t * q := by
            have h1 : 3 * t * q = 2 ^ (3 ^ (r + 1 - 1)) + 1 := by rw [← ht, ← hq]
            omega
          have hge1 : 3 * (3 * t * q) ≤ (3 * t * q) ^ 2 := by nlinarith
          have hge2 : 3 * t * q ≤ 3 * t ^ 2 * q ^ 2 := by nlinarith
          refine ⟨3 * t ^ 2 * q ^ 2 - 3 * t * q + 1, ?_⟩
          zify [hge1, hge2]
          ring
        rcases h3d with ⟨s, hs⟩
        rw [hs]
        refine ⟨q * s, ?_⟩
        rw [pow_succ']; ring
      rcases hcub with ⟨k, hk⟩
      have hk_pos : 1 ≤ k := by
        by_contra h0
        have hk0 : k = 0 := by omega
        rw [hk0, mul_zero] at hk; omega
      have heq : 2 ^ (3 ^ (r + 1 + 1 - 1)) = (3 ^ (r + 1 + 1) - 1) + 3 ^ (r + 1 + 1) * (k - 1) := by
        have h1 : 1 ≤ 3 ^ (r + 1 + 1) := pow_three_pos_b28 _
        have hmul : 3 ^ (r + 1 + 1) * k = 3 ^ (r + 1 + 1) + 3 ^ (r + 1 + 1) * (k - 1) := by
          cases k with
          | zero => omega
          | succ k' => simp [Nat.mul_succ, add_comm]
        omega
      rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt]
      have := pow_three_pos_b28 (r + 1 + 1); omega

/-- `2` is a primitive root modulo `3 ^ N` for EVERY `N ≥ 1`: every `u ∈ U_3(N)` is reached from
any `u0 ∈ U_3(N)` by repeated doubling `u = (2 ^ n * u0) % 3 ^ N`. -/
private lemma two_primRoot_surj_U3_b28 {N u0 u : ℕ} (hN : 1 ≤ N)
    (hu0 : u0 ∈ U3 N) (hu : u ∈ U3 N) :
    ∃ n < 2 * 3 ^ (N - 1), (2 ^ n * u0) % 3 ^ N = u := by
  -- Show the map n ↦ (2^n * u0) % 3^N is injective on Finset.range (2 * 3^(N-1)) into U3 N!
  set P := 2 * 3 ^ (N - 1)
  have hmaps : ∀ n ∈ Finset.range P, (2 ^ n * u0) % 3 ^ N ∈ U3 N := by
    intro n _
    rw [mem_U3_iff_b28]
    refine ⟨Nat.mod_lt _ (pow_three_pos_b28 N), ?_⟩
    rw [Nat.mod_mod_of_dvd _ (three_dvd_pow_three_b28 hN)]
    exact mul_mod_three_ne_zero_b28 (two_pow_mod_three_ne_zero_b28 n) (mem_U3_iff_b28.1 hu0).2
  have hord : ∀ d : ℕ, 0 < d → d < P → 2 ^ d % 3 ^ N ≠ 1 := by
    intro d hd0 hdl heq
    -- Let g := Nat.gcd d P; then 2^g ≡ 1 mod 3^N and g ∣ P and g < P
    have hdiv_ord : ∀ a b : ℕ, 2 ^ a % 3 ^ N = 1 → 2 ^ b % 3 ^ N = 1 →
        2 ^ (Nat.gcd a b) % 3 ^ N = 1 := by
      intro a b ha hb
      -- Strong induction on a + b
      induction hsum : a + b using Nat.strong_induction_on generalizing a b with
      | ind s ih =>
        cases a with
        | zero => simpa using hb
        | succ a' =>
          cases b with
          | zero => simpa using ha
          | succ b' =>
            by_cases hle : a' + 1 ≤ b' + 1
            · have hsub : 2 ^ ((b' + 1) - (a' + 1)) % 3 ^ N = 1 := by
                have hsplit : 2 ^ (b' + 1) = 2 ^ (a' + 1) * 2 ^ ((b' + 1) - (a' + 1)) := by
                  rw [← pow_add, Nat.add_sub_cancel' hle]
                have hmod : (2 ^ (a' + 1) * 2 ^ ((b' + 1) - (a' + 1))) % 3 ^ N = 1 := by
                  rwa [← hsplit]
                rw [Nat.mul_mod, ha, one_mul, Nat.mod_mod] at hmod
                exact hmod
              have hgcd_eq : Nat.gcd (a' + 1) (b' + 1) = Nat.gcd (a' + 1) ((b' + 1) - (a' + 1)) := by
                rw [Nat.gcd_comm, ← Nat.gcd_sub_self_left hle, Nat.gcd_comm]
              rw [hgcd_eq]
              exact ih ((a' + 1) + ((b' + 1) - (a' + 1))) (by omega) _ _ ha hsub rfl
            · have hlt : b' + 1 ≤ a' + 1 := by omega
              have hsub : 2 ^ ((a' + 1) - (b' + 1)) % 3 ^ N = 1 := by
                have hsplit : 2 ^ (a' + 1) = 2 ^ (b' + 1) * 2 ^ ((a' + 1) - (b' + 1)) := by
                  rw [← pow_add, Nat.add_sub_cancel' hlt]
                have hmod : (2 ^ (b' + 1) * 2 ^ ((a' + 1) - (b' + 1))) % 3 ^ N = 1 := by
                  rwa [← hsplit]
                rw [Nat.mul_mod, hb, one_mul, Nat.mod_mod] at hmod
                exact hmod
              have hgcd_eq : Nat.gcd (a' + 1) (b' + 1) = Nat.gcd ((a' + 1) - (b' + 1)) (b' + 1) := by
                rw [← Nat.gcd_sub_self_left hlt]
              rw [hgcd_eq]
              exact ih (((a' + 1) - (b' + 1)) + (b' + 1)) (by omega) _ _ hsub hb rfl
    set g := Nat.gcd d P
    have hg_mod : 2 ^ g % 3 ^ N = 1 := hdiv_ord d P heq (two_pow_totient_three_mod_b28 hN)
    have hg_dvd : g ∣ P := Nat.gcd_dvd_right d P
    have hg_lt : g < P := lt_of_le_of_lt (Nat.le_of_dvd hd0 (Nat.gcd_dvd_left d P)) hdl
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left P hd0
    rcases hg_dvd with ⟨q, hq⟩
    have hq_gt1 : 1 < q := by
      by_contra hle; have hq1 : q = 1 := by nlinarith
      rw [hq1, mul_one] at hq; omega
    -- Either 2 ∣ q (so g ∣ 3^(N-1)) or 3 ∣ q (so N ≥ 2 and g ∣ 2 * 3^(N-2))!
    by_cases h2q : 2 ∣ q
    · rcases h2q with ⟨q', hq'⟩
      have hdvd_half : g ∣ 3 ^ (N - 1) := ⟨q', by
        have : 2 * 3 ^ (N - 1) = 2 * (g * q') := by change P = _; rw [hq, hq']; ring
        omega⟩
      rcases hdvd_half with ⟨m, hm⟩
      have h1 : 2 ^ (3 ^ (N - 1)) % 3 ^ N = 1 := by
        rw [hm, pow_mul, Nat.pow_mod, hg_mod, one_pow, Nat.mod_eq_of_lt]
        calc 1 < 3 ^ 1 := by norm_num
          _ ≤ 3 ^ N := Nat.pow_le_pow_right (by omega) hN
      have h2 := two_pow_half_totient_three_mod_b28 hN
      have h3N : 3 ≤ 3 ^ N := by
        calc 3 = 3 ^ 1 := by norm_num
          _ ≤ 3 ^ N := Nat.pow_le_pow_right (by omega) hN
      omega
    · -- q > 1 is odd and divides 2 * 3^(N-1), so 3 ∣ q and N ≥ 2!
      have hq_dvd_3 : q ∣ 3 ^ (N - 1) := by
        have hcop : Nat.Coprime q 2 := by
          rw [Nat.coprime_comm]
          exact (Nat.prime_two.coprime_iff_not_dvd).2 h2q
        exact hcop.dvd_of_dvd_mul_left ⟨g, by rw [mul_comm q g]; exact hq⟩
      have h3_dvd_q : 3 ∣ q := by
        have hp := Nat.minFac_prime (by omega : q ≠ 1)
        have hd3 : q.minFac ∣ 3 ^ (N - 1) := dvd_trans (Nat.minFac_dvd q) hq_dvd_3
        have heq3 : q.minFac = 3 := (Nat.prime_three.eq_one_or_self_of_dvd _ (hp.dvd_of_dvd_pow hd3)).resolve_left hp.ne_one
        rw [← heq3]; exact Nat.minFac_dvd q
      have hN2 : 2 ≤ N := by
        by_contra hlt1
        have hN1 : N = 1 := by omega
        rw [hN1] at hq_dvd_3; simp at hq_dvd_3; omega
      rcases h3_dvd_q with ⟨q', hq'⟩
      have hdvd_third : g ∣ 2 * 3 ^ (N - 2) := by
        refine ⟨q', ?_⟩
        have h3p : 3 ^ (N - 1) = 3 * 3 ^ (N - 2) := pow_three_succ_pred_b28 (by omega)
        have hP : 2 * 3 ^ (N - 1) = 3 * (2 * 3 ^ (N - 2)) := by rw [h3p]; ring
        have : 3 * (2 * 3 ^ (N - 2)) = 3 * (g * q') := by
          rw [← hP]; change P = _; rw [hq, hq']; ring
        omega
      rcases hdvd_third with ⟨m, hm⟩
      have h1 : 2 ^ (2 * 3 ^ (N - 2)) % 3 ^ N = 1 := by
        rw [hm, pow_mul, Nat.pow_mod, hg_mod, one_pow, Nat.mod_eq_of_lt]
        calc 1 < 3 ^ 1 := by norm_num
          _ ≤ 3 ^ N := Nat.pow_le_pow_right (by omega) hN
      obtain ⟨c, hc, hnc⟩ := two_pow_totient_three_exact_b28 (N := N - 1) (by omega)
      have hsub2 : N - 1 - 1 = N - 2 := by omega
      rw [hsub2] at hc
      have h3p : 3 ^ N = 3 * 3 ^ (N - 1) := pow_three_succ_pred_b28 hN
      rw [hc] at h1
      have hdiv_c : 3 ^ N ∣ 3 ^ (N - 1) * c := by
        have h1' : (1 + 3 ^ (N - 1) * c) % 3 ^ N = 1 % 3 ^ N := by
          rw [h1, Nat.mod_eq_of_lt]
          calc 1 < 3 ^ 1 := by norm_num
            _ ≤ 3 ^ N := Nat.pow_le_pow_right (by omega) hN
        have hmod0 : (3 ^ (N - 1) * c) % 3 ^ N = 0 := by
          have : 3 ^ (N - 1) * c % 3 ^ N < 3 ^ N := Nat.mod_lt _ (pow_three_pos_b28 N)
          have hgt1 : 1 < 3 ^ N := by
            calc 1 < 3 ^ 1 := by norm_num
              _ ≤ 3 ^ N := Nat.pow_le_pow_right (by omega) hN
          rw [Nat.add_mod, Nat.mod_eq_of_lt hgt1] at h1
          by_contra hne
          have : 1 + 3 ^ (N - 1) * c % 3 ^ N < 3 ^ N ∨ 1 + 3 ^ (N - 1) * c % 3 ^ N = 3 ^ N := by omega
          rcases this with hlt' | heq'
          · rw [Nat.mod_eq_of_lt hlt'] at h1; omega
          · rw [heq', Nat.mod_self] at h1; omega
        exact Nat.dvd_of_mod_eq_zero hmod0
      rw [h3p] at hdiv_c
      rcases hdiv_c with ⟨t, ht⟩
      have hc3 : c = 3 * t := by
        have hpos : 0 < 3 ^ (N - 1) := pow_three_pos_b28 _
        have : 3 ^ (N - 1) * c = 3 ^ (N - 1) * (3 * t) := by rw [ht]; ring
        exact Nat.eq_of_mul_eq_mul_left hpos this
      omega
  have hinj : Set.InjOn (fun n => (2 ^ n * u0) % 3 ^ N) (Finset.range P) := by
    have hlt_contra : ∀ n1 n2 : ℕ, n1 < P → n2 < P → n1 < n2 →
        (2 ^ n1 * u0) % 3 ^ N = (2 ^ n2 * u0) % 3 ^ N → False := by
      intro n1 n2 hn1 hn2 hlt h
      have hcop : Nat.Coprime (2 ^ n1 * u0) (3 ^ N) := by
        refine Nat.Coprime.pow_right N ?_
        rw [Nat.coprime_comm]
        refine (Nat.prime_three.coprime_iff_not_dvd).2 ?_
        intro hd
        have hu03 := (mem_U3_iff_b28.1 hu0).2
        have h2n : ¬ (3 ∣ 2 ^ n1) := by
          intro h2d
          have := Nat.prime_three.dvd_of_dvd_pow h2d; omega
        rcases Nat.prime_three.dvd_mul.1 hd with h1 | h2
        · exact h2n h1
        · omega
      have hsplit : 2 ^ n2 * u0 = 2 ^ (n2 - n1) * (2 ^ n1 * u0) := by
        rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (le_of_lt hlt)]
      have hcong : (2 ^ (n2 - n1) * (2 ^ n1 * u0)) % 3 ^ N = (1 * (2 ^ n1 * u0)) % 3 ^ N := by
        rw [← hsplit, one_mul, h.symm]
      have hdvd : 3 ^ N ∣ (2 ^ (n2 - n1) - 1) * (2 ^ n1 * u0) := by
        have hge1 : 1 ≤ 2 ^ (n2 - n1) := Nat.one_le_pow _ _ (by omega)
        have hmul : 2 ^ (n2 - n1) * (2 ^ n1 * u0) =
            (2 ^ (n2 - n1) - 1) * (2 ^ n1 * u0) + 1 * (2 ^ n1 * u0) := by
          have := Nat.sub_add_cancel hge1
          calc 2 ^ (n2 - n1) * (2 ^ n1 * u0)
              = ((2 ^ (n2 - n1) - 1) + 1) * (2 ^ n1 * u0) := by rw [this]
            _ = (2 ^ (n2 - n1) - 1) * (2 ^ n1 * u0) + 1 * (2 ^ n1 * u0) := by ring
        have hmod0 : ((2 ^ (n2 - n1) - 1) * (2 ^ n1 * u0)) % 3 ^ N = 0 := by
          have hlt_a := Nat.mod_lt ((2 ^ (n2 - n1) - 1) * (2 ^ n1 * u0)) (pow_three_pos_b28 N)
          have hlt_b := Nat.mod_lt (1 * (2 ^ n1 * u0)) (pow_three_pos_b28 N)
          rw [hmul, Nat.add_mod] at hcong
          by_contra hne0
          by_cases hsum_lt : ((2 ^ (n2 - n1) - 1) * (2 ^ n1 * u0)) % 3 ^ N + (1 * (2 ^ n1 * u0)) % 3 ^ N < 3 ^ N
          · rw [Nat.mod_eq_of_lt hsum_lt] at hcong; omega
          · have hsub_lt : ((2 ^ (n2 - n1) - 1) * (2 ^ n1 * u0)) % 3 ^ N + (1 * (2 ^ n1 * u0)) % 3 ^ N - 3 ^ N < 3 ^ N := by omega
            have hrew : ((2 ^ (n2 - n1) - 1) * (2 ^ n1 * u0)) % 3 ^ N + (1 * (2 ^ n1 * u0)) % 3 ^ N =
                (((2 ^ (n2 - n1) - 1) * (2 ^ n1 * u0)) % 3 ^ N + (1 * (2 ^ n1 * u0)) % 3 ^ N - 3 ^ N) + 3 ^ N := by omega
            rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt hsub_lt] at hcong; omega
        exact Nat.dvd_of_mod_eq_zero hmod0
      have hdvd1 : 3 ^ N ∣ 2 ^ (n2 - n1) - 1 := hcop.symm.dvd_of_dvd_mul_right hdvd
      rcases hdvd1 with ⟨q, hq⟩
      have hmod1 : 2 ^ (n2 - n1) % 3 ^ N = 1 := by
        have hge1 : 1 ≤ 2 ^ (n2 - n1) := Nat.one_le_pow _ _ (by omega)
        have heq : 2 ^ (n2 - n1) = 1 + 3 ^ N * q := by omega
        rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt]
        calc 1 < 3 ^ 1 := by norm_num
          _ ≤ 3 ^ N := Nat.pow_le_pow_right (by omega) hN
      exact hord (n2 - n1) (by omega) (by omega) hmod1
    intro n1 hn1 n2 hn2 h
    rw [Finset.mem_coe, Finset.mem_range] at hn1 hn2
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hlt_contra n1 n2 hn1 hn2 hlt h
    · exact hlt_contra n2 n1 hn2 hn1 hgt h.symm
  have himg_eq : (Finset.range P).image (fun n => (2 ^ n * u0) % 3 ^ N) = U3 N := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro x hx
      rcases Finset.mem_image.1 hx with ⟨n, hn, rfl⟩
      exact hmaps n hn
    · rw [Finset.card_image_of_injOn hinj, Finset.card_range, card_U3_b28 hN]
  have hu_img : u ∈ (Finset.range P).image (fun n => (2 ^ n * u0) % 3 ^ N) := by
    rwa [himg_eq]
  rcases Finset.mem_image.1 hu_img with ⟨n, hn, hnu⟩
  exact ⟨n, Finset.mem_range.1 hn, hnu⟩

private lemma h3_gt_two_neg_pow_b28 (γ : ℝ) : (2 : ℝ) ^ (-γ) < h3 γ := by
  have h1 : h3 γ = (2 : ℝ) ^ (-γ) + ((3 : ℝ) / 2) ^ γ / 3 := by
    unfold h3 hGen; norm_num
  rw [h1]
  have hp : 0 < ((3 : ℝ) / 2) ^ γ / 3 := div_pos (Real.rpow_pos_of_pos (by norm_num) γ) (by norm_num)
  linarith

private lemma h3_pos_b28 (γ : ℝ) : 0 < h3 γ :=
  lt_trans (Real.rpow_pos_of_pos (by norm_num) _) (h3_gt_two_neg_pow_b28 γ)

private lemma h3_one_b28 : h3 1 = 1 := by
  unfold h3 hGen; norm_num

private lemma r_ratio_lt_one_b28 (γ : ℝ) : (2 : ℝ) ^ (-γ) / h3 γ < 1 :=
  (div_lt_one (h3_pos_b28 γ)).2 (h3_gt_two_neg_pow_b28 γ)

private lemma r_ratio_pos_b28 (γ : ℝ) : 0 < (2 : ℝ) ^ (-γ) / h3 γ :=
  div_pos (Real.rpow_pos_of_pos (by norm_num) _) (h3_pos_b28 γ)

/-! ============================================================================================
    §1. `[LO1]` Grand Exact Pointwise Wall-1 `≡` Wall-2 Unification Theorem
    ============================================================================================ -/

/-- Exact top-trit coarse projection `P_{k-1}` on `U_3(k)` (`k ≥ 2`): averages `f` over each
`3`-element fiber `{u % 3^{k-1} + j · 3^{k-1} | j ∈ {0, 1, 2}}`. -/
noncomputable def coarseProj (k : ℕ) (f : ℕ → ℝ) (u : ℕ) : ℝ :=
  (1 / 3 : ℝ) * ∑ j ∈ Finset.range 3, f (u % 3 ^ (k - 1) + j * 3 ^ (k - 1))

/-- Exact uniform-lift transfer operator `A_unif^{(k)}(γ)` on `U_3(k)` (`k ≥ 2`). -/
noncomputable def Aunif3 (k : ℕ) (γ : ℝ) (f : ℕ → ℝ) (u : ℕ) : ℝ :=
  (2 : ℝ) ^ (-γ) * f (dbl3 k u) +
    if u % 9 = 2 ∨ u % 9 = 8 then
      ((3 : ℝ) / 2) ^ γ * ((1 / 3 : ℝ) * ∑ j ∈ Finset.range 3, f (oddLift3 k u j))
    else 0

/-- Exact finite-sum resolvent lift operator `L_γ^{(j)} = (h_3(γ) I - 2^{-γ} R_2)^{-1} ((3/2)^γ S_1)`
on `U_3(j)` (`j ≥ 2`). At `γ = 1`, this IS IDENTICALLY Tao's Wall-1 Syracuse pushforward `ℒ_TRUE`! -/
noncomputable def liftOpR (j : ℕ) (γ : ℝ) (f : ℕ → ℝ) (u : ℕ) : ℝ :=
  let P := 2 * 3 ^ (j - 1)
  let r : ℝ := (2 : ℝ) ^ (-γ) / h3 γ
  (((3 : ℝ) / 2) ^ γ / (h3 γ * (1 - r ^ P))) *
    ∑ n ∈ Finset.range P,
      r ^ n *
        let w := (2 ^ n * u) % 3 ^ j
        if w % 9 = 2 ∨ w % 9 = 8 then f (oddBase3 j w) else 0

/-- Exact unique mean-`1` right Perron eigenvector `P_N Z_∞(γ)` of `A_unif^{(N)}(γ)` (`N ≥ 1`). -/
noncomputable def perronZ (γ : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 1
  | 1, u =>
      if u % 3 = 1 then 2 * (2 : ℝ) ^ (-γ) / ((2 : ℝ) ^ (-γ) + h3 γ)
      else 2 * h3 γ / ((2 : ℝ) ^ (-γ) + h3 γ)
  | N + 2, u => liftOpR (N + 2) γ (perronZ γ (N + 1)) u

/-- Exact `N`-th `3`-adic Haar-wavelet shell `Z_∞^{(N)}(γ) = P_N Z_∞(γ) - P_{N-1} Z_∞(γ)`. -/
noncomputable def shellZ (γ : ℝ) (N : ℕ) (u : ℕ) : ℝ :=
  perronZ γ N u - perronZ γ (N - 1) (u % 3 ^ (N - 1))

/-- Tao's Wall-1 Syracuse pushforward operator `ℒ_TRUE` on `ℤ / 3^N ℤ` (`N ≥ 1`), written in exact
closed periodic form (proved identically equal to the infinite geometric `tsum` `3 ∑_{v ≥ 1} 2^{-v} ...`
in `grand_exact_pointwise_wall1_eq_wall2_unification`!). -/
noncomputable def syrStep (N : ℕ) (f : ℕ → ℝ) (u : ℕ) : ℝ :=
  if u % 3 = 0 then 0
  else
    let P := 2 * 3 ^ (N - 1)
    (3 / (1 - (1 / 2 : ℝ) ^ P)) *
      ∑ r ∈ Finset.range P,
        if (2 ^ (r + 1) * u) % 3 = 1 then
          (1 / 2 : ℝ) ^ (r + 1) * f ((((2 ^ (r + 1) * u) % 3 ^ N) - 1) / 3)
        else 0

/-- Tao's Wall-1 Syracuse `3`-adic density `h_N` on `ℤ / 3^N ℤ` (`h_0 ≡ 1`, `h_{N+1} = ℒ_TRUE h_N`). -/
noncomputable def syrDens : ℕ → ℕ → ℝ
  | 0, _ => 1
  | N + 1, u => syrStep (N + 1) (syrDens N) u

/-- Normalized `L^2` squared norm on `U_3(k)`: `‖f‖_{L^2(U_3(k))}^2 = (1 / |U_3(k)|) ∑_{u ∈ U_3(k)} f(u)^2`. -/
noncomputable def l2SqU3 (k : ℕ) (f : ℕ → ℝ) : ℝ :=
  (1 / ((U3 k).card : ℝ)) * ∑ u ∈ U3 k, (f u) ^ 2

/-- Tao's Wall-1 `N`-th shell `L^2` energy `shellL2(N) = (1 / 3^N) ∑_{u < 3^N} (h_N(u) - h_{N-1}(u mod 3^{N-1}))^2`. -/
noncomputable def shellL2 (N : ℕ) : ℝ :=
  (1 / ((3 ^ N : ℕ) : ℝ)) * ∑ u ∈ Finset.range (3 ^ N),
    (syrDens N u - syrDens (N - 1) (u % 3 ^ (N - 1))) ^ 2

/-- Invertibility / uniqueness of `h_3(γ) f(u) - 2^{-γ} f(dbl3 k u) = 0` on `U_3(k)` (`k ≥ 1`). -/
private lemma resolvent_homog_zero_b28 {k : ℕ} (hk : 1 ≤ k) (γ : ℝ) {d : ℕ → ℝ}
    (hd : ∀ u ∈ U3 k, h3 γ * d u - (2 : ℝ) ^ (-γ) * d (dbl3 k u) = 0) :
    ∀ u ∈ U3 k, d u = 0 := by
  have hne : (U3 k).Nonempty := Finset.card_pos.1 (card_U3_pos_b28 hk)
  obtain ⟨u0, hu0, hmax⟩ := Finset.exists_max_image (U3 k) (fun u => |d u|) hne
  have hle_dbl : |d (dbl3 k u0)| ≤ |d u0| := hmax (dbl3 k u0) (mem_U3_dbl3_b28 hk hu0)
  have heq : h3 γ * d u0 = (2 : ℝ) ^ (-γ) * d (dbl3 k u0) := by linarith [hd u0 hu0]
  have habs : h3 γ * |d u0| = (2 : ℝ) ^ (-γ) * |d (dbl3 k u0)| := by
    have h1 := congrArg abs heq
    rw [abs_mul, abs_mul, abs_of_pos (h3_pos_b28 γ),
      abs_of_pos (Real.rpow_pos_of_pos (by norm_num) (-γ))] at h1
    exact h1
  have hbound : h3 γ * |d u0| ≤ (2 : ℝ) ^ (-γ) * |d u0| := by
    rw [habs]
    exact mul_le_mul_of_nonneg_left hle_dbl (Real.rpow_nonneg (by norm_num) _)
  have hgap : 0 < h3 γ - (2 : ℝ) ^ (-γ) := sub_pos.2 (h3_gt_two_neg_pow_b28 γ)
  have h0 : |d u0| = 0 := by nlinarith [abs_nonneg (d u0)]
  intro u hu
  have hle : |d u| ≤ 0 := by linarith [hmax u hu]
  exact abs_eq_zero.1 (le_antisymm hle (abs_nonneg _))

/-- Exact `3`-line telescoping equation for `liftOpR j γ f` (`∀ j ≥ 2, ∀ γ, ∀ u ∈ U_3(j)`). -/
private lemma liftOpR_telescope_b28 {j : ℕ} (hj : 2 ≤ j) (γ : ℝ) (f : ℕ → ℝ)
    {u : ℕ} (hu : u ∈ U3 j) :
    h3 γ * liftOpR j γ f u - (2 : ℝ) ^ (-γ) * liftOpR j γ f (dbl3 j u) =
      if u % 9 = 2 ∨ u % 9 = 8 then ((3 : ℝ) / 2) ^ γ * f (oddBase3 j u) else 0 := by
  set P := 2 * 3 ^ (j - 1)
  have hP_pos : 0 < P := Nat.mul_pos (by omega) (pow_three_pos_b28 _)
  set r : ℝ := (2 : ℝ) ^ (-γ) / h3 γ
  have hr0 : 0 < r := r_ratio_pos_b28 γ
  have hr1 : r < 1 := r_ratio_lt_one_b28 γ
  have h1mrP : 0 < 1 - r ^ P := sub_pos.2 (pow_lt_one₀ (le_of_lt hr0) hr1 (by omega))
  have hh3_pos : 0 < h3 γ := h3_pos_b28 γ
  let a : ℕ → ℝ := fun n =>
    let w := (2 ^ n * u) % 3 ^ j
    if w % 9 = 2 ∨ w % 9 = 8 then f (oddBase3 j w) else 0
  have ha_dbl : ∀ n : ℕ,
      (let w := (2 ^ n * dbl3 j u) % 3 ^ j
       if w % 9 = 2 ∨ w % 9 = 8 then f (oddBase3 j w) else 0) = a (n + 1) := by
    intro n
    dsimp only [a, dbl3]
    have hmod : (2 ^ n * ((2 * u) % 3 ^ j)) % 3 ^ j = (2 ^ (n + 1) * u) % 3 ^ j := by
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, pow_succ, mul_assoc]
    rw [hmod]
  have ha_per : a P = a 0 := by
    dsimp only [a]
    have hmod : (2 ^ P * u) % 3 ^ j = u % 3 ^ j := by
      rw [Nat.mul_mod, two_pow_totient_three_mod_b28 (by omega), one_mul, Nat.mod_mod]
    rw [pow_zero, one_mul, hmod]
  have htele :
      (∑ n ∈ Finset.range P, r ^ n * a n) - r * (∑ n ∈ Finset.range P, r ^ n * a (n + 1)) =
        (1 - r ^ P) * a 0 := by
    rw [Finset.mul_sum]
    have hshift :
        ∑ n ∈ Finset.range P, r * (r ^ n * a (n + 1)) =
        ∑ n ∈ Finset.range P, r ^ (n + 1) * a (n + 1) :=
      Finset.sum_congr rfl fun n _ => by rw [pow_succ']; ring
    rw [hshift]
    have h1 := Finset.sum_range_succ' (fun n => r ^ n * a n) P
    have h2 := Finset.sum_range_succ (fun n => r ^ n * a n) P
    -- sum_range_succ': ∑_{n < P+1} g n = (∑_{n < P} g (n+1)) + g 0
    -- sum_range_succ:  ∑_{n < P+1} g n = (∑_{n < P} g n) + g P
    rw [pow_zero, one_mul] at h1
    rw [ha_per] at h2
    linarith
  have hsum_dbl :
      liftOpR j γ f (dbl3 j u) =
        (((3 : ℝ) / 2) ^ γ / (h3 γ * (1 - r ^ P))) * ∑ n ∈ Finset.range P, r ^ n * a (n + 1) := by
    unfold liftOpR
    dsimp only
    congr 1
    exact Finset.sum_congr rfl fun n _ => by rw [ha_dbl n]
  have hsum_u :
      liftOpR j γ f u =
        (((3 : ℝ) / 2) ^ γ / (h3 γ * (1 - r ^ P))) * ∑ n ∈ Finset.range P, r ^ n * a n := rfl
  rw [hsum_u, hsum_dbl]
  have hfactor :
      h3 γ * ((((3 : ℝ) / 2) ^ γ / (h3 γ * (1 - r ^ P))) * ∑ n ∈ Finset.range P, r ^ n * a n) -
      (2 : ℝ) ^ (-γ) * ((((3 : ℝ) / 2) ^ γ / (h3 γ * (1 - r ^ P))) *
        ∑ n ∈ Finset.range P, r ^ n * a (n + 1)) =
      (((3 : ℝ) / 2) ^ γ / (1 - r ^ P)) *
        ((∑ n ∈ Finset.range P, r ^ n * a n) - r * ∑ n ∈ Finset.range P, r ^ n * a (n + 1)) := by
    dsimp only [r]
    field_simp [ne_of_gt hh3_pos, ne_of_gt h1mrP]
  rw [hfactor, htele]
  have hcancel : (((3 : ℝ) / 2) ^ γ / (1 - r ^ P)) * ((1 - r ^ P) * a 0) = ((3 : ℝ) / 2) ^ γ * a 0 := by
    field_simp [ne_of_gt h1mrP]
  rw [hcancel]
  dsimp only [a]
  rw [pow_zero, one_mul, Nat.mod_eq_of_lt (mem_U3_iff_b28.1 hu).1]
  split_ifs <;> ring

/-- Exact `3`-line telescoping equation for Tao's Wall-1 `syrStep N f` (`∀ N ≥ 1, ∀ u ∈ U_3(N)`). -/
private lemma syrStep_telescope_b28 {N : ℕ} (hN : 1 ≤ N) (f : ℕ → ℝ) {u : ℕ} (hu : u ∈ U3 N) :
    syrStep N f u - (1 / 2 : ℝ) * syrStep N f (dbl3 N u) =
      if (2 * u) % 3 = 1 then (3 / 2 : ℝ) * f (((2 * u) % 3 ^ N - 1) / 3) else 0 := by
  set P := 2 * 3 ^ (N - 1)
  have hP_pos : 0 < P := Nat.mul_pos (by omega) (pow_three_pos_b28 _)
  have h1m : 0 < 1 - (1 / 2 : ℝ) ^ P := sub_pos.2 (pow_lt_one₀ (by norm_num) (by norm_num) (by omega))
  have hu3 : u % 3 ≠ 0 := (mem_U3_iff_b28.1 hu).2
  have hdbl3 : dbl3 N u % 3 ≠ 0 := (mem_U3_iff_b28.1 (mem_U3_dbl3_b28 hN hu)).2
  let b : ℕ → ℝ := fun r =>
    if (2 ^ (r + 1) * u) % 3 = 1 then f (((2 ^ (r + 1) * u) % 3 ^ N - 1) / 3) else 0
  have hb_dbl : ∀ r : ℕ,
      (if (2 ^ (r + 1) * dbl3 N u) % 3 = 1 then
        (1 / 2 : ℝ) ^ (r + 1) * f (((2 ^ (r + 1) * dbl3 N u) % 3 ^ N - 1) / 3)
      else 0) = (1 / 2 : ℝ) ^ (r + 1) * b (r + 1) := by
    intro r
    dsimp only [b, dbl3]
    have hmodN : (2 ^ (r + 1) * ((2 * u) % 3 ^ N)) % 3 ^ N = (2 ^ (r + 2) * u) % 3 ^ N := by
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      congr 1
      rw [show r + 2 = (r + 1) + 1 by omega, pow_succ]
      ring
    have hmod3 : (2 ^ (r + 1) * ((2 * u) % 3 ^ N)) % 3 = (2 ^ (r + 2) * u) % 3 := by
      calc (2 ^ (r + 1) * ((2 * u) % 3 ^ N)) % 3
          = ((2 ^ (r + 1) * ((2 * u) % 3 ^ N)) % 3 ^ N) % 3 :=
            (Nat.mod_mod_of_dvd _ (three_dvd_pow_three_b28 hN)).symm
        _ = ((2 ^ (r + 2) * u) % 3 ^ N) % 3 := by rw [hmodN]
        _ = (2 ^ (r + 2) * u) % 3 := Nat.mod_mod_of_dvd _ (three_dvd_pow_three_b28 hN)
    simp only [hmodN, hmod3]
    split_ifs <;> ring
  have hb_per : b P = b 0 := by
    dsimp only [b]
    have hmodN : (2 ^ (P + 1) * u) % 3 ^ N = (2 ^ 1 * u) % 3 ^ N := by
      rw [pow_add, mul_assoc, Nat.mul_mod, two_pow_totient_three_mod_b28 hN, one_mul,
        Nat.mod_mod]
    have hmod3 : (2 ^ (P + 1) * u) % 3 = (2 ^ 1 * u) % 3 := by
      calc (2 ^ (P + 1) * u) % 3
          = ((2 ^ (P + 1) * u) % 3 ^ N) % 3 := (Nat.mod_mod_of_dvd _ (three_dvd_pow_three_b28 hN)).symm
        _ = ((2 ^ 1 * u) % 3 ^ N) % 3 := by rw [hmodN]
        _ = (2 ^ 1 * u) % 3 := Nat.mod_mod_of_dvd _ (three_dvd_pow_three_b28 hN)
    simp only [hmodN, hmod3]
  have hu_eq : syrStep N f u =
      (3 / (1 - (1 / 2 : ℝ) ^ P)) * ∑ r ∈ Finset.range P, (1 / 2 : ℝ) ^ (r + 1) * b r := by
    unfold syrStep
    simp only [hu3, ↓reduceIte]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    dsimp only [b]; split_ifs <;> ring
  have hdbl_eq : syrStep N f (dbl3 N u) =
      (3 / (1 - (1 / 2 : ℝ) ^ P)) * ∑ r ∈ Finset.range P, (1 / 2 : ℝ) ^ (r + 1) * b (r + 1) := by
    unfold syrStep
    simp only [hdbl3, ↓reduceIte]
    congr 1
    exact Finset.sum_congr rfl fun r _ => hb_dbl r
  rw [hu_eq, hdbl_eq]
  have htele :
      (∑ r ∈ Finset.range P, (1 / 2 : ℝ) ^ (r + 1) * b r) -
        (1 / 2 : ℝ) * (∑ r ∈ Finset.range P, (1 / 2 : ℝ) ^ (r + 1) * b (r + 1)) =
      (1 / 2 : ℝ) * (1 - (1 / 2 : ℝ) ^ P) * b 0 := by
    rw [Finset.mul_sum]
    have hsh :
        ∑ r ∈ Finset.range P, (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ (r + 1) * b (r + 1)) =
        ∑ r ∈ Finset.range P, (1 / 2 : ℝ) ^ (r + 2) * b (r + 1) :=
      Finset.sum_congr rfl fun r _ => by rw [pow_succ']; ring
    rw [hsh]
    have h1 := Finset.sum_range_succ' (fun r => (1 / 2 : ℝ) ^ (r + 1) * b r) P
    have h2 := Finset.sum_range_succ (fun r => (1 / 2 : ℝ) ^ (r + 1) * b r) P
    rw [hb_per] at h2
    have hpow : (1 / 2 : ℝ) ^ (P + 1) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ P := by rw [pow_succ']
    rw [hpow] at h2
    norm_num at h1
    linarith
  calc (3 / (1 - (1 / 2 : ℝ) ^ P)) * (∑ r ∈ Finset.range P, (1 / 2 : ℝ) ^ (r + 1) * b r) -
        (1 / 2 : ℝ) * ((3 / (1 - (1 / 2 : ℝ) ^ P)) *
          ∑ r ∈ Finset.range P, (1 / 2 : ℝ) ^ (r + 1) * b (r + 1))
      = (3 / (1 - (1 / 2 : ℝ) ^ P)) *
          ((∑ r ∈ Finset.range P, (1 / 2 : ℝ) ^ (r + 1) * b r) -
            (1 / 2 : ℝ) * ∑ r ∈ Finset.range P, (1 / 2 : ℝ) ^ (r + 1) * b (r + 1)) := by ring
    _ = (3 / (1 - (1 / 2 : ℝ) ^ P)) * ((1 / 2 : ℝ) * (1 - (1 / 2 : ℝ) ^ P) * b 0) := by rw [htele]
    _ = (3 / 2 : ℝ) * b 0 := by field_simp [ne_of_gt h1m]
    _ = if (2 * u) % 3 = 1 then (3 / 2 : ℝ) * f (((2 * u) % 3 ^ N - 1) / 3) else 0 := by
        dsimp only [b]; rw [pow_one]; split_ifs <;> ring

/-- Exact equivalence between Tao's periodic finite-sum `syrStep N f` and the infinite geometric
`tsum` `3 ∑_{v ≥ 1 : 2^v u ≡ 1 mod 3} 2^{-v} f(((2^v u - 1) / 3) % 3^{N-1})`! -/
private lemma syrStep_eq_tsum_b28 {N : ℕ} (hN : 1 ≤ N) (f : ℕ → ℝ) {u : ℕ} (_hu : u < 3 ^ N) :
    syrStep N f u =
      ∑' v : ℕ,
        if (2 ^ (v + 1) * u) % 3 = 1 then
          3 * (1 / 2 : ℝ) ^ (v + 1) * f (((2 ^ (v + 1) * u - 1) / 3) % 3 ^ (N - 1))
        else 0 := by
  by_cases hu3 : u % 3 = 0
  · unfold syrStep
    simp only [hu3, ↓reduceIte]
    have hz :
        (fun v : ℕ =>
          if (2 ^ (v + 1) * u) % 3 = 1 then
            3 * (1 / 2 : ℝ) ^ (v + 1) * f (((2 ^ (v + 1) * u - 1) / 3) % 3 ^ (N - 1))
          else 0) = fun _ => 0 := by
      ext v
      have h0 : (2 ^ (v + 1) * u) % 3 = 0 := by rw [Nat.mul_mod, hu3]; simp
      simp [h0]
    rw [hz]
    exact hasSum_zero.tsum_eq.symm
  · set P := 2 * 3 ^ (N - 1)
    have hP_pos : 0 < P := Nat.mul_pos (by omega) (pow_three_pos_b28 _)
    have h3N : 3 ^ N = 3 * 3 ^ (N - 1) := pow_three_succ_pred_b28 hN
    let g : ℕ → ℝ := fun v =>
      if (2 ^ (v + 1) * u) % 3 = 1 then
        3 * (1 / 2 : ℝ) ^ (v + 1) * f (((2 ^ (v + 1) * u - 1) / 3) % 3 ^ (N - 1))
      else 0
    have hmod_arg : ∀ v : ℕ, (2 ^ (v + 1) * u) % 3 = 1 →
        ((2 ^ (v + 1) * u - 1) / 3) % 3 ^ (N - 1) = (((2 ^ (v + 1) * u) % 3 ^ N) - 1) / 3 := by
      intro v hv
      have hdiv3 : 3 ∣ 3 ^ N := three_dvd_pow_three_b28 hN
      have hm1 : ((2 ^ (v + 1) * u) % 3 ^ N) % 3 = 1 := by
        rw [Nat.mod_mod_of_dvd _ hdiv3]; exact hv
      have hq := Nat.mod_add_div (2 ^ (v + 1) * u) (3 ^ N)
      have h1 : 1 ≤ (2 ^ (v + 1) * u) % 3 ^ N := by omega
      have hsub_eq : 2 ^ (v + 1) * u - 1 =
          ((2 ^ (v + 1) * u) % 3 ^ N - 1) + 3 * (3 ^ (N - 1) * (2 ^ (v + 1) * u / 3 ^ N)) := by
        have hmul : 3 ^ N * (2 ^ (v + 1) * u / 3 ^ N) =
            3 * (3 ^ (N - 1) * (2 ^ (v + 1) * u / 3 ^ N)) := by rw [h3N]; ring
        omega
      have hdiv_eq : (2 ^ (v + 1) * u - 1) / 3 =
          ((2 ^ (v + 1) * u) % 3 ^ N - 1) / 3 + 3 ^ (N - 1) * (2 ^ (v + 1) * u / 3 ^ N) := by
        rw [hsub_eq, Nat.add_mul_div_left _ _ (by omega : 0 < 3)]
      rw [hdiv_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt]
      have hlt : (2 ^ (v + 1) * u) % 3 ^ N < 3 * 3 ^ (N - 1) := by
        rw [← h3N]; exact Nat.mod_lt _ (pow_three_pos_b28 N)
      omega
    have hg_per : ∀ q r : ℕ, g (q * P + r) = ((1 / 2 : ℝ) ^ P) ^ q * g r := by
      intro q r
      dsimp only [g]
      have h2qP : 2 ^ (q * P) % 3 ^ N = 1 := by
        rw [mul_comm, pow_mul, Nat.pow_mod, two_pow_totient_three_mod_b28 hN, one_pow,
          Nat.mod_eq_of_lt]
        calc 1 < 3 ^ 1 := by norm_num
          _ ≤ 3 ^ N := Nat.pow_le_pow_right (by omega) hN
      have hmodN : (2 ^ (q * P + r + 1) * u) % 3 ^ N = (2 ^ (r + 1) * u) % 3 ^ N := by
        rw [show q * P + r + 1 = q * P + (r + 1) by omega, pow_add, mul_assoc,
          Nat.mul_mod, h2qP, one_mul, Nat.mod_mod]
      have hmod3 : (2 ^ (q * P + r + 1) * u) % 3 = (2 ^ (r + 1) * u) % 3 := by
        calc (2 ^ (q * P + r + 1) * u) % 3
            = ((2 ^ (q * P + r + 1) * u) % 3 ^ N) % 3 :=
              (Nat.mod_mod_of_dvd _ (three_dvd_pow_three_b28 hN)).symm
          _ = ((2 ^ (r + 1) * u) % 3 ^ N) % 3 := by rw [hmodN]
          _ = (2 ^ (r + 1) * u) % 3 := Nat.mod_mod_of_dvd _ (three_dvd_pow_three_b28 hN)
      by_cases hr1 : (2 ^ (r + 1) * u) % 3 = 1
      · have hq1 : (2 ^ (q * P + r + 1) * u) % 3 = 1 := hmod3.trans hr1
        simp only [hr1, hq1, ↓reduceIte]
        rw [hmod_arg (q * P + r) hq1, hmod_arg r hr1, hmodN,
          show q * P + r + 1 = q * P + (r + 1) by omega, pow_add, mul_comm q P, pow_mul]
        ring
      · have hq0 : ¬ ((2 ^ (q * P + r + 1) * u) % 3 = 1) := by rwa [hmod3]
        simp only [hr1, hq0, ↓reduceIte, mul_zero]
    -- Show HasSum g (∑ r < P, (1 - (1/2)^P)⁻¹ * g r) by splitting g = ∑_{r < P} g_r!
    have hgeom : HasSum (fun q : ℕ => ((1 / 2 : ℝ) ^ P) ^ q) (1 - (1 / 2 : ℝ) ^ P)⁻¹ :=
      hasSum_geometric_of_lt_one (by positivity) (pow_lt_one₀ (by norm_num) (by norm_num) (by omega))
    have h_slice : ∀ r ∈ Finset.range P,
        HasSum (fun v : ℕ => if v % P = r then g v else 0) ((1 - (1 / 2 : ℝ) ^ P)⁻¹ * g r) := by
      intro r hr
      have hr_lt : r < P := Finset.mem_range.1 hr
      have hinj : Function.Injective (fun q : ℕ => q * P + r) := by
        intro q1 q2 hq
        dsimp only at hq
        have : q1 * P = q2 * P := by omega
        exact Nat.eq_of_mul_eq_mul_right hP_pos this
      have hzero_out : ∀ v ∉ Set.range (fun q : ℕ => q * P + r),
          (if v % P = r then g v else 0) = 0 := by
        intro v hv
        have hne : v % P ≠ r := by
          intro heq
          apply hv
          refine ⟨v / P, ?_⟩
          have hdiv := Nat.div_add_mod v P
          rw [heq] at hdiv
          linarith
        simp [hne]
      rw [← hinj.hasSum_iff hzero_out]
      have hcomp : (fun q : ℕ => if (q * P + r) % P = r then g (q * P + r) else 0) =
          (fun q : ℕ => ((1 / 2 : ℝ) ^ P) ^ q * g r) := by
        ext q
        have hmod : (q * P + r) % P = r := by
          rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr_lt]
        simp only [hmod, ↓reduceIte]
        exact hg_per q r
      change HasSum (fun q : ℕ => if (q * P + r) % P = r then g (q * P + r) else 0) _
      rw [hcomp]
      simpa [mul_comm] using hgeom.mul_right (g r)
    have h_g_sum : HasSum (fun v : ℕ => ∑ r ∈ Finset.range P, if v % P = r then g v else 0)
        (∑ r ∈ Finset.range P, (1 - (1 / 2 : ℝ) ^ P)⁻¹ * g r) :=
      hasSum_sum h_slice
    have h_g_eq : (fun v : ℕ => ∑ r ∈ Finset.range P, if v % P = r then g v else 0) = g := by
      ext v
      rw [Finset.sum_ite_eq (Finset.range P) (v % P) (fun _ => g v)]
      simp [Finset.mem_range, Nat.mod_lt v hP_pos]
    rw [h_g_eq] at h_g_sum
    rw [h_g_sum.tsum_eq]
    unfold syrStep
    simp only [hu3, ↓reduceIte]
    rw [← Finset.mul_sum, div_eq_mul_inv, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    dsimp only [g]
    by_cases hr1 : (2 ^ (r + 1) * u) % 3 = 1
    · simp only [hr1, ↓reduceIte]
      rw [hmod_arg r hr1]; ring
    · simp only [hr1, ↓reduceIte, mul_zero]

/-- On functions vanishing on multiples of `3`, Tao's `syrStep N` IS IDENTICALLY `liftOpR N 1`! -/
private lemma syrStep_eq_liftOpR_one_b28 {N : ℕ} (hN : 2 ≤ N) {f : ℕ → ℝ}
    (hf0 : ∀ x < 3 ^ (N - 1), x % 3 = 0 → f x = 0) {u : ℕ} (hu : u ∈ U3 N) :
    syrStep N f u = liftOpR N 1 f u := by
  have hd : ∀ v ∈ U3 N, h3 1 * (syrStep N f v - liftOpR N 1 f v) -
      (2 : ℝ) ^ (-(1 : ℝ)) * (syrStep N f (dbl3 N v) - liftOpR N 1 f (dbl3 N v)) = 0 := by
    intro v hv
    have h1 := syrStep_telescope_b28 (by omega) f hv
    have h2 := liftOpR_telescope_b28 hN 1 f hv
    rw [h3_one_b28] at h2 ⊢
    norm_num at h2 ⊢
    have hact_eq :
        (if (2 * v) % 3 = 1 then (3 / 2 : ℝ) * f (((2 * v) % 3 ^ N - 1) / 3) else 0) =
        (if v % 9 = 2 ∨ v % 9 = 8 then (3 / 2 : ℝ) * f (oddBase3 N v) else 0) := by
      have hv' := mem_U3_iff_b28.1 hv
      have h3N : 3 ^ N = 3 * 3 ^ (N - 1) := pow_three_succ_pred_b28 (by omega)
      have h9N : 9 ∣ 3 ^ N := nine_dvd_pow_three_b28 hN
      by_cases h2v : (2 * v) % 3 = 1
      · simp only [h2v, ↓reduceIte]
        have hlt_arg : ((2 * v) % 3 ^ N - 1) / 3 < 3 ^ (N - 1) := by
          have : (2 * v) % 3 ^ N < 3 * 3 ^ (N - 1) := by
            rw [← h3N]; exact Nat.mod_lt _ (pow_three_pos_b28 N)
          omega
        by_cases h9 : v % 9 = 2 ∨ v % 9 = 8
        · simp only [h9, ↓reduceIte]
          congr 2
          -- Show ((2 * v) % 3^N - 1) / 3 = oddBase3 N v
          unfold oddBase3
          have hq := Nat.mod_add_div (2 * v) (3 ^ N)
          have h1_le : 1 ≤ (2 * v) % 3 ^ N := by
            have : ((2 * v) % 3 ^ N) % 3 = 1 := by
              rw [Nat.mod_mod_of_dvd _ (three_dvd_pow_three_b28 (by omega))]; exact h2v
            omega
          have hsub_eq : 2 * v - 1 = ((2 * v) % 3 ^ N - 1) + 3 * (3 ^ (N - 1) * (2 * v / 3 ^ N)) := by
            have hmul : 3 ^ N * (2 * v / 3 ^ N) = 3 * (3 ^ (N - 1) * (2 * v / 3 ^ N)) := by
              rw [h3N]; ring
            omega
          have hdiv_eq : (2 * v - 1) / 3 = ((2 * v) % 3 ^ N - 1) / 3 + 3 ^ (N - 1) * (2 * v / 3 ^ N) := by
            rw [hsub_eq, Nat.add_mul_div_left _ _ (by omega : 0 < 3)]
          rw [hdiv_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt_arg]
        · simp only [h9, ↓reduceIte]
          -- Here v % 9 = 5, so ((2*v) % 3^N - 1) / 3 ≡ 0 (mod 3), hence f = 0!
          have hv9 : v % 9 = 5 := by omega
          have h2v9 : ((2 * v) % 3 ^ N) % 9 = 1 := by
            rw [Nat.mod_mod_of_dvd _ h9N]; omega
          have harg3 : (((2 * v) % 3 ^ N - 1) / 3) % 3 = 0 := by omega
          rw [hf0 _ hlt_arg harg3, mul_zero]
      · have hnot9 : ¬ (v % 9 = 2 ∨ v % 9 = 8) := by omega
        simp only [h2v, hnot9, ↓reduceIte]
    linarith
  have hzero := resolvent_homog_zero_b28 (by omega) 1 hd u hu
  linarith

/-- Exact `U_3(N)` top-trit fiber-mean consistency for `liftOpR`: if `coarseProj N f = g`, then
`coarseProj (N+1) (liftOpR (N+1) γ f) = liftOpR N γ g` (`∀ N ≥ 2`), and at `N = 1`,
`coarseProj 2 (perronZ γ 2) = perronZ γ 1`! -/
private lemma coarseProj_dbl3_b28 {k : ℕ} (hk : 2 ≤ k) (f : ℕ → ℝ) {v : ℕ} (hv : v ∈ U3 (k - 1)) :
    coarseProj k (fun u => f (dbl3 k u)) v = coarseProj k f (dbl3 (k - 1) v) := by
  have hv' := mem_U3_iff_b28.1 hv
  have h3k : 3 ^ k = 3 * 3 ^ (k - 1) := pow_three_succ_pred_b28 (by omega)
  unfold coarseProj
  rw [Nat.mod_eq_of_lt hv'.1, Nat.mod_eq_of_lt dbl3_lt_b28]
  congr 1
  -- Show j ↦ dbl3 k (v + j * 3^(k-1)) permutes {dbl3 (k-1) v + t * 3^(k-1) | t < 3}
  have hmap : ∀ j < 3, ∃ t < 3, dbl3 k (v + j * 3 ^ (k - 1)) = dbl3 (k - 1) v + t * 3 ^ (k - 1) := by
    intro j hj
    have hd_mod : dbl3 k (v + j * 3 ^ (k - 1)) % 3 ^ (k - 1) = dbl3 (k - 1) v := by
      unfold dbl3
      rw [Nat.mod_mod_of_dvd _ ⟨3, by rw [h3k, mul_comm]⟩,
        show 2 * (v + j * 3 ^ (k - 1)) = 2 * v + (2 * j) * 3 ^ (k - 1) by ring,
        Nat.add_mul_mod_self_right]
    refine ⟨dbl3 k (v + j * 3 ^ (k - 1)) / 3 ^ (k - 1), ?_, ?_⟩
    · have hlt := dbl3_lt_b28 (k := k) (u := v + j * 3 ^ (k - 1))
      exact Nat.div_lt_of_lt_mul (by rw [mul_comm (3 ^ (k - 1)) 3, ← h3k]; exact hlt)
    · have hq := Nat.mod_add_div (dbl3 k (v + j * 3 ^ (k - 1))) (3 ^ (k - 1))
      rw [hd_mod] at hq
      linarith
  -- Direct 3-element permutation by Finset.sum_bij using t = dbl3 k (v + j * 3^(k-1)) / 3^(k-1)!
  refine Finset.sum_bij (fun j _ => dbl3 k (v + j * 3 ^ (k - 1)) / 3 ^ (k - 1)) ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_range] at hj ⊢
    have hlt := dbl3_lt_b28 (k := k) (u := v + j * 3 ^ (k - 1))
    exact Nat.div_lt_of_lt_mul (by rw [mul_comm (3 ^ (k - 1)) 3, ← h3k]; exact hlt)
  · intro j1 hj1 j2 hj2 hdiv
    rw [Finset.mem_range] at hj1 hj2
    obtain ⟨t1, _, ht1⟩ := hmap j1 hj1
    obtain ⟨t2, _, ht2⟩ := hmap j2 hj2
    have hd_eq : dbl3 k (v + j1 * 3 ^ (k - 1)) = dbl3 k (v + j2 * 3 ^ (k - 1)) := by
      have hq1 := Nat.mod_add_div (dbl3 k (v + j1 * 3 ^ (k - 1))) (3 ^ (k - 1))
      have hq2 := Nat.mod_add_div (dbl3 k (v + j2 * 3 ^ (k - 1))) (3 ^ (k - 1))
      have hm1 : dbl3 k (v + j1 * 3 ^ (k - 1)) % 3 ^ (k - 1) = dbl3 (k - 1) v := by
        rw [ht1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt dbl3_lt_b28]
      have hm2 : dbl3 k (v + j2 * 3 ^ (k - 1)) % 3 ^ (k - 1) = dbl3 (k - 1) v := by
        rw [ht2, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt dbl3_lt_b28]
      rw [hm1] at hq1; rw [hm2] at hq2; rw [hdiv] at hq1; omega
    have hlt1 : v + j1 * 3 ^ (k - 1) < 3 ^ k := by rw [h3k]; nlinarith [hv'.1]
    have hlt2 : v + j2 * 3 ^ (k - 1) < 3 ^ k := by rw [h3k]; nlinarith [hv'.1]
    have h1 := half3_dbl3_b28 hlt1
    have h2 := half3_dbl3_b28 hlt2
    rw [hd_eq] at h1
    have heq : v + j1 * 3 ^ (k - 1) = v + j2 * 3 ^ (k - 1) := h1.symm.trans h2
    have hpos := pow_three_pos_b28 (k - 1)
    nlinarith
  · intro t ht
    rw [Finset.mem_range] at ht
    set w := dbl3 (k - 1) v + t * 3 ^ (k - 1)
    have hw_lt : w < 3 ^ k := by
      dsimp only [w]; rw [h3k]; have := dbl3_lt_b28 (k := k - 1) (u := v); nlinarith
    set u := half3 k w
    have hu_lt : u < 3 ^ k := half3_lt_b28 hw_lt
    have hdbl_u : dbl3 k u = w := dbl3_half3_b28 hw_lt
    have hu_mod : u % 3 ^ (k - 1) = v := by
      have hd_mod : dbl3 (k - 1) (u % 3 ^ (k - 1)) = dbl3 (k - 1) v := by
        unfold dbl3
        have h1 : (2 * (u % 3 ^ (k - 1))) % 3 ^ (k - 1) = (2 * u) % 3 ^ (k - 1) := by
          simp [Nat.mul_mod]
        have hdv : 3 ^ (k - 1) ∣ 3 ^ k := ⟨3, by rw [h3k, mul_comm]⟩
        rw [h1, ← Nat.mod_mod_of_dvd (2 * u) hdv]
        change dbl3 k u % 3 ^ (k - 1) = dbl3 (k - 1) v
        rw [hdbl_u]
        dsimp only [w]
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt dbl3_lt_b28]
      have h1 := half3_dbl3_b28 (Nat.mod_lt u (pow_three_pos_b28 (k - 1)))
      have h2 := half3_dbl3_b28 hv'.1
      rw [hd_mod] at h1; exact h1.symm.trans h2
    refine ⟨u / 3 ^ (k - 1), Finset.mem_range.2 (Nat.div_lt_of_lt_mul (by rw [mul_comm, ← h3k]; exact hu_lt)), ?_⟩
    have hu_rec : v + u / 3 ^ (k - 1) * 3 ^ (k - 1) = u := by
      have hq := Nat.mod_add_div u (3 ^ (k - 1))
      rw [hu_mod] at hq; linarith
    rw [hu_rec, hdbl_u]
    dsimp only [w]
    rw [Nat.add_mul_div_right _ _ (pow_three_pos_b28 _), Nat.div_eq_of_lt dbl3_lt_b28, zero_add]
  · intro j hj
    rw [Finset.mem_range] at hj
    obtain ⟨t, _, ht⟩ := hmap j hj
    have hdiv : dbl3 k (v + j * 3 ^ (k - 1)) / 3 ^ (k - 1) = t := by
      rw [ht, Nat.add_mul_div_right _ _ (pow_three_pos_b28 _), Nat.div_eq_of_lt dbl3_lt_b28, zero_add]
    dsimp only
    rw [hdiv, ht]

/-- Exact fiber-summation identity for `oddBase3`: for `k ≥ 3` and `v ∈ Act3 (k - 1)`,
as `j` runs over `{0, 1, 2}`, `oddBase3 k (v + j · 3^{k-1})` permutes `{oddLift3 (k-1) v t | t < 3}`! -/
private lemma sum_oddBase3_fiber_b28 {α : Type*} [AddCommMonoid α] {k : ℕ} (hk : 3 ≤ k)
    (f : ℕ → α) {v : ℕ} (hv : v ∈ Act3 (k - 1)) :
    ∑ j ∈ Finset.range 3, f (oddBase3 k (v + j * 3 ^ (k - 1))) =
      ∑ t ∈ Finset.range 3, f (oddLift3 (k - 1) v t) := by
  have hv' := mem_Act3_iff_b28.1 hv
  have h3k1 : 3 ^ (k - 1) = 3 * 3 ^ (k - 2) := pow_three_succ_pred_b28 (by omega)
  have h1 : 1 ≤ 2 * v := by omega
  have hval : ∀ j < 3, oddBase3 k (v + j * 3 ^ (k - 1)) =
      oddBase3 (k - 1) v + ((2 * j + ((2 * v - 1) / 3) / 3 ^ (k - 2)) % 3) * 3 ^ (k - 2) := by
    intro j hj
    unfold oddBase3
    have hsub1 : k - 1 - 1 = k - 2 := by omega
    rw [hsub1]
    have hdiff : 2 * (v + j * 3 ^ (k - 1)) - 1 = (2 * v - 1) + 3 * (2 * j * 3 ^ (k - 2)) := by
      have hmul : 2 * (j * 3 ^ (k - 1)) = 3 * (2 * j * 3 ^ (k - 2)) := by rw [h3k1]; ring
      omega
    have hdiv : (2 * (v + j * 3 ^ (k - 1)) - 1) / 3 = (2 * v - 1) / 3 + 2 * j * 3 ^ (k - 2) := by
      rw [hdiff, Nat.add_mul_div_left _ _ (by omega : 0 < 3)]
    rw [hdiv, h3k1]
    set q := (2 * v - 1) / 3
    set M := 3 ^ (k - 2)
    have hM_pos : 0 < M := pow_three_pos_b28 _
    have hq_decomp := Nat.mod_add_div q M
    have hrew : q + 2 * j * M = q % M + (2 * j + q / M) * M := by linarith
    rw [hrew]
    set s := 2 * j + q / M
    have hs_decomp := Nat.mod_add_div s 3
    have hrew2 : q % M + s * M = (q % M + (s % 3) * M) + (s / 3) * (3 * M) := by
      have : s = s % 3 + 3 * (s / 3) := hs_decomp.symm
      calc q % M + s * M = q % M + (s % 3 + 3 * (s / 3)) * M := by rw [← this]
        _ = (q % M + (s % 3) * M) + (s / 3) * (3 * M) := by ring
    rw [hrew2, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt]
    have hlt1 : q % M < M := Nat.mod_lt q hM_pos
    have hlt2 : s % 3 < 3 := Nat.mod_lt s (by omega)
    nlinarith
  set off := ((2 * v - 1) / 3) / 3 ^ (k - 2)
  refine Finset.sum_bij (fun j _ => (2 * j + off) % 3) ?_ ?_ ?_ ?_
  · intro j _; exact Finset.mem_range.2 (Nat.mod_lt _ (by omega))
  · intro j1 hj1 j2 hj2 heq
    rw [Finset.mem_range] at hj1 hj2; omega
  · intro t ht
    rw [Finset.mem_range] at ht
    refine ⟨(2 * (t + 3 - off % 3)) % 3, Finset.mem_range.2 (Nat.mod_lt _ (by omega)), ?_⟩
    omega
  · intro j hj
    rw [Finset.mem_range] at hj
    rw [hval j hj]
    unfold oddLift3
    have hsub : k - 1 - 1 = k - 2 := by omega
    rw [hsub]

/-- Exact commutation `coarseProj (k+1) (Tgamma (k+1) γ f) v = Aunif3 k γ f v` (`∀ k ≥ 2, v ∈ U3 k`). -/
private lemma coarseProj_Tgamma_eq_Aunif3_b28 {k : ℕ} (hk : 2 ≤ k) (γ : ℝ) (f : ℕ → ℝ)
    {v : ℕ} (hv : v ∈ U3 k) :
    coarseProj (k + 1) (Tgamma (k + 1) γ f) v = Aunif3 k γ f v := by
  have hv' := mem_U3_iff_b28.1 hv
  have hsub : k + 1 - 1 = k := by omega
  have h9k : 9 ∣ 3 ^ k := nine_dvd_pow_three_b28 hk
  unfold coarseProj Tgamma Aunif3
  rw [hsub, Nat.mod_eq_of_lt hv'.1, Finset.sum_add_distrib, mul_add]
  congr 1
  · have hconst : ∀ j ∈ Finset.range 3,
        (2 : ℝ) ^ (-γ) * f ((2 * (v + j * 3 ^ k)) % 3 ^ k) = (2 : ℝ) ^ (-γ) * f (dbl3 k v) := by
      intro j _
      unfold dbl3
      rw [show 2 * (v + j * 3 ^ k) = 2 * v + (2 * j) * 3 ^ k by ring, Nat.add_mul_mod_self_right]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range]
    simp [nsmul_eq_mul]
  · by_cases hact : v % 9 = 2 ∨ v % 9 = 8
    · have hact_j : ∀ j ∈ Finset.range 3,
          (if (v + j * 3 ^ k) % 9 = 2 ∨ (v + j * 3 ^ k) % 9 = 8 then
            ((3 : ℝ) / 2) ^ γ * f (oddBase3 (k + 1) (v + j * 3 ^ k))
          else 0) = ((3 : ℝ) / 2) ^ γ * f (oddBase3 (k + 1) (v + j * 3 ^ k)) := by
        intro j _
        rcases h9k with ⟨q, hq⟩
        have hm9 : (v + j * 3 ^ k) % 9 = v % 9 := by
          rw [hq, show v + j * (9 * q) = v + (j * q) * 9 by ring, Nat.add_mul_mod_self_right]
        simp only [hm9, hact, ↓reduceIte]
      simp only [hact, ↓reduceIte]
      rw [Finset.sum_congr rfl hact_j, ← Finset.mul_sum]
      have hvA : v ∈ Act3 k := Finset.mem_filter.2 ⟨hv, hact⟩
      have hfib := sum_oddBase3_fiber_b28 (k := k + 1) (by omega) f (by rwa [hsub])
      rw [hsub] at hfib
      rw [hfib]; ring
    · simp only [hact, ↓reduceIte]
      have hzero : ∀ j ∈ Finset.range 3,
          (if (v + j * 3 ^ k) % 9 = 2 ∨ (v + j * 3 ^ k) % 9 = 8 then
            ((3 : ℝ) / 2) ^ γ * f (oddBase3 (k + 1) (v + j * 3 ^ k))
          else 0) = 0 := by
        intro j _
        rcases h9k with ⟨q, hq⟩
        have hm9 : (v + j * 3 ^ k) % 9 = v % 9 := by
          rw [hq, show v + j * (9 * q) = v + (j * q) * 9 by ring, Nat.add_mul_mod_self_right]
        simp only [hm9, hact, ↓reduceIte]
      rw [Finset.sum_congr rfl hzero, Finset.sum_const_zero, mul_zero]

/-- Exact fiber-mean lifting of `liftOpR`: for `j ≥ 3` and `v ∈ U_3(j - 1)`,
`coarseProj j (liftOpR j γ f) v = liftOpR (j - 1) γ (coarseProj (j - 1) f) v`! -/
private lemma coarseProj_liftOpR_b28 {j : ℕ} (hj : 3 ≤ j) (γ : ℝ) (f : ℕ → ℝ)
    {v : ℕ} (hv : v ∈ U3 (j - 1)) :
    coarseProj j (liftOpR j γ f) v = liftOpR (j - 1) γ (coarseProj (j - 1) f) v := by
  have hd : ∀ w ∈ U3 (j - 1),
      h3 γ * (coarseProj j (liftOpR j γ f) w - liftOpR (j - 1) γ (coarseProj (j - 1) f) w) -
      (2 : ℝ) ^ (-γ) * (coarseProj j (liftOpR j γ f) (dbl3 (j - 1) w) -
        liftOpR (j - 1) γ (coarseProj (j - 1) f) (dbl3 (j - 1) w)) = 0 := by
    intro w hw
    have hw' := mem_U3_iff_b28.1 hw
    have h9 : 9 ∣ 3 ^ (j - 1) := nine_dvd_pow_three_b28 (by omega)
    have h3j : 3 ^ j = 3 * 3 ^ (j - 1) := pow_three_succ_pred_b28 (by omega)
    have h3d : 3 ∣ 3 ^ (j - 1) := three_dvd_pow_three_b28 (by omega)
    have htel_lo := liftOpR_telescope_b28 (j := j - 1) (by omega) γ (coarseProj (j - 1) f) hw
    have hcdbl := coarseProj_dbl3_b28 (k := j) (by omega) (liftOpR j γ f) hw
    have htel_hi :
        h3 γ * coarseProj j (liftOpR j γ f) w -
          (2 : ℝ) ^ (-γ) * coarseProj j (liftOpR j γ f) (dbl3 (j - 1) w) =
        if w % 9 = 2 ∨ w % 9 = 8 then
          ((3 : ℝ) / 2) ^ γ * coarseProj (j - 1) f (oddBase3 (j - 1) w)
        else 0 := by
      rw [← hcdbl]
      unfold coarseProj
      rw [Nat.mod_eq_of_lt hw'.1]
      have hcomb :
          h3 γ * ((1 / 3 : ℝ) * ∑ t ∈ Finset.range 3, liftOpR j γ f (w + t * 3 ^ (j - 1))) -
          (2 : ℝ) ^ (-γ) * ((1 / 3 : ℝ) * ∑ t ∈ Finset.range 3,
            liftOpR j γ f (dbl3 j (w + t * 3 ^ (j - 1)))) =
          (1 / 3 : ℝ) * ∑ t ∈ Finset.range 3,
            (h3 γ * liftOpR j γ f (w + t * 3 ^ (j - 1)) -
              (2 : ℝ) ^ (-γ) * liftOpR j γ f (dbl3 j (w + t * 3 ^ (j - 1)))) := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
      rw [hcomb]
      have hmem_t : ∀ t ∈ Finset.range 3, w + t * 3 ^ (j - 1) ∈ U3 j := by
        intro t ht
        rw [Finset.mem_range] at ht
        rw [mem_U3_iff_b28]
        refine ⟨by rw [h3j]; nlinarith [hw'.1], ?_⟩
        rcases h3d with ⟨q, hq⟩
        rw [hq, show w + t * (3 * q) = w + 3 * (t * q) by ring, Nat.add_mul_mod_self_left]
        exact hw'.2
      have htel_sum :
          ∑ t ∈ Finset.range 3,
            (h3 γ * liftOpR j γ f (w + t * 3 ^ (j - 1)) -
              (2 : ℝ) ^ (-γ) * liftOpR j γ f (dbl3 j (w + t * 3 ^ (j - 1)))) =
          ∑ t ∈ Finset.range 3,
            if (w + t * 3 ^ (j - 1)) % 9 = 2 ∨ (w + t * 3 ^ (j - 1)) % 9 = 8 then
              ((3 : ℝ) / 2) ^ γ * f (oddBase3 j (w + t * 3 ^ (j - 1)))
            else 0 :=
        Finset.sum_congr rfl fun t ht => liftOpR_telescope_b28 (by omega) γ f (hmem_t t ht)
      rw [htel_sum]
      by_cases hact : w % 9 = 2 ∨ w % 9 = 8
      · simp only [hact, ↓reduceIte]
        have hact_t : ∀ t ∈ Finset.range 3,
            (if (w + t * 3 ^ (j - 1)) % 9 = 2 ∨ (w + t * 3 ^ (j - 1)) % 9 = 8 then
              ((3 : ℝ) / 2) ^ γ * f (oddBase3 j (w + t * 3 ^ (j - 1)))
            else 0) = ((3 : ℝ) / 2) ^ γ * f (oddBase3 j (w + t * 3 ^ (j - 1))) := by
          intro t _
          rcases h9 with ⟨q, hq⟩
          have hm9 : (w + t * 3 ^ (j - 1)) % 9 = w % 9 := by
            rw [hq, show w + t * (9 * q) = w + (t * q) * 9 by ring, Nat.add_mul_mod_self_right]
          simp only [hm9, hact, ↓reduceIte]
        rw [Finset.sum_congr rfl hact_t, ← Finset.mul_sum]
        have hwA : w ∈ Act3 (j - 1) := Finset.mem_filter.2 ⟨hw, hact⟩
        rw [sum_oddBase3_fiber_b28 hj f hwA]
        unfold oddLift3
        have hob_lt : oddBase3 (j - 1) w < 3 ^ (j - 1 - 1) :=
          Nat.mod_lt _ (pow_three_pos_b28 _)
        rw [Nat.mod_eq_of_lt hob_lt]; ring
      · simp only [hact, ↓reduceIte]
        have hzero : ∀ t ∈ Finset.range 3,
            (if (w + t * 3 ^ (j - 1)) % 9 = 2 ∨ (w + t * 3 ^ (j - 1)) % 9 = 8 then
              ((3 : ℝ) / 2) ^ γ * f (oddBase3 j (w + t * 3 ^ (j - 1)))
            else 0) = 0 := by
          intro t _
          rcases h9 with ⟨q, hq⟩
          have hm9 : (w + t * 3 ^ (j - 1)) % 9 = w % 9 := by
            rw [hq, show w + t * (9 * q) = w + (t * q) * 9 by ring, Nat.add_mul_mod_self_right]
          simp only [hm9, hact, ↓reduceIte]
        rw [Finset.sum_congr rfl hzero, Finset.sum_const_zero, mul_zero]
    linarith
  have hzero := resolvent_homog_zero_b28 (by omega) γ hd v hv
  linarith

/-- Exact base consistency `coarseProj 2 (perronZ γ 2) v = perronZ γ 1 v` (`∀ v ∈ U_3(1)`). -/
private lemma coarseProj_perronZ_two_b28 (γ : ℝ) {v : ℕ} (hv : v ∈ U3 1) :
    coarseProj 2 (perronZ γ 2) v = perronZ γ 1 v := by
  have hh3_pos : 0 < h3 γ := h3_pos_b28 γ
  have hw2_pos : 0 < (2 : ℝ) ^ (-γ) := Real.rpow_pos_of_pos (by norm_num) _
  have hsum_pos : 0 < (2 : ℝ) ^ (-γ) + h3 γ := by linarith
  have hw32 : ((3 : ℝ) / 2) ^ γ = 3 * (h3 γ - (2 : ℝ) ^ (-γ)) := by
    unfold h3 hGen; norm_num; ring
  have h1_mem : (1 : ℕ) ∈ U3 1 := by rw [mem_U3_iff_b28]; norm_num
  have h2_mem : (2 : ℕ) ∈ U3 1 := by rw [mem_U3_iff_b28]; norm_num
  have htel_v : ∀ w ∈ U3 1,
      h3 γ * coarseProj 2 (perronZ γ 2) w -
        (2 : ℝ) ^ (-γ) * coarseProj 2 (perronZ γ 2) (dbl3 1 w) =
      if w = 2 then 2 * (h3 γ - (2 : ℝ) ^ (-γ)) else 0 := by
    intro w hw
    have hw' := mem_U3_iff_b28.1 hw
    have hcdbl := coarseProj_dbl3_b28 (k := 2) (by omega) (perronZ γ 2) hw
    rw [← hcdbl]
    unfold coarseProj
    rw [show 2 - 1 = 1 by omega, Nat.mod_eq_of_lt hw'.1, pow_one]
    dsimp only
    have hcomb :
        h3 γ * ((1 / 3 : ℝ) * ∑ t ∈ Finset.range 3, perronZ γ 2 (w + t * 3)) -
        (2 : ℝ) ^ (-γ) * ((1 / 3 : ℝ) * ∑ t ∈ Finset.range 3, perronZ γ 2 (dbl3 2 (w + t * 3))) =
        (1 / 3 : ℝ) * ∑ t ∈ Finset.range 3,
          (h3 γ * perronZ γ 2 (w + t * 3) - (2 : ℝ) ^ (-γ) * perronZ γ 2 (dbl3 2 (w + t * 3))) := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
    rw [hcomb]
    have hmem_t : ∀ t ∈ Finset.range 3, w + t * 3 ∈ U3 2 := by
      intro t ht
      rw [Finset.mem_range] at ht
      rw [mem_U3_iff_b28]; omega
    have hsum_tel :
        ∑ t ∈ Finset.range 3,
          (h3 γ * perronZ γ 2 (w + t * 3) - (2 : ℝ) ^ (-γ) * perronZ γ 2 (dbl3 2 (w + t * 3))) =
        ∑ t ∈ Finset.range 3,
          if (w + t * 3) % 9 = 2 ∨ (w + t * 3) % 9 = 8 then
            ((3 : ℝ) / 2) ^ γ * perronZ γ 1 (oddBase3 2 (w + t * 3))
          else 0 :=
      Finset.sum_congr rfl fun t ht => liftOpR_telescope_b28 (j := 2) (by omega) γ (perronZ γ 1) (hmem_t t ht)
    rw [hsum_tel, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    have hw_cases : w = 1 ∨ w = 2 := by omega
    rcases hw_cases with rfl | rfl
    · simp
    · simp only [↓reduceIte]
      have hact5 : ¬ ((2 + 1 * 3) % 9 = 2 ∨ (2 + 1 * 3) % 9 = 8) := by omega
      simp only [show (2 + 0 * 3) % 9 = 2 from rfl, show (2 + 2 * 3) % 9 = 8 from rfl,
        hact5, true_or, or_true, ↓reduceIte, add_zero]
      have hob2 : oddBase3 2 (2 + 0 * 3) = 1 := by decide
      have hob8 : oddBase3 2 (2 + 2 * 3) = 2 := by decide
      rw [hob2, hob8]
      unfold perronZ
      have h13 : (1 : ℕ) % 3 = 1 := rfl
      have h23 : (2 : ℕ) % 3 ≠ 1 := by omega
      simp only [h13, h23, ↓reduceIte]
      rw [hw32]
      field_simp [ne_of_gt hsum_pos]
  have heq1 := htel_v 1 h1_mem
  have heq2 := htel_v 2 h2_mem
  have hd1 : dbl3 1 1 = 2 := by decide
  have hd2 : dbl3 1 2 = 1 := by decide
  rw [hd1] at heq1; rw [hd2] at heq2
  simp only [show (1 : ℕ) ≠ 2 by omega, ↓reduceIte] at heq1
  simp only [↓reduceIte] at heq2
  set m1 := coarseProj 2 (perronZ γ 2) 1
  set m2 := coarseProj 2 (perronZ γ 2) 2
  have hdet_pos : 0 < h3 γ ^ 2 - ((2 : ℝ) ^ (-γ)) ^ 2 := by
    have := h3_gt_two_neg_pow_b28 γ; nlinarith
  have hm1_eq : m1 = 2 * (2 : ℝ) ^ (-γ) / ((2 : ℝ) ^ (-γ) + h3 γ) := by
    have hlin : (h3 γ ^ 2 - ((2 : ℝ) ^ (-γ)) ^ 2) * m1 =
        2 * (2 : ℝ) ^ (-γ) * (h3 γ - (2 : ℝ) ^ (-γ)) := by nlinarith
    have hfac : h3 γ ^ 2 - ((2 : ℝ) ^ (-γ)) ^ 2 = (h3 γ - (2 : ℝ) ^ (-γ)) * ((2 : ℝ) ^ (-γ) + h3 γ) := by ring
    have hgap : 0 < h3 γ - (2 : ℝ) ^ (-γ) := sub_pos.2 (h3_gt_two_neg_pow_b28 γ)
    rw [eq_div_iff (ne_of_gt hsum_pos)]
    nlinarith
  have hm2_eq : m2 = 2 * h3 γ / ((2 : ℝ) ^ (-γ) + h3 γ) := by
    have hlin : (h3 γ ^ 2 - ((2 : ℝ) ^ (-γ)) ^ 2) * m2 =
        2 * h3 γ * (h3 γ - (2 : ℝ) ^ (-γ)) := by nlinarith
    have hgap : 0 < h3 γ - (2 : ℝ) ^ (-γ) := sub_pos.2 (h3_gt_two_neg_pow_b28 γ)
    rw [eq_div_iff (ne_of_gt hsum_pos)]
    nlinarith
  have hv_cases : v = 1 ∨ v = 2 := by
    have hv' := mem_U3_iff_b28.1 hv; omega
  rcases hv_cases with rfl | rfl
  · change m1 = _; rw [hm1_eq]; unfold perronZ; simp
  · change m2 = _; rw [hm2_eq]; unfold perronZ; simp

/-- Universal martingale consistency of `perronZ γ`: `coarseProj (N+1) (perronZ γ (N+1)) = perronZ γ N`
for ALL `N ≥ 1`, ALL `γ : ℝ`, ALL `v ∈ U_3(N)`! -/
private lemma coarseProj_perronZ_b28 (γ : ℝ) :
    ∀ N : ℕ, 1 ≤ N → ∀ v ∈ U3 N, coarseProj (N + 1) (perronZ γ (N + 1)) v = perronZ γ N v := by
  intro N
  induction N with
  | zero => intro h; omega
  | succ m ih =>
    intro _ v hv
    cases m with
    | zero => exact coarseProj_perronZ_two_b28 γ hv
    | succ r =>
      have hstep := coarseProj_liftOpR_b28 (j := r + 3) (by omega) γ (perronZ γ (r + 2)) hv
      have hsub : r + 3 - 1 = r + 2 := by omega
      rw [hsub] at hstep
      change coarseProj (r + 3) (liftOpR (r + 3) γ (perronZ γ (r + 2))) v = _
      rw [hstep]
      have hih : ∀ w ∈ U3 (r + 1), coarseProj (r + 2) (perronZ γ (r + 2)) w = perronZ γ (r + 1) w :=
        ih (by omega)
      change liftOpR (r + 2) γ (coarseProj (r + 2) (perronZ γ (r + 2))) v =
        liftOpR (r + 2) γ (perronZ γ (r + 1)) v
      unfold liftOpR
      dsimp only
      congr 1
      refine Finset.sum_congr rfl fun n _ => ?_
      congr 1
      split_ifs with hact
      · have hw_mem : (2 ^ n * v) % 3 ^ (r + 2) ∈ Act3 (r + 2) :=
          mem_Act3_iff_b28.2 ⟨Nat.mod_lt _ (pow_three_pos_b28 _), hact⟩
        have hob := oddBase3_mem_U3_b28 (by omega) hw_mem
        rw [show r + 2 - 1 = r + 1 by omega] at hob
        exact hih _ hob
      · rfl

/-- Exact mean `1` of `perronZ γ N` on `U_3(N)` (`∀ N ≥ 1, ∀ γ : ℝ`). -/
private lemma mean_perronZ_b28 (γ : ℝ) :
    ∀ N : ℕ, 1 ≤ N → (1 / ((U3 N).card : ℝ)) * ∑ u ∈ U3 N, perronZ γ N u = 1 := by
  intro N
  induction N with
  | zero => intro h; omega
  | succ m ih =>
    intro _
    cases m with
    | zero =>
      have hU1 : U3 1 = {1, 2} := by decide
      rw [hU1]
      simp only [Finset.card_insert_of_notMem (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)),
        Finset.card_singleton, Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)),
        Finset.sum_singleton]
      unfold perronZ
      have hsum_pos : 0 < (2 : ℝ) ^ (-γ) + h3 γ := by
        have := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-γ)
        have := h3_pos_b28 γ; linarith
      norm_num
      field_simp [ne_of_gt hsum_pos]
    | succ r =>
      rw [sum_U3_fiber_b28 (by omega)]
      have hsub : r + 1 + 1 - 1 = r + 1 := by omega
      rw [hsub]
      have hfib_sum : ∀ v ∈ U3 (r + 1),
          ∑ j ∈ Finset.range 3, perronZ γ (r + 2) (v + j * 3 ^ (r + 1)) =
            3 * perronZ γ (r + 1) v := by
        intro v hv
        have hc := coarseProj_perronZ_b28 γ (r + 1) (by omega) v hv
        unfold coarseProj at hc
        rw [hsub, Nat.mod_eq_of_lt (mem_U3_iff_b28.1 hv).1] at hc
        linarith
      rw [Finset.sum_congr rfl hfib_sum, ← Finset.mul_sum]
      have hcard : ((U3 (r + 2)).card : ℝ) = 3 * ((U3 (r + 1)).card : ℝ) := by
        rw [card_U3_b28 (by omega), card_U3_b28 (by omega), hsub,
          show r + 1 - 1 = r by omega, pow_succ']
        push_cast; ring
      rw [hcard]
      have hih := ih (by omega)
      have hcp : (0 : ℝ) < ((U3 (r + 1)).card : ℝ) := card_U3_pos_real_b28 (by omega)
      have hrew : (1 / (3 * ((U3 (r + 1)).card : ℝ))) * (3 * ∑ v ∈ U3 (r + 1), perronZ γ (r + 1) v) =
          (1 / ((U3 (r + 1)).card : ℝ)) * ∑ v ∈ U3 (r + 1), perronZ γ (r + 1) v := by
        field_simp [ne_of_gt hcp]
      rw [hrew, hih]

/-- `perronZ γ N` is an EXACT right Perron eigenvector of `Aunif3 N γ` with eigenvalue `h3 γ`
(`∀ N ≥ 2, ∀ γ : ℝ, ∀ u ∈ U_3(N)`). -/
private lemma Aunif3_perronZ_b28 {N : ℕ} (hN : 2 ≤ N) (γ : ℝ) {u : ℕ} (hu : u ∈ U3 N) :
    Aunif3 N γ (perronZ γ N) u = h3 γ * perronZ γ N u := by
  have htel : h3 γ * perronZ γ N u - (2 : ℝ) ^ (-γ) * perronZ γ N (dbl3 N u) =
      if u % 9 = 2 ∨ u % 9 = 8 then ((3 : ℝ) / 2) ^ γ * perronZ γ (N - 1) (oddBase3 N u) else 0 := by
    cases N with
    | zero => omega
    | succ m =>
      cases m with
      | zero => omega
      | succ r =>
        exact liftOpR_telescope_b28 (j := r + 2) (by omega) γ (perronZ γ (r + 1)) hu
  unfold Aunif3
  by_cases hact : u % 9 = 2 ∨ u % 9 = 8
  · simp only [hact, ↓reduceIte] at htel ⊢
    have huA : u ∈ Act3 N := Finset.mem_filter.2 ⟨hu, hact⟩
    have hob : oddBase3 N u ∈ U3 (N - 1) := oddBase3_mem_U3_b28 hN huA
    have hcons := coarseProj_perronZ_b28 γ (N - 1) (by omega) (oddBase3 N u) hob
    have hadd : N - 1 + 1 = N := by omega
    rw [hadd] at hcons
    unfold coarseProj at hcons
    rw [Nat.mod_eq_of_lt (mem_U3_iff_b28.1 hob).1] at hcons
    have hlift_eq : (1 / 3 : ℝ) * ∑ j ∈ Finset.range 3, perronZ γ N (oddLift3 N u j) =
        perronZ γ (N - 1) (oddBase3 N u) := by
      unfold oddLift3; exact hcons
    rw [hlift_eq]; linarith
  · simp only [hact, ↓reduceIte, add_zero] at htel ⊢
    linarith

/-- Exact UNIQUENESS of the mean-`1` right Perron eigenvector of `Aunif3 N γ` (`∀ N ≥ 2, ∀ γ : ℝ`)! -/
private lemma Aunif3_perronZ_unique_b28 :
    ∀ N : ℕ, 2 ≤ N → ∀ (γ : ℝ) (f : ℕ → ℝ),
      (∀ u ∈ U3 N, Aunif3 N γ f u = h3 γ * f u) →
      (1 / ((U3 N).card : ℝ)) * ∑ u ∈ U3 N, f u = 1 →
      ∀ u ∈ U3 N, f u = perronZ γ N u := by
  intro N
  induction N with
  | zero => intro h; omega
  | succ m ih =>
    intro hN γ f hf hmean
    have hmean_coarse : (1 / ((U3 m).card : ℝ)) * ∑ v ∈ U3 m, coarseProj (m + 1) f v = 1 := by
      have hcard : ((U3 (m + 1)).card : ℝ) = 3 * ((U3 m).card : ℝ) := by
        rw [card_U3_b28 (by omega), card_U3_b28 (by omega),
          show m + 1 - 1 = m by omega, pow_three_succ_pred_b28 (by omega)]
        push_cast; ring
      have hsum : ∑ v ∈ U3 m, coarseProj (m + 1) f v = (1 / 3 : ℝ) * ∑ u ∈ U3 (m + 1), f u := by
        rw [sum_U3_fiber_b28 hN, show m + 1 - 1 = m by omega, Finset.mul_sum]
        refine Finset.sum_congr rfl fun v hv => ?_
        unfold coarseProj
        rw [show m + 1 - 1 = m by omega, Nat.mod_eq_of_lt (mem_U3_iff_b28.1 hv).1]
      rw [hsum]
      have hcp : (0 : ℝ) < ((U3 m).card : ℝ) := card_U3_pos_real_b28 (by omega)
      rw [hcard] at hmean
      calc (1 / ((U3 m).card : ℝ)) * ((1 / 3 : ℝ) * ∑ u ∈ U3 (m + 1), f u)
          = (1 / (3 * ((U3 m).card : ℝ))) * ∑ u ∈ U3 (m + 1), f u := by ring
        _ = 1 := hmean
    have hcoarse_eq : ∀ v ∈ U3 m, coarseProj (m + 1) f v = perronZ γ m v := by
      by_cases hm2 : 2 ≤ m
      · -- Show coarseProj (m+1) f is an eigenvector of Aunif3 m γ, then apply IH!
        refine ih hm2 γ (coarseProj (m + 1) f) ?_ hmean_coarse
        intro v hv
        have hv' := mem_U3_iff_b28.1 hv
        have h9m : 9 ∣ 3 ^ m := nine_dvd_pow_three_b28 hm2
        have h3m1 : 3 ^ (m + 1) = 3 * 3 ^ m := pow_three_succ_pred_b28 (by omega)
        have h3d : 3 ∣ 3 ^ m := three_dvd_pow_three_b28 (by omega)
        have hmem_t : ∀ t ∈ Finset.range 3, v + t * 3 ^ m ∈ U3 (m + 1) := by
          intro t ht
          rw [Finset.mem_range] at ht
          rw [mem_U3_iff_b28]
          refine ⟨by rw [h3m1]; nlinarith [hv'.1], ?_⟩
          rcases h3d with ⟨q, hq⟩
          rw [hq, show v + t * (3 * q) = v + 3 * (t * q) by ring, Nat.add_mul_mod_self_left]
          exact hv'.2
        have hcdbl := coarseProj_dbl3_b28 (k := m + 1) hN f hv
        have hsub : m + 1 - 1 = m := by omega
        rw [hsub] at hcdbl
        have havg_eq : h3 γ * coarseProj (m + 1) f v =
            (1 / 3 : ℝ) * ∑ t ∈ Finset.range 3, Aunif3 (m + 1) γ f (v + t * 3 ^ m) := by
          unfold coarseProj
          rw [hsub, Nat.mod_eq_of_lt hv'.1]
          have hmul_sum : h3 γ * ((1 / 3 : ℝ) * ∑ t ∈ Finset.range 3, f (v + t * 3 ^ m)) =
              (1 / 3 : ℝ) * ∑ t ∈ Finset.range 3, h3 γ * f (v + t * 3 ^ m) := by
            rw [← Finset.mul_sum]; ring
          rw [hmul_sum]
          congr 1
          exact Finset.sum_congr rfl fun t ht => (hf _ (hmem_t t ht)).symm
        rw [havg_eq]
        unfold Aunif3
        rw [Finset.sum_add_distrib, mul_add, ← Finset.mul_sum]
        have hterm1 : (1 / 3 : ℝ) * ((2 : ℝ) ^ (-γ) * ∑ t ∈ Finset.range 3, f (dbl3 (m + 1) (v + t * 3 ^ m))) =
            (2 : ℝ) ^ (-γ) * coarseProj (m + 1) f (dbl3 m v) := by
          rw [← hcdbl]; unfold coarseProj; rw [hsub, Nat.mod_eq_of_lt hv'.1]; ring
        rw [hterm1]
        symm
        congr 1
        by_cases hact : v % 9 = 2 ∨ v % 9 = 8
        · simp only [hact, ↓reduceIte]
          have hact_t : ∀ t ∈ Finset.range 3,
              (if (v + t * 3 ^ m) % 9 = 2 ∨ (v + t * 3 ^ m) % 9 = 8 then
                ((3 : ℝ) / 2) ^ γ * ((1 / 3 : ℝ) * ∑ j ∈ Finset.range 3, f (oddLift3 (m + 1) (v + t * 3 ^ m) j))
              else 0) =
              ((3 : ℝ) / 2) ^ γ * coarseProj (m + 1) f (oddBase3 (m + 1) (v + t * 3 ^ m)) := by
            intro t _
            rcases h9m with ⟨q, hq⟩
            have hm9 : (v + t * 3 ^ m) % 9 = v % 9 := by
              rw [hq, show v + t * (9 * q) = v + (t * q) * 9 by ring, Nat.add_mul_mod_self_right]
            simp only [hm9, hact, ↓reduceIte]
            congr 1
            have hob_lt : oddBase3 (m + 1) (v + t * 3 ^ m) < 3 ^ m := by
              unfold oddBase3; rw [hsub]; exact Nat.mod_lt _ (pow_three_pos_b28 m)
            unfold coarseProj oddLift3
            rw [hsub, Nat.mod_eq_of_lt hob_lt]
          rw [Finset.sum_congr rfl hact_t, ← Finset.mul_sum]
          have hvA : v ∈ Act3 m := Finset.mem_filter.2 ⟨hv, hact⟩
          have hfib := sum_oddBase3_fiber_b28 (k := m + 1) (by omega) (coarseProj (m + 1) f)
            (by rwa [hsub])
          rw [hsub] at hfib
          rw [hfib]; ring
        · simp only [hact, ↓reduceIte]
          have hzero : ∀ t ∈ Finset.range 3,
              (if (v + t * 3 ^ m) % 9 = 2 ∨ (v + t * 3 ^ m) % 9 = 8 then
                ((3 : ℝ) / 2) ^ γ * ((1 / 3 : ℝ) * ∑ j ∈ Finset.range 3, f (oddLift3 (m + 1) (v + t * 3 ^ m) j))
              else 0) = 0 := by
            intro t _
            rcases h9m with ⟨q, hq⟩
            have hm9 : (v + t * 3 ^ m) % 9 = v % 9 := by
              rw [hq, show v + t * (9 * q) = v + (t * q) * 9 by ring, Nat.add_mul_mod_self_right]
            simp only [hm9, hact, ↓reduceIte]
          rw [Finset.sum_congr rfl hzero, Finset.sum_const_zero, mul_zero]
      · -- Base case m = 1 (N = 2): average over {1, 4, 7} gives h3 γ * m(1) = 2^{-γ} * m(2)!
        have hm1 : m = 1 := by omega
        subst hm1
        have hU1 : U3 1 = {1, 2} := by decide
        have hmean1 : (coarseProj 2 f 1 + coarseProj 2 f 2) / 2 = 1 := by
          rw [hU1] at hmean_coarse
          simp only [Finset.card_insert_of_notMem (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)),
            Finset.card_singleton, Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)),
            Finset.sum_singleton] at hmean_coarse
          linarith
        have hf1 := hf 1 (by rw [mem_U3_iff_b28]; norm_num)
        have hf4 := hf 4 (by rw [mem_U3_iff_b28]; norm_num)
        have hf7 := hf 7 (by rw [mem_U3_iff_b28]; norm_num)
        unfold Aunif3 at hf1 hf4 hf7
        have hd1 : dbl3 2 1 = 2 := by decide
        have hd4 : dbl3 2 4 = 8 := by decide
        have hd7 : dbl3 2 7 = 5 := by decide
        rw [hd1] at hf1; rw [hd4] at hf4; rw [hd7] at hf7
        simp only [show ¬ ((1 : ℕ) % 9 = 2 ∨ (1 : ℕ) % 9 = 8) by omega,
          show ¬ ((4 : ℕ) % 9 = 2 ∨ (4 : ℕ) % 9 = 8) by omega,
          show ¬ ((7 : ℕ) % 9 = 2 ∨ (7 : ℕ) % 9 = 8) by omega, ↓reduceIte, add_zero] at hf1 hf4 hf7
        have hrel : h3 γ * coarseProj 2 f 1 = (2 : ℝ) ^ (-γ) * coarseProj 2 f 2 := by
          unfold coarseProj
          rw [show 2 - 1 = 1 by omega, pow_one]
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
          norm_num
          linarith
        have hsum_pos : 0 < (2 : ℝ) ^ (-γ) + h3 γ := by
          have := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-γ)
          have := h3_pos_b28 γ; linarith
        have hsum2 : coarseProj 2 f 1 + coarseProj 2 f 2 = 2 := by linarith
        intro v hv
        have hv_cases : v = 1 ∨ v = 2 := by have := mem_U3_iff_b28.1 hv; omega
        rcases hv_cases with rfl | rfl
        · unfold perronZ; simp only [show (1 : ℕ) % 3 = 1 from rfl, ↓reduceIte]
          change coarseProj 2 f 1 = _
          rw [eq_div_iff (ne_of_gt hsum_pos)]
          calc coarseProj 2 f 1 * ((2 : ℝ) ^ (-γ) + h3 γ)
              = (2 : ℝ) ^ (-γ) * coarseProj 2 f 1 + h3 γ * coarseProj 2 f 1 := by ring
            _ = (2 : ℝ) ^ (-γ) * coarseProj 2 f 1 + (2 : ℝ) ^ (-γ) * coarseProj 2 f 2 := by rw [hrel]
            _ = (2 : ℝ) ^ (-γ) * (coarseProj 2 f 1 + coarseProj 2 f 2) := by ring
            _ = 2 * (2 : ℝ) ^ (-γ) := by rw [hsum2]; ring
        · unfold perronZ; simp only [show ¬ ((2 : ℕ) % 3 = 1) by omega, ↓reduceIte]
          change coarseProj 2 f 2 = _
          rw [eq_div_iff (ne_of_gt hsum_pos)]
          calc coarseProj 2 f 2 * ((2 : ℝ) ^ (-γ) + h3 γ)
              = (2 : ℝ) ^ (-γ) * coarseProj 2 f 2 + h3 γ * coarseProj 2 f 2 := by ring
            _ = h3 γ * coarseProj 2 f 1 + h3 γ * coarseProj 2 f 2 := by rw [← hrel]
            _ = h3 γ * (coarseProj 2 f 1 + coarseProj 2 f 2) := by ring
            _ = 2 * h3 γ := by rw [hsum2]; ring
    -- Now f and perronZ γ (m+1) have the SAME coarseProj = perronZ γ m, hence the SAME RHS in
    -- (h3 γ I - 2^{-γ} R_2) (f - perronZ) = 0 ⇒ f = perronZ!
    have hdiff : ∀ u ∈ U3 (m + 1),
        h3 γ * (f u - perronZ γ (m + 1) u) -
          (2 : ℝ) ^ (-γ) * (f (dbl3 (m + 1) u) - perronZ γ (m + 1) (dbl3 (m + 1) u)) = 0 := by
      intro u hu
      have hfu := hf u hu
      have hzu := Aunif3_perronZ_b28 hN γ hu
      unfold Aunif3 at hfu hzu
      by_cases hact : u % 9 = 2 ∨ u % 9 = 8
      · simp only [hact, ↓reduceIte] at hfu hzu
        have huA : u ∈ Act3 (m + 1) := Finset.mem_filter.2 ⟨hu, hact⟩
        have hob := oddBase3_mem_U3_b28 hN huA
        rw [show m + 1 - 1 = m by omega] at hob
        have hcf := hcoarse_eq (oddBase3 (m + 1) u) hob
        have hcz := coarseProj_perronZ_b28 γ m (by omega) (oddBase3 (m + 1) u) hob
        unfold coarseProj at hcf hcz
        rw [show m + 1 - 1 = m by omega, Nat.mod_eq_of_lt (mem_U3_iff_b28.1 hob).1] at hcf hcz
        have heq_lifts : (1 / 3 : ℝ) * ∑ j ∈ Finset.range 3, f (oddLift3 (m + 1) u j) =
            (1 / 3 : ℝ) * ∑ j ∈ Finset.range 3, perronZ γ (m + 1) (oddLift3 (m + 1) u j) := by
          unfold oddLift3; rw [show m + 1 - 1 = m by omega]; linarith
        rw [heq_lifts] at hfu; linarith
      · simp only [hact, ↓reduceIte, add_zero] at hfu hzu; linarith
    intro u hu
    have h0 := resolvent_homog_zero_b28 (by omega) γ hdiff u hu
    linarith

/-- Exact vanishing of Tao's `syrDens N` on multiples of `3` (`∀ N ≥ 1`). -/
private lemma syrDens_zero_on_mul3_b28 {N u : ℕ} (hN : 1 ≤ N) (h3 : u % 3 = 0) :
    syrDens N u = 0 := by
  cases N with
  | zero => omega
  | succ m =>
    unfold syrDens syrStep
    simp [h3]

/-- **EXACT ALL-`N ≥ 1` POINTWISE WALL-1 `≡` WALL-2 IDENTITY**:
`syrDens N u = (3 / 2) * perronZ 1 N u` for EVERY `N ≥ 1` and EVERY `u ∈ U_3(N)`! -/
private lemma syrDens_eq_three_halves_perronZ_b28 :
    ∀ N : ℕ, 1 ≤ N → ∀ u ∈ U3 N, syrDens N u = (3 / 2 : ℝ) * perronZ 1 N u := by
  intro N
  induction N with
  | zero => intro h; omega
  | succ m ih =>
    intro _ u hu
    cases m with
    | zero =>
      -- N = 1: syrDens 1 u - (1/2) syrDens 1 (dbl3 1 u) = if (2*u) % 3 = 1 then 3/2 else 0
      have h1_mem : (1 : ℕ) ∈ U3 1 := by rw [mem_U3_iff_b28]; norm_num
      have h2_mem : (2 : ℕ) ∈ U3 1 := by rw [mem_U3_iff_b28]; norm_num
      have ht1 := syrStep_telescope_b28 (N := 1) (by omega) (syrDens 0) h1_mem
      have ht2 := syrStep_telescope_b28 (N := 1) (by omega) (syrDens 0) h2_mem
      have hd1 : dbl3 1 1 = 2 := by decide
      have hd2 : dbl3 1 2 = 1 := by decide
      rw [hd1] at ht1; rw [hd2] at ht2
      change syrDens 1 1 - (1 / 2 : ℝ) * syrDens 1 2 = _ at ht1
      change syrDens 1 2 - (1 / 2 : ℝ) * syrDens 1 1 =
        (if (2 * 2) % 3 = 1 then (3 / 2 : ℝ) * 1 else 0) at ht2
      simp only [show ¬ ((2 * 1) % 3 = 1) by omega, ↓reduceIte] at ht1
      simp only [show (2 * 2) % 3 = 1 from rfl, ↓reduceIte, mul_one] at ht2
      have hval1 : syrDens 1 1 = 1 := by linarith
      have hval2 : syrDens 1 2 = 2 := by linarith
      have hu_cases : u = 1 ∨ u = 2 := by have := mem_U3_iff_b28.1 hu; omega
      rcases hu_cases with rfl | rfl
      · rw [hval1]; unfold perronZ; rw [h3_one_b28]; norm_num
      · rw [hval2]; unfold perronZ; rw [h3_one_b28]; norm_num
    | succ r =>
      have hN2 : 2 ≤ r + 2 := by omega
      change syrStep (r + 2) (syrDens (r + 1)) u = (3 / 2 : ℝ) * liftOpR (r + 2) 1 (perronZ 1 (r + 1)) u
      rw [syrStep_eq_liftOpR_one_b28 hN2 (fun x _ hx3 => syrDens_zero_on_mul3_b28 (by omega) hx3) hu]
      unfold liftOpR
      dsimp only
      conv_rhs =>
        rw [← mul_assoc, mul_comm ((3 / 2 : ℝ)), mul_assoc, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [← mul_assoc, mul_comm ((3 / 2 : ℝ)), mul_assoc]
      congr 1
      split_ifs with hact
      · have hwA : (2 ^ n * u) % 3 ^ (r + 2) ∈ Act3 (r + 2) :=
          mem_Act3_iff_b28.2 ⟨Nat.mod_lt _ (pow_three_pos_b28 _), hact⟩
        have hob := oddBase3_mem_U3_b28 hN2 hwA
        rw [show r + 2 - 1 = r + 1 by omega] at hob
        exact ih (by omega) _ hob
      · ring

/-- **Theorem 1 (`[LO1]` — GRAND EXACT POINTWISE WALL-1 `≡` WALL-2 UNIFICATION THEOREM)**:
1. **Exact Infinite Syracuse `tsum` Identity (`∀ N ≥ 1, ∀ f, ∀ u < 3^N`)**:
   `syrStep N f u = ∑' v : ℕ, if (2^(v+1) * u) % 3 = 1 then 3 * (1/2)^(v+1) * f (((2^(v+1) * u - 1) / 3) % 3^(N-1)) else 0`.
2. **Exact `3`-Line Telescoping Functional Equation (`∀ N ≥ 2, ∀ u ∈ U_3(N)`)**:
   `syrDens N u - (1 / 2) * syrDens N (dbl3 N u) = (3 / 2) * 1_{u % 9 ∈ {2, 8}} * syrDens (N - 1) (oddBase3 N u)`.
3. **Exact Existence, Martingale Consistency, & Uniqueness of `perronZ γ N` (`∀ N ≥ 2, ∀ γ : ℝ`)**:
   `perronZ γ N` is the UNIQUE mean-`1` right Perron eigenvector of `Aunif3 N γ` (`Aunif3 N γ f = h3 γ * f`),
   with `coarseProj N (perronZ γ N) = perronZ γ (N - 1)`.
4. **GRAND EXACT ALL-`N ≥ 1` POINTWISE WALL-1 `≡` WALL-2 UNIFICATION**:
   - `∀ N ≥ 1, ∀ u ∈ U_3(N), syrDens N u = (3 / 2) * perronZ 1 N u`,
   - `∀ N ≥ 1, ∀ u < 3^N, u % 3 = 0 → syrDens N u = 0`,
   - `∀ N ≥ 2, shellL2 N = (3 / 2) * l2SqU3 N (shellZ 1 N)`,
   - `∀ N ≥ 2, ∀ f` vanishing on multiples of `3`, `∀ u ∈ U_3(N), syrStep N f u = liftOpR N 1 f u`! -/
theorem grand_exact_pointwise_wall1_eq_wall2_unification :
    (∀ (N : ℕ) (f : ℕ → ℝ) (u : ℕ), 1 ≤ N → u < 3 ^ N →
      syrStep N f u =
        ∑' v : ℕ,
          if (2 ^ (v + 1) * u) % 3 = 1 then
            3 * (1 / 2 : ℝ) ^ (v + 1) * f (((2 ^ (v + 1) * u - 1) / 3) % 3 ^ (N - 1))
          else 0) ∧
    (∀ (N : ℕ) (u : ℕ), 2 ≤ N → u ∈ U3 N →
      syrDens N u - (1 / 2 : ℝ) * syrDens N (dbl3 N u) =
        if u % 9 = 2 ∨ u % 9 = 8 then (3 / 2 : ℝ) * syrDens (N - 1) (oddBase3 N u) else 0) ∧
    (∀ (N : ℕ) (γ : ℝ), 2 ≤ N →
      (∀ u ∈ U3 N, Aunif3 N γ (perronZ γ N) u = h3 γ * perronZ γ N u) ∧
      ((1 / ((U3 N).card : ℝ)) * ∑ u ∈ U3 N, perronZ γ N u = 1) ∧
      (∀ v ∈ U3 (N - 1), coarseProj N (perronZ γ N) v = perronZ γ (N - 1) v) ∧
      (∀ f : ℕ → ℝ, (∀ u ∈ U3 N, Aunif3 N γ f u = h3 γ * f u) →
        (1 / ((U3 N).card : ℝ)) * ∑ u ∈ U3 N, f u = 1 →
        ∀ u ∈ U3 N, f u = perronZ γ N u)) ∧
    (∀ N : ℕ, 1 ≤ N →
      (∀ u ∈ U3 N, syrDens N u = (3 / 2 : ℝ) * perronZ 1 N u) ∧
      (∀ u < 3 ^ N, u % 3 = 0 → syrDens N u = 0)) ∧
    (∀ N : ℕ, 2 ≤ N →
      shellL2 N = (3 / 2 : ℝ) * l2SqU3 N (shellZ 1 N) ∧
      (∀ f : ℕ → ℝ, (∀ x < 3 ^ (N - 1), x % 3 = 0 → f x = 0) →
        ∀ u ∈ U3 N, syrStep N f u = liftOpR N 1 f u)) := by
  refine ⟨fun N f u hN hu => syrStep_eq_tsum_b28 hN f hu, ?_, ?_, ?_, ?_⟩
  · intro N u hN hu
    cases N with
    | zero => omega
    | succ m =>
      have hm1 : 1 ≤ m := by omega
      change syrStep (m + 1) (syrDens m) u - (1 / 2 : ℝ) * syrStep (m + 1) (syrDens m) (dbl3 (m + 1) u) = _
      rw [syrStep_eq_liftOpR_one_b28 hN (fun x _ hx3 => syrDens_zero_on_mul3_b28 hm1 hx3) hu,
        syrStep_eq_liftOpR_one_b28 hN (fun x _ hx3 => syrDens_zero_on_mul3_b28 hm1 hx3)
          (mem_U3_dbl3_b28 (by omega) hu)]
      have htel := liftOpR_telescope_b28 hN 1 (syrDens m) hu
      rw [h3_one_b28] at htel
      norm_num at htel ⊢
      exact htel
  · intro N γ hN
    refine ⟨fun u hu => Aunif3_perronZ_b28 hN γ hu, mean_perronZ_b28 γ N (by omega), ?_,
      fun f hf hm u hu => Aunif3_perronZ_unique_b28 N hN γ f hf hm u hu⟩
    intro v hv
    have h := coarseProj_perronZ_b28 γ (N - 1) (by omega) v hv
    rwa [show N - 1 + 1 = N by omega] at h
  · intro N hN
    exact ⟨fun u hu => syrDens_eq_three_halves_perronZ_b28 N hN u hu,
      fun u _ h3 => syrDens_zero_on_mul3_b28 hN h3⟩
  · intro N hN
    refine ⟨?_, fun f hf u hu => syrStep_eq_liftOpR_one_b28 hN hf hu⟩
    unfold shellL2 l2SqU3 shellZ
    have hpart :
        ∑ u ∈ Finset.range (3 ^ N), (syrDens N u - syrDens (N - 1) (u % 3 ^ (N - 1))) ^ 2 =
        ∑ u ∈ U3 N, (syrDens N u - syrDens (N - 1) (u % 3 ^ (N - 1))) ^ 2 := by
      have hsplit := (Finset.sum_filter_add_sum_filter_not (s := Finset.range (3 ^ N))
        (p := fun u => u % 3 ≠ 0)
        (f := fun u => (syrDens N u - syrDens (N - 1) (u % 3 ^ (N - 1))) ^ 2)).symm
      rw [hsplit]
      have hzero :
          ∑ u ∈ (Finset.range (3 ^ N)).filter (fun u => ¬ u % 3 ≠ 0),
            (syrDens N u - syrDens (N - 1) (u % 3 ^ (N - 1))) ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun u hu => ?_
        simp only [Finset.mem_filter, Finset.mem_range, not_not] at hu
        have hm3 : (u % 3 ^ (N - 1)) % 3 = 0 := by
          rw [Nat.mod_mod_of_dvd _ (three_dvd_pow_three_b28 (by omega))]; exact hu.2
        rw [syrDens_zero_on_mul3_b28 (by omega) hu.2, syrDens_zero_on_mul3_b28 (by omega) hm3]
        norm_num
      rw [hzero, add_zero]; rfl
    rw [hpart]
    have hterms : ∀ u ∈ U3 N,
        (syrDens N u - syrDens (N - 1) (u % 3 ^ (N - 1))) ^ 2 =
        (9 / 4 : ℝ) * (perronZ 1 N u - perronZ 1 (N - 1) (u % 3 ^ (N - 1))) ^ 2 := by
      intro u hu
      have hu_lo : u % 3 ^ (N - 1) ∈ U3 (N - 1) := by
        rw [mem_U3_iff_b28] at hu ⊢
        exact ⟨Nat.mod_lt _ (pow_three_pos_b28 _),
          by rw [Nat.mod_mod_of_dvd _ (three_dvd_pow_three_b28 (by omega))]; exact hu.2⟩
      rw [syrDens_eq_three_halves_perronZ_b28 N (by omega) u hu,
        syrDens_eq_three_halves_perronZ_b28 (N - 1) (by omega) _ hu_lo]
      ring
    rw [Finset.sum_congr rfl hterms, ← Finset.mul_sum]
    have hcard : ((U3 N).card : ℝ) = (2 / 3 : ℝ) * ((3 ^ N : ℕ) : ℝ) := by
      rw [card_U3_b28 (by omega), pow_three_succ_pred_b28 (k := N) (by omega)]
      push_cast; ring
    have h3N_pos : (0 : ℝ) < ((3 ^ N : ℕ) : ℝ) := by exact_mod_cast pow_three_pos_b28 N
    rw [hcard]
    field_simp [ne_of_gt h3N_pos]
    ring

/-! ============================================================================================
    §2. `[LN3A]` Exact Orthogonal `3`-Adic Haar-Wavelet Bidiagonalization, Top-Trit Fiber
        Variance Contraction Law, & Parseval Shell Ratio `ρ_shell(γ)` vs `5x + 1` Explosion
    ============================================================================================ -/

/-- Exact top-trit fiber variance `FVar_k(f) := ‖f - P_{k-1} f‖_{L^2(U_3(k))}^2`. -/
noncomputable def fvarU3 (k : ℕ) (f : ℕ → ℝ) : ℝ :=
  l2SqU3 k (fun u => f u - coarseProj k f u)

/-- Exact Parseval incoherent wavelet-shell energy ratio `ρ_shell^{(m)}(γ)` (`m ≥ 3` odd):
`((m / 2)^{2γ} / m) / (h_m(γ)^2 - 2^{-2γ}) = m^{γ+1} / (2m + m^γ)`. -/
noncomputable def rhoShell (m : ℕ) (γ : ℝ) : ℝ :=
  ((m : ℝ) / 2) ^ (2 * γ) / ((m : ℝ) * (hGen m γ ^ 2 - (2 : ℝ) ^ (-2 * γ)))

private lemma coarseProj_const_on_fiber_b28 {k : ℕ} (f : ℕ → ℝ) (v j : ℕ)
    (hv : v < 3 ^ (k - 1)) :
    coarseProj k f (v + j * 3 ^ (k - 1)) = coarseProj k f v := by
  unfold coarseProj
  rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hv]

/-- Exact orthogonal Parseval split `‖f‖_2^2 = ‖P_{k-1} f‖_2^2 + ‖f - P_{k-1} f‖_2^2` (`∀ k ≥ 2`). -/
private lemma l2SqU3_orthogonal_split_b28 {k : ℕ} (hk : 2 ≤ k) (f : ℕ → ℝ) :
    l2SqU3 k f = l2SqU3 k (coarseProj k f) + fvarU3 k f := by
  unfold fvarU3 l2SqU3
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  rw [sum_U3_fiber_b28 hk, sum_U3_fiber_b28 hk]
  refine Finset.sum_congr rfl fun v hv => ?_
  have hvlt : v < 3 ^ (k - 1) := (mem_U3_iff_b28.1 hv).1
  set c := coarseProj k f v
  have hc_sum : ∑ j ∈ Finset.range 3, f (v + j * 3 ^ (k - 1)) = 3 * c := by
    dsimp only [c]; unfold coarseProj; rw [Nat.mod_eq_of_lt hvlt]; ring
  have hrew : ∀ j ∈ Finset.range 3,
      (coarseProj k f (v + j * 3 ^ (k - 1))) ^ 2 +
        (f (v + j * 3 ^ (k - 1)) - coarseProj k f (v + j * 3 ^ (k - 1))) ^ 2 =
      (f (v + j * 3 ^ (k - 1))) ^ 2 + 2 * c ^ 2 - 2 * c * f (v + j * 3 ^ (k - 1)) := by
    intro j _
    rw [coarseProj_const_on_fiber_b28 f v j hvlt]
    dsimp only [c]; ring
  rw [Finset.sum_congr rfl hrew, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_range, ← Finset.mul_sum, hc_sum]
  simp [nsmul_eq_mul]; ring

/-- Lifting a coarse function from `U_3(k - 1)` to `U_3(k)` preserves `L^2` norm identically! -/
private lemma l2SqU3_lift_isometry_b28 {k : ℕ} (hk : 2 ≤ k) (g : ℕ → ℝ) :
    l2SqU3 k (fun u => g (u % 3 ^ (k - 1))) = l2SqU3 (k - 1) g := by
  unfold l2SqU3
  rw [sum_U3_fiber_b28 hk]
  have hfib : ∀ v ∈ U3 (k - 1),
      ∑ j ∈ Finset.range 3, (g ((v + j * 3 ^ (k - 1)) % 3 ^ (k - 1))) ^ 2 = 3 * (g v) ^ 2 := by
    intro v hv
    have hvlt : v < 3 ^ (k - 1) := (mem_U3_iff_b28.1 hv).1
    have hconst : ∀ j ∈ Finset.range 3,
        (g ((v + j * 3 ^ (k - 1)) % 3 ^ (k - 1))) ^ 2 = (g v) ^ 2 := by
      intro j _; rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hvlt]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range]
    simp [nsmul_eq_mul]
  rw [Finset.sum_congr rfl hfib, ← Finset.mul_sum]
  have hcard : ((U3 k).card : ℝ) = 3 * ((U3 (k - 1)).card : ℝ) := by
    rw [card_U3_b28 (by omega), card_U3_b28 (by omega),
      pow_three_succ_pred_b28 (by omega)]
    push_cast; ring
  rw [hcard]
  have hcp : (0 : ℝ) < ((U3 (k - 1)).card : ℝ) := card_U3_pos_real_b28 (by omega)
  field_simp [ne_of_gt hcp]

/-- Exact multi-shell Parseval expansion `‖P_N Z_∞(γ)‖_2^2 = ‖P_1 Z_∞(γ)‖_2^2 + ∑_{j=2}^N ‖Z_∞^{(j)}(γ)‖_2^2`. -/
private lemma l2SqU3_perronZ_shells_b28 (γ : ℝ) :
    ∀ N : ℕ, 1 ≤ N →
      l2SqU3 N (perronZ γ N) =
        l2SqU3 1 (perronZ γ 1) + ∑ j ∈ Finset.Icc 2 N, l2SqU3 j (shellZ γ j) := by
  intro N
  induction N with
  | zero => intro h; omega
  | succ m ih =>
    intro _
    cases m with
    | zero => simp
    | succ r =>
      have hsp := l2SqU3_orthogonal_split_b28 (k := r + 2) (by omega) (perronZ γ (r + 2))
      have hcp_eq : ∀ u ∈ U3 (r + 2),
          coarseProj (r + 2) (perronZ γ (r + 2)) u = perronZ γ (r + 1) (u % 3 ^ (r + 1)) := by
        intro u hu
        have hu_lo : u % 3 ^ (r + 1) ∈ U3 (r + 1) := by
          rw [mem_U3_iff_b28] at hu ⊢
          exact ⟨Nat.mod_lt _ (pow_three_pos_b28 _),
            by rw [Nat.mod_mod_of_dvd _ (three_dvd_pow_three_b28 (by omega))]; exact hu.2⟩
        have hc := coarseProj_perronZ_b28 γ (r + 1) (by omega) (u % 3 ^ (r + 1)) hu_lo
        unfold coarseProj at hc ⊢
        rw [show r + 2 - 1 = r + 1 by omega] at hc ⊢
        rwa [Nat.mod_mod] at hc
      have h1 : l2SqU3 (r + 2) (coarseProj (r + 2) (perronZ γ (r + 2))) =
          l2SqU3 (r + 1) (perronZ γ (r + 1)) := by
        have hcongr : l2SqU3 (r + 2) (coarseProj (r + 2) (perronZ γ (r + 2))) =
            l2SqU3 (r + 2) (fun u => perronZ γ (r + 1) (u % 3 ^ (r + 1))) := by
          unfold l2SqU3; congr 1
          exact Finset.sum_congr rfl fun u hu => by rw [hcp_eq u hu]
        rw [hcongr]
        exact l2SqU3_lift_isometry_b28 (k := r + 2) (by omega) (perronZ γ (r + 1))
      have h2 : fvarU3 (r + 2) (perronZ γ (r + 2)) = l2SqU3 (r + 2) (shellZ γ (r + 2)) := by
        unfold fvarU3 l2SqU3 shellZ
        congr 1
        refine Finset.sum_congr rfl fun u hu => ?_
        dsimp only
        rw [hcp_eq u hu, show r + 2 - 1 = r + 1 by omega]
      rw [hsp, h1, h2, ih (by omega)]
      have hIcc : Finset.Icc 2 (r + 2) = insert (r + 2) (Finset.Icc 2 (r + 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]
      ring

/-- Exact closed-form wavelet-shell recursion `Z_∞^{(j)}(γ) = L_γ^{(j)}(Z_∞^{(j-1)}(γ))` (`∀ j ≥ 3`). -/
private lemma shellZ_recursion_b28 {j : ℕ} (hj : 3 ≤ j) (γ : ℝ) {u : ℕ} (hu : u ∈ U3 j) :
    shellZ γ j u = liftOpR j γ (shellZ γ (j - 1)) u := by
  have hd : ∀ v ∈ U3 j,
      h3 γ * (shellZ γ j v - liftOpR j γ (shellZ γ (j - 1)) v) -
        (2 : ℝ) ^ (-γ) * (shellZ γ j (dbl3 j v) - liftOpR j γ (shellZ γ (j - 1)) (dbl3 j v)) = 0 := by
    intro v hv
    have hv' := mem_U3_iff_b28.1 hv
    have h9 : 9 ∣ 3 ^ (j - 1) := nine_dvd_pow_three_b28 (by omega)
    have h3j : 3 ^ j = 3 * 3 ^ (j - 1) := pow_three_succ_pred_b28 (by omega)
    have hv_lo : v % 3 ^ (j - 1) ∈ U3 (j - 1) := by
      rw [mem_U3_iff_b28]
      exact ⟨Nat.mod_lt _ (pow_three_pos_b28 _),
        by rw [Nat.mod_mod_of_dvd _ (three_dvd_pow_three_b28 (by omega))]; exact hv'.2⟩
    have htel_hi : h3 γ * perronZ γ j v - (2 : ℝ) ^ (-γ) * perronZ γ j (dbl3 j v) =
        if v % 9 = 2 ∨ v % 9 = 8 then ((3 : ℝ) / 2) ^ γ * perronZ γ (j - 1) (oddBase3 j v) else 0 := by
      cases j with
      | zero => omega
      | succ m =>
        cases m with
        | zero => omega
        | succ r => exact liftOpR_telescope_b28 (j := r + 2) (by omega) γ (perronZ γ (r + 1)) hv
    have htel_lo : h3 γ * perronZ γ (j - 1) (v % 3 ^ (j - 1)) -
        (2 : ℝ) ^ (-γ) * perronZ γ (j - 1) (dbl3 (j - 1) (v % 3 ^ (j - 1))) =
        if (v % 3 ^ (j - 1)) % 9 = 2 ∨ (v % 3 ^ (j - 1)) % 9 = 8 then
          ((3 : ℝ) / 2) ^ γ * perronZ γ (j - 2) (oddBase3 (j - 1) (v % 3 ^ (j - 1)))
        else 0 := by
      cases j with
      | zero => omega
      | succ m =>
        cases m with
        | zero => omega
        | succ r =>
          cases r with
          | zero => omega
          | succ t =>
            exact liftOpR_telescope_b28 (j := t + 2) (by omega) γ (perronZ γ (t + 1)) hv_lo
    have htel_sh := liftOpR_telescope_b28 (by omega) γ (shellZ γ (j - 1)) hv
    have hdbl_mod : dbl3 j v % 3 ^ (j - 1) = dbl3 (j - 1) (v % 3 ^ (j - 1)) := by
      unfold dbl3
      rw [Nat.mod_mod_of_dvd _ ⟨3, by rw [h3j, mul_comm]⟩]
      simp [Nat.mul_mod]
    have hmod9 : (v % 3 ^ (j - 1)) % 9 = v % 9 := Nat.mod_mod_of_dvd v h9
    rw [hmod9] at htel_lo
    unfold shellZ at htel_sh ⊢
    rw [hdbl_mod]
    by_cases hact : v % 9 = 2 ∨ v % 9 = 8
    · simp only [hact, ↓reduceIte] at htel_hi htel_lo htel_sh
      have hob_mod : oddBase3 j v % 3 ^ (j - 2) = oddBase3 (j - 1) (v % 3 ^ (j - 1)) := by
        unfold oddBase3
        have hsub2 : j - 1 - 1 = j - 2 := by omega
        rw [hsub2]
        have hdvd1 : 3 ^ (j - 2) ∣ 3 ^ (j - 1) :=
          ⟨3, by rw [pow_three_succ_pred_b28 (k := j - 1) (by omega), hsub2, mul_comm]⟩
        rw [Nat.mod_mod_of_dvd _ hdvd1]
        have h1 : 1 ≤ 2 * v := by omega
        have h2 : 1 ≤ 2 * (v % 3 ^ (j - 1)) := by omega
        have hq := Nat.mod_add_div v (3 ^ (j - 1))
        have h3j1 : 3 ^ (j - 1) = 3 * 3 ^ (j - 2) := pow_three_succ_pred_b28 (by omega)
        have hdiff : 2 * v - 1 = (2 * (v % 3 ^ (j - 1)) - 1) + 3 * (2 * 3 ^ (j - 2) * (v / 3 ^ (j - 1))) := by
          have : 2 * (3 ^ (j - 1) * (v / 3 ^ (j - 1))) = 3 * (2 * 3 ^ (j - 2) * (v / 3 ^ (j - 1))) := by
            rw [h3j1]; ring
          omega
        have hdiv : (2 * v - 1) / 3 = (2 * (v % 3 ^ (j - 1)) - 1) / 3 + 2 * 3 ^ (j - 2) * (v / 3 ^ (j - 1)) := by
          rw [hdiff, Nat.add_mul_div_left _ _ (by omega : 0 < 3)]
        rw [hdiv, show 2 * 3 ^ (j - 2) * (v / 3 ^ (j - 1)) = (2 * (v / 3 ^ (j - 1))) * 3 ^ (j - 2) by ring,
          Nat.add_mul_mod_self_right]
      have hsub2 : j - 1 - 1 = j - 2 := by omega
      rw [hsub2] at htel_sh ⊢
      rw [hob_mod] at htel_sh
      linarith
    · simp only [hact, ↓reduceIte] at htel_hi htel_lo htel_sh
      linarith
  have h0 := resolvent_homog_zero_b28 (by omega) γ hd u hu
  linarith

/-- Exact Top-Trit Fiber Variance 1-Step Contraction Identity (`∀ k ≥ 2, ∀ γ : ℝ`):
`fvarU3 (k + 1) (gVec (k + 1) γ) = ((9 / 4)^γ / 3) * fvarU3 k (gVec k γ)`! -/
private lemma fvarU3_gVec_step_b28 {k : ℕ} (hk : 2 ≤ k) (γ : ℝ) :
    fvarU3 (k + 1) (gVec (k + 1) γ) = (((9 : ℝ) / 4) ^ γ / 3) * fvarU3 k (gVec k γ) := by
  have hsub : k + 1 - 1 = k := by omega
  have h9k : 9 ∣ 3 ^ k := nine_dvd_pow_three_b28 hk
  have hg_step : ∀ u : ℕ, gVec (k + 1) γ u = Tgamma (k + 1) γ (gVec k γ) u := by
    intro u; cases k with | zero => omega | succ m => rfl
  -- Expand fvarU3 (k + 1) by fibers over v ∈ U3 k
  unfold fvarU3 l2SqU3
  rw [sum_U3_fiber_b28 (by omega), hsub]
  have hfib_eq : ∀ v ∈ U3 k,
      ∑ j ∈ Finset.range 3,
        (gVec (k + 1) γ (v + j * 3 ^ k) - coarseProj (k + 1) (gVec (k + 1) γ) (v + j * 3 ^ k)) ^ 2 =
      if v % 9 = 2 ∨ v % 9 = 8 then
        ((9 : ℝ) / 4) ^ γ *
          ∑ t ∈ Finset.range 3,
            (gVec k γ (oddLift3 k v t) - coarseProj k (gVec k γ) (oddBase3 k v)) ^ 2
      else 0 := by
    intro v hv
    have hv' := mem_U3_iff_b28.1 hv
    have hc_const : ∀ j ∈ Finset.range 3,
        coarseProj (k + 1) (gVec (k + 1) γ) (v + j * 3 ^ k) =
        Aunif3 k γ (gVec k γ) v := by
      intro j _
      have h1 := coarseProj_const_on_fiber_b28 (k := k + 1) (gVec (k + 1) γ) v j (by rw [hsub]; exact hv'.1)
      rw [hsub] at h1
      rw [h1]
      have h2 := coarseProj_Tgamma_eq_Aunif3_b28 hk γ (gVec k γ) hv
      have hcongr : coarseProj (k + 1) (gVec (k + 1) γ) v =
          coarseProj (k + 1) (Tgamma (k + 1) γ (gVec k γ)) v := by
        unfold coarseProj; congr 1
        exact Finset.sum_congr rfl fun t _ => hg_step _
      rw [hcongr, h2]
    have hw32_sq : (((3 : ℝ) / 2) ^ γ) ^ 2 = ((9 : ℝ) / 4) ^ γ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3 / 2),
        mul_comm γ (2 : ℕ), Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3 / 2), Real.rpow_natCast]
      norm_num
    by_cases hact : v % 9 = 2 ∨ v % 9 = 8
    · simp only [hact, ↓reduceIte]
      have hvA : v ∈ Act3 k := Finset.mem_filter.2 ⟨hv, hact⟩
      have hterm : ∀ j ∈ Finset.range 3,
          (gVec (k + 1) γ (v + j * 3 ^ k) - coarseProj (k + 1) (gVec (k + 1) γ) (v + j * 3 ^ k)) ^ 2 =
          ((9 : ℝ) / 4) ^ γ *
            (gVec k γ (oddBase3 (k + 1) (v + j * 3 ^ k)) - coarseProj k (gVec k γ) (oddBase3 k v)) ^ 2 := by
        intro j _
        rw [hc_const j (by assumption), hg_step]
        unfold Tgamma Aunif3
        rw [hsub]
        rcases h9k with ⟨q, hq⟩
        have hm9 : (v + j * 3 ^ k) % 9 = v % 9 := by
          rw [hq, show v + j * (9 * q) = v + (j * q) * 9 by ring, Nat.add_mul_mod_self_right]
        have hdbl_eq : (2 * (v + j * 3 ^ k)) % 3 ^ k = dbl3 k v := by
          unfold dbl3
          rw [show 2 * (v + j * 3 ^ k) = 2 * v + (2 * j) * 3 ^ k by ring, Nat.add_mul_mod_self_right]
        simp only [hm9, hact, ↓reduceIte, hdbl_eq]
        have hlift_cp : (1 / 3 : ℝ) * ∑ t ∈ Finset.range 3, gVec k γ (oddLift3 k v t) =
            coarseProj k (gVec k γ) (oddBase3 k v) := by
          have hob_lt : oddBase3 k v < 3 ^ (k - 1) := Nat.mod_lt _ (pow_three_pos_b28 _)
          unfold coarseProj oddLift3
          rw [Nat.mod_eq_of_lt hob_lt]
        rw [hlift_cp, ← hw32_sq]; ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      congr 1
      have hfib := sum_oddBase3_fiber_b28 (k := k + 1) (by omega)
        (fun w => (gVec k γ w - coarseProj k (gVec k γ) (oddBase3 k v)) ^ 2)
        (by rwa [hsub])
      rw [hsub] at hfib
      exact hfib
    · simp only [hact, ↓reduceIte]
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [hc_const j hj, hg_step]
      unfold Tgamma Aunif3
      rw [hsub]
      rcases h9k with ⟨q, hq⟩
      have hm9 : (v + j * 3 ^ k) % 9 = v % 9 := by
        rw [hq, show v + j * (9 * q) = v + (j * q) * 9 by ring, Nat.add_mul_mod_self_right]
      have hdbl_eq : (2 * (v + j * 3 ^ k)) % 3 ^ k = dbl3 k v := by
        unfold dbl3
        rw [show 2 * (v + j * 3 ^ k) = 2 * v + (2 * j) * 3 ^ k by ring, Nat.add_mul_mod_self_right]
      simp only [hm9, hact, ↓reduceIte, hdbl_eq, add_zero, sub_self]
      norm_num
  rw [Finset.sum_congr rfl hfib_eq, ← Finset.sum_filter]
  change (1 / ((U3 (k + 1)).card : ℝ)) *
      ∑ v ∈ Act3 k, ((9 : ℝ) / 4) ^ γ *
        ∑ t ∈ Finset.range 3,
          (gVec k γ (oddLift3 k v t) - coarseProj k (gVec k γ) (oddBase3 k v)) ^ 2 = _
  rw [← Finset.mul_sum]
  -- Reindex ∑ v ∈ Act3 k over w = oddBase3 k v ∈ U3 (k - 1)!
  have hact_sum :
      ∑ v ∈ Act3 k, ∑ t ∈ Finset.range 3,
        (gVec k γ (oddLift3 k v t) - coarseProj k (gVec k γ) (oddBase3 k v)) ^ 2 =
      ∑ w ∈ U3 (k - 1), ∑ t ∈ Finset.range 3,
        (gVec k γ (w + t * 3 ^ (k - 1)) - coarseProj k (gVec k γ) w) ^ 2 := by
    have h := sum_Act3_oddBase3_b28 hk
      (fun w => ∑ t ∈ Finset.range 3,
        (gVec k γ (w + t * 3 ^ (k - 1)) - coarseProj k (gVec k γ) w) ^ 2)
    simpa only [oddLift3] using h
  rw [hact_sum]
  have hrhs_fib :
      ∑ u ∈ U3 k, (gVec k γ u - coarseProj k (gVec k γ) u) ^ 2 =
      ∑ w ∈ U3 (k - 1), ∑ t ∈ Finset.range 3,
        (gVec k γ (w + t * 3 ^ (k - 1)) - coarseProj k (gVec k γ) w) ^ 2 := by
    rw [sum_U3_fiber_b28 hk]
    refine Finset.sum_congr rfl fun w hw => Finset.sum_congr rfl fun t _ => ?_
    rw [coarseProj_const_on_fiber_b28 _ w t (mem_U3_iff_b28.1 hw).1]
  rw [← hrhs_fib]
  have hcard : ((U3 (k + 1)).card : ℝ) = 3 * ((U3 k).card : ℝ) := by
    rw [card_U3_b28 (by omega), card_U3_b28 (by omega), hsub,
      pow_three_succ_pred_b28 (by omega)]
    push_cast; ring
  rw [hcard]
  have hcp : (0 : ℝ) < ((U3 k).card : ℝ) := card_U3_pos_real_b28 (by omega)
  field_simp [ne_of_gt hcp]

/-- Exact closed form `rhoShell m γ = m^{γ+1} / (2m + m^γ)` for EVERY `m ≥ 3` and EVERY `γ : ℝ`! -/
private lemma rhoShell_closed_form_b28 {m : ℕ} (hm : 3 ≤ m) (γ : ℝ) :
    rhoShell m γ = (m : ℝ) ^ (γ + 1) / (2 * (m : ℝ) + (m : ℝ) ^ γ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have h2_pos : (0 : ℝ) < (2 : ℝ) := by norm_num
  have h2g_pos : (0 : ℝ) < (2 : ℝ) ^ γ := Real.rpow_pos_of_pos h2_pos γ
  have hmg_pos : (0 : ℝ) < (m : ℝ) ^ γ := Real.rpow_pos_of_pos hm_pos γ
  unfold rhoShell hGen
  have h_num : ((m : ℝ) / 2) ^ (2 * γ) = ((m : ℝ) ^ γ) ^ 2 / ((2 : ℝ) ^ γ) ^ 2 := by
    rw [Real.div_rpow (le_of_lt hm_pos) (le_of_lt h2_pos),
      show (2 : ℝ) * γ = γ * (2 : ℕ) by norm_num; ring,
      Real.rpow_mul (le_of_lt hm_pos), Real.rpow_mul (le_of_lt h2_pos),
      Real.rpow_natCast, Real.rpow_natCast]
  have h_w2 : (2 : ℝ) ^ (-γ) = 1 / (2 : ℝ) ^ γ := by
    rw [Real.rpow_neg (le_of_lt h2_pos), one_div]
  have h_w22 : (2 : ℝ) ^ (-2 * γ) = 1 / ((2 : ℝ) ^ γ) ^ 2 := by
    rw [show -2 * γ = -(γ * (2 : ℕ)) by norm_num; ring,
      Real.rpow_neg (le_of_lt h2_pos), Real.rpow_mul (le_of_lt h2_pos),
      Real.rpow_natCast, one_div]
  have h_wm : ((m : ℝ) / 2) ^ γ = (m : ℝ) ^ γ / (2 : ℝ) ^ γ :=
    Real.div_rpow (le_of_lt hm_pos) (le_of_lt h2_pos) γ
  have h_mp1 : (m : ℝ) ^ (γ + 1) = (m : ℝ) ^ γ * (m : ℝ) := by
    rw [Real.rpow_add hm_pos, Real.rpow_one]
  rw [h_num, h_w2, h_w22, h_wm, h_mp1]
  have hden1 : 2 * (m : ℝ) + (m : ℝ) ^ γ ≠ 0 := ne_of_gt (by positivity)
  have hrewrite :
      (m : ℝ) * ((1 / (2 : ℝ) ^ γ + (m : ℝ) ^ γ / (2 : ℝ) ^ γ / (m : ℝ)) ^ 2 -
        1 / ((2 : ℝ) ^ γ) ^ 2) =
      (m : ℝ) ^ γ * (2 * (m : ℝ) + (m : ℝ) ^ γ) / ((m : ℝ) * ((2 : ℝ) ^ γ) ^ 2) := by
    field_simp [ne_of_gt hm_pos, ne_of_gt h2g_pos]; ring
  rw [hrewrite]
  field_simp [ne_of_gt hm_pos, ne_of_gt h2g_pos, hden1, ne_of_gt hmg_pos]

/-- **Theorem 2 (`[LN3A]` — Exact Orthogonal `3`-Adic Haar-Wavelet Bidiagonalization, Top-Trit
Fiber Variance Contraction Law, & Parseval Shell Ratio `ρ_shell(γ)` vs `5x + 1` Explosion)**:
1. **Orthogonal Parseval & Multi-Shell Decomposition**:
   `l2SqU3 k f = l2SqU3 k (coarseProj k f) + fvarU3 k f` (`∀ k ≥ 2`) AND
   `l2SqU3 N (perronZ γ N) = l2SqU3 1 (perronZ γ 1) + ∑_{j ∈ Icc 2 N} l2SqU3 j (shellZ γ j)` (`∀ N ≥ 1`).
2. **Exact Haar-Wavelet Bidiagonalization & Shell Recursion**:
   `coarseProj (k+1) (Tgamma (k+1) γ f) = Aunif3 k γ f` (`∀ k ≥ 2`) AND
   `shellZ γ j = liftOpR j γ (shellZ γ (j - 1))` (`∀ j ≥ 3`).
3. **Exact Top-Trit Fiber Variance Contraction Law (`∀ k ≥ 2, ∀ γ : ℝ`)**:
   For `Z_k(γ) u := gVec k γ u / h_3(γ)^{k - 1}`,
   `fvarU3 (k+1) (Z_{k+1}) = ((9/4)^γ / (3 h_3(γ)^2)) · fvarU3 k (Z_k)`,
   `fvarU3 k (Z_k) = ((9/4)^γ / (3 h_3(γ)^2))^{k-2} · fvarU3 2 (Z_2)`, with exact ratio `< 1` (`∀ γ ≤ 1`)
   and `= 3 / 4` at `γ = 1`.
4. **Exact Parseval Shell Ratio `ρ_shell(γ)` & Mandatory `5x + 1` Falsification**:
   - `∀ γ : ℝ, rhoShell 3 γ = 3^{γ+1} / (6 + 3^γ)`, with `rhoShell 3 γ < 1 ↔ γ < 1` and `rhoShell 3 1 = 1`;
   - `∀ m ≥ 3, ∀ γ : ℝ, rhoShell m γ = m^{γ+1} / (2 m + m^γ)`;
   - **`5x + 1` Explosion**: `1 < rhoShell 5 (3 / 5)` (supercritical below `γ_5`!), `rhoShell 5 1 = 5 / 3`,
     and `((5 / 2 : ℝ)^2) / (5 * hGen 5 1 ^ 2) = 5 / 4 > 1`! -/
theorem exact_three_adic_haar_wavelet_bidiagonalization_fvar_and_rho_shell_law :
    (∀ (k : ℕ) (f : ℕ → ℝ), 2 ≤ k → l2SqU3 k f = l2SqU3 k (coarseProj k f) + fvarU3 k f) ∧
    (∀ (N : ℕ) (γ : ℝ), 1 ≤ N →
      l2SqU3 N (perronZ γ N) =
        l2SqU3 1 (perronZ γ 1) + ∑ j ∈ Finset.Icc 2 N, l2SqU3 j (shellZ γ j)) ∧
    (∀ (k : ℕ) (γ : ℝ) (f : ℕ → ℝ), 2 ≤ k → ∀ v ∈ U3 k,
      coarseProj (k + 1) (Tgamma (k + 1) γ f) v = Aunif3 k γ f v) ∧
    (∀ (j : ℕ) (γ : ℝ), 3 ≤ j → ∀ u ∈ U3 j, shellZ γ j u = liftOpR j γ (shellZ γ (j - 1)) u) ∧
    (∀ (k : ℕ) (γ : ℝ), 2 ≤ k →
      let Z := fun m u => gVec m γ u / (h3 γ) ^ (m - 1)
      fvarU3 (k + 1) (Z (k + 1)) = (((9 : ℝ) / 4) ^ γ / (3 * h3 γ ^ 2)) * fvarU3 k (Z k) ∧
      fvarU3 k (Z k) = (((9 : ℝ) / 4) ^ γ / (3 * h3 γ ^ 2)) ^ (k - 2) * fvarU3 2 (Z 2)) ∧
    (∀ γ : ℝ, γ ≤ 1 → ((9 : ℝ) / 4) ^ γ / (3 * h3 γ ^ 2) < 1) ∧
    (((9 : ℝ) / 4) ^ (1 : ℝ) / (3 * h3 1 ^ 2) = 3 / 4) ∧
    (∀ m : ℕ, 3 ≤ m → ∀ γ : ℝ, rhoShell m γ = (m : ℝ) ^ (γ + 1) / (2 * (m : ℝ) + (m : ℝ) ^ γ)) ∧
    (∀ γ : ℝ, (rhoShell 3 γ < 1 ↔ γ < 1) ∧ rhoShell 3 1 = 1) ∧
    (1 < rhoShell 5 (3 / 5) ∧ rhoShell 5 1 = 5 / 3 ∧
      ((5 : ℝ) / 2) ^ (2 : ℕ) / (5 * hGen 5 1 ^ 2) = 5 / 4) := by
  have hfvar_scale : ∀ (m : ℕ) (c : ℝ) (f : ℕ → ℝ),
      fvarU3 m (fun u => f u / c) = fvarU3 m f / c ^ 2 := by
    intro m c f
    unfold fvarU3 l2SqU3 coarseProj
    have hcp : ∀ u : ℕ,
        (1 / 3 : ℝ) * ∑ j ∈ Finset.range 3, f (u % 3 ^ (m - 1) + j * 3 ^ (m - 1)) / c =
        ((1 / 3 : ℝ) * ∑ j ∈ Finset.range 3, f (u % 3 ^ (m - 1) + j * 3 ^ (m - 1))) / c := by
      intro u; rw [← Finset.sum_div]; ring
    have hterm : ∀ u ∈ U3 m,
        (f u / c - (1 / 3 : ℝ) * ∑ j ∈ Finset.range 3, f (u % 3 ^ (m - 1) + j * 3 ^ (m - 1)) / c) ^ 2 =
        (f u - (1 / 3 : ℝ) * ∑ j ∈ Finset.range 3, f (u % 3 ^ (m - 1) + j * 3 ^ (m - 1))) ^ 2 / c ^ 2 := by
      intro u _; rw [hcp u]; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]; ring
  have hfvar_stepZ : ∀ (k : ℕ) (γ : ℝ), 2 ≤ k →
      fvarU3 (k + 1) (fun u => gVec (k + 1) γ u / h3 γ ^ k) =
      (((9 : ℝ) / 4) ^ γ / (3 * h3 γ ^ 2)) * fvarU3 k (fun u => gVec k γ u / h3 γ ^ (k - 1)) := by
    intro k γ hk
    rw [hfvar_scale (k + 1), hfvar_scale k, fvarU3_gVec_step_b28 hk γ]
    have hh3_ne : h3 γ ≠ 0 := ne_of_gt (h3_pos_b28 γ)
    have hpow : h3 γ ^ k = h3 γ * h3 γ ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
    rw [hpow]
    field_simp [hh3_ne]
  refine ⟨fun k f hk => l2SqU3_orthogonal_split_b28 hk f,
    fun N γ hN => l2SqU3_perronZ_shells_b28 γ N hN,
    fun k γ f hk v hv => coarseProj_Tgamma_eq_Aunif3_b28 hk γ f hv,
    fun j γ hj u hu => shellZ_recursion_b28 hj γ hu,
    ?_, ?_, ?_, fun m hm γ => rhoShell_closed_form_b28 hm γ, ?_, ?_⟩
  · intro k γ hk
    dsimp only
    refine ⟨by rw [show k + 1 - 1 = k by omega]; exact hfvar_stepZ k γ hk, ?_⟩
    -- Induction on k ≥ 2
    obtain ⟨d, rfl⟩ : ∃ d, k = 2 + d := ⟨k - 2, by omega⟩
    induction d with
    | zero => simp
    | succ r ih =>
      have h1 := hfvar_stepZ (2 + r) γ (by omega)
      have h2 := ih (by omega)
      rw [show 2 + (r + 1) - 1 = 2 + r by omega, show 2 + (r + 1) - 2 = r + 1 by omega]
      rw [show 2 + r - 2 = r by omega] at h2
      rw [show 2 + (r + 1) = (2 + r) + 1 by omega, h1, h2, pow_succ']
      ring
  · intro γ hγ
    have hh3_pos : 0 < h3 γ := h3_pos_b28 γ
    rw [div_lt_one (by positivity)]
    have h94 : ((9 : ℝ) / 4) ^ γ = (((3 : ℝ) / 2) ^ γ) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3 / 2),
        mul_comm γ (2 : ℕ), Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3 / 2), Real.rpow_natCast]
      norm_num
    have h3_def : h3 γ = (2 : ℝ) ^ (-γ) + ((3 : ℝ) / 2) ^ γ / 3 := by unfold h3 hGen; norm_num
    rw [h94, h3_def]
    -- Show w32^2 < 3 * (w2 + w32/3)^2 = 3 w2^2 + 2 w2 w32 + w32^2 / 3
    -- <=> (2/3) w32^2 < 3 w2^2 + 2 w2 w32 <=> 2 (3^γ)^2 < 9 + 6 * 3^γ (since w32 / w2 = 3^γ!)
    -- Since γ ≤ 1, 3^γ ≤ 3, so 2 (3^γ)^2 ≤ 18 < 9 + 6 * 3^γ (Wait: at γ=1, 18 < 9 + 18 = 27!!)!
    have h3g_le : (3 : ℝ) ^ γ ≤ 3 := by
      calc (3 : ℝ) ^ γ ≤ (3 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hγ
        _ = 3 := Real.rpow_one 3
    have hrel : ((3 : ℝ) / 2) ^ γ = (3 : ℝ) ^ γ * (2 : ℝ) ^ (-γ) := by
      rw [Real.div_rpow (by norm_num) (by norm_num), Real.rpow_neg (by norm_num), div_eq_mul_inv]
    have hw2_pos : 0 < (2 : ℝ) ^ (-γ) := Real.rpow_pos_of_pos (by norm_num) _
    have h3g_pos : 0 < (3 : ℝ) ^ γ := Real.rpow_pos_of_pos (by norm_num) _
    rw [hrel]
    nlinarith [sq_nonneg ((2 : ℝ) ^ (-γ)), mul_pos h3g_pos (sq_pos_of_pos hw2_pos)]
  · rw [h3_one_b28]; norm_num
  · intro γ
    rw [rhoShell_closed_form_b28 (m := 3) (by omega) γ,
      rhoShell_closed_form_b28 (m := 3) (by omega) 1]
    push_cast
    have h3_pos : (0 : ℝ) < (3 : ℝ) ^ γ := Real.rpow_pos_of_pos (by norm_num) γ
    have hden_pos : (0 : ℝ) < 2 * (3 : ℝ) + (3 : ℝ) ^ γ := by linarith
    have hadd : (3 : ℝ) ^ (γ + 1) = 3 * (3 : ℝ) ^ γ := by
      rw [Real.rpow_add (by norm_num), Real.rpow_one]; ring
    refine ⟨?_, by norm_num⟩
    rw [div_lt_one hden_pos, hadd]
    constructor
    · intro h
      have hlt3 : (3 : ℝ) ^ γ < (3 : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]; linarith
      exact (Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 3)).1 hlt3
    · intro h
      have hlt3 : (3 : ℝ) ^ γ < 3 := by
        calc (3 : ℝ) ^ γ < (3 : ℝ) ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) h
          _ = 3 := Real.rpow_one 3
      linarith
  · refine ⟨?_, ?_, ?_⟩
    · rw [rhoShell_closed_form_b28 (m := 5) (by omega) (3 / 5)]
      push_cast
      have h5_pos : (0 : ℝ) < (5 : ℝ) ^ ((3 : ℝ) / 5) := Real.rpow_pos_of_pos (by norm_num) _
      rw [one_lt_div (by linarith)]
      have hadd : (5 : ℝ) ^ ((3 : ℝ) / 5 + 1) = 5 * (5 : ℝ) ^ ((3 : ℝ) / 5) := by
        rw [Real.rpow_add (by norm_num), Real.rpow_one]; ring
      rw [hadd]
      -- Need 10 + 5^(3/5) < 5 * 5^(3/5) <=> 5/2 < 5^(3/5) <=> (5/2)^5 < 5^3 <=> 3125/32 < 125!
      have h535 : (5 : ℝ) / 2 < (5 : ℝ) ^ ((3 : ℝ) / 5) := by
        have hpow : ((5 : ℝ) / 2) ^ (5 : ℕ) < ((5 : ℝ) ^ ((3 : ℝ) / 5)) ^ (5 : ℕ) := by
          rw [← Real.rpow_natCast ((5 : ℝ) ^ _), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 5)]
          norm_num
        by_contra hle
        have hle' : (5 : ℝ) ^ ((3 : ℝ) / 5) ≤ (5 : ℝ) / 2 := not_lt.1 hle
        have hpow_le := pow_le_pow_left₀ (le_of_lt h5_pos) hle' 5
        linarith
      linarith
    · rw [rhoShell_closed_form_b28 (m := 5) (by omega) 1]; norm_num
    · unfold hGen; norm_num

/-! ============================================================================================
    §3. `[LN3B]` + `[LO3B]` `5`-Line Zero-Table Conditional Analytic Knockout &
        Formal Barriers `#37` & `#38` (`⟨2⟩`-Coherent Wave Packet `L^2` Lower Bound)
    ============================================================================================ -/

/-- Exact complex shell transfer operator `K_γ^{(j)} = (h_3(γ) I - 2^{-γ} R_2)^{-1} ((3/2)^γ S_1)`
on `L^2(U_3(j), ℂ)` (`j ≥ 2`). -/
noncomputable def liftOpC (j : ℕ) (γ : ℝ) (f : ℕ → ℂ) (u : ℕ) : ℂ :=
  let P := 2 * 3 ^ (j - 1)
  let r : ℝ := (2 : ℝ) ^ (-γ) / h3 γ
  let c0 : ℝ := ((3 : ℝ) / 2) ^ γ / (h3 γ * (1 - r ^ P))
  (c0 : ℂ) *
    ∑ n ∈ Finset.range P,
      ((r ^ n : ℝ) : ℂ) *
        let w := (2 ^ n * u) % 3 ^ j
        if w % 9 = 2 ∨ w % 9 = 8 then f (oddBase3 j w) else 0

/-- Exact `k`-step shell composition `K_γ^{(j + k - 1)} ∘ ⋯ ∘ K_γ^{(j)}` (`k ≥ 0`). -/
noncomputable def liftOpCChain (j : ℕ) : ℕ → ℝ → (ℕ → ℂ) → (ℕ → ℂ)
  | 0, _, f => f
  | k + 1, γ, f => liftOpC (j + k) γ (liftOpCChain j k γ f)

/-- Normalized complex `L^2` squared norm on `U_3(j)`. -/
noncomputable def l2SqC (j : ℕ) (f : ℕ → ℂ) : ℝ :=
  (1 / ((U3 j).card : ℝ)) * ∑ u ∈ U3 j, ‖f u‖ ^ 2

/-- Normalized complex `L^2` norm on `U_3(j)`. -/
noncomputable def l2NormC (j : ℕ) (f : ℕ → ℂ) : ℝ :=
  Real.sqrt (l2SqC j f)

/-- Exact membership in the `j`-th complex `3`-adic Haar-wavelet shell `W_j` (`j ≥ 2`):
zero top-trit fiber mean on every `v ∈ U_3(j - 1)`. -/
def inWaveletShellC (j : ℕ) (f : ℕ → ℂ) : Prop :=
  ∀ v ∈ U3 (j - 1), ∑ t ∈ Finset.range 3, f (v + t * 3 ^ (j - 1)) = 0

private lemma gVec_pos_b28 (k : ℕ) (γ : ℝ) (u : ℕ) : 0 < gVec k γ u := by
  induction k generalizing u with
  | zero => simp [gVec]
  | succ m ih =>
    cases m with
    | zero => simp [gVec]
    | succ r =>
      change 0 < Tgamma (r + 2) γ (gVec (r + 1) γ) u
      unfold Tgamma
      have h1 : 0 < (2 : ℝ) ^ (-γ) * gVec (r + 1) γ ((2 * u) % 3 ^ (r + 2 - 1)) :=
        mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (ih _)
      split_ifs
      · have h2 : 0 < ((3 : ℝ) / 2) ^ γ * gVec (r + 1) γ (oddBase3 (r + 2) u) :=
          mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (ih _)
        linarith
      · linarith

/-- **Theorem 3A (`[LN3B]` — `5`-Line Zero-Table Conditional Analytic Knockout & Discrete
`2`-Invariance Zero-Set Dichotomy)**:
1. **Exact `5`-Line Sublevel-Measure Hölder Inequality (`∀ k ≥ 2, ∀ γ, q > 1, M > 1, KLFeasible3 k γ p`)**:
   `(1 - 1 / M)^q ≤ (μ_k({u ∈ U_3(k) | gVec k γ u ≤ M}))^{q - 1} · kappaQ k q p`!
2. **Zero-Table Conditional Analytic Knockout (`∀ γ, ∀ q > 1`)**:
   If `h_3(γ) > 1` (in particular ANY `γ < 1`) and `Z_k = gVec k γ / h_3(γ)^{k-1}` is tight away
   from `0` (`∀ ε > 0, ∃ δ > 0, ∃ K0, ∀ k ≥ K0, μ_k({Z_k ≤ δ}) ≤ ε`), then
   **`∀ B : ℝ, ∃ K0, ∀ k ≥ K0, ∀ p, KLFeasible3 k γ p → B < kappaQ k q p`** (ZERO finite certificates!!).
3. **Exact Discrete `2`-Invariance Zero-Set Dichotomy (`∀ k ≥ 2, ∀ γ, ∀ f ≥ 0`)**:
   If `Aunif3 k γ f = h_3(γ) * f` on `U_3(k)` and `f` vanishes at ANY `u0 ∈ U_3(k)`, then `f ≡ 0`
   on ALL of `U_3(k)` (via primitive root `2` mod `3^k`)! -/
theorem five_line_zero_table_conditional_analytic_knockout :
    (∀ (k : ℕ) (γ q M : ℝ) (p : ℕ → ℝ), 2 ≤ k → 1 < q → 1 < M → KLFeasible3 k γ p →
      let α := (((U3 k).filter (fun u => gVec k γ u ≤ M)).card : ℝ) / ((U3 k).card : ℝ)
      (1 - 1 / M) ^ q ≤ α ^ (q - 1) * kappaQ k q p) ∧
    (∀ (γ q : ℝ), 1 < h3 γ → 1 < q →
      (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ K0 : ℕ, ∀ k : ℕ, K0 ≤ k →
        (((U3 k).filter (fun u => gVec k γ u / h3 γ ^ (k - 1) ≤ δ)).card : ℝ) / ((U3 k).card : ℝ) ≤ ε) →
      ∀ B : ℝ, ∃ K0 : ℕ, ∀ (k : ℕ) (p : ℕ → ℝ), K0 ≤ k → KLFeasible3 k γ p → B < kappaQ k q p) ∧
    (∀ (k : ℕ) (γ : ℝ) (f : ℕ → ℝ), 2 ≤ k → (∀ u ∈ U3 k, 0 ≤ f u) →
      (∀ u ∈ U3 k, Aunif3 k γ f u = h3 γ * f u) →
      (∃ u0 ∈ U3 k, f u0 = 0) → ∀ u ∈ U3 k, f u = 0) := by
  have hsublevel : ∀ (k : ℕ) (γ q M : ℝ) (p : ℕ → ℝ), 2 ≤ k → 1 < q → 1 < M → KLFeasible3 k γ p →
      let α := (((U3 k).filter (fun u => gVec k γ u ≤ M)).card : ℝ) / ((U3 k).card : ℝ)
      (1 - 1 / M) ^ q ≤ α ^ (q - 1) * kappaQ k q p := by
    intro k γ q M p hk hq hM hp
    dsimp only
    have hM0 : 0 < M := by linarith
    have hcard_pos : (0 : ℝ) < ((U3 k).card : ℝ) := card_U3_pos_real_b28 (by omega)
    set A := (U3 k).filter (fun u => gVec k γ u ≤ M)
    set Ac := (U3 k).filter (fun u => ¬ gVec k γ u ≤ M)
    have hgp : ∑ u ∈ U3 k, gVec k γ u * p u = 1 :=
      zero_solver_analytic_wall1_to_wall2_lq_bridge.2.2.1 k γ p hk hp
    have hp_nn : ∀ u ∈ U3 k, 0 ≤ p u := hp.1
    have hp_sum : ∑ u ∈ U3 k, p u = 1 := hp.2.1
    have hsplit_p : ∑ u ∈ A, p u + ∑ u ∈ Ac, p u = 1 := by
      rw [Finset.sum_filter_add_sum_filter_not, hp_sum]
    have hAc_le : M * ∑ u ∈ Ac, p u ≤ 1 := by
      rw [Finset.mul_sum, ← hgp]
      calc ∑ u ∈ Ac, M * p u
          ≤ ∑ u ∈ Ac, gVec k γ u * p u := by
            refine Finset.sum_le_sum fun u hu => ?_
            have hu' := Finset.mem_filter.1 hu
            exact mul_le_mul_of_nonneg_right (le_of_lt (lt_of_not_ge hu'.2)) (hp_nn u hu'.1)
        _ ≤ ∑ u ∈ U3 k, gVec k γ u * p u :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun u hu _ =>
              mul_nonneg (le_of_lt (gVec_pos_b28 k γ u)) (hp_nn u hu)
    have hA_ge : 1 - 1 / M ≤ ∑ u ∈ A, p u := by
      have : ∑ u ∈ Ac, p u ≤ 1 / M := by rw [le_div_iff₀ hM0]; linarith
      linarith
    have h1mM_pos : 0 < 1 - 1 / M := by rw [sub_pos, div_lt_one hM0]; exact hM
    -- Apply Hölder on A with conjugate exponents q and q' = q / (q - 1)
    let q' : ℝ := q / (q - 1)
    have hqm1 : 0 < q - 1 := by linarith
    have hconj : Real.HolderConjugate q q' :=
      Real.holderConjugate_iff.2 ⟨hq, by dsimp only [q']; field_simp [ne_of_gt hqm1, ne_of_gt (show 0 < q by linarith)]; ring⟩
    have hH := Real.inner_le_Lp_mul_Lq_of_nonneg (s := A) (f := p) (g := fun _ => 1) hconj
      (fun u hu => hp_nn u (Finset.mem_filter.1 hu).1) (fun _ _ => by norm_num)
    simp only [mul_one, Real.one_rpow, Finset.sum_const, nsmul_eq_mul] at hH
    have hsum_le_U3 : ∑ u ∈ A, p u ^ q ≤ ∑ u ∈ U3 k, p u ^ q :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun u hu _ =>
        Real.rpow_nonneg (hp_nn u hu) q
    have hH2 : 1 - 1 / M ≤ (∑ u ∈ U3 k, p u ^ q) ^ (1 / q) * (A.card : ℝ) ^ (1 / q') := by
      calc 1 - 1 / M ≤ ∑ u ∈ A, p u := hA_ge
        _ ≤ (∑ u ∈ A, p u ^ q) ^ (1 / q) * (A.card : ℝ) ^ (1 / q') := hH
        _ ≤ (∑ u ∈ U3 k, p u ^ q) ^ (1 / q) * (A.card : ℝ) ^ (1 / q') :=
            mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow (Finset.sum_nonneg fun u hu => Real.rpow_nonneg (hp_nn u (Finset.mem_filter.1 hu).1) q)
                hsum_le_U3 (by positivity))
              (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have hpow := Real.rpow_le_rpow (le_of_lt h1mM_pos) hH2 (by linarith : (0 : ℝ) ≤ q)
    have hsum_nn : 0 ≤ ∑ u ∈ U3 k, p u ^ q :=
      Finset.sum_nonneg fun u hu => Real.rpow_nonneg (hp_nn u hu) q
    rw [Real.mul_rpow (Real.rpow_nonneg hsum_nn _) (Real.rpow_nonneg (Nat.cast_nonneg _) _),
      ← Real.rpow_mul hsum_nn, ← Real.rpow_mul (Nat.cast_nonneg _),
      one_div_mul_cancel (ne_of_gt (show 0 < q by linarith)), Real.rpow_one] at hpow
    have hexp_q' : 1 / q' * q = q - 1 := by
      dsimp only [q']; field_simp [ne_of_gt hqm1, ne_of_gt (show 0 < q by linarith)]
    rw [hexp_q'] at hpow
    unfold kappaQ
    rw [Real.div_rpow (Nat.cast_nonneg _) (le_of_lt hcard_pos)]
    have hrew : ((A.card : ℝ) ^ (q - 1) / ((U3 k).card : ℝ) ^ (q - 1)) *
        (((U3 k).card : ℝ) ^ (q - 1) * ∑ u ∈ U3 k, p u ^ q) =
        (∑ u ∈ U3 k, p u ^ q) * (A.card : ℝ) ^ (q - 1) := by
      have hne : ((U3 k).card : ℝ) ^ (q - 1) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hcard_pos _)
      field_simp [hne]
    rwa [hrew]
  refine ⟨hsublevel, ?_, ?_⟩
  · intro γ q hh3 hq htight B
    have hqm1 : 0 < q - 1 := by linarith
    have h2_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ q := Real.rpow_pos_of_pos (by norm_num) q
    set T := max B 0 + 1
    have hT_pos : 0 < T := by dsimp only [T]; linarith [le_max_right B 0]
    -- Choose ε > 0 small enough that (1/2)^q / ε^(q-1) > T!
    set ε := ((1 / 2 : ℝ) ^ q / (2 * T)) ^ (1 / (q - 1))
    have hε_pos : 0 < ε := Real.rpow_pos_of_pos (div_pos h2_pos (by linarith)) _
    obtain ⟨δ, hδ_pos, K1, hK1⟩ := htight ε hε_pos
    -- Since h3 γ > 1, choose K2 ≥ 2 such that 2 / δ < h3 γ ^ (K2 - 1)!
    have hgap : 0 < h3 γ - 1 := by linarith
    obtain ⟨m0, hm0⟩ := exists_nat_gt ((2 / δ) / (h3 γ - 1))
    refine ⟨max (max K1 2) (m0 + 1), fun k p hk hp => ?_⟩
    have hk2 : 2 ≤ k := le_trans (le_trans (le_max_right K1 2) (le_max_left _ _)) hk
    have hkK1 : K1 ≤ k := le_trans (le_trans (le_max_left K1 2) (le_max_left _ _)) hk
    have hkm0 : m0 ≤ k - 1 := by have : m0 + 1 ≤ k := le_trans (le_max_right _ _) hk; omega
    -- Bernoulli: h3 γ ^ (k - 1) ≥ 1 + (k - 1) * (h3 γ - 1) > 2 / δ
    have hbern : ∀ n : ℕ, 1 + (n : ℝ) * (h3 γ - 1) ≤ h3 γ ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ r ih =>
        rw [pow_succ, Nat.cast_succ]
        have hmul : (1 + (r : ℝ) * (h3 γ - 1)) * h3 γ ≤ h3 γ ^ r * h3 γ :=
          mul_le_mul_of_nonneg_right ih (le_of_lt (h3_pos_b28 γ))
        have hsq : 0 ≤ (r : ℝ) * (h3 γ - 1) ^ 2 := mul_nonneg (Nat.cast_nonneg r) (sq_nonneg _)
        linarith
    have hpow_gt : 2 / δ < h3 γ ^ (k - 1) := by
      have hm_le : (m0 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast hkm0
      have h1 := (div_lt_iff₀ hgap).1 hm0
      have h2 := hbern (k - 1)
      nlinarith
    have h2_le_δh : 2 ≤ δ * h3 γ ^ (k - 1) := by
      have h := (div_lt_iff₀ hδ_pos).1 hpow_gt
      linarith
    -- Every u with gVec k γ u ≤ 2 has gVec k γ u / h3 γ ^ (k - 1) ≤ δ!
    have hsub_filt :
        (U3 k).filter (fun u => gVec k γ u ≤ 2) ⊆
          (U3 k).filter (fun u => gVec k γ u / h3 γ ^ (k - 1) ≤ δ) := by
      intro u hu
      rw [Finset.mem_filter] at hu ⊢
      refine ⟨hu.1, ?_⟩
      rw [div_le_iff₀ (pow_pos (h3_pos_b28 γ) _)]
      linarith
    have hα_le_ε :
        (((U3 k).filter (fun u => gVec k γ u ≤ 2)).card : ℝ) / ((U3 k).card : ℝ) ≤ ε := by
      have hcard_le : (((U3 k).filter (fun u => gVec k γ u ≤ 2)).card : ℝ) ≤
          (((U3 k).filter (fun u => gVec k γ u / h3 γ ^ (k - 1) ≤ δ)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub_filt
      calc (((U3 k).filter (fun u => gVec k γ u ≤ 2)).card : ℝ) / ((U3 k).card : ℝ)
          ≤ (((U3 k).filter (fun u => gVec k γ u / h3 γ ^ (k - 1) ≤ δ)).card : ℝ) / ((U3 k).card : ℝ) :=
            div_le_div_of_nonneg_right hcard_le (le_of_lt (card_U3_pos_real_b28 (by omega)))
        _ ≤ ε := hK1 k hkK1
    have hmain := hsublevel k γ q 2 p hk2 hq (by norm_num) hp
    dsimp only at hmain
    have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [h12] at hmain
    have hα_pow : ((((U3 k).filter (fun u => gVec k γ u ≤ 2)).card : ℝ) / ((U3 k).card : ℝ)) ^ (q - 1) ≤
        ε ^ (q - 1) :=
      Real.rpow_le_rpow (by positivity) hα_le_ε (le_of_lt hqm1)
    have hε_pow : ε ^ (q - 1) = (1 / 2 : ℝ) ^ q / (2 * T) := by
      dsimp only [ε]
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (ne_of_gt hqm1), Real.rpow_one]
    have hkap_nn : 0 ≤ kappaQ k q p := by
      unfold kappaQ
      exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        (Finset.sum_nonneg fun u hu => Real.rpow_nonneg (hp.1 u hu) q)
    have hstep : (1 / 2 : ℝ) ^ q ≤ ((1 / 2 : ℝ) ^ q / (2 * T)) * kappaQ k q p := by
      calc (1 / 2 : ℝ) ^ q
          ≤ ((((U3 k).filter (fun u => gVec k γ u ≤ 2)).card : ℝ) / ((U3 k).card : ℝ)) ^ (q - 1) *
              kappaQ k q p := hmain
        _ ≤ ε ^ (q - 1) * kappaQ k q p := mul_le_mul_of_nonneg_right hα_pow hkap_nn
        _ = ((1 / 2 : ℝ) ^ q / (2 * T)) * kappaQ k q p := by rw [hε_pow]
    have h2T_le : 2 * T ≤ kappaQ k q p := by
      have hpos : 0 < (1 / 2 : ℝ) ^ q / (2 * T) := div_pos h2_pos (by linarith)
      have h1 : (1 / 2 : ℝ) ^ q * (2 * T) ≤ (1 / 2 : ℝ) ^ q * kappaQ k q p := by
        have hrew : ((1 / 2 : ℝ) ^ q / (2 * T)) * kappaQ k q p * (2 * T) =
            (1 / 2 : ℝ) ^ q * kappaQ k q p := by field_simp [ne_of_gt hT_pos]
        have hmul := mul_le_mul_of_nonneg_right hstep (show (0 : ℝ) ≤ 2 * T by linarith)
        rwa [hrew] at hmul
      exact le_of_mul_le_mul_left h1 h2_pos
    have hB_le : B ≤ max B 0 := le_max_left B 0
    dsimp only [T] at h2T_le
    linarith
  · -- Discrete 2-invariance zero-set dichotomy via primitive root 2 mod 3^k
    intro k γ f hk hf_nn heig ⟨u0, hu0, hfz⟩ u hu
    have hstep_dbl : ∀ v ∈ U3 k, f v = 0 → f (dbl3 k v) = 0 := by
      intro v hv hfv
      have hv_eq := heig v hv
      rw [hfv, mul_zero] at hv_eq
      unfold Aunif3 at hv_eq
      have hterm1_nn : 0 ≤ (2 : ℝ) ^ (-γ) * f (dbl3 k v) :=
        mul_nonneg (Real.rpow_nonneg (by norm_num) _) (hf_nn _ (mem_U3_dbl3_b28 (by omega) hv))
      have hterm2_nn : 0 ≤ (if v % 9 = 2 ∨ v % 9 = 8 then
          ((3 : ℝ) / 2) ^ γ * ((1 / 3 : ℝ) * ∑ j ∈ Finset.range 3, f (oddLift3 k v j)) else 0) := by
        split_ifs with hact
        · refine mul_nonneg (Real.rpow_nonneg (by norm_num) _)
            (mul_nonneg (by norm_num) (Finset.sum_nonneg fun j hj => ?_))
          exact hf_nn _ (oddLift3_mem_U3_b28 hk (Finset.mem_filter.2 ⟨hv, hact⟩) (Finset.mem_range.1 hj))
        · exact le_rfl
      have hmul0 : (2 : ℝ) ^ (-γ) * f (dbl3 k v) = 0 := by linarith
      exact (mul_eq_zero.1 hmul0).resolve_left (ne_of_gt (Real.rpow_pos_of_pos (by norm_num) _))
    have hiter : ∀ n : ℕ, (2 ^ n * u0) % 3 ^ k ∈ U3 k ∧ f ((2 ^ n * u0) % 3 ^ k) = 0 := by
      intro n
      induction n with
      | zero =>
        rw [pow_zero, one_mul, Nat.mod_eq_of_lt (mem_U3_iff_b28.1 hu0).1]
        exact ⟨hu0, hfz⟩
      | succ m ih =>
        have hrew : (2 ^ (m + 1) * u0) % 3 ^ k = dbl3 k ((2 ^ m * u0) % 3 ^ k) := by
          unfold dbl3
          rw [pow_succ', mul_assoc, Nat.mul_mod]
          conv_rhs => rw [Nat.mul_mod, Nat.mod_mod]
        rw [hrew]
        exact ⟨mem_U3_dbl3_b28 (by omega) ih.1, hstep_dbl _ ih.1 ih.2⟩
    obtain ⟨n, _, hnu⟩ := two_primRoot_surj_U3_b28 (by omega) hu0 hu
    rw [← hnu]
    exact (hiter n).2

/-! #### Formal Barriers `#37` & `#38` (`[LO3B]`): `⟨2⟩`-Coherent Wave Packet `L^2` Lower Bound -/

/-- Exact complex additive character `e_a^{(j)}(u) = exp(2π i a u / 3^j)` on `ℤ / 3^j ℤ`. -/
private noncomputable def expMode (j a u : ℕ) : ℂ :=
  Complex.exp (Complex.I * ((2 * Real.pi * (a : ℝ) * (u : ℝ) / ((3 ^ j : ℕ) : ℝ) : ℝ) : ℂ))

/-- Exact `N`-term truncated Neumann approximation `T_{γ, N}^{(j)}` to `liftOpC j γ`. -/
private noncomputable def truncOpC (j N : ℕ) (γ : ℝ) (f : ℕ → ℂ) (u : ℕ) : ℂ :=
  let r : ℝ := (2 : ℝ) ^ (-γ) / h3 γ
  let c0 : ℝ := ((3 : ℝ) / 2) ^ γ / h3 γ
  (c0 : ℂ) *
    ∑ n ∈ Finset.range N,
      ((r ^ n : ℝ) : ℂ) *
        let w := (2 ^ n * u) % 3 ^ j
        if w % 9 = 2 ∨ w % 9 = 8 then f (oddBase3 j w) else 0

/-- `k`-step composition of the `N`-term truncated Neumann operator `T_{γ, N}`. -/
private noncomputable def truncOpCChain (j : ℕ) : ℕ → ℕ → ℝ → (ℕ → ℂ) → (ℕ → ℂ)
  | 0, _, _, f => f
  | k + 1, N, γ, f => truncOpC (j + k) N γ (truncOpCChain j k N γ f)

/-- Modulated coarse wave `waveMod j s m F u := e_{2^m}^{(j)}(u) · F(u % 3^s)`. -/
private noncomputable def waveMod (j s m : ℕ) (F : ℕ → ℂ) (u : ℕ) : ℂ :=
  expMode j (2 ^ m) u * F (u % 3 ^ s)

/-- `1`-step coarse convolution shift of a frequency-indexed family of `mod 3^s` functions! -/
private noncomputable def convShift (s N : ℕ) (γ : ℝ) (F : ℕ → ℕ → ℂ) (q u : ℕ) : ℂ :=
  let r : ℝ := (2 : ℝ) ^ (-γ) / h3 γ
  let c0 : ℝ := ((3 : ℝ) / 2) ^ γ / h3 γ
  (c0 : ℂ) *
    ∑ n ∈ Finset.range N,
      if n + 1 ≤ q then
        ((r ^ n : ℝ) : ℂ) *
          let w := (2 ^ n * u) % 3 ^ (s + 1)
          if w % 9 = 2 ∨ w % 9 = 8 then F (q - n - 1) (oddBase3 (s + 1) w) else 0
      else 0

/-- `k`-step iterated `convShift` starting from coarse modulus `3^1`. -/
private noncomputable def convShiftIter : ℕ → ℕ → ℝ → (ℕ → ℕ → ℂ) → (ℕ → ℕ → ℂ)
  | 0, _, _, F => F
  | k + 1, N, γ, F => convShift (k + 1) N γ (convShiftIter k N γ F)

private lemma norm_expMode_b28 (j a u : ℕ) : ‖expMode j a u‖ = 1 :=
  Complex.norm_exp_I_mul_ofReal _

private lemma expMode_mod_b28 (j a u : ℕ) : expMode j a (u % 3 ^ j) = expMode j a u := by
  unfold expMode
  have h3j_pos : (0 : ℝ) < ((3 ^ j : ℕ) : ℝ) := by exact_mod_cast pow_three_pos_b28 j
  have hq := Nat.mod_add_div u (3 ^ j)
  have hu_cast : (u : ℝ) = ((u % 3 ^ j : ℕ) : ℝ) + ((3 ^ j : ℕ) : ℝ) * ((u / 3 ^ j : ℕ) : ℝ) := by
    exact_mod_cast hq.symm
  have harg :
      Complex.I * ((2 * Real.pi * (a : ℝ) * (u : ℝ) / ((3 ^ j : ℕ) : ℝ) : ℝ) : ℂ) =
      Complex.I * ((2 * Real.pi * (a : ℝ) * ((u % 3 ^ j : ℕ) : ℝ) / ((3 ^ j : ℕ) : ℝ) : ℝ) : ℂ) +
        ((a * (u / 3 ^ j) : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [hu_cast]
    push_cast
    have hne : (((3 ^ j : ℕ) : ℂ)) ≠ 0 := by exact_mod_cast ne_of_gt h3j_pos
    field_simp [hne]
  rw [harg, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

private lemma expMode_mul_b28 (j a b u : ℕ) :
    expMode j a ((b * u) % 3 ^ j) = expMode j (a * b) u := by
  rw [expMode_mod_b28]
  unfold expMode
  congr 2; push_cast; ring

private lemma expMode_oddBase3_b28 {j a u : ℕ} (hj : 2 ≤ j) (hu : u ∈ Act3 j) :
    expMode (j - 1) a (oddBase3 j u) =
      Complex.exp (Complex.I * ((-(2 * Real.pi * (a : ℝ) / ((3 ^ j : ℕ) : ℝ)) : ℝ) : ℂ)) *
        expMode j (2 * a) u := by
  have h3j : 3 ^ j = 3 * 3 ^ (j - 1) := pow_three_succ_pred_b28 (by omega)
  have h3j_pos : (0 : ℝ) < ((3 ^ j : ℕ) : ℝ) := by exact_mod_cast pow_three_pos_b28 j
  have h3j1_pos : (0 : ℝ) < ((3 ^ (j - 1) : ℕ) : ℝ) := by exact_mod_cast pow_three_pos_b28 (j - 1)
  have h3m := three_mul_oddBase3_add_one_mod_b28 hj hu
  -- 3 * oddBase3 j u + 1 ≡ 2 * u (mod 3^j), so expMode j a (3 * oddBase3 j u + 1) = expMode j a (2 * u)
  have h1 : expMode j a (3 * oddBase3 j u + 1) = expMode j (2 * a) u := by
    calc expMode j a (3 * oddBase3 j u + 1)
        = expMode j a ((3 * oddBase3 j u + 1) % 3 ^ j) := (expMode_mod_b28 _ _ _).symm
      _ = expMode j a ((2 * u) % 3 ^ j) := by rw [h3m]
      _ = expMode j (a * 2) u := expMode_mul_b28 j a 2 u
      _ = expMode j (2 * a) u := by rw [mul_comm]
  rw [← h1]
  unfold expMode
  rw [← Complex.exp_add]
  congr 1
  have h3jC : (3 : ℂ) ^ j = 3 * (3 : ℂ) ^ (j - 1) := by exact_mod_cast h3j
  have hne : (3 : ℂ) ^ (j - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  push_cast
  rw [h3jC]
  field_simp [hne]
  ring

private lemma l2SqC_nonneg_b28 (j : ℕ) (f : ℕ → ℂ) : 0 ≤ l2SqC j f :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

private lemma l2NormC_nonneg_b28 (j : ℕ) (f : ℕ → ℂ) : 0 ≤ l2NormC j f :=
  Real.sqrt_nonneg _

private lemma l2NormC_sq_b28 (j : ℕ) (f : ℕ → ℂ) : (l2NormC j f) ^ 2 = l2SqC j f :=
  Real.sq_sqrt (l2SqC_nonneg_b28 j f)

private lemma l2NormC_add_le_b28 {j : ℕ} (hj : 1 ≤ j) (f g : ℕ → ℂ) :
    l2NormC j (fun u => f u + g u) ≤ l2NormC j f + l2NormC j g := by
  have hcard_pos : (0 : ℝ) < ((U3 j).card : ℝ) := card_U3_pos_real_b28 hj
  have hcs :
      ∑ u ∈ U3 j, ‖f u‖ * ‖g u‖ ≤
        Real.sqrt (∑ u ∈ U3 j, ‖f u‖ ^ 2) * Real.sqrt (∑ u ∈ U3 j, ‖g u‖ ^ 2) := by
    have hH := Real.inner_le_Lp_mul_Lq_of_nonneg (s := U3 j) (f := fun u => ‖f u‖)
      (g := fun u => ‖g u‖) (p := 2) (q := 2)
      (Real.holderConjugate_iff.2 ⟨by norm_num, by norm_num⟩)
      (fun _ _ => norm_nonneg _) (fun _ _ => norm_nonneg _)
    simpa only [Real.sqrt_eq_rpow, one_div, Real.rpow_two] using hH
  have hsum_le :
      ∑ u ∈ U3 j, ‖f u + g u‖ ^ 2 ≤
        (Real.sqrt (∑ u ∈ U3 j, ‖f u‖ ^ 2) + Real.sqrt (∑ u ∈ U3 j, ‖g u‖ ^ 2)) ^ 2 := by
    have hpt : ∀ u ∈ U3 j, ‖f u + g u‖ ^ 2 ≤ ‖f u‖ ^ 2 + 2 * (‖f u‖ * ‖g u‖) + ‖g u‖ ^ 2 := by
      intro u _
      have ht := norm_add_le (f u) (g u)
      nlinarith [norm_nonneg (f u), norm_nonneg (g u), norm_nonneg (f u + g u)]
    have h1 := Finset.sum_le_sum hpt
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at h1
    have hf_nn : 0 ≤ ∑ u ∈ U3 j, ‖f u‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hg_nn : 0 ≤ ∑ u ∈ U3 j, ‖g u‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hexp : (Real.sqrt (∑ u ∈ U3 j, ‖f u‖ ^ 2) + Real.sqrt (∑ u ∈ U3 j, ‖g u‖ ^ 2)) ^ 2 =
        ∑ u ∈ U3 j, ‖f u‖ ^ 2 +
          2 * (Real.sqrt (∑ u ∈ U3 j, ‖f u‖ ^ 2) * Real.sqrt (∑ u ∈ U3 j, ‖g u‖ ^ 2)) +
          ∑ u ∈ U3 j, ‖g u‖ ^ 2 := by
      rw [add_sq, Real.sq_sqrt hf_nn, Real.sq_sqrt hg_nn]; ring
    linarith
  have hdiv := mul_le_mul_of_nonneg_left hsum_le (one_div_nonneg.2 (le_of_lt hcard_pos))
  have hrhs :
      (1 / ((U3 j).card : ℝ)) *
        (Real.sqrt (∑ u ∈ U3 j, ‖f u‖ ^ 2) + Real.sqrt (∑ u ∈ U3 j, ‖g u‖ ^ 2)) ^ 2 =
      (l2NormC j f + l2NormC j g) ^ 2 := by
    unfold l2NormC l2SqC
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      ← mul_add, mul_pow, Real.sq_sqrt (by positivity)]
  rw [hrhs] at hdiv
  have hrt := Real.sqrt_le_sqrt hdiv
  rwa [Real.sqrt_sq (add_nonneg (l2NormC_nonneg_b28 j f) (l2NormC_nonneg_b28 j g))] at hrt

private lemma l2NormC_sub_le_b28 {j : ℕ} (hj : 1 ≤ j) (f g : ℕ → ℂ) :
    l2NormC j (fun u => f u - g u) ≤ l2NormC j f + l2NormC j g := by
  have heq : (fun u => f u - g u) = (fun u => f u + (-g u)) := by ext u; ring
  have hneg : l2NormC j (fun u => -g u) = l2NormC j g := by
    unfold l2NormC l2SqC; simp
  rw [heq, ← hneg]
  exact l2NormC_add_le_b28 hj f (fun u => -g u)

private lemma l2NormC_reverse_triangle_b28 {j : ℕ} (hj : 1 ≤ j) (f g : ℕ → ℂ) :
    l2NormC j f - l2NormC j (fun u => f u - g u) ≤ l2NormC j g := by
  have h : l2NormC j f ≤ l2NormC j g + l2NormC j (fun u => f u - g u) := by
    have heq : f = fun u => g u + (f u - g u) := by ext u; ring
    conv_lhs => rw [heq]
    exact l2NormC_add_le_b28 hj g (fun u => f u - g u)
  linarith

private lemma l2NormC_smul_b28 (j : ℕ) (c : ℂ) (f : ℕ → ℂ) :
    l2NormC j (fun u => c * f u) = ‖c‖ * l2NormC j f := by
  unfold l2NormC l2SqC
  have hsum : ∑ u ∈ U3 j, ‖c * f u‖ ^ 2 = ‖c‖ ^ 2 * ∑ u ∈ U3 j, ‖f u‖ ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ => by rw [norm_mul, mul_pow]
  rw [hsum, show (1 / ((U3 j).card : ℝ)) * (‖c‖ ^ 2 * ∑ u ∈ U3 j, ‖f u‖ ^ 2) =
    ‖c‖ ^ 2 * ((1 / ((U3 j).card : ℝ)) * ∑ u ∈ U3 j, ‖f u‖ ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

private lemma l2NormC_sum_le_b28 {ι : Type*} {s : Finset ι} {j : ℕ} (hj : 1 ≤ j)
    (F : ι → ℕ → ℂ) :
    l2NormC j (fun u => ∑ i ∈ s, F i u) ≤ ∑ i ∈ s, l2NormC j (F i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    unfold l2NormC l2SqC; simp
  | @insert a t ha ih =>
    have heq : (fun u => ∑ i ∈ insert a t, F i u) = (fun u => F a u + ∑ i ∈ t, F i u) := by
      ext u; exact Finset.sum_insert ha
    rw [heq, Finset.sum_insert ha]
    exact le_trans (l2NormC_add_le_b28 hj _ _) (add_le_add le_rfl ih)

private lemma l2NormC_dbl_pow_b28 {j : ℕ} (hj : 1 ≤ j) (n : ℕ) (f : ℕ → ℂ) :
    l2NormC j (fun u => f ((2 ^ n * u) % 3 ^ j)) = l2NormC j f := by
  unfold l2NormC l2SqC
  congr 2
  induction n with
  | zero =>
    refine Finset.sum_congr rfl fun u hu => ?_
    dsimp only
    rw [pow_zero, one_mul, Nat.mod_eq_of_lt (mem_U3_iff_b28.1 hu).1]
  | succ m ih =>
    have hrew : ∀ u ∈ U3 j, ‖f ((2 ^ (m + 1) * u) % 3 ^ j)‖ ^ 2 =
        ‖f ((2 ^ m * dbl3 j u) % 3 ^ j)‖ ^ 2 := by
      intro u _
      unfold dbl3
      congr 2
      rw [pow_succ, mul_assoc, Nat.mul_mod]
      conv_rhs => rw [Nat.mul_mod, Nat.mod_mod]
    rw [Finset.sum_congr rfl hrew, sum_U3_dbl3_b28 hj (fun u => ‖f ((2 ^ m * u) % 3 ^ j)‖ ^ 2), ih]

private lemma l2NormC_S1_le_b28 {j : ℕ} (hj : 2 ≤ j) (f : ℕ → ℂ) :
    l2NormC j (fun u => if u % 9 = 2 ∨ u % 9 = 8 then f (oddBase3 j u) else 0) ≤ l2NormC (j - 1) f := by
  unfold l2NormC l2SqC
  refine Real.sqrt_le_sqrt ?_
  have hsum :
      ∑ u ∈ U3 j, ‖if u % 9 = 2 ∨ u % 9 = 8 then f (oddBase3 j u) else 0‖ ^ 2 =
      ∑ v ∈ U3 (j - 1), ‖f v‖ ^ 2 := by
    have h1 :
        ∑ u ∈ U3 j, ‖if u % 9 = 2 ∨ u % 9 = 8 then f (oddBase3 j u) else 0‖ ^ 2 =
        ∑ u ∈ U3 j, if u % 9 = 2 ∨ u % 9 = 8 then ‖f (oddBase3 j u)‖ ^ 2 else 0 :=
      Finset.sum_congr rfl fun u _ => by split_ifs <;> simp
    rw [h1, ← Finset.sum_filter]
    exact sum_Act3_oddBase3_b28 hj (fun v => ‖f v‖ ^ 2)
  rw [hsum]
  have hcard : ((U3 j).card : ℝ) = 3 * ((U3 (j - 1)).card : ℝ) := by
    rw [card_U3_b28 (by omega), card_U3_b28 (by omega), pow_three_succ_pred_b28 (by omega)]
    push_cast; ring
  rw [hcard]
  have hcp : (0 : ℝ) < ((U3 (j - 1)).card : ℝ) := card_U3_pos_real_b28 (by omega)
  have hsnn : 0 ≤ ∑ v ∈ U3 (j - 1), ‖f v‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h13 : 1 / (3 * ((U3 (j - 1)).card : ℝ)) ≤ 1 / ((U3 (j - 1)).card : ℝ) := by
    rw [div_le_div_iff₀ (by linarith) hcp]; linarith
  exact mul_le_mul_of_nonneg_right h13 hsnn

/-- Uniform `L^2` operator norm bound `‖truncOpC j N γ f‖_2 ≤ 3 * ‖f‖_2` (`∀ j ≥ 2, ∀ N, ∀ γ`)! -/
private lemma l2NormC_truncOpC_le_b28 {j N : ℕ} (hj : 2 ≤ j) (γ : ℝ) (f : ℕ → ℂ) :
    l2NormC j (truncOpC j N γ f) ≤ 3 * l2NormC (j - 1) f := by
  set r : ℝ := (2 : ℝ) ^ (-γ) / h3 γ
  have hr0 : 0 < r := r_ratio_pos_b28 γ
  have hr1 : r < 1 := r_ratio_lt_one_b28 γ
  have hh3_pos : 0 < h3 γ := h3_pos_b28 γ
  have hc0_pos : 0 < ((3 : ℝ) / 2) ^ γ / h3 γ := div_pos (Real.rpow_pos_of_pos (by norm_num) _) hh3_pos
  have h1mr : ((3 : ℝ) / 2) ^ γ / h3 γ / (1 - r) = 3 := by
    have hdef : h3 γ = (2 : ℝ) ^ (-γ) + ((3 : ℝ) / 2) ^ γ / 3 := by unfold h3 hGen; norm_num
    have hsub : 1 - r = ((3 : ℝ) / 2) ^ γ / (3 * h3 γ) := by
      dsimp only [r]; field_simp [ne_of_gt hh3_pos]; linarith
    rw [hsub]
    have hw_ne : ((3 : ℝ) / 2) ^ γ ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos (by norm_num) _)
    field_simp [ne_of_gt hh3_pos, hw_ne]
  unfold truncOpC
  rw [l2NormC_smul_b28, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hc0_pos)]
  have hsum_le := l2NormC_sum_le_b28 (j := j) (by omega) (s := Finset.range N)
    (fun n u => ((r ^ n : ℝ) : ℂ) *
      let w := (2 ^ n * u) % 3 ^ j
      if w % 9 = 2 ∨ w % 9 = 8 then f (oddBase3 j w) else 0)
  have hterm : ∀ n ∈ Finset.range N,
      l2NormC j (fun u => ((r ^ n : ℝ) : ℂ) *
        let w := (2 ^ n * u) % 3 ^ j
        if w % 9 = 2 ∨ w % 9 = 8 then f (oddBase3 j w) else 0) ≤
      r ^ n * l2NormC (j - 1) f := by
    intro n _
    rw [l2NormC_smul_b28, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hd := l2NormC_dbl_pow_b28 (j := j) (by omega) n
      (fun w => if w % 9 = 2 ∨ w % 9 = 8 then f (oddBase3 j w) else 0)
    exact mul_le_mul_of_nonneg_left (le_trans (le_of_eq hd) (l2NormC_S1_le_b28 hj f)) (by positivity)
  have hgeom : ∑ n ∈ Finset.range N, r ^ n ≤ 1 / (1 - r) := by
    rw [geom_sum_eq (ne_of_lt hr1)]
    have h1 : 1 - r ^ N ≤ 1 := by linarith [pow_nonneg (le_of_lt hr0) N]
    have hrew : (r ^ N - 1) / (r - 1) = (1 - r ^ N) / (1 - r) := by
      field_simp [show r - 1 ≠ 0 by linarith, show 1 - r ≠ 0 by linarith]; ring
    rw [hrew]
    exact div_le_div_of_nonneg_right h1 (by linarith)
  calc (((3 : ℝ) / 2) ^ γ / h3 γ) *
        l2NormC j (fun u => ∑ n ∈ Finset.range N, ((r ^ n : ℝ) : ℂ) *
          let w := (2 ^ n * u) % 3 ^ j
          if w % 9 = 2 ∨ w % 9 = 8 then f (oddBase3 j w) else 0)
      ≤ (((3 : ℝ) / 2) ^ γ / h3 γ) * ∑ n ∈ Finset.range N, r ^ n * l2NormC (j - 1) f :=
        mul_le_mul_of_nonneg_left (le_trans hsum_le (Finset.sum_le_sum hterm)) (le_of_lt hc0_pos)
    _ = (((3 : ℝ) / 2) ^ γ / h3 γ) * ((∑ n ∈ Finset.range N, r ^ n) * l2NormC (j - 1) f) := by
        rw [← Finset.sum_mul]
    _ ≤ (((3 : ℝ) / 2) ^ γ / h3 γ) * ((1 / (1 - r)) * l2NormC (j - 1) f) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hgeom (l2NormC_nonneg_b28 _ _))
          (le_of_lt hc0_pos)
    _ = (((3 : ℝ) / 2) ^ γ / h3 γ / (1 - r)) * l2NormC (j - 1) f := by ring
    _ = 3 * l2NormC (j - 1) f := by rw [h1mr]

/-- Uniform `L^2` operator norm bound `‖liftOpC j γ f‖_2 ≤ 3 * ‖f‖_2` (`∀ j ≥ 2, ∀ γ`)! -/
private lemma l2NormC_liftOpC_le_b28 {j : ℕ} (hj : 2 ≤ j) (γ : ℝ) (f : ℕ → ℂ) :
    l2NormC j (liftOpC j γ f) ≤ 3 * l2NormC (j - 1) f := by
  set P := 2 * 3 ^ (j - 1)
  have hP_pos : 0 < P := Nat.mul_pos (by omega) (pow_three_pos_b28 _)
  set r : ℝ := (2 : ℝ) ^ (-γ) / h3 γ
  have hr0 : 0 < r := r_ratio_pos_b28 γ
  have hr1 : r < 1 := r_ratio_lt_one_b28 γ
  have h1mrP : 0 < 1 - r ^ P := sub_pos.2 (pow_lt_one₀ (le_of_lt hr0) hr1 (by omega))
  have hh3_pos : 0 < h3 γ := h3_pos_b28 γ
  have hc0_pos : 0 < ((3 : ℝ) / 2) ^ γ / (h3 γ * (1 - r ^ P)) :=
    div_pos (Real.rpow_pos_of_pos (by norm_num) _) (mul_pos hh3_pos h1mrP)
  have h1mr : ((3 : ℝ) / 2) ^ γ / h3 γ / (1 - r) = 3 := by
    have hdef : h3 γ = (2 : ℝ) ^ (-γ) + ((3 : ℝ) / 2) ^ γ / 3 := by unfold h3 hGen; norm_num
    have hsub : 1 - r = ((3 : ℝ) / 2) ^ γ / (3 * h3 γ) := by
      dsimp only [r]; field_simp [ne_of_gt hh3_pos]; linarith
    rw [hsub]
    have hw_ne : ((3 : ℝ) / 2) ^ γ ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos (by norm_num) _)
    field_simp [ne_of_gt hh3_pos, hw_ne]
  unfold liftOpC
  rw [l2NormC_smul_b28, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hc0_pos)]
  have hsum_le := l2NormC_sum_le_b28 (j := j) (by omega) (s := Finset.range P)
    (fun n u => ((r ^ n : ℝ) : ℂ) *
      let w := (2 ^ n * u) % 3 ^ j
      if w % 9 = 2 ∨ w % 9 = 8 then f (oddBase3 j w) else 0)
  have hterm : ∀ n ∈ Finset.range P,
      l2NormC j (fun u => ((r ^ n : ℝ) : ℂ) *
        let w := (2 ^ n * u) % 3 ^ j
        if w % 9 = 2 ∨ w % 9 = 8 then f (oddBase3 j w) else 0) ≤
      r ^ n * l2NormC (j - 1) f := by
    intro n _
    rw [l2NormC_smul_b28, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hd := l2NormC_dbl_pow_b28 (j := j) (by omega) n
      (fun w => if w % 9 = 2 ∨ w % 9 = 8 then f (oddBase3 j w) else 0)
    exact mul_le_mul_of_nonneg_left (le_trans (le_of_eq hd) (l2NormC_S1_le_b28 hj f)) (by positivity)
  have hgeom : ∑ n ∈ Finset.range P, r ^ n = (1 - r ^ P) / (1 - r) := by
    rw [geom_sum_eq (ne_of_lt hr1)]
    field_simp [show r - 1 ≠ 0 by linarith, show 1 - r ≠ 0 by linarith]; ring
  calc (((3 : ℝ) / 2) ^ γ / (h3 γ * (1 - r ^ P))) *
        l2NormC j (fun u => ∑ n ∈ Finset.range P, ((r ^ n : ℝ) : ℂ) *
          let w := (2 ^ n * u) % 3 ^ j
          if w % 9 = 2 ∨ w % 9 = 8 then f (oddBase3 j w) else 0)
      ≤ (((3 : ℝ) / 2) ^ γ / (h3 γ * (1 - r ^ P))) * ((∑ n ∈ Finset.range P, r ^ n) * l2NormC (j - 1) f) := by
        rw [Finset.sum_mul]
        exact mul_le_mul_of_nonneg_left (le_trans hsum_le (Finset.sum_le_sum hterm)) (le_of_lt hc0_pos)
    _ = (((3 : ℝ) / 2) ^ γ / h3 γ / (1 - r)) * l2NormC (j - 1) f := by
        rw [hgeom]; field_simp [ne_of_gt hh3_pos, ne_of_gt h1mrP, show 1 - r ≠ 0 by linarith]
    _ = 3 * l2NormC (j - 1) f := by rw [h1mr]

/-- Exact 1-step truncation error `‖liftOpC j γ f - truncOpC j N γ f‖_2 ≤ 6 * r^N / (1 - r^P) * ‖f‖_2`
for every `N ≤ P = 2 * 3^(j - 1)`! -/
private lemma l2NormC_liftOpC_sub_truncOpC_le_b28 {j N : ℕ} (hj : 2 ≤ j) (hNP : N ≤ 2 * 3 ^ (j - 1))
    (γ : ℝ) (f : ℕ → ℂ) :
    l2NormC j (fun u => liftOpC j γ f u - truncOpC j N γ f u) ≤
      (6 * ((2 : ℝ) ^ (-γ) / h3 γ) ^ N / (1 - ((2 : ℝ) ^ (-γ) / h3 γ) ^ (2 * 3 ^ (j - 1)))) *
        l2NormC (j - 1) f := by
  set P := 2 * 3 ^ (j - 1)
  have hP_pos : 0 < P := Nat.mul_pos (by omega) (pow_three_pos_b28 _)
  set r : ℝ := (2 : ℝ) ^ (-γ) / h3 γ
  have hr0 : 0 < r := r_ratio_pos_b28 γ
  have hr1 : r < 1 := r_ratio_lt_one_b28 γ
  have h1mrP : 0 < 1 - r ^ P := sub_pos.2 (pow_lt_one₀ (le_of_lt hr0) hr1 (by omega))
  have hh3_pos : 0 < h3 γ := h3_pos_b28 γ
  have hc0_pos : 0 < ((3 : ℝ) / 2) ^ γ / h3 γ := div_pos (Real.rpow_pos_of_pos (by norm_num) _) hh3_pos
  have h1mr : ((3 : ℝ) / 2) ^ γ / h3 γ / (1 - r) = 3 := by
    have hdef : h3 γ = (2 : ℝ) ^ (-γ) + ((3 : ℝ) / 2) ^ γ / 3 := by unfold h3 hGen; norm_num
    have hsub : 1 - r = ((3 : ℝ) / 2) ^ γ / (3 * h3 γ) := by
      dsimp only [r]; field_simp [ne_of_gt hh3_pos]; linarith
    rw [hsub]
    have hw_ne : ((3 : ℝ) / 2) ^ γ ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos (by norm_num) _)
    field_simp [ne_of_gt hh3_pos, hw_ne]
  set c0 : ℝ := ((3 : ℝ) / 2) ^ γ / h3 γ
  set c1 : ℝ := ((3 : ℝ) / 2) ^ γ / (h3 γ * (1 - r ^ P))
  set c2 : ℝ := ((3 : ℝ) / 2) ^ γ * r ^ P / (h3 γ * (1 - r ^ P))
  have hc1_nn : 0 ≤ c1 := by dsimp only [c1]; positivity
  have hc2_nn : 0 ≤ c2 := by dsimp only [c2]; positivity
  let term : ℕ → ℕ → ℂ := fun n u =>
    ((r ^ n : ℝ) : ℂ) *
      let w := (2 ^ n * u) % 3 ^ j
      if w % 9 = 2 ∨ w % 9 = 8 then f (oddBase3 j w) else 0
  have hsplit : ∀ u : ℕ,
      liftOpC j γ f u - truncOpC j N γ f u =
        (c1 : ℂ) * (∑ n ∈ Finset.Ico N P, term n u) +
        (c2 : ℂ) * (∑ n ∈ Finset.range N, term n u) := by
    intro u
    unfold liftOpC truncOpC
    have hrange : Finset.range P = Finset.range N ∪ Finset.Ico N P := by
      ext n; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range N) (Finset.Ico N P) :=
      Finset.disjoint_left.2 fun n hn1 hn2 => by
        rw [Finset.mem_range] at hn1; rw [Finset.mem_Ico] at hn2; omega
    have hsum_split : ∑ n ∈ Finset.range P, term n u =
        (∑ n ∈ Finset.range N, term n u) + (∑ n ∈ Finset.Ico N P, term n u) := by
      rw [hrange, Finset.sum_union hdisj]
    change (c1 : ℂ) * (∑ n ∈ Finset.range P, term n u) -
        (c0 : ℂ) * (∑ n ∈ Finset.range N, term n u) = _
    rw [hsum_split]
    have hcoef : (c1 : ℂ) - (c0 : ℂ) = (c2 : ℂ) := by
      have hreal : c1 - c0 = c2 := by
        dsimp only [c1, c0, c2]
        field_simp [ne_of_gt hh3_pos, ne_of_gt h1mrP]
        ring
      exact_mod_cast hreal
    calc (c1 : ℂ) * ((∑ n ∈ Finset.range N, term n u) + ∑ n ∈ Finset.Ico N P, term n u) -
          (c0 : ℂ) * ∑ n ∈ Finset.range N, term n u
        = (c1 : ℂ) * ∑ n ∈ Finset.Ico N P, term n u +
            ((c1 : ℂ) - (c0 : ℂ)) * ∑ n ∈ Finset.range N, term n u := by ring
      _ = _ := by rw [hcoef]
  have hterm_bd : ∀ n : ℕ, l2NormC j (term n) ≤ r ^ n * l2NormC (j - 1) f := by
    intro n
    dsimp only [term]
    rw [l2NormC_smul_b28, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hd := l2NormC_dbl_pow_b28 (j := j) (by omega) n
      (fun w => if w % 9 = 2 ∨ w % 9 = 8 then f (oddBase3 j w) else 0)
    exact mul_le_mul_of_nonneg_left (le_trans (le_of_eq hd) (l2NormC_S1_le_b28 hj f)) (by positivity)
  have hIco_sum : ∑ n ∈ Finset.Ico N P, r ^ n ≤ r ^ N / (1 - r) := by
    have hsub : ∑ n ∈ Finset.Ico N P, r ^ n = (∑ n ∈ Finset.range P, r ^ n) - ∑ n ∈ Finset.range N, r ^ n := by
      have hrange : Finset.range P = Finset.range N ∪ Finset.Ico N P := by
        ext n; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hdisj : Disjoint (Finset.range N) (Finset.Ico N P) :=
        Finset.disjoint_left.2 fun n h1 h2 => by
          rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega
      have := Finset.sum_union hdisj (f := fun n => r ^ n)
      rw [← hrange] at this; linarith
    rw [hsub, geom_sum_eq (ne_of_lt hr1), geom_sum_eq (ne_of_lt hr1)]
    have hrew : (r ^ P - 1) / (r - 1) - (r ^ N - 1) / (r - 1) = (r ^ N - r ^ P) / (1 - r) := by
      field_simp [show r - 1 ≠ 0 by linarith, show 1 - r ≠ 0 by linarith]; ring
    rw [hrew]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg (le_of_lt hr0) P]) (by linarith)
  have hRng_sum : ∑ n ∈ Finset.range N, r ^ n ≤ 1 / (1 - r) := by
    rw [geom_sum_eq (ne_of_lt hr1)]
    have hrew : (r ^ N - 1) / (r - 1) = (1 - r ^ N) / (1 - r) := by
      field_simp [show r - 1 ≠ 0 by linarith, show 1 - r ≠ 0 by linarith]; ring
    rw [hrew]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg (le_of_lt hr0) N]) (by linarith)
  have hrP_le_rN : r ^ P ≤ r ^ N := pow_le_pow_of_le_one (le_of_lt hr0) (le_of_lt hr1) hNP
  have hfun : (fun u => liftOpC j γ f u - truncOpC j N γ f u) =
      (fun u => (c1 : ℂ) * (∑ n ∈ Finset.Ico N P, term n u) +
        (c2 : ℂ) * (∑ n ∈ Finset.range N, term n u)) :=
    funext hsplit
  rw [hfun]
  have htri := l2NormC_add_le_b28 (j := j) (by omega)
    (fun u => (c1 : ℂ) * ∑ n ∈ Finset.Ico N P, term n u)
    (fun u => (c2 : ℂ) * ∑ n ∈ Finset.range N, term n u)
  rw [l2NormC_smul_b28, l2NormC_smul_b28, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg hc1_nn, Real.norm_of_nonneg hc2_nn] at htri
  have hb1 : l2NormC j (fun u => ∑ n ∈ Finset.Ico N P, term n u) ≤ (r ^ N / (1 - r)) * l2NormC (j - 1) f :=
    calc l2NormC j (fun u => ∑ n ∈ Finset.Ico N P, term n u)
        ≤ ∑ n ∈ Finset.Ico N P, l2NormC j (term n) := l2NormC_sum_le_b28 (by omega) term
      _ ≤ ∑ n ∈ Finset.Ico N P, r ^ n * l2NormC (j - 1) f := Finset.sum_le_sum fun n _ => hterm_bd n
      _ = (∑ n ∈ Finset.Ico N P, r ^ n) * l2NormC (j - 1) f := (Finset.sum_mul _ _ _).symm
      _ ≤ (r ^ N / (1 - r)) * l2NormC (j - 1) f := mul_le_mul_of_nonneg_right hIco_sum (l2NormC_nonneg_b28 _ _)
  have hb2 : l2NormC j (fun u => ∑ n ∈ Finset.range N, term n u) ≤ (1 / (1 - r)) * l2NormC (j - 1) f :=
    calc l2NormC j (fun u => ∑ n ∈ Finset.range N, term n u)
        ≤ ∑ n ∈ Finset.range N, l2NormC j (term n) := l2NormC_sum_le_b28 (by omega) term
      _ ≤ ∑ n ∈ Finset.range N, r ^ n * l2NormC (j - 1) f := Finset.sum_le_sum fun n _ => hterm_bd n
      _ = (∑ n ∈ Finset.range N, r ^ n) * l2NormC (j - 1) f := (Finset.sum_mul _ _ _).symm
      _ ≤ (1 / (1 - r)) * l2NormC (j - 1) f := mul_le_mul_of_nonneg_right hRng_sum (l2NormC_nonneg_b28 _ _)
  have ht1 : c1 * ((r ^ N / (1 - r)) * l2NormC (j - 1) f) =
      (3 * r ^ N / (1 - r ^ P)) * l2NormC (j - 1) f := by
    dsimp only [c1]
    calc (((3 : ℝ) / 2) ^ γ / (h3 γ * (1 - r ^ P))) * ((r ^ N / (1 - r)) * l2NormC (j - 1) f)
        = ((((3 : ℝ) / 2) ^ γ / h3 γ / (1 - r)) * r ^ N / (1 - r ^ P)) * l2NormC (j - 1) f := by
            field_simp [ne_of_gt hh3_pos, ne_of_gt h1mrP, show 1 - r ≠ 0 by linarith]
      _ = (3 * r ^ N / (1 - r ^ P)) * l2NormC (j - 1) f := by rw [h1mr]
  have ht2 : c2 * ((1 / (1 - r)) * l2NormC (j - 1) f) ≤
      (3 * r ^ N / (1 - r ^ P)) * l2NormC (j - 1) f := by
    dsimp only [c2]
    have heq : (((3 : ℝ) / 2) ^ γ * r ^ P / (h3 γ * (1 - r ^ P))) * ((1 / (1 - r)) * l2NormC (j - 1) f) =
        (3 * r ^ P / (1 - r ^ P)) * l2NormC (j - 1) f := by
      calc (((3 : ℝ) / 2) ^ γ * r ^ P / (h3 γ * (1 - r ^ P))) * ((1 / (1 - r)) * l2NormC (j - 1) f)
          = ((((3 : ℝ) / 2) ^ γ / h3 γ / (1 - r)) * r ^ P / (1 - r ^ P)) * l2NormC (j - 1) f := by
              field_simp [ne_of_gt hh3_pos, ne_of_gt h1mrP, show 1 - r ≠ 0 by linarith]
        _ = (3 * r ^ P / (1 - r ^ P)) * l2NormC (j - 1) f := by rw [h1mr]
    rw [heq]
    refine mul_le_mul_of_nonneg_right ?_ (l2NormC_nonneg_b28 _ _)
    exact div_le_div_of_nonneg_right (by linarith) (le_of_lt h1mrP)
  have hcomb :
      c1 * l2NormC j (fun u => ∑ n ∈ Finset.Ico N P, term n u) +
      c2 * l2NormC j (fun u => ∑ n ∈ Finset.range N, term n u) ≤
      (6 * r ^ N / (1 - r ^ P)) * l2NormC (j - 1) f := by
    have ha := le_trans (mul_le_mul_of_nonneg_left hb1 hc1_nn) (le_of_eq ht1)
    have hb := le_trans (mul_le_mul_of_nonneg_left hb2 hc2_nn) ht2
    calc c1 * l2NormC j (fun u => ∑ n ∈ Finset.Ico N P, term n u) +
          c2 * l2NormC j (fun u => ∑ n ∈ Finset.range N, term n u)
        ≤ (3 * r ^ N / (1 - r ^ P)) * l2NormC (j - 1) f +
            (3 * r ^ N / (1 - r ^ P)) * l2NormC (j - 1) f := add_le_add ha hb
      _ = (6 * r ^ N / (1 - r ^ P)) * l2NormC (j - 1) f := by ring
  exact le_trans htri hcomb

/-- Multi-step `L^2` truncation bound `‖liftOpCChain j k γ f - truncOpCChain j k N γ f‖_2 ≤ k * 3^(k-1) * ...`! -/
private lemma l2NormC_chain_sub_trunc_le_b28 {j N : ℕ} (hj : 2 ≤ j) (hNP : N ≤ 2 * 3 ^ (j - 1))
    (γ : ℝ) :
    ∀ k : ℕ, ∀ f : ℕ → ℂ,
      l2NormC (j + k - 1) (fun u => liftOpCChain j k γ f u - truncOpCChain j k N γ f u) ≤
        (k : ℝ) * (3 : ℝ) ^ k *
          (2 * ((2 : ℝ) ^ (-γ) / h3 γ) ^ N / (1 - ((2 : ℝ) ^ (-γ) / h3 γ) ^ (2 * 3 ^ (j - 1)))) *
          l2NormC (j - 1) f := by
  intro k
  set r : ℝ := (2 : ℝ) ^ (-γ) / h3 γ
  have hr0 : 0 < r := r_ratio_pos_b28 γ
  have hr1 : r < 1 := r_ratio_lt_one_b28 γ
  have hP_pos : 0 < 2 * 3 ^ (j - 1) := Nat.mul_pos (by omega) (pow_three_pos_b28 _)
  have h1mrP : 0 < 1 - r ^ (2 * 3 ^ (j - 1)) := sub_pos.2 (pow_lt_one₀ (le_of_lt hr0) hr1 (by omega))
  induction k with
  | zero =>
    intro f
    simp only [liftOpCChain, truncOpCChain, sub_self, Nat.cast_zero, zero_mul]
    unfold l2NormC l2SqC; simp
  | succ m ih =>
    intro f
    have hsub1 : j + (m + 1) - 1 = j + m := by omega
    have hsub2 : j + m - 1 = j + m - 1 := rfl
    rw [hsub1]
    set gL := liftOpCChain j m γ f
    set gT := truncOpCChain j m N γ f
    have hsplit : ∀ u : ℕ,
        liftOpCChain j (m + 1) γ f u - truncOpCChain j (m + 1) N γ f u =
          liftOpC (j + m) γ (fun w => gL w - gT w) u +
          (liftOpC (j + m) γ gT u - truncOpC (j + m) N γ gT u) := by
      intro u
      change liftOpC (j + m) γ gL u - truncOpC (j + m) N γ gT u = _
      have hlin : liftOpC (j + m) γ gL u - liftOpC (j + m) γ gT u =
          liftOpC (j + m) γ (fun w => gL w - gT w) u := by
        unfold liftOpC
        dsimp only
        rw [← mul_sub, ← Finset.sum_sub_distrib]
        congr 1; refine Finset.sum_congr rfl fun n _ => ?_
        rw [← mul_sub]; congr 1; split_ifs <;> ring
      rw [← hlin]; ring
    have hfun : (fun u => liftOpCChain j (m + 1) γ f u - truncOpCChain j (m + 1) N γ f u) =
        (fun u => liftOpC (j + m) γ (fun w => gL w - gT w) u +
          (liftOpC (j + m) γ gT u - truncOpC (j + m) N γ gT u)) := funext hsplit
    rw [hfun]
    have htri := l2NormC_add_le_b28 (j := j + m) (by omega)
      (liftOpC (j + m) γ (fun w => gL w - gT w))
      (fun u => liftOpC (j + m) γ gT u - truncOpC (j + m) N γ gT u)
    have h1 := le_trans (l2NormC_liftOpC_le_b28 (j := j + m) (by omega) γ (fun w => gL w - gT w))
      (mul_le_mul_of_nonneg_left (ih f) (by norm_num))
    have hP_le : 2 * 3 ^ (j - 1) ≤ 2 * 3 ^ (j + m - 1) :=
      Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by omega) (by omega))
    have h2 := l2NormC_liftOpC_sub_truncOpC_le_b28 (j := j + m) (N := N) (by omega)
      (le_trans hNP hP_le) γ gT
    have hden_le : 1 - r ^ (2 * 3 ^ (j - 1)) ≤ 1 - r ^ (2 * 3 ^ (j + m - 1)) := by
      have := pow_le_pow_of_le_one (le_of_lt hr0) (le_of_lt hr1) hP_le; linarith
    have hfrac_le :
        6 * r ^ N / (1 - r ^ (2 * 3 ^ (j + m - 1))) ≤ 6 * r ^ N / (1 - r ^ (2 * 3 ^ (j - 1))) :=
      div_le_div_of_nonneg_left (by positivity) h1mrP hden_le
    -- Also ‖gT‖_2 ≤ 3^m * ‖f‖_2 by induction on m!
    have hgT_bd : ∀ s : ℕ, l2NormC (j + s - 1) (truncOpCChain j s N γ f) ≤ (3 : ℝ) ^ s * l2NormC (j - 1) f := by
      intro s
      induction s with
      | zero => simp [truncOpCChain]
      | succ t iht =>
        rw [show j + (t + 1) - 1 = j + t by omega, pow_succ', mul_assoc]
        exact le_trans (l2NormC_truncOpC_le_b28 (j := j + t) (by omega) γ _)
          (mul_le_mul_of_nonneg_left iht (by norm_num : (0 : ℝ) ≤ 3))
    have h2' : l2NormC (j + m) (fun u => liftOpC (j + m) γ gT u - truncOpC (j + m) N γ gT u) ≤
        (6 * r ^ N / (1 - r ^ (2 * 3 ^ (j - 1)))) * ((3 : ℝ) ^ m * l2NormC (j - 1) f) :=
      calc l2NormC (j + m) (fun u => liftOpC (j + m) γ gT u - truncOpC (j + m) N γ gT u)
          ≤ (6 * r ^ N / (1 - r ^ (2 * 3 ^ (j + m - 1)))) * l2NormC (j + m - 1) gT := h2
        _ ≤ (6 * r ^ N / (1 - r ^ (2 * 3 ^ (j - 1)))) * l2NormC (j + m - 1) gT :=
            mul_le_mul_of_nonneg_right hfrac_le (l2NormC_nonneg_b28 _ _)
        _ ≤ (6 * r ^ N / (1 - r ^ (2 * 3 ^ (j - 1)))) * ((3 : ℝ) ^ m * l2NormC (j - 1) f) :=
            mul_le_mul_of_nonneg_left (hgT_bd m) (by positivity)
    rw [Nat.cast_succ, pow_succ']
    refine le_trans htri ?_
    calc l2NormC (j + m) (liftOpC (j + m) γ (fun w => gL w - gT w)) +
          l2NormC (j + m) (fun u => liftOpC (j + m) γ gT u - truncOpC (j + m) N γ gT u)
        ≤ 3 * ((m : ℝ) * (3 : ℝ) ^ m * (2 * r ^ N / (1 - r ^ (2 * 3 ^ (j - 1)))) * l2NormC (j - 1) f) +
            (6 * r ^ N / (1 - r ^ (2 * 3 ^ (j - 1)))) * ((3 : ℝ) ^ m * l2NormC (j - 1) f) :=
          add_le_add h1 h2'
      _ = ((m : ℝ) + 1) * (3 * (3 : ℝ) ^ m) * (2 * r ^ N / (1 - r ^ (2 * 3 ^ (j - 1)))) *
            l2NormC (j - 1) f := by ring

/-- Exact geometric-series sum of roots of unity: for `0 < d < M`, `∑_{t < M} exp(2π i d t / M) = 0`. -/
private lemma sum_roots_of_unity_zero_b28 {d M : ℕ} (hd0 : 0 < d) (hdM : d < M) :
    ∑ t ∈ Finset.range M,
      Complex.exp (Complex.I * ((2 * Real.pi * (d : ℝ) * (t : ℝ) / (M : ℝ) : ℝ) : ℂ)) = 0 := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  set θ : ℝ := 2 * Real.pi * (d : ℝ) / (M : ℝ)
  set ζ : ℂ := Complex.exp (Complex.I * (θ : ℂ))
  have hpow : ∀ t : ℕ,
      Complex.exp (Complex.I * ((2 * Real.pi * (d : ℝ) * (t : ℝ) / (M : ℝ) : ℝ) : ℂ)) = ζ ^ t := by
    intro t
    dsimp only [ζ, θ]
    rw [← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  rw [Finset.sum_congr rfl fun t _ => hpow t]
  have hζM : ζ ^ M = 1 := by
    dsimp only [ζ, θ]
    rw [← Complex.exp_nat_mul]
    have harg : (M : ℂ) * (Complex.I * ((2 * Real.pi * (d : ℝ) / (M : ℝ) : ℝ) : ℂ)) =
        (d : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast
      have hne : (M : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hM_pos
      field_simp [hne]
    rw [harg, Complex.exp_nat_mul_two_pi_mul_I]
  have hζ_ne1 : ζ ≠ 1 := by
    intro heq
    have him := Complex.exp_eq_one_iff.1 heq
    rcases him with ⟨k, hk⟩
    have hθ_eq : θ = (k : ℝ) * (2 * Real.pi) := by
      have h1 : Complex.I * (θ : ℂ) = ((k : ℝ) * (2 * Real.pi) : ℝ) * Complex.I := by
        push_cast; rw [hk]; ring
      have h2 : (θ : ℂ) = (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) := by
        have hI : Complex.I ≠ 0 := Complex.I_ne_zero
        have : Complex.I * (θ : ℂ) = Complex.I * (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) := by
          rw [h1]; ring
        exact mul_left_cancel₀ hI this
      exact Complex.ofReal_injective h2
    have hθ0 : 0 < θ := div_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) (by exact_mod_cast hd0)) hM_pos
    have hθ1 : θ < 2 * Real.pi := by
      dsimp only [θ]
      rw [div_lt_iff₀ hM_pos]
      have hdM_R : (d : ℝ) < (M : ℝ) := by exact_mod_cast hdM
      nlinarith [Real.pi_pos]
    have hk0 : (0 : ℝ) < (k : ℝ) := by nlinarith [Real.pi_pos]
    have hk1 : (k : ℝ) < 1 := by nlinarith [Real.pi_pos]
    have hk_int0 : (0 : ℤ) < k := by exact_mod_cast hk0
    have hk_int1 : k < (1 : ℤ) := by exact_mod_cast hk1
    omega
  have hgeom := geom_sum_mul ζ M
  rw [hζM, sub_self] at hgeom
  exact (mul_eq_zero.1 hgeom).resolve_right (sub_ne_zero.2 hζ_ne1)

/-- Exact `U_3(j)` fiber-sum decomposition over `U_3(s) × Finset.range (3 ^ (j - s))` (`1 ≤ s ≤ j`). -/
private lemma sum_U3_coarse_b28 {α : Type*} [AddCommMonoid α] {s j : ℕ} (hs : 1 ≤ s) (hsj : s ≤ j)
    (f : ℕ → α) :
    ∑ u ∈ U3 j, f u = ∑ v ∈ U3 s, ∑ t ∈ Finset.range (3 ^ (j - s)), f (v + t * 3 ^ s) := by
  have hpow : 3 ^ j = 3 ^ s * 3 ^ (j - s) := by rw [← pow_add, Nat.add_sub_cancel' hsj]
  have h3s : 3 ∣ 3 ^ s := three_dvd_pow_three_b28 hs
  rw [← Finset.sum_product']
  refine Finset.sum_bij (fun u _ => (u % 3 ^ s, u / 3 ^ s)) ?_ ?_ ?_ ?_
  · intro u hu
    rw [mem_U3_iff_b28] at hu
    rw [Finset.mem_product, mem_U3_iff_b28, Finset.mem_range]
    refine ⟨⟨Nat.mod_lt _ (pow_three_pos_b28 s), by rw [Nat.mod_mod_of_dvd _ h3s]; exact hu.2⟩, ?_⟩
    rw [hpow] at hu
    exact Nat.div_lt_of_lt_mul hu.1
  · intro u1 _ u2 _ h
    simp only [Prod.mk.injEq] at h
    have h1 := Nat.mod_add_div u1 (3 ^ s)
    have h2 := Nat.mod_add_div u2 (3 ^ s)
    rw [← h1, ← h2, h.1, h.2]
  · rintro ⟨v, t⟩ hvt
    rw [Finset.mem_product, mem_U3_iff_b28, Finset.mem_range] at hvt
    refine ⟨v + t * 3 ^ s, ?_, ?_⟩
    · rw [mem_U3_iff_b28]
      refine ⟨?_, ?_⟩
      · rw [hpow]
        have hlt1 : v < 3 ^ s := hvt.1.1
        have hlt2 : t + 1 ≤ 3 ^ (j - s) := hvt.2
        calc v + t * 3 ^ s < 3 ^ s + t * 3 ^ s := Nat.add_lt_add_right hlt1 _
          _ = (t + 1) * 3 ^ s := by ring
          _ ≤ 3 ^ (j - s) * 3 ^ s := Nat.mul_le_mul_right _ hlt2
          _ = 3 ^ s * 3 ^ (j - s) := mul_comm _ _
      · rcases h3s with ⟨q, hq⟩
        rw [hq, show v + t * (3 * q) = v + 3 * (t * q) by ring, Nat.add_mul_mod_self_left]
        exact hvt.1.2
    · simp only [Prod.mk.injEq]
      refine ⟨by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hvt.1.1], ?_⟩
      rw [Nat.add_mul_div_right _ _ (pow_three_pos_b28 s), Nat.div_eq_of_lt hvt.1.1, zero_add]
  · intro u _
    dsimp only
    have h := Nat.mod_add_div u (3 ^ s)
    rw [show u / 3 ^ s * 3 ^ s = 3 ^ s * (u / 3 ^ s) by ring, h]

/-- Exact orthogonality of distinct modulated coarse waves `waveMod j s q1 F1` and `waveMod j s q2 F2`
whenever `1 ≤ s < j` and `2 ^ max(q1, q2) < 3 ^ (j - s)`! -/
private lemma waveMod_orthogonal_b28 {j s q1 q2 : ℕ} (hs : 1 ≤ s) (hsj : s < j)
    (hne : q1 ≠ q2) (hbd1 : 2 ^ q1 < 3 ^ (j - s)) (hbd2 : 2 ^ q2 < 3 ^ (j - s))
    (F1 F2 : ℕ → ℂ) :
    ∑ u ∈ U3 j, star (waveMod j s q1 F1 u) * waveMod j s q2 F2 u = 0 := by
  -- Reduce to q1 < q2 by taking star if q2 < q1
  wlog hlt : q1 < q2 generalizing q1 q2 F1 F2
  · have hlt' : q2 < q1 := by omega
    have hsym := this hne.symm hbd2 hbd1 F2 F1 hlt'
    have hconj := congrArg star hsym
    rw [star_sum, star_zero] at hconj
    rw [← hconj]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp [mul_comm]
  have hd_pos : 0 < 2 ^ q2 - 2 ^ q1 := by
    have : 2 ^ q1 < 2 ^ q2 := Nat.pow_lt_pow_right (by omega) hlt; omega
  have hd_lt : 2 ^ q2 - 2 ^ q1 < 3 ^ (j - s) := lt_of_le_of_lt (Nat.sub_le _ _) hbd2
  have hpow : 3 ^ j = 3 ^ s * 3 ^ (j - s) := by rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hsj)]
  rw [sum_U3_coarse_b28 hs (le_of_lt hsj)]
  refine Finset.sum_eq_zero fun v hv => ?_
  have hvlt : v < 3 ^ s := (mem_U3_iff_b28.1 hv).1
  have hterm : ∀ t ∈ Finset.range (3 ^ (j - s)),
      star (waveMod j s q1 F1 (v + t * 3 ^ s)) * waveMod j s q2 F2 (v + t * 3 ^ s) =
      (star (F1 v) * F2 v * expMode j (2 ^ q2 - 2 ^ q1) v) *
        Complex.exp (Complex.I *
          ((2 * Real.pi * ((2 ^ q2 - 2 ^ q1 : ℕ) : ℝ) * (t : ℝ) / ((3 ^ (j - s) : ℕ) : ℝ) : ℝ) : ℂ)) := by
    intro t _
    unfold waveMod
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hvlt]
    have hstar : star (expMode j (2 ^ q1) (v + t * 3 ^ s) * F1 v) =
        star (expMode j (2 ^ q1) (v + t * 3 ^ s)) * star (F1 v) := by
      rw [star_mul, mul_comm]
    have hexp_star : star (expMode j (2 ^ q1) (v + t * 3 ^ s)) =
        Complex.exp (-(Complex.I *
          ((2 * Real.pi * ((2 ^ q1 : ℕ) : ℝ) * ((v + t * 3 ^ s : ℕ) : ℝ) / ((3 ^ j : ℕ) : ℝ) : ℝ) : ℂ))) := by
      unfold expMode
      rw [Complex.star_def, ← Complex.exp_conj]
      congr 1
      simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
      ring
    rw [hstar, hexp_star]
    have hprod_exp :
        Complex.exp (-(Complex.I *
          ((2 * Real.pi * ((2 ^ q1 : ℕ) : ℝ) * ((v + t * 3 ^ s : ℕ) : ℝ) / ((3 ^ j : ℕ) : ℝ) : ℝ) : ℂ))) *
        expMode j (2 ^ q2) (v + t * 3 ^ s) =
        expMode j (2 ^ q2 - 2 ^ q1) v *
          Complex.exp (Complex.I *
            ((2 * Real.pi * ((2 ^ q2 - 2 ^ q1 : ℕ) : ℝ) * (t : ℝ) / ((3 ^ (j - s) : ℕ) : ℝ) : ℝ) : ℂ)) := by
      unfold expMode
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      have hsub_cast : ((2 ^ q2 - 2 ^ q1 : ℕ) : ℝ) = ((2 ^ q2 : ℕ) : ℝ) - ((2 ^ q1 : ℕ) : ℝ) :=
        Nat.cast_sub (le_of_lt (Nat.pow_lt_pow_right (by omega) hlt))
      have hpowR : (3 : ℂ) ^ j = (3 : ℂ) ^ s * (3 : ℂ) ^ (j - s) := by
        exact_mod_cast hpow
      have hne1 : (3 : ℂ) ^ s ≠ 0 := pow_ne_zero _ (by norm_num)
      have hne2 : (3 : ℂ) ^ (j - s) ≠ 0 := pow_ne_zero _ (by norm_num)
      rw [hsub_cast]
      push_cast
      rw [hpowR]
      field_simp [hne1, hne2]
      ring
    rw [show Complex.exp (-(Complex.I *
          ((2 * Real.pi * ((2 ^ q1 : ℕ) : ℝ) * ((v + t * 3 ^ s : ℕ) : ℝ) / ((3 ^ j : ℕ) : ℝ) : ℝ) : ℂ))) *
        star (F1 v) * (expMode j (2 ^ q2) (v + t * 3 ^ s) * F2 v) =
      (star (F1 v) * F2 v) *
        (Complex.exp (-(Complex.I *
          ((2 * Real.pi * ((2 ^ q1 : ℕ) : ℝ) * ((v + t * 3 ^ s : ℕ) : ℝ) / ((3 ^ j : ℕ) : ℝ) : ℝ) : ℂ))) *
          expMode j (2 ^ q2) (v + t * 3 ^ s)) by ring, hprod_exp]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_roots_of_unity_zero_b28 hd_pos hd_lt, mul_zero]

/-- Exact Parseval identity for a finite sum of modulated coarse waves `∑_{q < B} waveMod j s q (F q)`
whenever `1 ≤ s < j` and `2 ^ B ≤ 3 ^ (j - s)`! -/
private lemma waveMod_parseval_b28 {j s B : ℕ} (hs : 1 ≤ s) (hsj : s < j)
    (hB : 2 ^ B ≤ 3 ^ (j - s)) (F : ℕ → ℕ → ℂ) :
    l2SqC j (fun u => ∑ q ∈ Finset.range B, waveMod j s q (F q) u) =
      ∑ q ∈ Finset.range B, l2SqC s (F q) := by
  have hdiag : ∀ q : ℕ, l2SqC j (waveMod j s q (F q)) = l2SqC s (F q) := by
    intro q
    unfold l2SqC waveMod
    have hnorm : ∀ u ∈ U3 j, ‖expMode j (2 ^ q) u * F q (u % 3 ^ s)‖ ^ 2 = ‖F q (u % 3 ^ s)‖ ^ 2 := by
      intro u _; rw [norm_mul, norm_expMode_b28, one_mul]
    rw [Finset.sum_congr rfl hnorm, sum_U3_coarse_b28 hs (le_of_lt hsj)]
    have hfib : ∀ v ∈ U3 s,
        ∑ t ∈ Finset.range (3 ^ (j - s)), ‖F q ((v + t * 3 ^ s) % 3 ^ s)‖ ^ 2 =
          ((3 ^ (j - s) : ℕ) : ℝ) * ‖F q v‖ ^ 2 := by
      intro v hv
      have hvlt : v < 3 ^ s := (mem_U3_iff_b28.1 hv).1
      have hconst : ∀ t ∈ Finset.range (3 ^ (j - s)),
          ‖F q ((v + t * 3 ^ s) % 3 ^ s)‖ ^ 2 = ‖F q v‖ ^ 2 := by
        intro t _; rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hvlt]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [Finset.sum_congr rfl hfib, ← Finset.mul_sum]
    have hcard : ((U3 j).card : ℝ) = ((3 ^ (j - s) : ℕ) : ℝ) * ((U3 s).card : ℝ) := by
      rw [card_U3_b28 (by omega), card_U3_b28 hs]
      have hpow : 3 ^ (j - 1) = 3 ^ (j - s) * 3 ^ (s - 1) := by
        rw [← pow_add]; congr 1; omega
      rw [hpow]; push_cast; ring
    rw [hcard]
    have hne : ((3 ^ (j - s) : ℕ) : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt (pow_three_pos_b28 _)
    have hne2 : ((U3 s).card : ℝ) ≠ 0 := ne_of_gt (card_U3_pos_real_b28 hs)
    field_simp [hne, hne2]
  -- Expand ‖∑ q, a_q‖^2 as real part of ∑ q1, ∑ q2, star(a_q1) * a_q2 in ℂ
  have hsum_C :
      ((∑ u ∈ U3 j, ‖∑ q ∈ Finset.range B, waveMod j s q (F q) u‖ ^ 2 : ℝ) : ℂ) =
      ((∑ q ∈ Finset.range B, ∑ u ∈ U3 j, ‖waveMod j s q (F q) u‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    have hpt : ∀ u ∈ U3 j,
        ((‖∑ q ∈ Finset.range B, waveMod j s q (F q) u‖ : ℝ) : ℂ) ^ 2 =
        ∑ q1 ∈ Finset.range B, ∑ q2 ∈ Finset.range B,
          star (waveMod j s q1 (F q1) u) * waveMod j s q2 (F q2) u := by
      intro u _
      have h1 : ((‖∑ q ∈ Finset.range B, waveMod j s q (F q) u‖ : ℝ) : ℂ) ^ 2 =
          star (∑ q ∈ Finset.range B, waveMod j s q (F q) u) *
            ∑ q ∈ Finset.range B, waveMod j s q (F q) u := by
        rw [Complex.star_def, Complex.conj_mul']
      rw [h1, star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun q1 _ => Finset.mul_sum _ _ _
    rw [Finset.sum_congr rfl hpt, Finset.sum_comm]
    refine Finset.sum_congr rfl fun q1 hq1 => ?_
    rw [Finset.sum_comm]
    have hq1_lt : 2 ^ q1 < 3 ^ (j - s) :=
      lt_of_lt_of_le (Nat.pow_lt_pow_right (by omega) (Finset.mem_range.1 hq1)) hB
    have hinner : ∀ q2 ∈ Finset.range B,
        (∑ u ∈ U3 j, star (waveMod j s q1 (F q1) u) * waveMod j s q2 (F q2) u) =
        if q2 = q1 then ∑ u ∈ U3 j, ((‖waveMod j s q1 (F q1) u‖ : ℝ) : ℂ) ^ 2 else 0 := by
      intro q2 hq2
      split_ifs with heq
      · subst heq
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Complex.star_def, Complex.conj_mul']
      · have hq2_lt : 2 ^ q2 < 3 ^ (j - s) :=
          lt_of_lt_of_le (Nat.pow_lt_pow_right (by omega) (Finset.mem_range.1 hq2)) hB
        exact waveMod_orthogonal_b28 hs hsj (Ne.symm heq) hq1_lt hq2_lt (F q1) (F q2)
    rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq' (Finset.range B) q1]
    simp [hq1]
  have hsum_R := Complex.ofReal_injective hsum_C
  calc l2SqC j (fun u => ∑ q ∈ Finset.range B, waveMod j s q (F q) u)
      = (1 / ((U3 j).card : ℝ)) * ∑ q ∈ Finset.range B, ∑ u ∈ U3 j, ‖waveMod j s q (F q) u‖ ^ 2 := by
        unfold l2SqC; rw [hsum_R]
    _ = ∑ q ∈ Finset.range B, l2SqC j (waveMod j s q (F q)) := by
        rw [Finset.mul_sum]; rfl
    _ = ∑ q ∈ Finset.range B, l2SqC s (F q) := Finset.sum_congr rfl fun q _ => hdiag q

/-- Exact `1`-step commutation error between `truncOpC j N γ` on a sum of modulated coarse waves
and `convShift s N γ`! -/
private lemma truncOpC_waveMod_comm_err_b28 {j s B N : ℕ} (hs : 1 ≤ s) (hsj : s < j)
    (γ : ℝ) (F : ℕ → ℕ → ℂ) (hzero : ∀ q ≥ B, ∀ v, F q v = 0) :
    l2NormC j (fun u =>
      truncOpC j N γ (fun w => ∑ m ∈ Finset.range B, waveMod (j - 1) s m (F m) w) u -
      ∑ q ∈ Finset.range (B + N), waveMod j (s + 1) q (convShift s N γ F q) u) ≤
    (6 * Real.pi * ((2 ^ B : ℕ) : ℝ) / ((3 ^ j : ℕ) : ℝ)) *
      ∑ m ∈ Finset.range B, l2NormC s (F m) := by
  set r : ℝ := (2 : ℝ) ^ (-γ) / h3 γ
  set c0 : ℝ := ((3 : ℝ) / 2) ^ γ / h3 γ
  have h3j_pos : (0 : ℝ) < ((3 ^ j : ℕ) : ℝ) := by exact_mod_cast pow_three_pos_b28 j
  -- Exact algebraic identity: for a single mode m, truncOpC j N γ (waveMod (j-1) s m G)
  -- equals exp(-2π i 2^m / 3^j) * ∑_{n < N} c0 * r^n * waveMod j (s+1) (m+n+1) (R2^n S1 G)!
  let singleStep : ℕ → (ℕ → ℂ) → ℕ → ℂ := fun n G u =>
    let w := (2 ^ n * u) % 3 ^ (s + 1)
    if w % 9 = 2 ∨ w % 9 = 8 then G (oddBase3 (s + 1) w) else 0
  have hmod_agree : ∀ (n u : ℕ) (G : ℕ → ℂ),
      (let w := (2 ^ n * u) % 3 ^ j
       if w % 9 = 2 ∨ w % 9 = 8 then G (oddBase3 j w % 3 ^ s) else 0) =
      singleStep n G (u % 3 ^ (s + 1)) := by
    intro n u G
    dsimp only [singleStep]
    have hdvd_s1 : 3 ^ (s + 1) ∣ 3 ^ j := pow_dvd_pow 3 (by omega)
    have h9_s1 : 9 ∣ 3 ^ (s + 1) := nine_dvd_pow_three_b28 (by omega)
    have h9_j : 9 ∣ 3 ^ j := nine_dvd_pow_three_b28 (by omega)
    have hw_mod : ((2 ^ n * u) % 3 ^ j) % 3 ^ (s + 1) = (2 ^ n * (u % 3 ^ (s + 1))) % 3 ^ (s + 1) := by
      rw [Nat.mod_mod_of_dvd _ hdvd_s1, Nat.mul_mod]
      conv_rhs => rw [Nat.mul_mod, Nat.mod_mod]
    have hw_mod9 : ((2 ^ n * u) % 3 ^ j) % 9 = ((2 ^ n * (u % 3 ^ (s + 1))) % 3 ^ (s + 1)) % 9 := by
      rw [← hw_mod, Nat.mod_mod_of_dvd _ h9_s1]
    rw [hw_mod9]
    split_ifs with hact
    · congr 1
      -- Show oddBase3 j ((2^n * u) % 3^j) % 3^s = oddBase3 (s + 1) ((2^n * (u % 3^(s+1))) % 3^(s+1))
      set W := (2 ^ n * u) % 3 ^ j
      have hW_mod : W % 3 ^ (s + 1) = (2 ^ n * (u % 3 ^ (s + 1))) % 3 ^ (s + 1) := hw_mod
      rw [← hW_mod]
      unfold oddBase3
      rw [show s + 1 - 1 = s by omega]
      have hdvd_s : 3 ^ s ∣ 3 ^ (j - 1) := pow_dvd_pow 3 (by omega)
      rw [Nat.mod_mod_of_dvd _ hdvd_s]
      have hW9 : W % 9 = 2 ∨ W % 9 = 8 := by rwa [← hw_mod9] at hact
      have hWs9 : (W % 3 ^ (s + 1)) % 9 = W % 9 := Nat.mod_mod_of_dvd W h9_s1
      have h1 : 1 ≤ 2 * W := by omega
      have h2 : 1 ≤ 2 * (W % 3 ^ (s + 1)) := by omega
      have h3s1 : 3 ^ (s + 1) = 3 * 3 ^ s := by rw [pow_succ']
      have hq := Nat.mod_add_div W (3 ^ (s + 1))
      have hdiff : 2 * W - 1 = (2 * (W % 3 ^ (s + 1)) - 1) + 3 * (2 * 3 ^ s * (W / 3 ^ (s + 1))) := by
        have : 2 * (3 ^ (s + 1) * (W / 3 ^ (s + 1))) = 3 * (2 * 3 ^ s * (W / 3 ^ (s + 1))) := by
          rw [h3s1]; ring
        omega
      have hdiv : (2 * W - 1) / 3 = (2 * (W % 3 ^ (s + 1)) - 1) / 3 + 2 * 3 ^ s * (W / 3 ^ (s + 1)) := by
        rw [hdiff, Nat.add_mul_div_left _ _ (by omega : 0 < 3)]
      rw [hdiv, show 2 * 3 ^ s * (W / 3 ^ (s + 1)) = (2 * (W / 3 ^ (s + 1))) * 3 ^ s by ring,
        Nat.add_mul_mod_self_right]
    · rfl
  let stripMode : ℕ → ℕ → ℂ := fun m u =>
    (c0 : ℂ) * ∑ n ∈ Finset.range N, ((r ^ n : ℝ) : ℂ) *
      waveMod j (s + 1) (m + n + 1) (singleStep n (F m)) u
  have hsingle_eq : ∀ m u : ℕ,
      truncOpC j N γ (waveMod (j - 1) s m (F m)) u =
        Complex.exp (Complex.I * ((-(2 * Real.pi * ((2 ^ m : ℕ) : ℝ) / ((3 ^ j : ℕ) : ℝ)) : ℝ) : ℂ)) *
          stripMode m u := by
    intro m u
    unfold truncOpC
    dsimp only [stripMode]
    change (c0 : ℂ) * ∑ n ∈ Finset.range N, ((r ^ n : ℝ) : ℂ) *
        (let w := (2 ^ n * u) % 3 ^ j
         if w % 9 = 2 ∨ w % 9 = 8 then waveMod (j - 1) s m (F m) (oddBase3 j w) else 0) =
      Complex.exp (Complex.I * ((-(2 * Real.pi * ((2 ^ m : ℕ) : ℝ) / ((3 ^ j : ℕ) : ℝ)) : ℝ) : ℂ)) *
        ((c0 : ℂ) * ∑ n ∈ Finset.range N, ((r ^ n : ℝ) : ℂ) *
          waveMod j (s + 1) (m + n + 1) (singleStep n (F m)) u)
    conv_rhs =>
      rw [show ∀ (a b S : ℂ), a * (b * S) = b * (a * S) by intros; ring, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun n _ => ?_
    have hagree := hmod_agree n u (F m)
    by_cases hact : ((2 ^ n * u) % 3 ^ j) % 9 = 2 ∨ ((2 ^ n * u) % 3 ^ j) % 9 = 8
    · have hwA : (2 ^ n * u) % 3 ^ j ∈ Act3 j :=
        mem_Act3_iff_b28.2 ⟨Nat.mod_lt _ (pow_three_pos_b28 j), hact⟩
      simp only [hact, ↓reduceIte] at hagree ⊢
      unfold waveMod
      rw [← hagree, expMode_oddBase3_b28 (by omega) hwA, expMode_mul_b28]
      have hpow2 : 2 * 2 ^ m * 2 ^ n = 2 ^ (m + n + 1) := by
        rw [show m + n + 1 = (m + 1) + n by omega, pow_add, pow_succ']
      rw [hpow2]; ring
    · simp only [hact, ↓reduceIte] at hagree ⊢
      unfold waveMod
      rw [← hagree]; ring
  -- Reindex ∑_{m < B} stripMode m u = ∑_{q < B + N} waveMod j (s+1) q (convShift s N γ F q) u!
  have hreindex : ∀ u : ℕ,
      ∑ m ∈ Finset.range B, stripMode m u =
      ∑ q ∈ Finset.range (B + N), waveMod j (s + 1) q (convShift s N γ F q) u := by
    intro u
    dsimp only [stripMode]
    rw [← Finset.mul_sum]
    have hrhs_eq :
        ∑ q ∈ Finset.range (B + N), waveMod j (s + 1) q (convShift s N γ F q) u =
        (c0 : ℂ) * ∑ q ∈ Finset.range (B + N), ∑ n ∈ Finset.range N,
          if n + 1 ≤ q then
            ((r ^ n : ℝ) : ℂ) * waveMod j (s + 1) q (singleStep n (F (q - n - 1))) u
          else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      unfold waveMod convShift
      dsimp only [singleStep]
      change expMode j (2 ^ q) u * ((c0 : ℂ) * ∑ n ∈ Finset.range N,
          if n + 1 ≤ q then
            ((r ^ n : ℝ) : ℂ) *
              (let w := (2 ^ n * (u % 3 ^ (s + 1))) % 3 ^ (s + 1)
               if w % 9 = 2 ∨ w % 9 = 8 then F (q - n - 1) (oddBase3 (s + 1) w) else 0)
          else 0) = _
      rw [show ∀ (a b S : ℂ), a * (b * S) = b * (a * S) by intros; ring, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun n _ => ?_
      dsimp only
      split_ifs <;> ring
    rw [hrhs_eq]
    congr 1
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn_lt : n < N := Finset.mem_range.1 hn
    -- Match m ∈ range B (q = m + n + 1) against q ∈ range (B + N) with n + 1 ≤ q (zero for q - n - 1 ≥ B)!
    have hsplit_q :
        ∑ q ∈ Finset.range (B + N),
          (if n + 1 ≤ q then ((r ^ n : ℝ) : ℂ) * waveMod j (s + 1) q (singleStep n (F (q - n - 1))) u else 0) =
        ∑ q ∈ Finset.Ico (n + 1) (B + n + 1),
          ((r ^ n : ℝ) : ℂ) * waveMod j (s + 1) q (singleStep n (F (q - n - 1))) u := by
      have hico_eq :
          ∑ q ∈ Finset.Ico (n + 1) (B + n + 1),
            ((r ^ n : ℝ) : ℂ) * waveMod j (s + 1) q (singleStep n (F (q - n - 1))) u =
          ∑ q ∈ Finset.Ico (n + 1) (B + n + 1),
            (if n + 1 ≤ q then ((r ^ n : ℝ) : ℂ) * waveMod j (s + 1) q (singleStep n (F (q - n - 1))) u else 0) :=
        Finset.sum_congr rfl fun q hq => by simp [(Finset.mem_Ico.1 hq).1]
      rw [hico_eq]
      symm
      refine Finset.sum_subset (fun q hq => by rw [Finset.mem_Ico] at hq; rw [Finset.mem_range]; omega) ?_
      intro q hq hnot
      rw [Finset.mem_range] at hq; rw [Finset.mem_Ico] at hnot
      split_ifs with hle
      · have hgeB : B ≤ q - n - 1 := by omega
        unfold waveMod
        dsimp only [singleStep]
        have hz : (if ((2 ^ n * (u % 3 ^ (s + 1))) % 3 ^ (s + 1)) % 9 = 2 ∨
            ((2 ^ n * (u % 3 ^ (s + 1))) % 3 ^ (s + 1)) % 9 = 8 then
            F (q - n - 1) (oddBase3 (s + 1) ((2 ^ n * (u % 3 ^ (s + 1))) % 3 ^ (s + 1))) else 0) = 0 := by
          split_ifs
          · exact hzero _ hgeB _
          · rfl
        rw [hz]; ring
      · rfl
    rw [hsplit_q]
    refine Finset.sum_bij (fun m _ => m + n + 1) ?_ ?_ ?_ ?_
    · intro m hm; rw [Finset.mem_range] at hm; rw [Finset.mem_Ico]; omega
    · intro m1 _ m2 _ h; omega
    · intro q hq; rw [Finset.mem_Ico] at hq
      exact ⟨q - n - 1, Finset.mem_range.2 (by omega), by omega⟩
    · intro m _
      have hsub : m + n + 1 - n - 1 = m := by omega
      rw [hsub]
  -- Now linearity of truncOpC turns the LHS into ∑_{m < B} (exp(-2π i 2^m / 3^j) - 1) * stripMode m!
  have hlin_sum : ∀ u : ℕ,
      truncOpC j N γ (fun w => ∑ m ∈ Finset.range B, waveMod (j - 1) s m (F m) w) u -
      ∑ q ∈ Finset.range (B + N), waveMod j (s + 1) q (convShift s N γ F q) u =
      ∑ m ∈ Finset.range B,
        (Complex.exp (Complex.I * ((-(2 * Real.pi * ((2 ^ m : ℕ) : ℝ) / ((3 ^ j : ℕ) : ℝ)) : ℝ) : ℂ)) - 1) *
          stripMode m u := by
    intro u
    rw [← hreindex u]
    have htr_lin :
        truncOpC j N γ (fun w => ∑ m ∈ Finset.range B, waveMod (j - 1) s m (F m) w) u =
        ∑ m ∈ Finset.range B, truncOpC j N γ (waveMod (j - 1) s m (F m)) u := by
      unfold truncOpC
      dsimp only
      rw [← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [← Finset.mul_sum]
      congr 1
      split_ifs
      · rfl
      · simp
    rw [htr_lin, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hsingle_eq m u]; ring
  rw [show (fun u => truncOpC j N γ (fun w => ∑ m ∈ Finset.range B, waveMod (j - 1) s m (F m) w) u -
      ∑ q ∈ Finset.range (B + N), waveMod j (s + 1) q (convShift s N γ F q) u) =
    (fun u => ∑ m ∈ Finset.range B,
      (Complex.exp (Complex.I * ((-(2 * Real.pi * ((2 ^ m : ℕ) : ℝ) / ((3 ^ j : ℕ) : ℝ)) : ℝ) : ℂ)) - 1) *
        stripMode m u) from funext hlin_sum]
  refine le_trans (l2NormC_sum_le_b28 (by omega) _) ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun m hm => ?_
  rw [l2NormC_smul_b28]
  -- Bound ‖exp(-2π i 2^m / 3^j) - 1‖ ≤ 2π * 2^B / 3^j and ‖stripMode m‖_2 ≤ 3 * ‖F m‖_2!
  have hph : ‖Complex.exp (Complex.I * ((-(2 * Real.pi * ((2 ^ m : ℕ) : ℝ) / ((3 ^ j : ℕ) : ℝ)) : ℝ) : ℂ)) - 1‖ ≤
      2 * Real.pi * ((2 ^ B : ℕ) : ℝ) / ((3 ^ j : ℕ) : ℝ) := by
    have h1 := Real.norm_exp_I_mul_ofReal_sub_one_le
      (x := -(2 * Real.pi * ((2 ^ m : ℕ) : ℝ) / ((3 ^ j : ℕ) : ℝ)))
    rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)] at h1
    have h2m_le : ((2 ^ m : ℕ) : ℝ) ≤ ((2 ^ B : ℕ) : ℝ) := by
      exact_mod_cast Nat.pow_le_pow_right (by omega) (le_of_lt (Finset.mem_range.1 hm))
    exact le_trans h1 (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left h2m_le (by positivity)) (le_of_lt h3j_pos))
  have hstrip_norm : l2NormC j (stripMode m) ≤ 3 * l2NormC s (F m) := by
    -- ‖stripMode m‖_2 = ‖truncOpC j N γ (waveMod (j-1) s m (F m))‖_2 ≤ 3 * ‖waveMod (j-1) s m (F m)‖_2 = 3 * ‖F m‖_2!
    have heq_norm : l2NormC j (stripMode m) = l2NormC j (truncOpC j N γ (waveMod (j - 1) s m (F m))) := by
      have hfun : truncOpC j N γ (waveMod (j - 1) s m (F m)) =
          fun u => Complex.exp (Complex.I * ((-(2 * Real.pi * ((2 ^ m : ℕ) : ℝ) / ((3 ^ j : ℕ) : ℝ)) : ℝ) : ℂ)) *
            stripMode m u := funext (hsingle_eq m)
      conv_rhs => rw [hfun, l2NormC_smul_b28, Complex.norm_exp_I_mul_ofReal, one_mul]
    rw [heq_norm]
    have htr := l2NormC_truncOpC_le_b28 (j := j) (N := N) (by omega) γ (waveMod (j - 1) s m (F m))
    have hwm : l2NormC (j - 1) (waveMod (j - 1) s m (F m)) = l2NormC s (F m) := by
      unfold l2NormC l2SqC waveMod
      congr 1
      have hpt : ∀ u ∈ U3 (j - 1), ‖expMode (j - 1) (2 ^ m) u * F m (u % 3 ^ s)‖ ^ 2 = ‖F m (u % 3 ^ s)‖ ^ 2 := by
        intro u _; rw [norm_mul, norm_expMode_b28, one_mul]
      rw [Finset.sum_congr rfl hpt, sum_U3_coarse_b28 hs (by omega)]
      have hfib : ∀ v ∈ U3 s,
          ∑ t ∈ Finset.range (3 ^ (j - 1 - s)), ‖F m ((v + t * 3 ^ s) % 3 ^ s)‖ ^ 2 =
            ((3 ^ (j - 1 - s) : ℕ) : ℝ) * ‖F m v‖ ^ 2 := by
        intro v hv
        have hvlt : v < 3 ^ s := (mem_U3_iff_b28.1 hv).1
        have hc : ∀ t ∈ Finset.range (3 ^ (j - 1 - s)),
            ‖F m ((v + t * 3 ^ s) % 3 ^ s)‖ ^ 2 = ‖F m v‖ ^ 2 := by
          intro t _; rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hvlt]
        rw [Finset.sum_congr rfl hc, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [Finset.sum_congr rfl hfib, ← Finset.mul_sum]
      have hcard : ((U3 (j - 1)).card : ℝ) = ((3 ^ (j - 1 - s) : ℕ) : ℝ) * ((U3 s).card : ℝ) := by
        rw [card_U3_b28 (by omega), card_U3_b28 hs]
        have hpow : 3 ^ (j - 1 - 1) = 3 ^ (j - 1 - s) * 3 ^ (s - 1) := by
          rw [← pow_add]; congr 1; omega
        rw [hpow]; push_cast; ring
      rw [hcard]
      have hne1 : ((3 ^ (j - 1 - s) : ℕ) : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt (pow_three_pos_b28 _)
      have hne2 : ((U3 s).card : ℝ) ≠ 0 := ne_of_gt (card_U3_pos_real_b28 hs)
      field_simp [hne1, hne2]
    rwa [hwm] at htr
  calc ‖Complex.exp (Complex.I * ((-(2 * Real.pi * ((2 ^ m : ℕ) : ℝ) / ((3 ^ j : ℕ) : ℝ)) : ℝ) : ℂ)) - 1‖ *
        l2NormC j (stripMode m)
      ≤ (2 * Real.pi * ((2 ^ B : ℕ) : ℝ) / ((3 ^ j : ℕ) : ℝ)) * (3 * l2NormC s (F m)) :=
        mul_le_mul hph hstrip_norm (l2NormC_nonneg_b28 _ _) (by positivity)
    _ = (6 * Real.pi * ((2 ^ B : ℕ) : ℝ) / ((3 ^ j : ℕ) : ℝ)) * l2NormC s (F m) := by ring

/-- Exact `Z_∞^{(2)}(γ) ≠ 0` non-degeneracy for EVERY `γ : ℝ`: `0 < l2SqU3 2 (shellZ γ 2)`! -/
private lemma l2SqU3_shellZ_two_pos_b28 (γ : ℝ) : 0 < l2SqU3 2 (shellZ γ 2) := by
  -- If shellZ γ 2 = 0 on U3 2, then perronZ γ 2 u = perronZ γ 1 (u % 3) on all U3 2;
  -- checking u = 5 ∈ U3 2 gives h3 γ * v2 - 2^(-γ) * v1 = 0, contradicting h3 γ * v2 - 2^(-γ) * v1 = 2 (h3 - 2^(-γ)) > 0!
  unfold l2SqU3
  refine mul_pos (one_div_pos.2 (card_U3_pos_real_b28 (by omega))) ?_
  have hnn : ∀ u ∈ U3 2, 0 ≤ (shellZ γ 2 u) ^ 2 := fun _ _ => sq_nonneg _
  by_contra hle
  have hsum0 : ∑ u ∈ U3 2, (shellZ γ 2 u) ^ 2 = 0 :=
    le_antisymm (not_lt.1 hle) (Finset.sum_nonneg hnn)
  have hall0 : ∀ u ∈ U3 2, shellZ γ 2 u = 0 := by
    intro u hu
    have hsq0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hsum0 u hu
    exact sq_eq_zero_iff.1 hsq0
  have h5_mem : (5 : ℕ) ∈ U3 2 := by rw [mem_U3_iff_b28]; norm_num
  have h1_mem : (1 : ℕ) ∈ U3 2 := by rw [mem_U3_iff_b28]; norm_num
  have h5 := hall0 5 h5_mem
  have h1 := hall0 1 h1_mem
  unfold shellZ at h5 h1
  have h5_eq : perronZ γ 2 5 = perronZ γ 1 2 := by
    have : (5 : ℕ) % 3 ^ (2 - 1) = 2 := by norm_num
    rw [this] at h5; linarith
  have h1_eq : perronZ γ 2 1 = perronZ γ 1 1 := by
    have : (1 : ℕ) % 3 ^ (2 - 1) = 1 := by norm_num
    rw [this] at h1; linarith
  have htel5 := liftOpR_telescope_b28 (j := 2) (by omega) γ (perronZ γ 1) h5_mem
  change h3 γ * perronZ γ 2 5 - (2 : ℝ) ^ (-γ) * perronZ γ 2 (dbl3 2 5) = _ at htel5
  have hd5 : dbl3 2 5 = 1 := by decide
  rw [hd5, h5_eq, h1_eq] at htel5
  simp only [show ¬ ((5 : ℕ) % 9 = 2 ∨ (5 : ℕ) % 9 = 8) by omega, ↓reduceIte] at htel5
  unfold perronZ at htel5
  simp only [show (1 : ℕ) % 3 = 1 from rfl, show ¬ ((2 : ℕ) % 3 = 1) by omega, ↓reduceIte] at htel5
  have hsum_pos : 0 < (2 : ℝ) ^ (-γ) + h3 γ := by
    have := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-γ)
    have := h3_pos_b28 γ; linarith
  have hmul : h3 γ * (2 * h3 γ) - (2 : ℝ) ^ (-γ) * (2 * (2 : ℝ) ^ (-γ)) = 0 := by
    have hrew : h3 γ * (2 * h3 γ / ((2 : ℝ) ^ (-γ) + h3 γ)) -
        (2 : ℝ) ^ (-γ) * (2 * (2 : ℝ) ^ (-γ) / ((2 : ℝ) ^ (-γ) + h3 γ)) =
        (h3 γ * (2 * h3 γ) - (2 : ℝ) ^ (-γ) * (2 * (2 : ℝ) ^ (-γ))) / ((2 : ℝ) ^ (-γ) + h3 γ) := by ring
    rw [hrew, div_eq_zero_iff] at htel5
    exact htel5.resolve_right (ne_of_gt hsum_pos)
  have hgt := h3_gt_two_neg_pow_b28 γ
  have hw2_pos : 0 < (2 : ℝ) ^ (-γ) := Real.rpow_pos_of_pos (by norm_num) _
  nlinarith

private lemma oddBase3_mod_eq_b28 {j s W : ℕ} (hs : 1 ≤ s) (hsj : s + 1 ≤ j)
    (hact : W % 9 = 2 ∨ W % 9 = 8) :
    oddBase3 j W % 3 ^ s = oddBase3 (s + 1) (W % 3 ^ (s + 1)) := by
  unfold oddBase3
  rw [show s + 1 - 1 = s by omega, Nat.mod_mod_of_dvd _ (pow_dvd_pow 3 (by omega))]
  have h9 : 9 ∣ 3 ^ (s + 1) := nine_dvd_pow_three_b28 (by omega)
  have hWs9 : (W % 3 ^ (s + 1)) % 9 = W % 9 := Nat.mod_mod_of_dvd W h9
  have h1_le : 1 ≤ 2 * W := by omega
  have h2_le : 1 ≤ 2 * (W % 3 ^ (s + 1)) := by omega
  have h3s1 : 3 ^ (s + 1) = 3 * 3 ^ s := by rw [pow_succ']
  have hq := Nat.mod_add_div W (3 ^ (s + 1))
  have hdiff : 2 * W - 1 = (2 * (W % 3 ^ (s + 1)) - 1) + 3 * (2 * 3 ^ s * (W / 3 ^ (s + 1))) := by
    have : 2 * (3 ^ (s + 1) * (W / 3 ^ (s + 1))) = 3 * (2 * 3 ^ s * (W / 3 ^ (s + 1))) := by
      rw [h3s1]; ring
    omega
  have hdiv : (2 * W - 1) / 3 = (2 * (W % 3 ^ (s + 1)) - 1) / 3 + 2 * 3 ^ s * (W / 3 ^ (s + 1)) := by
    rw [hdiff, Nat.add_mul_div_left _ _ (by omega : 0 < 3)]
  rw [hdiv, show 2 * 3 ^ s * (W / 3 ^ (s + 1)) = (2 * (W / 3 ^ (s + 1))) * 3 ^ s by ring,
    Nat.add_mul_mod_self_right]

private lemma l2NormC_lift_eq_b28 {s m : ℕ} (hs : 1 ≤ s) (hsm : s ≤ m) (g : ℕ → ℂ) :
    l2NormC m (fun u => g (u % 3 ^ s)) = l2NormC s g := by
  unfold l2NormC l2SqC
  congr 1
  rw [sum_U3_coarse_b28 hs hsm]
  have hfib : ∀ v ∈ U3 s,
      ∑ t ∈ Finset.range (3 ^ (m - s)), ‖g ((v + t * 3 ^ s) % 3 ^ s)‖ ^ 2 =
        ((3 ^ (m - s) : ℕ) : ℝ) * ‖g v‖ ^ 2 := by
    intro v hv
    have hvlt := (mem_U3_iff_b28.1 hv).1
    have hc : ∀ t ∈ Finset.range (3 ^ (m - s)), ‖g ((v + t * 3 ^ s) % 3 ^ s)‖ ^ 2 = ‖g v‖ ^ 2 := by
      intro t _; rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hvlt]
    rw [Finset.sum_congr rfl hc, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [Finset.sum_congr rfl hfib, ← Finset.mul_sum]
  have hcard : ((U3 m).card : ℝ) = ((3 ^ (m - s) : ℕ) : ℝ) * ((U3 s).card : ℝ) := by
    rw [card_U3_b28 (by omega), card_U3_b28 hs]
    have hpow : 3 ^ (m - 1) = 3 ^ (m - s) * 3 ^ (s - 1) := by rw [← pow_add]; congr 1; omega
    rw [hpow]; push_cast; ring
  rw [hcard]
  have hne1 : ((3 ^ (m - s) : ℕ) : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt (pow_three_pos_b28 _)
  have hne2 : ((U3 s).card : ℝ) ≠ 0 := ne_of_gt (card_U3_pos_real_b28 hs)
  field_simp [hne1, hne2]

private lemma liftOpC_preserves_waveletShell_b28 {j : ℕ} (hj : 3 ≤ j) (γ : ℝ) (f : ℕ → ℂ)
    (hf : inWaveletShellC (j - 1) f) :
    inWaveletShellC j (liftOpC j γ f) := by
  intro v hv
  have hv' := mem_U3_iff_b28.1 hv
  have h3j : 3 ^ j = 3 * 3 ^ (j - 1) := pow_three_succ_pred_b28 (by omega)
  have h9 : 9 ∣ 3 ^ (j - 1) := nine_dvd_pow_three_b28 (by omega)
  unfold liftOpC
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hinner : ∀ n ∈ Finset.range (2 * 3 ^ (j - 1)),
      ∑ t ∈ Finset.range 3,
        ((((2 : ℝ) ^ (-γ) / h3 γ : ℝ) ^ n : ℝ) : ℂ) *
          (let w := (2 ^ n * (v + t * 3 ^ (j - 1))) % 3 ^ j
           if w % 9 = 2 ∨ w % 9 = 8 then f (oddBase3 j w) else 0) = 0 := by
    intro n _
    rw [← Finset.mul_sum]
    set v0 := (2 ^ n * v) % 3 ^ (j - 1)
    have hv0_mem : v0 ∈ U3 (j - 1) := by
      rw [mem_U3_iff_b28]
      refine ⟨Nat.mod_lt _ (pow_three_pos_b28 _), ?_⟩
      rw [Nat.mod_mod_of_dvd _ (three_dvd_pow_three_b28 (by omega))]
      exact mul_mod_three_ne_zero_b28 (two_pow_mod_three_ne_zero_b28 n) hv'.2
    have hperm :
        ∑ t ∈ Finset.range 3,
          (let w := (2 ^ n * (v + t * 3 ^ (j - 1))) % 3 ^ j
           if w % 9 = 2 ∨ w % 9 = 8 then f (oddBase3 j w) else 0) =
        ∑ s ∈ Finset.range 3,
          (let w := v0 + s * 3 ^ (j - 1)
           if w % 9 = 2 ∨ w % 9 = 8 then f (oddBase3 j w) else 0) := by
      have hval : ∀ t < 3,
          (2 ^ n * (v + t * 3 ^ (j - 1))) % 3 ^ j =
            v0 + ((2 ^ n * t + (2 ^ n * v) / 3 ^ (j - 1)) % 3) * 3 ^ (j - 1) := by
        intro t _
        set M := 3 ^ (j - 1)
        have hq := Nat.mod_add_div (2 ^ n * v) M
        have hrew : 2 ^ n * (v + t * M) = v0 + (2 ^ n * t + (2 ^ n * v) / M) * M := by
          dsimp only [v0]
          calc 2 ^ n * (v + t * M) = 2 ^ n * v + 2 ^ n * t * M := by ring
            _ = (2 ^ n * v % M + M * (2 ^ n * v / M)) + 2 ^ n * t * M := by rw [hq]
            _ = 2 ^ n * v % M + (2 ^ n * t + 2 ^ n * v / M) * M := by ring
        rw [hrew, h3j]
        set a := 2 ^ n * t + (2 ^ n * v) / M
        have ha := Nat.mod_add_div a 3
        have hrew2 : v0 + a * M = (v0 + (a % 3) * M) + (a / 3) * (3 * M) := by
          calc v0 + a * M = v0 + (a % 3 + 3 * (a / 3)) * M := by rw [ha]
            _ = (v0 + (a % 3) * M) + (a / 3) * (3 * M) := by ring
        rw [hrew2, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt]
        have hlt1 : v0 < M := Nat.mod_lt _ (pow_three_pos_b28 _)
        have hlt2 : a % 3 < 3 := Nat.mod_lt _ (by omega)
        nlinarith
      have h2n3 : 2 ^ n % 3 = 1 ∨ 2 ^ n % 3 = 2 := by
        have := two_pow_mod_three_ne_zero_b28 n; omega
      set off := (2 ^ n * v) / 3 ^ (j - 1)
      refine Finset.sum_bij (fun t _ => (2 ^ n * t + off) % 3) ?_ ?_ ?_ ?_
      · intro t _; exact Finset.mem_range.2 (Nat.mod_lt _ (by omega))
      · intro t1 ht1 t2 ht2 heq
        rw [Finset.mem_range] at ht1 ht2
        have hmul_eq : ((2 ^ n % 3) * t1 + off) % 3 = ((2 ^ n % 3) * t2 + off) % 3 := by
          simpa [Nat.add_mod, Nat.mul_mod] using heq
        rcases h2n3 with h1 | h2
        · rw [h1] at hmul_eq; omega
        · rw [h2] at hmul_eq; omega
      · intro s hs
        rw [Finset.mem_range] at hs
        rcases h2n3 with h1 | h2
        · refine ⟨(s + 3 - off % 3) % 3, Finset.mem_range.2 (Nat.mod_lt _ (by omega)), ?_⟩
          rw [Nat.add_mod, Nat.mul_mod, h1]; omega
        · refine ⟨(2 * (s + 3 - off % 3)) % 3, Finset.mem_range.2 (Nat.mod_lt _ (by omega)), ?_⟩
          rw [Nat.add_mod, Nat.mul_mod, h2]; omega
      · intro t ht; rw [hval t (Finset.mem_range.1 ht)]
    rw [hperm]
    by_cases hact : v0 % 9 = 2 ∨ v0 % 9 = 8
    · have hact_s : ∀ s ∈ Finset.range 3,
          (if (v0 + s * 3 ^ (j - 1)) % 9 = 2 ∨ (v0 + s * 3 ^ (j - 1)) % 9 = 8 then
            f (oddBase3 j (v0 + s * 3 ^ (j - 1))) else 0) = f (oddBase3 j (v0 + s * 3 ^ (j - 1))) := by
        intro s _
        rcases h9 with ⟨q, hq⟩
        have hm9 : (v0 + s * 3 ^ (j - 1)) % 9 = v0 % 9 := by
          rw [hq, show v0 + s * (9 * q) = v0 + (s * q) * 9 by ring, Nat.add_mul_mod_self_right]
        simp only [hm9, hact, ↓reduceIte]
      rw [Finset.sum_congr rfl hact_s]
      have hv0A : v0 ∈ Act3 (j - 1) := Finset.mem_filter.2 ⟨hv0_mem, hact⟩
      rw [sum_oddBase3_fiber_b28 hj f hv0A]
      have hob := oddBase3_mem_U3_b28 (by omega) hv0A
      have hzero_f := hf (oddBase3 (j - 1) v0) hob
      unfold oddLift3
      rw [hzero_f, mul_zero]
    · have hzero_s : ∀ s ∈ Finset.range 3,
          (if (v0 + s * 3 ^ (j - 1)) % 9 = 2 ∨ (v0 + s * 3 ^ (j - 1)) % 9 = 8 then
            f (oddBase3 j (v0 + s * 3 ^ (j - 1))) else 0) = 0 := by
        intro s _
        rcases h9 with ⟨q, hq⟩
        have hm9 : (v0 + s * 3 ^ (j - 1)) % 9 = v0 % 9 := by
          rw [hq, show v0 + s * (9 * q) = v0 + (s * q) * 9 by ring, Nat.add_mul_mod_self_right]
        simp only [hm9, hact, ↓reduceIte]
      rw [Finset.sum_congr rfl hzero_s, Finset.sum_const_zero, mul_zero]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const_zero, mul_zero]

private lemma liftOpCChain_preserves_waveletShell_b28 {j k : ℕ} (hj : 3 ≤ j) (hk : 1 ≤ k)
    (γ : ℝ) (f : ℕ → ℂ) (hf : inWaveletShellC (j - 1) f) :
    inWaveletShellC (j + k - 1) (liftOpCChain j k γ f) := by
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      simpa [liftOpCChain] using liftOpC_preserves_waveletShell_b28 hj γ f hf
    | succ r =>
      have hprev := ih (by omega)
      have hstep := liftOpC_preserves_waveletShell_b28 (j := j + (r + 1)) (by omega) γ
        (liftOpCChain j (r + 1) γ f)
        (by simpa [show j + (r + 1) - 1 = j + r by omega] using hprev)
      simpa [liftOpCChain, show j + (r + 1 + 1) - 1 = j + (r + 1) by omega] using hstep

private lemma liftOpCChain_unproj_perronZ_b28 (k : ℕ) (γ : ℝ) :
    ∀ u ∈ U3 (k + 1), liftOpCChain 2 k γ (fun v => (perronZ γ 1 v : ℂ)) u = (perronZ γ (k + 1) u : ℂ) := by
  induction k with
  | zero => intro _ _; rfl
  | succ m ih =>
    intro u hu
    change liftOpC (2 + m) γ (liftOpCChain 2 m γ (fun v => (perronZ γ 1 v : ℂ))) u =
      (perronZ γ (m + 2) u : ℂ)
    have hreal : (perronZ γ (m + 2) u : ℂ) =
        liftOpC (2 + m) γ (fun v => (perronZ γ (m + 1) v : ℂ)) u := by
      change (liftOpR (m + 2) γ (perronZ γ (m + 1)) u : ℂ) = _
      rw [show 2 + m = m + 2 by omega]
      unfold liftOpR liftOpC
      dsimp only
      push_cast
      congr 1
      refine Finset.sum_congr rfl fun n _ => ?_
      congr 1; split_ifs <;> simp
    rw [hreal]
    unfold liftOpC
    dsimp only
    congr 1
    refine Finset.sum_congr rfl fun n _ => ?_
    congr 1
    split_ifs with hact
    · have hwA : (2 ^ n * u) % 3 ^ (2 + m) ∈ Act3 (2 + m) :=
        mem_Act3_iff_b28.2 ⟨Nat.mod_lt _ (pow_three_pos_b28 _), hact⟩
      have hob := oddBase3_mem_U3_b28 (by omega) hwA
      rw [show 2 + m - 1 = m + 1 by omega] at hob
      exact ih _ hob
    · rfl

private lemma l2NormC_perronZ_excess_b28 {k : ℕ} (hk : 1 ≤ k) (γ : ℝ) :
    0 < l2NormC 1 (fun v => (perronZ γ 1 v : ℂ)) ∧
    1 < l2NormC 2 (fun v => (perronZ γ 2 v : ℂ)) / l2NormC 1 (fun v => (perronZ γ 1 v : ℂ)) ∧
    l2NormC 2 (fun v => (perronZ γ 2 v : ℂ)) ≤ l2NormC (k + 1) (fun v => (perronZ γ (k + 1) v : ℂ)) := by
  have hl2C_of_R : ∀ (m : ℕ) (g : ℕ → ℝ), l2SqC m (fun v => (g v : ℂ)) = l2SqU3 m g := by
    intro m g
    unfold l2SqC l2SqU3
    congr 1
    refine Finset.sum_congr rfl fun u _ => by rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have h1_pos : 0 < l2SqU3 1 (perronZ γ 1) := by
    unfold l2SqU3
    refine mul_pos (one_div_pos.2 (card_U3_pos_real_b28 (by omega))) ?_
    have hU1 : U3 1 = {1, 2} := by decide
    rw [hU1, Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)), Finset.sum_singleton]
    have hh3 := h3_pos_b28 γ
    have hw2 : 0 < (2 : ℝ) ^ (-γ) := Real.rpow_pos_of_pos (by norm_num) _
    unfold perronZ; simp only [show (1 : ℕ) % 3 = 1 from rfl, show ¬ ((2 : ℕ) % 3 = 1) by omega, ↓reduceIte]
    positivity
  have hsh2_pos : 0 < l2SqU3 2 (shellZ γ 2) := l2SqU3_shellZ_two_pos_b28 γ
  have hP2_eq : l2SqU3 2 (perronZ γ 2) = l2SqU3 1 (perronZ γ 1) + l2SqU3 2 (shellZ γ 2) := by
    have h := l2SqU3_perronZ_shells_b28 γ 2 (by omega)
    simpa using h
  have hPk1_ge : l2SqU3 2 (perronZ γ 2) ≤ l2SqU3 (k + 1) (perronZ γ (k + 1)) := by
    rw [hP2_eq, l2SqU3_perronZ_shells_b28 γ (k + 1) (by omega)]
    have hmem2 : (2 : ℕ) ∈ Finset.Icc 2 (k + 1) := Finset.mem_Icc.2 ⟨le_rfl, by omega⟩
    have hle := Finset.single_le_sum (f := fun j => l2SqU3 j (shellZ γ j))
      (fun j _ => mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)) hmem2
    linarith
  have hn1_pos : 0 < l2NormC 1 (fun v => (perronZ γ 1 v : ℂ)) := by
    unfold l2NormC; rw [hl2C_of_R]; exact Real.sqrt_pos.2 h1_pos
  refine ⟨hn1_pos, ?_, ?_⟩
  · rw [one_lt_div hn1_pos]
    unfold l2NormC
    rw [hl2C_of_R, hl2C_of_R, hP2_eq]
    exact Real.sqrt_lt_sqrt (le_of_lt h1_pos) (by linarith)
  · unfold l2NormC; rw [hl2C_of_R, hl2C_of_R]; exact Real.sqrt_le_sqrt hPk1_ge

private lemma wavepacket_inWaveletShell_b28 {j M : ℕ} (hj : 3 ≤ j) (F0 : ℕ → ℕ → ℂ) :
    inWaveletShellC (j - 1) (fun u => ∑ m ∈ Finset.range M, waveMod (j - 1) 1 m (F0 m) u) := by
  intro v hv
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun m _ => ?_
  have h3_dvd : 3 ∣ 3 ^ (j - 2) := three_dvd_pow_three_b28 (by omega)
  have hterm : ∀ t ∈ Finset.range 3,
      waveMod (j - 1) 1 m (F0 m) (v + t * 3 ^ (j - 2)) =
      (expMode (j - 1) (2 ^ m) v * F0 m (v % 3)) *
        Complex.exp (Complex.I * ((2 * Real.pi * ((2 ^ m % 3 : ℕ) : ℝ) * (t : ℝ) / (3 : ℝ) : ℝ) : ℂ)) := by
    intro t _
    unfold waveMod
    rcases h3_dvd with ⟨q, hq⟩
    have hmod3 : (v + t * 3 ^ (j - 2)) % 3 = v % 3 := by
      rw [hq, show v + t * (3 * q) = v + (t * q) * 3 by ring, Nat.add_mul_mod_self_right]
    rw [pow_one, hmod3]
    have hexp_split :
        expMode (j - 1) (2 ^ m) (v + t * 3 ^ (j - 2)) =
        expMode (j - 1) (2 ^ m) v *
          Complex.exp (Complex.I * ((2 * Real.pi * ((2 ^ m % 3 : ℕ) : ℝ) * (t : ℝ) / (3 : ℝ) : ℝ) : ℂ)) := by
      unfold expMode
      have h3j1 : 3 ^ (j - 1) = 3 * 3 ^ (j - 2) := pow_three_succ_pred_b28 (by omega)
      have h2q := Nat.mod_add_div (2 ^ m) 3
      have harg :
          Complex.I * ((2 * Real.pi * ((2 ^ m : ℕ) : ℝ) * ((v + t * 3 ^ (j - 2) : ℕ) : ℝ) /
            ((3 ^ (j - 1) : ℕ) : ℝ) : ℝ) : ℂ) =
          Complex.I * ((2 * Real.pi * ((2 ^ m : ℕ) : ℝ) * (v : ℝ) / ((3 ^ (j - 1) : ℕ) : ℝ) : ℝ) : ℂ) +
          Complex.I * ((2 * Real.pi * ((2 ^ m % 3 : ℕ) : ℝ) * (t : ℝ) / (3 : ℝ) : ℝ) : ℂ) +
          ((((2 ^ m / 3) * t : ℕ) : ℂ) * (2 * Real.pi * Complex.I)) := by
        have h3j1C : (3 : ℂ) ^ (j - 1) = 3 * (3 : ℂ) ^ (j - 2) := by exact_mod_cast h3j1
        have hne : (3 : ℂ) ^ (j - 2) ≠ 0 := pow_ne_zero _ (by norm_num)
        have h2mC : (2 : ℂ) ^ m = ((2 ^ m % 3 : ℕ) : ℂ) + 3 * ((2 ^ m / 3 : ℕ) : ℂ) := by
          exact_mod_cast h2q.symm
        push_cast
        rw [h3j1C]
        field_simp [hne]
        rw [h2mC]
        ring
      rw [harg, Complex.exp_add, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
    rw [hexp_split]; ring
  rw [show j - 1 - 1 = j - 2 by omega]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have h2m_mod3 : 0 < 2 ^ m % 3 ∧ 2 ^ m % 3 < 3 := by
    have hlt := Nat.mod_lt (2 ^ m) (by omega : 0 < 3)
    have hne := two_pow_mod_three_ne_zero_b28 m
    omega
  have hsum0 :
      ∑ t ∈ Finset.range 3,
        Complex.exp (Complex.I * ((2 * Real.pi * ((2 ^ m % 3 : ℕ) : ℝ) * (t : ℝ) / (3 : ℝ) : ℝ) : ℂ)) = 0 := by
    simpa only [Nat.cast_ofNat] using sum_roots_of_unity_zero_b28 h2m_mod3.1 h2m_mod3.2
  rw [hsum0, mul_zero]

private lemma convShiftIter_supp_b28 (M N : ℕ) (γ : ℝ) (Z1 : ℕ → ℂ) :
    let F0 : ℕ → ℕ → ℂ := fun m v => if m < M then Z1 v else 0
    ∀ s : ℕ, ∀ q ≥ M + s * N, ∀ v, convShiftIter s N γ F0 q v = 0 := by
  intro F0 s
  induction s with
  | zero =>
    intro q hq v; dsimp only [convShiftIter, F0]; simp [show ¬ q < M by omega]
  | succ t iht =>
    intro q hq v
    have htn : (t + 1) * N = t * N + N := by ring
    dsimp only [convShiftIter, convShift]
    have hz : ∀ n ∈ Finset.range N,
        (if n + 1 ≤ q then
          ((((2 : ℝ) ^ (-γ) / h3 γ : ℝ) ^ n : ℝ) : ℂ) *
            (let w := (2 ^ n * v) % 3 ^ (t + 1 + 1)
             if w % 9 = 2 ∨ w % 9 = 8 then convShiftIter t N γ F0 (q - n - 1) (oddBase3 (t + 1 + 1) w) else 0)
        else 0) = 0 := by
      intro n hn
      have hn_lt := Finset.mem_range.1 hn
      split_ifs with h1
      · dsimp only
        split_ifs
        · rw [iht (q - n - 1) (by omega), mul_zero]
        · simp
      · rfl
    rw [Finset.sum_congr rfl hz, Finset.sum_const_zero, mul_zero]

private lemma convShiftIter_norm_sum_b28 (M N : ℕ) (γ : ℝ) (Z1 : ℕ → ℂ) :
    let F0 : ℕ → ℕ → ℂ := fun m v => if m < M then Z1 v else 0
    ∀ s : ℕ, ∑ q ∈ Finset.range (M + s * N), l2NormC (s + 1) (convShiftIter s N γ F0 q) ≤
      (M : ℝ) * (3 : ℝ) ^ s * l2NormC 1 Z1 := by
  intro F0 s
  set r : ℝ := (2 : ℝ) ^ (-γ) / h3 γ
  have hr0 : 0 < r := r_ratio_pos_b28 γ
  have hr1 : r < 1 := r_ratio_lt_one_b28 γ
  induction s with
  | zero =>
    simp only [zero_mul, add_zero, pow_zero, mul_one, zero_add, convShiftIter]
    have hc : ∀ q ∈ Finset.range M, l2NormC 1 (F0 q) = l2NormC 1 Z1 := by
      intro q hq; dsimp only [F0]; simp [Finset.mem_range.1 hq]
    rw [Finset.sum_congr rfl hc, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  | succ t iht =>
    set c0 : ℝ := ((3 : ℝ) / 2) ^ γ / h3 γ
    have hc0_pos : 0 < c0 := div_pos (Real.rpow_pos_of_pos (by norm_num) _) (h3_pos_b28 γ)
    have h1mr : c0 / (1 - r) = 3 := by
      have hdef : h3 γ = (2 : ℝ) ^ (-γ) + ((3 : ℝ) / 2) ^ γ / 3 := by unfold h3 hGen; norm_num
      have hsub : 1 - r = ((3 : ℝ) / 2) ^ γ / (3 * h3 γ) := by
        dsimp only [r]; field_simp [ne_of_gt (h3_pos_b28 γ)]; linarith
      dsimp only [c0]; rw [hsub]
      field_simp [ne_of_gt (h3_pos_b28 γ), ne_of_gt (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3 / 2) γ)]
    have hq_bd : ∀ q ∈ Finset.range (M + (t + 1) * N),
        l2NormC (t + 2) (convShiftIter (t + 1) N γ F0 q) ≤
        c0 * ∑ n ∈ Finset.range N,
          if n + 1 ≤ q then r ^ n * l2NormC (t + 1) (convShiftIter t N γ F0 (q - n - 1)) else 0 := by
      intro q _
      change l2NormC (t + 2) (fun u => (c0 : ℂ) * ∑ n ∈ Finset.range N,
          if n + 1 ≤ q then
            ((r ^ n : ℝ) : ℂ) *
              (let w := (2 ^ n * u) % 3 ^ (t + 2)
               if w % 9 = 2 ∨ w % 9 = 8 then convShiftIter t N γ F0 (q - n - 1) (oddBase3 (t + 2) w) else 0)
          else 0) ≤ _
      rw [l2NormC_smul_b28, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hc0_pos)]
      refine mul_le_mul_of_nonneg_left (le_trans (l2NormC_sum_le_b28 (by omega) _) (Finset.sum_le_sum fun n _ => ?_))
        (le_of_lt hc0_pos)
      split_ifs
      · rw [l2NormC_smul_b28, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        have hd := l2NormC_dbl_pow_b28 (j := t + 2) (by omega) n
          (fun w => if w % 9 = 2 ∨ w % 9 = 8 then convShiftIter t N γ F0 (q - n - 1) (oddBase3 (t + 2) w) else 0)
        exact mul_le_mul_of_nonneg_left (le_trans (le_of_eq hd) (l2NormC_S1_le_b28 (j := t + 2) (by omega) _))
          (by positivity)
      · unfold l2NormC l2SqC; simp
    calc ∑ q ∈ Finset.range (M + (t + 1) * N), l2NormC (t + 2) (convShiftIter (t + 1) N γ F0 q)
        ≤ c0 * ∑ q ∈ Finset.range (M + (t + 1) * N), ∑ n ∈ Finset.range N,
            if n + 1 ≤ q then r ^ n * l2NormC (t + 1) (convShiftIter t N γ F0 (q - n - 1)) else 0 := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum hq_bd
      _ = c0 * ∑ n ∈ Finset.range N, r ^ n *
            ∑ q ∈ Finset.range (M + (t + 1) * N),
              if n + 1 ≤ q then l2NormC (t + 1) (convShiftIter t N γ F0 (q - n - 1)) else 0 := by
          congr 1; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun q _ => by split_ifs <;> ring
      _ ≤ c0 * ∑ n ∈ Finset.range N, r ^ n *
            ∑ m ∈ Finset.range (M + t * N), l2NormC (t + 1) (convShiftIter t N γ F0 m) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n hn =>
            mul_le_mul_of_nonneg_left ?_ (by positivity)) (le_of_lt hc0_pos)
          have hn_lt := Finset.mem_range.1 hn
          have htn : (t + 1) * N = t * N + N := by ring
          have hsplit_q :
              ∑ q ∈ Finset.range (M + (t + 1) * N),
                (if n + 1 ≤ q then l2NormC (t + 1) (convShiftIter t N γ F0 (q - n - 1)) else 0) =
              ∑ q ∈ Finset.Ico (n + 1) (M + t * N + n + 1),
                l2NormC (t + 1) (convShiftIter t N γ F0 (q - n - 1)) := by
            have hico_eq :
                ∑ q ∈ Finset.Ico (n + 1) (M + t * N + n + 1),
                  l2NormC (t + 1) (convShiftIter t N γ F0 (q - n - 1)) =
                ∑ q ∈ Finset.Ico (n + 1) (M + t * N + n + 1),
                  (if n + 1 ≤ q then l2NormC (t + 1) (convShiftIter t N γ F0 (q - n - 1)) else 0) :=
              Finset.sum_congr rfl fun q hq => by simp [(Finset.mem_Ico.1 hq).1]
            rw [hico_eq]
            symm
            refine Finset.sum_subset (fun q hq => by rw [Finset.mem_Ico] at hq; rw [Finset.mem_range]; omega) ?_
            intro q hq hnot
            rw [Finset.mem_range] at hq; rw [Finset.mem_Ico] at hnot
            split_ifs with hle
            · have hge : M + t * N ≤ q - n - 1 := by omega
              have hz : convShiftIter t N γ F0 (q - n - 1) = fun _ => 0 :=
                funext (convShiftIter_supp_b28 M N γ Z1 t _ hge)
              rw [hz]; unfold l2NormC l2SqC; simp
            · rfl
          rw [hsplit_q]
          refine le_of_eq (Finset.sum_bij (fun q _ => q - n - 1) ?_ ?_ ?_ ?_)
          · intro q hq; rw [Finset.mem_Ico] at hq; rw [Finset.mem_range]; omega
          · intro q1 hq1 q2 hq2 h; rw [Finset.mem_Ico] at hq1 hq2; omega
          · intro m hm; rw [Finset.mem_range] at hm
            exact ⟨m + n + 1, Finset.mem_Ico.2 (by omega), by omega⟩
          · intro _ _; rfl
      _ ≤ (c0 / (1 - r)) * ((M : ℝ) * (3 : ℝ) ^ t * l2NormC 1 Z1) := by
          rw [← Finset.sum_mul]
          have hgeom : ∑ n ∈ Finset.range N, r ^ n ≤ 1 / (1 - r) := by
            rw [geom_sum_eq (ne_of_lt hr1)]
            have hrew : (r ^ N - 1) / (r - 1) = (1 - r ^ N) / (1 - r) := by
              field_simp [show r - 1 ≠ 0 by linarith, show 1 - r ≠ 0 by linarith]; ring
            rw [hrew]
            exact div_le_div_of_nonneg_right (by linarith [pow_nonneg (le_of_lt hr0) N]) (by linarith)
          calc c0 * ((∑ n ∈ Finset.range N, r ^ n) *
                ∑ m ∈ Finset.range (M + t * N), l2NormC (t + 1) (convShiftIter t N γ F0 m))
              ≤ c0 * ((1 / (1 - r)) * ((M : ℝ) * (3 : ℝ) ^ t * l2NormC 1 Z1)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul hgeom iht (Finset.sum_nonneg fun _ _ => l2NormC_nonneg_b28 _ _) (by positivity))
                  (le_of_lt hc0_pos)
            _ = (c0 / (1 - r)) * ((M : ℝ) * (3 : ℝ) ^ t * l2NormC 1 Z1) := by ring
      _ = (M : ℝ) * (3 : ℝ) ^ (t + 1) * l2NormC 1 Z1 := by rw [h1mr, pow_succ]; ring

private lemma convShiftIter_bulk_b28 (M N : ℕ) (γ : ℝ) (Z1 : ℕ → ℂ) :
    let F0 : ℕ → ℕ → ℂ := fun m v => if m < M then Z1 v else 0
    ∀ s q : ℕ, s * N ≤ q → q < M → ∀ u : ℕ,
      convShiftIter s N γ F0 q u = truncOpCChain 2 s N γ Z1 u := by
  intro F0 s
  induction s with
  | zero =>
    intro q _ hqM u; dsimp only [convShiftIter, truncOpCChain, F0]; simp [hqM]
  | succ t iht =>
    intro q hqlo hqhi u
    have htn : (t + 1) * N = t * N + N := by ring
    dsimp only [convShiftIter, convShift, truncOpCChain, truncOpC]
    rw [show t + 1 + 1 = 2 + t by omega]
    congr 1
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn_lt := Finset.mem_range.1 hn
    have hle : n + 1 ≤ q := by omega
    simp only [hle, ↓reduceIte]
    congr 1
    split_ifs
    · exact iht (q - n - 1) (by omega) (by omega) _
    · rfl

private lemma wavepacket_phase_err_b28 {j k M N : ℕ} (hj : k + 4 ≤ j) (γ : ℝ) (Z1 : ℕ → ℂ) :
    let F0 : ℕ → ℕ → ℂ := fun m v => if m < M then Z1 v else 0
    let Ψ : ℕ → ℂ := fun u => ∑ m ∈ Finset.range M, waveMod (j - 1) 1 m (F0 m) u
    ∀ s : ℕ, s ≤ k →
      l2NormC (j + s - 1) (fun u =>
        truncOpCChain j s N γ Ψ u -
        ∑ q ∈ Finset.range (M + s * N), waveMod (j + s - 1) (s + 1) q (convShiftIter s N γ F0 q) u) ≤
      (s : ℝ) * (3 : ℝ) ^ (2 * s) * (6 * Real.pi * ((2 ^ (M + k * N) : ℕ) : ℝ) / ((3 ^ j : ℕ) : ℝ)) *
        (M : ℝ) * l2NormC 1 Z1 := by
  intro F0 Ψ s
  set Bmax := M + k * N
  induction s with
  | zero =>
    intro _
    simp only [add_zero, zero_mul, Nat.cast_zero, zero_mul, truncOpCChain, convShiftIter]
    have h0 : (fun u => Ψ u - ∑ q ∈ Finset.range M, waveMod (j - 1) 1 q (F0 q) u) = fun _ => 0 := by
      ext u; dsimp only [Ψ]; ring
    rw [h0]; unfold l2NormC l2SqC; simp
  | succ t iht =>
    intro htk
    have hsub1 : j + (t + 1) - 1 = j + t := by omega
    rw [hsub1]
    set W_t : ℕ → ℂ := fun u =>
      ∑ q ∈ Finset.range (M + t * N), waveMod (j + t - 1) (t + 1) q (convShiftIter t N γ F0 q) u
    set W_t1 : ℕ → ℂ := fun u =>
      ∑ q ∈ Finset.range (M + (t + 1) * N),
        waveMod (j + t) (t + 2) q (convShiftIter (t + 1) N γ F0 q) u
    have hsplit : ∀ u : ℕ,
        truncOpCChain j (t + 1) N γ Ψ u - W_t1 u =
          truncOpC (j + t) N γ (fun w => truncOpCChain j t N γ Ψ w - W_t w) u +
          (truncOpC (j + t) N γ W_t u - W_t1 u) := by
      intro u
      change truncOpC (j + t) N γ (truncOpCChain j t N γ Ψ) u - W_t1 u = _
      have hlin : truncOpC (j + t) N γ (truncOpCChain j t N γ Ψ) u - truncOpC (j + t) N γ W_t u =
          truncOpC (j + t) N γ (fun w => truncOpCChain j t N γ Ψ w - W_t w) u := by
        unfold truncOpC
        dsimp only
        rw [← mul_sub, ← Finset.sum_sub_distrib]
        congr 1; refine Finset.sum_congr rfl fun n _ => ?_
        rw [← mul_sub]; congr 1; split_ifs <;> ring
      rw [← hlin]; ring
    rw [show (fun u => truncOpCChain j (t + 1) N γ Ψ u - W_t1 u) =
        (fun u => truncOpC (j + t) N γ (fun w => truncOpCChain j t N γ Ψ w - W_t w) u +
          (truncOpC (j + t) N γ W_t u - W_t1 u)) from funext hsplit]
    have htri := l2NormC_add_le_b28 (j := j + t) (by omega)
      (truncOpC (j + t) N γ (fun w => truncOpCChain j t N γ Ψ w - W_t w))
      (fun u => truncOpC (j + t) N γ W_t u - W_t1 u)
    have h1 := le_trans (l2NormC_truncOpC_le_b28 (j := j + t) (N := N) (by omega) γ _)
      (mul_le_mul_of_nonneg_left (iht (by omega)) (by norm_num))
    have h2 := truncOpC_waveMod_comm_err_b28 (j := j + t) (s := t + 1) (B := M + t * N) (N := N)
      (by omega) (by omega) γ (convShiftIter t N γ F0) (convShiftIter_supp_b28 M N γ Z1 t)
    have haddB : M + t * N + N = M + (t + 1) * N := by ring
    rw [haddB] at h2
    have h2B_le' : ((2 ^ (M + t * N) : ℕ) : ℝ) ≤ ((2 ^ Bmax : ℕ) : ℝ) := by
      exact_mod_cast Nat.pow_le_pow_right (by omega) (show M + t * N ≤ Bmax by
        dsimp only [Bmax]; have : t * N ≤ k * N := Nat.mul_le_mul_right N (by omega); omega)
    have h3j_le' : ((3 ^ j : ℕ) : ℝ) ≤ ((3 ^ (j + t) : ℕ) : ℝ) := by
      exact_mod_cast Nat.pow_le_pow_right (by omega) (by omega)
    have hfrac_le :
        6 * Real.pi * ((2 ^ (M + t * N) : ℕ) : ℝ) / ((3 ^ (j + t) : ℕ) : ℝ) ≤
        6 * Real.pi * ((2 ^ Bmax : ℕ) : ℝ) / ((3 ^ j : ℕ) : ℝ) :=
      calc 6 * Real.pi * ((2 ^ (M + t * N) : ℕ) : ℝ) / ((3 ^ (j + t) : ℕ) : ℝ)
          ≤ 6 * Real.pi * ((2 ^ Bmax : ℕ) : ℝ) / ((3 ^ (j + t) : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h2B_le' (by positivity)) (by positivity)
        _ ≤ 6 * Real.pi * ((2 ^ Bmax : ℕ) : ℝ) / ((3 ^ j : ℕ) : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast pow_three_pos_b28 j) h3j_le'
    have h2' : l2NormC (j + t) (fun u => truncOpC (j + t) N γ W_t u - W_t1 u) ≤
        (6 * Real.pi * ((2 ^ Bmax : ℕ) : ℝ) / ((3 ^ j : ℕ) : ℝ)) *
          ((M : ℝ) * (3 : ℝ) ^ t * l2NormC 1 Z1) :=
      le_trans h2 (mul_le_mul hfrac_le (convShiftIter_norm_sum_b28 M N γ Z1 t)
        (Finset.sum_nonneg fun _ _ => l2NormC_nonneg_b28 _ _) (by positivity))
    have h3_mono1 : (3 : ℝ) * (3 : ℝ) ^ (2 * t) ≤ (3 : ℝ) ^ (2 * (t + 1)) := by
      rw [show 2 * (t + 1) = 2 * t + 2 by omega, pow_add]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 3) (2 * t)]
    have h3_mono2 : (3 : ℝ) ^ t ≤ (3 : ℝ) ^ (2 * (t + 1)) := by
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have hP_nn : 0 ≤ (6 * Real.pi * ((2 ^ Bmax : ℕ) : ℝ) / ((3 ^ j : ℕ) : ℝ)) * (M : ℝ) * l2NormC 1 Z1 := by
      have h1 : (0 : ℝ) ≤ ((2 ^ Bmax : ℕ) : ℝ) := Nat.cast_nonneg _
      have h2 : (0 : ℝ) ≤ ((3 ^ j : ℕ) : ℝ) := Nat.cast_nonneg _
      have h3 : (0 : ℝ) ≤ l2NormC 1 Z1 := l2NormC_nonneg_b28 _ _
      positivity
    rw [Nat.cast_succ]
    refine le_trans htri ?_
    calc l2NormC (j + t) (truncOpC (j + t) N γ (fun w => truncOpCChain j t N γ Ψ w - W_t w)) +
          l2NormC (j + t) (fun u => truncOpC (j + t) N γ W_t u - W_t1 u)
        ≤ (t : ℝ) * ((3 : ℝ) * (3 : ℝ) ^ (2 * t)) *
            ((6 * Real.pi * ((2 ^ Bmax : ℕ) : ℝ) / ((3 ^ j : ℕ) : ℝ)) * (M : ℝ) * l2NormC 1 Z1) +
          (3 : ℝ) ^ t *
            ((6 * Real.pi * ((2 ^ Bmax : ℕ) : ℝ) / ((3 ^ j : ℕ) : ℝ)) * (M : ℝ) * l2NormC 1 Z1) := by
          linarith
      _ ≤ (t : ℝ) * (3 : ℝ) ^ (2 * (t + 1)) *
            ((6 * Real.pi * ((2 ^ Bmax : ℕ) : ℝ) / ((3 ^ j : ℕ) : ℝ)) * (M : ℝ) * l2NormC 1 Z1) +
          (3 : ℝ) ^ (2 * (t + 1)) *
            ((6 * Real.pi * ((2 ^ Bmax : ℕ) : ℝ) / ((3 ^ j : ℕ) : ℝ)) * (M : ℝ) * l2NormC 1 Z1) := by
          refine add_le_add ?_ (mul_le_mul_of_nonneg_right h3_mono2 hP_nn)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3_mono1 (Nat.cast_nonneg t)) hP_nn
      _ = ((t : ℝ) + 1) * (3 : ℝ) ^ (2 * (t + 1)) *
            (6 * Real.pi * ((2 ^ Bmax : ℕ) : ℝ) / ((3 ^ j : ℕ) : ℝ)) * (M : ℝ) * l2NormC 1 Z1 := by ring

private lemma liftOpCChain_coarse_perronZ_b28 {j k : ℕ} (hj : 3 ≤ j) (γ : ℝ) :
    ∀ s : ℕ, s ≤ k → ∀ u ∈ U3 (j + s - 1),
      liftOpCChain j s γ (fun w => (perronZ γ 1 (w % 3) : ℂ)) u =
        (perronZ γ (s + 1) (u % 3 ^ (s + 1)) : ℂ) := by
  intro s
  induction s with
  | zero => intro _ u _; simp [liftOpCChain]
  | succ t iht =>
    intro htk u hu
    have hsub1 : j + (t + 1) - 1 = j + t := by omega
    rw [hsub1] at hu
    have hinner_eq : ∀ w ∈ U3 (j + t),
        liftOpC (j + t) γ (liftOpCChain j t γ (fun x => (perronZ γ 1 (x % 3) : ℂ))) w =
        (liftOpR (j + t) γ (fun x => perronZ γ (t + 1) (x % 3 ^ (t + 1))) w : ℂ) := by
      intro w _
      unfold liftOpC liftOpR
      dsimp only
      push_cast
      congr 1
      refine Finset.sum_congr rfl fun n _ => ?_
      congr 1
      split_ifs with hact
      · have hwA : (2 ^ n * w) % 3 ^ (j + t) ∈ Act3 (j + t) :=
          mem_Act3_iff_b28.2 ⟨Nat.mod_lt _ (pow_three_pos_b28 _), hact⟩
        have hob := oddBase3_mem_U3_b28 (by omega) hwA
        exact iht (by omega) _ hob
      · simp
    change liftOpC (j + t) γ (liftOpCChain j t γ (fun x => (perronZ γ 1 (x % 3) : ℂ))) u = _
    rw [hinner_eq u hu]
    congr 1
    have hd : ∀ v ∈ U3 (j + t),
        h3 γ * (liftOpR (j + t) γ (fun x => perronZ γ (t + 1) (x % 3 ^ (t + 1))) v -
          perronZ γ (t + 2) (v % 3 ^ (t + 2))) -
        (2 : ℝ) ^ (-γ) * (liftOpR (j + t) γ (fun x => perronZ γ (t + 1) (x % 3 ^ (t + 1))) (dbl3 (j + t) v) -
          perronZ γ (t + 2) ((dbl3 (j + t) v) % 3 ^ (t + 2))) = 0 := by
      intro v hv
      have h1 := liftOpR_telescope_b28 (j := j + t) (by omega) γ
        (fun x => perronZ γ (t + 1) (x % 3 ^ (t + 1))) hv
      have hdvd : 3 ^ (t + 2) ∣ 3 ^ (j + t) := pow_dvd_pow 3 (by omega)
      have hv_lo : v % 3 ^ (t + 2) ∈ U3 (t + 2) := by
        rw [mem_U3_iff_b28] at hv ⊢
        exact ⟨Nat.mod_lt _ (pow_three_pos_b28 _),
          by rw [Nat.mod_mod_of_dvd _ (three_dvd_pow_three_b28 (by omega))]; exact hv.2⟩
      have h2 := liftOpR_telescope_b28 (j := t + 2) (by omega) γ (perronZ γ (t + 1)) hv_lo
      change h3 γ * perronZ γ (t + 2) (v % 3 ^ (t + 2)) -
        (2 : ℝ) ^ (-γ) * perronZ γ (t + 2) (dbl3 (t + 2) (v % 3 ^ (t + 2))) = _ at h2
      have hdbl_eq : (dbl3 (j + t) v) % 3 ^ (t + 2) = dbl3 (t + 2) (v % 3 ^ (t + 2)) := by
        unfold dbl3
        rw [Nat.mod_mod_of_dvd _ hdvd, Nat.mul_mod]
        conv_rhs => rw [Nat.mul_mod, Nat.mod_mod]
      have hmod9 : (v % 3 ^ (t + 2)) % 9 = v % 9 := Nat.mod_mod_of_dvd v (nine_dvd_pow_three_b28 (by omega))
      rw [hdbl_eq]; rw [hmod9] at h2
      by_cases hact : v % 9 = 2 ∨ v % 9 = 8
      · simp only [hact, ↓reduceIte] at h1 h2
        have hob_eq := oddBase3_mod_eq_b28 (j := j + t) (s := t + 1) (by omega) (by omega) hact
        rw [hob_eq] at h1; linarith
      · simp only [hact, ↓reduceIte] at h1 h2; linarith
    have h0 := resolvent_homog_zero_b28 (by omega) γ hd u hu
    linarith

private lemma truncOpCChain_coarse_eq_b28 {j k N : ℕ} (hj : 3 ≤ j) (γ : ℝ) (Z1 : ℕ → ℂ) :
    ∀ s : ℕ, s ≤ k → ∀ u : ℕ,
      truncOpCChain j s N γ (fun w => Z1 (w % 3)) u = truncOpCChain 2 s N γ Z1 (u % 3 ^ (s + 1)) := by
  intro s
  induction s with
  | zero => intro _ u; simp [truncOpCChain]
  | succ t iht =>
    intro htk u
    dsimp only [truncOpCChain, truncOpC]
    rw [show 2 + t = t + 2 by omega]
    congr 1
    refine Finset.sum_congr rfl fun n _ => ?_
    congr 1
    have hdvd : 3 ^ (t + 2) ∣ 3 ^ (j + t) := pow_dvd_pow 3 (by omega)
    have h9 : 9 ∣ 3 ^ (t + 2) := nine_dvd_pow_three_b28 (by omega)
    have hw_mod : ((2 ^ n * u) % 3 ^ (j + t)) % 3 ^ (t + 2) =
        (2 ^ n * (u % 3 ^ (t + 2))) % 3 ^ (t + 2) := by
      rw [Nat.mod_mod_of_dvd _ hdvd, Nat.mul_mod]
      conv_rhs => rw [Nat.mul_mod, Nat.mod_mod]
    have hw_mod9 : ((2 ^ n * u) % 3 ^ (j + t)) % 9 =
        ((2 ^ n * (u % 3 ^ (t + 2))) % 3 ^ (t + 2)) % 9 := by
      rw [← hw_mod, Nat.mod_mod_of_dvd _ h9]
    rw [hw_mod9]
    split_ifs with hact
    · rw [iht (by omega)]
      congr 1
      have hW9 : ((2 ^ n * u) % 3 ^ (j + t)) % 9 = 2 ∨ ((2 ^ n * u) % 3 ^ (j + t)) % 9 = 8 := by
        rwa [← hw_mod9] at hact
      have hob := oddBase3_mod_eq_b28 (j := j + t) (s := t + 1) (by omega) (by omega) hW9
      rwa [hw_mod] at hob
    · rfl

/-- **Theorem 3B (`[LO3B]` — FORMAL BARRIERS `#37` & `#38`: Explicit `⟨2⟩`-Coherent Wave Packet
`L^2` Lower Bound `liminf_{j→∞} ‖K_γ^{(j+k-1)} ⋯ K_γ^{(j)}‖_2 ≥ ‖P_{k+1} Z_∞(γ)‖_2 / ‖P_1 Z_∞(γ)‖_2 > 1`)**:
1. **Exact Wavelet-Shell Preservation (`∀ j ≥ 3, ∀ k ≥ 1, ∀ γ`)**:
   `inWaveletShellC (j - 1) f → inWaveletShellC (j + k - 1) (liftOpCChain j k γ f)`.
2. **Exact Unprojected Identity (`∀ k ≥ 1, ∀ γ, ∀ u ∈ U_3(k + 1)`)**:
   `liftOpCChain 2 k γ (fun v => (perronZ γ 1 v : ℂ)) u = (perronZ γ (k + 1) u : ℂ)`.
3. **Strict Shell Energy Excess (`∀ k ≥ 1, ∀ γ : ℝ`)**:
   `0 < l2NormC 1 (P_1 Z_∞)`, `1 < ‖P_2 Z_∞‖_2 / ‖P_1 Z_∞‖_2 ≤ ‖P_{k+1} Z_∞‖_2 / ‖P_1 Z_∞‖_2`.
4. **FORMAL BARRIER `#38` (subsuming Formal Barrier `#37` at `k = 1`)**:
   For **EVERY `k ≥ 1`**, **EVERY `γ : ℝ`**, and **EVERY `ε > 0`**, there exists `J0 : ℕ` such that
   for **EVERY `j ≥ J0`**, there exists an EXPLICIT `⟨2⟩`-coherent wave packet `Ψ ∈ W_{j-1} \ {0}` with:
   `(‖P_{k+1} Z_∞(γ)‖_2 / ‖P_1 Z_∞(γ)‖_2 - ε) * ‖Ψ‖_2 ≤ ‖liftOpCChain j k γ Ψ‖_2`!
   Consequently, for EVERY `k ≥ 1` and EVERY `γ : ℝ`, there exists `c > 1` and `J0` such that
   `∀ j ≥ J0, ∃ Ψ ∈ W_{j-1} \ {0}, c * ‖Ψ‖_2 ≤ ‖liftOpCChain j k γ Ψ‖_2`! -/
theorem formal_barriers_37_and_38_wavepacket_l2_lower_bound :
    (∀ (j : ℕ) (γ : ℝ) (f : ℕ → ℂ), 3 ≤ j → inWaveletShellC (j - 1) f →
      inWaveletShellC j (liftOpC j γ f)) ∧
    (∀ (j k : ℕ) (γ : ℝ) (f : ℕ → ℂ), 3 ≤ j → 1 ≤ k → inWaveletShellC (j - 1) f →
      inWaveletShellC (j + k - 1) (liftOpCChain j k γ f)) ∧
    (∀ (k : ℕ) (γ : ℝ), 1 ≤ k → ∀ u ∈ U3 (k + 1),
      liftOpCChain 2 k γ (fun v => (perronZ γ 1 v : ℂ)) u = (perronZ γ (k + 1) u : ℂ)) ∧
    (∀ (k : ℕ) (γ : ℝ), 1 ≤ k →
      0 < l2NormC 1 (fun v => (perronZ γ 1 v : ℂ)) ∧
      1 < l2NormC 2 (fun v => (perronZ γ 2 v : ℂ)) / l2NormC 1 (fun v => (perronZ γ 1 v : ℂ)) ∧
      l2NormC 2 (fun v => (perronZ γ 2 v : ℂ)) ≤ l2NormC (k + 1) (fun v => (perronZ γ (k + 1) v : ℂ))) ∧
    (∀ (k : ℕ) (γ ε : ℝ), 1 ≤ k → 0 < ε →
      ∃ J0 : ℕ, ∀ j : ℕ, J0 ≤ j →
        ∃ Ψ : ℕ → ℂ, inWaveletShellC (j - 1) Ψ ∧ 0 < l2NormC (j - 1) Ψ ∧
          (l2NormC (k + 1) (fun v => (perronZ γ (k + 1) v : ℂ)) /
            l2NormC 1 (fun v => (perronZ γ 1 v : ℂ)) - ε) * l2NormC (j - 1) Ψ ≤
            l2NormC (j + k - 1) (liftOpCChain j k γ Ψ)) ∧
    (∀ (k : ℕ) (γ : ℝ), 1 ≤ k →
      ∃ c : ℝ, 1 < c ∧ ∃ J0 : ℕ, ∀ j : ℕ, J0 ≤ j →
        ∃ Ψ : ℕ → ℂ, inWaveletShellC (j - 1) Ψ ∧ 0 < l2NormC (j - 1) Ψ ∧
          c * l2NormC (j - 1) Ψ ≤ l2NormC (j + k - 1) (liftOpCChain j k γ Ψ)) := by
  have hbarrier38 : ∀ (k : ℕ) (γ ε : ℝ), 1 ≤ k → 0 < ε →
      ∃ J0 : ℕ, ∀ j : ℕ, J0 ≤ j →
        ∃ Ψ : ℕ → ℂ, inWaveletShellC (j - 1) Ψ ∧ 0 < l2NormC (j - 1) Ψ ∧
          (l2NormC (k + 1) (fun v => (perronZ γ (k + 1) v : ℂ)) /
            l2NormC 1 (fun v => (perronZ γ 1 v : ℂ)) - ε) * l2NormC (j - 1) Ψ ≤
            l2NormC (j + k - 1) (liftOpCChain j k γ Ψ) := by
    intro k γ ε hk hε
    set Z1 : ℕ → ℂ := fun v => (perronZ γ 1 v : ℂ)
    set Zk1 : ℕ → ℂ := fun v => (perronZ γ (k + 1) v : ℂ)
    have hZ1_pos : 0 < l2NormC 1 Z1 := (l2NormC_perronZ_excess_b28 hk γ).1
    have hZk1_pos : 0 < l2NormC (k + 1) Zk1 := by
      have ⟨h1, h2, h3⟩ := l2NormC_perronZ_excess_b28 hk γ
      have h12 : l2NormC 1 Z1 < l2NormC 2 (fun v => (perronZ γ 2 v : ℂ)) := (one_lt_div h1).1 h2
      linarith
    set r : ℝ := (2 : ℝ) ^ (-γ) / h3 γ
    have hr0 : 0 < r := r_ratio_pos_b28 γ
    have hr1 : r < 1 := r_ratio_lt_one_b28 γ
    have h1mr2 : 0 < 1 - r ^ 2 := sub_pos.2 (pow_lt_one₀ (le_of_lt hr0) hr1 (by omega))
    set C_tr : ℝ := (k : ℝ) * (3 : ℝ) ^ k * 2 / (1 - r ^ 2)
    have hCtr_pos : 0 < C_tr := by
      dsimp only [C_tr]
      have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
      positivity
    have hrinv_gt1 : 1 < r⁻¹ := (one_lt_inv₀ hr0).2 hr1
    obtain ⟨N0, hN0⟩ := exists_nat_gt ((4 * C_tr / ε) / (r⁻¹ - 1))
    set N := max N0 1
    have hN_pos : 1 ≤ N := le_max_right N0 1
    have hCtr_rN : C_tr * r ^ N ≤ ε / 4 := by
      have hbern : ∀ n : ℕ, 1 + (n : ℝ) * (r⁻¹ - 1) ≤ (r⁻¹) ^ n := by
        intro n; induction n with
        | zero => simp
        | succ m ihm =>
          rw [pow_succ, Nat.cast_succ]
          have hmul := mul_le_mul_of_nonneg_right ihm (by linarith : (0 : ℝ) ≤ r⁻¹)
          have hsq : 0 ≤ (m : ℝ) * (r⁻¹ - 1) ^ 2 := mul_nonneg (Nat.cast_nonneg m) (sq_nonneg _)
          linarith
      have hN_ge : (N0 : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_max_left N0 1
      have hgt : 4 * C_tr / ε < (r⁻¹) ^ N := by
        have h1 := (div_lt_iff₀ (show 0 < r⁻¹ - 1 by linarith)).1 hN0
        have h2 := hbern N
        nlinarith [show 0 < r⁻¹ - 1 by linarith]
      rw [inv_pow] at hgt
      have hrN_pos : 0 < r ^ N := pow_pos hr0 N
      have h1 : (4 * C_tr / ε) * r ^ N < 1 := by
        have := mul_lt_mul_of_pos_right hgt hrN_pos
        rwa [inv_mul_cancel₀ (ne_of_gt hrN_pos)] at this
      have h2 : 4 * C_tr * r ^ N < ε := by
        have := mul_lt_mul_of_pos_right h1 hε
        field_simp [ne_of_gt hε] at this ⊢
        linarith
      linarith
    set R := l2NormC (k + 1) Zk1 / l2NormC 1 Z1
    have hR_pos : 0 < R := div_pos hZk1_pos hZ1_pos
    obtain ⟨M0, hM0⟩ := exists_nat_gt (4 * R * ((k * N : ℕ) : ℝ) / ε)
    set M := max (M0 + 1) (k * N + 1)
    have hM_gt : k * N < M := by omega
    have hM_pos : 0 < M := by omega
    have hM_R : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
    have hsqrt_loss : R * (1 - Real.sqrt ((((M - k * N : ℕ) : ℝ)) / (M : ℝ))) ≤ ε / 4 := by
      set x := ((M - k * N : ℕ) : ℝ) / (M : ℝ)
      have hx0 : 0 ≤ x := by positivity
      have hx1 : x ≤ 1 := by
        dsimp only [x]; rw [div_le_one hM_R]; exact_mod_cast Nat.sub_le M (k * N)
      have h1mx_eq : 1 - x = ((k * N : ℕ) : ℝ) / (M : ℝ) := by
        dsimp only [x]
        rw [Nat.cast_sub (le_of_lt hM_gt)]
        field_simp [ne_of_gt hM_R]; ring
      have hsqrt_ge : x ≤ Real.sqrt x := by
        have hsq : x ^ 2 ≤ x := by nlinarith
        have h := Real.sqrt_le_sqrt hsq
        rwa [Real.sqrt_sq hx0] at h
      have hloss1 : 1 - Real.sqrt x ≤ ((k * N : ℕ) : ℝ) / (M : ℝ) := by linarith
      have hM_gt0 : 4 * R * ((k * N : ℕ) : ℝ) / ε < (M : ℝ) := by
        have h1 : (M0 : ℝ) < (M : ℝ) := by exact_mod_cast (show M0 < M by omega)
        linarith
      have hmul : R * (((k * N : ℕ) : ℝ) / (M : ℝ)) ≤ ε / 4 := by
        have h1 : 4 * R * ((k * N : ℕ) : ℝ) < ε * (M : ℝ) := by
          have := (div_lt_iff₀ hε).1 hM_gt0; linarith
        rw [show R * (((k * N : ℕ) : ℝ) / (M : ℝ)) = (R * ((k * N : ℕ) : ℝ)) / (M : ℝ) by ring,
          div_le_iff₀ hM_R]
        linarith
      exact le_trans (mul_le_mul_of_nonneg_left hloss1 (le_of_lt hR_pos)) hmul
    set Bmax := M + k * N
    set C_ph : ℝ := (k : ℝ) * (3 : ℝ) ^ (2 * k) * (6 * Real.pi * ((2 ^ Bmax : ℕ) : ℝ)) * (M : ℝ)
    have hCph_pos : 0 < C_ph := by
      dsimp only [C_ph]
      have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
      have h2p : (0 : ℝ) < ((2 ^ Bmax : ℕ) : ℝ) := by exact_mod_cast Nat.pow_pos (by omega : 0 < 2)
      positivity
    obtain ⟨J1, hJ1⟩ := exists_nat_gt (4 * C_ph / ε)
    set J0 := max (max (max (k + 4) (N + 2)) (Bmax + 3)) (J1 + 1)
    refine ⟨J0, fun j hj => ?_⟩
    have hj_k4 : k + 4 ≤ j := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hj
    have hj_N2 : N + 2 ≤ j := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hj
    have hj_B3 : Bmax + 3 ≤ j := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hj
    have hj_J1 : J1 + 1 ≤ j := le_trans (le_max_right _ _) hj
    let F0 : ℕ → ℕ → ℂ := fun m v => if m < M then Z1 v else 0
    let Ψ : ℕ → ℂ := fun u => ∑ m ∈ Finset.range M, waveMod (j - 1) 1 m (F0 m) u
    have hΨ_W : inWaveletShellC (j - 1) Ψ := wavepacket_inWaveletShell_b28 (by omega) F0
    have h2B_le : 2 ^ Bmax ≤ 3 ^ (j - 2) := by
      calc 2 ^ Bmax ≤ 3 ^ Bmax := Nat.pow_le_pow_left (by omega) Bmax
        _ ≤ 3 ^ (j - 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2M_le : 2 ^ M ≤ 3 ^ (j - 1 - 1) := by
      have hsub : j - 1 - 1 = j - 2 := by omega
      rw [hsub]
      exact le_trans (Nat.pow_le_pow_right (by omega) (by omega)) h2B_le
    have hΨ_norm : l2NormC (j - 1) Ψ = Real.sqrt (M : ℝ) * l2NormC 1 Z1 := by
      unfold l2NormC
      rw [waveMod_parseval_b28 (j := j - 1) (s := 1) (B := M) (by omega) (by omega) h2M_le F0]
      have hconst : ∀ m ∈ Finset.range M, l2SqC 1 (F0 m) = l2SqC 1 Z1 := by
        intro m hm
        have hlt := Finset.mem_range.1 hm
        unfold l2SqC; dsimp only [F0]; simp [hlt]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        Real.sqrt_mul (Nat.cast_nonneg M)]
    have hΨ_pos : 0 < l2NormC (j - 1) Ψ := by
      rw [hΨ_norm]; exact mul_pos (Real.sqrt_pos.2 hM_R) hZ1_pos
    refine ⟨Ψ, hΨ_W, hΨ_pos, ?_⟩
    set Wk : ℕ → ℂ := fun u =>
      ∑ q ∈ Finset.range Bmax, waveMod (j + k - 1) (k + 1) q (convShiftIter k N γ F0 q) u
    have hWk_lb : Real.sqrt ((M - k * N : ℕ) : ℝ) * l2NormC (k + 1) (truncOpCChain 2 k N γ Z1) ≤
        l2NormC (j + k - 1) Wk := by
      have h2Bk : 2 ^ Bmax ≤ 3 ^ (j + k - 1 - (k + 1)) := by
        rw [show j + k - 1 - (k + 1) = j - 2 by omega]; exact h2B_le
      have hp := waveMod_parseval_b28 (j := j + k - 1) (s := k + 1) (B := Bmax)
        (by omega) (by omega) h2Bk (convShiftIter k N γ F0)
      have hsub : Finset.Ico (k * N) M ⊆ Finset.range Bmax := by
        intro q hq; rw [Finset.mem_Ico] at hq; rw [Finset.mem_range]; dsimp only [Bmax]; omega
      have hsum_ge :
          ((M - k * N : ℕ) : ℝ) * l2SqC (k + 1) (truncOpCChain 2 k N γ Z1) ≤
          ∑ q ∈ Finset.range Bmax, l2SqC (k + 1) (convShiftIter k N γ F0 q) := by
        calc ((M - k * N : ℕ) : ℝ) * l2SqC (k + 1) (truncOpCChain 2 k N γ Z1)
            = ∑ q ∈ Finset.Ico (k * N) M, l2SqC (k + 1) (truncOpCChain 2 k N γ Z1) := by
              rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
          _ = ∑ q ∈ Finset.Ico (k * N) M, l2SqC (k + 1) (convShiftIter k N γ F0 q) := by
              refine Finset.sum_congr rfl fun q hq => ?_
              rw [Finset.mem_Ico] at hq
              unfold l2SqC; congr 1
              exact Finset.sum_congr rfl fun u _ => by
                rw [convShiftIter_bulk_b28 M N γ Z1 k q hq.1 hq.2 u]
          _ ≤ ∑ q ∈ Finset.range Bmax, l2SqC (k + 1) (convShiftIter k N γ F0 q) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => l2SqC_nonneg_b28 _ _
      rw [← hp] at hsum_ge
      have hrt := Real.sqrt_le_sqrt hsum_ge
      rwa [Real.sqrt_mul (Nat.cast_nonneg _)] at hrt
    have hN_le_Pj : N ≤ 2 * 3 ^ (j - 1) := by
      have h2 : N ≤ 3 ^ N := by
        clear * -; induction N with
        | zero => omega
        | succ m ihm => rw [pow_succ]; nlinarith [pow_three_pos_b28 m]
      calc N ≤ 3 ^ N := h2
        _ ≤ 3 ^ (j - 1) := Nat.pow_le_pow_right (by omega) (by omega)
        _ ≤ 2 * 3 ^ (j - 1) := by omega
    have hbd_ε :
        (k : ℝ) * (3 : ℝ) ^ k * (2 * r ^ N / (1 - r ^ (2 * 3 ^ (j - 1)))) ≤ ε / 4 := by
      have hden_ge : 1 - r ^ 2 ≤ 1 - r ^ (2 * 3 ^ (j - 1)) := by
        have hle2 : 2 ≤ 2 * 3 ^ (j - 1) := by have := pow_three_pos_b28 (j - 1); omega
        have := pow_le_pow_of_le_one (le_of_lt hr0) (le_of_lt hr1) hle2; linarith
      calc (k : ℝ) * (3 : ℝ) ^ k * (2 * r ^ N / (1 - r ^ (2 * 3 ^ (j - 1))))
          ≤ (k : ℝ) * (3 : ℝ) ^ k * (2 * r ^ N / (1 - r ^ 2)) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) h1mr2 hden_ge) (by positivity)
        _ = C_tr * r ^ N := by dsimp only [C_tr]; ring
        _ ≤ ε / 4 := hCtr_rN
    have htr_Z1 : l2NormC (k + 1) Zk1 - (ε / 4) * l2NormC 1 Z1 ≤
        l2NormC (k + 1) (truncOpCChain 2 k N γ Z1) := by
      have hdiff_j := l2NormC_chain_sub_trunc_le_b28 (j := j) (N := N) (by omega) hN_le_Pj γ k
        (fun w => Z1 (w % 3))
      have hZ1_lift : l2NormC (j - 1) (fun w => Z1 (w % 3)) = l2NormC 1 Z1 := by
        simpa using l2NormC_lift_eq_b28 (s := 1) (m := j - 1) (by omega) (by omega) Z1
      have hdiff_eq : l2NormC (j + k - 1)
            (fun u => liftOpCChain j k γ (fun w => Z1 (w % 3)) u -
              truncOpCChain j k N γ (fun w => Z1 (w % 3)) u) =
          l2NormC (k + 1) (fun u => Zk1 u - truncOpCChain 2 k N γ Z1 u) := by
        have hcongr : l2NormC (j + k - 1)
              (fun u => liftOpCChain j k γ (fun w => Z1 (w % 3)) u -
                truncOpCChain j k N γ (fun w => Z1 (w % 3)) u) =
            l2NormC (j + k - 1) (fun u => (fun v => Zk1 v - truncOpCChain 2 k N γ Z1 v) (u % 3 ^ (k + 1))) := by
          unfold l2NormC l2SqC; congr 2
          refine Finset.sum_congr rfl fun u hu => ?_
          dsimp only
          rw [liftOpCChain_coarse_perronZ_b28 (j := j) (k := k) (by omega) γ k le_rfl u hu,
            truncOpCChain_coarse_eq_b28 (j := j) (k := k) (N := N) (by omega) γ Z1 k le_rfl u]
        rw [hcongr]
        exact l2NormC_lift_eq_b28 (s := k + 1) (m := j + k - 1) (by omega) (by omega)
          (fun v => Zk1 v - truncOpCChain 2 k N γ Z1 v)
      rw [hdiff_eq, hZ1_lift] at hdiff_j
      have hrev := l2NormC_reverse_triangle_b28 (j := k + 1) (by omega) Zk1 (truncOpCChain 2 k N γ Z1)
      have hdiff_le : l2NormC (k + 1) (fun u => Zk1 u - truncOpCChain 2 k N γ Z1 u) ≤ (ε / 4) * l2NormC 1 Z1 :=
        le_trans hdiff_j (mul_le_mul_of_nonneg_right hbd_ε (le_of_lt hZ1_pos))
      linarith
    have htr_Ψ : l2NormC (j + k - 1) (fun u => liftOpCChain j k γ Ψ u - truncOpCChain j k N γ Ψ u) ≤
        (ε / 4) * l2NormC (j - 1) Ψ :=
      le_trans (l2NormC_chain_sub_trunc_le_b28 (j := j) (N := N) (by omega) hN_le_Pj γ k Ψ)
        (mul_le_mul_of_nonneg_right hbd_ε (le_of_lt hΨ_pos))
    have hph_Ψ : l2NormC (j + k - 1) (fun u => truncOpCChain j k N γ Ψ u - Wk u) ≤
        (ε / 4) * l2NormC (j - 1) Ψ := by
      have hp := wavepacket_phase_err_b28 (j := j) (k := k) (M := M) (N := N) hj_k4 γ Z1 k le_rfl
      have h3j_gt : 4 * C_ph / ε < ((3 ^ j : ℕ) : ℝ) := by
        have hJ1_lt : J1 < 3 ^ j := by
          have h3n : ∀ n : ℕ, n < 3 ^ n := by
            intro n; induction n with
            | zero => norm_num
            | succ m ihm => rw [pow_succ]; omega
          exact lt_of_lt_of_le (h3n J1) (Nat.pow_le_pow_right (by omega) (by omega))
        have hJ1_R : (J1 : ℝ) < ((3 ^ j : ℕ) : ℝ) := by exact_mod_cast hJ1_lt
        linarith
      have hCph_le : C_ph / ((3 ^ j : ℕ) : ℝ) ≤ ε / 4 := by
        have h3p : (0 : ℝ) < ((3 ^ j : ℕ) : ℝ) := by exact_mod_cast pow_three_pos_b28 j
        have h1 : 4 * C_ph < ε * ((3 ^ j : ℕ) : ℝ) := by
          have := (div_lt_iff₀ hε).1 h3j_gt; linarith
        rw [div_le_iff₀ h3p]; linarith
      have hsqrtM_ge1 : (1 : ℝ) ≤ Real.sqrt (M : ℝ) := by
        have h1M : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_pos
        calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
          _ ≤ Real.sqrt (M : ℝ) := Real.sqrt_le_sqrt h1M
      have hrhs_eq :
          (k : ℝ) * (3 : ℝ) ^ (2 * k) * (6 * Real.pi * ((2 ^ Bmax : ℕ) : ℝ) / ((3 ^ j : ℕ) : ℝ)) *
            (M : ℝ) * l2NormC 1 Z1 = (C_ph / ((3 ^ j : ℕ) : ℝ)) * l2NormC 1 Z1 := by
        dsimp only [C_ph]; ring
      rw [hrhs_eq] at hp
      rw [hΨ_norm]
      calc l2NormC (j + k - 1) (fun u => truncOpCChain j k N γ Ψ u - Wk u)
          ≤ (C_ph / ((3 ^ j : ℕ) : ℝ)) * l2NormC 1 Z1 := hp
        _ ≤ (ε / 4) * l2NormC 1 Z1 := mul_le_mul_of_nonneg_right hCph_le (le_of_lt hZ1_pos)
        _ ≤ (ε / 4) * (Real.sqrt (M : ℝ) * l2NormC 1 Z1) := by
            have h1 := mul_le_mul_of_nonneg_right hsqrtM_ge1 (le_of_lt hZ1_pos)
            rw [one_mul] at h1
            exact mul_le_mul_of_nonneg_left h1 (by linarith)
    have hrev1 := l2NormC_reverse_triangle_b28 (j := j + k - 1) (by omega) Wk (truncOpCChain j k N γ Ψ)
    have hsym1 : l2NormC (j + k - 1) (fun u => Wk u - truncOpCChain j k N γ Ψ u) =
        l2NormC (j + k - 1) (fun u => truncOpCChain j k N γ Ψ u - Wk u) := by
      unfold l2NormC l2SqC; congr 2
      exact Finset.sum_congr rfl fun u _ => by rw [norm_sub_rev]
    rw [hsym1] at hrev1
    have hrev2 := l2NormC_reverse_triangle_b28 (j := j + k - 1) (by omega)
      (truncOpCChain j k N γ Ψ) (liftOpCChain j k γ Ψ)
    have hsym2 : l2NormC (j + k - 1) (fun u => truncOpCChain j k N γ Ψ u - liftOpCChain j k γ Ψ u) =
        l2NormC (j + k - 1) (fun u => liftOpCChain j k γ Ψ u - truncOpCChain j k N γ Ψ u) := by
      unfold l2NormC l2SqC; congr 2
      exact Finset.sum_congr rfl fun u _ => by rw [norm_sub_rev]
    rw [hsym2] at hrev2
    have hsqrt_ratio :
        Real.sqrt ((M - k * N : ℕ) : ℝ) =
          Real.sqrt ((((M - k * N : ℕ) : ℝ)) / (M : ℝ)) * Real.sqrt (M : ℝ) := by
      rw [Real.sqrt_div (Nat.cast_nonneg _), div_mul_cancel₀ _ (ne_of_gt (Real.sqrt_pos.2 hM_R))]
    have hZk1_eq : l2NormC (k + 1) Zk1 = R * l2NormC 1 Z1 := by
      dsimp only [R]; field_simp [ne_of_gt hZ1_pos]
    have hWk_lb2 : (R - ε / 2) * l2NormC (j - 1) Ψ ≤ l2NormC (j + k - 1) Wk := by
      have h1 := mul_le_mul_of_nonneg_left htr_Z1 (Real.sqrt_nonneg ((M - k * N : ℕ) : ℝ))
      have h2 : (R - ε / 2) * (Real.sqrt (M : ℝ) * l2NormC 1 Z1) ≤
          Real.sqrt ((M - k * N : ℕ) : ℝ) * (l2NormC (k + 1) Zk1 - ε / 4 * l2NormC 1 Z1) := by
        rw [hZk1_eq, hsqrt_ratio]
        have hA : R * Real.sqrt ((((M - k * N : ℕ) : ℝ)) / (M : ℝ)) ≥ R - ε / 4 := by linarith
        have hB : Real.sqrt ((((M - k * N : ℕ) : ℝ)) / (M : ℝ)) ≤ 1 := by
          calc Real.sqrt ((((M - k * N : ℕ) : ℝ)) / (M : ℝ)) ≤ Real.sqrt 1 :=
                Real.sqrt_le_sqrt (by rw [div_le_one hM_R]; exact_mod_cast Nat.sub_le M (k * N))
            _ = 1 := Real.sqrt_one
        have hC : (R - ε / 2) ≤ Real.sqrt ((((M - k * N : ℕ) : ℝ)) / (M : ℝ)) * (R - ε / 4) := by
          have hε4 : Real.sqrt ((((M - k * N : ℕ) : ℝ)) / (M : ℝ)) * (ε / 4) ≤ ε / 4 := by
            have := mul_le_mul_of_nonneg_right hB (show (0 : ℝ) ≤ ε / 4 by linarith only [hε])
            linarith only [this]
          have hrew : Real.sqrt ((((M - k * N : ℕ) : ℝ)) / (M : ℝ)) * (R - ε / 4) =
              R * Real.sqrt ((((M - k * N : ℕ) : ℝ)) / (M : ℝ)) -
                Real.sqrt ((((M - k * N : ℕ) : ℝ)) / (M : ℝ)) * (ε / 4) := by ring
          linarith only [hA, hε4, hrew]
        have hpos_f : 0 ≤ Real.sqrt (M : ℝ) * l2NormC 1 Z1 := by positivity
        have hmul := mul_le_mul_of_nonneg_right hC hpos_f
        have hrew : Real.sqrt ((((M - k * N : ℕ) : ℝ)) / (M : ℝ)) * (R - ε / 4) *
            (Real.sqrt (M : ℝ) * l2NormC 1 Z1) =
            Real.sqrt ((((M - k * N : ℕ) : ℝ)) / (M : ℝ)) * Real.sqrt (M : ℝ) *
              (R * l2NormC 1 Z1 - ε / 4 * l2NormC 1 Z1) := by ring
        linarith only [hmul, hrew]
      rw [hΨ_norm]
      linarith only [h1, h2, hWk_lb]
    linarith only [hWk_lb2, hrev1, hrev2, htr_Ψ, hph_Ψ]
  refine ⟨fun j γ f hj hf => liftOpC_preserves_waveletShell_b28 hj γ f hf,
    fun j k γ f hj hk hf => liftOpCChain_preserves_waveletShell_b28 hj hk γ f hf,
    fun k γ _ u hu => liftOpCChain_unproj_perronZ_b28 k γ u hu,
    fun k γ hk => l2NormC_perronZ_excess_b28 hk γ,
    hbarrier38, ?_⟩
  intro k γ hk
  have ⟨h1, h2, h3⟩ := l2NormC_perronZ_excess_b28 hk γ
  set R := l2NormC (k + 1) (fun v => (perronZ γ (k + 1) v : ℂ)) /
    l2NormC 1 (fun v => (perronZ γ 1 v : ℂ))
  have hR_gt1 : 1 < R := by
    have hge : l2NormC 2 (fun v => (perronZ γ 2 v : ℂ)) / l2NormC 1 (fun v => (perronZ γ 1 v : ℂ)) ≤ R :=
      div_le_div_of_nonneg_right h3 (le_of_lt h1)
    linarith
  refine ⟨(1 + R) / 2, by linarith, ?_⟩
  obtain ⟨J0, hJ0⟩ := hbarrier38 k γ ((R - 1) / 2) hk (by linarith)
  refine ⟨J0, fun j hj => ?_⟩
  obtain ⟨Ψ, hW, hpos, hbd⟩ := hJ0 j hj
  refine ⟨Ψ, hW, hpos, ?_⟩
  have heq : R - (R - 1) / 2 = (1 + R) / 2 := by ring
  rwa [heq] at hbd

/-! ============================================================================================
    §4. `[LN3D]` Exact SOS Pythagorean `s = 1 / 2` Splitting + Ultra-Compact `54`-State (`0.845`)
        & `486`-State (`0.900`, `+0.060` ABOVE KL `0.84`!) Pure-Integer Certificates
    ============================================================================================ -/

/-- **Theorem 4A (`[LN3D]` — Exact 1-Line Algebraic SOS Pythagorean `s = 1 / 2` Splitting)**:
For ALL `a > 0, b > 0` and ALL `t ≥ 0, r ≥ 0` with `t^2 + r^2 = 1`:
`(Real.sqrt (a + b))⁻¹ ≤ t ^ 3 * (Real.sqrt a)⁻¹ + r ^ 3 * (Real.sqrt b)⁻¹`,
with **EXACT EQUALITY IFF `Real.sqrt b * t = Real.sqrt a * r`** (i.e. `t = √(a / (a + b))`)!
Zero Hölder, zero `rpow`, proved directly from the exact nonnegative polynomial factorization
`(x^2 + y^2)(y t^3 + x r^3)^2 - x^2 y^2 (t^2 + r^2)^3 = (y t - x r)^2 (y^2 t^4 + 2 x y t^3 r + 2 x y t r^3 + x^2 r^4)`! -/
theorem exact_pythagorean_shalf_splitting_and_equality :
    ∀ a b t r : ℝ, 0 < a → 0 < b → 0 ≤ t → 0 ≤ r → t ^ 2 + r ^ 2 = 1 →
      (Real.sqrt (a + b))⁻¹ ≤ t ^ 3 * (Real.sqrt a)⁻¹ + r ^ 3 * (Real.sqrt b)⁻¹ ∧
      ((Real.sqrt (a + b))⁻¹ = t ^ 3 * (Real.sqrt a)⁻¹ + r ^ 3 * (Real.sqrt b)⁻¹ ↔
        Real.sqrt b * t = Real.sqrt a * r) := by
  intro a b t r ha hb ht hr hpyth
  set x := Real.sqrt a
  set y := Real.sqrt b
  set z := Real.sqrt (a + b)
  have hx : 0 < x := Real.sqrt_pos.2 ha
  have hy : 0 < y := Real.sqrt_pos.2 hb
  have hz : 0 < z := Real.sqrt_pos.2 (by linarith)
  have hx2 : x ^ 2 = a := Real.sq_sqrt (le_of_lt ha)
  have hy2 : y ^ 2 = b := Real.sq_sqrt (le_of_lt hb)
  have hz2 : z ^ 2 = x ^ 2 + y ^ 2 := by
    dsimp only [z]; rw [Real.sq_sqrt (by linarith), hx2, hy2]
  have hsos :
      (x ^ 2 + y ^ 2) * (y * t ^ 3 + x * r ^ 3) ^ 2 - x ^ 2 * y ^ 2 * (t ^ 2 + r ^ 2) ^ 3 =
      (y * t - x * r) ^ 2 * (y ^ 2 * t ^ 4 + 2 * x * y * t ^ 3 * r + 2 * x * y * t * r ^ 3 + x ^ 2 * r ^ 4) := by
    ring
  rw [← hz2, hpyth, one_pow, mul_one] at hsos
  have hfac_pos : 0 < y ^ 2 * t ^ 4 + 2 * x * y * t ^ 3 * r + 2 * x * y * t * r ^ 3 + x ^ 2 * r ^ 4 := by
    have htr_pos : 0 < t ^ 4 + r ^ 4 := by
      have : (t ^ 2 + r ^ 2) ^ 2 = 1 := by rw [hpyth]; norm_num
      nlinarith [sq_nonneg (t ^ 2 - r ^ 2)]
    have h1 : 0 ≤ 2 * x * y * t ^ 3 * r := by positivity
    have h2 : 0 ≤ 2 * x * y * t * r ^ 3 := by positivity
    by_cases ht0 : 0 < t
    · have : 0 < y ^ 2 * t ^ 4 := by positivity
      have : 0 ≤ x ^ 2 * r ^ 4 := by positivity
      linarith
    · have ht_eq : t = 0 := le_antisymm (not_lt.1 ht0) ht
      have hr2 : r ^ 2 = 1 := by rw [ht_eq] at hpyth; linarith
      have hr4 : r ^ 4 = 1 := by nlinarith
      rw [ht_eq, hr4]; nlinarith [sq_pos_of_pos hx]
  have hdiff_nn : 0 ≤ z ^ 2 * (y * t ^ 3 + x * r ^ 3) ^ 2 - x ^ 2 * y ^ 2 := by
    rw [hsos]; exact mul_nonneg (sq_nonneg _) (le_of_lt hfac_pos)
  have hprod_le : x * y ≤ z * (y * t ^ 3 + x * r ^ 3) := by
    have h1 : (x * y) ^ 2 ≤ (z * (y * t ^ 3 + x * r ^ 3)) ^ 2 := by nlinarith
    have h2 := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at h2
  have hxyz_pos : 0 < x * y * z := by positivity
  have hineq : z⁻¹ ≤ t ^ 3 * x⁻¹ + r ^ 3 * y⁻¹ := by
    have hrew : t ^ 3 * x⁻¹ + r ^ 3 * y⁻¹ - z⁻¹ = (z * (y * t ^ 3 + x * r ^ 3) - x * y) / (x * y * z) := by
      field_simp [ne_of_gt hx, ne_of_gt hy, ne_of_gt hz]
    have hnn : 0 ≤ t ^ 3 * x⁻¹ + r ^ 3 * y⁻¹ - z⁻¹ := by
      rw [hrew]; exact div_nonneg (by linarith) (le_of_lt hxyz_pos)
    linarith
  refine ⟨hineq, ?_⟩
  constructor
  · intro heq
    have hrew : (z * (y * t ^ 3 + x * r ^ 3) - x * y) / (x * y * z) = 0 := by
      have : t ^ 3 * x⁻¹ + r ^ 3 * y⁻¹ - z⁻¹ = (z * (y * t ^ 3 + x * r ^ 3) - x * y) / (x * y * z) := by
        field_simp [ne_of_gt hx, ne_of_gt hy, ne_of_gt hz]
      linarith
    have hnum0 : z * (y * t ^ 3 + x * r ^ 3) = x * y := by
      have := (div_eq_zero_iff.1 hrew).resolve_right (ne_of_gt hxyz_pos); linarith
    have hsq0 : z ^ 2 * (y * t ^ 3 + x * r ^ 3) ^ 2 - x ^ 2 * y ^ 2 = 0 := by
      have : (z * (y * t ^ 3 + x * r ^ 3)) ^ 2 = (x * y) ^ 2 := by rw [hnum0]
      linarith
    rw [hsos] at hsq0
    have hyt : (y * t - x * r) ^ 2 = 0 := (mul_eq_zero.1 hsq0).resolve_right (ne_of_gt hfac_pos)
    linarith [sq_eq_zero_iff.1 hyt]
  · intro heq
    have hsq0 : z ^ 2 * (y * t ^ 3 + x * r ^ 3) ^ 2 - x ^ 2 * y ^ 2 = 0 := by
      rw [hsos, show y * t - x * r = 0 by linarith]; ring
    have hnum0 : z * (y * t ^ 3 + x * r ^ 3) = x * y := by
      have h1 : (z * (y * t ^ 3 + x * r ^ 3)) ^ 2 = (x * y) ^ 2 := by linarith
      have h2 := congrArg Real.sqrt h1
      rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at h2
    have hrew : t ^ 3 * x⁻¹ + r ^ 3 * y⁻¹ - z⁻¹ = (z * (y * t ^ 3 + x * r ^ 3) - x * y) / (x * y * z) := by
      field_simp [ne_of_gt hx, ne_of_gt hy, ne_of_gt hz]
    rw [hnum0, sub_self, zero_div] at hrew
    linarith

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

private def lookup4 {α : Type} (t : TriNode α) (v : ℕ) : α :=
  let t1 := tget t (v % 3)
  let t2 := tget t1 ((v / 3) % 3)
  let t3 := tget t2 ((v / 9) % 3)
  tval (tget t3 ((v / 27) % 3))

private def lookup6 {α : Type} (t : TriNode α) (v : ℕ) : α :=
  let t1 := tget t (v % 3)
  let t2 := tget t1 ((v / 3) % 3)
  let t3 := tget t2 ((v / 9) % 3)
  let t4 := tget t3 ((v / 27) % 3)
  let t5 := tget t4 ((v / 81) % 3)
  tval (tget t5 ((v / 243) % 3))

private def all3 (f : ℕ → Bool) : Bool := f 0 && f 1 && f 2

private lemma all3_spec {f : ℕ → Bool} (h : all3 f = true) {d : ℕ} (hd : d < 3) : f d = true := by
  unfold all3 at h
  simp only [Bool.and_eq_true] at h
  match d with
  | 0 => exact h.1.1
  | 1 => exact h.1.2
  | 2 => exact h.2
  | _ + 3 => omega

private def all81 (f : ℕ → Bool) : Bool :=
  all3 fun d3 => all3 fun d2 => all3 fun d1 => all3 fun d0 =>
    f (d0 + 3 * (d1 + 3 * (d2 + 3 * d3)))

private lemma all81_spec {f : ℕ → Bool} (h : all81 f = true) {v : ℕ} (hv : v < 81) : f v = true := by
  have h3 := all3_spec h (d := v / 27) (by omega)
  have h2 := all3_spec h3 (d := (v / 9) % 3) (by omega)
  have h1 := all3_spec h2 (d := (v / 3) % 3) (by omega)
  have h0 := all3_spec h1 (d := v % 3) (by omega)
  have heq : v % 3 + 3 * ((v / 3) % 3 + 3 * ((v / 9) % 3 + 3 * (v / 27))) = v := by omega
  rwa [heq] at h0

private def all729 (f : ℕ → Bool) : Bool :=
  all3 fun d5 => all3 fun d4 => all3 fun d3 => all3 fun d2 => all3 fun d1 => all3 fun d0 =>
    f (d0 + 3 * (d1 + 3 * (d2 + 3 * (d3 + 3 * (d4 + 3 * d5)))))

private lemma all729_spec {f : ℕ → Bool} (h : all729 f = true) {v : ℕ} (hv : v < 729) : f v = true := by
  have h5 := all3_spec h (d := v / 243) (by omega)
  have h4 := all3_spec h5 (d := (v / 81) % 3) (by omega)
  have h3 := all3_spec h4 (d := (v / 27) % 3) (by omega)
  have h2 := all3_spec h3 (d := (v / 9) % 3) (by omega)
  have h1 := all3_spec h2 (d := (v / 3) % 3) (by omega)
  have h0 := all3_spec h1 (d := v % 3) (by omega)
  have heq : v % 3 + 3 * ((v / 3) % 3 + 3 * ((v / 9) % 3 + 3 *
      ((v / 27) % 3 + 3 * ((v / 81) % 3 + 3 * (v / 243))))) = v := by omega
  rwa [heq] at h0

private lemma rpow_le_rat_of_pow_le_b28 {x r : ℝ} {p q : ℕ} (hx : 0 ≤ x) (hr : 0 ≤ r)
    (hq : 0 < q) (hpow : x ^ p ≤ r ^ q) :
    x ^ ((p : ℝ) / (q : ℝ)) ≤ r := by
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have h1 : (x ^ ((p : ℝ) / (q : ℝ))) ^ (q : ℝ) ≤ r ^ (q : ℝ) := by
    rw [← Real.rpow_mul hx, div_mul_cancel₀ _ (ne_of_gt hqR), Real.rpow_natCast, Real.rpow_natCast]
    exact hpow
  have h2 := Real.rpow_le_rpow (Real.rpow_nonneg (Real.rpow_nonneg hx _) _) h1
    (le_of_lt (one_div_pos.2 hqR))
  rw [← Real.rpow_mul (Real.rpow_nonneg hx _), ← Real.rpow_mul hr,
    mul_one_div_cancel (ne_of_gt hqR), Real.rpow_one, Real.rpow_one] at h2
  exact h2

private lemma bernoulli_ge_b28 {R : ℝ} (hR : 1 ≤ R) (n : ℕ) :
    1 + (n : ℝ) * (R - 1) ≤ R ^ n := by
  induction n with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, Nat.cast_succ]
    have hmul : (1 + (r : ℝ) * (R - 1)) * R ≤ R ^ r * R :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    have hsq : 0 ≤ (r : ℝ) * (R - 1) ^ 2 := mul_nonneg (Nat.cast_nonneg r) (sq_nonneg _)
    linarith

private lemma pythag_rpow_cube_b28 {Q p : ℕ} (hQ : 0 < Q) (hp : p < Q) :
    let t : ℝ := ((Q * Q - p * p : ℕ) : ℝ) / ((Q * Q + p * p : ℕ) : ℝ)
    let r : ℝ := ((2 * p * Q : ℕ) : ℝ) / ((Q * Q + p * p : ℕ) : ℝ)
    0 ≤ t ^ 2 ∧ t ^ 2 ≤ 1 ∧ 1 - t ^ 2 = r ^ 2 ∧
    (t ^ 2) ^ (1 + (1 / 2 : ℝ)) = t ^ 3 ∧ (1 - t ^ 2) ^ (1 + (1 / 2 : ℝ)) = r ^ 3 := by
  dsimp only
  have hp2_le : p * p ≤ Q * Q := Nat.mul_le_mul (le_of_lt hp) (le_of_lt hp)
  have hden_pos : (0 : ℝ) < ((Q * Q + p * p : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < Q * Q + p * p by nlinarith)
  have ht_nn : 0 ≤ ((Q * Q - p * p : ℕ) : ℝ) / ((Q * Q + p * p : ℕ) : ℝ) := by positivity
  have hr_nn : 0 ≤ ((2 * p * Q : ℕ) : ℝ) / ((Q * Q + p * p : ℕ) : ℝ) := by positivity
  have hpyth : (((Q * Q - p * p : ℕ) : ℝ) / ((Q * Q + p * p : ℕ) : ℝ)) ^ 2 +
      (((2 * p * Q : ℕ) : ℝ) / ((Q * Q + p * p : ℕ) : ℝ)) ^ 2 = 1 := by
    rw [Nat.cast_sub hp2_le]
    push_cast
    have hden_ne : ((Q : ℝ) * Q + (p : ℝ) * p) ≠ 0 := by exact_mod_cast ne_of_gt hden_pos
    field_simp [hden_ne]
    ring
  have h1m : 1 - (((Q * Q - p * p : ℕ) : ℝ) / ((Q * Q + p * p : ℕ) : ℝ)) ^ 2 =
      (((2 * p * Q : ℕ) : ℝ) / ((Q * Q + p * p : ℕ) : ℝ)) ^ 2 := by linarith
  have hpow3 : ∀ x : ℝ, 0 ≤ x → (x ^ 2) ^ (1 + (1 / 2 : ℝ)) = x ^ 3 := by
    intro x hx
    rw [show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num, ← Real.rpow_natCast x 2,
      ← Real.rpow_mul hx, show (2 : ℕ) * ((3 : ℝ) / 2) = (3 : ℕ) by norm_num, Real.rpow_natCast]
  refine ⟨sq_nonneg _, by linarith [sq_nonneg (((2 * p * Q : ℕ) : ℝ) / ((Q * Q + p * p : ℕ) : ℝ))],
    h1m, hpow3 _ ht_nn, by rw [h1m]; exact hpow3 _ hr_nn⟩

/-- Ultra-compact `54`-state (`L = 4`) pure-`ℕ` Pythagorean `s = 1 / 2` certificate `(c, p)`
(`Q = 500`, `γ = 169 / 200 = 0.845`, `ρ = 9998 / 10000`). -/
private def cert4Pyth_tree : TriNode (ℕ × ℕ) :=
  (.node
    (.leaf (0, 0))
    (.node
      (.node (.node (.leaf (124635, 0)) (.leaf (142451, 0)) (.leaf (127260, 0))) (.node (.leaf (222273, 0)) (.leaf (227489, 0)) (.leaf (189617, 0))) (.node (.leaf (123642, 0)) (.leaf (114127, 0)) (.leaf (111681, 0))))
      (.node (.node (.leaf (75120, 0)) (.leaf (52914, 0)) (.leaf (65556, 0))) (.node (.leaf (320732, 0)) (.leaf (200472, 0)) (.leaf (118758, 0))) (.node (.leaf (285258, 0)) (.leaf (215692, 0)) (.leaf (353441, 0))))
      (.node (.node (.leaf (32009, 0)) (.leaf (23558, 0)) (.leaf (22097, 0))) (.node (.leaf (38617, 0)) (.leaf (56784, 0)) (.leaf (59686, 0))) (.node (.leaf (16654, 0)) (.leaf (11360, 0)) (.leaf (10000, 0)))))
    (.node
      (.node (.node (.leaf (295922, 295)) (.leaf (299441, 310)) (.leaf (319807, 337))) (.node (.leaf (262863, 160)) (.leaf (275621, 122)) (.leaf (259585, 209))) (.node (.leaf (459663, 249)) (.leaf (415880, 180)) (.leaf (466656, 312))))
      (.node (.node (.leaf (112415, 0)) (.leaf (88057, 0)) (.leaf (116305, 0))) (.node (.leaf (64663, 0)) (.leaf (51375, 0)) (.leaf (53333, 0))) (.node (.leaf (40033, 0)) (.leaf (47130, 0)) (.leaf (38209, 0))))
      (.node (.node (.leaf (163817, 334)) (.leaf (150994, 270)) (.leaf (134045, 268))) (.node (.leaf (430990, 387)) (.leaf (524259, 370)) (.leaf (615673, 404))) (.node (.leaf (528826, 419)) (.leaf (258036, 368)) (.leaf (367592, 421))))))

private def checkCert4Pyth : Bool :=
  all81 fun v =>
    if v % 3 = 0 then true
    else
      let h := half3 4 v
      let pa := parentAct3 4 v
      let ev := lookup4 cert4Pyth_tree v
      let eh := lookup4 cert4Pyth_tree h
      let ep := lookup4 cert4Pyth_tree pa
      let t_num := 250000 - eh.2 * eh.2
      let t_den := 250000 + eh.2 * eh.2
      let r_num := 1000 * ep.2
      let r_den := 250000 + ep.2 * ep.2
      decide (10000 ≤ ev.1) &&
      decide (ev.2 < 500) &&
      (if v % 9 = 2 || v % 9 = 8 then true else decide (ev.2 = 0)) &&
      decide ((3 * eh.1 * (t_num * t_num * t_num) * (r_den * r_den * r_den) * 13403 +
        ep.1 * (r_num * r_num * r_num) * (t_den * t_den * t_den) * 8426) * 10000 ≤
        3 * ev.1 * (t_den * t_den * t_den) * (r_den * r_den * r_den) * 10000 * 9998)

private lemma checkCert4Pyth_ok : checkCert4Pyth = true := by decide

private lemma pythag_cert_step_real_b28
    {ch cp cv tn td rn rd w2 w32 scale rho : ℕ}
    (htd : 0 < td) (hrd : 0 < rd) (hsc : 0 < scale)
    (hnat : (3 * ch * (tn * tn * tn) * (rd * rd * rd) * w2 +
        cp * (rn * rn * rn) * (td * td * td) * w32) * scale ≤
        3 * cv * (td * td * td) * (rd * rd * rd) * scale * rho) :
    (ch : ℝ) * ((tn : ℝ) / (td : ℝ)) ^ 3 * ((w2 : ℝ) / (scale : ℝ)) +
      (1 / 3 : ℝ) * (cp : ℝ) * ((rn : ℝ) / (rd : ℝ)) ^ 3 * ((w32 : ℝ) / (scale : ℝ)) ≤
      ((rho : ℝ) / (scale : ℝ)) * (cv : ℝ) := by
  have htdR : (0 : ℝ) < (td : ℝ) := by exact_mod_cast htd
  have hrdR : (0 : ℝ) < (rd : ℝ) := by exact_mod_cast hrd
  have hscR : (0 : ℝ) < (scale : ℝ) := by exact_mod_cast hsc
  have hmul_pos : 0 < 3 * (td : ℝ) ^ 3 * (rd : ℝ) ^ 3 * (scale : ℝ) * (scale : ℝ) := by positivity
  have hreal :
      (((3 * ch * (tn * tn * tn) * (rd * rd * rd) * w2 +
        cp * (rn * rn * rn) * (td * td * td) * w32) * scale : ℕ) : ℝ) ≤
      ((3 * cv * (td * td * td) * (rd * rd * rd) * scale * rho : ℕ) : ℝ) :=
    Nat.cast_le.2 hnat
  push_cast at hreal
  refine le_of_mul_le_mul_right ?_ hmul_pos
  have hlhs :
      ((ch : ℝ) * ((tn : ℝ) / (td : ℝ)) ^ 3 * ((w2 : ℝ) / (scale : ℝ)) +
        (1 / 3 : ℝ) * (cp : ℝ) * ((rn : ℝ) / (rd : ℝ)) ^ 3 * ((w32 : ℝ) / (scale : ℝ))) *
        (3 * (td : ℝ) ^ 3 * (rd : ℝ) ^ 3 * (scale : ℝ) * (scale : ℝ)) =
      (3 * (ch : ℝ) * ((tn : ℝ) * tn * tn) * ((rd : ℝ) * rd * rd) * (w2 : ℝ) +
        (cp : ℝ) * ((rn : ℝ) * rn * rn) * ((td : ℝ) * td * td) * (w32 : ℝ)) * (scale : ℝ) := by
    field_simp [ne_of_gt htdR, ne_of_gt hrdR, ne_of_gt hscR]
  have hrhs :
      (((rho : ℝ) / (scale : ℝ)) * (cv : ℝ)) *
        (3 * (td : ℝ) ^ 3 * (rd : ℝ) ^ 3 * (scale : ℝ) * (scale : ℝ)) =
      3 * (cv : ℝ) * ((td : ℝ) * td * td) * ((rd : ℝ) * rd * rd) * (scale : ℝ) * (rho : ℝ) := by
    field_simp [ne_of_gt hscR]
  rw [hlhs, hrhs]
  exact hreal

private lemma pow_bound_845_w2_b28 : (2 : ℕ) ^ 169 * (10000 ^ 200) ^ 2 ≤ (13403 ^ 200) ^ 2 := by decide

private lemma pow_bound_845_w32_b28 : (2 : ℕ) ^ 169 * (10000 ^ 200) ^ 2 ≤ 3 ^ 169 * (8426 ^ 200) ^ 2 := by decide

/-- Compact `486`-state (`L = 6`) pure-`ℕ` Pythagorean `s = 1 / 2` certificate `(c, p)`
(`Q = 1000`, `γ = 9 / 10 = 0.900`, `ρ = 99995 / 100000`). -/
private def cert6Pyth_tree : TriNode (ℕ × ℕ) :=
  (.node
    (.leaf (0, 0))
    (.node
      (.node
        (.node
          (.node (.node (.leaf (2277229, 0)) (.leaf (2390056, 0)) (.leaf (2406696, 0))) (.node (.leaf (2920262, 0)) (.leaf (3130249, 0)) (.leaf (2969288, 0))) (.node (.leaf (1765843, 0)) (.leaf (1689215, 0)) (.leaf (1665459, 0))))
          (.node (.node (.leaf (3631628, 0)) (.leaf (4408382, 0)) (.leaf (3786836, 0))) (.node (.leaf (3695598, 0)) (.leaf (3651653, 0)) (.leaf (3622576, 0))) (.node (.leaf (4673960, 0)) (.leaf (5743207, 0)) (.leaf (4745707, 0))))
          (.node (.node (.leaf (1615379, 0)) (.leaf (1894981, 0)) (.leaf (1701152, 0))) (.node (.leaf (1529092, 0)) (.leaf (1629775, 0)) (.leaf (1421359, 0))) (.node (.leaf (1736297, 0)) (.leaf (1608576, 0)) (.leaf (1723549, 0)))))
        (.node
          (.node (.node (.leaf (5984737, 0)) (.leaf (6790857, 0)) (.leaf (6631556, 0))) (.node (.leaf (9128602, 0)) (.leaf (8985630, 0)) (.leaf (8189791, 0))) (.node (.leaf (5847629, 0)) (.leaf (5503130, 0)) (.leaf (6087674, 0))))
          (.node (.node (.leaf (4044237, 0)) (.leaf (3968504, 0)) (.leaf (3975829, 0))) (.node (.leaf (5499950, 0)) (.leaf (5916990, 0)) (.leaf (6838144, 0))) (.node (.leaf (4684779, 0)) (.leaf (5528543, 0)) (.leaf (5096386, 0))))
          (.node (.node (.leaf (3300622, 0)) (.leaf (3465666, 0)) (.leaf (3373765, 0))) (.node (.leaf (3817702, 0)) (.leaf (3847580, 0)) (.leaf (3907785, 0))) (.node (.leaf (4343653, 0)) (.leaf (3966596, 0)) (.leaf (4169870, 0)))))
        (.node
          (.node (.node (.leaf (2196342, 0)) (.leaf (2424852, 0)) (.leaf (2369130, 0))) (.node (.leaf (1591937, 0)) (.leaf (1641262, 0)) (.leaf (1703428, 0))) (.node (.leaf (1885016, 0)) (.leaf (1739484, 0)) (.leaf (1824708, 0))))
          (.node (.node (.leaf (1904471, 0)) (.leaf (1826457, 0)) (.leaf (1981572, 0))) (.node (.leaf (1806984, 0)) (.leaf (1685490, 0)) (.leaf (1718167, 0))) (.node (.leaf (2059079, 0)) (.leaf (1937764, 0)) (.leaf (1908036, 0))))
          (.node (.node (.leaf (1480878, 0)) (.leaf (1534430, 0)) (.leaf (1471118, 0))) (.node (.leaf (1850066, 0)) (.leaf (1771767, 0)) (.leaf (1891831, 0))) (.node (.leaf (1630256, 0)) (.leaf (1582452, 0)) (.leaf (1536550, 0))))))
      (.node
        (.node
          (.node (.node (.leaf (2205765, 0)) (.leaf (1907655, 0)) (.leaf (3464610, 0))) (.node (.leaf (1440914, 0)) (.leaf (1441244, 0)) (.leaf (1115574, 0))) (.node (.leaf (1836003, 0)) (.leaf (2089003, 0)) (.leaf (1642513, 0))))
          (.node (.node (.leaf (1232481, 0)) (.leaf (929071, 0)) (.leaf (1093807, 0))) (.node (.leaf (1221214, 0)) (.leaf (740992, 0)) (.leaf (1097957, 0))) (.node (.leaf (1980765, 0)) (.leaf (2288323, 0)) (.leaf (1686760, 0))))
          (.node (.node (.leaf (625292, 0)) (.leaf (804290, 0)) (.leaf (782758, 0))) (.node (.leaf (753512, 0)) (.leaf (806224, 0)) (.leaf (778355, 0))) (.node (.leaf (1079828, 0)) (.leaf (989511, 0)) (.leaf (867710, 0)))))
        (.node
          (.node (.node (.leaf (5289118, 0)) (.leaf (6721418, 0)) (.leaf (6703908, 0))) (.node (.leaf (8328959, 0)) (.leaf (9797853, 0)) (.leaf (6519669, 0))) (.node (.leaf (11588061, 0)) (.leaf (10874511, 0)) (.leaf (11924185, 0))))
          (.node (.node (.leaf (2811472, 0)) (.leaf (3340887, 0)) (.leaf (2325964, 0))) (.node (.leaf (12478079, 0)) (.leaf (7754672, 0)) (.leaf (4572598, 0))) (.node (.leaf (8847068, 0)) (.leaf (15065680, 0)) (.leaf (11019252, 0))))
          (.node (.node (.leaf (3507682, 0)) (.leaf (2226726, 0)) (.leaf (3583282, 0))) (.node (.leaf (2034682, 0)) (.leaf (1462434, 0)) (.leaf (1429044, 0))) (.node (.leaf (1647964, 0)) (.leaf (2526773, 0)) (.leaf (1921754, 0)))))
        (.node
          (.node (.node (.leaf (4224491, 0)) (.leaf (4317775, 0)) (.leaf (3462644, 0))) (.node (.leaf (7960911, 0)) (.leaf (7381559, 0)) (.leaf (7397871, 0))) (.node (.leaf (5239152, 0)) (.leaf (4439836, 0)) (.leaf (6139394, 0))))
          (.node (.node (.leaf (4499731, 0)) (.leaf (3853796, 0)) (.leaf (4017852, 0))) (.node (.leaf (4219137, 0)) (.leaf (3595417, 0)) (.leaf (3200413, 0))) (.node (.leaf (5519251, 0)) (.leaf (3750620, 0)) (.leaf (3967975, 0))))
          (.node (.node (.leaf (9570118, 0)) (.leaf (10502034, 0)) (.leaf (9251708, 0))) (.node (.leaf (6745532, 0)) (.leaf (6591915, 0)) (.leaf (6654008, 0))) (.node (.leaf (7264413, 0)) (.leaf (7348181, 0)) (.leaf (8019544, 0))))))
      (.node
        (.node
          (.node (.node (.leaf (542239, 0)) (.leaf (958421, 0)) (.leaf (625399, 0))) (.node (.leaf (668710, 0)) (.leaf (653130, 0)) (.leaf (692256, 0))) (.node (.leaf (876481, 0)) (.leaf (838039, 0)) (.leaf (1410937, 0))))
          (.node (.node (.leaf (268276, 0)) (.leaf (322221, 0)) (.leaf (210553, 0))) (.node (.leaf (209912, 0)) (.leaf (271514, 0)) (.leaf (278344, 0))) (.node (.leaf (233354, 0)) (.leaf (383164, 0)) (.leaf (279311, 0))))
          (.node (.node (.leaf (380368, 0)) (.leaf (389284, 0)) (.leaf (319916, 0))) (.node (.leaf (621002, 0)) (.leaf (594734, 0)) (.leaf (707244, 0))) (.node (.leaf (279544, 0)) (.leaf (238487, 0)) (.leaf (225759, 0)))))
        (.node
          (.node (.node (.leaf (433909, 0)) (.leaf (522339, 0)) (.leaf (473099, 0))) (.node (.leaf (690416, 0)) (.leaf (722674, 0)) (.leaf (674407, 0))) (.node (.leaf (752065, 0)) (.leaf (845177, 0)) (.leaf (643152, 0))))
          (.node (.node (.leaf (1032510, 0)) (.leaf (847929, 0)) (.leaf (1161126, 0))) (.node (.leaf (1390293, 0)) (.leaf (1043730, 0)) (.leaf (1475646, 0))) (.node (.leaf (2098941, 0)) (.leaf (2022338, 0)) (.leaf (1595930, 0))))
          (.node (.node (.leaf (524606, 0)) (.leaf (528531, 0)) (.leaf (565184, 0))) (.node (.leaf (1625133, 0)) (.leaf (908134, 0)) (.leaf (1131583, 0))) (.node (.leaf (727247, 0)) (.leaf (1179332, 0)) (.leaf (947784, 0)))))
        (.node
          (.node (.node (.leaf (174872, 0)) (.leaf (201300, 0)) (.leaf (234608, 0))) (.node (.leaf (184192, 0)) (.leaf (229855, 0)) (.leaf (262168, 0))) (.node (.leaf (286299, 0)) (.leaf (408734, 0)) (.leaf (378878, 0))))
          (.node (.node (.leaf (333671, 0)) (.leaf (268672, 0)) (.leaf (252743, 0))) (.node (.leaf (275733, 0)) (.leaf (234422, 0)) (.leaf (192623, 0))) (.node (.leaf (242280, 0)) (.leaf (177184, 0)) (.leaf (194692, 0))))
          (.node (.node (.leaf (198070, 0)) (.leaf (164148, 0)) (.leaf (169377, 0))) (.node (.leaf (264191, 0)) (.leaf (241814, 0)) (.leaf (199862, 0))) (.node (.leaf (150208, 0)) (.leaf (124594, 0)) (.leaf (100000, 0)))))))
    (.node
      (.node
        (.node
          (.node (.node (.leaf (6128982, 579)) (.leaf (6305855, 466)) (.leaf (6283122, 623))) (.node (.leaf (4750677, 554)) (.leaf (4855362, 586)) (.leaf (4718222, 520))) (.node (.leaf (7269001, 657)) (.leaf (7335980, 658)) (.leaf (7555877, 729))))
          (.node (.node (.leaf (4572523, 694)) (.leaf (4434974, 645)) (.leaf (4287794, 636))) (.node (.leaf (4597538, 576)) (.leaf (4714717, 617)) (.leaf (4979518, 601))) (.node (.leaf (4251867, 638)) (.leaf (4426354, 656)) (.leaf (4408938, 649))))
          (.node (.node (.leaf (8823900, 655)) (.leaf (9035939, 675)) (.leaf (9885068, 752))) (.node (.leaf (11947930, 772)) (.leaf (10487172, 701)) (.leaf (10585190, 726))) (.node (.leaf (8556694, 594)) (.leaf (8456934, 625)) (.leaf (8496659, 664)))))
        (.node
          (.node (.node (.leaf (4319956, 389)) (.leaf (4485936, 469)) (.leaf (4364597, 383))) (.node (.leaf (4434635, 320)) (.leaf (4539967, 257)) (.leaf (4328056, 380))) (.node (.leaf (4944638, 245)) (.leaf (5110372, 215)) (.leaf (4904024, 241))))
          (.node (.node (.leaf (5987197, 213)) (.leaf (6223253, 246)) (.leaf (6299378, 175))) (.node (.leaf (4642447, 246)) (.leaf (4841266, 203)) (.leaf (4758877, 248))) (.node (.leaf (4515224, 256)) (.leaf (4667538, 255)) (.leaf (4582609, 256))))
          (.node (.node (.leaf (4990896, 433)) (.leaf (5097865, 538)) (.leaf (5154922, 496))) (.node (.leaf (4231070, 416)) (.leaf (4217736, 357)) (.leaf (4304230, 404))) (.node (.leaf (4510931, 460)) (.leaf (4576239, 313)) (.leaf (4448221, 436)))))
        (.node
          (.node (.node (.leaf (13228685, 627)) (.leaf (14112341, 675)) (.leaf (14329971, 601))) (.node (.leaf (12679539, 445)) (.leaf (13150179, 384)) (.leaf (13478118, 282))) (.node (.leaf (18068985, 506)) (.leaf (16786422, 374)) (.leaf (17873664, 631))))
          (.node (.node (.leaf (9060299, 363)) (.leaf (9019481, 441)) (.leaf (9142549, 308))) (.node (.leaf (8358374, 414)) (.leaf (8458298, 493)) (.leaf (8583849, 420))) (.node (.leaf (9210682, 284)) (.leaf (9725801, 274)) (.leaf (9488386, 254))))
          (.node (.node (.leaf (9793785, 591)) (.leaf (9700329, 649)) (.leaf (9690321, 645))) (.node (.leaf (11900124, 683)) (.leaf (10747411, 562)) (.leaf (11309730, 564))) (.node (.leaf (12128760, 622)) (.leaf (13956941, 728)) (.leaf (12698502, 684))))))
      (.node
        (.node
          (.node (.node (.leaf (2609417, 0)) (.leaf (3082876, 0)) (.leaf (3199482, 0))) (.node (.leaf (2430282, 0)) (.leaf (2605990, 0)) (.leaf (2178115, 0))) (.node (.leaf (4377825, 0)) (.leaf (4482478, 0)) (.leaf (3795286, 0))))
          (.node (.node (.leaf (1167216, 0)) (.leaf (1220755, 0)) (.leaf (1288025, 0))) (.node (.leaf (1827036, 0)) (.leaf (1699830, 0)) (.leaf (1551038, 0))) (.node (.leaf (1638229, 0)) (.leaf (1616359, 0)) (.leaf (1682298, 0))))
          (.node (.node (.leaf (2243756, 0)) (.leaf (3223289, 0)) (.leaf (2549022, 0))) (.node (.leaf (1522809, 0)) (.leaf (1578245, 0)) (.leaf (1528171, 0))) (.node (.leaf (2581247, 0)) (.leaf (1963628, 0)) (.leaf (2264916, 0)))))
        (.node
          (.node (.node (.leaf (1502990, 0)) (.leaf (1616600, 0)) (.leaf (2071559, 0))) (.node (.leaf (2095601, 0)) (.leaf (2148118, 0)) (.leaf (2878269, 0))) (.node (.leaf (1530265, 0)) (.leaf (1562431, 0)) (.leaf (1508980, 0))))
          (.node (.node (.leaf (1213703, 0)) (.leaf (1249590, 0)) (.leaf (1367410, 0))) (.node (.leaf (936632, 0)) (.leaf (854044, 0)) (.leaf (948812, 0))) (.node (.leaf (660868, 0)) (.leaf (716958, 0)) (.leaf (643479, 0))))
          (.node (.node (.leaf (592972, 0)) (.leaf (514113, 0)) (.leaf (666670, 0))) (.node (.leaf (798513, 0)) (.leaf (593849, 0)) (.leaf (656633, 0))) (.node (.leaf (521960, 0)) (.leaf (615449, 0)) (.leaf (606118, 0)))))
        (.node
          (.node (.node (.leaf (699484, 0)) (.leaf (755920, 0)) (.leaf (642379, 0))) (.node (.leaf (824296, 0)) (.leaf (713736, 0)) (.leaf (735497, 0))) (.node (.leaf (589013, 0)) (.leaf (677944, 0)) (.leaf (612931, 0))))
          (.node (.node (.leaf (517669, 0)) (.leaf (599278, 0)) (.leaf (553774, 0))) (.node (.leaf (1010632, 0)) (.leaf (843366, 0)) (.leaf (969844, 0))) (.node (.leaf (591528, 0)) (.leaf (698055, 0)) (.leaf (653910, 0))))
          (.node (.node (.leaf (657096, 0)) (.leaf (687667, 0)) (.leaf (599782, 0))) (.node (.leaf (518165, 0)) (.leaf (478967, 0)) (.leaf (471822, 0))) (.node (.leaf (473964, 0)) (.leaf (508955, 0)) (.leaf (440364, 0))))))
      (.node
        (.node
          (.node (.node (.leaf (4794749, 754)) (.leaf (6514528, 758)) (.leaf (4387485, 706))) (.node (.leaf (4581006, 668)) (.leaf (4235369, 696)) (.leaf (3971030, 628))) (.node (.leaf (3195679, 646)) (.leaf (2751214, 642)) (.leaf (3196130, 664))))
          (.node (.node (.leaf (1996879, 598)) (.leaf (1924866, 577)) (.leaf (1958806, 594))) (.node (.leaf (1708378, 601)) (.leaf (1923501, 531)) (.leaf (1952917, 470))) (.node (.leaf (2404258, 594)) (.leaf (2527644, 438)) (.leaf (2237858, 519))))
          (.node (.node (.leaf (2615466, 522)) (.leaf (2426016, 492)) (.leaf (2200960, 597))) (.node (.leaf (4297797, 674)) (.leaf (3877625, 613)) (.leaf (3475969, 571))) (.node (.leaf (2640566, 426)) (.leaf (2472178, 401)) (.leaf (1984509, 454)))))
        (.node
          (.node (.node (.leaf (7997881, 775)) (.leaf (8849979, 808)) (.leaf (7458244, 750))) (.node (.leaf (9827479, 818)) (.leaf (9169158, 792)) (.leaf (8945031, 754))) (.node (.leaf (8814879, 796)) (.leaf (11231105, 843)) (.leaf (9111821, 795))))
          (.node (.node (.leaf (9600822, 745)) (.leaf (8560020, 730)) (.leaf (9728262, 750))) (.node (.leaf (10618301, 699)) (.leaf (11710291, 799)) (.leaf (12940163, 780))) (.node (.leaf (16038762, 790)) (.leaf (15269562, 778)) (.leaf (15247277, 699))))
          (.node (.node (.leaf (14926954, 786)) (.leaf (15136818, 768)) (.leaf (15011783, 793))) (.node (.leaf (19493392, 836)) (.leaf (19058394, 838)) (.leaf (20766534, 868))) (.node (.leaf (16299476, 848)) (.leaf (16185036, 830)) (.leaf (17216662, 857)))))
        (.node
          (.node (.node (.leaf (12024881, 794)) (.leaf (13957705, 834)) (.leaf (13981626, 827))) (.node (.leaf (22055299, 860)) (.leaf (23030119, 887)) (.leaf (23489317, 901))) (.node (.leaf (17040832, 851)) (.leaf (14569059, 825)) (.leaf (19047571, 880))))
          (.node (.node (.leaf (3660364, 746)) (.leaf (4442143, 720)) (.leaf (3614747, 718))) (.node (.leaf (6668983, 805)) (.leaf (6772265, 826)) (.leaf (4918998, 764))) (.node (.leaf (4991927, 713)) (.leaf (3791337, 750)) (.leaf (4165377, 709))))
          (.node (.node (.leaf (6559714, 780)) (.leaf (5896436, 816)) (.leaf (7282979, 799))) (.node (.leaf (26307619, 905)) (.leaf (17812025, 867)) (.leaf (20779568, 893))) (.node (.leaf (21036422, 890)) (.leaf (10236303, 841)) (.leaf (14583512, 904))))))))

private def checkCert6Pyth : Bool :=
  all729 fun v =>
    if v % 3 = 0 then true
    else
      let h := half3 6 v
      let pa := parentAct3 6 v
      let ev := lookup6 cert6Pyth_tree v
      let eh := lookup6 cert6Pyth_tree h
      let ep := lookup6 cert6Pyth_tree pa
      let t_num := 1000000 - eh.2 * eh.2
      let t_den := 1000000 + eh.2 * eh.2
      let r_num := 2000 * ep.2
      let r_den := 1000000 + ep.2 * ep.2
      decide (100000 ≤ ev.1) &&
      decide (ev.2 < 1000) &&
      (if v % 9 = 2 || v % 9 = 8 then true else decide (ev.2 = 0)) &&
      decide ((3 * eh.1 * (t_num * t_num * t_num) * (r_den * r_den * r_den) * 136605 +
        ep.1 * (r_num * r_num * r_num) * (t_den * t_den * t_den) * 83322) * 100000 ≤
        3 * ev.1 * (t_den * t_den * t_den) * (r_den * r_den * r_den) * 100000 * 99995)

private lemma checkCert6Pyth_ok : checkCert6Pyth = true := by decide

private lemma pow_bound_900_w2_b28 : (2 : ℕ) ^ 9 * 100000 ^ 20 ≤ 136605 ^ 20 := by decide

private lemma pow_bound_900_w32_b28 : (2 : ℕ) ^ 9 * 100000 ^ 20 ≤ 3 ^ 9 * 83322 ^ 20 := by decide

/-- **Theorem 4B (`[LN3D]` — Ultra-Compact `54`-State Pure-Integer Pythagorean Shattering of
Krasikov–Lagarias `0.84` at `γ = 169 / 200 = 0.845`, `L = 4`, `s = 1 / 2`)**:
In JUST **`54` pure integers** (`3×` smaller than `L = 5`!), proves unconditional exponential
`L^q` blowup `C ^ (q - 1) * ((10000 / 9998) ^ (q - 1)) ^ (k - 4) ≤ kappaQ k q p` for EVERY
`k ≥ 4`, EVERY `q > 1`, and EVERY `KLFeasible3 k (169 / 200) p`! -/
theorem formal_shattering_kl84_at_845_via_54_int_pythagorean_cert :
    ∃ C : ℝ, 0 < C ∧
      (∀ (k : ℕ) (q : ℝ) (p : ℕ → ℝ), 4 ≤ k → 1 < q → KLFeasible3 k (169 / 200) p →
        C ^ (q - 1) * (((10000 : ℝ) / 9998) ^ (q - 1)) ^ (k - 4) ≤ kappaQ k q p) ∧
      (∀ (q M : ℝ), 1 < q → ∃ K0 : ℕ, ∀ (k : ℕ) (p : ℕ → ℝ),
        K0 ≤ k → KLFeasible3 k (169 / 200) p → M < kappaQ k q p) := by
  have hw2 : (2 : ℝ) ^ ((1 / 2 : ℝ) * (169 / 200 : ℝ)) ≤ (13403 : ℝ) / 10000 := by
    have hexp : (1 / 2 : ℝ) * (169 / 200 : ℝ) = (169 : ℕ) / (400 : ℕ) := by norm_num
    rw [hexp]
    refine rpow_le_rat_of_pow_le_b28 (by norm_num) (by norm_num) (by omega) ?_
    rw [div_pow, le_div_iff₀ (by positivity)]
    have h400a : (10000 : ℝ) ^ 400 = ((10000 : ℝ) ^ 200) ^ 2 := by rw [← pow_mul]
    have h400b : (13403 : ℝ) ^ 400 = ((13403 : ℝ) ^ 200) ^ 2 := by rw [← pow_mul]
    rw [h400a, h400b]
    exact_mod_cast pow_bound_845_w2_b28
  have hw32 : ((2 : ℝ) / 3) ^ ((1 / 2 : ℝ) * (169 / 200 : ℝ)) ≤ (8426 : ℝ) / 10000 := by
    have hexp : (1 / 2 : ℝ) * (169 / 200 : ℝ) = (169 : ℕ) / (400 : ℕ) := by norm_num
    rw [hexp]
    refine rpow_le_rat_of_pow_le_b28 (by norm_num) (by norm_num) (by omega) ?_
    rw [div_pow, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    have h400a : (10000 : ℝ) ^ 400 = ((10000 : ℝ) ^ 200) ^ 2 := by rw [← pow_mul]
    have h400b : (8426 : ℝ) ^ 400 = ((8426 : ℝ) ^ 200) ^ 2 := by rw [← pow_mul]
    rw [h400a, h400b, mul_comm (((8426 : ℝ) ^ 200) ^ 2)]
    exact_mod_cast pow_bound_845_w32_b28
  let c : ℕ → ℝ := fun u => ((lookup4 cert4Pyth_tree u).1 : ℝ)
  let t : ℕ → ℝ := fun u =>
    let p := (lookup4 cert4Pyth_tree u).2
    ((250000 - p * p : ℕ) : ℝ) / ((250000 + p * p : ℕ) : ℝ)
  let r : ℕ → ℝ := fun u =>
    let p := (lookup4 cert4Pyth_tree u).2
    ((1000 * p : ℕ) : ℝ) / ((250000 + p * p : ℕ) : ℝ)
  let θ : ℕ → ℝ := fun u => (t u) ^ 2
  have hall : ∀ v ∈ U3 4,
      10000 ≤ (lookup4 cert4Pyth_tree v).1 ∧
      (lookup4 cert4Pyth_tree v).2 < 500 ∧
      (¬ (v % 9 = 2 ∨ v % 9 = 8) → (lookup4 cert4Pyth_tree v).2 = 0) ∧
      (3 * (lookup4 cert4Pyth_tree (half3 4 v)).1 *
          ((250000 - (lookup4 cert4Pyth_tree (half3 4 v)).2 * (lookup4 cert4Pyth_tree (half3 4 v)).2) *
           (250000 - (lookup4 cert4Pyth_tree (half3 4 v)).2 * (lookup4 cert4Pyth_tree (half3 4 v)).2) *
           (250000 - (lookup4 cert4Pyth_tree (half3 4 v)).2 * (lookup4 cert4Pyth_tree (half3 4 v)).2)) *
          ((250000 + (lookup4 cert4Pyth_tree (parentAct3 4 v)).2 * (lookup4 cert4Pyth_tree (parentAct3 4 v)).2) *
           (250000 + (lookup4 cert4Pyth_tree (parentAct3 4 v)).2 * (lookup4 cert4Pyth_tree (parentAct3 4 v)).2) *
           (250000 + (lookup4 cert4Pyth_tree (parentAct3 4 v)).2 * (lookup4 cert4Pyth_tree (parentAct3 4 v)).2)) * 13403 +
        (lookup4 cert4Pyth_tree (parentAct3 4 v)).1 *
          ((1000 * (lookup4 cert4Pyth_tree (parentAct3 4 v)).2) *
           (1000 * (lookup4 cert4Pyth_tree (parentAct3 4 v)).2) *
           (1000 * (lookup4 cert4Pyth_tree (parentAct3 4 v)).2)) *
          ((250000 + (lookup4 cert4Pyth_tree (half3 4 v)).2 * (lookup4 cert4Pyth_tree (half3 4 v)).2) *
           (250000 + (lookup4 cert4Pyth_tree (half3 4 v)).2 * (lookup4 cert4Pyth_tree (half3 4 v)).2) *
           (250000 + (lookup4 cert4Pyth_tree (half3 4 v)).2 * (lookup4 cert4Pyth_tree (half3 4 v)).2)) * 8426) * 10000 ≤
        3 * (lookup4 cert4Pyth_tree v).1 *
          ((250000 + (lookup4 cert4Pyth_tree (half3 4 v)).2 * (lookup4 cert4Pyth_tree (half3 4 v)).2) *
           (250000 + (lookup4 cert4Pyth_tree (half3 4 v)).2 * (lookup4 cert4Pyth_tree (half3 4 v)).2) *
           (250000 + (lookup4 cert4Pyth_tree (half3 4 v)).2 * (lookup4 cert4Pyth_tree (half3 4 v)).2)) *
          ((250000 + (lookup4 cert4Pyth_tree (parentAct3 4 v)).2 * (lookup4 cert4Pyth_tree (parentAct3 4 v)).2) *
           (250000 + (lookup4 cert4Pyth_tree (parentAct3 4 v)).2 * (lookup4 cert4Pyth_tree (parentAct3 4 v)).2) *
           (250000 + (lookup4 cert4Pyth_tree (parentAct3 4 v)).2 * (lookup4 cert4Pyth_tree (parentAct3 4 v)).2)) *
          10000 * 9998 := by
    intro v hv
    have hv' := mem_U3_iff_b28.1 hv
    have hlt : v < 81 := by simpa using hv'.1
    have hstep := all81_spec checkCert4Pyth_ok hlt
    dsimp only at hstep
    have hne0 : v % 3 ≠ 0 := hv'.2
    simp only [hne0, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hstep
    rcases hstep with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    refine ⟨h1, h2, ?_, h4⟩
    intro hnot
    have hnot2 : ¬ (v % 9 = 2) := fun h => hnot (Or.inl h)
    have hnot8 : ¬ (v % 9 = 8) := fun h => hnot (Or.inr h)
    simp only [hnot2, hnot8, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
      decide_eq_true_eq] at h3
    exact h3
  have hcert : ∀ v ∈ U3 4,
      c (half3 4 v) * (θ (half3 4 v)) ^ (1 + (1 / 2 : ℝ)) *
          (2 : ℝ) ^ ((1 / 2 : ℝ) * (169 / 200 : ℝ)) +
        (1 / 3 : ℝ) * c (parentAct3 4 v) * (1 - θ (parentAct3 4 v)) ^ (1 + (1 / 2 : ℝ)) *
          ((2 : ℝ) / 3) ^ ((1 / 2 : ℝ) * (169 / 200 : ℝ)) ≤
        ((9998 : ℝ) / 10000) * c v := by
    intro v hv
    have hvall := hall v hv
    have hh_mem : half3 4 v ∈ U3 4 := mem_U3_half3_b28 (by omega) hv
    have hp_mem : parentAct3 4 v ∈ U3 4 := (Finset.mem_filter.1 (parentAct3_mem_Act3_b28 (by omega) hv)).1
    have hpy_h := pythag_rpow_cube_b28 (Q := 500) (by omega) (hall _ hh_mem).2.1
    have hpy_p := pythag_rpow_cube_b28 (Q := 500) (by omega) (hall _ hp_mem).2.1
    have hth_eq : (θ (half3 4 v)) ^ (1 + (1 / 2 : ℝ)) = (t (half3 4 v)) ^ 3 := by
      simpa only [θ, t, show 500 * 500 = 250000 by norm_num] using hpy_h.2.2.2.1
    have htp_eq : (1 - θ (parentAct3 4 v)) ^ (1 + (1 / 2 : ℝ)) = (r (parentAct3 4 v)) ^ 3 := by
      have h2p : 2 * (lookup4 cert4Pyth_tree (parentAct3 4 v)).2 * 500 =
          1000 * (lookup4 cert4Pyth_tree (parentAct3 4 v)).2 := by ring
      simpa only [θ, t, r, show 500 * 500 = 250000 by norm_num, h2p] using hpy_p.2.2.2.2
    rw [hth_eq, htp_eq]
    have hch_nn : 0 ≤ c (half3 4 v) := Nat.cast_nonneg _
    have hcp_nn : 0 ≤ c (parentAct3 4 v) := Nat.cast_nonneg _
    have ht_nn : 0 ≤ t (half3 4 v) := by dsimp only [t]; positivity
    have hr_nn : 0 ≤ r (parentAct3 4 v) := by dsimp only [r]; positivity
    have h1 : c (half3 4 v) * (t (half3 4 v)) ^ 3 * (2 : ℝ) ^ ((1 / 2 : ℝ) * (169 / 200 : ℝ)) ≤
        c (half3 4 v) * (t (half3 4 v)) ^ 3 * ((13403 : ℝ) / 10000) :=
      mul_le_mul_of_nonneg_left hw2 (mul_nonneg hch_nn (pow_nonneg ht_nn 3))
    have h2 : (1 / 3 : ℝ) * c (parentAct3 4 v) * (r (parentAct3 4 v)) ^ 3 *
          ((2 : ℝ) / 3) ^ ((1 / 2 : ℝ) * (169 / 200 : ℝ)) ≤
        (1 / 3 : ℝ) * c (parentAct3 4 v) * (r (parentAct3 4 v)) ^ 3 * ((8426 : ℝ) / 10000) :=
      mul_le_mul_of_nonneg_left hw32 (mul_nonneg (mul_nonneg (by norm_num) hcp_nn) (pow_nonneg hr_nn 3))
    have hstep : c (half3 4 v) * (t (half3 4 v)) ^ 3 * ((13403 : ℝ) / 10000) +
        (1 / 3 : ℝ) * c (parentAct3 4 v) * (r (parentAct3 4 v)) ^ 3 * ((8426 : ℝ) / 10000) ≤
        ((9998 : ℝ) / 10000) * c v := by
      simpa only [c, t, r, Nat.cast_ofNat] using
        pythag_cert_step_real_b28 (by omega) (by omega) (by omega) hvall.2.2.2
    linarith
  have hmain := general_all_s_power_mean_bellman_contraction_and_ordering_continuum.2.2.1
    (L := 4) (by omega) (169 / 200) (1 / 2) (9998 / 10000) 10000
    (by norm_num) (by norm_num) (by norm_num)
    (c := c) (θ := θ)
    (fun v hv => by dsimp only [c]; exact_mod_cast (hall v hv).1)
    (fun u hu => by
      have hpy := pythag_rpow_cube_b28 (Q := 500) (by omega) (hall u hu).2.1
      simpa only [θ, t, show 500 * 500 = 250000 by norm_num] using ⟨hpy.1, hpy.2.1⟩)
    (fun u hu hnot => by
      dsimp only [θ, t]
      rw [(hall u hu).2.2.1 hnot]
      norm_num)
    hcert
  dsimp only at hmain
  set Φ4 := (1 / ((U3 4).card : ℝ)) * ∑ u ∈ U3 4, c u * (gVec 4 (169 / 200) u) ^ (-(1 / 2 : ℝ))
  have hCpos : 0 < (10000 : ℝ) / Φ4 := div_pos (by norm_num) hmain.1
  have hbound : ∀ (k : ℕ) (q : ℝ) (p : ℕ → ℝ), 4 ≤ k → 1 < q → KLFeasible3 k (169 / 200) p →
      ((10000 : ℝ) / Φ4) ^ (q - 1) * (((10000 : ℝ) / 9998) ^ (q - 1)) ^ (k - 4) ≤ kappaQ k q p := by
    intro k q p hk hq hp
    have hb := hmain.2.2 k q p hk hq hp
    have hrew : ((9998 : ℝ) / 10000) ^ (-(q - 1)) = ((10000 : ℝ) / 9998) ^ (q - 1) := by
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 9998 / 10000),
        ← Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 9998 / 10000), inv_div]
    rwa [hrew] at hb
  refine ⟨(10000 : ℝ) / Φ4, hCpos, hbound, ?_⟩
  intro q M hq
  have hqm1 : 0 < q - 1 := by linarith
  have hr_gt1 : (1 : ℝ) < ((10000 : ℝ) / 9998) ^ (q - 1) := Real.one_lt_rpow (by norm_num) hqm1
  have hδ : 0 < ((10000 : ℝ) / 9998) ^ (q - 1) - 1 := by linarith
  have hCq_pos : 0 < ((10000 : ℝ) / Φ4) ^ (q - 1) := Real.rpow_pos_of_pos hCpos _
  obtain ⟨m0, hm0⟩ := exists_nat_gt ((max M 0 + 1) / (((10000 : ℝ) / Φ4) ^ (q - 1) *
    (((10000 : ℝ) / 9998) ^ (q - 1) - 1)))
  refine ⟨4 + m0, fun k p hk hp => ?_⟩
  have hkb := hbound k q p (by omega) hq hp
  have hm_le : (m0 : ℝ) ≤ ((k - 4 : ℕ) : ℝ) := by exact_mod_cast (show m0 ≤ k - 4 by omega)
  have hstep1 := bernoulli_ge_b28 (le_of_lt hr_gt1) (k - 4)
  have hprod_pos : 0 < ((10000 : ℝ) / Φ4) ^ (q - 1) * (((10000 : ℝ) / 9998) ^ (q - 1) - 1) :=
    mul_pos hCq_pos hδ
  have hgt := (div_lt_iff₀ hprod_pos).1 hm0
  have hneed : max M 0 + 1 < ((10000 : ℝ) / Φ4) ^ (q - 1) *
      (1 + ((k - 4 : ℕ) : ℝ) * (((10000 : ℝ) / 9998) ^ (q - 1) - 1)) := by
    nlinarith [mul_le_mul_of_nonneg_left hm_le (le_of_lt hprod_pos)]
  have hle_M : M ≤ max M 0 := le_max_left M 0
  have hstep2 := mul_le_mul_of_nonneg_left hstep1 (le_of_lt hCq_pos)
  linarith

/-- **Theorem 4C (`[LN3D]` — NEW RECORD `486`-State Pure-Integer Pythagorean Shattering of
Krasikov–Lagarias `0.84` by `+0.060` at `γ = 9 / 10 = 0.900`, `L = 6`, `s = 1 / 2`)**:
Beating Phase 24's `1,757,048`-leaf `0.880` world record by `+0.020` in JUST **`486` pure integers**
(`3,600×` smaller!): proves unconditional exponential `L^q` blowup
`C ^ (q - 1) * ((100000 / 99995) ^ (q - 1)) ^ (k - 6) ≤ kappaQ k q p` for EVERY `k ≥ 6`,
EVERY `q > 1`, and EVERY `KLFeasible3 k (9 / 10) p` — ruling out EVERY uniformly `L^q`-bounded
stationary distribution all the way to **`γ = 9 / 10 = 0.900`**! -/
theorem formal_shattering_kl84_at_900_via_486_int_pythagorean_cert :
    ∃ C : ℝ, 0 < C ∧
      (∀ (k : ℕ) (q : ℝ) (p : ℕ → ℝ), 6 ≤ k → 1 < q → KLFeasible3 k (9 / 10) p →
        C ^ (q - 1) * (((100000 : ℝ) / 99995) ^ (q - 1)) ^ (k - 6) ≤ kappaQ k q p) ∧
      (∀ (q M : ℝ), 1 < q → ∃ K0 : ℕ, ∀ (k : ℕ) (p : ℕ → ℝ),
        K0 ≤ k → KLFeasible3 k (9 / 10) p → M < kappaQ k q p) := by
  have hw2 : (2 : ℝ) ^ ((1 / 2 : ℝ) * (9 / 10 : ℝ)) ≤ (136605 : ℝ) / 100000 := by
    have hexp : (1 / 2 : ℝ) * (9 / 10 : ℝ) = (9 : ℕ) / (20 : ℕ) := by norm_num
    rw [hexp]
    refine rpow_le_rat_of_pow_le_b28 (by norm_num) (by norm_num) (by omega) ?_
    rw [div_pow, le_div_iff₀ (by positivity)]
    exact_mod_cast pow_bound_900_w2_b28
  have hw32 : ((2 : ℝ) / 3) ^ ((1 / 2 : ℝ) * (9 / 10 : ℝ)) ≤ (83322 : ℝ) / 100000 := by
    have hexp : (1 / 2 : ℝ) * (9 / 10 : ℝ) = (9 : ℕ) / (20 : ℕ) := by norm_num
    rw [hexp]
    refine rpow_le_rat_of_pow_le_b28 (by norm_num) (by norm_num) (by omega) ?_
    rw [div_pow, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    have hR : (2 : ℝ) ^ 9 * (100000 : ℝ) ^ 20 ≤ (3 : ℝ) ^ 9 * (83322 : ℝ) ^ 20 := by
      exact_mod_cast pow_bound_900_w32_b28
    linarith
  let c : ℕ → ℝ := fun u => ((lookup6 cert6Pyth_tree u).1 : ℝ)
  let t : ℕ → ℝ := fun u =>
    let p := (lookup6 cert6Pyth_tree u).2
    ((1000000 - p * p : ℕ) : ℝ) / ((1000000 + p * p : ℕ) : ℝ)
  let r : ℕ → ℝ := fun u =>
    let p := (lookup6 cert6Pyth_tree u).2
    ((2000 * p : ℕ) : ℝ) / ((1000000 + p * p : ℕ) : ℝ)
  let θ : ℕ → ℝ := fun u => (t u) ^ 2
  have hall : ∀ v ∈ U3 6,
      100000 ≤ (lookup6 cert6Pyth_tree v).1 ∧
      (lookup6 cert6Pyth_tree v).2 < 1000 ∧
      (¬ (v % 9 = 2 ∨ v % 9 = 8) → (lookup6 cert6Pyth_tree v).2 = 0) ∧
      (3 * (lookup6 cert6Pyth_tree (half3 6 v)).1 *
          ((1000000 - (lookup6 cert6Pyth_tree (half3 6 v)).2 * (lookup6 cert6Pyth_tree (half3 6 v)).2) *
           (1000000 - (lookup6 cert6Pyth_tree (half3 6 v)).2 * (lookup6 cert6Pyth_tree (half3 6 v)).2) *
           (1000000 - (lookup6 cert6Pyth_tree (half3 6 v)).2 * (lookup6 cert6Pyth_tree (half3 6 v)).2)) *
          ((1000000 + (lookup6 cert6Pyth_tree (parentAct3 6 v)).2 * (lookup6 cert6Pyth_tree (parentAct3 6 v)).2) *
           (1000000 + (lookup6 cert6Pyth_tree (parentAct3 6 v)).2 * (lookup6 cert6Pyth_tree (parentAct3 6 v)).2) *
           (1000000 + (lookup6 cert6Pyth_tree (parentAct3 6 v)).2 * (lookup6 cert6Pyth_tree (parentAct3 6 v)).2)) * 136605 +
        (lookup6 cert6Pyth_tree (parentAct3 6 v)).1 *
          ((2000 * (lookup6 cert6Pyth_tree (parentAct3 6 v)).2) *
           (2000 * (lookup6 cert6Pyth_tree (parentAct3 6 v)).2) *
           (2000 * (lookup6 cert6Pyth_tree (parentAct3 6 v)).2)) *
          ((1000000 + (lookup6 cert6Pyth_tree (half3 6 v)).2 * (lookup6 cert6Pyth_tree (half3 6 v)).2) *
           (1000000 + (lookup6 cert6Pyth_tree (half3 6 v)).2 * (lookup6 cert6Pyth_tree (half3 6 v)).2) *
           (1000000 + (lookup6 cert6Pyth_tree (half3 6 v)).2 * (lookup6 cert6Pyth_tree (half3 6 v)).2)) * 83322) * 100000 ≤
        3 * (lookup6 cert6Pyth_tree v).1 *
          ((1000000 + (lookup6 cert6Pyth_tree (half3 6 v)).2 * (lookup6 cert6Pyth_tree (half3 6 v)).2) *
           (1000000 + (lookup6 cert6Pyth_tree (half3 6 v)).2 * (lookup6 cert6Pyth_tree (half3 6 v)).2) *
           (1000000 + (lookup6 cert6Pyth_tree (half3 6 v)).2 * (lookup6 cert6Pyth_tree (half3 6 v)).2)) *
          ((1000000 + (lookup6 cert6Pyth_tree (parentAct3 6 v)).2 * (lookup6 cert6Pyth_tree (parentAct3 6 v)).2) *
           (1000000 + (lookup6 cert6Pyth_tree (parentAct3 6 v)).2 * (lookup6 cert6Pyth_tree (parentAct3 6 v)).2) *
           (1000000 + (lookup6 cert6Pyth_tree (parentAct3 6 v)).2 * (lookup6 cert6Pyth_tree (parentAct3 6 v)).2)) *
          100000 * 99995 := by
    intro v hv
    have hv' := mem_U3_iff_b28.1 hv
    have hlt : v < 729 := by simpa using hv'.1
    have hstep := all729_spec checkCert6Pyth_ok hlt
    dsimp only at hstep
    have hne0 : v % 3 ≠ 0 := hv'.2
    simp only [hne0, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hstep
    rcases hstep with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    refine ⟨h1, h2, ?_, h4⟩
    intro hnot
    have hnot2 : ¬ (v % 9 = 2) := fun h => hnot (Or.inl h)
    have hnot8 : ¬ (v % 9 = 8) := fun h => hnot (Or.inr h)
    simp only [hnot2, hnot8, decide_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
      decide_eq_true_eq] at h3
    exact h3
  have hcert : ∀ v ∈ U3 6,
      c (half3 6 v) * (θ (half3 6 v)) ^ (1 + (1 / 2 : ℝ)) *
          (2 : ℝ) ^ ((1 / 2 : ℝ) * (9 / 10 : ℝ)) +
        (1 / 3 : ℝ) * c (parentAct3 6 v) * (1 - θ (parentAct3 6 v)) ^ (1 + (1 / 2 : ℝ)) *
          ((2 : ℝ) / 3) ^ ((1 / 2 : ℝ) * (9 / 10 : ℝ)) ≤
        ((99995 : ℝ) / 100000) * c v := by
    intro v hv
    have hvall := hall v hv
    have hh_mem : half3 6 v ∈ U3 6 := mem_U3_half3_b28 (by omega) hv
    have hp_mem : parentAct3 6 v ∈ U3 6 := (Finset.mem_filter.1 (parentAct3_mem_Act3_b28 (by omega) hv)).1
    have hpy_h := pythag_rpow_cube_b28 (Q := 1000) (by omega) (hall _ hh_mem).2.1
    have hpy_p := pythag_rpow_cube_b28 (Q := 1000) (by omega) (hall _ hp_mem).2.1
    have hth_eq : (θ (half3 6 v)) ^ (1 + (1 / 2 : ℝ)) = (t (half3 6 v)) ^ 3 := by
      simpa only [θ, t, show 1000 * 1000 = 1000000 by norm_num] using hpy_h.2.2.2.1
    have htp_eq : (1 - θ (parentAct3 6 v)) ^ (1 + (1 / 2 : ℝ)) = (r (parentAct3 6 v)) ^ 3 := by
      have h2p : 2 * (lookup6 cert6Pyth_tree (parentAct3 6 v)).2 * 1000 =
          2000 * (lookup6 cert6Pyth_tree (parentAct3 6 v)).2 := by ring
      simpa only [θ, t, r, show 1000 * 1000 = 1000000 by norm_num, h2p] using hpy_p.2.2.2.2
    rw [hth_eq, htp_eq]
    have hch_nn : 0 ≤ c (half3 6 v) := Nat.cast_nonneg _
    have hcp_nn : 0 ≤ c (parentAct3 6 v) := Nat.cast_nonneg _
    have ht_nn : 0 ≤ t (half3 6 v) := by dsimp only [t]; positivity
    have hr_nn : 0 ≤ r (parentAct3 6 v) := by dsimp only [r]; positivity
    have h1 : c (half3 6 v) * (t (half3 6 v)) ^ 3 * (2 : ℝ) ^ ((1 / 2 : ℝ) * (9 / 10 : ℝ)) ≤
        c (half3 6 v) * (t (half3 6 v)) ^ 3 * ((136605 : ℝ) / 100000) :=
      mul_le_mul_of_nonneg_left hw2 (mul_nonneg hch_nn (pow_nonneg ht_nn 3))
    have h2 : (1 / 3 : ℝ) * c (parentAct3 6 v) * (r (parentAct3 6 v)) ^ 3 *
          ((2 : ℝ) / 3) ^ ((1 / 2 : ℝ) * (9 / 10 : ℝ)) ≤
        (1 / 3 : ℝ) * c (parentAct3 6 v) * (r (parentAct3 6 v)) ^ 3 * ((83322 : ℝ) / 100000) :=
      mul_le_mul_of_nonneg_left hw32 (mul_nonneg (mul_nonneg (by norm_num) hcp_nn) (pow_nonneg hr_nn 3))
    have hstep : c (half3 6 v) * (t (half3 6 v)) ^ 3 * ((136605 : ℝ) / 100000) +
        (1 / 3 : ℝ) * c (parentAct3 6 v) * (r (parentAct3 6 v)) ^ 3 * ((83322 : ℝ) / 100000) ≤
        ((99995 : ℝ) / 100000) * c v := by
      simpa only [c, t, r, Nat.cast_ofNat] using
        pythag_cert_step_real_b28 (by omega) (by omega) (by omega) hvall.2.2.2
    linarith
  have hmain := general_all_s_power_mean_bellman_contraction_and_ordering_continuum.2.2.1
    (L := 6) (by omega) (9 / 10) (1 / 2) (99995 / 100000) 100000
    (by norm_num) (by norm_num) (by norm_num)
    (c := c) (θ := θ)
    (fun v hv => by dsimp only [c]; exact_mod_cast (hall v hv).1)
    (fun u hu => by
      have hpy := pythag_rpow_cube_b28 (Q := 1000) (by omega) (hall u hu).2.1
      simpa only [θ, t, show 1000 * 1000 = 1000000 by norm_num] using ⟨hpy.1, hpy.2.1⟩)
    (fun u hu hnot => by
      dsimp only [θ, t]
      rw [(hall u hu).2.2.1 hnot]
      norm_num)
    hcert
  dsimp only at hmain
  set Φ6 := (1 / ((U3 6).card : ℝ)) * ∑ u ∈ U3 6, c u * (gVec 6 (9 / 10) u) ^ (-(1 / 2 : ℝ))
  have hCpos : 0 < (100000 : ℝ) / Φ6 := div_pos (by norm_num) hmain.1
  have hbound : ∀ (k : ℕ) (q : ℝ) (p : ℕ → ℝ), 6 ≤ k → 1 < q → KLFeasible3 k (9 / 10) p →
      ((100000 : ℝ) / Φ6) ^ (q - 1) * (((100000 : ℝ) / 99995) ^ (q - 1)) ^ (k - 6) ≤ kappaQ k q p := by
    intro k q p hk hq hp
    have hb := hmain.2.2 k q p hk hq hp
    have hrew : ((99995 : ℝ) / 100000) ^ (-(q - 1)) = ((100000 : ℝ) / 99995) ^ (q - 1) := by
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 99995 / 100000),
        ← Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 99995 / 100000), inv_div]
    rwa [hrew] at hb
  refine ⟨(100000 : ℝ) / Φ6, hCpos, hbound, ?_⟩
  intro q M hq
  have hqm1 : 0 < q - 1 := by linarith
  have hr_gt1 : (1 : ℝ) < ((100000 : ℝ) / 99995) ^ (q - 1) := Real.one_lt_rpow (by norm_num) hqm1
  have hδ : 0 < ((100000 : ℝ) / 99995) ^ (q - 1) - 1 := by linarith
  have hCq_pos : 0 < ((100000 : ℝ) / Φ6) ^ (q - 1) := Real.rpow_pos_of_pos hCpos _
  obtain ⟨m0, hm0⟩ := exists_nat_gt ((max M 0 + 1) / (((100000 : ℝ) / Φ6) ^ (q - 1) *
    (((100000 : ℝ) / 99995) ^ (q - 1) - 1)))
  refine ⟨6 + m0, fun k p hk hp => ?_⟩
  have hkb := hbound k q p (by omega) hq hp
  have hm_le : (m0 : ℝ) ≤ ((k - 6 : ℕ) : ℝ) := by exact_mod_cast (show m0 ≤ k - 6 by omega)
  have hstep1 := bernoulli_ge_b28 (le_of_lt hr_gt1) (k - 6)
  have hprod_pos : 0 < ((100000 : ℝ) / Φ6) ^ (q - 1) * (((100000 : ℝ) / 99995) ^ (q - 1) - 1) :=
    mul_pos hCq_pos hδ
  have hgt := (div_lt_iff₀ hprod_pos).1 hm0
  have hneed : max M 0 + 1 < ((100000 : ℝ) / Φ6) ^ (q - 1) *
      (1 + ((k - 6 : ℕ) : ℝ) * (((100000 : ℝ) / 99995) ^ (q - 1) - 1)) := by
    nlinarith [mul_le_mul_of_nonneg_left hm_le (le_of_lt hprod_pos)]
  have hle_M : M ≤ max M 0 := le_max_left M 0
  have hstep2 := mul_le_mul_of_nonneg_left hstep1 (le_of_lt hCq_pos)
  linarith

/-! ============================================================================================
    §5. Capstone Master Theorem — Batch 28 Unified Wall-1 `≡` Wall-2, Haar-Wavelet, Barriers
        `#37`/`#38`, & Pythagorean `0.845`/`0.900` Suite
    ============================================================================================ -/

/-- **Capstone Master Theorem (Batch 28 — `[LO1]` + `[LN3]` + `[LO3]`)**:
Unifies all seven headline achievements of Phase 25 Pillar 3 Batch 28:
1. **Grand Exact Pointwise Wall-1 `≡` Wall-2 Unification (`§1`, `[LO1]`)**:
   `syrDens N u = (3 / 2) * perronZ 1 N u` (`∀ N ≥ 1, ∀ u ∈ U_3(N)`), `syrDens N u = 0` (`3 ∣ u`),
   `shellL2 N = (3 / 2) * l2SqU3 N (shellZ 1 N)` (`∀ N ≥ 2`), and exact `3`-line telescoping law!
2. **Exact `3`-Adic Haar-Wavelet Bidiagonalization, Top-Trit Fiber Variance Law, & Parseval Shell
   Ratio `ρ_shell(γ)` vs `5x + 1` Explosion (`§2`, `[LN3A]`)**:
   `fvarU3 k (Z_k) = ((9/4)^γ / (3 h_3(γ)^2))^{k-2} fvarU3 2 (Z_2)`, `rhoShell 3 γ = 3^{γ+1}/(6+3^γ)`
   (`< 1 ↔ γ < 1`, `= 1` at `γ = 1`) vs `rhoShell 5 (3/5) > 1`, `rhoShell 5 1 = 5/3`!
3. **`5`-Line Zero-Table Conditional Analytic Knockout & Discrete `2`-Invariance (`§3`, `[LN3B]`)**:
   Sublevel-measure Hölder `(1 - 1/M)^q ≤ α^{q-1} kappaQ k q p`, zero-table knockout for all
   `γ < 1, q > 1`, and primitive-root zero-set dichotomy!
4. **Formal Barriers `#37` & `#38` (`§3`, `[LO3B]`)**:
   Explicit `⟨2⟩`-coherent wave packet `Ψ ∈ W_{j-1} \ {0}` proving UNCONDITIONALLY for ALL
   `k ≥ 1, γ : ℝ`, `liminf_{j→∞} ‖K_γ^{(j+k-1)} ⋯ K_γ^{(j)}‖_2 ≥ ‖P_{k+1} Z_∞(γ)‖_2 / ‖P_1 Z_∞(γ)‖_2 > 1`!
5. **Exact SOS Pythagorean `s = 1/2` Split + `54`-State (`0.845`) & `486`-State (`0.900`) Pure-Integer
   Certificates (`§4`, `[LN3D]`)**:
   Unconditional exponential `L^q` blowup (`∀ q > 1`) shattering KL `0.84` by **`+0.060`** all the
   way to **`γ = 9 / 10 = 0.900`** in JUST `486` pure integers! -/
theorem grand_wall1_wall2_unification_haar_wavelet_barriers3738_and_pythagorean_900_master :
    (∀ N : ℕ, 1 ≤ N →
      (∀ u ∈ U3 N, syrDens N u = (3 / 2 : ℝ) * perronZ 1 N u) ∧
      (∀ u < 3 ^ N, u % 3 = 0 → syrDens N u = 0)) ∧
    (∀ N : ℕ, 2 ≤ N → shellL2 N = (3 / 2 : ℝ) * l2SqU3 N (shellZ 1 N)) ∧
    (∀ γ : ℝ, rhoShell 3 γ = (3 : ℝ) ^ (γ + 1) / (6 + (3 : ℝ) ^ γ) ∧
      (rhoShell 3 γ < 1 ↔ γ < 1) ∧ rhoShell 3 1 = 1) ∧
    (1 < rhoShell 5 (3 / 5) ∧ rhoShell 5 1 = 5 / 3) ∧
    (∀ (k : ℕ) (γ : ℝ), 1 ≤ k →
      ∃ c : ℝ, 1 < c ∧ ∃ J0 : ℕ, ∀ j : ℕ, J0 ≤ j →
        ∃ Ψ : ℕ → ℂ, inWaveletShellC (j - 1) Ψ ∧ 0 < l2NormC (j - 1) Ψ ∧
          c * l2NormC (j - 1) Ψ ≤ l2NormC (j + k - 1) (liftOpCChain j k γ Ψ)) ∧
    (∃ C : ℝ, 0 < C ∧
      ∀ (k : ℕ) (q : ℝ) (p : ℕ → ℝ), 4 ≤ k → 1 < q → KLFeasible3 k (169 / 200) p →
        C ^ (q - 1) * (((10000 : ℝ) / 9998) ^ (q - 1)) ^ (k - 4) ≤ kappaQ k q p) ∧
    (∃ C : ℝ, 0 < C ∧
      ∀ (k : ℕ) (q : ℝ) (p : ℕ → ℝ), 6 ≤ k → 1 < q → KLFeasible3 k (9 / 10) p →
        C ^ (q - 1) * (((100000 : ℝ) / 99995) ^ (q - 1)) ^ (k - 6) ≤ kappaQ k q p) := by
  refine ⟨grand_exact_pointwise_wall1_eq_wall2_unification.2.2.2.1,
    fun N hN => (grand_exact_pointwise_wall1_eq_wall2_unification.2.2.2.2 N hN).1,
    fun γ => ⟨by simpa [show 2 * (3 : ℝ) = 6 by norm_num] using
      exact_three_adic_haar_wavelet_bidiagonalization_fvar_and_rho_shell_law.2.2.2.2.2.2.2.1 3 (by omega) γ,
      exact_three_adic_haar_wavelet_bidiagonalization_fvar_and_rho_shell_law.2.2.2.2.2.2.2.2.1 γ⟩,
    ⟨exact_three_adic_haar_wavelet_bidiagonalization_fvar_and_rho_shell_law.2.2.2.2.2.2.2.2.2.1,
     exact_three_adic_haar_wavelet_bidiagonalization_fvar_and_rho_shell_law.2.2.2.2.2.2.2.2.2.2.1⟩,
    formal_barriers_37_and_38_wavepacket_l2_lower_bound.2.2.2.2.2,
    ?_, ?_⟩
  · obtain ⟨C, hC, hb, _⟩ := formal_shattering_kl84_at_845_via_54_int_pythagorean_cert
    exact ⟨C, hC, hb⟩
  · obtain ⟨C, hC, hb, _⟩ := formal_shattering_kl84_at_900_via_486_int_pythagorean_cert
    exact ⟨C, hC, hb⟩

end GrandWallOneWallTwoUnificationHaarWaveletBarriers3738AndPythagoreanNineTenths

end
