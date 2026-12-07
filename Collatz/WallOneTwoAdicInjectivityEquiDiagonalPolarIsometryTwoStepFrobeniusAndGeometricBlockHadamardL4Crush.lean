module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.ZMod.Basic
public import Collatz.WallOneThreeLineShiftBlowupFractionalMomentContractionDyadicFloorAndBarrierThirteen
public import Collatz.WallOneThreeAdicStationaryPhaseClosedFormTwoStepSemigroupCubicAiryGaussAndUniversalPhaseDiagram

@[expose] public section

/-!
# Phase 25 Pillar 1 Wave 15 — Exact `2`-Adic Collision-Free Injectivity (`[KA1A]` + `[KB1A]`), Universal `m`-Adic Geometric Block-Hadamard & `L^2 → L^{2s}` / `L^∞` Spike-Crushing (`[KD1]` + `[KE1]` + Barrier #19 + `2 coth(2)` Limit!), & Concrete `3`-Adic Equi-Diagonal Polar Isometry + `1`-Line `2`-Step Frobenius Energy-Decoupling (`[JY1A]` + `[KC1A]`)

Pure deep Wall-1 `2`-adic/`3`-adic/`m`-adic operator theory, harmonic analysis, and
`L^q` criticality (ZERO prime tables, ZERO `4ℤ` witness ladders):

1. **§1 (`[KA1A]` + `[KB1A]`) Exact `2`-Adic Collision-Free Injectivity & Subcritical `SHIFT` Separation**:
   - **`3`-Line Exact `2`-Adic Injectivity (`∀ odd m ≥ 3, ∀ v_min ≥ 1, ∀ L ≥ 1`)**:
     The Syracuse path-to-affine map `v ↦ (S(v), W_m(v))` is globally injective on `{v : Fin L → ℕ | ∀ i, v_min ≤ v i}`.
   - **Exact Finite-Box `L^2` Moment Factorization (`∀ odd m ≥ 3, v_min ≥ 1, L ≥ 1, V_max ≥ v_min`)**:
     `syrBoxL2Moment m v_min L V_max p = (m · ∑_{k=0}^{V_max - v_min} (p (1 - p)^k)^2)^L < (m p / (2 - p))^L`.
   - **`2`-Line Universal `L ≤ 3` Zero-Collision Theorem EVEN at `v_min = 0` (`∀ odd m ≥ 3`)**:
     At `L = 1, 2, 3`, `(S(v), W_m(v))` remains globally injective even when `v_i = 0` is allowed (`L_min(m) ≥ 4`).
   - **Universal `L = 4` `SHIFT` Collision Law**:
     Whenever `m (m + 1) = 2^A - 2^B` (`1 ≤ B < A`), explicit distinct `v ≠ w : Fin 4 → ℕ` collide
     (giving an infinite family covering EVERY Mersenne `m = 2^k - 1` for `k ≥ 2`, plus `m = 5`,
     non-Mersenne `m = 21` via `21^2 + 3·21 = 2^9 - 2^3`, and `m = 9` at `L = 5`).
   - **Rigorous Strict Subcritical `TRUE < 1 < SHIFT` Separation**:
     At `m = 3, L = 4, p = 4999 / 10000 < 1 / 2` (`Λ(3, p) < 1`), `TRUE` satisfies
     `syrBoxL2Moment 3 1 4 V_max p < 1` for ALL `V_max ≥ 1`, while `SHIFT` satisfies
     `1 < syrBoxL2Moment 3 0 4 V_max p` for ALL `V_max ≥ 6` — and more generally, for EVERY
     Mersenne `m = 2^k - 1` (`k ≥ 2`), `∃ p ∈ (0, 2 / (m + 1))` with `TRUE < 1 < SHIFT`!

2. **§2 (`[KD1]` + `[KE1]`) Universal `m`-Adic Geometric Block-Hadamard, Exact `L^2 → L^{2s}` / `L^∞` Spike-Crushing, Barrier #19, & `2 coth(2)` Asymptotic Law**:
   - **Exact Finite `φ`-Cycle Discrete Fourier Filter Identity (`[KE1]`'s 3-Line Proof)**:
     For ALL `φ ≥ 1, v_min : ℕ, t : ℕ, p ∈ (0, 1), ‖z‖ = 1`,
     `∑_{c : Fin φ} e^{-2π i c t / φ} H_p^{(v_min)}(ζ_φ^{-c} z) = φ p q^j z^{v_min + j} / (1 - q^φ z^φ)`
     where `j = (φ - (t + v_min) % φ) % φ`.
   - **Universal Geometric Block-Hadamard Polar Isometry & `L^2 → L^{2s}` / `L^∞` Spike-Crushing**:
     For ANY `φ`-cycle flat-modulus column-orthogonal kernel (`m ≥ 2, φ = m - 1, ∀ v_min : ℕ, ∀ p ∈ (0, 1), ∀ s ≥ 1`):
     * `U^* U = I` and universal equi-diagonal `diag(U U^*) = (1 / m) I` (`‖U‖_{2 → ∞} = 1 / √m`),
     * `d_out · ‖U k r‖^2` takes ONLY the `φ` exact geometric values `φ ((1 - q^2)/(1 - q^{2φ})) q^{2 j}`,
     * Exact `L^{2s}` spike kurtosis `κ_{2s}(T e_r) = φ^{s-1} ((1 - q^2)/(1 - q^{2φ}))^s ((1 - q^{2 s φ})/(1 - q^{2s}))`
       and `L^∞` max-entry norm `√(φ (1 - q^2)/(1 - q^{2φ}))` — **100% invariant in `v_min` (Barrier #19!)**.
   - **Exact Critical Values & `2 coth(2)` Limit**:
     `κ_4(3, 1/2) = 34/25`, `κ_6(3, 1/2) = 52/25`, `‖√d U‖_∞^2(3, 1/2) = 8/5`,
     `κ_4(5, 1/3) = 27268/16393`, `κ_4(7, 1/4) = 103851942/58020625`, and
     `Tendsto (fun m : ℕ => spikeKurtosis4 m (2 / (m + 1))) atTop (𝓝 (2 (e^2 + e^{-2}) / (e^2 - e^{-2})))`.

3. **§3 (`[JY1A]` + `[KC1A]` + `[KD1]` + `[KE1]`) Concrete `3`-Adic Equi-Diagonal Polar Isometry, `1`-Line `2`-Step Frobenius Energy-Decoupling, & Concrete `L^2 → L^{2s}` Spike-Crushing + Barrier #19 on Tao's Operator `T_b^{(v_min)}(p)`**:
   - Proved unconditionally for ALL `b : ℕ` (`N = b + 1 ≥ 1`), ALL `v_min : ℕ`, ALL `p ∈ (0, 1)`, ALL `s ≥ 1`:
     * Exact parity sign law `J_b(k, r + 3^{b+1}) = (if k % 3 = r % 3 then 1 else -1) · J_b(k, r)`,
     * Exact closed-form `primMeanWeight3 b p = (3p/(2-p))(1 - x(1-x)(1+2x)/(1-x^3)) < 3p/(2-p)`,
     * Exact polar isometry `U_b^* U_b = I`, universal equi-diagonal `diag(U_b U_b^*) = (1/3) I`,
       row energy `diag(T_b T_b^*) = (1/3) W̄_p^{prim}(b) I`, and sharp `‖T_b‖_{2 → ∞} = √(W̄_p^{prim}(b) / 3)`,
     * **`1`-Line Exact `2`-Step Frobenius Energy-Decoupling**:
       `(1 / d_b) ‖T_{b+1}^{(v_min)}(p) T_b^{(v_min)}(p)‖_F^2 = W̄_p^{prim}(b) · W̄_p^{prim}(b + 1) < Λ(3, p)^2`,
     * Concrete `3`-adic `2`-value geometric block-Hadamard & `L^{2s}` spike kurtosis `2^{s-1}(1+q^{2s})/(1+q^2)^s`
       (`34/25` at `s = 2, p = 1/2`, `52/25` at `s = 3, p = 1/2`, `L^∞` squared `= 8/5`), invariant across ALL `v_min : ℕ`!
-/

namespace WallOneTwoAdicInjectivityEquiDiagonalPolarIsometryTwoStepFrobeniusAndGeometricBlockHadamardL4Crush

open scoped BigOperators
open Filter Topology
open ThreeAdicL2CriticalityShellToLqReductionAndFortyFourPointLadder
open WallOneDirichletShellOperatorSharpEnvelopeAndFortyEightPointLadder
open WallOneTFourParsevalEquivalenceUniversalMersenneShiftBlowupAndJacobian
open WallOneThreeLineShiftBlowupFractionalMomentContractionDyadicFloorAndBarrierThirteen
open WallOneThreeAdicStationaryPhaseClosedFormTwoStepSemigroupCubicAiryGaussAndUniversalPhaseDiagram

-- ============================================================================
-- §1. `[KA1A]` + `[KB1A]` EXACT `2`-ADIC COLLISION-FREE INJECTIVITY (`v_min ≥ 1`),
--     UNIVERSAL `L ≤ 3` ZERO-COLLISION (`v_min = 0`), UNIVERSAL `L = 4` `SHIFT`
--     COLLISIONS, & RIGOROUS SUBCRITICAL `TRUE < 1 < SHIFT` SEPARATION
-- ============================================================================

/-- Total `2`-adic valuation `S(v) = ∑_{i < L} v_i` of an `L`-step valuation vector. -/
def syrTotalVal (L : ℕ) (v : Fin L → ℕ) : ℕ :=
  ∑ i : Fin L, v i

/-- Strict prefix sum `s_j(v) = ∑_{i < j} v_i` of an `L`-step valuation vector. -/
def syrPartialVal (L : ℕ) (v : Fin L → ℕ) (j : Fin L) : ℕ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin L => i < j), v i

/-- Exact Syracuse affine numerator `W_m(v) = ∑_{j < L} m^{L - 1 - j} · 2^{s_j(v)}`. -/
def syrAffineNum (m L : ℕ) (v : Fin L → ℕ) : ℕ :=
  ∑ j : Fin L, m ^ (L - 1 - j.val) * 2 ^ syrPartialVal L v j

/-- Geometric path weight `p^L (1 - p)^{S(v) - L v_min}` for an `L`-step valuation vector. -/
noncomputable def syrPathWeight (p : ℝ) (v_min L : ℕ) (v : Fin L → ℕ) : ℝ :=
  p ^ L * (1 - p) ^ (syrTotalVal L v - L * v_min)

/-- Exact collision-grouped `L^2` moment on the finite valuation box `{v : Fin L → ℕ | v_min ≤ v_i ≤ V_max}`:
`m^L · ∑_{(S, W)} (∑_{v ∈ box, (S(v), W_m(v)) = (S, W)} syrPathWeight p v_min L v)^2`. -/
noncomputable def syrBoxL2Moment (m v_min L V_max : ℕ) (p : ℝ) : ℝ :=
  let box : Finset (Fin L → ℕ) :=
    Fintype.piFinset (fun _ : Fin L => Finset.Icc v_min V_max)
  let key : (Fin L → ℕ) → ℕ × ℕ := fun v => (syrTotalVal L v, syrAffineNum m L v)
  ((m : ℝ) ^ L) *
    ∑ sw ∈ box.image key,
      (∑ v ∈ box.filter (fun v => key v = sw), syrPathWeight p v_min L v) ^ 2

private theorem two_pow_mul_odd_eq_w15 {a b u v : ℕ} (hu : u % 2 = 1) (hv : v % 2 = 1)
    (h : 2 ^ a * u = 2 ^ b * v) : a = b := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hsub : b = a + (b - a) := by omega
    have hpos : 1 ≤ b - a := by omega
    rw [hsub, pow_add, mul_assoc] at h
    have hcancel : u = 2 ^ (b - a) * v := Nat.eq_of_mul_eq_mul_left (by positivity) h
    have h2dvd : 2 ∣ 2 ^ (b - a) := by
      have h1 : b - a = (b - a - 1) + 1 := by omega
      rw [h1, pow_succ']; exact dvd_mul_right 2 _
    have hu2 : 2 ∣ u := by rw [hcancel]; exact dvd_mul_of_dvd_left h2dvd v
    omega
  · have hsub : a = b + (a - b) := by omega
    have hpos : 1 ≤ a - b := by omega
    rw [hsub, pow_add, mul_assoc] at h
    have hcancel : 2 ^ (a - b) * u = v := Nat.eq_of_mul_eq_mul_left (by positivity) h
    have h2dvd : 2 ∣ 2 ^ (a - b) := by
      have h1 : a - b = (a - b - 1) + 1 := by omega
      rw [h1, pow_succ']; exact dvd_mul_right 2 _
    have hv2 : 2 ∣ v := by rw [← hcancel]; exact dvd_mul_of_dvd_left h2dvd u
    omega

private theorem odd_pow_mod_two_w15 {m : ℕ} (hm : m % 2 = 1) (n : ℕ) : m ^ n % 2 = 1 := by
  induction n with
  | zero => simp
  | succ k ih => rw [pow_succ, Nat.mul_mod, ih, hm]

private theorem syrPartialVal_succ_w15 (L : ℕ) (v : Fin L → ℕ) (k : ℕ) (hk : k + 1 < L) :
    syrPartialVal L v ⟨k + 1, hk⟩ = syrPartialVal L v ⟨k, by omega⟩ + v ⟨k, by omega⟩ := by
  unfold syrPartialVal
  have hset : Finset.univ.filter (fun i : Fin L => i < ⟨k + 1, hk⟩) =
      insert (⟨k, by omega⟩ : Fin L) (Finset.univ.filter (fun i : Fin L => i < ⟨k, by omega⟩)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.lt_def, Fin.ext_iff]
    omega
  have hnotmem : (⟨k, by omega⟩ : Fin L) ∉ Finset.univ.filter (fun i : Fin L => i < ⟨k, by omega⟩) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]; omega
  rw [hset, Finset.sum_insert hnotmem, add_comm]

private theorem syrPartialVal_strictMono_w15 {L v_min : ℕ} (hvmin : 1 ≤ v_min)
    (v : Fin L → ℕ) (hv : ∀ i, v_min ≤ v i) {i j : Fin L} (hij : i < j) :
    syrPartialVal L v i + 1 ≤ syrPartialVal L v j := by
  unfold syrPartialVal
  have hsub : insert i (Finset.univ.filter (fun t : Fin L => t < i)) ⊆
      Finset.univ.filter (fun t : Fin L => t < j) := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
    rcases ht with rfl | ht
    · exact hij
    · exact lt_trans ht hij
  have hnot : i ∉ Finset.univ.filter (fun t : Fin L => t < i) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact lt_irrefl i
  have hle := Finset.sum_le_sum_of_subset (f := v) hsub
  rw [Finset.sum_insert hnot] at hle
  have hvi : 1 ≤ v i := le_trans hvmin (hv i)
  omega

private theorem syrPartialVal_eq_of_prefix_eq_w15 {L : ℕ} (v w : Fin L → ℕ) {k : ℕ}
    (hpre : ∀ i : Fin L, i.val < k → v i = w i) {j : Fin L} (hj : j.val ≤ k) :
    syrPartialVal L v j = syrPartialVal L w j := by
  unfold syrPartialVal
  refine Finset.sum_congr rfl fun i hi => ?_
  have hilt : i < j := (Finset.mem_filter.mp hi).2
  exact hpre i (lt_of_lt_of_le hilt hj)

private theorem syr_two_adic_injective_w15 {m v_min L : ℕ} (hm_odd : m % 2 = 1) (hvmin : 1 ≤ v_min)
    {v w : Fin L → ℕ} (hv : ∀ i, v_min ≤ v i) (hw : ∀ i, v_min ≤ w i)
    (hS : syrTotalVal L v = syrTotalVal L w) (hW : syrAffineNum m L v = syrAffineNum m L w) :
    v = w := by
  by_contra hne
  have hex : ∃ n : ℕ, ∃ hn : n < L, v ⟨n, hn⟩ ≠ w ⟨n, hn⟩ := by
    by_contra hall
    apply hne; funext i
    by_contra hvi
    exact hall ⟨i.val, i.isLt, hvi⟩
  classical
  let k : ℕ := Nat.find hex
  have hk_spec : ∃ hk : k < L, v ⟨k, hk⟩ ≠ w ⟨k, hk⟩ := Nat.find_spec hex
  obtain ⟨hk_lt, hk_ne⟩ := hk_spec
  have hpre : ∀ i : Fin L, i.val < k → v i = w i := fun i hi => by
    by_contra hdiff
    exact Nat.find_min hex hi ⟨i.isLt, hdiff⟩
  -- If k = L - 1, then S(v) = S(w) forces v k = w k!
  have hk1_lt : k + 1 < L := by
    by_contra hge
    have hk_last : k = L - 1 := by omega
    have hsplit : ∀ f : Fin L → ℕ, syrTotalVal L f =
        f ⟨k, hk_lt⟩ + ∑ i ∈ Finset.univ.filter (fun i : Fin L => i.val < k), f i := fun f => by
      unfold syrTotalVal
      have huniv : (Finset.univ : Finset (Fin L)) =
          insert ⟨k, hk_lt⟩ (Finset.univ.filter (fun i : Fin L => i.val < k)) := by
        ext i; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff, Fin.ext_iff]
        have := i.isLt; omega
      have hnot : (⟨k, hk_lt⟩ : Fin L) ∉ Finset.univ.filter (fun i : Fin L => i.val < k) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      conv_lhs => rw [huniv, Finset.sum_insert hnot]
    rw [hsplit v, hsplit w] at hS
    have hsum_eq : ∑ i ∈ Finset.univ.filter (fun i : Fin L => i.val < k), v i =
        ∑ i ∈ Finset.univ.filter (fun i : Fin L => i.val < k), w i :=
      Finset.sum_congr rfl fun i hi => hpre i (Finset.mem_filter.mp hi).2
    rw [hsum_eq] at hS
    exact hk_ne (by omega)
  -- Split syrAffineNum into prefix j ≤ k (identical!) and suffix j ≥ k + 1
  have hsplit_W : ∀ f : Fin L → ℕ, syrAffineNum m L f =
      (∑ j ∈ Finset.univ.filter (fun j : Fin L => j.val ≤ k), m ^ (L - 1 - j.val) * 2 ^ syrPartialVal L f j) +
      (∑ j ∈ Finset.univ.filter (fun j : Fin L => k + 1 ≤ j.val), m ^ (L - 1 - j.val) * 2 ^ syrPartialVal L f j) := by
    intro f; unfold syrAffineNum
    have hcompl : Finset.univ.filter (fun j : Fin L => k + 1 ≤ j.val) =
        Finset.univ.filter (fun j : Fin L => ¬(j.val ≤ k)) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [hcompl, Finset.sum_filter_add_sum_filter_not]
  rw [hsplit_W v, hsplit_W w] at hW
  have hpre_W : ∑ j ∈ Finset.univ.filter (fun j : Fin L => j.val ≤ k), m ^ (L - 1 - j.val) * 2 ^ syrPartialVal L v j =
      ∑ j ∈ Finset.univ.filter (fun j : Fin L => j.val ≤ k), m ^ (L - 1 - j.val) * 2 ^ syrPartialVal L w j := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [syrPartialVal_eq_of_prefix_eq_w15 v w hpre (Finset.mem_filter.mp hj).2]
  rw [hpre_W] at hW
  have hsuf_eq : ∑ j ∈ Finset.univ.filter (fun j : Fin L => k + 1 ≤ j.val), m ^ (L - 1 - j.val) * 2 ^ syrPartialVal L v j =
      ∑ j ∈ Finset.univ.filter (fun j : Fin L => k + 1 ≤ j.val), m ^ (L - 1 - j.val) * 2 ^ syrPartialVal L w j := by
    omega
  -- Factor 2^(s_{k+1}(f)) * (odd) out of the suffix sum for any f with f_i ≥ v_min ≥ 1!
  have hsuf_fac : ∀ f : Fin L → ℕ, (∀ i, v_min ≤ f i) →
      ∃ odd_f : ℕ, odd_f % 2 = 1 ∧
        ∑ j ∈ Finset.univ.filter (fun j : Fin L => k + 1 ≤ j.val), m ^ (L - 1 - j.val) * 2 ^ syrPartialVal L f j =
          2 ^ syrPartialVal L f ⟨k + 1, hk1_lt⟩ * odd_f := by
    intro f hf
    let k1 : Fin L := ⟨k + 1, hk1_lt⟩
    have hset : Finset.univ.filter (fun j : Fin L => k + 1 ≤ j.val) =
        insert k1 (Finset.univ.filter (fun j : Fin L => k + 2 ≤ j.val)) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, k1]
      omega
    have hnot : k1 ∉ Finset.univ.filter (fun j : Fin L => k + 2 ≤ j.val) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, k1]; omega
    rw [hset, Finset.sum_insert hnot]
    let R : ℕ := ∑ j ∈ Finset.univ.filter (fun j : Fin L => k + 2 ≤ j.val),
        m ^ (L - 1 - j.val) * 2 ^ (syrPartialVal L f j - (syrPartialVal L f k1 + 1))
    refine ⟨m ^ (L - 1 - (k + 1)) + 2 * R, ?_, ?_⟩
    · rw [Nat.add_mod, odd_pow_mod_two_w15 hm_odd, Nat.mul_mod_right, add_zero]
    · have htail : ∑ j ∈ Finset.univ.filter (fun j : Fin L => k + 2 ≤ j.val),
          m ^ (L - 1 - j.val) * 2 ^ syrPartialVal L f j =
          2 ^ syrPartialVal L f k1 * (2 * R) := by
        dsimp only [R]
        rw [← mul_assoc, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hlt : k1 < j := by
          have := (Finset.mem_filter.mp hj).2
          change k + 1 < j.val; omega
        have hge := syrPartialVal_strictMono_w15 hvmin f hf hlt
        have hexp : syrPartialVal L f j = syrPartialVal L f k1 + 1 +
            (syrPartialVal L f j - (syrPartialVal L f k1 + 1)) := by omega
        conv_lhs => rw [hexp, pow_add, pow_add, pow_one]
        ring
      rw [htail]
      dsimp only [k1]; ring
  obtain ⟨ov, hov, hfv⟩ := hsuf_fac v hv
  obtain ⟨ow, how, hfw⟩ := hsuf_fac w hw
  rw [hfv, hfw] at hsuf_eq
  have hpk1 : syrPartialVal L v ⟨k + 1, hk1_lt⟩ = syrPartialVal L w ⟨k + 1, hk1_lt⟩ :=
    two_pow_mul_odd_eq_w15 hov how hsuf_eq
  rw [syrPartialVal_succ_w15 L v k hk1_lt, syrPartialVal_succ_w15 L w k hk1_lt,
    syrPartialVal_eq_of_prefix_eq_w15 v w hpre (le_refl k)] at hpk1
  exact hk_ne (by omega)

private theorem syrBoxL2Moment_eq_of_inj_w15 {m v_min L V_max : ℕ} (hm_odd : m % 2 = 1)
    (hvmin : 1 ≤ v_min) (hV : v_min ≤ V_max) (p : ℝ) :
    syrBoxL2Moment m v_min L V_max p =
      ((m : ℝ) * ∑ k ∈ Finset.range (V_max + 1 - v_min), (p * (1 - p) ^ k) ^ 2) ^ L := by
  unfold syrBoxL2Moment; dsimp only
  let box : Finset (Fin L → ℕ) := Fintype.piFinset (fun _ : Fin L => Finset.Icc v_min V_max)
  let key : (Fin L → ℕ) → ℕ × ℕ := fun v => (syrTotalVal L v, syrAffineNum m L v)
  have hinj : Set.InjOn key (box : Set (Fin L → ℕ)) := by
    intro v hv w hw hEq
    have hv' : ∀ i, v_min ≤ v i := fun i => (Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp (Finset.mem_coe.mp hv)) i)).1
    have hw' : ∀ i, v_min ≤ w i := fun i => (Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp (Finset.mem_coe.mp hw)) i)).1
    exact syr_two_adic_injective_w15 hm_odd hvmin hv' hw' (congrArg Prod.fst hEq) (congrArg Prod.snd hEq)
  -- Each fiber over key v (v ∈ box) is the singleton {v}!
  have hsum_img : ∑ sw ∈ box.image key, (∑ v ∈ box.filter (fun v => key v = sw), syrPathWeight p v_min L v) ^ 2 =
      ∑ v ∈ box, (syrPathWeight p v_min L v) ^ 2 := by
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun v hv => ?_
    have hfilt : box.filter (fun w => key w = key v) = {v} := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun ⟨hw, hk⟩ => hinj hw hv hk, fun h => by subst h; exact ⟨hv, rfl⟩⟩
    rw [hfilt, Finset.sum_singleton]
  change ((m : ℝ) ^ L) * ∑ sw ∈ box.image key, (∑ v ∈ box.filter (fun v => key v = sw), syrPathWeight p v_min L v) ^ 2 = _
  rw [hsum_img]
  -- Factor syrPathWeight p v_min L v = ∏ i : Fin L, p * (1 - p)^(v i - v_min) on box!
  have hprod_w : ∀ v ∈ box, (syrPathWeight p v_min L v) ^ 2 =
      ∏ i : Fin L, (p * (1 - p) ^ (v i - v_min)) ^ 2 := fun v hv => by
    have hv' : ∀ i : Fin L, v_min ≤ v i := fun i => (Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp hv) i)).1
    have hsub : syrTotalVal L v - L * v_min = ∑ i : Fin L, (v i - v_min) := by
      unfold syrTotalVal
      have hadd : (∑ i : Fin L, (v i - v_min)) + L * v_min = ∑ i : Fin L, v i := by
        have hconst : L * v_min = ∑ _i : Fin L, v_min := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        rw [hconst, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (hv' i)
      omega
    unfold syrPathWeight
    rw [hsub, Finset.prod_pow, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ← Finset.prod_pow_eq_pow_sum]
  rw [Finset.sum_congr rfl hprod_w]
  have hpi : ∑ v ∈ box, ∏ i : Fin L, (p * (1 - p) ^ (v i - v_min)) ^ 2 =
      ∏ _i : Fin L, ∑ a ∈ Finset.Icc v_min V_max, (p * (1 - p) ^ (a - v_min)) ^ 2 := by
    dsimp only [box]
    exact (Finset.prod_univ_sum (t := fun _ : Fin L => Finset.Icc v_min V_max)
      (f := fun (_ : Fin L) (a : ℕ) => (p * (1 - p) ^ (a - v_min)) ^ 2)).symm
  rw [hpi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← mul_pow]
  congr 2
  refine Finset.sum_nbij (fun a => a - v_min) ?_ ?_ ?_ ?_
  · intro a ha; rw [Finset.mem_Icc] at ha; rw [Finset.mem_range]; omega
  · intro a1 ha1 a2 ha2 heq
    have h1 := Finset.mem_Icc.mp (Finset.mem_coe.mp ha1)
    have h2 := Finset.mem_Icc.mp (Finset.mem_coe.mp ha2)
    dsimp only at heq; omega
  · intro k hk
    have hklt : k < V_max + 1 - v_min := Finset.mem_range.mp (Finset.mem_coe.mp hk)
    exact ⟨k + v_min, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), by dsimp only; omega⟩
  · intro _ _; rfl

private theorem syrBoxL2Moment_collision_lower_w15 {m L V_max : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {v0 w0 : Fin L → ℕ} (hv0 : ∀ i, v0 i ≤ V_max) (hw0 : ∀ i, w0 i ≤ V_max)
    (hne : v0 ≠ w0) (hS : syrTotalVal L v0 = syrTotalVal L w0)
    (hW : syrAffineNum m L v0 = syrAffineNum m L w0) :
    ((m : ℝ) * ∑ k ∈ Finset.range (V_max + 1), (p * (1 - p) ^ k) ^ 2) ^ L +
      2 * ((m : ℝ) ^ L) * syrPathWeight p 0 L v0 * syrPathWeight p 0 L w0 ≤
    syrBoxL2Moment m 0 L V_max p := by
  unfold syrBoxL2Moment; dsimp only
  let box : Finset (Fin L → ℕ) := Fintype.piFinset (fun _ : Fin L => Finset.Icc 0 V_max)
  let key : (Fin L → ℕ) → ℕ × ℕ := fun v => (syrTotalVal L v, syrAffineNum m L v)
  let a : (Fin L → ℕ) → ℝ := fun v => syrPathWeight p 0 L v
  have ha_nn : ∀ v, 0 ≤ a v := fun v => by
    dsimp only [a]; unfold syrPathWeight
    exact mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (by linarith) _)
  have hv0_mem : v0 ∈ box := Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr ⟨Nat.zero_le _, hv0 i⟩
  have hw0_mem : w0 ∈ box := Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr ⟨Nat.zero_le _, hw0 i⟩
  have hkey_eq : key v0 = key w0 := Prod.ext hS hW
  let sw0 : ℕ × ℕ := key v0
  have hsw0_mem : sw0 ∈ box.image key := Finset.mem_image.mpr ⟨v0, hv0_mem, rfl⟩
  -- For any fiber F, (∑ F a)^2 ≥ ∑ F a^2, and for sw0 it exceeds by ≥ 2 * a v0 * a w0!
  have hfib_ge : ∀ sw ∈ box.image key,
      (∑ v ∈ box.filter (fun v => key v = sw), a v ^ 2) +
        (if sw = sw0 then 2 * a v0 * a w0 else 0) ≤
      (∑ v ∈ box.filter (fun v => key v = sw), a v) ^ 2 := by
    intro sw _
    let F := box.filter (fun v => key v = sw)
    have hsq_ge_pair : ∀ S : Finset (Fin L → ℕ), ∑ v ∈ S, a v ^ 2 ≤ (∑ v ∈ S, a v) ^ 2 := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | @insert x s hx ih =>
        rw [Finset.sum_insert hx, Finset.sum_insert hx, add_sq]
        have hcross : 0 ≤ 2 * a x * ∑ y ∈ s, a y :=
          mul_nonneg (mul_nonneg (by norm_num) (ha_nn x)) (Finset.sum_nonneg fun y _ => ha_nn y)
        linarith
    by_cases hsw : sw = sw0
    · subst hsw
      simp only [↓reduceIte]
      have hv0F : v0 ∈ F := Finset.mem_filter.mpr ⟨hv0_mem, rfl⟩
      have hw0F : w0 ∈ F := Finset.mem_filter.mpr ⟨hw0_mem, hkey_eq.symm⟩
      have hdecomp : F = insert v0 (insert w0 ((F.erase v0).erase w0)) := by
        ext x; simp only [Finset.mem_insert, Finset.mem_erase]
        by_cases hx1 : x = v0
        · subst hx1; simp [hv0F]
        · by_cases hx2 : x = w0
          · subst hx2; simp [hw0F, hx1]
          · simp [hx1, hx2]
      have hnot1 : v0 ∉ insert w0 ((F.erase v0).erase w0) := by
        simp only [Finset.mem_insert, Finset.mem_erase, not_or]
        exact ⟨hne, fun h => h.2.1 rfl⟩
      have hnot2 : w0 ∉ (F.erase v0).erase w0 := by
        simp only [Finset.mem_erase]; intro h; exact h.1 rfl
      let R := (F.erase v0).erase w0
      have h1 : ∑ v ∈ F, a v = a v0 + a w0 + ∑ v ∈ R, a v := by
        rw [hdecomp, Finset.sum_insert hnot1, Finset.sum_insert hnot2]; ring
      have h2 : ∑ v ∈ F, a v ^ 2 = a v0 ^ 2 + a w0 ^ 2 + ∑ v ∈ R, a v ^ 2 := by
        rw [hdecomp, Finset.sum_insert hnot1, Finset.sum_insert hnot2]; ring
      have hR := hsq_ge_pair R
      have hRnn : 0 ≤ ∑ v ∈ R, a v := Finset.sum_nonneg fun y _ => ha_nn y
      have hcrossR : 0 ≤ 2 * (a v0 + a w0) * ∑ v ∈ R, a v :=
        mul_nonneg (mul_nonneg (by norm_num) (add_nonneg (ha_nn v0) (ha_nn w0))) hRnn
      rw [h1, h2]
      nlinarith
    · simp only [hsw, ↓reduceIte, add_zero]
      exact hsq_ge_pair F
  have hsum_le := Finset.sum_le_sum hfib_ge
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq' (box.image key) sw0] at hsum_le
  simp only [hsw0_mem, ↓reduceIte] at hsum_le
  -- Collapse ∑_{sw ∈ image} ∑_{v ∈ filter} a v ^ 2 = ∑_{v ∈ box} a v ^ 2
  have hpart' : ∑ sw ∈ box.image key, ∑ v ∈ box.filter (fun v => key v = sw), a v ^ 2 =
      ∑ v ∈ box, a v ^ 2 :=
    Finset.sum_fiberwise_of_maps_to (g := key) (fun v hv => Finset.mem_image_of_mem key hv) _
  rw [hpart'] at hsum_le
  -- Compute ∑_{v ∈ box} a v ^ 2 = (∑ k ∈ range (V_max + 1), (p * (1 - p)^k)^2)^L
  have hprod_a : ∀ v ∈ box, a v ^ 2 = ∏ i : Fin L, (p * (1 - p) ^ (v i)) ^ 2 := fun v _ => by
    dsimp only [a]; unfold syrPathWeight syrTotalVal
    simp only [mul_zero, Nat.sub_zero]
    rw [Finset.prod_pow, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ← Finset.prod_pow_eq_pow_sum]
  have hbox_sq : ∑ v ∈ box, a v ^ 2 = (∑ k ∈ Finset.range (V_max + 1), (p * (1 - p) ^ k) ^ 2) ^ L := by
    rw [Finset.sum_congr rfl hprod_a]
    have hpi : ∑ v ∈ box, ∏ i : Fin L, (p * (1 - p) ^ (v i)) ^ 2 =
        ∏ _i : Fin L, ∑ k ∈ Finset.Icc 0 V_max, (p * (1 - p) ^ k) ^ 2 :=
      (Finset.prod_univ_sum (t := fun _ : Fin L => Finset.Icc 0 V_max)
        (f := fun (_ : Fin L) (k : ℕ) => (p * (1 - p) ^ k) ^ 2)).symm
    rw [hpi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    have hIcc : Finset.Icc 0 V_max = Finset.range (V_max + 1) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_range]; omega
    rw [hIcc]
  rw [hbox_sq] at hsum_le
  have hmL_nn : (0 : ℝ) ≤ (m : ℝ) ^ L := by positivity
  have hmul := mul_le_mul_of_nonneg_left hsum_le hmL_nn
  rw [mul_add, ← mul_pow] at hmul
  dsimp only [a] at hmul
  linarith

private theorem sum_geom_sq_closed_w15 (n : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∑ k ∈ Finset.range n, (p * (1 - p) ^ k) ^ 2 =
      (p / (2 - p)) * (1 - (1 - p) ^ (2 * n)) := by
  have hrew : ∀ k : ℕ, (p * (1 - p) ^ k) ^ 2 = p ^ 2 * ((1 - p) ^ 2) ^ k := fun k => by
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm k 2]
  simp_rw [hrew, ← Finset.mul_sum]
  have hne : (1 - p) ^ 2 ≠ 1 := by nlinarith
  rw [geom_sum_eq hne]
  have h1 : (1 - p) ^ 2 - 1 = -(p * (2 - p)) := by ring
  have h2 : ((1 - p) ^ 2) ^ n = (1 - p) ^ (2 * n) := by rw [← pow_mul]
  have h2mp : 2 - p ≠ 0 := by linarith
  rw [h1, h2]
  field_simp [hp0.ne', h2mp]
  ring

private theorem syr_L3_zero_collision_w15 {m : ℕ} (hm_odd : m % 2 = 1) (v w : Fin 3 → ℕ)
    (hS : syrTotalVal 3 v = syrTotalVal 3 w) (hW : syrAffineNum m 3 v = syrAffineNum m 3 w) :
    v = w := by
  have hW_exp : ∀ f : Fin 3 → ℕ, syrAffineNum m 3 f = m ^ 2 + m * 2 ^ f 0 + 2 ^ (f 0 + f 1) := fun f => by
    unfold syrAffineNum syrPartialVal
    rw [Fin.sum_univ_three]
    have h0 : Finset.univ.filter (fun i : Fin 3 => i < 0) = ∅ := by decide
    have h1 : Finset.univ.filter (fun i : Fin 3 => i < 1) = {0} := by decide
    have h2 : Finset.univ.filter (fun i : Fin 3 => i < 2) = {0, 1} := by decide
    rw [h0, h1, h2]
    simp only [Finset.sum_empty, Finset.sum_singleton, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1),
      Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, mul_one]
    norm_num
  rw [hW_exp v, hW_exp w] at hW
  have hS_exp : v 0 + v 1 + v 2 = w 0 + w 1 + w 2 := by
    unfold syrTotalVal at hS; rwa [Fin.sum_univ_three, Fin.sum_univ_three] at hS
  have hcore : ∀ (a b a' b' : ℕ), a ≤ b → a' ≤ b' → a < a' →
      m * 2 ^ a + 2 ^ b ≠ m * 2 ^ a' + 2 ^ b' := by
    intro a b a' b' _ ha'b' haa' heq
    have hm_pos : 1 ≤ m := by omega
    have h2lt : 2 ^ a < 2 ^ a' := Nat.pow_lt_pow_right (by decide) haa'
    have hmlt : m * 2 ^ a < m * 2 ^ a' := Nat.mul_lt_mul_of_pos_left h2lt hm_pos
    have h2blt : 2 ^ b' < 2 ^ b := by omega
    have hb'lt : b' < b := by
      by_contra hge
      have := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_lt hge)
      omega
    have hsub : m * 2 ^ a * (2 ^ (a' - a) - 1) = 2 ^ b' * (2 ^ (b - b') - 1) := by
      have ha1 : 2 ^ a * 2 ^ (a' - a) = 2 ^ a' := by rw [← pow_add]; congr 1; omega
      have hb1 : 2 ^ b' * 2 ^ (b - b') = 2 ^ b := by rw [← pow_add]; congr 1; omega
      have ha2 : 1 ≤ 2 ^ (a' - a) := Nat.one_le_pow _ _ (by decide)
      have hb2 : 1 ≤ 2 ^ (b - b') := Nat.one_le_pow _ _ (by decide)
      zify [ha2, hb2]
      have hz : (m : ℤ) * (2 : ℤ) ^ a + (2 : ℤ) ^ b = (m : ℤ) * (2 : ℤ) ^ a' + (2 : ℤ) ^ b' := by
        exact_mod_cast heq
      have hza : (2 : ℤ) ^ a * (2 : ℤ) ^ (a' - a) = (2 : ℤ) ^ a' := by exact_mod_cast ha1
      have hzb : (2 : ℤ) ^ b' * (2 : ℤ) ^ (b - b') = (2 : ℤ) ^ b := by exact_mod_cast hb1
      nlinarith
    have hodd1 : (m * (2 ^ (a' - a) - 1)) % 2 = 1 := by
      have h2e : 2 ^ (a' - a) % 2 = 0 := by
        have h1 : a' - a = (a' - a - 1) + 1 := by omega
        rw [h1, pow_succ']; simp
      have h2ge : 2 ≤ 2 ^ (a' - a) := by
        have h1 : a' - a = (a' - a - 1) + 1 := by omega
        rw [h1, pow_succ']; have := Nat.one_le_pow (a' - a - 1) 2 (by decide); omega
      rw [Nat.mul_mod, hm_odd]; omega
    have hodd2 : (2 ^ (b - b') - 1) % 2 = 1 := by
      have h2e : 2 ^ (b - b') % 2 = 0 := by
        have h1 : b - b' = (b - b' - 1) + 1 := by omega
        rw [h1, pow_succ']; simp
      have h2ge : 2 ≤ 2 ^ (b - b') := by
        have h1 : b - b' = (b - b' - 1) + 1 := by omega
        rw [h1, pow_succ']; have := Nat.one_le_pow (b - b' - 1) 2 (by decide); omega
      omega
    have hre : 2 ^ a * (m * (2 ^ (a' - a) - 1)) = 2 ^ b' * (2 ^ (b - b') - 1) := by
      calc 2 ^ a * (m * (2 ^ (a' - a) - 1)) = m * 2 ^ a * (2 ^ (a' - a) - 1) := by ring
        _ = 2 ^ b' * (2 ^ (b - b') - 1) := hsub
    have hab' := two_pow_mul_odd_eq_w15 hodd1 hodd2 hre
    omega
  have hv0w0 : v 0 = w 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hcore (v 0) (v 0 + v 1) (w 0) (w 0 + w 1) (by omega) (by omega) hlt (by omega)
    · exact hcore (w 0) (w 0 + w 1) (v 0) (v 0 + v 1) (by omega) (by omega) hgt (by omega)
  have hv1w1 : v 1 = w 1 := by
    rw [hv0w0] at hW
    have h2eq : 2 ^ (w 0 + v 1) = 2 ^ (w 0 + w 1) := by omega
    have heq := Nat.pow_right_injective (by decide : 2 ≤ 2) h2eq
    omega
  have hv2w2 : v 2 = w 2 := by omega
  funext i; fin_cases i
  · exact hv0w0
  · exact hv1w1
  · exact hv2w2

private theorem syrAffineNum_four_eval_w15 (m : ℕ) (v : Fin 4 → ℕ) :
    syrAffineNum m 4 v =
      m ^ 3 + m ^ 2 * 2 ^ v 0 + m * 2 ^ (v 0 + v 1) + 2 ^ (v 0 + v 1 + v 2) := by
  unfold syrAffineNum syrPartialVal
  rw [Fin.sum_univ_four]
  have h0 : Finset.univ.filter (fun i : Fin 4 => i < 0) = ∅ := by decide
  have h1 : Finset.univ.filter (fun i : Fin 4 => i < 1) = {0} := by decide
  have h2 : Finset.univ.filter (fun i : Fin 4 => i < 2) = {0, 1} := by decide
  have h3 : Finset.univ.filter (fun i : Fin 4 => i < 3) = {0, 1, 2} := by decide
  rw [h0, h1, h2, h3]
  simp only [Finset.sum_empty, Finset.sum_singleton, Finset.sum_insert, Finset.mem_insert,
    Finset.mem_singleton, show ¬((0 : Fin 4) = 1) by decide, show ¬((0 : Fin 4) = 2) by decide,
    show ¬((1 : Fin 4) = 2) by decide, or_self, not_false_eq_true, Fin.val_zero, Fin.val_one,
    Fin.val_two, show (3 : Fin 4).val = 3 by decide, pow_zero, mul_one, add_assoc]
  norm_num

private theorem syrAffineNum_five_eval_w15 (m : ℕ) (v : Fin 5 → ℕ) :
    syrAffineNum m 5 v =
      m ^ 4 + m ^ 3 * 2 ^ v 0 + m ^ 2 * 2 ^ (v 0 + v 1) + m * 2 ^ (v 0 + v 1 + v 2) +
        2 ^ (v 0 + v 1 + v 2 + v 3) := by
  unfold syrAffineNum syrPartialVal
  rw [Fin.sum_univ_five]
  have h0 : Finset.univ.filter (fun i : Fin 5 => i < 0) = ∅ := by decide
  have h1 : Finset.univ.filter (fun i : Fin 5 => i < 1) = {0} := by decide
  have h2 : Finset.univ.filter (fun i : Fin 5 => i < 2) = {0, 1} := by decide
  have h3 : Finset.univ.filter (fun i : Fin 5 => i < 3) = {0, 1, 2} := by decide
  have h4 : Finset.univ.filter (fun i : Fin 5 => i < 4) = {0, 1, 2, 3} := by decide
  rw [h0, h1, h2, h3, h4]
  simp only [Finset.sum_empty, Finset.sum_singleton, Finset.sum_insert, Finset.mem_insert,
    Finset.mem_singleton, show ¬((0 : Fin 5) = 1) by decide, show ¬((0 : Fin 5) = 2) by decide,
    show ¬((0 : Fin 5) = 3) by decide, show ¬((1 : Fin 5) = 2) by decide,
    show ¬((1 : Fin 5) = 3) by decide, show ¬((2 : Fin 5) = 3) by decide,
    or_self, not_false_eq_true, Fin.val_zero, Fin.val_one, Fin.val_two,
    show (3 : Fin 5).val = 3 by decide, show (4 : Fin 5).val = 4 by decide,
    pow_zero, mul_one, add_assoc]
  norm_num

/-- **EXACT `2`-ADIC COLLISION-FREE INJECTIVITY (`[KA1A]` + `[KB1A]`) & SUBCRITICAL `SHIFT` SEPARATION**:
1. **`3`-Line Exact `2`-Adic Injectivity (`∀ odd m ≥ 3, v_min ≥ 1, L ≥ 1`)**:
   `v ↦ (syrTotalVal L v, syrAffineNum m L v)` is globally injective on `{v | ∀ i, v_min ≤ v i}`.
2. **Exact Finite-Box `L^2` Moment Factorization (`∀ odd m ≥ 3, v_min ≥ 1, L ≥ 1, V_max ≥ v_min, p ∈ (0, 1)`)**:
   `syrBoxL2Moment m v_min L V_max p = (m · ∑_{k=0}^{V_max - v_min} (p (1-p)^k)^2)^L < (m p / (2 - p))^L`.
3. **`2`-Line Universal `L ≤ 3` Zero-Collision EVEN at `v_min = 0` (`∀ odd m ≥ 3`)**:
   For `L = 1, 2, 3`, `v ↦ (S(v), W_m(v))` is globally injective with NO lower bound (`v_min = 0`).
4. **Universal `L = 4` `SHIFT` Collision Law (`v_min = 0`)**:
   - Whenever `m (m + 1) = 2^A - 2^B` (`1 ≤ B < A`), `![0, 0, A, 0]` and `![1, 0, B - 1, A - B]` collide (`S = A`)!
   - Infinite Mersenne family (`∀ k ≥ 2`): `m = 2^k - 1` collides at `L = 4` (`A = 2k, B = k`).
   - Non-Mersenne hits: `m = 5` (`L = 4`, `S = 5`), `m = 21` (`L = 4`, `S = 9`, `21^2 + 3·21 = 2^9 - 2^3`),
     and `m = 9` (`L = 5`, `S = 8`).
5. **Rigorous Strict Subcritical `TRUE < 1 < SHIFT` Separation**:
   - Explicit Collatz `m = 3, L = 4, p = 4999 / 10000 < 1 / 2` (`Λ(3, p) < 1`):
     `∀ V_max ≥ 1, syrBoxL2Moment 3 1 4 V_max p < 1`, YET `∀ V_max ≥ 6, 1 < syrBoxL2Moment 3 0 4 V_max p`!
   - **Universal ALL-Mersenne (`∀ k ≥ 2`, `m = 2^k - 1`) Subcritical Separation**:
     `∃ p ∈ (0, 2 / (m + 1)), ∃ V₀, ∀ V_max ≥ V₀, syrBoxL2Moment m 1 4 V_max p < 1 ∧ 1 < syrBoxL2Moment m 0 4 V_max p`! -/
theorem exact_two_adic_collision_free_injectivity_and_shift_subcritical_separation :
    (∀ (m v_min L : ℕ), m % 2 = 1 → 1 ≤ v_min →
      ∀ (v w : Fin L → ℕ), (∀ i, v_min ≤ v i) → (∀ i, v_min ≤ w i) →
      syrTotalVal L v = syrTotalVal L w → syrAffineNum m L v = syrAffineNum m L w → v = w) ∧
    (∀ (m v_min L V_max : ℕ) (p : ℝ), m % 2 = 1 → 1 ≤ v_min → 1 ≤ L → v_min ≤ V_max →
      0 < p → p < 1 →
      syrBoxL2Moment m v_min L V_max p =
        ((m : ℝ) * ∑ k ∈ Finset.range (V_max + 1 - v_min), (p * (1 - p) ^ k) ^ 2) ^ L ∧
      syrBoxL2Moment m v_min L V_max p < ((m : ℝ) * p / (2 - p)) ^ L) ∧
    (∀ (m : ℕ), m % 2 = 1 →
      (∀ v w : Fin 1 → ℕ, syrTotalVal 1 v = syrTotalVal 1 w → v = w) ∧
      (∀ v w : Fin 2 → ℕ, syrTotalVal 2 v = syrTotalVal 2 w → syrAffineNum m 2 v = syrAffineNum m 2 w → v = w) ∧
      (∀ v w : Fin 3 → ℕ, syrTotalVal 3 v = syrTotalVal 3 w → syrAffineNum m 3 v = syrAffineNum m 3 w → v = w)) ∧
    ((∀ (m A B : ℕ), 1 ≤ B → B < A → m * (m + 1) = 2 ^ A - 2 ^ B →
      let v : Fin 4 → ℕ := ![0, 0, A, 0]
      let w : Fin 4 → ℕ := ![1, 0, B - 1, A - B]
      v ≠ w ∧ syrTotalVal 4 v = A ∧ syrTotalVal 4 w = A ∧ syrAffineNum m 4 v = syrAffineNum m 4 w) ∧
     (∀ k : ℕ, 2 ≤ k → (2 ^ k - 1) * ((2 ^ k - 1) + 1) = 2 ^ (2 * k) - 2 ^ k) ∧
     (5 * (5 + 1) = 2 ^ 5 - 2 ^ 1) ∧
     ((![0, 0, 9, 0] : Fin 4 → ℕ) ≠ ![1, 1, 1, 6] ∧
       syrTotalVal 4 ![0, 0, 9, 0] = syrTotalVal 4 ![1, 1, 1, 6] ∧
       syrAffineNum 21 4 ![0, 0, 9, 0] = syrAffineNum 21 4 ![1, 1, 1, 6]) ∧
     ((![0, 0, 6, 2, 0] : Fin 5 → ℕ) ≠ ![1, 0, 0, 1, 6] ∧
       syrTotalVal 5 ![0, 0, 6, 2, 0] = syrTotalVal 5 ![1, 0, 0, 1, 6] ∧
       syrAffineNum 9 5 ![0, 0, 6, 2, 0] = syrAffineNum 9 5 ![1, 0, 0, 1, 6])) ∧
    (((3 : ℝ) * (4999 / 10000 : ℝ) / (2 - (4999 / 10000 : ℝ)) < 1 ∧
      (∀ V_max : ℕ, 1 ≤ V_max → syrBoxL2Moment 3 1 4 V_max (4999 / 10000) < 1) ∧
      (∀ V_max : ℕ, 6 ≤ V_max → 1 < syrBoxL2Moment 3 0 4 V_max (4999 / 10000))) ∧
     (∀ k : ℕ, 2 ≤ k →
      let m : ℕ := 2 ^ k - 1
      ∃ p : ℝ, 0 < p ∧ p < 2 / ((m : ℝ) + 1) ∧
        ∃ V0 : ℕ, 1 ≤ V0 ∧ ∀ V_max : ℕ, V0 ≤ V_max →
          syrBoxL2Moment m 1 4 V_max p < 1 ∧ 1 < syrBoxL2Moment m 0 4 V_max p)) := by
  have h1 : ∀ (m v_min L : ℕ), m % 2 = 1 → 1 ≤ v_min →
      ∀ (v w : Fin L → ℕ), (∀ i, v_min ≤ v i) → (∀ i, v_min ≤ w i) →
      syrTotalVal L v = syrTotalVal L w → syrAffineNum m L v = syrAffineNum m L w → v = w :=
    fun _ _ _ hm hv _ _ h1 h2 hS hW => syr_two_adic_injective_w15 hm hv h1 h2 hS hW
  have h2 : ∀ (m v_min L V_max : ℕ) (p : ℝ), m % 2 = 1 → 1 ≤ v_min → 1 ≤ L → v_min ≤ V_max →
      0 < p → p < 1 →
      syrBoxL2Moment m v_min L V_max p =
        ((m : ℝ) * ∑ k ∈ Finset.range (V_max + 1 - v_min), (p * (1 - p) ^ k) ^ 2) ^ L ∧
      syrBoxL2Moment m v_min L V_max p < ((m : ℝ) * p / (2 - p)) ^ L := by
    intro m v_min L V_max p hm hv hL hV hp0 hp1
    have heq := syrBoxL2Moment_eq_of_inj_w15 hm hv hV p (L := L)
    refine ⟨heq, ?_⟩
    rw [heq, sum_geom_sq_closed_w15 _ hp0 hp1]
    have hbase_lt : (m : ℝ) * (p / (2 - p) * (1 - (1 - p) ^ (2 * (V_max + 1 - v_min)))) <
        (m : ℝ) * p / (2 - p) := by
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      have hq_pos : 0 < (1 - p) ^ (2 * (V_max + 1 - v_min)) := pow_pos (by linarith) _
      have hfac : (m : ℝ) * (p / (2 - p)) > 0 := by
        have h2mp : 0 < 2 - p := by linarith
        positivity
      have hmul_eq : (m : ℝ) * (p / (2 - p)) = (m : ℝ) * p / (2 - p) := by ring
      nlinarith
    have hbase_nn : 0 ≤ (m : ℝ) * (p / (2 - p) * (1 - (1 - p) ^ (2 * (V_max + 1 - v_min)))) := by
      have h1mp_lt1 : (1 - p) ^ (2 * (V_max + 1 - v_min)) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
      have h2mp : 0 < 2 - p := by linarith
      exact mul_nonneg (Nat.cast_nonneg m) (mul_nonneg (div_nonneg hp0.le h2mp.le) (by linarith))
    exact pow_lt_pow_left₀ hbase_lt hbase_nn (by omega)
  have h3 : ∀ (m : ℕ), m % 2 = 1 →
      (∀ v w : Fin 1 → ℕ, syrTotalVal 1 v = syrTotalVal 1 w → v = w) ∧
      (∀ v w : Fin 2 → ℕ, syrTotalVal 2 v = syrTotalVal 2 w → syrAffineNum m 2 v = syrAffineNum m 2 w → v = w) ∧
      (∀ v w : Fin 3 → ℕ, syrTotalVal 3 v = syrTotalVal 3 w → syrAffineNum m 3 v = syrAffineNum m 3 w → v = w) := by
    intro m hm
    refine ⟨?_, ?_, syr_L3_zero_collision_w15 hm⟩
    · intro v w hS
      unfold syrTotalVal at hS; rw [Fin.sum_univ_one, Fin.sum_univ_one] at hS
      funext i; fin_cases i; exact hS
    · intro v w hS hW
      have hS2 : v 0 + v 1 = w 0 + w 1 := by
        unfold syrTotalVal at hS; rwa [Fin.sum_univ_two, Fin.sum_univ_two] at hS
      have hW2 : ∀ f : Fin 2 → ℕ, syrAffineNum m 2 f = m + 2 ^ f 0 := fun f => by
        unfold syrAffineNum syrPartialVal; rw [Fin.sum_univ_two]
        have h0 : Finset.univ.filter (fun i : Fin 2 => i < 0) = ∅ := by decide
        have h1 : Finset.univ.filter (fun i : Fin 2 => i < 1) = {0} := by decide
        rw [h0, h1]
        simp only [Finset.sum_empty, Finset.sum_singleton, Fin.val_zero, Fin.val_one,
          pow_zero, mul_one]
        norm_num
      rw [hW2 v, hW2 w] at hW
      have h0 : v 0 = w 0 := Nat.pow_right_injective (by decide : 2 ≤ 2) (Nat.add_left_cancel hW)
      funext i; fin_cases i
      · exact h0
      · change v 1 = w 1; omega
  have h4a : ∀ (m A B : ℕ), 1 ≤ B → B < A → m * (m + 1) = 2 ^ A - 2 ^ B →
      let v : Fin 4 → ℕ := ![0, 0, A, 0]
      let w : Fin 4 → ℕ := ![1, 0, B - 1, A - B]
      v ≠ w ∧ syrTotalVal 4 v = A ∧ syrTotalVal 4 w = A ∧ syrAffineNum m 4 v = syrAffineNum m 4 w := by
    intro m A B hB hBA hmAB v w
    have hne : v ≠ w := fun h => by
      have := congrFun h 0
      simp only [v, w, Matrix.cons_val_zero] at this; omega
    have hSv : syrTotalVal 4 v = A := by
      unfold syrTotalVal; rw [Fin.sum_univ_four]; dsimp only [v]; simp
    have hSw : syrTotalVal 4 w = A := by
      unfold syrTotalVal; rw [Fin.sum_univ_four]; dsimp only [w]; simp; omega
    have hWvw : syrAffineNum m 4 v = syrAffineNum m 4 w := by
      rw [syrAffineNum_four_eval_w15, syrAffineNum_four_eval_w15]
      dsimp only [v, w]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        zero_add, add_zero, pow_zero, pow_one, mul_one]
      have h2le : 2 ^ B ≤ 2 ^ A := Nat.pow_le_pow_right (by decide) (by omega)
      have h1B : 1 + (B - 1) = B := by omega
      rw [h1B]
      zify [h2le] at hmAB ⊢
      nlinarith
    exact ⟨hne, hSv, hSw, hWvw⟩
  have h4mers : ∀ k : ℕ, 2 ≤ k → (2 ^ k - 1) * ((2 ^ k - 1) + 1) = 2 ^ (2 * k) - 2 ^ k := by
    intro k hk
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    have h2 : 2 ^ k ≤ 2 ^ (2 * k) := Nat.pow_le_pow_right (by decide) (by omega)
    have hsq : 2 ^ (2 * k) = 2 ^ k * 2 ^ k := by rw [← pow_add]; congr 1; omega
    zify [h1, h2]
    have hsqZ : ((2 ^ (2 * k) : ℕ) : ℤ) = ((2 ^ k : ℕ) : ℤ) * ((2 ^ k : ℕ) : ℤ) := by exact_mod_cast hsq
    push_cast at hsqZ ⊢
    nlinarith
  have h4_21 : (![0, 0, 9, 0] : Fin 4 → ℕ) ≠ ![1, 1, 1, 6] ∧
      syrTotalVal 4 ![0, 0, 9, 0] = syrTotalVal 4 ![1, 1, 1, 6] ∧
      syrAffineNum 21 4 ![0, 0, 9, 0] = syrAffineNum 21 4 ![1, 1, 1, 6] := by
    refine ⟨fun h => by have := congrFun h 0; simp at this, ?_, ?_⟩
    · unfold syrTotalVal; rw [Fin.sum_univ_four, Fin.sum_univ_four]; decide
    · rw [syrAffineNum_four_eval_w15, syrAffineNum_four_eval_w15]; decide
  have h4_9 : (![0, 0, 6, 2, 0] : Fin 5 → ℕ) ≠ ![1, 0, 0, 1, 6] ∧
      syrTotalVal 5 ![0, 0, 6, 2, 0] = syrTotalVal 5 ![1, 0, 0, 1, 6] ∧
      syrAffineNum 9 5 ![0, 0, 6, 2, 0] = syrAffineNum 9 5 ![1, 0, 0, 1, 6] := by
    refine ⟨fun h => by have := congrFun h 0; simp at this, ?_, ?_⟩
    · unfold syrTotalVal; rw [Fin.sum_univ_five, Fin.sum_univ_five]; decide
    · rw [syrAffineNum_five_eval_w15, syrAffineNum_five_eval_w15]; decide
  have h5_collatz : (3 : ℝ) * (4999 / 10000 : ℝ) / (2 - (4999 / 10000 : ℝ)) < 1 ∧
      (∀ V_max : ℕ, 1 ≤ V_max → syrBoxL2Moment 3 1 4 V_max (4999 / 10000) < 1) ∧
      (∀ V_max : ℕ, 6 ≤ V_max → 1 < syrBoxL2Moment 3 0 4 V_max (4999 / 10000)) := by
    have hlam : (3 : ℝ) * (4999 / 10000 : ℝ) / (2 - (4999 / 10000 : ℝ)) < 1 := by norm_num
    refine ⟨hlam, ?_, ?_⟩
    · intro V_max hV
      have hb := (h2 3 1 4 V_max (4999 / 10000) (by decide) (by decide) (by decide) hV
        (by norm_num) (by norm_num)).2
      have h4lt : ((3 : ℝ) * (4999 / 10000 : ℝ) / (2 - (4999 / 10000 : ℝ))) ^ 4 < 1 := by norm_num
      linarith
    · intro V_max hV
      have hcoll := h4a 3 4 2 (by decide) (by decide) (by decide)
      let v0 : Fin 4 → ℕ := ![0, 0, 4, 0]
      let w0 : Fin 4 → ℕ := ![1, 0, 1, 2]
      have hlow := syrBoxL2Moment_collision_lower_w15 (m := 3) (L := 4) (V_max := V_max)
        (4999 / 10000 : ℝ) (by norm_num) (by norm_num)
        (v0 := v0) (w0 := w0)
        (fun i => by
          fin_cases i
          · simp [v0]
          · simp [v0]
          · simp [v0]; omega
          · simp [v0])
        (fun i => by fin_cases i <;> dsimp only [w0] <;> simp <;> omega)
        hcoll.1 (hcoll.2.1.trans hcoll.2.2.1.symm) hcoll.2.2.2
      rw [sum_geom_sq_closed_w15 (V_max + 1) (by norm_num) (by norm_num)] at hlow
      have hpw_v : syrPathWeight (4999 / 10000 : ℝ) 0 4 v0 = (4999 / 10000 : ℝ) ^ 4 * (1 - 4999 / 10000 : ℝ) ^ 4 := by
        unfold syrPathWeight; rw [hcoll.2.1]
      have hpw_w : syrPathWeight (4999 / 10000 : ℝ) 0 4 w0 = (4999 / 10000 : ℝ) ^ 4 * (1 - 4999 / 10000 : ℝ) ^ 4 := by
        unfold syrPathWeight; rw [hcoll.2.2.1]
      rw [hpw_v, hpw_w] at hlow
      have hq_le : (1 - (4999 / 10000 : ℝ)) ^ (2 * (V_max + 1)) ≤ (1 - (4999 / 10000 : ℝ)) ^ 14 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      have hbase_le : (3 : ℝ) * ((4999 / 10000 : ℝ) / (2 - 4999 / 10000 : ℝ) * (1 - (1 - 4999 / 10000 : ℝ) ^ 14)) ≤
          (3 : ℝ) * ((4999 / 10000 : ℝ) / (2 - 4999 / 10000 : ℝ) * (1 - (1 - 4999 / 10000 : ℝ) ^ (2 * (V_max + 1)))) := by
        nlinarith
      have hpow_le : ((3 : ℝ) * ((4999 / 10000 : ℝ) / (2 - 4999 / 10000 : ℝ) * (1 - (1 - 4999 / 10000 : ℝ) ^ 14))) ^ 4 ≤
          ((3 : ℝ) * ((4999 / 10000 : ℝ) / (2 - 4999 / 10000 : ℝ) * (1 - (1 - 4999 / 10000 : ℝ) ^ (2 * (V_max + 1))))) ^ 4 :=
        pow_le_pow_left₀ (by norm_num) hbase_le 4
      have hnum : (1 : ℝ) <
          ((3 : ℝ) * ((4999 / 10000 : ℝ) / (2 - 4999 / 10000 : ℝ) * (1 - (1 - 4999 / 10000 : ℝ) ^ 14))) ^ 4 +
          2 * ((3 : ℝ) ^ 4) * ((4999 / 10000 : ℝ) ^ 4 * (1 - 4999 / 10000 : ℝ) ^ 4) *
            ((4999 / 10000 : ℝ) ^ 4 * (1 - 4999 / 10000 : ℝ) ^ 4) := by norm_num
      linarith
  have h5_mers : ∀ k : ℕ, 2 ≤ k →
      let m : ℕ := 2 ^ k - 1
      ∃ p : ℝ, 0 < p ∧ p < 2 / ((m : ℝ) + 1) ∧
        ∃ V0 : ℕ, 1 ≤ V0 ∧ ∀ V_max : ℕ, V0 ≤ V_max →
          syrBoxL2Moment m 1 4 V_max p < 1 ∧ 1 < syrBoxL2Moment m 0 4 V_max p := by
    intro k hk m
    have hm_ge3 : 3 ≤ m := by
      dsimp only [m]
      have : 4 ≤ 2 ^ k := by
        calc 4 = 2 ^ 2 := by decide
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
      omega
    have hm_odd : m % 2 = 1 := by
      dsimp only [m]
      have h2e : 2 ^ k % 2 = 0 := by
        have h1 : k = (k - 1) + 1 := by omega
        rw [h1, pow_succ']; simp
      have hge : 4 ≤ 2 ^ k := by
        calc 4 = 2 ^ 2 := by decide
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
      omega
    let p2 : ℝ := 2 / ((m : ℝ) + 1)
    have hp2_pos : 0 < p2 := by dsimp only [p2]; positivity
    have hp2_lt1 : p2 < 1 := by
      dsimp only [p2]; rw [div_lt_one (by positivity)]; exact_mod_cast (by omega : 2 < m + 1)
    -- At p2, (m * p2 / (2 - p2))^4 + 2 * m^4 * (p2^4 * (1 - p2)^(2*k))^2 = 1 + exc > 1!
    let f : ℝ → ℝ := fun x =>
      ((m : ℝ) * x / (2 - x)) ^ 4 + 2 * ((m : ℝ) ^ 4) * (x ^ 4 * (1 - x) ^ (2 * k)) ^ 2
    have hf_cont : ContinuousAt f p2 := by
      have h1 : ContinuousAt (fun x : ℝ => (m : ℝ) * x / (2 - x)) p2 :=
        (continuousAt_const.mul continuousAt_id).div (continuousAt_const.sub continuousAt_id) (by linarith)
      have h2' : ContinuousAt (fun x : ℝ => (x ^ 4 * (1 - x) ^ (2 * k)) ^ 2) p2 :=
        ((continuousAt_id.pow 4).mul ((continuousAt_const.sub continuousAt_id).pow (2 * k))).pow 2
      exact (h1.pow 4).add (continuousAt_const.mul h2')
    have hlam_p2 : (m : ℝ) * p2 / (2 - p2) = 1 := by
      dsimp only [p2]
      have hm0 : (m : ℝ) ≠ 0 := by positivity
      have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
      have h2m : 2 - 2 / ((m : ℝ) + 1) ≠ 0 := by
        have : 2 - 2 / ((m : ℝ) + 1) = 2 * (m : ℝ) / ((m : ℝ) + 1) := by field_simp [hm1]; ring
        rw [this]; positivity
      field_simp [hm0, hm1, h2m]; ring
    have hf_gt : 1 < f p2 := by
      dsimp only [f]; rw [hlam_p2, one_pow]
      have hpos : 0 < 2 * ((m : ℝ) ^ 4) * (p2 ^ 4 * (1 - p2) ^ (2 * k)) ^ 2 := by
        have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
        have h1mp : 0 < 1 - p2 := by linarith
        positivity
      linarith
    -- Pick p ∈ (0, p2) close enough to p2 that f p > 1!
    have hev : ∀ᶠ x in 𝓝 p2, 1 < f x := hf_cont.eventually (Ioi_mem_nhds hf_gt)
    rw [Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := hev
    let p : ℝ := p2 - min (p2 / 2) (δ / 2)
    have hp_pos : 0 < p := by
      dsimp only [p]; have := min_le_left (p2 / 2) (δ / 2); linarith
    have hp_lt_p2 : p < p2 := by
      dsimp only [p]; have : 0 < min (p2 / 2) (δ / 2) := lt_min (by linarith) (by linarith); linarith
    have hp_lt1 : p < 1 := lt_trans hp_lt_p2 hp2_lt1
    have hp_dist : dist p p2 < δ := by
      rw [Real.dist_eq]
      have h1 : p2 - p = min (p2 / 2) (δ / 2) := by dsimp only [p]; ring
      have h2' : 0 ≤ min (p2 / 2) (δ / 2) := le_min (by linarith) (by linarith)
      have h3' : min (p2 / 2) (δ / 2) ≤ δ / 2 := min_le_right _ _
      rw [abs_of_neg (by linarith), neg_sub, h1]; linarith
    have hfp_gt : 1 < f p := hδ_ball hp_dist
    -- Since (1 - p)^(2*(V+1)) → 0, choose V0 ≥ 2*k so that the truncated box sum also exceeds 1!
    let lam : ℝ := (m : ℝ) * p / (2 - p)
    have hlam_lt1 : lam < 1 := by
      dsimp only [lam]
      have h2mp : 0 < 2 - p := by linarith
      rw [div_lt_one h2mp]
      have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hp_mul : p * ((m : ℝ) + 1) < 2 := (lt_div_iff₀ hm1).mp hp_lt_p2
      linarith
    let exc : ℝ := 2 * ((m : ℝ) ^ 4) * (p ^ 4 * (1 - p) ^ (2 * k)) ^ 2
    let g : ℝ → ℝ := fun t => (lam * (1 - t)) ^ 4 + exc
    have hg_cont : ContinuousAt g 0 :=
      ((continuousAt_const.mul (continuousAt_const.sub continuousAt_id)).pow 4).add continuousAt_const
    have hg0 : 1 < g 0 := by dsimp only [g, lam, exc, f] at hfp_gt ⊢; simpa using hfp_gt
    have hlim_q : Tendsto (fun V : ℕ => (1 - p) ^ (2 * (V + 1))) atTop (𝓝 0) := by
      have hq_nn : 0 ≤ (1 - p) ^ 2 := by positivity
      have hq_lt : (1 - p) ^ 2 < 1 := by nlinarith
      have hpow : Tendsto (fun n : ℕ => ((1 - p) ^ 2) ^ n) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hq_lt
      have hshift : Tendsto (fun V : ℕ => ((1 - p) ^ 2) ^ (V + 1)) atTop (𝓝 0) :=
        hpow.comp (tendsto_add_atTop_nat 1)
      exact hshift.congr fun V => by rw [← pow_mul]
    have hgt_ev : ∀ᶠ V : ℕ in atTop, 1 < g ((1 - p) ^ (2 * (V + 1))) :=
      (hg_cont.tendsto.comp hlim_q).eventually (Ioi_mem_nhds hg0)
    rw [Filter.eventually_atTop] at hgt_ev
    obtain ⟨V1, hV1⟩ := hgt_ev
    refine ⟨p, hp_pos, hp_lt_p2, max V1 (2 * k), by omega, ?_⟩
    intro V_max hV_max
    refine ⟨?_, ?_⟩
    · have hb := (h2 m 1 4 V_max p hm_odd (by decide) (by decide) (by omega) hp_pos hp_lt1).2
      have hlam4 : lam ^ 4 < 1 := by
        have hlam_nn : 0 ≤ lam := div_nonneg (mul_nonneg (Nat.cast_nonneg _) hp_pos.le) (by linarith)
        exact pow_lt_one₀ hlam_nn hlam_lt1 (by decide)
      exact lt_trans hb hlam4
    · have hcoll := h4a m (2 * k) k (by omega) (by omega) (h4mers k hk)
      let v0 : Fin 4 → ℕ := ![0, 0, 2 * k, 0]
      let w0 : Fin 4 → ℕ := ![1, 0, k - 1, 2 * k - k]
      have hlow := syrBoxL2Moment_collision_lower_w15 (m := m) (L := 4) (V_max := V_max)
        p hp_pos.le hp_lt1.le (v0 := v0) (w0 := w0)
        (fun i => by
          fin_cases i
          · simp [v0]
          · simp [v0]
          · simp [v0]; omega
          · simp [v0])
        (fun i => by fin_cases i <;> dsimp only [w0] <;> simp <;> omega)
        hcoll.1 (hcoll.2.1.trans hcoll.2.2.1.symm) hcoll.2.2.2
      rw [sum_geom_sq_closed_w15 (V_max + 1) hp_pos hp_lt1] at hlow
      have hpw_v : syrPathWeight p 0 4 v0 = p ^ 4 * (1 - p) ^ (2 * k) := by
        unfold syrPathWeight; rw [hcoll.2.1]; simp
      have hpw_w : syrPathWeight p 0 4 w0 = p ^ 4 * (1 - p) ^ (2 * k) := by
        unfold syrPathWeight; rw [hcoll.2.2.1]; simp
      rw [hpw_v, hpw_w] at hlow
      have hgtV := hV1 V_max (le_trans (le_max_left _ _) hV_max)
      have heq_g : g ((1 - p) ^ (2 * (V_max + 1))) =
          ((m : ℝ) * (p / (2 - p) * (1 - (1 - p) ^ (2 * (V_max + 1))))) ^ 4 +
            2 * ((m : ℝ) ^ 4) * (p ^ 4 * (1 - p) ^ (2 * k)) * (p ^ 4 * (1 - p) ^ (2 * k)) := by
        dsimp only [g, lam, exc]; ring
      linarith
  exact ⟨h1, h2, h3, ⟨h4a, h4mers, by decide, h4_21, h4_9⟩, ⟨h5_collatz, h5_mers⟩⟩

-- ============================================================================
-- §2. `[KD1]` + `[KE1]` UNIVERSAL `m`-ADIC GEOMETRIC BLOCK-HADAMARD, EXACT
--     `L^2 → L^{2s}` / `L^∞` SPIKE-CRUSHING, BARRIER #19, & `2 coth(2)` LIMIT
-- ============================================================================

/-- Exact `φ`-level geometric block-Hadamard weight `φ ((1 - q^2)/(1 - q^{2φ})) q^{2 j}` (`q = 1 - p`). -/
noncomputable def geomBlockSpikeWeight (phi : ℕ) (p : ℝ) (j : ℕ) : ℝ :=
  (phi : ℝ) * ((1 - (1 - p) ^ 2) / (1 - (1 - p) ^ (2 * phi))) * (1 - p) ^ (2 * j)

/-- Exact closed-form `L^2 → L^{2 s}` single-spike kurtosis
`κ_{2s}(m, p) = φ^{s-1} ((1 - q^2)/(1 - q^{2φ}))^s ((1 - q^{2 s φ})/(1 - q^{2s}))` (`φ = m - 1, q = 1 - p`). -/
noncomputable def spikeKurtosisPow (m s : ℕ) (p : ℝ) : ℝ :=
  let phi := m - 1
  let q := 1 - p
  (phi : ℝ) ^ (s - 1) * ((1 - q ^ 2) / (1 - q ^ (2 * phi))) ^ s *
    ((1 - q ^ (2 * s * phi)) / (1 - q ^ (2 * s)))

/-- Exact closed-form `L^2 → L^4` single-spike kurtosis
`κ_4(m, p) = (m - 1) ((1 - q^2)/(1 + q^2)) ((1 + q^{2(m-1)})/(1 - q^{2(m-1)}))` (`q = 1 - p`). -/
noncomputable def spikeKurtosis4 (m : ℕ) (p : ℝ) : ℝ :=
  let phi := m - 1
  let q := 1 - p
  (phi : ℝ) * ((1 - q ^ 2) / (1 + q ^ 2)) * ((1 + q ^ (2 * phi)) / (1 - q ^ (2 * phi)))

/-- Exact closed-form `L^2 → L^∞` single-spike squared norm `d_out · max_k ‖U(k, r)‖^2 = φ (1 - q^2)/(1 - q^{2φ})`. -/
noncomputable def spikeLinfSq (m : ℕ) (p : ℝ) : ℝ :=
  let phi := m - 1
  let q := 1 - p
  (phi : ℝ) * ((1 - q ^ 2) / (1 - q ^ (2 * phi)))

/-- Shifted geometric filter `H_p^{(v_min)}(e^{-2π i c / φ} z) = p (ζ_c z)^{v_min} / (1 - (1 - p) ζ_c z)`. -/
noncomputable def geomFilterShift (phi v_min : ℕ) (p : ℝ) (z : ℂ) (c : Fin phi) : ℂ :=
  let ζ : ℂ := Complex.exp (-(2 * Real.pi * Complex.I * (c.val : ℂ) / (phi : ℂ)))
  (p : ℂ) * (ζ * z) ^ v_min / (1 - ((1 - p : ℝ) : ℂ) * (ζ * z))

private theorem root_unity_orthog_fin_w15 (phi : ℕ) (hphi : 1 ≤ phi) (a : ℕ) :
    ∑ c : Fin phi, Complex.exp (-(2 * Real.pi * Complex.I * ((c.val * a : ℕ) : ℂ) / (phi : ℂ))) =
      if a % phi = 0 then (phi : ℂ) else 0 := by
  let ω : ℂ := Complex.exp (-(2 * Real.pi * Complex.I * (a : ℂ) / (phi : ℂ)))
  have hterm : ∀ c : Fin phi,
      Complex.exp (-(2 * Real.pi * Complex.I * ((c.val * a : ℕ) : ℂ) / (phi : ℂ))) = ω ^ c.val := fun c => by
    dsimp only [ω]
    rw [← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range (fun n => ω ^ n) phi]
  by_cases ha : a % phi = 0
  · simp only [ha, ↓reduceIte]
    have hdvd : phi ∣ a := Nat.dvd_of_mod_eq_zero ha
    obtain ⟨d, hd⟩ := hdvd
    have hω1 : ω = 1 := by
      dsimp only [ω]
      have hphi_ne : (phi : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have harg : -(2 * Real.pi * Complex.I * (a : ℂ) / (phi : ℂ)) = ((-d : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        rw [hd]; push_cast; field_simp [hphi_ne]
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    simp only [hω1, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  · simp only [ha, ↓reduceIte]
    have hω_ne1 : ω ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨n, hn⟩ := h1
      have hphi_ne : (phi : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hpi_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        have h1' : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        exact mul_ne_zero (mul_ne_zero (by norm_num) h1') Complex.I_ne_zero
      have hmul : (-(a : ℂ) / (phi : ℂ)) * (2 * Real.pi * Complex.I) = (n : ℂ) * (2 * Real.pi * Complex.I) := by
        calc (-(a : ℂ) / (phi : ℂ)) * (2 * Real.pi * Complex.I)
            = -(2 * Real.pi * Complex.I * (a : ℂ) / (phi : ℂ)) := by ring
          _ = (n : ℂ) * (2 * Real.pi * Complex.I) := hn
      have hdiv : -(a : ℂ) / (phi : ℂ) = (n : ℂ) := mul_right_cancel₀ hpi_ne hmul
      have ha_eq : (((-(a : ℤ) : ℤ) : ℂ)) = ((n * (phi : ℤ) : ℤ) : ℂ) := by
        have h1' := (div_eq_iff hphi_ne).mp hdiv
        rw [Int.cast_neg, Int.cast_natCast, Int.cast_mul, Int.cast_natCast]
        exact h1'
      have ha_int : -(a : ℤ) = n * (phi : ℤ) := Int.cast_injective ha_eq
      have hdvdZ : (phi : ℤ) ∣ (a : ℤ) := ⟨-n, by linarith⟩
      have hdvd : phi ∣ a := Int.ofNat_dvd.mp hdvdZ
      exact ha (Nat.mod_eq_zero_of_dvd hdvd)
    have hω_pow : ω ^ phi = 1 := by
      dsimp only [ω]
      rw [← Complex.exp_nat_mul]
      have hphi_ne : (phi : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have harg : (phi : ℂ) * -(2 * Real.pi * Complex.I * (a : ℂ) / (phi : ℂ)) =
          ((-(a : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; field_simp [hphi_ne]
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    rw [geom_sum_eq hω_ne1, hω_pow, sub_self, zero_div]

private theorem geomFilterShift_dft_w15 (phi v_min t : ℕ) (hphi : 1 ≤ phi)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {z : ℂ} (hz : ‖z‖ = 1) :
    let j := (phi - (t + v_min) % phi) % phi
    ∑ c : Fin phi,
      Complex.exp (-(2 * Real.pi * Complex.I * ((c.val * t : ℕ) : ℂ) / (phi : ℂ))) *
        geomFilterShift phi v_min p z c =
      (phi : ℂ) * (p : ℂ) * ((1 - p : ℝ) : ℂ) ^ j * z ^ (v_min + j) /
        (1 - ((1 - p : ℝ) : ℂ) ^ phi * z ^ phi) := by
  intro j
  let qC : ℂ := ((1 - p : ℝ) : ℂ)
  have hq_norm : ‖qC‖ = 1 - p := by
    dsimp only [qC]; rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hqphi_ne : 1 - qC ^ phi * z ^ phi ≠ 0 := by
    intro h0
    have heq : qC ^ phi * z ^ phi = 1 := by linear_combination -h0
    have hn := congrArg norm heq
    rw [norm_mul, norm_pow, norm_pow, hq_norm, hz, one_pow, mul_one, norm_one] at hn
    have hlt : (1 - p) ^ phi < 1 := pow_lt_one₀ (by linarith) (by linarith) (by omega)
    linarith
  rw [eq_div_iff hqphi_ne, Finset.sum_mul]
  -- For each c, (1 - q^φ z^φ) / (1 - q ζ_c z) = ∑_{n < φ} (q ζ_c z)^n!
  have hterm_c : ∀ c : Fin phi,
      Complex.exp (-(2 * Real.pi * Complex.I * ((c.val * t : ℕ) : ℂ) / (phi : ℂ))) *
          geomFilterShift phi v_min p z c * (1 - qC ^ phi * z ^ phi) =
      ∑ n ∈ Finset.range phi,
        (p : ℂ) * qC ^ n * z ^ (v_min + n) *
          Complex.exp (-(2 * Real.pi * Complex.I * ((c.val * (t + v_min + n) : ℕ) : ℂ) / (phi : ℂ))) := by
    intro c
    let ζ : ℂ := Complex.exp (-(2 * Real.pi * Complex.I * (c.val : ℂ) / (phi : ℂ)))
    have hζ_norm : ‖ζ‖ = 1 := by
      dsimp only [ζ]
      have harg : -(2 * Real.pi * Complex.I * (c.val : ℂ) / (phi : ℂ)) =
          ((-(2 * Real.pi * (c.val : ℝ) / (phi : ℝ)) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    have hζ_phi : ζ ^ phi = 1 := by
      dsimp only [ζ]
      rw [← Complex.exp_nat_mul]
      have hphi_ne : (phi : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have harg : (phi : ℂ) * -(2 * Real.pi * Complex.I * (c.val : ℂ) / (phi : ℂ)) =
          ((-(c.val : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; field_simp [hphi_ne]
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    have hden_ne : 1 - qC * (ζ * z) ≠ 0 := by
      intro h0
      have heq : qC * (ζ * z) = 1 := by linear_combination -h0
      have hn := congrArg norm heq
      rw [norm_mul, norm_mul, hq_norm, hζ_norm, hz, mul_one, mul_one, norm_one] at hn
      linarith
    have hgeom : (1 - qC * (ζ * z)) * ∑ n ∈ Finset.range phi, (qC * (ζ * z)) ^ n =
        1 - qC ^ phi * z ^ phi := by
      have htele := mul_geom_sum (qC * (ζ * z)) phi
      have hpow : (qC * (ζ * z)) ^ phi = qC ^ phi * z ^ phi := by
        rw [mul_pow, mul_pow, hζ_phi, one_mul]
      rw [← hpow]; linear_combination -htele
    have hdiv_eq : geomFilterShift phi v_min p z c * (1 - qC ^ phi * z ^ phi) =
        (p : ℂ) * (ζ * z) ^ v_min * ∑ n ∈ Finset.range phi, (qC * (ζ * z)) ^ n := by
      unfold geomFilterShift
      change (p : ℂ) * (ζ * z) ^ v_min / (1 - qC * (ζ * z)) * (1 - qC ^ phi * z ^ phi) = _
      rw [← hgeom, ← mul_assoc, div_mul_cancel₀ _ hden_ne]
    rw [mul_assoc, hdiv_eq, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    have hζ_pow : ∀ k : ℕ, ζ ^ k = Complex.exp (-(2 * Real.pi * Complex.I * ((c.val * k : ℕ) : ℂ) / (phi : ℂ))) := by
      intro k; dsimp only [ζ]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have hexp_mul :
        Complex.exp (-(2 * Real.pi * Complex.I * ((c.val * t : ℕ) : ℂ) / (phi : ℂ))) *
          (ζ ^ v_min * ζ ^ n) =
        Complex.exp (-(2 * Real.pi * Complex.I * ((c.val * (t + v_min + n) : ℕ) : ℂ) / (phi : ℂ))) := by
      rw [hζ_pow v_min, hζ_pow n, ← Complex.exp_add, ← Complex.exp_add]
      congr 1; push_cast; ring
    rw [mul_pow, mul_pow, mul_pow, pow_add z v_min n]
    calc Complex.exp (-(2 * Real.pi * Complex.I * ((c.val * t : ℕ) : ℂ) / (phi : ℂ))) *
          ((p : ℂ) * (ζ ^ v_min * z ^ v_min) * (qC ^ n * (ζ ^ n * z ^ n)))
        = (p : ℂ) * qC ^ n * (z ^ v_min * z ^ n) *
            (Complex.exp (-(2 * Real.pi * Complex.I * ((c.val * t : ℕ) : ℂ) / (phi : ℂ))) *
              (ζ ^ v_min * ζ ^ n)) := by ring
      _ = _ := by rw [hexp_mul]
  simp_rw [hterm_c]
  rw [Finset.sum_comm]
  have hinner : ∀ n ∈ Finset.range phi,
      ∑ c : Fin phi, (p : ℂ) * qC ^ n * z ^ (v_min + n) *
        Complex.exp (-(2 * Real.pi * Complex.I * ((c.val * (t + v_min + n) : ℕ) : ℂ) / (phi : ℂ))) =
      if n = j then (phi : ℂ) * (p : ℂ) * qC ^ j * z ^ (v_min + j) else 0 := by
    intro n hn
    rw [← Finset.mul_sum, root_unity_orthog_fin_w15 phi hphi (t + v_min + n)]
    have hn_lt : n < phi := Finset.mem_range.mp hn
    have hiff : (t + v_min + n) % phi = 0 ↔ n = j := by
      have hrem_lt : (t + v_min) % phi < phi := Nat.mod_lt _ (by omega)
      have hj_lt : j < phi := Nat.mod_lt _ (by omega)
      dsimp only [j]
      rw [Nat.add_mod]
      generalize (t + v_min) % phi = r0 at hrem_lt ⊢
      have h1 : n % phi = n := Nat.mod_eq_of_lt hn_lt
      rw [h1]
      constructor
      · intro h0
        by_cases hr0 : r0 = 0
        · subst hr0; simp only [zero_add, Nat.sub_zero, Nat.mod_self] at h0 ⊢
          rwa [Nat.mod_eq_of_lt hn_lt] at h0
        · have hsub_lt : phi - r0 < phi := by omega
          rw [Nat.mod_eq_of_lt hsub_lt]
          have hsum_lt : r0 + n < 2 * phi := by omega
          have hdiv := Nat.div_add_mod (r0 + n) phi
          rw [h0, add_zero] at hdiv
          have hq1 : (r0 + n) / phi = 1 := by
            have hge1 : 1 ≤ (r0 + n) / phi := by
              by_contra hlt
              have hz : (r0 + n) / phi = 0 := Nat.lt_one_iff.mp (Nat.lt_of_not_ge hlt)
              rw [hz, mul_zero] at hdiv; omega
            have hle1 : (r0 + n) / phi ≤ 1 := by
              by_contra hgt
              have hge2 : 2 ≤ (r0 + n) / phi := Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt)
              have hmul : 2 * phi ≤ phi * ((r0 + n) / phi) := by
                calc 2 * phi = phi * 2 := by ring
                  _ ≤ phi * ((r0 + n) / phi) := Nat.mul_le_mul_left phi hge2
              omega
            omega
          rw [hq1, mul_one] at hdiv; omega
      · intro hnj; subst hnj
        by_cases hr0 : r0 = 0
        · subst hr0; simp
        · have hsub_lt : phi - r0 < phi := by omega
          rw [Nat.mod_eq_of_lt hsub_lt, show r0 + (phi - r0) = phi by omega, Nat.mod_self]
    by_cases hnj : n = j
    · subst hnj
      have h0 := hiff.mpr rfl
      simp only [h0, ↓reduceIte]; ring
    · have h0 : (t + v_min + n) % phi ≠ 0 := fun h => hnj (hiff.mp h)
      simp only [hnj, h0, ↓reduceIte, mul_zero]
  rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq' (Finset.range phi) j]
  have hj_mem : j ∈ Finset.range phi := Finset.mem_range.mpr (Nat.mod_lt _ (by omega))
  simp only [hj_mem, ↓reduceIte]; rfl

private theorem sum_geom_pow_closed_w15 (phi s : ℕ) (_hphi : 1 ≤ phi) (hs : 1 ≤ s)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    ∑ j ∈ Finset.range phi, (q ^ (2 * j)) ^ s = (1 - q ^ (2 * s * phi)) / (1 - q ^ (2 * s)) := by
  have hrew : ∀ j : ℕ, (q ^ (2 * j)) ^ s = (q ^ (2 * s)) ^ j := fun j => by
    rw [← pow_mul, ← pow_mul]; congr 1; ring
  simp_rw [hrew]
  have hne : q ^ (2 * s) ≠ 1 := (pow_lt_one₀ hq0 hq1 (by omega)).ne
  rw [geom_sum_eq hne, ← pow_mul]
  have h1 : 1 - q ^ (2 * s) ≠ 0 := sub_ne_zero.mpr hne.symm
  have h2 : q ^ (2 * s) - 1 ≠ 0 := sub_ne_zero.mpr hne
  field_simp [h1, h2]; ring

private theorem spikeKurtosis4_limit_two_coth_two_w15 :
    Tendsto (fun m : ℕ => spikeKurtosis4 m (2 / ((m : ℝ) + 1))) atTop
      (𝓝 (2 * (Real.exp 2 + Real.exp (-2)) / (Real.exp 2 - Real.exp (-2)))) := by
  -- 1. Show (1 - 2/(m+1))^(2*(m-1)) → exp(-4) via HasDerivAt Real.log 1 1!
  have hlog_slope : Tendsto (fun x : ℝ => Real.log (1 + x) / x) (𝓝[≠] 0) (𝓝 1) := by
    have hd := hasDerivAt_iff_tendsto_slope_zero.mp (Real.hasDerivAt_log one_ne_zero)
    rw [inv_one] at hd
    refine hd.congr fun x => ?_
    simp only [Real.log_one, sub_zero, smul_eq_mul, inv_mul_eq_div]
  have hx_lim : Tendsto (fun m : ℕ => -2 / ((m : ℝ) + 1)) atTop (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hinv : Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0) :=
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).congr
          fun m => (one_div _).symm
      simpa [mul_zero] using (tendsto_const_nhds (x := (-2 : ℝ))).mul hinv |>.congr fun m => by ring
    · filter_upwards [eventually_ge_atTop (1 : ℕ)] with m _
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      exact div_ne_zero (by norm_num) (by positivity)
  have hslope_m : Tendsto (fun m : ℕ => Real.log (1 + (-2 / ((m : ℝ) + 1))) / (-2 / ((m : ℝ) + 1)))
      atTop (𝓝 1) := hlog_slope.comp hx_lim
  have hcoeff_m : Tendsto (fun m : ℕ => (-4 : ℝ) * (((m : ℝ) - 1) / ((m : ℝ) + 1))) atTop (𝓝 (-4)) := by
    have hinv : Tendsto (fun m : ℕ => (2 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0) :=
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).congr
          fun m => (one_div _).symm
      simpa [mul_zero] using (tendsto_const_nhds (x := (2 : ℝ))).mul h1 |>.congr fun m => by ring
    have hrat : Tendsto (fun m : ℕ => ((m : ℝ) - 1) / ((m : ℝ) + 1)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun m : ℕ => (1 : ℝ) - 2 / ((m : ℝ) + 1)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub hinv
      rw [sub_zero] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with m _
      have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hm1]; ring
    simpa [mul_one] using (tendsto_const_nhds (x := (-4 : ℝ))).mul hrat
  have hexp_arg : Tendsto (fun m : ℕ => ((2 * (m - 1) : ℕ) : ℝ) * Real.log (1 - 2 / ((m : ℝ) + 1)))
      atTop (𝓝 (-4)) := by
    have hmul := hcoeff_m.mul hslope_m
    rw [mul_one] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with m hm
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    have hxne : -2 / ((m : ℝ) + 1) ≠ 0 := div_ne_zero (by norm_num) hm1
    have hsub_eq : 1 + -2 / ((m : ℝ) + 1) = 1 - 2 / ((m : ℝ) + 1) := by ring
    have hcast : ((2 * (m - 1) : ℕ) : ℝ) = 2 * ((m : ℝ) - 1) := by
      rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ m)]; push_cast; rfl
    rw [hsub_eq, hcast]
    field_simp [hm1, hxne]; ring
  have hq_lim : Tendsto (fun m : ℕ => (1 - 2 / ((m : ℝ) + 1)) ^ (2 * (m - 1))) atTop (𝓝 (Real.exp (-4))) := by
    have hcomp := (Real.continuous_exp.tendsto (-4)).comp hexp_arg
    refine hcomp.congr' ?_
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with m hm
    have hpos : 0 < 1 - 2 / ((m : ℝ) + 1) := by
      have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have heq : 1 - 2 / ((m : ℝ) + 1) = ((m : ℝ) - 1) / ((m : ℝ) + 1) := by field_simp [hm1.ne']; ring
      rw [heq]
      have hm_gt : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 < m)
      exact div_pos (by linarith) hm1
    change Real.exp (((2 * (m - 1) : ℕ) : ℝ) * Real.log (1 - 2 / ((m : ℝ) + 1))) = _
    rw [Real.exp_nat_mul, Real.exp_log hpos]
  -- 2. Show (m - 1) * (1 - q^2) / (1 + q^2) → 2!
  have hpre_lim : Tendsto (fun m : ℕ => ((m - 1 : ℕ) : ℝ) *
      ((1 - (1 - 2 / ((m : ℝ) + 1)) ^ 2) / (1 + (1 - 2 / ((m : ℝ) + 1)) ^ 2))) atTop (𝓝 2) := by
    have hinv1 : Tendsto (fun m : ℕ => (1 : ℝ) / (m : ℝ)) atTop (𝓝 0) :=
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).congr fun m => (one_div _).symm
    have hinv2 : Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) ^ 2)) atTop (𝓝 0) := by
      have hm := hinv1.mul hinv1
      rw [mul_zero] at hm
      exact hm.congr fun m => by ring
    have hnum : Tendsto (fun m : ℕ => 2 * (1 - 1 / (m : ℝ))) atTop (𝓝 2) := by
      simpa [sub_zero, mul_one] using
        (tendsto_const_nhds (x := (2 : ℝ))).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv1)
    have hden : Tendsto (fun m : ℕ => 1 + 1 / ((m : ℝ) ^ 2)) atTop (𝓝 1) := by
      simpa [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add hinv2
    have hq : Tendsto (fun m : ℕ => 2 * (1 - 1 / (m : ℝ)) / (1 + 1 / ((m : ℝ) ^ 2))) atTop (𝓝 2) := by
      have hq0 := hnum.div hden one_ne_zero
      rw [div_one] at hq0
      exact hq0.congr fun _ => rfl
    refine hq.congr' ?_
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with m hm
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hm1_ne : (m : ℝ) + 1 ≠ 0 := by positivity
    have hden_ne : 1 + (1 - 2 / ((m : ℝ) + 1)) ^ 2 ≠ 0 := by positivity
    have hm2_ne : 1 + 1 / ((m : ℝ) ^ 2) ≠ 0 := by positivity
    rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    field_simp [hm_ne, hm1_ne, hden_ne, hm2_ne]; ring
  -- 3. Combine both limits!
  have h1m_ne : 1 - Real.exp (-4) ≠ 0 := by
    have : Real.exp (-4) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    linarith
  have hfrac_lim : Tendsto (fun m : ℕ =>
      (1 + (1 - 2 / ((m : ℝ) + 1)) ^ (2 * (m - 1))) /
      (1 - (1 - 2 / ((m : ℝ) + 1)) ^ (2 * (m - 1)))) atTop (𝓝 ((1 + Real.exp (-4)) / (1 - Real.exp (-4)))) :=
    (tendsto_const_nhds.add hq_lim).div (tendsto_const_nhds.sub hq_lim) h1m_ne
  have hcomb := hpre_lim.mul hfrac_lim
  have hlim_eq : 2 * ((1 + Real.exp (-4)) / (1 - Real.exp (-4))) =
      2 * (Real.exp 2 + Real.exp (-2)) / (Real.exp 2 - Real.exp (-2)) := by
    have he2 : Real.exp 2 ≠ 0 := (Real.exp_pos 2).ne'
    have hdiff_ne : Real.exp 2 - Real.exp (-2) ≠ 0 := by
      have : Real.exp (-2) < Real.exp 2 := Real.exp_lt_exp.mpr (by norm_num)
      linarith
    have hmul1 : Real.exp 2 * (1 + Real.exp (-4)) = Real.exp 2 + Real.exp (-2) := by
      rw [mul_add, mul_one, ← Real.exp_add]; norm_num
    have hmul2 : Real.exp 2 * (1 - Real.exp (-4)) = Real.exp 2 - Real.exp (-2) := by
      rw [mul_sub, mul_one, ← Real.exp_add]; norm_num
    field_simp [h1m_ne, hdiff_ne]
    nlinarith [hmul1, hmul2]
  rw [hlim_eq] at hcomb
  exact hcomb.congr fun m => by unfold spikeKurtosis4; rfl

/-- **UNIVERSAL `m`-ADIC GEOMETRIC BLOCK-HADAMARD, EXACT `L^2 → L^{2s}` / `L^∞` SPIKE-CRUSHING, BARRIER #19, & `2 coth(2)` ASYMPTOTIC LAW (`[KD1]` + `[KE1]`)**:
1. **Exact Finite `φ`-Cycle Discrete Fourier Filter Identity (`∀ φ ≥ 1, v_min : ℕ, t : ℕ, p ∈ (0, 1), ‖z‖ = 1`)**:
   `∑_{c : Fin φ} e^{-2π i c t / φ} H_p^{(v_min)}(ζ_c z) = φ p q^j z^{v_min + j} / (1 - q^φ z^φ)`
   with `j = (φ - (t + v_min) % φ) % φ`.
2. **Universal Abstract `φ`-Block-Hadamard Theorem (`∀ m ≥ 2, φ = m - 1, ∀ v_min : ℕ, ∀ p ∈ (0, 1), ∀ s ≥ 1`)**:
   For ANY flat-modulus column-orthogonal equidistributed `φ`-cycle kernel `J`:
   - Exact polar isometry `U^* U = I`,
   - Universal equi-diagonal `diag(U U^*) = (1 / m) I` (`‖U‖_{2 → ∞} = 1 / √m`!),
   - `d_out · ‖U k r‖^2 = geomBlockSpikeWeight φ p ((φ - (tMod k r + v_min) % φ) % φ)` (takes ONLY `φ` geometric values!),
   - Exact `L^2 → L^{2s}` spike kurtosis `κ_{2s}(T e_r) = spikeKurtosisPow m s p` (**independent of `r, z, d_out, v_min` — Barrier #19!**),
   - Exact `s = 2` simplification `spikeKurtosisPow m 2 p = spikeKurtosis4 m p`,
   - Exact `L^2 → L^∞` max-entry spike norm `∀ k, d_out · ‖U k r‖^2 ≤ spikeLinfSq m p` with exact attainment!
3. **Exact Critical Spike-Crushing Values & `2 coth(2)` Asymptotic Law**:
   - `spikeKurtosis4 3 (1/2) = 34/25`, `spikeKurtosisPow 3 3 (1/2) = 52/25`, `spikeLinfSq 3 (1/2) = 8/5`,
   - `spikeKurtosis4 5 (1/3) = 27268/16393`, `spikeKurtosis4 7 (1/4) = 103851942/58020625`,
   - `Tendsto (fun m : ℕ => spikeKurtosis4 m (2 / (m + 1))) atTop (𝓝 (2 (e^2 + e^{-2}) / (e^2 - e^{-2})))`! -/
theorem universal_madic_geometric_block_hadamard_and_l2s_spike_crushing :
    (∀ (phi v_min t : ℕ) (p : ℝ) (z : ℂ), 1 ≤ phi → 0 < p → p < 1 → ‖z‖ = 1 →
      let j := (phi - (t + v_min) % phi) % phi
      ∑ c : Fin phi,
        Complex.exp (-(2 * Real.pi * Complex.I * ((c.val * t : ℕ) : ℂ) / (phi : ℂ))) *
          geomFilterShift phi v_min p z c =
        (phi : ℂ) * (p : ℂ) * ((1 - p : ℝ) : ℂ) ^ j * z ^ (v_min + j) /
          (1 - ((1 - p : ℝ) : ℂ) ^ phi * z ^ phi)) ∧
    (∀ (m v_min : ℕ) (hm : 2 ≤ m) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
      (K R : Type) [Fintype K] [DecidableEq K] [Fintype R] [DecidableEq R]
      (J : K → R → Fin (m - 1) → ℂ) (tMod : K → R → ℕ) (z : R → ℂ),
      let phi := m - 1
      let c0 : Fin phi := ⟨0, by omega⟩
      (0 < Fintype.card K) → (0 < Fintype.card R) → (Fintype.card K = m * Fintype.card R) →
      (∀ r, ‖z r‖ = 1) →
      (∀ k r (c : Fin phi), J k r c =
        Complex.exp (-(2 * Real.pi * Complex.I * ((c.val * tMod k r : ℕ) : ℂ) / (phi : ℂ))) * J k r c0) →
      (∀ k r, ‖J k r c0‖ ^ 2 = (m : ℝ) / ((phi : ℝ) * (Fintype.card K : ℝ))) →
      (∀ r1 r2 (c1 c2 : Fin phi),
        ∑ k : K, starRingEnd ℂ (J k r1 c1) * J k r2 c2 =
          if r1 = r2 ∧ c1 = c2 then ((m : ℝ) / (phi : ℝ) : ℂ) else 0) →
      (∀ r (a : Fin phi), ((Finset.univ.filter (fun k : K => tMod k r % phi = a.val)).card : ℝ) =
        (Fintype.card K : ℝ) / (phi : ℝ)) →
      (∀ k (a : Fin phi), ((Finset.univ.filter (fun r : R => tMod k r % phi = a.val)).card : ℝ) =
        (Fintype.card R : ℝ) / (phi : ℝ)) →
      let T : K → R → ℂ := fun k r => ∑ c : Fin phi, J k r c * geomFilterShift phi v_min p (z r) c
      let Dr : R → ℝ := fun r => Real.sqrt (∑ k : K, ‖T k r‖ ^ 2)
      let U : K → R → ℂ := fun k r => T k r / ((Dr r : ℝ) : ℂ)
      (∀ r1 r2 : R, ∑ k : K, starRingEnd ℂ (U k r1) * U k r2 = if r1 = r2 then 1 else 0) ∧
      (∀ k : K, ∑ r : R, ‖U k r‖ ^ 2 = 1 / (m : ℝ)) ∧
      (∀ k : K, ∀ r : R,
        (Fintype.card K : ℝ) * ‖U k r‖ ^ 2 =
          geomBlockSpikeWeight phi p ((phi - (tMod k r + v_min) % phi) % phi)) ∧
      (∀ (s : ℕ), 1 ≤ s → ∀ r : R,
        ((Fintype.card K : ℝ) ^ (s - 1)) * (∑ k : K, ‖T k r‖ ^ (2 * s)) /
          (∑ k : K, ‖T k r‖ ^ 2) ^ s = spikeKurtosisPow m s p) ∧
      (∀ r : R, (∀ k : K, (Fintype.card K : ℝ) * ‖U k r‖ ^ 2 ≤ spikeLinfSq m p) ∧
        ∃ k : K, (Fintype.card K : ℝ) * ‖U k r‖ ^ 2 = spikeLinfSq m p)) ∧
    ((∀ (m : ℕ) (p : ℝ), 2 ≤ m → 0 < p → p < 1 → spikeKurtosisPow m 2 p = spikeKurtosis4 m p) ∧
     spikeKurtosis4 3 (1 / 2) = 34 / 25 ∧
     spikeKurtosisPow 3 3 (1 / 2) = 52 / 25 ∧
     spikeLinfSq 3 (1 / 2) = 8 / 5 ∧
     spikeKurtosis4 5 (1 / 3) = 27268 / 16393 ∧
     spikeKurtosis4 7 (1 / 4) = 103851942 / 58020625 ∧
     Tendsto (fun m : ℕ => spikeKurtosis4 m (2 / ((m : ℝ) + 1))) atTop
       (𝓝 (2 * (Real.exp 2 + Real.exp (-2)) / (Real.exp 2 - Real.exp (-2))))) := by
  refine ⟨fun phi v_min t p z hphi hp0 hp1 hz => geomFilterShift_dft_w15 phi v_min t hphi hp0 hp1 hz,
    ?_, ?_⟩
  · intro m v_min hm p hp0 hp1 K R _ _ _ _ J tMod z phi c0 hK_pos hR_pos hKR_ratio hz hJ_shift hJ_flat hJ_orth
      hEq_col hEq_row T Dr U
    have hphi_pos : 1 ≤ phi := by dsimp only [phi]; omega
    have hphiR_pos : (0 : ℝ) < (phi : ℝ) := Nat.cast_pos.mpr (by omega)
    have hKR_pos : (0 : ℝ) < (Fintype.card K : ℝ) := Nat.cast_pos.mpr hK_pos
    have hRR_pos : (0 : ℝ) < (Fintype.card R : ℝ) := Nat.cast_pos.mpr hR_pos
    have hmR_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    let q : ℝ := 1 - p
    have hq0 : 0 < q := by dsimp only [q]; linarith
    have hq1 : q < 1 := by dsimp only [q]; linarith
    have h1mq2 : 0 < 1 - q ^ 2 := by nlinarith
    have h1mq2phi : 0 < 1 - q ^ (2 * phi) := sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (by omega))
    -- 1. Exact entry formula for T k r via geomFilterShift_dft_w15!
    let jIdx : K → R → ℕ := fun k r => (phi - (tMod k r + v_min) % phi) % phi
    have hT_entry : ∀ k r, T k r =
        J k r c0 * ((phi : ℂ) * (p : ℂ) * ((q : ℝ) : ℂ) ^ (jIdx k r) * (z r) ^ (v_min + jIdx k r) /
          (1 - ((q : ℝ) : ℂ) ^ phi * (z r) ^ phi)) := fun k r => by
      dsimp only [T]
      have hrew : ∀ c : Fin phi, J k r c * geomFilterShift phi v_min p (z r) c =
          J k r c0 * (Complex.exp (-(2 * Real.pi * Complex.I * ((c.val * tMod k r : ℕ) : ℂ) / (phi : ℂ))) *
            geomFilterShift phi v_min p (z r) c) := fun c => by rw [hJ_shift k r c]; ring
      simp_rw [hrew, ← Finset.mul_sum]
      rw [geomFilterShift_dft_w15 phi v_min (tMod k r) hphi_pos hp0 hp1 (hz r)]
    have hden_pos : ∀ r : R, 0 < ‖1 - ((q : ℝ) : ℂ) ^ phi * (z r) ^ phi‖ ^ 2 := fun r => by
      have hne : 1 - ((q : ℝ) : ℂ) ^ phi * (z r) ^ phi ≠ 0 := by
        intro h0
        have heq : ((q : ℝ) : ℂ) ^ phi * (z r) ^ phi = 1 := by linear_combination -h0
        have hn := congrArg norm heq
        rw [norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg hq0.le, hz r,
          one_pow, mul_one, norm_one] at hn
        have hlt : q ^ phi < 1 := pow_lt_one₀ hq0.le hq1 (by omega)
        linarith
      exact sq_pos_of_pos (norm_pos_iff.mpr hne)
    have hT_normSq : ∀ k r, ‖T k r‖ ^ 2 =
        ((m : ℝ) * (phi : ℝ) * p ^ 2 / ((Fintype.card K : ℝ) * ‖1 - ((q : ℝ) : ℂ) ^ phi * (z r) ^ phi‖ ^ 2)) *
          q ^ (2 * jIdx k r) := fun k r => by
      rw [hT_entry k r, norm_mul, norm_div, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow,
        Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg hp0.le, Complex.norm_real,
        Real.norm_of_nonneg hq0.le, hz r, one_pow, mul_one, mul_pow, div_pow, mul_pow, mul_pow,
        hJ_flat k r, ← pow_mul, mul_comm (jIdx k r) 2]
      have hne1 : (phi : ℝ) ≠ 0 := hphiR_pos.ne'
      have hne2 : (Fintype.card K : ℝ) ≠ 0 := hKR_pos.ne'
      have hne3 : ‖1 - ((q : ℝ) : ℂ) ^ phi * (z r) ^ phi‖ ^ 2 ≠ 0 := (hden_pos r).ne'
      field_simp [hne1, hne2, hne3]
    -- 2. Equidistribution of jIdx k r over Fin phi (both along columns and along rows)!
    have hj_bij : ∀ t : ℕ, ∀ j : Fin phi,
        (phi - (t + v_min) % phi) % phi = j.val ↔ t % phi = (2 * phi - j.val - v_min % phi) % phi := by
      intro t j
      have hjlt := j.isLt
      have htlt : t % phi < phi := Nat.mod_lt _ (by omega)
      have hvlt : v_min % phi < phi := Nat.mod_lt _ (by omega)
      have hsum : (t + v_min) % phi = (t % phi + v_min % phi) % phi := Nat.add_mod t v_min phi
      rw [hsum]
      generalize t % phi = rt at htlt ⊢
      generalize v_min % phi = rv at hvlt ⊢
      have hmod_add : ∀ x y : ℕ, (x % phi + y) % phi = (x + y) % phi := fun x y => by
        rw [Nat.add_mod x, Nat.add_mod (x % phi), Nat.mod_mod]
      have h1 : (phi - (rt + rv) % phi) % phi = j.val ↔ (rt + rv + j.val) % phi = 0 := by
        have hlt : (rt + rv) % phi < phi := Nat.mod_lt _ (by omega)
        rw [← hmod_add (rt + rv) j.val]
        generalize (rt + rv) % phi = s at hlt ⊢
        constructor
        · intro h
          by_cases hs : s = 0
          · subst hs; simp only [Nat.sub_zero, Nat.mod_self] at h
            rw [← h, zero_add, Nat.zero_mod]
          · have hsub : phi - s < phi := by omega
            rw [Nat.mod_eq_of_lt hsub] at h
            rw [← h, show s + (phi - s) = phi by omega, Nat.mod_self]
        · intro h
          by_cases hs : s = 0
          · subst hs; simp only [zero_add, Nat.sub_zero, Nat.mod_self] at h ⊢
            rw [Nat.mod_eq_of_lt hjlt] at h; exact h.symm
          · have hsub : phi - s < phi := by omega
            rw [Nat.mod_eq_of_lt hsub]
            have hdiv := Nat.div_add_mod (s + j.val) phi
            rw [h, add_zero] at hdiv
            have hq1' : (s + j.val) / phi = 1 := by
              have hge1 : 1 ≤ (s + j.val) / phi := by
                by_contra hlt'
                have hz : (s + j.val) / phi = 0 := Nat.lt_one_iff.mp (Nat.lt_of_not_ge hlt')
                rw [hz, mul_zero] at hdiv; omega
              have hle1 : (s + j.val) / phi ≤ 1 := by
                by_contra hgt
                have hge2 : 2 ≤ (s + j.val) / phi := Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt)
                have hmul : 2 * phi ≤ phi * ((s + j.val) / phi) := by
                  calc 2 * phi = phi * 2 := by ring
                    _ ≤ phi * ((s + j.val) / phi) := Nat.mul_le_mul_left phi hge2
                omega
              omega
            rw [hq1', mul_one] at hdiv; omega
      have h2 : rt = (2 * phi - j.val - rv) % phi ↔ (rt + rv + j.val) % phi = 0 := by
        have hsum_mod : (2 * phi - j.val - rv + rv + j.val) % phi = 0 := by
          have : 2 * phi - j.val - rv + rv + j.val = 2 * phi := by omega
          rw [this, Nat.mul_mod_left]
        constructor
        · intro h; rw [h]
          rw [add_assoc, hmod_add, ← add_assoc, hsum_mod]
        · intro h
          let r1 : ℕ := (2 * phi - j.val - rv) % phi
          have hr1_lt : r1 < phi := Nat.mod_lt _ (by omega)
          have hsum_eq : (rt + (rv + j.val)) % phi = (r1 + (rv + j.val)) % phi := by
            rw [show rt + (rv + j.val) = rt + rv + j.val by omega, h]
            dsimp only [r1]
            rw [hmod_add, ← add_assoc, hsum_mod]
          have hd1 := Nat.div_add_mod (rt + (rv + j.val)) phi
          have hd2 := Nat.div_add_mod (r1 + (rv + j.val)) phi
          have hdiv_eq : (rt + (rv + j.val)) / phi = (r1 + (rv + j.val)) / phi := by
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have : phi * ((rt + (rv + j.val)) / phi + 1) ≤ phi * ((r1 + (rv + j.val)) / phi) :=
                Nat.mul_le_mul_left phi hlt
              have : phi * ((rt + (rv + j.val)) / phi) + phi ≤ phi * ((r1 + (rv + j.val)) / phi) := by linarith
              omega
            · have : phi * ((r1 + (rv + j.val)) / phi + 1) ≤ phi * ((rt + (rv + j.val)) / phi) :=
                Nat.mul_le_mul_left phi hgt
              have : phi * ((r1 + (rv + j.val)) / phi) + phi ≤ phi * ((rt + (rv + j.val)) / phi) := by linarith
              omega
          change rt = r1
          rw [hdiv_eq, hsum_eq] at hd1
          omega
      exact h1.trans h2.symm
    have hcard_j_col : ∀ r (j : Fin phi),
        ((Finset.univ.filter (fun k : K => jIdx k r = j.val)).card : ℝ) = (Fintype.card K : ℝ) / (phi : ℝ) := by
      intro r j
      let a : Fin phi := ⟨(2 * phi - j.val - v_min % phi) % phi, Nat.mod_lt _ (by omega)⟩
      have hfilt : Finset.univ.filter (fun k : K => jIdx k r = j.val) =
          Finset.univ.filter (fun k : K => tMod k r % phi = a.val) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hj_bij (tMod k r) j
      rw [hfilt]; exact hEq_col r a
    have hcard_j_row : ∀ k (j : Fin phi),
        ((Finset.univ.filter (fun r : R => jIdx k r = j.val)).card : ℝ) = (Fintype.card R : ℝ) / (phi : ℝ) := by
      intro k j
      let a : Fin phi := ⟨(2 * phi - j.val - v_min % phi) % phi, Nat.mod_lt _ (by omega)⟩
      have hfilt : Finset.univ.filter (fun r : R => jIdx k r = j.val) =
          Finset.univ.filter (fun r : R => tMod k r % phi = a.val) := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hj_bij (tMod k r) j
      rw [hfilt]; exact hEq_row k a
    -- 3. Closed-form column energy ∑_k ‖T k r‖^2!
    have hcol_norm : ∀ r : R, ∑ k : K, ‖T k r‖ ^ 2 =
        ((m : ℝ) * p ^ 2 / ‖1 - ((q : ℝ) : ℂ) ^ phi * (z r) ^ phi‖ ^ 2) *
          ((1 - q ^ (2 * phi)) / (1 - q ^ 2)) := by
      intro r
      simp_rw [hT_normSq _ r, ← Finset.mul_sum]
      have hsum_j : ∑ k : K, q ^ (2 * jIdx k r) =
          ((Fintype.card K : ℝ) / (phi : ℝ)) * ((1 - q ^ (2 * phi)) / (1 - q ^ 2)) := by
        have hmaps : ∀ k ∈ (Finset.univ : Finset K), (⟨jIdx k r, Nat.mod_lt _ (by omega)⟩ : Fin phi) ∈ Finset.univ :=
          fun _ _ => Finset.mem_univ _
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun k : K => (⟨jIdx k r, Nat.mod_lt _ (by omega)⟩ : Fin phi)) hmaps]
        have hfib : ∀ j : Fin phi,
            ∑ k ∈ Finset.univ.filter (fun k : K => (⟨jIdx k r, Nat.mod_lt _ (by omega)⟩ : Fin phi) = j),
              q ^ (2 * jIdx k r) = ((Fintype.card K : ℝ) / (phi : ℝ)) * q ^ (2 * j.val) := by
          intro j
          have hfeq : Finset.univ.filter (fun k : K => (⟨jIdx k r, Nat.mod_lt _ (by omega)⟩ : Fin phi) = j) =
              Finset.univ.filter (fun k : K => jIdx k r = j.val) := by
            ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff]
          rw [hfeq]
          have hcon : ∑ k ∈ Finset.univ.filter (fun k : K => jIdx k r = j.val), q ^ (2 * jIdx k r) =
              ∑ _k ∈ Finset.univ.filter (fun k : K => jIdx k r = j.val), q ^ (2 * j.val) :=
            Finset.sum_congr rfl fun k hk => by rw [(Finset.mem_filter.mp hk).2]
          rw [hcon, Finset.sum_const, nsmul_eq_mul, hcard_j_col r j]
        simp_rw [hfib, ← Finset.mul_sum]
        rw [Fin.sum_univ_eq_sum_range (fun n => q ^ (2 * n)) phi]
        have hg := sum_geom_pow_closed_w15 phi 1 hphi_pos (by decide) hq0.le hq1
        simp only [pow_one, mul_one] at hg
        rw [hg]
      rw [hsum_j]
      have hne1 : (phi : ℝ) ≠ 0 := hphiR_pos.ne'
      have hne2 : (Fintype.card K : ℝ) ≠ 0 := hKR_pos.ne'
      have hne3 : ‖1 - ((q : ℝ) : ℂ) ^ phi * (z r) ^ phi‖ ^ 2 ≠ 0 := (hden_pos r).ne'
      field_simp [hne1, hne2, hne3]
    have hcol_pos : ∀ r : R, 0 < ∑ k : K, ‖T k r‖ ^ 2 := fun r => by
      rw [hcol_norm r]
      have hden := hden_pos r
      positivity
    have hDr_pos : ∀ r : R, 0 < Dr r := fun r => Real.sqrt_pos.mpr (hcol_pos r)
    -- 4. Exact column orthogonality T^* T = diag(Dr^2) ⇒ U^* U = I!
    have hT_orth : ∀ r1 r2 : R, ∑ k : K, starRingEnd ℂ (T k r1) * T k r2 =
        if r1 = r2 then ((∑ k : K, ‖T k r1‖ ^ 2 : ℝ) : ℂ) else 0 := by
      intro r1 r2
      by_cases hr : r1 = r2
      · subst hr; simp only [↓reduceIte]
        rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      · simp only [hr, ↓reduceIte]
        have hexp : ∀ k : K, starRingEnd ℂ (T k r1) * T k r2 =
            ∑ c1 : Fin phi, ∑ c2 : Fin phi,
              (starRingEnd ℂ (geomFilterShift phi v_min p (z r1) c1) * geomFilterShift phi v_min p (z r2) c2) *
                (starRingEnd ℂ (J k r1 c1) * J k r2 c2) := fun k => by
          dsimp only [T]
          rw [map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun c1 _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun c2 _ => ?_
          rw [map_mul]; ring
        simp_rw [hexp]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun c1 _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun c2 _ => ?_
        rw [← Finset.mul_sum, hJ_orth r1 r2 c1 c2]
        simp only [hr, false_and, ↓reduceIte, mul_zero]
    have hU_iso : ∀ r1 r2 : R, ∑ k : K, starRingEnd ℂ (U k r1) * U k r2 = if r1 = r2 then 1 else 0 := by
      intro r1 r2
      have hrew : ∀ k : K, starRingEnd ℂ (U k r1) * U k r2 =
          (((Dr r1 * Dr r2 : ℝ) : ℂ)⁻¹) * (starRingEnd ℂ (T k r1) * T k r2) := fun k => by
        dsimp only [U]
        rw [map_div₀, Complex.conj_ofReal]
        push_cast; ring
      simp_rw [hrew, ← Finset.mul_sum, hT_orth r1 r2]
      by_cases hr : r1 = r2
      · subst hr; simp only [↓reduceIte]
        have hsq : Dr r1 * Dr r1 = ∑ k : K, ‖T k r1‖ ^ 2 := Real.mul_self_sqrt (hcol_pos r1).le
        have hne : ((∑ k : K, ‖T k r1‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hcol_pos r1).ne'
        rw [hsq, inv_mul_cancel₀ hne]
      · simp only [hr, ↓reduceIte, mul_zero]
    -- 5. Exact φ-level geometric block-Hadamard entry law d_out * ‖U k r‖^2 = geomBlockSpikeWeight!
    have hU_entry : ∀ k r, (Fintype.card K : ℝ) * ‖U k r‖ ^ 2 = geomBlockSpikeWeight phi p (jIdx k r) := by
      intro k r
      dsimp only [U]
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (hDr_pos r).le, div_pow,
        Real.sq_sqrt (hcol_pos r).le, hT_normSq k r, hcol_norm r]
      unfold geomBlockSpikeWeight
      dsimp only [q] at *
      have hne1 : (m : ℝ) ≠ 0 := hmR_pos.ne'
      have hne2 : p ≠ 0 := hp0.ne'
      have hne3 : (Fintype.card K : ℝ) ≠ 0 := hKR_pos.ne'
      have hne4 : ‖1 - ((1 - p : ℝ) : ℂ) ^ phi * (z r) ^ phi‖ ≠ 0 := by
        intro h0; exact (hden_pos r).ne' (by rw [h0]; norm_num)
      have hne5 : 1 - (1 - p) ^ (2 * phi) ≠ 0 := h1mq2phi.ne'
      have hne6 : 1 - (1 - p) ^ 2 ≠ 0 := h1mq2.ne'
      generalize 1 - p = q' at hne4 hne5 hne6 ⊢
      field_simp [hne1, hne2, hne3, hne4, hne5, hne6]
    -- 6. Universal equi-diagonal diag(U U^*) = (1/m) I!
    have hU_row : ∀ k : K, ∑ r : R, ‖U k r‖ ^ 2 = 1 / (m : ℝ) := by
      intro k
      have hU_sq : ∀ r : R, ‖U k r‖ ^ 2 = (1 / (Fintype.card K : ℝ)) * geomBlockSpikeWeight phi p (jIdx k r) := fun r => by
        rw [← hU_entry k r]; field_simp [hKR_pos.ne']
      simp_rw [hU_sq, ← Finset.mul_sum]
      have hsum_row : ∑ r : R, geomBlockSpikeWeight phi p (jIdx k r) = (Fintype.card R : ℝ) := by
        have hmaps : ∀ r ∈ (Finset.univ : Finset R), (⟨jIdx k r, Nat.mod_lt _ (by omega)⟩ : Fin phi) ∈ Finset.univ :=
          fun _ _ => Finset.mem_univ _
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun r : R => (⟨jIdx k r, Nat.mod_lt _ (by omega)⟩ : Fin phi)) hmaps]
        have hfib : ∀ j : Fin phi,
            ∑ r ∈ Finset.univ.filter (fun r : R => (⟨jIdx k r, Nat.mod_lt _ (by omega)⟩ : Fin phi) = j),
              geomBlockSpikeWeight phi p (jIdx k r) =
            ((Fintype.card R : ℝ) / (phi : ℝ)) * geomBlockSpikeWeight phi p j.val := by
          intro j
          have hfeq : Finset.univ.filter (fun r : R => (⟨jIdx k r, Nat.mod_lt _ (by omega)⟩ : Fin phi) = j) =
              Finset.univ.filter (fun r : R => jIdx k r = j.val) := by
            ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff]
          rw [hfeq]
          have hcon : ∑ r ∈ Finset.univ.filter (fun r : R => jIdx k r = j.val), geomBlockSpikeWeight phi p (jIdx k r) =
              ∑ _r ∈ Finset.univ.filter (fun r : R => jIdx k r = j.val), geomBlockSpikeWeight phi p j.val :=
            Finset.sum_congr rfl fun r hr => by rw [(Finset.mem_filter.mp hr).2]
          rw [hcon, Finset.sum_const, nsmul_eq_mul, hcard_j_row k j]
        simp_rw [hfib, ← Finset.mul_sum]
        rw [Fin.sum_univ_eq_sum_range (fun n => geomBlockSpikeWeight phi p n) phi]
        unfold geomBlockSpikeWeight
        simp_rw [← Finset.mul_sum]
        have hg := sum_geom_pow_closed_w15 phi 1 hphi_pos (by decide) hq0.le hq1
        simp only [pow_one, mul_one] at hg
        dsimp only [q] at hg
        rw [hg]
        have hA : 1 - (1 - p) ^ 2 ≠ 0 := h1mq2.ne'
        have hB : 1 - (1 - p) ^ (2 * phi) ≠ 0 := h1mq2phi.ne'
        generalize 1 - (1 - p) ^ 2 = A at hA ⊢
        generalize 1 - (1 - p) ^ (2 * phi) = B at hB ⊢
        field_simp [hphiR_pos.ne', hA, hB]
      rw [hsum_row]
      have hKcast : (Fintype.card K : ℝ) = (m : ℝ) * (Fintype.card R : ℝ) := by exact_mod_cast hKR_ratio
      rw [hKcast]; field_simp [hmR_pos.ne', hRR_pos.ne']
    -- 7. Exact L^2 → L^{2s} single-spike kurtosis law!
    have hkurt : ∀ (s : ℕ), 1 ≤ s → ∀ r : R,
        ((Fintype.card K : ℝ) ^ (s - 1)) * (∑ k : K, ‖T k r‖ ^ (2 * s)) /
          (∑ k : K, ‖T k r‖ ^ 2) ^ s = spikeKurtosisPow m s p := by
      intro s hs r
      have hterm_s : ∀ k : K, ‖T k r‖ ^ (2 * s) =
          (∑ k' : K, ‖T k' r‖ ^ 2) ^ s * (‖U k r‖ ^ 2) ^ s := fun k => by
        have hTU : ‖T k r‖ ^ 2 = (∑ k' : K, ‖T k' r‖ ^ 2) * ‖U k r‖ ^ 2 := by
          dsimp only [U]
          rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (hDr_pos r).le, div_pow,
            Real.sq_sqrt (hcol_pos r).le]
          field_simp [(hcol_pos r).ne']
        rw [pow_mul, hTU, mul_pow]
      simp_rw [hterm_s, ← Finset.mul_sum]
      have hcol_ne : (∑ k' : K, ‖T k' r‖ ^ 2) ^ s ≠ 0 := pow_ne_zero s (hcol_pos r).ne'
      have hsimp : (Fintype.card K : ℝ) ^ (s - 1) * ((∑ k' : K, ‖T k' r‖ ^ 2) ^ s * ∑ k : K, (‖U k r‖ ^ 2) ^ s) /
          (∑ k' : K, ‖T k' r‖ ^ 2) ^ s =
          (Fintype.card K : ℝ) ^ (s - 1) * ∑ k : K, (‖U k r‖ ^ 2) ^ s := by
        field_simp [hcol_ne]
      rw [hsimp]
      have hU_pow : ∀ k : K, (‖U k r‖ ^ 2) ^ s =
          ((Fintype.card K : ℝ) ^ s)⁻¹ * (geomBlockSpikeWeight phi p (jIdx k r)) ^ s := fun k => by
        rw [← hU_entry k r, mul_pow]
        field_simp [pow_ne_zero s hKR_pos.ne']
      simp_rw [hU_pow, ← Finset.mul_sum]
      -- Fiber sum over j ∈ Fin phi!
      have hmaps : ∀ k ∈ (Finset.univ : Finset K), (⟨jIdx k r, Nat.mod_lt _ (by omega)⟩ : Fin phi) ∈ Finset.univ :=
        fun _ _ => Finset.mem_univ _
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun k : K => (⟨jIdx k r, Nat.mod_lt _ (by omega)⟩ : Fin phi)) hmaps]
      have hfib : ∀ j : Fin phi,
          ∑ k ∈ Finset.univ.filter (fun k : K => (⟨jIdx k r, Nat.mod_lt _ (by omega)⟩ : Fin phi) = j),
            (geomBlockSpikeWeight phi p (jIdx k r)) ^ s =
          ((Fintype.card K : ℝ) / (phi : ℝ)) * (geomBlockSpikeWeight phi p j.val) ^ s := by
        intro j
        have hfeq : Finset.univ.filter (fun k : K => (⟨jIdx k r, Nat.mod_lt _ (by omega)⟩ : Fin phi) = j) =
            Finset.univ.filter (fun k : K => jIdx k r = j.val) := by
          ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff]
        rw [hfeq]
        have hcon : ∑ k ∈ Finset.univ.filter (fun k : K => jIdx k r = j.val),
              (geomBlockSpikeWeight phi p (jIdx k r)) ^ s =
            ∑ _k ∈ Finset.univ.filter (fun k : K => jIdx k r = j.val),
              (geomBlockSpikeWeight phi p j.val) ^ s :=
          Finset.sum_congr rfl fun k hk => by rw [(Finset.mem_filter.mp hk).2]
        rw [hcon, Finset.sum_const, nsmul_eq_mul, hcard_j_col r j]
      simp_rw [hfib, ← Finset.mul_sum]
      rw [Fin.sum_univ_eq_sum_range (fun n => (geomBlockSpikeWeight phi p n) ^ s) phi]
      unfold geomBlockSpikeWeight spikeKurtosisPow
      simp_rw [mul_pow, ← Finset.mul_sum]
      have hg := sum_geom_pow_closed_w15 phi s hphi_pos hs hq0.le hq1
      dsimp only [q] at hg
      rw [hg]
      have hKs : (Fintype.card K : ℝ) ^ s = (Fintype.card K : ℝ) ^ (s - 1) * (Fintype.card K : ℝ) := by
        rw [← pow_succ]; congr 1; omega
      have hphis : (phi : ℝ) ^ s = (phi : ℝ) ^ (s - 1) * (phi : ℝ) := by
        rw [← pow_succ]; congr 1; omega
      dsimp only [phi] at hphis hphiR_pos ⊢
      rw [hKs, hphis]
      generalize ((1 - (1 - p) ^ 2) / (1 - (1 - p) ^ (2 * (m - 1)))) ^ s = F1
      generalize (1 - (1 - p) ^ (2 * s * (m - 1))) / (1 - (1 - p) ^ (2 * s)) = F2
      field_simp [hKR_pos.ne', hphiR_pos.ne', pow_ne_zero (s - 1) hKR_pos.ne']
    -- 8. Exact L^2 → L^∞ single-spike norm!
    have hLinf : ∀ r : R, (∀ k : K, (Fintype.card K : ℝ) * ‖U k r‖ ^ 2 ≤ spikeLinfSq m p) ∧
        ∃ k : K, (Fintype.card K : ℝ) * ‖U k r‖ ^ 2 = spikeLinfSq m p := by
      intro r
      refine ⟨fun k => ?_, ?_⟩
      · rw [hU_entry k r]
        unfold geomBlockSpikeWeight spikeLinfSq
        have hqle : (1 - p) ^ (2 * jIdx k r) ≤ 1 := pow_le_one₀ hq0.le hq1.le
        have hfac_nn : 0 ≤ (phi : ℝ) * ((1 - (1 - p) ^ 2) / (1 - (1 - p) ^ (2 * phi))) := by
          dsimp only [q] at h1mq2 h1mq2phi; positivity
        calc (phi : ℝ) * ((1 - (1 - p) ^ 2) / (1 - (1 - p) ^ (2 * phi))) * (1 - p) ^ (2 * jIdx k r)
            ≤ (phi : ℝ) * ((1 - (1 - p) ^ 2) / (1 - (1 - p) ^ (2 * phi))) * 1 :=
              mul_le_mul_of_nonneg_left hqle hfac_nn
          _ = ((m - 1 : ℕ) : ℝ) * ((1 - (1 - p) ^ 2) / (1 - (1 - p) ^ (2 * (m - 1)))) := mul_one _
      · have hcard_pos : 0 < (Finset.univ.filter (fun k : K => jIdx k r = 0)).card := by
          have hc := hcard_j_col r ⟨0, by omega⟩
          have hposR : (0 : ℝ) < ((Finset.univ.filter (fun k : K => jIdx k r = 0)).card : ℝ) := by
            rw [hc]; positivity
          exact_mod_cast hposR
        obtain ⟨k0, hk0⟩ := Finset.card_pos.mp hcard_pos
        refine ⟨k0, ?_⟩
        rw [hU_entry k0 r, (Finset.mem_filter.mp hk0).2]
        unfold geomBlockSpikeWeight spikeLinfSq
        simp only [mul_zero, pow_zero, mul_one]; rfl
    exact ⟨hU_iso, hU_row, hU_entry, hkurt, hLinf⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, spikeKurtosis4_limit_two_coth_two_w15⟩
    · intro m p hm hp0 hp1
      unfold spikeKurtosisPow spikeKurtosis4; dsimp only
      have hq0 : 0 < 1 - p := by linarith
      have hq1 : 1 - p < 1 := by linarith
      have h1mq2 : 1 - (1 - p) ^ 2 ≠ 0 := by nlinarith
      have h1pq2 : 1 + (1 - p) ^ 2 ≠ 0 := by positivity
      have h1mq2phi : 1 - (1 - p) ^ (2 * (m - 1)) ≠ 0 :=
        (sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (by omega))).ne'
      have h1mq4 : 1 - (1 - p) ^ 4 ≠ 0 := (sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (by decide))).ne'
      have hfac1 : 1 - (1 - p) ^ (2 * 2 * (m - 1)) =
          (1 - (1 - p) ^ (2 * (m - 1))) * (1 + (1 - p) ^ (2 * (m - 1))) := by
        have h2 : (1 - p) ^ (2 * 2 * (m - 1)) = ((1 - p) ^ (2 * (m - 1))) ^ 2 := by
          rw [← pow_mul]; congr 1; ring
        rw [h2]; ring
      have hfac2 : 1 - (1 - p) ^ (2 * 2) = (1 - (1 - p) ^ 2) * (1 + (1 - p) ^ 2) := by ring
      rw [hfac1, hfac2, show (2 : ℕ) - 1 = 1 by decide, pow_one]
      field_simp [h1mq2, h1pq2, h1mq2phi]
    · unfold spikeKurtosis4; norm_num
    · unfold spikeKurtosisPow; norm_num
    · unfold spikeLinfSq; norm_num
    · unfold spikeKurtosis4; norm_num
    · unfold spikeKurtosis4; norm_num

-- ============================================================================
-- §3. `[JY1A]` + `[KC1A]` + `[KD1]` + `[KE1]` CONCRETE `3`-ADIC EQUI-DIAGONAL
--     POLAR ISOMETRY, `1`-LINE `2`-STEP FROBENIUS ENERGY-DECOUPLING, &
--     CONCRETE `L^2 → L^{2s}` SPIKE-CRUSHING + BARRIER #19 ON `T_b^{(v_min)}(p)`
-- ============================================================================

/-- Concrete `3`-adic geometric transfer filter
`H_{b, p}^{(v_min)}(r) = p · e_{2·3^(b+1)}(-r)^{v_min} / (1 - (1 - p) e_{2·3^(b+1)}(-r))`. -/
noncomputable def geomTransferFilter3 (b v_min : ℕ) (p : ℝ) (r : ZMod (2 * 3 ^ (b + 1))) : ℂ :=
  (p : ℂ) * (charTwoThreePow b (-r)) ^ v_min /
    (1 - ((1 - p : ℝ) : ℂ) * charTwoThreePow b (-r))

/-- Concrete `3`-adic pure-shell transfer operator `T_b^{(v_min)}(p)` from half-primitive frequencies
`r < 3^(b+1), 3 ∤ r` (`d_b = 2·3^b`) to primitive frequencies `k mod 3^(b+2), 3 ∤ k` (`d_{b+1} = 2·3^(b+1)`):
`T_b^{(v_min)}(p)(k, r) = J_b(k, r) H_p^{(v_min)}(r) + J_b(k, r + 3^(b+1)) H_p^{(v_min)}(r + 3^(b+1))`. -/
noncomputable def shellTransferMat3 (b v_min : ℕ) (p : ℝ)
    (k : ZMod (3 ^ (b + 2))) (r : ZMod (2 * 3 ^ (b + 1))) : ℂ :=
  let h : ZMod (2 * 3 ^ (b + 1)) := ((3 ^ (b + 1) : ℕ) : ZMod (2 * 3 ^ (b + 1)))
  jacobiHadamardKernel b k r * geomTransferFilter3 b v_min p r +
    jacobiHadamardKernel b k (r + h) * geomTransferFilter3 b v_min p (r + h)

/-- Exact column squared-norm weight `W_b(p)(r) = (3/2)(‖H_p(r)‖^2 + ‖H_p(r + 3^(b+1))‖^2)` (`v_min`-independent!). -/
noncomputable def shellColWeight3 (b : ℕ) (p : ℝ) (r : ZMod (2 * 3 ^ (b + 1))) : ℝ :=
  let h : ZMod (2 * 3 ^ (b + 1)) := ((3 ^ (b + 1) : ℕ) : ZMod (2 * 3 ^ (b + 1)))
  (3 / 2 : ℝ) * (‖geomTransferFilter3 b 1 p r‖ ^ 2 + ‖geomTransferFilter3 b 1 p (r + h)‖ ^ 2)

/-- Column-normalized polar factor `U_b^{(v_min)}(p)(k, r) = T_b^{(v_min)}(p)(k, r) / √(W_b(p)(r))`. -/
noncomputable def shellPolarIso3 (b v_min : ℕ) (p : ℝ)
    (k : ZMod (3 ^ (b + 2))) (r : ZMod (2 * 3 ^ (b + 1))) : ℂ :=
  shellTransferMat3 b v_min p k r / ((Real.sqrt (shellColWeight3 b p r) : ℝ) : ℂ)

/-- Primitive-shell mean column weight `W̄_p^{prim}(b) = (1 / (2·3^b)) ∑_{r < 3^(b+1), 3 ∤ r} W_b(p)(r)`. -/
noncomputable def primMeanWeight3 (b : ℕ) (p : ℝ) : ℝ :=
  (1 / ((2 * 3 ^ b : ℕ) : ℝ)) *
    ∑ r ∈ (Finset.univ : Finset (ZMod (2 * 3 ^ (b + 1)))).filter
      (fun r => r.val < 3 ^ (b + 1) ∧ r.val % 3 ≠ 0),
      shellColWeight3 b p r

/-- Concrete `2`-step composed shell transfer operator `(T_{b+1}^{(v_min)}(p) · T_b^{(v_min)}(p))(k_2, r_1)`. -/
noncomputable def twoStepShellTransfer3 (b v_min : ℕ) (p : ℝ)
    (k2 : ZMod (3 ^ (b + 3))) (r1 : ZMod (2 * 3 ^ (b + 1))) : ℂ :=
  ∑ k1 ∈ (Finset.univ : Finset (ZMod (3 ^ (b + 2)))).filter (fun k => k.val % 3 ≠ 0),
    shellTransferMat3 (b + 1) v_min p k2 ((k1.val : ℕ) : ZMod (2 * 3 ^ (b + 2))) *
      shellTransferMat3 b v_min p k1 r1

-- Elementary character & 3-adic discrete-log helpers for §3

private theorem charTwoThreePow_zero_w15 (b : ℕ) : charTwoThreePow b 0 = 1 := by
  unfold charTwoThreePow; simp

private theorem charTwoThreePow_natCast_w15 (b n : ℕ) :
    charTwoThreePow b (n : ZMod (2 * 3 ^ (b + 1))) =
      Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) / ((2 * 3 ^ (b + 1) : ℕ) : ℂ)) := by
  unfold charTwoThreePow
  rw [ZMod.val_natCast]
  have hdiv := Nat.div_add_mod n (2 * 3 ^ (b + 1))
  have hcast : (n : ℂ) = ((2 * 3 ^ (b + 1) : ℕ) : ℂ) * ((n / (2 * 3 ^ (b + 1)) : ℕ) : ℂ) +
      ((n % (2 * 3 ^ (b + 1)) : ℕ) : ℂ) := by exact_mod_cast hdiv.symm
  have hTne : ((2 * 3 ^ (b + 1) : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
  have hsplit : 2 * Real.pi * Complex.I * (n : ℂ) / ((2 * 3 ^ (b + 1) : ℕ) : ℂ) =
      ((n / (2 * 3 ^ (b + 1)) : ℕ) : ℂ) * (2 * Real.pi * Complex.I) +
      2 * Real.pi * Complex.I * ((n % (2 * 3 ^ (b + 1)) : ℕ) : ℂ) / ((2 * 3 ^ (b + 1) : ℕ) : ℂ) := by
    rw [hcast]; field_simp [hTne]
  rw [hsplit, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, one_mul]

private theorem charTwoThreePow_add_w15 (b : ℕ) (x y : ZMod (2 * 3 ^ (b + 1))) :
    charTwoThreePow b (x + y) = charTwoThreePow b x * charTwoThreePow b y := by
  have hxy : x + y = ((x.val + y.val : ℕ) : ZMod (2 * 3 ^ (b + 1))) := by
    push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  rw [hxy, charTwoThreePow_natCast_w15]
  unfold charTwoThreePow
  rw [← Complex.exp_add]
  congr 1; push_cast; ring

private theorem charTwoThreePow_neg_w15 (b : ℕ) (x : ZMod (2 * 3 ^ (b + 1))) :
    charTwoThreePow b (-x) = (charTwoThreePow b x)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← charTwoThreePow_add_w15, neg_add_cancel, charTwoThreePow_zero_w15]

private theorem norm_charTwoThreePow_w15 (b : ℕ) (x : ZMod (2 * 3 ^ (b + 1))) :
    ‖charTwoThreePow b x‖ = 1 := by
  unfold charTwoThreePow
  have harg : 2 * Real.pi * Complex.I * (x.val : ℂ) / ((2 * 3 ^ (b + 1) : ℕ) : ℂ) =
      ((2 * Real.pi * (x.val : ℝ) / ((2 * 3 ^ (b + 1) : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

private theorem conj_charTwoThreePow_w15 (b : ℕ) (x : ZMod (2 * 3 ^ (b + 1))) :
    starRingEnd ℂ (charTwoThreePow b x) = charTwoThreePow b (-x) := by
  have hmul : charTwoThreePow b x * starRingEnd ℂ (charTwoThreePow b x) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_charTwoThreePow_w15]; norm_num
  have hmul2 : charTwoThreePow b x * charTwoThreePow b (-x) = 1 := by
    rw [← charTwoThreePow_add_w15, add_neg_cancel, charTwoThreePow_zero_w15]
  have hne : charTwoThreePow b x ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hmul; exact zero_ne_one hmul
  exact mul_left_cancel₀ hne (hmul.trans hmul2.symm)

private theorem charTwoThreePow_half_w15 (b : ℕ) :
    charTwoThreePow b ((3 ^ (b + 1) : ℕ) : ZMod (2 * 3 ^ (b + 1))) = -1 := by
  rw [charTwoThreePow_natCast_w15]
  have hne : ((3 ^ (b + 1) : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
  have harg : 2 * Real.pi * Complex.I * ((3 ^ (b + 1) : ℕ) : ℂ) / ((2 * 3 ^ (b + 1) : ℕ) : ℂ) =
      Real.pi * Complex.I := by
    push_cast; field_simp [hne]
  rw [harg, Complex.exp_pi_mul_I]

private theorem charTwoThreePow_sq_eq_e3_w15 (b : ℕ) (x : ZMod (2 * 3 ^ (b + 1))) :
    (charTwoThreePow b (-x)) ^ 2 = e3 (b + 1) (-((x.val : ℕ) : ZMod (3 ^ (b + 1)))) := by
  rw [sq, ← charTwoThreePow_add_w15, ← two_mul, mul_neg, charTwoThreePow_neg_w15]
  have h1 : charTwoThreePow b (2 * x) = e3 (b + 1) ((x.val : ℕ) : ZMod (3 ^ (b + 1))) := by
    have hc : 2 * x = ((2 * x.val : ℕ) : ZMod (2 * 3 ^ (b + 1))) := by
      push_cast; rw [ZMod.natCast_zmod_val]
    rw [hc, charTwoThreePow_natCast_w15, e3_natCast]
    congr 1; push_cast; ring
  have hneg : e3 (b + 1) (-((x.val : ℕ) : ZMod (3 ^ (b + 1)))) =
      (e3 (b + 1) ((x.val : ℕ) : ZMod (3 ^ (b + 1))))⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← e3_add, neg_add_cancel]; exact e3_zero (b + 1)
  rw [h1, hneg]

private theorem norm_e3_w15 (m : ℕ) (x : ZMod (3 ^ m)) : ‖e3 m x‖ = 1 := by
  rw [e3_eq_exp_ofReal, Complex.norm_exp_ofReal_mul_I]

private theorem conj_e3_w15 (m : ℕ) (x : ZMod (3 ^ m)) :
    starRingEnd ℂ (e3 m x) = e3 m (-x) := by
  have hmul : e3 m x * starRingEnd ℂ (e3 m x) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_e3_w15]; norm_num
  have hmul2 : e3 m x * e3 m (-x) = 1 := by
    rw [← e3_add, add_neg_cancel]; exact e3_zero m
  have hne : e3 m x ≠ 0 := by intro h0; rw [h0, zero_mul] at hmul; exact zero_ne_one hmul
  exact mul_left_cancel₀ hne (hmul.trans hmul2.symm)

private theorem sum_charTwoThreePow_w15 (b : ℕ) (a : ZMod (2 * 3 ^ (b + 1))) :
    ∑ t : ZMod (2 * 3 ^ (b + 1)), charTwoThreePow b (a * t) =
      if a = 0 then ((2 * 3 ^ (b + 1) : ℕ) : ℂ) else 0 := by
  by_cases ha : a = 0
  · subst ha
    simp only [zero_mul, charTwoThreePow_zero_w15, ↓reduceIte, Finset.sum_const, Finset.card_univ,
      ZMod.card, nsmul_eq_mul, mul_one]
  · simp only [ha, ↓reduceIte]
    have hrot : charTwoThreePow b a * ∑ t : ZMod (2 * 3 ^ (b + 1)), charTwoThreePow b (a * t) =
        ∑ t : ZMod (2 * 3 ^ (b + 1)), charTwoThreePow b (a * t) := by
      rw [Finset.mul_sum]
      have hterm : ∀ t : ZMod (2 * 3 ^ (b + 1)),
          charTwoThreePow b a * charTwoThreePow b (a * t) = charTwoThreePow b (a * (t + 1)) := fun t => by
        rw [← charTwoThreePow_add_w15]; congr 1; ring
      simp_rw [hterm]
      exact Equiv.sum_comp (Equiv.addRight (1 : ZMod (2 * 3 ^ (b + 1))))
        (fun t => charTwoThreePow b (a * t))
    have hne1 : charTwoThreePow b a ≠ 1 := by
      intro h1
      unfold charTwoThreePow at h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨n, hn⟩ := h1
      have hTne : ((2 * 3 ^ (b + 1) : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
      have hpi_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        exact mul_ne_zero (mul_ne_zero (by norm_num) hp) Complex.I_ne_zero
      have hmul : ((a.val : ℂ) / ((2 * 3 ^ (b + 1) : ℕ) : ℂ)) * (2 * Real.pi * Complex.I) =
          (n : ℂ) * (2 * Real.pi * Complex.I) := by
        calc ((a.val : ℂ) / ((2 * 3 ^ (b + 1) : ℕ) : ℂ)) * (2 * Real.pi * Complex.I)
            = 2 * Real.pi * Complex.I * (a.val : ℂ) / ((2 * 3 ^ (b + 1) : ℕ) : ℂ) := by ring
          _ = (n : ℂ) * (2 * Real.pi * Complex.I) := hn
      have hdiv : (a.val : ℂ) / ((2 * 3 ^ (b + 1) : ℕ) : ℂ) = (n : ℂ) := mul_right_cancel₀ hpi_ne hmul
      have haZ : (a.val : ℤ) = n * ((2 * 3 ^ (b + 1) : ℕ) : ℤ) := by
        have hC : ((a.val : ℤ) : ℂ) = ((n * ((2 * 3 ^ (b + 1) : ℕ) : ℤ) : ℤ) : ℂ) := by
          have h1' := (div_eq_iff hTne).mp hdiv
          rw [Int.cast_natCast, Int.cast_mul, Int.cast_natCast]; exact h1'
        exact Int.cast_injective hC
      have ha_pos : (0 : ℤ) < (a.val : ℤ) := by
        exact_mod_cast (Nat.pos_of_ne_zero (fun h0 => ha (ZMod.val_injective _ (by rw [h0, ZMod.val_zero]))))
      have ha_lt : (a.val : ℤ) < ((2 * 3 ^ (b + 1) : ℕ) : ℤ) := by exact_mod_cast a.val_lt
      have hn_ge1 : 1 ≤ n := by nlinarith
      nlinarith
    have hfac : (charTwoThreePow b a - 1) * ∑ t : ZMod (2 * 3 ^ (b + 1)), charTwoThreePow b (a * t) = 0 := by
      linear_combination hrot
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne1)

private theorem sum_e3_w15 (m : ℕ) (a : ZMod (3 ^ m)) :
    ∑ k : ZMod (3 ^ m), e3 m (k * a) = if a = 0 then ((3 ^ m : ℕ) : ℂ) else 0 := by
  by_cases ha : a = 0
  · subst ha
    simp only [mul_zero, e3_zero, ↓reduceIte, Finset.sum_const, Finset.card_univ, ZMod.card,
      nsmul_eq_mul, mul_one]
  · simp only [ha, ↓reduceIte]
    have hrot : e3 m a * ∑ k : ZMod (3 ^ m), e3 m (k * a) = ∑ k : ZMod (3 ^ m), e3 m (k * a) := by
      rw [Finset.mul_sum]
      have hterm : ∀ k : ZMod (3 ^ m), e3 m a * e3 m (k * a) = e3 m ((k + 1) * a) := fun k => by
        rw [← e3_add]; congr 1; ring
      simp_rw [hterm]
      exact Equiv.sum_comp (Equiv.addRight (1 : ZMod (3 ^ m))) (fun k => e3 m (k * a))
    have hne1 : e3 m a ≠ 1 := by
      intro h1
      rw [e3_eq_exp_ofReal] at h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨n, hn⟩ := h1
      have hMne : ((3 ^ m : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
      have hpi_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        exact mul_ne_zero (mul_ne_zero (by norm_num) hp) Complex.I_ne_zero
      have hmul : ((a.val : ℂ) / ((3 ^ m : ℕ) : ℂ)) * (2 * Real.pi * Complex.I) =
          (n : ℂ) * (2 * Real.pi * Complex.I) := by
        calc ((a.val : ℂ) / ((3 ^ m : ℕ) : ℂ)) * (2 * Real.pi * Complex.I)
            = ((2 * Real.pi * (a.val : ℝ) / ((3 ^ m : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
          _ = (n : ℂ) * (2 * Real.pi * Complex.I) := hn
      have hdiv : (a.val : ℂ) / ((3 ^ m : ℕ) : ℂ) = (n : ℂ) := mul_right_cancel₀ hpi_ne hmul
      have haZ : (a.val : ℤ) = n * ((3 ^ m : ℕ) : ℤ) := by
        have hC : ((a.val : ℤ) : ℂ) = ((n * ((3 ^ m : ℕ) : ℤ) : ℤ) : ℂ) := by
          have h1' := (div_eq_iff hMne).mp hdiv
          rw [Int.cast_natCast, Int.cast_mul, Int.cast_natCast]; exact h1'
        exact Int.cast_injective hC
      have ha_pos : (0 : ℤ) < (a.val : ℤ) := by
        exact_mod_cast (Nat.pos_of_ne_zero (fun h0 => ha (ZMod.val_injective _ (by rw [h0, ZMod.val_zero]))))
      have ha_lt : (a.val : ℤ) < ((3 ^ m : ℕ) : ℤ) := by exact_mod_cast a.val_lt
      have hn_ge1 : 1 ≤ n := by nlinarith
      nlinarith
    have hfac : (e3 m a - 1) * ∑ k : ZMod (3 ^ m), e3 m (k * a) = 0 := by linear_combination hrot
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne1)

private theorem four_pow_three_pow_lte_w15 (n : ℕ) :
    ∃ w : ℕ, w % 3 = 1 ∧ 4 ^ (3 ^ n) = 1 + 3 ^ (n + 1) * w := by
  induction n with
  | zero => exact ⟨1, by decide, by decide⟩
  | succ k ih =>
    obtain ⟨w, hw, heq⟩ := ih
    refine ⟨w + 3 ^ (k + 1) * w ^ 2 + 3 ^ (2 * k + 1) * w ^ 3, ?_, ?_⟩
    · have h3a : 3 ∣ 3 ^ (k + 1) := by rw [pow_succ']; exact dvd_mul_right 3 _
      have h3b : 3 ∣ 3 ^ (2 * k + 1) := by rw [pow_succ']; exact dvd_mul_right 3 _
      obtain ⟨a, ha⟩ := h3a; obtain ⟨b, hb⟩ := h3b
      rw [ha, hb, Nat.add_mod, Nat.add_mod w, mul_assoc 3 a, Nat.mul_mod_right, add_zero,
        mul_assoc 3 b, Nat.mul_mod_right, add_zero, Nat.mod_mod, Nat.mod_mod]
      exact hw
    · rw [pow_succ 3 k, pow_mul, heq]
      have h1 : (3 ^ (k + 1)) ^ 2 = 3 * 3 ^ (2 * k + 1) := by
        rw [sq, ← pow_add, ← pow_succ']; congr 1; omega
      have h2 : (3 ^ (k + 1)) ^ 3 = 3 ^ (k + 2) * 3 ^ (2 * k + 1) := by
        rw [pow_three, ← pow_add, ← pow_add, ← pow_add]; congr 1; omega
      have h3 : 3 * 3 ^ (k + 1) = 3 ^ (k + 2) := (pow_succ' 3 (k + 1)).symm
      have h4 : 3 * (3 ^ (k + 1)) ^ 2 = 3 ^ (k + 2) * 3 ^ (k + 1) := by
        rw [sq, ← mul_assoc, h3]
      calc (1 + 3 ^ (k + 1) * w) ^ 3
          = 1 + (3 * 3 ^ (k + 1)) * w + (3 * (3 ^ (k + 1)) ^ 2) * w ^ 2 + (3 ^ (k + 1)) ^ 3 * w ^ 3 := by ring
        _ = 1 + 3 ^ (k + 2) * w + (3 ^ (k + 2) * 3 ^ (k + 1)) * w ^ 2 +
            (3 ^ (k + 2) * 3 ^ (2 * k + 1)) * w ^ 3 := by rw [h3, h4, h2]
        _ = 1 + 3 ^ (k + 2) * (w + 3 ^ (k + 1) * w ^ 2 + 3 ^ (2 * k + 1) * w ^ 3) := by ring

private theorem one_add_three_pow_pow_w15 (n w u : ℕ) (hn : 1 ≤ n) :
    ∃ q : ℕ, (1 + 3 ^ n * w) ^ u = 1 + 3 ^ n * (u * w) + 3 ^ (n + 1) * q := by
  induction u with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨q, hq⟩ := ih
    have h3n : ∃ c : ℕ, 3 ^ n * 3 ^ n = 3 ^ (n + 1) * c := by
      have hd : 3 ^ (n + 1) ∣ 3 ^ (n + n) := Nat.pow_dvd_pow 3 (by omega)
      rw [pow_add 3 n n] at hd; exact hd
    obtain ⟨c, hc⟩ := h3n
    refine ⟨q + c * (k * w ^ 2) + 3 ^ n * w * q, ?_⟩
    rw [pow_succ, hq]
    calc (1 + 3 ^ n * (k * w) + 3 ^ (n + 1) * q) * (1 + 3 ^ n * w)
        = 1 + 3 ^ n * ((k + 1) * w) + 3 ^ (n + 1) * q + (3 ^ n * 3 ^ n) * (k * w ^ 2) +
            3 ^ (n + 1) * (3 ^ n * w * q) := by ring
      _ = 1 + 3 ^ n * ((k + 1) * w) + 3 ^ (n + 1) * (q + c * (k * w ^ 2) + 3 ^ n * w * q) := by
          rw [hc]; ring

private theorem two_pow_three_adic_inj_w15 (b : ℕ) {t1 t2 : ZMod (2 * 3 ^ (b + 1))}
    (h : (2 : ZMod (3 ^ (b + 2))) ^ t1.val = (2 : ZMod (3 ^ (b + 2))) ^ t2.val) : t1 = t2 := by
  -- Show 2^d = 1 in ZMod (3^(b+2)) with d < 2*3^(b+1) implies d = 0!
  have hord : ∀ d : ℕ, d < 2 * 3 ^ (b + 1) → (2 : ZMod (3 ^ (b + 2))) ^ d = 1 → d = 0 := by
    intro d hd h2d
    by_contra hd0
    have hd_pos : 1 ≤ d := by omega
    have h2d_nat : 2 ^ d % 3 ^ (b + 2) = 1 := by
      have hv := congrArg ZMod.val h2d
      have hcast : ((2 : ZMod (3 ^ (b + 2))) ^ d).val = 2 ^ d % 3 ^ (b + 2) := by
        have hc : (2 : ZMod (3 ^ (b + 2))) ^ d = ((2 ^ d : ℕ) : ZMod (3 ^ (b + 2))) := by push_cast; rfl
        rw [hc, ZMod.val_natCast]
      have h1v : (1 : ZMod (3 ^ (b + 2))).val = 1 := by
        have h3ge : 3 ≤ 3 ^ (b + 2) := by
          calc 3 = 3 ^ 1 := by decide
            _ ≤ 3 ^ (b + 2) := Nat.pow_le_pow_right (by decide) (by omega)
        exact ZMod.val_one'' (by omega)
      rwa [hcast, h1v] at hv
    -- d must be even (since 2^d ≡ 1 mod 3)!
    have hd_even : d % 2 = 0 := by
      have h3dvd : 3 ∣ 3 ^ (b + 2) := by rw [pow_succ']; exact dvd_mul_right 3 _
      have hm3 : 2 ^ d % 3 = 1 := by
        rw [← Nat.mod_mod_of_dvd (2 ^ d) h3dvd, h2d_nat]
      have h2m : ∀ n : ℕ, 2 ^ n % 3 = if n % 2 = 0 then 1 else 2 := fun n => by
        induction n with
        | zero => simp
        | succ k ih =>
          rw [pow_succ, Nat.mul_mod, ih]
          by_cases hk : k % 2 = 0
          · simp only [hk, ↓reduceIte, show ¬((k + 1) % 2 = 0) by omega]
          · simp only [hk, ↓reduceIte, show (k + 1) % 2 = 0 by omega]
      rw [h2m d] at hm3
      by_contra hodd; simp only [hodd, ↓reduceIte] at hm3; omega
    let e : ℕ := d / 2
    have he_pos : 1 ≤ e := by omega
    have he_lt : e < 3 ^ (b + 1) := by omega
    have h4e : 4 ^ e % 3 ^ (b + 2) = 1 := by
      have hd2 : d = 2 * e := by omega
      have h4 : 2 ^ d = 4 ^ e := by rw [hd2, pow_mul]; norm_num
      rwa [← h4]
    -- Factor e = 3^v * u with 3 ∤ u and v ≤ b!
    have hfac : ∀ n : ℕ, 1 ≤ n → ∃ v u : ℕ, u % 3 ≠ 0 ∧ n = 3 ^ v * u := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro hn
        by_cases h3 : n % 3 = 0
        · have hn3 : 1 ≤ n / 3 := by omega
          have hlt : n / 3 < n := by omega
          obtain ⟨v, u, hu, hvu⟩ := ih (n / 3) hlt hn3
          refine ⟨v + 1, u, hu, ?_⟩
          have : n = 3 * (n / 3) := by omega
          rw [this, hvu, pow_succ']; ring
        · exact ⟨0, n, h3, by simp⟩
    obtain ⟨v, u, hu, he_eq⟩ := hfac e he_pos
    have hv_le : v ≤ b := by
      by_contra hgt
      have hge : 3 ^ (b + 1) ≤ 3 ^ v := Nat.pow_le_pow_right (by decide) (by omega)
      have hu_pos : 1 ≤ u := by omega
      have : 3 ^ (b + 1) ≤ e := by rw [he_eq]; nlinarith
      omega
    obtain ⟨w, hw, h4v⟩ := four_pow_three_pow_lte_w15 v
    obtain ⟨q, hq⟩ := one_add_three_pow_pow_w15 (v + 1) w u (by omega)
    have h4e_exp : 4 ^ e = 1 + 3 ^ (v + 1) * (u * w) + 3 ^ (v + 2) * q := by
      rw [he_eq, pow_mul, h4v, hq]
    have hdvd_v2 : 3 ^ (v + 2) ∣ 3 ^ (b + 2) := Nat.pow_dvd_pow 3 (by omega)
    have h4e_mod : 4 ^ e % 3 ^ (v + 2) = 1 := by
      have hlt1 : 1 < 3 ^ (v + 2) := by
        have : 3 ≤ 3 ^ (v + 2) := by
          calc 3 = 3 ^ 1 := by decide
            _ ≤ 3 ^ (v + 2) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      rw [← Nat.mod_mod_of_dvd (4 ^ e) hdvd_v2, h4e, Nat.mod_eq_of_lt hlt1]
    rw [h4e_exp, Nat.add_mul_mod_self_left] at h4e_mod
    have hdiv_3v1 : 3 ^ (v + 2) ∣ 3 ^ (v + 1) * (u * w) := by
      have hge1 : 1 ≤ 1 + 3 ^ (v + 1) * (u * w) := by omega
      have hsub := Nat.mod_eq_zero_of_dvd (dvd_refl (3 ^ (v + 2)))
      have h1 : (1 + 3 ^ (v + 1) * (u * w)) % 3 ^ (v + 2) = 1 := h4e_mod
      have hd := Nat.div_add_mod (1 + 3 ^ (v + 1) * (u * w)) (3 ^ (v + 2))
      rw [h1] at hd
      refine ⟨(1 + 3 ^ (v + 1) * (u * w)) / 3 ^ (v + 2), by omega⟩
    rw [pow_succ 3 (v + 1)] at hdiv_3v1
    have h3_dvd_uw : 3 ∣ u * w := (mul_dvd_mul_iff_left (by positivity : 3 ^ (v + 1) ≠ 0)).mp hdiv_3v1
    have hmod0 : (u * w) % 3 = 0 := Nat.mod_eq_zero_of_dvd h3_dvd_uw
    rw [Nat.mul_mod, hw, mul_one, Nat.mod_mod] at hmod0
    exact hu hmod0
  -- Cancel smaller power of 2 (2 is a unit mod 3^(b+2)!)
  have h2unit : IsUnit (2 : ZMod (3 ^ (b + 2))) := by
    have hcop : Nat.Coprime 2 (3 ^ (b + 2)) := (by decide : Nat.Coprime 2 3).pow_right (b + 2)
    exact (ZMod.isUnit_iff_coprime 2 (3 ^ (b + 2))).mpr hcop
  apply ZMod.val_injective
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hsub : t2.val = t1.val + (t2.val - t1.val) := by omega
    rw [hsub, pow_add (2 : ZMod (3 ^ (b + 2)))] at h
    have h1 : (2 : ZMod (3 ^ (b + 2))) ^ (t2.val - t1.val) = 1 := by
      have hu : IsUnit ((2 : ZMod (3 ^ (b + 2))) ^ t1.val) := h2unit.pow _
      have heq : (2 : ZMod (3 ^ (b + 2))) ^ t1.val * 1 =
          (2 : ZMod (3 ^ (b + 2))) ^ t1.val * (2 : ZMod (3 ^ (b + 2))) ^ (t2.val - t1.val) := by
        rw [mul_one]; exact h
      exact (hu.mul_left_cancel heq).symm
    have := hord (t2.val - t1.val) (by have := t2.val_lt; omega) h1
    omega
  · have hsub : t1.val = t2.val + (t1.val - t2.val) := by omega
    rw [hsub, pow_add (2 : ZMod (3 ^ (b + 2)))] at h
    have h1 : (2 : ZMod (3 ^ (b + 2))) ^ (t1.val - t2.val) = 1 := by
      have hu : IsUnit ((2 : ZMod (3 ^ (b + 2))) ^ t2.val) := h2unit.pow _
      have heq : (2 : ZMod (3 ^ (b + 2))) ^ t2.val * (2 : ZMod (3 ^ (b + 2))) ^ (t1.val - t2.val) =
          (2 : ZMod (3 ^ (b + 2))) ^ t2.val * 1 := by
        rw [mul_one]; exact h
      exact hu.mul_left_cancel heq
    have := hord (t1.val - t2.val) (by have := t1.val_lt; omega) h1
    omega

private theorem dlogFourThreeAdic_injective_w15 (b : ℕ) :
    Function.Injective (dlogFourThreeAdic b) := by
  intro t1 t2 h
  unfold dlogFourThreeAdic at h
  have h2 := (Equiv.ofBijective _ (tFourIter_eq_fourPowMod_div3_and_full_cycle (b + 2)).2.1).symm.injective h
  exact two_pow_three_adic_inj_w15 b h2

private theorem dlogFourThreeAdic_four_pow_w15 (b : ℕ) (t : ZMod (2 * 3 ^ (b + 1))) :
    (4 : ZMod (3 ^ (b + 3))) ^ (dlogFourThreeAdic b t).val =
      3 * ((2 : ZMod (3 ^ (b + 3))) ^ t.val) + 1 := by
  have hspec := tFourIter_eq_fourPowMod_div3_and_full_cycle (b + 2)
  have happ : tFourIter (b + 2) (dlogFourThreeAdic b t).val 0 = (2 : ZMod (3 ^ (b + 2))) ^ t.val := by
    unfold dlogFourThreeAdic
    exact (Equiv.ofBijective _ hspec.2.1).apply_symm_apply ((2 : ZMod (3 ^ (b + 2))) ^ t.val)
  have hdiv := hspec.1 (dlogFourThreeAdic b t)
  have hfm_val : (WallOneTelescopingKernelMinkowskiBarrierAndQuarterConeContraction.fourPowMod (b + 2)
      (dlogFourThreeAdic b t)).val = 4 ^ (dlogFourThreeAdic b t).val % 3 ^ (b + 3) := by
    unfold WallOneTelescopingKernelMinkowskiBarrierAndQuarterConeContraction.fourPowMod
    have hc : (4 : ZMod (3 ^ (b + 3))) ^ (dlogFourThreeAdic b t).val =
        ((4 ^ (dlogFourThreeAdic b t).val : ℕ) : ZMod (3 ^ (b + 3))) := by push_cast; rfl
    rw [hc, ZMod.val_natCast]
  have h4eq : ((4 ^ (dlogFourThreeAdic b t).val % 3 ^ (b + 3) / 3 : ℕ) : ZMod (3 ^ (b + 2))) =
      (2 : ZMod (3 ^ (b + 2))) ^ t.val := by
    rw [← hfm_val, ← hdiv, happ]
  -- Lift equality in ZMod (3^(b+2)) to 3 * _ + 1 in ZMod (3^(b+3))!
  have hmod2 : (4 ^ (dlogFourThreeAdic b t).val % 3 ^ (b + 3) / 3) % 3 ^ (b + 2) =
      (2 ^ t.val) % 3 ^ (b + 2) := by
    have hv := congrArg ZMod.val h4eq
    have h2c : (2 : ZMod (3 ^ (b + 2))) ^ t.val = ((2 ^ t.val : ℕ) : ZMod (3 ^ (b + 2))) := by push_cast; rfl
    rwa [h2c, ZMod.val_natCast, ZMod.val_natCast] at hv
  have h4mod3 : (4 ^ (dlogFourThreeAdic b t).val % 3 ^ (b + 3)) % 3 = 1 := by
    have h3dvd : 3 ∣ 3 ^ (b + 3) := by rw [pow_succ']; exact dvd_mul_right 3 _
    rw [Nat.mod_mod_of_dvd _ h3dvd, Nat.pow_mod]; simp
  have hlt_q : 4 ^ (dlogFourThreeAdic b t).val % 3 ^ (b + 3) / 3 < 3 ^ (b + 2) := by
    have hlt := Nat.mod_lt (4 ^ (dlogFourThreeAdic b t).val) (by positivity : 0 < 3 ^ (b + 3))
    have hp : 3 ^ (b + 3) = 3 * 3 ^ (b + 2) := pow_succ' 3 (b + 2); omega
  rw [Nat.mod_eq_of_lt hlt_q] at hmod2
  have hdiv_rec : 4 ^ (dlogFourThreeAdic b t).val % 3 ^ (b + 3) =
      3 * (2 ^ t.val % 3 ^ (b + 2)) + 1 := by
    have hd := Nat.div_add_mod (4 ^ (dlogFourThreeAdic b t).val % 3 ^ (b + 3)) 3
    rw [hmod2, h4mod3] at hd; exact hd.symm
  have hmod_nat : 4 ^ (dlogFourThreeAdic b t).val % 3 ^ (b + 3) =
      (3 * 2 ^ t.val + 1) % 3 ^ (b + 3) := by
    rw [hdiv_rec]
    have h2div := Nat.div_add_mod (2 ^ t.val) (3 ^ (b + 2))
    have h3exp : 3 * 2 ^ t.val + 1 = 3 ^ (b + 3) * (2 ^ t.val / 3 ^ (b + 2)) +
        (3 * (2 ^ t.val % 3 ^ (b + 2)) + 1) := by
      have hp : 3 ^ (b + 3) = 3 * 3 ^ (b + 2) := pow_succ' 3 (b + 2)
      calc 3 * 2 ^ t.val + 1
          = 3 * (3 ^ (b + 2) * (2 ^ t.val / 3 ^ (b + 2)) + 2 ^ t.val % 3 ^ (b + 2)) + 1 := by rw [h2div]
        _ = 3 ^ (b + 3) * (2 ^ t.val / 3 ^ (b + 2)) + (3 * (2 ^ t.val % 3 ^ (b + 2)) + 1) := by rw [hp]; ring
    have hlt_rhs : 3 * (2 ^ t.val % 3 ^ (b + 2)) + 1 < 3 ^ (b + 3) := by
      have := Nat.mod_lt (2 ^ t.val) (by positivity : 0 < 3 ^ (b + 2))
      rw [pow_succ' 3 (b + 2)]; omega
    rw [h3exp, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt_rhs]
  apply ZMod.val_injective
  have hc1 : (4 : ZMod (3 ^ (b + 3))) ^ (dlogFourThreeAdic b t).val =
      ((4 ^ (dlogFourThreeAdic b t).val : ℕ) : ZMod (3 ^ (b + 3))) := by push_cast; rfl
  have hc2 : 3 * ((2 : ZMod (3 ^ (b + 3))) ^ t.val) + 1 =
      ((3 * 2 ^ t.val + 1 : ℕ) : ZMod (3 ^ (b + 3))) := by push_cast; rfl
  rw [hc1, hc2, ZMod.val_natCast, ZMod.val_natCast, hmod_nat]

private theorem dlogFourThreeAdic_top_shift_w15 (b : ℕ) (t : ZMod (2 * 3 ^ (b + 1))) :
    dlogFourThreeAdic b (t + ((2 * 3 ^ b : ℕ) : ZMod (2 * 3 ^ (b + 1)))) =
      dlogFourThreeAdic b t +
        (((if t.val % 2 = 0 then 1 else 2) * 3 ^ (b + 1) : ℕ) : ZMod (3 ^ (b + 2))) := by
  let s : ZMod (2 * 3 ^ (b + 1)) := ((2 * 3 ^ b : ℕ) : ZMod (2 * 3 ^ (b + 1)))
  let c : ℕ := if t.val % 2 = 0 then 1 else 2
  let lhs : ZMod (3 ^ (b + 2)) := dlogFourThreeAdic b (t + s)
  let rhs : ZMod (3 ^ (b + 2)) := dlogFourThreeAdic b t + ((c * 3 ^ (b + 1) : ℕ) : ZMod (3 ^ (b + 2)))
  -- Prove 4^(lhs.val) = 4^(rhs.val) in ZMod (3^(b+3)), then cancel via full_cycle injectivity!
  have h4_per : (4 : ZMod (3 ^ (b + 3))) ^ (3 ^ (b + 2)) = 1 := by
    obtain ⟨w, _, hw⟩ := four_pow_three_pow_lte_w15 (b + 2)
    have hc : (4 : ZMod (3 ^ (b + 3))) ^ (3 ^ (b + 2)) = ((4 ^ (3 ^ (b + 2)) : ℕ) : ZMod (3 ^ (b + 3))) := by
      push_cast; rfl
    rw [hc, hw]
    change ((1 + 3 ^ (b + 3) * w : ℕ) : ZMod (3 ^ (b + 3))) = 1
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_one, ZMod.natCast_self, zero_mul, add_zero]
  have h4_mod : ∀ n : ℕ, (4 : ZMod (3 ^ (b + 3))) ^ (n % 3 ^ (b + 2)) = (4 : ZMod (3 ^ (b + 3))) ^ n := fun n => by
    conv_rhs => rw [← Nat.div_add_mod n (3 ^ (b + 2))]
    rw [pow_add (4 : ZMod (3 ^ (b + 3))), pow_mul (4 : ZMod (3 ^ (b + 3))), h4_per, one_pow, one_mul]
  have h4_rhs : (4 : ZMod (3 ^ (b + 3))) ^ rhs.val =
      (3 * ((2 : ZMod (3 ^ (b + 3))) ^ t.val) + 1) +
        ((c * 3 ^ (b + 2) : ℕ) : ZMod (3 ^ (b + 3))) := by
    have hrv : rhs.val = ((dlogFourThreeAdic b t).val + c * 3 ^ (b + 1)) % 3 ^ (b + 2) := by
      dsimp only [rhs]
      have hc : dlogFourThreeAdic b t + ((c * 3 ^ (b + 1) : ℕ) : ZMod (3 ^ (b + 2))) =
          (((dlogFourThreeAdic b t).val + c * 3 ^ (b + 1) : ℕ) : ZMod (3 ^ (b + 2))) := by
        push_cast; rw [ZMod.natCast_zmod_val]
      rw [hc, ZMod.val_natCast]
    rw [hrv, h4_mod, pow_add (4 : ZMod (3 ^ (b + 3))), dlogFourThreeAdic_four_pow_w15]
    obtain ⟨w', hw', h4b1⟩ := four_pow_three_pow_lte_w15 (b + 1)
    obtain ⟨q', hq'⟩ := one_add_three_pow_pow_w15 (b + 2) w' c (by omega)
    have h4c : (4 : ZMod (3 ^ (b + 3))) ^ (c * 3 ^ (b + 1)) =
        1 + ((c * 3 ^ (b + 2) : ℕ) : ZMod (3 ^ (b + 3))) := by
      have hcast : (4 : ZMod (3 ^ (b + 3))) ^ (c * 3 ^ (b + 1)) =
          (((4 ^ (3 ^ (b + 1))) ^ c : ℕ) : ZMod (3 ^ (b + 3))) := by
        rw [mul_comm c, pow_mul]; push_cast; rfl
      rw [hcast, h4b1, hq']
      change ((1 + 3 ^ (b + 2) * (c * w') + 3 ^ (b + 3) * q' : ℕ) : ZMod (3 ^ (b + 3))) = _
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul (3 ^ (b + 3)), Nat.cast_one, ZMod.natCast_self, zero_mul, add_zero]
      congr 1
      apply ZMod.val_injective
      have h2 : ((c * 3 ^ (b + 2) : ℕ) : ZMod (3 ^ (b + 3))) =
          ((3 ^ (b + 2) * c : ℕ) : ZMod (3 ^ (b + 3))) := by rw [mul_comm]
      rw [h2, ZMod.val_natCast, ZMod.val_natCast, pow_succ 3 (b + 2),
        Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, Nat.mul_mod, hw', mul_one, Nat.mod_mod]
    rw [h4c]
    have hzero : 3 * ((2 : ZMod (3 ^ (b + 3))) ^ t.val) * ((c * 3 ^ (b + 2) : ℕ) : ZMod (3 ^ (b + 3))) = 0 := by
      have hcast : 3 * ((2 : ZMod (3 ^ (b + 3))) ^ t.val) * ((c * 3 ^ (b + 2) : ℕ) : ZMod (3 ^ (b + 3))) =
          ((3 ^ (b + 3) * (2 ^ t.val * c) : ℕ) : ZMod (3 ^ (b + 3))) := by
        have hp : 3 ^ (b + 3) = 3 * 3 ^ (b + 2) := pow_succ' 3 (b + 2)
        have hnat : 3 * 2 ^ t.val * (c * 3 ^ (b + 2)) = 3 ^ (b + 3) * (2 ^ t.val * c) := by
          rw [hp]; ring
        have hc := congrArg (fun n : ℕ => (n : ZMod (3 ^ (b + 3)))) hnat
        push_cast at hc ⊢; exact hc
      rw [hcast, Nat.cast_mul, ZMod.natCast_self, zero_mul]
    linear_combination hzero
  have h4_lhs : (4 : ZMod (3 ^ (b + 3))) ^ lhs.val =
      (3 * ((2 : ZMod (3 ^ (b + 3))) ^ t.val) + 1) +
        ((c * 3 ^ (b + 2) : ℕ) : ZMod (3 ^ (b + 3))) := by
    dsimp only [lhs]
    rw [dlogFourThreeAdic_four_pow_w15]
    -- Show 3 * 2^((t+s).val) = 3 * 2^(t.val + 2*3^b) in ZMod (3^(b+3))!
    have hts : (t + s).val = (t.val + 2 * 3 ^ b) % (2 * 3 ^ (b + 1)) := by
      dsimp only [s]
      have hc : t + ((2 * 3 ^ b : ℕ) : ZMod (2 * 3 ^ (b + 1))) =
          ((t.val + 2 * 3 ^ b : ℕ) : ZMod (2 * 3 ^ (b + 1))) := by
        push_cast; rw [ZMod.natCast_zmod_val]
      rw [hc, ZMod.val_natCast]
    have h2per : (2 : ZMod (3 ^ (b + 2))) ^ (2 * 3 ^ (b + 1)) = 1 := by
      obtain ⟨w1, _, hw1⟩ := four_pow_three_pow_lte_w15 (b + 1)
      have hc : (2 : ZMod (3 ^ (b + 2))) ^ (2 * 3 ^ (b + 1)) =
          ((4 ^ (3 ^ (b + 1)) : ℕ) : ZMod (3 ^ (b + 2))) := by
        rw [pow_mul]; norm_num
      rw [hc, hw1]
      change ((1 + 3 ^ (b + 2) * w1 : ℕ) : ZMod (3 ^ (b + 2))) = 1
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_one, ZMod.natCast_self, zero_mul, add_zero]
    have h2mod_eq : (2 : ZMod (3 ^ (b + 2))) ^ (t + s).val =
        (2 : ZMod (3 ^ (b + 2))) ^ (t.val + 2 * 3 ^ b) := by
      rw [hts]
      conv_rhs => rw [← Nat.div_add_mod (t.val + 2 * 3 ^ b) (2 * 3 ^ (b + 1))]
      rw [pow_add (2 : ZMod (3 ^ (b + 2))), pow_mul (2 : ZMod (3 ^ (b + 2))), h2per, one_pow, one_mul]
    have h3_lift : 3 * ((2 : ZMod (3 ^ (b + 3))) ^ (t + s).val) =
        3 * ((2 : ZMod (3 ^ (b + 3))) ^ (t.val + 2 * 3 ^ b)) := by
      have hv := congrArg ZMod.val h2mod_eq
      have h1 : ((2 : ZMod (3 ^ (b + 2))) ^ (t + s).val).val = 2 ^ (t + s).val % 3 ^ (b + 2) := by
        have hc : (2 : ZMod (3 ^ (b + 2))) ^ (t + s).val = ((2 ^ (t + s).val : ℕ) : ZMod (3 ^ (b + 2))) := by
          push_cast; rfl
        rw [hc, ZMod.val_natCast]
      have h2 : ((2 : ZMod (3 ^ (b + 2))) ^ (t.val + 2 * 3 ^ b)).val = 2 ^ (t.val + 2 * 3 ^ b) % 3 ^ (b + 2) := by
        have hc : (2 : ZMod (3 ^ (b + 2))) ^ (t.val + 2 * 3 ^ b) =
            ((2 ^ (t.val + 2 * 3 ^ b) : ℕ) : ZMod (3 ^ (b + 2))) := by push_cast; rfl
        rw [hc, ZMod.val_natCast]
      rw [h1, h2] at hv
      apply ZMod.val_injective
      have hc1 : 3 * ((2 : ZMod (3 ^ (b + 3))) ^ (t + s).val) =
          ((3 * 2 ^ (t + s).val : ℕ) : ZMod (3 ^ (b + 3))) := by push_cast; rfl
      have hc2 : 3 * ((2 : ZMod (3 ^ (b + 3))) ^ (t.val + 2 * 3 ^ b)) =
          ((3 * 2 ^ (t.val + 2 * 3 ^ b) : ℕ) : ZMod (3 ^ (b + 3))) := by push_cast; rfl
      rw [hc1, hc2, ZMod.val_natCast, ZMod.val_natCast, pow_succ' 3 (b + 2),
        Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, hv]
    rw [h3_lift, pow_add (2 : ZMod (3 ^ (b + 3)))]
    obtain ⟨w0, hw0, h4b⟩ := four_pow_three_pow_lte_w15 b
    have h2s : (2 : ZMod (3 ^ (b + 3))) ^ (2 * 3 ^ b) =
        1 + ((3 ^ (b + 1) * w0 : ℕ) : ZMod (3 ^ (b + 3))) := by
      have hc : (2 : ZMod (3 ^ (b + 3))) ^ (2 * 3 ^ b) = ((4 ^ (3 ^ b) : ℕ) : ZMod (3 ^ (b + 3))) := by
        rw [pow_mul]; norm_num
      rw [hc, h4b]; push_cast; rfl
    rw [h2s]
    have htop : 3 * ((2 : ZMod (3 ^ (b + 3))) ^ t.val * ((3 ^ (b + 1) * w0 : ℕ) : ZMod (3 ^ (b + 3)))) =
        ((c * 3 ^ (b + 2) : ℕ) : ZMod (3 ^ (b + 3))) := by
      have hnat : 3 * (2 ^ t.val * (3 ^ (b + 1) * w0)) = 3 ^ (b + 2) * (2 ^ t.val * w0) := by
        rw [pow_succ' 3 (b + 1)]; ring
      have hc1 : 3 * ((2 : ZMod (3 ^ (b + 3))) ^ t.val * ((3 ^ (b + 1) * w0 : ℕ) : ZMod (3 ^ (b + 3)))) =
          ((3 ^ (b + 2) * (2 ^ t.val * w0) : ℕ) : ZMod (3 ^ (b + 3))) := by
        have hc := congrArg (fun n : ℕ => (n : ZMod (3 ^ (b + 3)))) hnat
        push_cast at hc ⊢; exact hc
      have hc2 : ((c * 3 ^ (b + 2) : ℕ) : ZMod (3 ^ (b + 3))) =
          ((3 ^ (b + 2) * c : ℕ) : ZMod (3 ^ (b + 3))) := by rw [mul_comm]
      rw [hc1, hc2]
      apply ZMod.val_injective
      rw [ZMod.val_natCast, ZMod.val_natCast, pow_succ 3 (b + 2),
        Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, Nat.mul_mod, hw0, mul_one, Nat.mod_mod]
      have h2m : ∀ n : ℕ, 2 ^ n % 3 = if n % 2 = 0 then 1 else 2 := fun n => by
        induction n with
        | zero => simp
        | succ k ih =>
          rw [pow_succ, Nat.mul_mod, ih]
          by_cases hk : k % 2 = 0
          · simp only [hk, ↓reduceIte, show ¬((k + 1) % 2 = 0) by omega]
          · simp only [hk, ↓reduceIte, show (k + 1) % 2 = 0 by omega]
      rw [h2m t.val]; dsimp only [c]; congr 1; split_ifs <;> decide
    linear_combination htop
  -- Now 4^lhs.val = 4^rhs.val in ZMod (3^(b+3)) ⇒ tFourIter lhs.val 0 = tFourIter rhs.val 0 ⇒ lhs = rhs!
  have h4eq : (4 : ZMod (3 ^ (b + 3))) ^ lhs.val = (4 : ZMod (3 ^ (b + 3))) ^ rhs.val :=
    h4_lhs.trans h4_rhs.symm
  have hspec := tFourIter_eq_fourPowMod_div3_and_full_cycle (b + 2)
  have ht4_eq : tFourIter (b + 2) lhs.val 0 = tFourIter (b + 2) rhs.val 0 := by
    rw [hspec.1 lhs, hspec.1 rhs]
    unfold WallOneTelescopingKernelMinkowskiBarrierAndQuarterConeContraction.fourPowMod
    rw [h4eq]
  exact hspec.2.1.1 ht4_eq

private theorem jacobiHadamardKernel_kill_parity_w15 (b : ℕ) (k : ZMod (3 ^ (b + 2)))
    (r : ZMod (2 * 3 ^ (b + 1))) (par : ℕ)
    (hne : (k.val * (if par % 2 = 0 then 1 else 2)) % 3 ≠ r.val % 3) :
    ∑ t ∈ (Finset.univ : Finset (ZMod (2 * 3 ^ (b + 1)))).filter (fun t => t.val % 2 = par % 2),
      e3 (b + 2) (k * dlogFourThreeAdic b t) * charTwoThreePow b (-(r * t)) = 0 := by
  let T : ℕ := 2 * 3 ^ (b + 1)
  let s : ZMod T := ((2 * 3 ^ b : ℕ) : ZMod T)
  let c : ℕ := if par % 2 = 0 then 1 else 2
  let ω : ℂ := e3 1 (((k.val * c : ℕ) : ZMod (3 ^ 1)) - ((r.val : ℕ) : ZMod (3 ^ 1)))
  have hpar_s : ∀ t : ZMod T, (t + s).val % 2 = t.val % 2 := fun t => by
    have hc : t + s = ((t.val + 2 * 3 ^ b : ℕ) : ZMod T) := by
      dsimp only [s]; push_cast; rw [ZMod.natCast_zmod_val]
    have h2dvd : 2 ∣ T := dvd_mul_right 2 _
    rw [hc, ZMod.val_natCast, Nat.mod_mod_of_dvd _ h2dvd, Nat.add_mul_mod_self_left]
  have hshift_term : ∀ t : ZMod T, t.val % 2 = par % 2 →
      e3 (b + 2) (k * dlogFourThreeAdic b (t + s)) * charTwoThreePow b (-(r * (t + s))) =
      ω * (e3 (b + 2) (k * dlogFourThreeAdic b t) * charTwoThreePow b (-(r * t))) := by
    intro t ht
    rw [dlogFourThreeAdic_top_shift_w15 b t, ht, mul_add k, e3_add, mul_add r, neg_add, charTwoThreePow_add_w15]
    have he1 : e3 (b + 2) (k * ((c * 3 ^ (b + 1) : ℕ) : ZMod (3 ^ (b + 2)))) =
        e3 1 ((k.val * c : ℕ) : ZMod (3 ^ 1)) := by
      have hc1 : k * ((c * 3 ^ (b + 1) : ℕ) : ZMod (3 ^ (b + 2))) =
          ((k.val * c * 3 ^ (b + 1) : ℕ) : ZMod (3 ^ (b + 2))) := by
        push_cast; rw [ZMod.natCast_zmod_val]; ring
      rw [hc1, e3_natCast, e3_natCast]
      congr 1
      have hp : ((3 ^ (b + 2) : ℕ) : ℂ) = ((3 ^ 1 : ℕ) : ℂ) * ((3 ^ (b + 1) : ℕ) : ℂ) := by
        exact_mod_cast (pow_succ' 3 (b + 1))
      have hne3 : ((3 ^ (b + 1) : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
      rw [hp]; push_cast; field_simp [hne3]
    have he2 : charTwoThreePow b (-(r * s)) = e3 1 (-((r.val : ℕ) : ZMod (3 ^ 1))) := by
      rw [charTwoThreePow_neg_w15]
      have hneg : e3 1 (-((r.val : ℕ) : ZMod (3 ^ 1))) = (e3 1 ((r.val : ℕ) : ZMod (3 ^ 1)))⁻¹ := by
        apply eq_inv_of_mul_eq_one_left; rw [← e3_add, neg_add_cancel]; exact e3_zero 1
      rw [hneg]; congr 1
      have hc1 : r * s = ((r.val * (2 * 3 ^ b) : ℕ) : ZMod T) := by
        dsimp only [s]; push_cast; rw [ZMod.natCast_zmod_val]
      rw [hc1, charTwoThreePow_natCast_w15, e3_natCast]
      congr 1
      have hp : ((2 * 3 ^ (b + 1) : ℕ) : ℂ) = ((3 ^ 1 : ℕ) : ℂ) * ((2 * 3 ^ b : ℕ) : ℂ) := by
        have hnat : 2 * 3 ^ (b + 1) = 3 ^ 1 * (2 * 3 ^ b) := by rw [pow_succ' 3 b]; ring
        exact_mod_cast hnat
      have hne3 : ((2 * 3 ^ b : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
      rw [hp]; push_cast; field_simp [hne3]
    rw [he1, he2]
    have hω_eq : e3 1 ((k.val * c : ℕ) : ZMod (3 ^ 1)) * e3 1 (-((r.val : ℕ) : ZMod (3 ^ 1))) = ω := by
      rw [← e3_add]; dsimp only [ω]; rw [sub_eq_add_neg]
    calc e3 (b + 2) (k * dlogFourThreeAdic b t) * e3 1 ((k.val * c : ℕ) : ZMod (3 ^ 1)) *
          (charTwoThreePow b (-(r * t)) * e3 1 (-((r.val : ℕ) : ZMod (3 ^ 1))))
        = (e3 1 ((k.val * c : ℕ) : ZMod (3 ^ 1)) * e3 1 (-((r.val : ℕ) : ZMod (3 ^ 1)))) *
          (e3 (b + 2) (k * dlogFourThreeAdic b t) * charTwoThreePow b (-(r * t))) := by ring
      _ = _ := by rw [hω_eq]
  have hrot : ω * ∑ t ∈ (Finset.univ : Finset (ZMod T)).filter (fun t => t.val % 2 = par % 2),
        e3 (b + 2) (k * dlogFourThreeAdic b t) * charTwoThreePow b (-(r * t)) =
      ∑ t ∈ (Finset.univ : Finset (ZMod T)).filter (fun t => t.val % 2 = par % 2),
        e3 (b + 2) (k * dlogFourThreeAdic b t) * charTwoThreePow b (-(r * t)) := by
    rw [Finset.mul_sum]
    have hcon : ∑ t ∈ (Finset.univ : Finset (ZMod T)).filter (fun t => t.val % 2 = par % 2),
          ω * (e3 (b + 2) (k * dlogFourThreeAdic b t) * charTwoThreePow b (-(r * t))) =
        ∑ t ∈ (Finset.univ : Finset (ZMod T)).filter (fun t => t.val % 2 = par % 2),
          e3 (b + 2) (k * dlogFourThreeAdic b (t + s)) * charTwoThreePow b (-(r * (t + s))) :=
      Finset.sum_congr rfl fun t ht => (hshift_term t (Finset.mem_filter.mp ht).2).symm
    rw [hcon]
    refine Finset.sum_nbij (fun t => t + s) ?_ ?_ ?_ ?_
    · intro t ht; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hpar_s, (Finset.mem_filter.mp ht).2]⟩
    · intro t1 _ t2 _ heq; exact add_right_cancel heq
    · intro t ht
      refine ⟨t - s, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩), sub_add_cancel t s⟩
      have h1 := hpar_s (t - s)
      rw [sub_add_cancel] at h1
      rw [← h1, (Finset.mem_filter.mp (Finset.mem_coe.mp ht)).2]
    · intro _ _; rfl
  have hω_ne1 : ω ≠ 1 := by
    intro h1
    dsimp only [ω] at h1
    let a : ZMod (3 ^ 1) := ((k.val * c : ℕ) : ZMod (3 ^ 1)) - ((r.val : ℕ) : ZMod (3 ^ 1))
    have ha0 : a = 0 := by
      by_contra hane
      have hsum := sum_e3_w15 1 a
      simp only [hane, ↓reduceIte] at hsum
      have hconst : ∑ x : ZMod (3 ^ 1), e3 1 (x * a) = 3 := by
        have hterm : ∀ x : ZMod (3 ^ 1), e3 1 (x * a) = 1 := fun x => by
          have hc : x * a = ∑ _i ∈ Finset.range x.val, a := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ZMod.natCast_zmod_val]
          have hpow : ∀ n : ℕ, e3 1 ((n : ZMod (3 ^ 1)) * a) = (e3 1 a) ^ n := fun n => by
            induction n with
            | zero => simp [e3_zero]
            | succ m ih => rw [Nat.cast_succ, add_mul, one_mul, e3_add, ih, pow_succ]
          have := hpow x.val
          rw [ZMod.natCast_zmod_val] at this
          rw [this, h1, one_pow]
        simp_rw [hterm]
        simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]; norm_num
      rw [hconst] at hsum; norm_num at hsum
    have heq3 : ((k.val * c : ℕ) : ZMod (3 ^ 1)) = ((r.val : ℕ) : ZMod (3 ^ 1)) := sub_eq_zero.mp ha0
    have hv := congrArg ZMod.val heq3
    rw [ZMod.val_natCast, ZMod.val_natCast] at hv
    exact hne hv
  have hfac : (ω - 1) * ∑ t ∈ (Finset.univ : Finset (ZMod T)).filter (fun t => t.val % 2 = par % 2),
      e3 (b + 2) (k * dlogFourThreeAdic b t) * charTwoThreePow b (-(r * t)) = 0 := by
    linear_combination hrot
  exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hω_ne1)

private theorem jacobiHadamardKernel_split_par_w15 (b : ℕ) (k : ZMod (3 ^ (b + 2)))
    (r : ZMod (2 * 3 ^ (b + 1))) :
    jacobiHadamardKernel b k r =
      (((2 * 3 ^ (b + 1) : ℕ) : ℂ)⁻¹) *
        ((∑ t ∈ (Finset.univ : Finset (ZMod (2 * 3 ^ (b + 1)))).filter (fun t => t.val % 2 = 0),
            e3 (b + 2) (k * dlogFourThreeAdic b t) * charTwoThreePow b (-(r * t))) +
         (∑ t ∈ (Finset.univ : Finset (ZMod (2 * 3 ^ (b + 1)))).filter (fun t => t.val % 2 = 1),
            e3 (b + 2) (k * dlogFourThreeAdic b t) * charTwoThreePow b (-(r * t)))) := by
  unfold jacobiHadamardKernel; congr 1
  have hcompl : (Finset.univ : Finset (ZMod (2 * 3 ^ (b + 1)))).filter (fun t => t.val % 2 = 1) =
      (Finset.univ : Finset (ZMod (2 * 3 ^ (b + 1)))).filter (fun t => ¬(t.val % 2 = 0)) := by
    ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  rw [hcompl, Finset.sum_filter_add_sum_filter_not]

private theorem jacobiHadamardKernel_zero_of_three_dvd_k_w15 (b : ℕ) (k : ZMod (3 ^ (b + 2)))
    (r : ZMod (2 * 3 ^ (b + 1))) (hk : k.val % 3 = 0) (hr : r.val % 3 ≠ 0) :
    jacobiHadamardKernel b k r = 0 := by
  rw [jacobiHadamardKernel_split_par_w15]
  have h0 := jacobiHadamardKernel_kill_parity_w15 b k r 0 (by simp [hk]; exact hr.symm)
  have h1 := jacobiHadamardKernel_kill_parity_w15 b k r 1 (by simp [Nat.mul_mod, hk]; exact hr.symm)
  simp only [Nat.zero_mod, Nat.one_mod] at h0 h1
  rw [h0, h1, add_zero, mul_zero]

private theorem jacobiHadamardKernel_half_shift_w15 (b : ℕ) (k : ZMod (3 ^ (b + 2)))
    (r : ZMod (2 * 3 ^ (b + 1))) (_hk : k.val % 3 ≠ 0) (hr : r.val % 3 ≠ 0) :
    jacobiHadamardKernel b k (r + ((3 ^ (b + 1) : ℕ) : ZMod (2 * 3 ^ (b + 1)))) =
      (if k.val % 3 = r.val % 3 then (1 : ℂ) else -1) * jacobiHadamardKernel b k r := by
  let T : ℕ := 2 * 3 ^ (b + 1)
  let h : ZMod T := ((3 ^ (b + 1) : ℕ) : ZMod T)
  have hrmod : (r + h).val % 3 = r.val % 3 := by
    have hc : r + h = ((r.val + 3 ^ (b + 1) : ℕ) : ZMod T) := by
      dsimp only [h]; push_cast; rw [ZMod.natCast_zmod_val]
    have h3dvd : 3 ∣ T := by dsimp only [T]; rw [pow_succ' 3 b]; exact ⟨2 * 3 ^ b, by ring⟩
    have hmod_step : ∀ n : ℕ, (n + 3 ^ (b + 1)) % 3 = n % 3 := fun n => by
      rw [pow_succ' 3 b, Nat.add_mul_mod_self_left]
    rw [hc, ZMod.val_natCast, Nat.mod_mod_of_dvd _ h3dvd, hmod_step]
  have hch_ht : ∀ t : ZMod T, charTwoThreePow b (-((r + h) * t)) =
      (if t.val % 2 = 0 then (1 : ℂ) else -1) * charTwoThreePow b (-(r * t)) := fun t => by
    rw [add_mul, neg_add, charTwoThreePow_add_w15, mul_comm (charTwoThreePow b (-(r * t)))]
    congr 1
    rw [charTwoThreePow_neg_w15]
    have hpow : charTwoThreePow b (h * t) = (charTwoThreePow b h) ^ t.val := by
      have hc : h * t = ((t.val : ℕ) : ZMod T) * h := by rw [ZMod.natCast_zmod_val, mul_comm]
      rw [hc]
      have hgen : ∀ n : ℕ, charTwoThreePow b ((n : ZMod T) * h) = (charTwoThreePow b h) ^ n := fun n => by
        induction n with
        | zero => simp [charTwoThreePow_zero_w15]
        | succ m ih => rw [Nat.cast_succ, add_mul, one_mul, charTwoThreePow_add_w15, ih, pow_succ]
      exact hgen t.val
    rw [hpow, charTwoThreePow_half_w15]
    by_cases hev : t.val % 2 = 0
    · simp only [hev, ↓reduceIte]
      have h2 : t.val = 2 * (t.val / 2) := by omega
      rw [h2, pow_mul]; norm_num
    · simp only [hev, ↓reduceIte]
      have h2 : t.val = 2 * (t.val / 2) + 1 := by omega
      rw [h2, pow_add, pow_mul]; norm_num
  rw [jacobiHadamardKernel_split_par_w15 b k (r + h), jacobiHadamardKernel_split_par_w15 b k r]
  by_cases hkr : k.val % 3 = r.val % 3
  · simp only [hkr, ↓reduceIte, one_mul]
    have hkill_odd_r := jacobiHadamardKernel_kill_parity_w15 b k r 1 (by
      simp only [show ¬(1 % 2 = 0) by decide, ↓reduceIte]; omega)
    have hkill_odd_rh := jacobiHadamardKernel_kill_parity_w15 b k (r + h) 1 (by
      rw [hrmod]; simp only [show ¬(1 % 2 = 0) by decide, ↓reduceIte]; omega)
    simp only [Nat.one_mod] at hkill_odd_r hkill_odd_rh
    rw [hkill_odd_r, hkill_odd_rh, add_zero, add_zero]
    congr 1
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [hch_ht t, (Finset.mem_filter.mp ht).2]; simp
  · simp only [hkr, ↓reduceIte]
    have hkill_ev_r := jacobiHadamardKernel_kill_parity_w15 b k r 0 (by
      simp only [Nat.zero_mod, ↓reduceIte, mul_one]; exact hkr)
    have hkill_ev_rh := jacobiHadamardKernel_kill_parity_w15 b k (r + h) 0 (by
      rw [hrmod]; simp only [Nat.zero_mod, ↓reduceIte, mul_one]; exact hkr)
    simp only [Nat.zero_mod] at hkill_ev_r hkill_ev_rh
    rw [hkill_ev_r, hkill_ev_rh, zero_add, zero_add, ← mul_assoc, mul_comm (-1 : ℂ), mul_assoc]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht => ?_
    have hodd : t.val % 2 = 1 := (Finset.mem_filter.mp ht).2
    rw [hch_ht t]; simp only [show ¬(t.val % 2 = 0) by omega, ↓reduceIte]; ring

private theorem jacobiHadamardKernel_col_orthog_w15 (b : ℕ)
    (r1 r2 : ZMod (2 * 3 ^ (b + 1))) (hr1 : r1.val % 3 ≠ 0) (hr2 : r2.val % 3 ≠ 0) :
    ∑ k ∈ (Finset.univ : Finset (ZMod (3 ^ (b + 2)))).filter (fun k => k.val % 3 ≠ 0),
      starRingEnd ℂ (jacobiHadamardKernel b k r1) * jacobiHadamardKernel b k r2 =
    if r1 = r2 then ((3 / 2 : ℝ) : ℂ) else 0 := by
  let T : ℕ := 2 * 3 ^ (b + 1)
  -- Extend sum to all k : ZMod (3^(b+2)) via zero leakage!
  have hext : ∑ k ∈ (Finset.univ : Finset (ZMod (3 ^ (b + 2)))).filter (fun k => k.val % 3 ≠ 0),
        starRingEnd ℂ (jacobiHadamardKernel b k r1) * jacobiHadamardKernel b k r2 =
      ∑ k : ZMod (3 ^ (b + 2)),
        starRingEnd ℂ (jacobiHadamardKernel b k r1) * jacobiHadamardKernel b k r2 := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk => ?_
    have hk0 : k.val % 3 = 0 := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, not_not] at hk; exact hk
    rw [jacobiHadamardKernel_zero_of_three_dvd_k_w15 b k r1 hk0 hr1, map_zero, zero_mul]
  rw [hext]
  have hexp : ∀ k : ZMod (3 ^ (b + 2)),
      starRingEnd ℂ (jacobiHadamardKernel b k r1) * jacobiHadamardKernel b k r2 =
      ((((T : ℕ) : ℂ) ^ 2)⁻¹) * ∑ t1 : ZMod T, ∑ t2 : ZMod T,
        (charTwoThreePow b (r1 * t1 - r2 * t2)) *
          e3 (b + 2) (k * (dlogFourThreeAdic b t2 - dlogFourThreeAdic b t1)) := fun k => by
    unfold jacobiHadamardKernel
    rw [map_mul, map_inv₀, map_natCast, map_sum]
    have hprod : ((((T : ℕ) : ℂ)⁻¹) * ∑ t1 : ZMod T,
            starRingEnd ℂ (e3 (b + 2) (k * dlogFourThreeAdic b t1) * charTwoThreePow b (-(r1 * t1)))) *
          ((((T : ℕ) : ℂ)⁻¹) * ∑ t2 : ZMod T,
            e3 (b + 2) (k * dlogFourThreeAdic b t2) * charTwoThreePow b (-(r2 * t2))) =
        ((((T : ℕ) : ℂ) ^ 2)⁻¹) * ∑ t1 : ZMod T, ∑ t2 : ZMod T,
          (starRingEnd ℂ (e3 (b + 2) (k * dlogFourThreeAdic b t1)) *
            starRingEnd ℂ (charTwoThreePow b (-(r1 * t1)))) *
          (e3 (b + 2) (k * dlogFourThreeAdic b t2) * charTwoThreePow b (-(r2 * t2))) := by
      let S1 : ℂ := ∑ t1 : ZMod T,
        starRingEnd ℂ (e3 (b + 2) (k * dlogFourThreeAdic b t1) * charTwoThreePow b (-(r1 * t1)))
      let S2 : ℂ := ∑ t2 : ZMod T,
        e3 (b + 2) (k * dlogFourThreeAdic b t2) * charTwoThreePow b (-(r2 * t2))
      rw [sq, mul_inv]
      change ((((T : ℕ) : ℂ)⁻¹) * S1) * ((((T : ℕ) : ℂ)⁻¹) * S2) = _
      calc ((((T : ℕ) : ℂ)⁻¹) * S1) * ((((T : ℕ) : ℂ)⁻¹) * S2)
          = ((((T : ℕ) : ℂ)⁻¹) * (((T : ℕ) : ℂ)⁻¹)) * (S1 * S2) := by ring
        _ = _ := by
            congr 1
            dsimp only [S1, S2]
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun t1 _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun t2 _ => ?_
            rw [map_mul]
    rw [hprod]
    congr 1
    refine Finset.sum_congr rfl fun t1 _ => Finset.sum_congr rfl fun t2 _ => ?_
    rw [conj_e3_w15, conj_charTwoThreePow_w15, neg_neg]
    have h1 : e3 (b + 2) (-(k * dlogFourThreeAdic b t1)) * e3 (b + 2) (k * dlogFourThreeAdic b t2) =
        e3 (b + 2) (k * (dlogFourThreeAdic b t2 - dlogFourThreeAdic b t1)) := by
      rw [← e3_add]; congr 1; ring
    have h2 : charTwoThreePow b (r1 * t1) * charTwoThreePow b (-(r2 * t2)) =
        charTwoThreePow b (r1 * t1 - r2 * t2) := by
      rw [← charTwoThreePow_add_w15, sub_eq_add_neg]
    calc (e3 (b + 2) (-(k * dlogFourThreeAdic b t1)) * charTwoThreePow b (r1 * t1)) *
          (e3 (b + 2) (k * dlogFourThreeAdic b t2) * charTwoThreePow b (-(r2 * t2)))
        = (charTwoThreePow b (r1 * t1) * charTwoThreePow b (-(r2 * t2))) *
          (e3 (b + 2) (-(k * dlogFourThreeAdic b t1)) * e3 (b + 2) (k * dlogFourThreeAdic b t2)) := by ring
      _ = _ := by rw [h1, h2]
  simp_rw [hexp, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner_t1 : ∀ t1 : ZMod T,
      ∑ k : ZMod (3 ^ (b + 2)), ∑ t2 : ZMod T,
        charTwoThreePow b (r1 * t1 - r2 * t2) *
          e3 (b + 2) (k * (dlogFourThreeAdic b t2 - dlogFourThreeAdic b t1)) =
      ((3 ^ (b + 2) : ℕ) : ℂ) * charTwoThreePow b ((r1 - r2) * t1) := by
    intro t1
    rw [Finset.sum_comm]
    have hinner_t2 : ∀ t2 : ZMod T,
        ∑ k : ZMod (3 ^ (b + 2)),
          charTwoThreePow b (r1 * t1 - r2 * t2) *
            e3 (b + 2) (k * (dlogFourThreeAdic b t2 - dlogFourThreeAdic b t1)) =
        if t2 = t1 then ((3 ^ (b + 2) : ℕ) : ℂ) * charTwoThreePow b ((r1 - r2) * t1) else 0 := by
      intro t2
      rw [← Finset.mul_sum, sum_e3_w15]
      have hiff : dlogFourThreeAdic b t2 - dlogFourThreeAdic b t1 = 0 ↔ t2 = t1 := by
        rw [sub_eq_zero]
        exact ⟨fun h => dlogFourThreeAdic_injective_w15 b h, fun h => by rw [h]⟩
      by_cases ht : t2 = t1
      · subst ht
        simp only [sub_self, ↓reduceIte]
        rw [show r1 * t2 - r2 * t2 = (r1 - r2) * t2 by ring]; ring
      · have hne : dlogFourThreeAdic b t2 - dlogFourThreeAdic b t1 ≠ 0 := fun h => ht (hiff.mp h)
        simp only [ht, hne, ↓reduceIte, mul_zero]
    simp_rw [hinner_t2]
    rw [Finset.sum_ite_eq' Finset.univ t1]
    simp only [Finset.mem_univ, ↓reduceIte]
  simp_rw [hinner_t1, ← Finset.mul_sum]
  rw [sum_charTwoThreePow_w15]
  by_cases hr : r1 = r2
  · subst hr
    simp only [sub_self, ↓reduceIte]
    have hTne : ((T : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by dsimp only [T]; positivity)
    have h3ne : ((3 ^ (b + 1) : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
    have hT_eq : ((T : ℕ) : ℂ) = 2 * ((3 ^ (b + 1) : ℕ) : ℂ) := by dsimp only [T]; push_cast; rfl
    have h3p : ((3 ^ (b + 2) : ℕ) : ℂ) = 3 * ((3 ^ (b + 1) : ℕ) : ℂ) := by
      exact_mod_cast (pow_succ' 3 (b + 1))
    rw [hT_eq, h3p]; push_cast; field_simp [h3ne]
  · have hne0 : r1 - r2 ≠ 0 := sub_ne_zero.mpr hr
    simp only [hr, hne0, ↓reduceIte, mul_zero]

private theorem parseval_geom_inv_zmod_w15 (m : ℕ) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) :
    (1 / ((3 ^ m : ℕ) : ℝ)) * ∑ r : ZMod (3 ^ m), (‖1 - (a : ℂ) * e3 m (-r)‖ ^ 2)⁻¹ =
      (1 + a ^ (3 ^ m)) / ((1 - a ^ (3 ^ m)) * (1 - a ^ 2)) := by
  let M : ℕ := 3 ^ m
  have hM_pos : 1 ≤ M := Nat.one_le_pow m 3 (by decide)
  have h1maM : 0 < 1 - a ^ M := sub_pos.mpr (pow_lt_one₀ ha0 ha1 (by omega))
  have h1ma2 : 0 < 1 - a ^ 2 := by nlinarith
  -- Finite identity: (1 - a * e3(-r))⁻¹ = (1 - a^M)⁻¹ * ∑_{n < M} a^n * e3(-n * r)!
  have hinv_eq : ∀ r : ZMod M, (1 - (a : ℂ) * e3 m (-r))⁻¹ =
      (((1 - a ^ M : ℝ) : ℂ)⁻¹) * ∑ n ∈ Finset.range M, ((a ^ n : ℝ) : ℂ) * e3 m (-((n : ZMod M) * r)) := by
    intro r
    have he_pow : ∀ n : ℕ, (e3 m (-r)) ^ n = e3 m (-((n : ZMod M) * r)) := fun n => by
      induction n with
      | zero => simp [e3_zero]
      | succ k ih =>
        rw [pow_succ, ih, ← e3_add]; congr 1; push_cast; ring
    have heM : (e3 m (-r)) ^ M = 1 := by
      rw [he_pow M]
      have hM0 : (M : ZMod M) = 0 := ZMod.natCast_self M
      rw [hM0, zero_mul, neg_zero]; exact e3_zero m
    have htele := mul_geom_sum ((a : ℂ) * e3 m (-r)) M
    have hmul_sum : (1 - (a : ℂ) * e3 m (-r)) *
        ∑ n ∈ Finset.range M, ((a ^ n : ℝ) : ℂ) * e3 m (-((n : ZMod M) * r)) =
        ((1 - a ^ M : ℝ) : ℂ) := by
      have hcon : ∑ n ∈ Finset.range M, ((a ^ n : ℝ) : ℂ) * e3 m (-((n : ZMod M) * r)) =
          ∑ n ∈ Finset.range M, ((a : ℂ) * e3 m (-r)) ^ n :=
        Finset.sum_congr rfl fun n _ => by rw [mul_pow, he_pow n, Complex.ofReal_pow]
      rw [hcon]
      have hpowM : ((a : ℂ) * e3 m (-r)) ^ M = ((a ^ M : ℝ) : ℂ) := by
        rw [mul_pow, heM, mul_one, Complex.ofReal_pow]
      dsimp only [M] at hpowM htele ⊢
      rw [Complex.ofReal_sub, Complex.ofReal_one, ← hpowM]
      linear_combination -htele
    have hden_ne : 1 - (a : ℂ) * e3 m (-r) ≠ 0 := by
      intro h0
      have heq : (a : ℂ) * e3 m (-r) = 1 := by linear_combination -h0
      have hn := congrArg norm heq
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha0, norm_e3_w15, mul_one, norm_one] at hn
      linarith
    have h1maMC : ((1 - a ^ M : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1maM.ne'
    exact (eq_inv_of_mul_eq_one_right (by
      calc (1 - (a : ℂ) * e3 m (-r)) *
            ((((1 - a ^ M : ℝ) : ℂ)⁻¹) * ∑ n ∈ Finset.range M, ((a ^ n : ℝ) : ℂ) * e3 m (-((n : ZMod M) * r)))
          = (((1 - a ^ M : ℝ) : ℂ)⁻¹) *
            ((1 - (a : ℂ) * e3 m (-r)) * ∑ n ∈ Finset.range M, ((a ^ n : ℝ) : ℂ) * e3 m (-((n : ZMod M) * r))) := by ring
        _ = (((1 - a ^ M : ℝ) : ℂ)⁻¹) * ((1 - a ^ M : ℝ) : ℂ) := by rw [hmul_sum]
        _ = 1 := inv_mul_cancel₀ h1maMC)).symm
  -- Parseval over r : ZMod M!
  have hC : ((∑ r : ZMod M, (‖1 - (a : ℂ) * e3 m (-r)‖ ^ 2)⁻¹ : ℝ) : ℂ) =
      (((M : ℝ) * (1 - a ^ (2 * M)) / ((1 - a ^ M) ^ 2 * (1 - a ^ 2)) : ℝ) : ℂ) := by
    have hterm : ∀ r : ZMod M, (((‖1 - (a : ℂ) * e3 m (-r)‖ ^ 2)⁻¹ : ℝ) : ℂ) =
        (((1 - a ^ M : ℝ) ^ 2 : ℝ) : ℂ)⁻¹ *
          ∑ n1 ∈ Finset.range M, ∑ n2 ∈ Finset.range M,
            (((a ^ n1 * a ^ n2 : ℝ) : ℂ)) * e3 m (r * ((n2 : ZMod M) - (n1 : ZMod M))) := fun r => by
      have hn1 : (((‖1 - (a : ℂ) * e3 m (-r)‖ ^ 2)⁻¹ : ℝ) : ℂ) =
          (1 - (a : ℂ) * e3 m (-r))⁻¹ * starRingEnd ℂ ((1 - (a : ℂ) * e3 m (-r))⁻¹) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_inv, inv_pow]
      rw [hn1, hinv_eq r, map_mul, map_inv₀, Complex.conj_ofReal, map_sum]
      let S1 : ℂ := ∑ n1 ∈ Finset.range M, ((a ^ n1 : ℝ) : ℂ) * e3 m (-((n1 : ZMod M) * r))
      let S2 : ℂ := ∑ n2 ∈ Finset.range M, starRingEnd ℂ (((a ^ n2 : ℝ) : ℂ) * e3 m (-((n2 : ZMod M) * r)))
      change ((((1 - a ^ M : ℝ) : ℂ)⁻¹) * S1) * ((((1 - a ^ M : ℝ) : ℂ)⁻¹) * S2) = _
      calc ((((1 - a ^ M : ℝ) : ℂ)⁻¹) * S1) * ((((1 - a ^ M : ℝ) : ℂ)⁻¹) * S2)
          = ((((1 - a ^ M : ℝ) : ℂ)⁻¹) * (((1 - a ^ M : ℝ) : ℂ)⁻¹)) * (S1 * S2) := by ring
        _ = _ := by
            rw [← mul_inv, ← sq, ← Complex.ofReal_pow]
            congr 1
            dsimp only [S1, S2]
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun n1 _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun n2 _ => ?_
            rw [map_mul, Complex.conj_ofReal, conj_e3_w15, neg_neg]
            have he : e3 m (-((n1 : ZMod M) * r)) * e3 m ((n2 : ZMod M) * r) =
                e3 m (r * ((n2 : ZMod M) - (n1 : ZMod M))) := by
              rw [← e3_add]; congr 1; ring
            calc (((a ^ n1 : ℝ) : ℂ) * e3 m (-((n1 : ZMod M) * r))) *
                  (((a ^ n2 : ℝ) : ℂ) * e3 m ((n2 : ZMod M) * r))
                = (((a ^ n1 * a ^ n2 : ℝ) : ℂ)) *
                  (e3 m (-((n1 : ZMod M) * r)) * e3 m ((n2 : ZMod M) * r)) := by push_cast; ring
              _ = _ := by rw [he]
    rw [Complex.ofReal_sum]
    simp_rw [hterm, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner1 : ∀ n1 ∈ Finset.range M,
        ∑ r : ZMod M, ∑ n2 ∈ Finset.range M,
          ((a ^ n1 * a ^ n2 : ℝ) : ℂ) * e3 m (r * ((n2 : ZMod M) - (n1 : ZMod M))) =
        ((M : ℕ) : ℂ) * ((a ^ (2 * n1) : ℝ) : ℂ) := by
      intro n1 hn1
      rw [Finset.sum_comm]
      have hinner2 : ∀ n2 ∈ Finset.range M,
          ∑ r : ZMod M, ((a ^ n1 * a ^ n2 : ℝ) : ℂ) * e3 m (r * ((n2 : ZMod M) - (n1 : ZMod M))) =
          if n2 = n1 then ((M : ℕ) : ℂ) * ((a ^ (2 * n1) : ℝ) : ℂ) else 0 := by
        intro n2 hn2
        rw [← Finset.mul_sum, sum_e3_w15]
        have hlt1 : n1 < M := Finset.mem_range.mp hn1
        have hlt2 : n2 < M := Finset.mem_range.mp hn2
        have hiff : (n2 : ZMod M) - (n1 : ZMod M) = 0 ↔ n2 = n1 := by
          rw [sub_eq_zero]
          constructor
          · intro h
            have hv := congrArg ZMod.val h
            rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt2, Nat.mod_eq_of_lt hlt1] at hv
          · intro h; rw [h]
        by_cases heq : n2 = n1
        · subst heq
          simp only [sub_self, ↓reduceIte]
          have ha2 : a ^ n2 * a ^ n2 = a ^ (2 * n2) := by rw [← pow_add, two_mul]
          rw [ha2]; dsimp only [M]; ring
        · have hne : (n2 : ZMod M) - (n1 : ZMod M) ≠ 0 := fun h => heq (hiff.mp h)
          simp only [heq, hne, ↓reduceIte, mul_zero]
      rw [Finset.sum_congr rfl hinner2, Finset.sum_ite_eq' (Finset.range M) n1]
      simp only [hn1, ↓reduceIte]
    rw [Finset.sum_congr rfl hinner1, ← Finset.mul_sum]
    have hgeom : ∑ n1 ∈ Finset.range M, ((a ^ (2 * n1) : ℝ) : ℂ) =
        (((1 - a ^ (2 * M)) / (1 - a ^ 2) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_sum]
      congr 1
      have hg := sum_geom_pow_closed_w15 M 1 hM_pos (by decide) ha0 ha1
      simp only [pow_one, mul_one] at hg
      exact hg
    rw [hgeom]
    have hne1 : ((1 - a ^ M : ℝ) ^ 2 : ℂ) ≠ 0 := by
      have : (1 - a ^ M) ^ 2 ≠ 0 := pow_ne_zero 2 h1maM.ne'
      exact_mod_cast this
    have hne2 : ((1 - a ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1ma2.ne'
    push_cast; field_simp [hne1, hne2]
  have hR := Complex.ofReal_injective hC
  rw [hR]
  have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfac : 1 - a ^ (2 * M) = (1 - a ^ M) * (1 + a ^ M) := by
    have h2 : a ^ (2 * M) = (a ^ M) ^ 2 := by rw [← pow_mul, mul_comm]
    rw [h2]; ring
  rw [hfac]
  dsimp only [M] at hMne h1maM ⊢
  field_simp [hMne, h1maM.ne', h1ma2.ne']

private theorem shellColWeight3_closed_w15 (b : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (r : ZMod (2 * 3 ^ (b + 1))) :
    shellColWeight3 b p r =
      3 * p ^ 2 * (1 + (1 - p) ^ 2) *
        (‖1 - (((1 - p) ^ 2 : ℝ) : ℂ) * e3 (b + 1) (-((r.val : ℕ) : ZMod (3 ^ (b + 1))))‖ ^ 2)⁻¹ := by
  let h : ZMod (2 * 3 ^ (b + 1)) := ((3 ^ (b + 1) : ℕ) : ZMod (2 * 3 ^ (b + 1)))
  let z : ℂ := charTwoThreePow b (-r)
  let q : ℝ := 1 - p
  have hz : ‖z‖ = 1 := norm_charTwoThreePow_w15 b (-r)
  have hzh : charTwoThreePow b (-(r + h)) = -z := by
    rw [neg_add, charTwoThreePow_add_w15, charTwoThreePow_neg_w15 b h, charTwoThreePow_half_w15]
    dsimp only [z]; ring
  have h1 : ‖geomTransferFilter3 b 1 p r‖ ^ 2 = p ^ 2 / ‖1 - (q : ℂ) * z‖ ^ 2 := by
    unfold geomTransferFilter3
    rw [pow_one, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hp0.le, hz, mul_one, div_pow]
  have h2 : ‖geomTransferFilter3 b 1 p (r + h)‖ ^ 2 = p ^ 2 / ‖1 + (q : ℂ) * z‖ ^ 2 := by
    unfold geomTransferFilter3
    rw [pow_one, hzh, show 1 - (q : ℂ) * (-z) = 1 + (q : ℂ) * z by ring, norm_div, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg hp0.le, norm_neg, hz, mul_one, div_pow]
  have hq_nn : 0 ≤ q := by dsimp only [q]; linarith
  have hq_lt1 : q < 1 := by dsimp only [q]; linarith
  have hne_minus : ‖1 - (q : ℂ) * z‖ ^ 2 ≠ 0 := by
    intro h0
    have h1' : 1 - (q : ℂ) * z = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
    have heq : (q : ℂ) * z = 1 := by linear_combination -h1'
    have hn := congrArg norm heq
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hq_nn, hz, mul_one, norm_one] at hn; linarith
  have hne_plus : ‖1 + (q : ℂ) * z‖ ^ 2 ≠ 0 := by
    intro h0
    have h1' : 1 + (q : ℂ) * z = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
    have heq : (q : ℂ) * z = -1 := by linear_combination h1'
    have hn := congrArg norm heq
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hq_nn, hz, mul_one, norm_neg, norm_one] at hn; linarith
  have hpara : ‖1 - (q : ℂ) * z‖ ^ 2 + ‖1 + (q : ℂ) * z‖ ^ 2 = 2 * (1 + q ^ 2) := by
    have hC : ((‖1 - (q : ℂ) * z‖ ^ 2 + ‖1 + (q : ℂ) * z‖ ^ 2 : ℝ) : ℂ) = ((2 * (1 + q ^ 2) : ℝ) : ℂ) := by
      have hm1 : ((‖1 - (q : ℂ) * z‖ ^ 2 : ℝ) : ℂ) = (1 - (q : ℂ) * z) * starRingEnd ℂ (1 - (q : ℂ) * z) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hm2 : ((‖1 + (q : ℂ) * z‖ ^ 2 : ℝ) : ℂ) = (1 + (q : ℂ) * z) * starRingEnd ℂ (1 + (q : ℂ) * z) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hz2 : z * starRingEnd ℂ z = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; norm_num
      rw [Complex.ofReal_add, hm1, hm2]; push_cast
      simp only [map_sub, map_add, map_one, map_mul, Complex.conj_ofReal]
      linear_combination 2 * (q : ℂ) ^ 2 * hz2
    exact Complex.ofReal_injective hC
  have hprod_norm : ‖1 - (q : ℂ) * z‖ ^ 2 * ‖1 + (q : ℂ) * z‖ ^ 2 =
      ‖1 - ((q ^ 2 : ℝ) : ℂ) * e3 (b + 1) (-((r.val : ℕ) : ZMod (3 ^ (b + 1))))‖ ^ 2 := by
    rw [← mul_pow, ← norm_mul]
    congr 2
    rw [← charTwoThreePow_sq_eq_e3_w15 b r]; dsimp only [z]; push_cast; ring
  unfold shellColWeight3
  change (3 / 2 : ℝ) * (‖geomTransferFilter3 b 1 p r‖ ^ 2 + ‖geomTransferFilter3 b 1 p (r + h)‖ ^ 2) = _
  rw [h1, h2]
  have hcomb : p ^ 2 / ‖1 - (q : ℂ) * z‖ ^ 2 + p ^ 2 / ‖1 + (q : ℂ) * z‖ ^ 2 =
      p ^ 2 * (‖1 - (q : ℂ) * z‖ ^ 2 + ‖1 + (q : ℂ) * z‖ ^ 2) /
        (‖1 - (q : ℂ) * z‖ ^ 2 * ‖1 + (q : ℂ) * z‖ ^ 2) := by
    have hne_m1 : ‖1 - (q : ℂ) * z‖ ≠ 0 := fun h => hne_minus (by rw [h]; norm_num)
    have hne_p1 : ‖1 + (q : ℂ) * z‖ ≠ 0 := fun h => hne_plus (by rw [h]; norm_num)
    field_simp [hne_m1, hne_p1]; ring
  rw [hcomb, hpara, hprod_norm]
  dsimp only [q]; ring

private theorem primMeanWeight3_closed_and_lt_w15 (b : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    let x := (1 - p) ^ (2 * 3 ^ b)
    primMeanWeight3 b p = (3 * p / (2 - p)) * (1 - x * (1 - x) * (1 + 2 * x) / (1 - x ^ 3)) ∧
    primMeanWeight3 b p < 3 * p / (2 - p) := by
  intro x
  let a : ℝ := (1 - p) ^ 2
  have ha0 : 0 ≤ a := by dsimp only [a]; positivity
  have ha1 : a < 1 := by dsimp only [a]; nlinarith
  have hC_pos : (0 : ℝ) < 3 * p ^ 2 * (1 + (1 - p) ^ 2) := by positivity
  -- Reindex half-prim r : ZMod (2*3^(b+1)) with r.val < 3^(b+1) ∧ r.val % 3 ≠ 0 onto {u : ZMod (3^(b+1)) | u.val % 3 ≠ 0}!
  have hreindex :
      ∑ r ∈ (Finset.univ : Finset (ZMod (2 * 3 ^ (b + 1)))).filter (fun r => r.val < 3 ^ (b + 1) ∧ r.val % 3 ≠ 0),
        shellColWeight3 b p r =
      (3 * p ^ 2 * (1 + (1 - p) ^ 2)) *
        ∑ u ∈ (Finset.univ : Finset (ZMod (3 ^ (b + 1)))).filter (fun u => u.val % 3 ≠ 0),
          (‖1 - (a : ℂ) * e3 (b + 1) (-u)‖ ^ 2)⁻¹ := by
    simp_rw [shellColWeight3_closed_w15 b hp0 hp1, ← Finset.mul_sum]
    congr 1
    refine Finset.sum_nbij (fun r : ZMod (2 * 3 ^ (b + 1)) => ((r.val : ℕ) : ZMod (3 ^ (b + 1))))
      ?_ ?_ ?_ ?_
    · intro r hr
      have h1 := (Finset.mem_filter.mp hr).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt h1.1]; exact h1.2
    · intro r1 hr1 r2 hr2 heq
      have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hr1)).2.1
      have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hr2)).2.1
      have hv := congrArg ZMod.val heq
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hv
      exact ZMod.val_injective _ hv
    · intro u hu
      have hu_ne : u.val % 3 ≠ 0 := (Finset.mem_filter.mp (Finset.mem_coe.mp hu)).2
      have hu_lt : u.val < 3 ^ (b + 1) := u.val_lt
      let r : ZMod (2 * 3 ^ (b + 1)) := ((u.val : ℕ) : ZMod (2 * 3 ^ (b + 1)))
      have hrv : r.val = u.val := by
        dsimp only [r]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      refine ⟨r, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hrv]; exact ⟨hu_lt, hu_ne⟩⟩), ?_⟩
      dsimp only; rw [hrv, ZMod.natCast_zmod_val]
    · intro _ _; rfl
  -- Split ZMod (3^(b+1)) = {3 ∤ u} ⊔ {3 ∣ u} and identify {3 ∣ u} with ZMod (3^b)!
  have hsplit_u :
      ∑ u ∈ (Finset.univ : Finset (ZMod (3 ^ (b + 1)))).filter (fun u => u.val % 3 ≠ 0),
        (‖1 - (a : ℂ) * e3 (b + 1) (-u)‖ ^ 2)⁻¹ =
      (∑ u : ZMod (3 ^ (b + 1)), (‖1 - (a : ℂ) * e3 (b + 1) (-u)‖ ^ 2)⁻¹) -
      (∑ v : ZMod (3 ^ b), (‖1 - (a : ℂ) * e3 b (-v)‖ ^ 2)⁻¹) := by
    have hadd := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (ZMod (3 ^ (b + 1))))
      (fun u => u.val % 3 ≠ 0) (fun u => (‖1 - (a : ℂ) * e3 (b + 1) (-u)‖ ^ 2)⁻¹)
    have hsub_eq : ∑ u ∈ (Finset.univ : Finset (ZMod (3 ^ (b + 1)))).filter (fun u => ¬(u.val % 3 ≠ 0)),
        (‖1 - (a : ℂ) * e3 (b + 1) (-u)‖ ^ 2)⁻¹ =
        ∑ v : ZMod (3 ^ b), (‖1 - (a : ℂ) * e3 b (-v)‖ ^ 2)⁻¹ := by
      refine Finset.sum_nbij (fun u : ZMod (3 ^ (b + 1)) => ((u.val / 3 : ℕ) : ZMod (3 ^ b)))
        ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro u1 hu1 u2 hu2 heq
        have h1 : u1.val % 3 = 0 := not_not.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hu1)).2
        have h2 : u2.val % 3 = 0 := not_not.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hu2)).2
        have hlt1 : u1.val / 3 < 3 ^ b := by have h3p : 3 ^ (b + 1) = 3 * 3 ^ b := pow_succ' 3 b; have := u1.val_lt; omega
        have hlt2 : u2.val / 3 < 3 ^ b := by have h3p : 3 ^ (b + 1) = 3 * 3 ^ b := pow_succ' 3 b; have := u2.val_lt; omega
        have hv := congrArg ZMod.val heq
        rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hv
        exact ZMod.val_injective _ (by omega)
      · intro v _
        have hv_lt : 3 * v.val < 3 ^ (b + 1) := by have := v.val_lt; rw [pow_succ' 3 b]; omega
        let u : ZMod (3 ^ (b + 1)) := ((3 * v.val : ℕ) : ZMod (3 ^ (b + 1)))
        have huv : u.val = 3 * v.val := by dsimp only [u]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hv_lt]
        refine ⟨u, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [huv]; simp⟩), ?_⟩
        dsimp only; rw [huv, Nat.mul_div_cancel_left _ (by decide), ZMod.natCast_zmod_val]
      · intro u hu
        have h0 : u.val % 3 = 0 := not_not.mp (Finset.mem_filter.mp hu).2
        have hlt : u.val / 3 < 3 ^ b := by have h3p : 3 ^ (b + 1) = 3 * 3 ^ b := pow_succ' 3 b; have := u.val_lt; omega
        have he_eq : e3 (b + 1) (-u) = e3 b (-((u.val / 3 : ℕ) : ZMod (3 ^ b))) := by
          rw [← conj_e3_w15, ← conj_e3_w15]
          congr 1
          have hu_eq : u = ((3 * (u.val / 3) : ℕ) : ZMod (3 ^ (b + 1))) := by
            apply ZMod.val_injective
            rw [ZMod.val_natCast, show 3 * (u.val / 3) = u.val by omega, Nat.mod_eq_of_lt u.val_lt]
          conv_lhs => rw [hu_eq]
          rw [e3_natCast, e3_natCast]
          congr 1
          have hp : ((3 ^ (b + 1) : ℕ) : ℂ) = 3 * ((3 ^ b : ℕ) : ℂ) := by exact_mod_cast (pow_succ' 3 b)
          rw [hp]; push_cast; ring
        rw [he_eq]
    linarith
  have hp1 := parseval_geom_inv_zmod_w15 (b + 1) ha0 ha1
  have hp0' := parseval_geom_inv_zmod_w15 b ha0 ha1
  have hsum1 : ∑ u : ZMod (3 ^ (b + 1)), (‖1 - (a : ℂ) * e3 (b + 1) (-u)‖ ^ 2)⁻¹ =
      ((3 ^ (b + 1) : ℕ) : ℝ) * ((1 + a ^ (3 ^ (b + 1))) / ((1 - a ^ (3 ^ (b + 1))) * (1 - a ^ 2))) := by
    have hne : ((3 ^ (b + 1) : ℕ) : ℝ) ≠ 0 := by positivity
    rw [← hp1]; field_simp [hne]
  have hsum0 : ∑ v : ZMod (3 ^ b), (‖1 - (a : ℂ) * e3 b (-v)‖ ^ 2)⁻¹ =
      ((3 ^ b : ℕ) : ℝ) * ((1 + a ^ (3 ^ b)) / ((1 - a ^ (3 ^ b)) * (1 - a ^ 2))) := by
    have hne : ((3 ^ b : ℕ) : ℝ) ≠ 0 := by positivity
    rw [← hp0']; field_simp [hne]
  have hx_eq : a ^ (3 ^ b) = x := by dsimp only [a, x]; rw [← pow_mul]
  have hx3_eq : a ^ (3 ^ (b + 1)) = x ^ 3 := by
    dsimp only [a, x]; rw [← pow_mul, ← pow_mul, pow_succ 3 b]; congr 1; ring
  have hx_pos : 0 < x := by dsimp only [x]; exact pow_pos (by linarith) _
  have hx_lt1 : x < 1 := by dsimp only [x]; exact pow_lt_one₀ (by linarith) (by linarith) (by positivity)
  have h1mx : 0 < 1 - x := by linarith
  have h1mx3 : 0 < 1 - x ^ 3 := sub_pos.mpr (pow_lt_one₀ hx_pos.le hx_lt1 (by decide))
  have hclosed : primMeanWeight3 b p = (3 * p / (2 - p)) * (1 - x * (1 - x) * (1 + 2 * x) / (1 - x ^ 3)) := by
    unfold primMeanWeight3
    rw [hreindex, hsplit_u, hsum1, hsum0, hx_eq, hx3_eq]
    have h1ma2 : 1 - a ^ 2 = p * (2 - p) * (1 + (1 - p) ^ 2) := by dsimp only [a]; ring
    have h3p : ((3 ^ (b + 1) : ℕ) : ℝ) = 3 * ((3 ^ b : ℕ) : ℝ) := by exact_mod_cast (pow_succ' 3 b)
    have h2_3b : ((2 * 3 ^ b : ℕ) : ℝ) = 2 * ((3 ^ b : ℕ) : ℝ) := by push_cast; rfl
    rw [h1ma2, h3p, h2_3b]
    have h3bne : ((3 ^ b : ℕ) : ℝ) ≠ 0 := by positivity
    have h2mp : 2 - p ≠ 0 := by linarith
    have h1pq2 : 1 + (1 - p) ^ 2 ≠ 0 := by positivity
    field_simp [h3bne, hp0.ne', h2mp, h1pq2, h1mx.ne', h1mx3.ne']
    ring
  refine ⟨hclosed, ?_⟩
  rw [hclosed]
  have hlam_pos : 0 < 3 * p / (2 - p) := div_pos (by linarith) (by linarith)
  have hdrop_pos : 0 < x * (1 - x) * (1 + 2 * x) / (1 - x ^ 3) := by positivity
  nlinarith

private theorem shellColWeight3_symm_w15 (b : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (r : ZMod (2 * 3 ^ (b + 1))) (hr_pos : 0 < r.val) (hr_lt : r.val < 3 ^ (b + 1)) :
    shellColWeight3 b p (((3 ^ (b + 1) - r.val : ℕ) : ZMod (2 * 3 ^ (b + 1)))) =
      shellColWeight3 b p r := by
  rw [shellColWeight3_closed_w15 b hp0 hp1, shellColWeight3_closed_w15 b hp0 hp1]
  congr 2
  have hv : (((3 ^ (b + 1) - r.val : ℕ) : ZMod (2 * 3 ^ (b + 1)))).val = 3 ^ (b + 1) - r.val := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  rw [hv]
  have hneg_eq : -(((3 ^ (b + 1) - r.val : ℕ) : ZMod (3 ^ (b + 1)))) =
      ((r.val : ℕ) : ZMod (3 ^ (b + 1))) := by
    rw [neg_eq_iff_add_eq_zero, ← Nat.cast_add, show 3 ^ (b + 1) - r.val + r.val = 3 ^ (b + 1) by omega,
      ZMod.natCast_self]
  rw [hneg_eq]
  have hconj : 1 - (((1 - p) ^ 2 : ℝ) : ℂ) * e3 (b + 1) ((r.val : ℕ) : ZMod (3 ^ (b + 1))) =
      starRingEnd ℂ (1 - (((1 - p) ^ 2 : ℝ) : ℂ) * e3 (b + 1) (-((r.val : ℕ) : ZMod (3 ^ (b + 1))))) := by
    simp only [map_sub, map_one, map_mul, Complex.conj_ofReal, conj_e3_w15, neg_neg]
  rw [hconj, Complex.norm_conj]

private theorem sum_shellColWeight3_mod3_w15 (b : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (c : ℕ)
    (hc : c = 1 ∨ c = 2) :
    ∑ r ∈ (Finset.univ : Finset (ZMod (2 * 3 ^ (b + 1)))).filter
        (fun r => r.val < 3 ^ (b + 1) ∧ r.val % 3 = c),
      shellColWeight3 b p r = ((3 ^ b : ℕ) : ℝ) * primMeanWeight3 b p := by
  let S1 := (Finset.univ : Finset (ZMod (2 * 3 ^ (b + 1)))).filter (fun r => r.val < 3 ^ (b + 1) ∧ r.val % 3 = 1)
  let S2 := (Finset.univ : Finset (ZMod (2 * 3 ^ (b + 1)))).filter (fun r => r.val < 3 ^ (b + 1) ∧ r.val % 3 = 2)
  let Sall := (Finset.univ : Finset (ZMod (2 * 3 ^ (b + 1)))).filter (fun r => r.val < 3 ^ (b + 1) ∧ r.val % 3 ≠ 0)
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]; intro r h1 h2
    have := (Finset.mem_filter.mp h1).2.2; have := (Finset.mem_filter.mp h2).2.2; omega
  have hunion : S1 ∪ S2 = Sall := by
    ext r; simp only [S1, S2, Sall, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  have htot : ∑ r ∈ S1, shellColWeight3 b p r + ∑ r ∈ S2, shellColWeight3 b p r =
      ((2 * 3 ^ b : ℕ) : ℝ) * primMeanWeight3 b p := by
    rw [← Finset.sum_union hdisj, hunion]
    unfold primMeanWeight3; dsimp only [Sall]
    have hne : ((2 * 3 ^ b : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hne]
  have hsym : ∑ r ∈ S1, shellColWeight3 b p r = ∑ r ∈ S2, shellColWeight3 b p r := by
    have h3dvd : 3 ∣ 3 ^ (b + 1) := by rw [pow_succ']; exact dvd_mul_right 3 _
    obtain ⟨m3, hm3⟩ := h3dvd
    refine Finset.sum_nbij (fun r : ZMod (2 * 3 ^ (b + 1)) => ((3 ^ (b + 1) - r.val : ℕ) : ZMod (2 * 3 ^ (b + 1))))
      ?_ ?_ ?_ ?_
    · intro r hr
      have h := (Finset.mem_filter.mp hr).2
      have hlt : 3 ^ (b + 1) - r.val < 2 * 3 ^ (b + 1) := by omega
      have hv : ((3 ^ (b + 1) - r.val : ℕ) : ZMod (2 * 3 ^ (b + 1))).val = 3 ^ (b + 1) - r.val := by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hv]; omega⟩
    · intro r1 hr1 r2 hr2 heq
      have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hr1)).2.1
      have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hr2)).2.1
      have hv := congrArg ZMod.val heq
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv
      exact ZMod.val_injective _ (by omega)
    · intro r2 hr2
      have h := (Finset.mem_filter.mp (Finset.mem_coe.mp hr2)).2
      let r1 : ZMod (2 * 3 ^ (b + 1)) := ((3 ^ (b + 1) - r2.val : ℕ) : ZMod (2 * 3 ^ (b + 1)))
      have hr1v : r1.val = 3 ^ (b + 1) - r2.val := by
        dsimp only [r1]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      refine ⟨r1, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hr1v]; omega⟩), ?_⟩
      apply ZMod.val_injective
      dsimp only
      rw [hr1v, show 3 ^ (b + 1) - (3 ^ (b + 1) - r2.val) = r2.val by omega, ZMod.val_natCast,
        Nat.mod_eq_of_lt r2.val_lt]
    · intro r hr
      have h := (Finset.mem_filter.mp hr).2
      exact (shellColWeight3_symm_w15 b hp0 hp1 r (by omega) h.1).symm
  have h2cast : ((2 * 3 ^ b : ℕ) : ℝ) = 2 * ((3 ^ b : ℕ) : ℝ) := by push_cast; rfl
  rw [h2cast] at htot
  rcases hc with rfl | rfl
  · change ∑ r ∈ S1, shellColWeight3 b p r = _; linarith
  · change ∑ r ∈ S2, shellColWeight3 b p r = _; linarith

private theorem card_zmod_mod3_w15 (n : ℕ) (c : ℕ) (hc : c = 1 ∨ c = 2) :
    ((Finset.univ : Finset (ZMod (3 ^ (n + 1)))).filter (fun k => k.val % 3 = c)).card = 3 ^ n := by
  have hbij : ((Finset.univ : Finset (ZMod (3 ^ (n + 1)))).filter (fun k => k.val % 3 = c)).card =
      (Finset.range (3 ^ n)).card := by
    refine Finset.card_bij (fun (k : ZMod (3 ^ (n + 1))) _ => k.val / 3) ?_ ?_ ?_
    · intro k _
      have h3p : 3 ^ (n + 1) = 3 * 3 ^ n := pow_succ' 3 n
      have := k.val_lt
      exact Finset.mem_range.mpr (by omega)
    · intro k1 hk1 k2 hk2 heq
      have h1 := (Finset.mem_filter.mp hk1).2
      have h2 := (Finset.mem_filter.mp hk2).2
      exact ZMod.val_injective _ (by omega)
    · intro q hq
      have hqlt : q < 3 ^ n := Finset.mem_range.mp hq
      have hlt : 3 * q + c < 3 ^ (n + 1) := by rw [pow_succ' 3 n]; omega
      let k : ZMod (3 ^ (n + 1)) := ((3 * q + c : ℕ) : ZMod (3 ^ (n + 1)))
      have hkv : k.val = 3 * q + c := by dsimp only [k]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
      refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hkv]; omega⟩, ?_⟩
      rw [hkv]; omega
  rw [hbij, Finset.card_range]

private theorem card_half_mod3_w15 (b : ℕ) (c : ℕ) (hc : c = 1 ∨ c = 2) :
    ((Finset.univ : Finset (ZMod (2 * 3 ^ (b + 1)))).filter
      (fun r => r.val < 3 ^ (b + 1) ∧ r.val % 3 = c)).card = 3 ^ b := by
  have hbij : ((Finset.univ : Finset (ZMod (2 * 3 ^ (b + 1)))).filter
        (fun r => r.val < 3 ^ (b + 1) ∧ r.val % 3 = c)).card =
      ((Finset.univ : Finset (ZMod (3 ^ (b + 1)))).filter (fun k => k.val % 3 = c)).card := by
    refine Finset.card_bij (fun (r : ZMod (2 * 3 ^ (b + 1))) _ => ((r.val : ℕ) : ZMod (3 ^ (b + 1))))
      ?_ ?_ ?_
    · intro r hr
      have h := (Finset.mem_filter.mp hr).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt h.1]; exact h.2
    · intro r1 hr1 r2 hr2 heq
      have h1 := (Finset.mem_filter.mp hr1).2.1
      have h2 := (Finset.mem_filter.mp hr2).2.1
      have hv := congrArg ZMod.val heq
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hv
      exact ZMod.val_injective _ hv
    · intro k hk
      have h := (Finset.mem_filter.mp hk).2
      let r : ZMod (2 * 3 ^ (b + 1)) := ((k.val : ℕ) : ZMod (2 * 3 ^ (b + 1)))
      have hrv : r.val = k.val := by
        dsimp only [r]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by have := k.val_lt; omega)]
      refine ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hrv]; exact ⟨k.val_lt, h⟩⟩, ?_⟩
      rw [hrv, ZMod.natCast_zmod_val]
  rw [hbij, card_zmod_mod3_w15 b c hc]

private theorem complex_cauchy_schwarz_w15 {ι : Type*} (S : Finset ι) (a b : ι → ℂ) :
    ‖∑ i ∈ S, a i * b i‖ ^ 2 ≤ (∑ i ∈ S, ‖a i‖ ^ 2) * (∑ i ∈ S, ‖b i‖ ^ 2) := by
  have h1 : ‖∑ i ∈ S, a i * b i‖ ≤ ∑ i ∈ S, ‖a i‖ * ‖b i‖ := by
    calc ‖∑ i ∈ S, a i * b i‖ ≤ ∑ i ∈ S, ‖a i * b i‖ := norm_sum_le S _
      _ = ∑ i ∈ S, ‖a i‖ * ‖b i‖ := Finset.sum_congr rfl fun i _ => norm_mul _ _
  have h2 : ‖∑ i ∈ S, a i * b i‖ ^ 2 ≤ (∑ i ∈ S, ‖a i‖ * ‖b i‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  exact le_trans h2 (Finset.sum_mul_sq_le_sq_mul_sq S (fun i => ‖a i‖) (fun i => ‖b i‖))

/-- **CONCRETE `3`-ADIC EQUI-DIAGONAL POLAR ISOMETRY, `1`-LINE `2`-STEP FROBENIUS ENERGY-DECOUPLING, & CONCRETE `L^2 → L^{2s}` SPIKE-CRUSHING + BARRIER #19 ON TAO'S OPERATOR `T_b^{(v_min)}(p)` (`[JY1A]` + `[KC1A]` + `[KD1]` + `[KE1]`)**:
Unconditionally for **ALL `b : ℕ`** (`N = b + 1 ≥ 1`, including `b = 0`!), **ALL `v_min : ℕ`** (`SHIFT = 0`, `TRUE = 1`, `V ≥ 2 = 2`, ...), **ALL `p ∈ (0, 1)`**, and **ALL `s ≥ 1`**:
1. **Exact Parity Sign Law of `J_b`**:
   `J_b(k, r + 3^(b+1)) = (if k % 3 = r % 3 then 1 else -1) · J_b(k, r)`.
2. **Exact Closed-Form `primMeanWeight3 b p` & Universal Sub-Lambda Inequality**:
   `W̄_p^{prim}(b) = (3 p / (2 - p)) · (1 - x (1 - x) (1 + 2 x) / (1 - x^3)) < 3 p / (2 - p)` (`x = (1 - p)^{2 · 3^b}`).
3. **Exact Column Orthogonality, Polar Isometry, Equi-Diagonal Law, Row Energy, & Sharp `L^2 → L^∞` Dispersion**:
   - `T_b^* T_b = diag(shellColWeight3 b p)` (`v_min`-independent!),
   - `U_b^* U_b = I`, `diag(U_b U_b^*) = (1 / 3) I` (`‖U_b‖_{2 → ∞} = 1 / √3`),
   - `diag(T_b T_b^*) = (1 / 3) W̄_p^{prim}(b) I`,
   - `∀ v, ‖(T_b v)_k‖^2 ≤ ((1 / 3) W̄_p^{prim}(b)) ∑_r ‖v r‖^2` with exact equality attained at `v r = conj (T_b k r)`!
4. **`1`-Line Exact `2`-Step Frobenius Energy-Decoupling (`[JY1A]` + `[KC1A]`)**:
   `(1 / (2 · 3^b)) ‖T_{b+1}^{(v_min)}(p) · T_b^{(v_min)}(p)‖_F^2 = W̄_p^{prim}(b) · W̄_p^{prim}(b + 1) < (3 p / (2 - p))^2`.
5. **Concrete `3`-Adic `2`-Value Geometric Block-Hadamard, Exact `L^2 → L^{2s}` & `L^∞` Spike-Crushing, & Barrier #19 (`∀ v_min : ℕ`)**:
   - `(2 · 3^(b+1)) ‖U_b^{(v_min)}(p)(k, r)‖^2 = if (k % 3 = r % 3 ↔ v_min % 2 = 0) then 2 / (1 + q^2) else 2 q^2 / (1 + q^2)`,
   - Exact `L^{2 s}` spike kurtosis `= spikeKurtosisPow 3 s p = 2^{s - 1} (1 + q^{2 s}) / (1 + q^2)^s` (`34/25` at `s = 2, p = 1/2`, `52/25` at `s = 3, p = 1/2`),
   - Exact `L^2 → L^∞` spike squared norm `= spikeLinfSq 3 p = 2 / (1 + q^2)` (`8/5` at `p = 1/2`) — **100% INVARIANT across ALL `v_min : ℕ` (Barrier #19!)**. -/
theorem concrete_three_adic_equi_diagonal_polar_isometry_two_step_frobenius_and_l2s_spike_crushing :
    (∀ (b : ℕ) (k : ZMod (3 ^ (b + 2))) (r : ZMod (2 * 3 ^ (b + 1))),
      k.val % 3 ≠ 0 → r.val % 3 ≠ 0 →
      jacobiHadamardKernel b k (r + ((3 ^ (b + 1) : ℕ) : ZMod (2 * 3 ^ (b + 1)))) =
        (if k.val % 3 = r.val % 3 then (1 : ℂ) else -1) * jacobiHadamardKernel b k r) ∧
    (∀ (b : ℕ) (p : ℝ), 0 < p → p < 1 →
      let x := (1 - p) ^ (2 * 3 ^ b)
      primMeanWeight3 b p = (3 * p / (2 - p)) * (1 - x * (1 - x) * (1 + 2 * x) / (1 - x ^ 3)) ∧
      primMeanWeight3 b p < 3 * p / (2 - p)) ∧
    (∀ (b v_min : ℕ) (p : ℝ), 0 < p → p < 1 →
      let PK := (Finset.univ : Finset (ZMod (3 ^ (b + 2)))).filter (fun k => k.val % 3 ≠ 0)
      let HR := (Finset.univ : Finset (ZMod (2 * 3 ^ (b + 1)))).filter
        (fun r => r.val < 3 ^ (b + 1) ∧ r.val % 3 ≠ 0)
      (∀ r1 ∈ HR, ∀ r2 ∈ HR,
        ∑ k ∈ PK, starRingEnd ℂ (shellTransferMat3 b v_min p k r1) * shellTransferMat3 b v_min p k r2 =
          if r1 = r2 then ((shellColWeight3 b p r1 : ℝ) : ℂ) else 0) ∧
      (∀ r1 ∈ HR, ∀ r2 ∈ HR,
        ∑ k ∈ PK, starRingEnd ℂ (shellPolarIso3 b v_min p k r1) * shellPolarIso3 b v_min p k r2 =
          if r1 = r2 then 1 else 0) ∧
      (∀ k ∈ PK, ∑ r ∈ HR, ‖shellPolarIso3 b v_min p k r‖ ^ 2 = 1 / 3) ∧
      (∀ k ∈ PK, ∑ r ∈ HR, ‖shellTransferMat3 b v_min p k r‖ ^ 2 = (1 / 3 : ℝ) * primMeanWeight3 b p) ∧
      (∀ k ∈ PK,
        (∀ v : ZMod (2 * 3 ^ (b + 1)) → ℂ,
          ‖∑ r ∈ HR, shellTransferMat3 b v_min p k r * v r‖ ^ 2 ≤
            ((1 / 3 : ℝ) * primMeanWeight3 b p) * ∑ r ∈ HR, ‖v r‖ ^ 2) ∧
        (let vstar : ZMod (2 * 3 ^ (b + 1)) → ℂ := fun r => starRingEnd ℂ (shellTransferMat3 b v_min p k r)
         ‖∑ r ∈ HR, shellTransferMat3 b v_min p k r * vstar r‖ ^ 2 =
            ((1 / 3 : ℝ) * primMeanWeight3 b p) * ∑ r ∈ HR, ‖vstar r‖ ^ 2))) ∧
    (∀ (b v_min : ℕ) (p : ℝ), 0 < p → p < 1 →
      let PK2 := (Finset.univ : Finset (ZMod (3 ^ (b + 3)))).filter (fun k => k.val % 3 ≠ 0)
      let HR1 := (Finset.univ : Finset (ZMod (2 * 3 ^ (b + 1)))).filter
        (fun r => r.val < 3 ^ (b + 1) ∧ r.val % 3 ≠ 0)
      (1 / ((2 * 3 ^ b : ℕ) : ℝ)) *
          ∑ k2 ∈ PK2, ∑ r1 ∈ HR1, ‖twoStepShellTransfer3 b v_min p k2 r1‖ ^ 2 =
        primMeanWeight3 b p * primMeanWeight3 (b + 1) p ∧
      primMeanWeight3 b p * primMeanWeight3 (b + 1) p < (3 * p / (2 - p)) ^ 2) ∧
    (∀ (b v_min : ℕ) (p : ℝ), 0 < p → p < 1 →
      let PK := (Finset.univ : Finset (ZMod (3 ^ (b + 2)))).filter (fun k => k.val % 3 ≠ 0)
      let HR := (Finset.univ : Finset (ZMod (2 * 3 ^ (b + 1)))).filter
        (fun r => r.val < 3 ^ (b + 1) ∧ r.val % 3 ≠ 0)
      (∀ k ∈ PK, ∀ r ∈ HR,
        ((2 * 3 ^ (b + 1) : ℕ) : ℝ) * ‖shellPolarIso3 b v_min p k r‖ ^ 2 =
          if (k.val % 3 = r.val % 3 ↔ v_min % 2 = 0)
          then 2 / (1 + (1 - p) ^ 2) else 2 * (1 - p) ^ 2 / (1 + (1 - p) ^ 2)) ∧
      (∀ (s : ℕ), 1 ≤ s → ∀ r ∈ HR,
        (((2 * 3 ^ (b + 1) : ℕ) : ℝ) ^ (s - 1)) * (∑ k ∈ PK, ‖shellTransferMat3 b v_min p k r‖ ^ (2 * s)) /
          (∑ k ∈ PK, ‖shellTransferMat3 b v_min p k r‖ ^ 2) ^ s = spikeKurtosisPow 3 s p) ∧
      (∀ r ∈ HR,
        (∀ k ∈ PK, ((2 * 3 ^ (b + 1) : ℕ) : ℝ) * ‖shellPolarIso3 b v_min p k r‖ ^ 2 ≤ spikeLinfSq 3 p) ∧
        ∃ k ∈ PK, ((2 * 3 ^ (b + 1) : ℕ) : ℝ) * ‖shellPolarIso3 b v_min p k r‖ ^ 2 = spikeLinfSq 3 p)) := by
  -- Helper proving ALL §3 properties for a fixed (b, v_min, p) by instantiating §2's abstract theorem!
  have hsingle : ∀ (b v_min : ℕ) (p : ℝ), 0 < p → p < 1 →
      let PK := (Finset.univ : Finset (ZMod (3 ^ (b + 2)))).filter (fun k => k.val % 3 ≠ 0)
      let HR := (Finset.univ : Finset (ZMod (2 * 3 ^ (b + 1)))).filter
        (fun r => r.val < 3 ^ (b + 1) ∧ r.val % 3 ≠ 0)
      (∀ r1 ∈ HR, ∀ r2 ∈ HR,
        ∑ k ∈ PK, starRingEnd ℂ (shellTransferMat3 b v_min p k r1) * shellTransferMat3 b v_min p k r2 =
          if r1 = r2 then ((shellColWeight3 b p r1 : ℝ) : ℂ) else 0) ∧
      (∀ r1 ∈ HR, ∀ r2 ∈ HR,
        ∑ k ∈ PK, starRingEnd ℂ (shellPolarIso3 b v_min p k r1) * shellPolarIso3 b v_min p k r2 =
          if r1 = r2 then 1 else 0) ∧
      (∀ k ∈ PK, ∑ r ∈ HR, ‖shellPolarIso3 b v_min p k r‖ ^ 2 = 1 / 3) ∧
      (∀ k ∈ PK, ∑ r ∈ HR, ‖shellTransferMat3 b v_min p k r‖ ^ 2 = (1 / 3 : ℝ) * primMeanWeight3 b p) ∧
      (∀ k ∈ PK, ∀ r ∈ HR,
        ((2 * 3 ^ (b + 1) : ℕ) : ℝ) * ‖shellPolarIso3 b v_min p k r‖ ^ 2 =
          if (k.val % 3 = r.val % 3 ↔ v_min % 2 = 0)
          then 2 / (1 + (1 - p) ^ 2) else 2 * (1 - p) ^ 2 / (1 + (1 - p) ^ 2)) ∧
      (∀ (s : ℕ), 1 ≤ s → ∀ r ∈ HR,
        (((2 * 3 ^ (b + 1) : ℕ) : ℝ) ^ (s - 1)) * (∑ k ∈ PK, ‖shellTransferMat3 b v_min p k r‖ ^ (2 * s)) /
          (∑ k ∈ PK, ‖shellTransferMat3 b v_min p k r‖ ^ 2) ^ s = spikeKurtosisPow 3 s p) ∧
      (∀ r ∈ HR,
        (∀ k ∈ PK, ((2 * 3 ^ (b + 1) : ℕ) : ℝ) * ‖shellPolarIso3 b v_min p k r‖ ^ 2 ≤ spikeLinfSq 3 p) ∧
        ∃ k ∈ PK, ((2 * 3 ^ (b + 1) : ℕ) : ℝ) * ‖shellPolarIso3 b v_min p k r‖ ^ 2 = spikeLinfSq 3 p) := by
    intro b v_min p hp0 hp1 PK HR
    let hshift : ZMod (2 * 3 ^ (b + 1)) := ((3 ^ (b + 1) : ℕ) : ZMod (2 * 3 ^ (b + 1)))
    let K := {k : ZMod (3 ^ (b + 2)) // k.val % 3 ≠ 0}
    let R := {r : ZMod (2 * 3 ^ (b + 1)) // r.val < 3 ^ (b + 1) ∧ r.val % 3 ≠ 0}
    have hsum_PK : ∀ {β : Type} [AddCommMonoid β] (f : ZMod (3 ^ (b + 2)) → β),
        ∑ k : K, f k.1 = ∑ k ∈ PK, f k := fun f =>
      (Finset.sum_subtype PK (p := fun k : ZMod (3 ^ (b + 2)) => k.val % 3 ≠ 0)
        (fun _ => by simp only [PK, Finset.mem_filter, Finset.mem_univ, true_and]) f).symm
    have hsum_HR : ∀ {β : Type} [AddCommMonoid β] (f : ZMod (2 * 3 ^ (b + 1)) → β),
        ∑ r : R, f r.1 = ∑ r ∈ HR, f r := fun f =>
      (Finset.sum_subtype HR (p := fun r : ZMod (2 * 3 ^ (b + 1)) => r.val < 3 ^ (b + 1) ∧ r.val % 3 ≠ 0)
        (fun _ => by simp only [HR, Finset.mem_filter, Finset.mem_univ, true_and]) f).symm
    -- Cardinalities |K| = 2 * 3^(b+1) and |R| = 2 * 3^b!
    have hcardK : Fintype.card K = 2 * 3 ^ (b + 1) := by
      rw [Fintype.card_subtype]
      have hdisj : Disjoint
          ((Finset.univ : Finset (ZMod (3 ^ (b + 2)))).filter (fun k => k.val % 3 = 1))
          ((Finset.univ : Finset (ZMod (3 ^ (b + 2)))).filter (fun k => k.val % 3 = 2)) := by
        rw [Finset.disjoint_left]; intro k h1 h2
        have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
      have hunion : (Finset.univ : Finset (ZMod (3 ^ (b + 2)))).filter (fun k => k.val % 3 ≠ 0) =
          ((Finset.univ : Finset (ZMod (3 ^ (b + 2)))).filter (fun k => k.val % 3 = 1)) ∪
          ((Finset.univ : Finset (ZMod (3 ^ (b + 2)))).filter (fun k => k.val % 3 = 2)) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]; omega
      rw [hunion, Finset.card_union_of_disjoint hdisj,
        card_zmod_mod3_w15 (b + 1) 1 (Or.inl rfl), card_zmod_mod3_w15 (b + 1) 2 (Or.inr rfl)]
      ring
    have hcardR : Fintype.card R = 2 * 3 ^ b := by
      rw [Fintype.card_subtype]
      have hdisj : Disjoint
          ((Finset.univ : Finset (ZMod (2 * 3 ^ (b + 1)))).filter (fun r => r.val < 3 ^ (b + 1) ∧ r.val % 3 = 1))
          ((Finset.univ : Finset (ZMod (2 * 3 ^ (b + 1)))).filter (fun r => r.val < 3 ^ (b + 1) ∧ r.val % 3 = 2)) := by
        rw [Finset.disjoint_left]; intro r h1 h2
        have := (Finset.mem_filter.mp h1).2.2; have := (Finset.mem_filter.mp h2).2.2; omega
      have hunion : (Finset.univ : Finset (ZMod (2 * 3 ^ (b + 1)))).filter (fun r => r.val < 3 ^ (b + 1) ∧ r.val % 3 ≠ 0) =
          ((Finset.univ : Finset (ZMod (2 * 3 ^ (b + 1)))).filter (fun r => r.val < 3 ^ (b + 1) ∧ r.val % 3 = 1)) ∪
          ((Finset.univ : Finset (ZMod (2 * 3 ^ (b + 1)))).filter (fun r => r.val < 3 ^ (b + 1) ∧ r.val % 3 = 2)) := by
        ext r; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]; omega
      rw [hunion, Finset.card_union_of_disjoint hdisj,
        card_half_mod3_w15 b 1 (Or.inl rfl), card_half_mod3_w15 b 2 (Or.inr rfl)]
      ring
    have hKR_ratio : Fintype.card K = 3 * Fintype.card R := by
      rw [hcardK, hcardR, pow_succ' 3 b]; ring
    let J : K → R → Fin (3 - 1) → ℂ := fun k r c =>
      jacobiHadamardKernel b k.1 (r.1 + if c.val = 0 then 0 else hshift)
    let tMod : K → R → ℕ := fun k r => if k.1.val % 3 = r.1.val % 3 then 0 else 1
    let z : R → ℂ := fun r => charTwoThreePow b (-r.1)
    -- Verify the 6 hypotheses of universal_madic_geometric_block_hadamard_and_l2s_spike_crushing.2.1!
    have hJ_shift : ∀ k r (c : Fin (3 - 1)), J k r c =
        Complex.exp (-(2 * Real.pi * Complex.I * ((c.val * tMod k r : ℕ) : ℂ) / ((3 - 1 : ℕ) : ℂ))) *
          J k r ⟨0, by decide⟩ := by
      intro k r c
      fin_cases c
      · dsimp only [J]; simp
      · dsimp only [J, tMod, hshift]
        simp only [show ¬(1 = 0) by decide, ↓reduceIte, add_zero, one_mul]
        rw [jacobiHadamardKernel_half_shift_w15 b k.1 r.1 k.2 r.2.2]
        congr 1
        by_cases hkr : k.1.val % 3 = r.1.val % 3
        · simp only [hkr, ↓reduceIte, Nat.cast_zero, mul_zero, zero_div, neg_zero, Complex.exp_zero]
        · simp only [hkr, ↓reduceIte, Nat.cast_one, mul_one]
          have harg : -(2 * Real.pi * Complex.I / ((3 - 1 : ℕ) : ℂ)) = -(Real.pi * Complex.I) := by
            norm_num; ring
          rw [harg, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
    have hJ_flat : ∀ k r, ‖J k r ⟨0, by decide⟩‖ ^ 2 =
        (3 : ℝ) / (((3 - 1 : ℕ) : ℝ) * (Fintype.card K : ℝ)) := by
      intro k r
      dsimp only [J]; simp only [↓reduceIte, add_zero]
      rw [(complete_three_adic_stationary_phase_amplitude_and_phase_closed_form b k.1 r.1 k.2 r.2.2).2.2.2,
        hcardK]
      have h3p : ((2 * 3 ^ (b + 1) : ℕ) : ℝ) = 6 * ((3 ^ b : ℕ) : ℝ) := by
        rw [pow_succ' 3 b]; push_cast; ring
      rw [h3p]
      have hne : ((3 ^ b : ℕ) : ℝ) ≠ 0 := by positivity
      norm_num; field_simp [hne]; ring
    have hJ_orth : ∀ r1 r2 (c1 c2 : Fin (3 - 1)),
        ∑ k : K, starRingEnd ℂ (J k r1 c1) * J k r2 c2 =
          if r1 = r2 ∧ c1 = c2 then ((3 : ℝ) / ((3 - 1 : ℕ) : ℝ) : ℂ) else 0 := by
      intro r1 r2 c1 c2
      let a1 := r1.1 + if c1.val = 0 then 0 else hshift
      let a2 := r2.1 + if c2.val = 0 then 0 else hshift
      have ha_mod3 : ∀ (r : R) (c : Fin (3 - 1)), (r.1 + if c.val = 0 then 0 else hshift).val % 3 ≠ 0 := by
        intro r c
        fin_cases c
        · simp only [↓reduceIte, add_zero]; exact r.2.2
        · simp only [show ¬(1 = 0) by decide, ↓reduceIte]
          have hc : r.1 + hshift = ((r.1.val + 3 ^ (b + 1) : ℕ) : ZMod (2 * 3 ^ (b + 1))) := by
            dsimp only [hshift]; push_cast; rw [ZMod.natCast_zmod_val]
          have h3dvd : 3 ∣ 2 * 3 ^ (b + 1) := by rw [pow_succ' 3 b]; exact ⟨2 * 3 ^ b, by ring⟩
          have hmod_step : ∀ n : ℕ, (n + 3 ^ (b + 1)) % 3 = n % 3 := fun n => by
            rw [pow_succ' 3 b, Nat.add_mul_mod_self_left]
          rw [hc, ZMod.val_natCast, Nat.mod_mod_of_dvd _ h3dvd, hmod_step]
          exact r.2.2
      have hsub_sum : ∑ k : K, starRingEnd ℂ (J k r1 c1) * J k r2 c2 =
          ∑ k ∈ PK, starRingEnd ℂ (jacobiHadamardKernel b k a1) * jacobiHadamardKernel b k a2 :=
        hsum_PK (fun k => starRingEnd ℂ (jacobiHadamardKernel b k a1) * jacobiHadamardKernel b k a2)
      rw [hsub_sum, jacobiHadamardKernel_col_orthog_w15 b a1 a2 (ha_mod3 r1 c1) (ha_mod3 r2 c2)]
      have hiff : a1 = a2 ↔ r1 = r2 ∧ c1 = c2 := by
        have hv_of : ∀ (r : R) (c : Fin (3 - 1)),
            (r.1 + if c.val = 0 then 0 else hshift).val =
              if c.val = 0 then r.1.val else r.1.val + 3 ^ (b + 1) := by
          intro r c
          fin_cases c
          · simp
          · simp only [show ¬(1 = 0) by decide, ↓reduceIte]
            have hc : r.1 + hshift = ((r.1.val + 3 ^ (b + 1) : ℕ) : ZMod (2 * 3 ^ (b + 1))) := by
              dsimp only [hshift]; push_cast; rw [ZMod.natCast_zmod_val]
            rw [hc, ZMod.val_natCast, Nat.mod_eq_of_lt (by have := r.2.1; omega)]
        constructor
        · intro ha
          have hv := congrArg ZMod.val ha
          dsimp only [a1, a2] at hv
          rw [hv_of r1 c1, hv_of r2 c2] at hv
          have h1 := r1.2.1; have h2 := r2.2.1
          fin_cases c1 <;> fin_cases c2 <;> simp at hv
          · exact ⟨Subtype.ext (ZMod.val_injective _ hv), rfl⟩
          · omega
          · omega
          · exact ⟨Subtype.ext (ZMod.val_injective _ hv), rfl⟩
        · rintro ⟨rfl, rfl⟩; rfl
      by_cases h : r1 = r2 ∧ c1 = c2
      · have ha := hiff.mpr h
        simp only [h, ha, ↓reduceIte]; norm_num
      · have hne : a1 ≠ a2 := fun ha => h (hiff.mp ha)
        simp only [h, hne, ↓reduceIte]
    have hEq_col : ∀ r (a : Fin (3 - 1)),
        ((Finset.univ.filter (fun k : K => tMod k r % (3 - 1) = a.val)).card : ℝ) =
        (Fintype.card K : ℝ) / ((3 - 1 : ℕ) : ℝ) := by
      intro r a
      have hr12 : r.1.val % 3 = 1 ∨ r.1.val % 3 = 2 := by have := r.2.2; omega
      let target : ℕ := if a.val = 0 then r.1.val % 3 else 3 - r.1.val % 3
      have ht12 : target = 1 ∨ target = 2 := by dsimp only [target]; split_ifs <;> omega
      have hcard_eq : (Finset.univ.filter (fun k : K => tMod k r % (3 - 1) = a.val)).card =
          ((Finset.univ : Finset (ZMod (3 ^ (b + 2)))).filter (fun k => k.val % 3 = target)).card := by
        refine Finset.card_bij (fun (k : K) _ => k.1) ?_ ?_ ?_
        · intro k hk
          have hm := (Finset.mem_filter.mp hk).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have hk12 : k.1.val % 3 = 1 ∨ k.1.val % 3 = 2 := by have := k.2; omega
          dsimp only [tMod, target] at hm ⊢
          fin_cases a
          · simp at hm ⊢
            by_cases hkr : k.1.val % 3 = r.1.val % 3
            · exact hkr
            · simp [hkr] at hm
          · simp at hm ⊢
            by_cases hkr : k.1.val % 3 = r.1.val % 3
            · simp [hkr] at hm
            · omega
        · intro k1 _ k2 _ h; exact Subtype.ext h
        · intro k hk
          have hm := (Finset.mem_filter.mp hk).2
          have hk_ne : k.val % 3 ≠ 0 := by omega
          refine ⟨⟨k, hk_ne⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
          dsimp only [tMod, target] at hm ⊢
          fin_cases a
          · simp at hm ⊢
            simp [hm]
          · simp at hm ⊢
            have hne : ¬(k.val % 3 = r.1.val % 3) := by omega
            simp [hne]
      rw [hcard_eq, card_zmod_mod3_w15 (b + 1) target ht12, hcardK]
      push_cast; ring
    have hEq_row : ∀ k (a : Fin (3 - 1)),
        ((Finset.univ.filter (fun r : R => tMod k r % (3 - 1) = a.val)).card : ℝ) =
        (Fintype.card R : ℝ) / ((3 - 1 : ℕ) : ℝ) := by
      intro k a
      have hk12 : k.1.val % 3 = 1 ∨ k.1.val % 3 = 2 := by have := k.2; omega
      let target : ℕ := if a.val = 0 then k.1.val % 3 else 3 - k.1.val % 3
      have ht12 : target = 1 ∨ target = 2 := by dsimp only [target]; split_ifs <;> omega
      have hcard_eq : (Finset.univ.filter (fun r : R => tMod k r % (3 - 1) = a.val)).card =
          ((Finset.univ : Finset (ZMod (2 * 3 ^ (b + 1)))).filter
            (fun r => r.val < 3 ^ (b + 1) ∧ r.val % 3 = target)).card := by
        refine Finset.card_bij (fun (r : R) _ => r.1) ?_ ?_ ?_
        · intro r hr
          have hm := (Finset.mem_filter.mp hr).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.2.1, ?_⟩
          have hr12 : r.1.val % 3 = 1 ∨ r.1.val % 3 = 2 := by have := r.2.2; omega
          dsimp only [tMod, target] at hm ⊢
          fin_cases a
          · simp at hm ⊢
            by_cases hkr : k.1.val % 3 = r.1.val % 3
            · exact hkr.symm
            · simp [hkr] at hm
          · simp at hm ⊢
            by_cases hkr : k.1.val % 3 = r.1.val % 3
            · simp [hkr] at hm
            · omega
        · intro r1 _ r2 _ h; exact Subtype.ext h
        · intro r hr
          have hm := (Finset.mem_filter.mp hr).2
          have hr_ne : r.val % 3 ≠ 0 := by omega
          refine ⟨⟨r, hm.1, hr_ne⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
          dsimp only [tMod, target] at hm ⊢
          fin_cases a
          · simp at hm ⊢
            simp [hm.2]
          · simp at hm ⊢
            have hne : ¬(k.1.val % 3 = r.val % 3) := by omega
            simp [hne]
      rw [hcard_eq, card_half_mod3_w15 b target ht12, hcardR]
      push_cast; ring
    -- Instantiate §2's universal theorem!
    have habs := universal_madic_geometric_block_hadamard_and_l2s_spike_crushing.2.1
      3 v_min (by decide) p hp0 hp1 K R J tMod z
      (by rw [hcardK]; positivity) (by rw [hcardR]; positivity) hKR_ratio
      (fun r => norm_charTwoThreePow_w15 b (-r.1)) hJ_shift hJ_flat hJ_orth hEq_col hEq_row
    -- Match abstract T with concrete shellTransferMat3 b v_min p!
    have hT_match : ∀ (k : K) (r : R),
        (∑ c : Fin (3 - 1), J k r c * geomFilterShift (3 - 1) v_min p (z r) c) =
        shellTransferMat3 b v_min p k.1 r.1 := fun k r => by
      rw [Fin.sum_univ_two]
      unfold shellTransferMat3 geomFilterShift geomTransferFilter3
      dsimp only [J, z, hshift]
      simp only [Fin.val_zero, Fin.val_one, ↓reduceIte, show ¬(1 = 0) by decide, add_zero,
        Nat.cast_zero, mul_zero, zero_div, neg_zero, Complex.exp_zero, one_mul]
      congr 1
      have hexp1 : Complex.exp (-(2 * Real.pi * Complex.I * (1 : ℂ) / ((3 - 1 : ℕ) : ℂ))) = -1 := by
        have harg : -(2 * Real.pi * Complex.I * (1 : ℂ) / ((3 - 1 : ℕ) : ℂ)) = -(Real.pi * Complex.I) := by
          norm_num; ring
        rw [harg, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
      have hzh : charTwoThreePow b (-(r.1 + ((3 ^ (b + 1) : ℕ) : ZMod (2 * 3 ^ (b + 1))))) =
          -charTwoThreePow b (-r.1) := by
        rw [neg_add, charTwoThreePow_add_w15, charTwoThreePow_neg_w15 b ((3 ^ (b + 1) : ℕ) : ZMod (2 * 3 ^ (b + 1))),
          charTwoThreePow_half_w15]; ring
      rw [Nat.cast_one, hexp1, hzh]; ring
    -- Match column squared norm ∑ k : K, ‖T k r‖^2 with shellColWeight3 b p r.1!
    have hcol_match : ∀ r1 ∈ HR, ∀ r2 ∈ HR,
        ∑ k ∈ PK, starRingEnd ℂ (shellTransferMat3 b v_min p k r1) * shellTransferMat3 b v_min p k r2 =
          if r1 = r2 then ((shellColWeight3 b p r1 : ℝ) : ℂ) else 0 := by
      intro r1 hr1 r2 hr2
      let r1' : R := ⟨r1, (Finset.mem_filter.mp hr1).2⟩
      let r2' : R := ⟨r2, (Finset.mem_filter.mp hr2).2⟩
      have hexp : ∀ k ∈ PK, starRingEnd ℂ (shellTransferMat3 b v_min p k r1) * shellTransferMat3 b v_min p k r2 =
          ∑ c1 : Fin 2, ∑ c2 : Fin 2,
            (starRingEnd ℂ (geomTransferFilter3 b v_min p (r1 + if c1.val = 0 then 0 else hshift)) *
              geomTransferFilter3 b v_min p (r2 + if c2.val = 0 then 0 else hshift)) *
            (starRingEnd ℂ (jacobiHadamardKernel b k (r1 + if c1.val = 0 then 0 else hshift)) *
              jacobiHadamardKernel b k (r2 + if c2.val = 0 then 0 else hshift)) := fun k _ => by
        rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
        unfold shellTransferMat3; dsimp only [hshift]
        simp only [Fin.val_zero, Fin.val_one, ↓reduceIte, show ¬(1 = 0) by decide, add_zero, map_add, map_mul]
        ring
      rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
      have hinner : ∀ c1 : Fin 2,
          ∑ k ∈ PK, ∑ c2 : Fin 2,
            (starRingEnd ℂ (geomTransferFilter3 b v_min p (r1 + if c1.val = 0 then 0 else hshift)) *
              geomTransferFilter3 b v_min p (r2 + if c2.val = 0 then 0 else hshift)) *
            (starRingEnd ℂ (jacobiHadamardKernel b k (r1 + if c1.val = 0 then 0 else hshift)) *
              jacobiHadamardKernel b k (r2 + if c2.val = 0 then 0 else hshift)) =
          if r1 = r2 then
            ((3 / 2 : ℝ) : ℂ) * ((‖geomTransferFilter3 b 1 p (r1 + if c1.val = 0 then 0 else hshift)‖ ^ 2 : ℝ) : ℂ)
          else 0 := by
        intro c1
        rw [Finset.sum_comm]
        have hinner2 : ∀ c2 : Fin 2,
            ∑ k ∈ PK,
              (starRingEnd ℂ (geomTransferFilter3 b v_min p (r1 + if c1.val = 0 then 0 else hshift)) *
                geomTransferFilter3 b v_min p (r2 + if c2.val = 0 then 0 else hshift)) *
              (starRingEnd ℂ (jacobiHadamardKernel b k (r1 + if c1.val = 0 then 0 else hshift)) *
                jacobiHadamardKernel b k (r2 + if c2.val = 0 then 0 else hshift)) =
            if r1 = r2 ∧ c1 = c2 then
              ((3 / 2 : ℝ) : ℂ) * ((‖geomTransferFilter3 b 1 p (r1 + if c1.val = 0 then 0 else hshift)‖ ^ 2 : ℝ) : ℂ)
            else 0 := by
          intro c2
          rw [← Finset.mul_sum]
          have hsub : ∑ k ∈ PK, starRingEnd ℂ (jacobiHadamardKernel b k (r1 + if c1.val = 0 then 0 else hshift)) *
                jacobiHadamardKernel b k (r2 + if c2.val = 0 then 0 else hshift) =
              ∑ k : K, starRingEnd ℂ (J k r1' c1) * J k r2' c2 :=
            (hsum_PK (fun k => starRingEnd ℂ (jacobiHadamardKernel b k (r1 + if c1.val = 0 then 0 else hshift)) *
              jacobiHadamardKernel b k (r2 + if c2.val = 0 then 0 else hshift))).symm
          rw [hsub, hJ_orth r1' r2' c1 c2]
          have hr_iff : r1' = r2' ↔ r1 = r2 := Subtype.ext_iff
          by_cases hc : r1 = r2 ∧ c1 = c2
          · obtain ⟨rfl, rfl⟩ := hc
            simp only [hr_iff, and_self, ↓reduceIte]
            have hnorm_v : ‖geomTransferFilter3 b v_min p (r1 + if c1.val = 0 then 0 else hshift)‖ =
                ‖geomTransferFilter3 b 1 p (r1 + if c1.val = 0 then 0 else hshift)‖ := by
              unfold geomTransferFilter3
              rw [norm_div, norm_div, norm_mul, norm_mul, norm_pow, pow_one,
                norm_charTwoThreePow_w15, one_pow]
            rw [mul_comm (starRingEnd ℂ _), Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm_v]
            push_cast; ring
          · have hc' : ¬(r1' = r2' ∧ c1 = c2) := by rwa [hr_iff]
            simp only [hc, hc', ↓reduceIte, mul_zero]
        simp_rw [hinner2]
        by_cases hr : r1 = r2
        · subst hr; simp only [true_and, ↓reduceIte, Finset.sum_ite_eq, Finset.mem_univ]
        · simp only [hr, false_and, ↓reduceIte, Finset.sum_const_zero]
      simp_rw [hinner]
      by_cases hr : r1 = r2
      · subst hr; simp only [↓reduceIte, Fin.sum_univ_two, Fin.val_zero, Fin.val_one,
          show ¬(1 = 0) by decide, add_zero]
        unfold shellColWeight3; dsimp only [hshift]; push_cast; ring
      · simp only [hr, ↓reduceIte, Finset.sum_const_zero]
    have hcol_norm_eq : ∀ r : R,
        (∑ k : K, ‖∑ c : Fin (3 - 1), J k r c * geomFilterShift (3 - 1) v_min p (z r) c‖ ^ 2) =
        shellColWeight3 b p r.1 := fun r => by
      have hC : ((∑ k : K, ‖∑ c : Fin (3 - 1), J k r c * geomFilterShift (3 - 1) v_min p (z r) c‖ ^ 2 : ℝ) : ℂ) =
          ((shellColWeight3 b p r.1 : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum]
        have h1 : ∀ k : K, ((‖∑ c : Fin (3 - 1), J k r c * geomFilterShift (3 - 1) v_min p (z r) c‖ ^ 2 : ℝ) : ℂ) =
            starRingEnd ℂ (shellTransferMat3 b v_min p k.1 r.1) * shellTransferMat3 b v_min p k.1 r.1 := fun k => by
          rw [hT_match k r, mul_comm (starRingEnd ℂ _), Complex.mul_conj, Complex.normSq_eq_norm_sq]
        simp_rw [h1]
        have hsub : ∑ k : K, starRingEnd ℂ (shellTransferMat3 b v_min p k.1 r.1) * shellTransferMat3 b v_min p k.1 r.1 =
            ∑ k ∈ PK, starRingEnd ℂ (shellTransferMat3 b v_min p k r.1) * shellTransferMat3 b v_min p k r.1 :=
          hsum_PK (fun k => starRingEnd ℂ (shellTransferMat3 b v_min p k r.1) * shellTransferMat3 b v_min p k r.1)
        rw [hsub, hcol_match r.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.2⟩) r.1
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.2⟩)]
        simp only [↓reduceIte]
      exact Complex.ofReal_injective hC
    have hU_match : ∀ (k : K) (r : R),
        (∑ c : Fin (3 - 1), J k r c * geomFilterShift (3 - 1) v_min p (z r) c) /
          ((Real.sqrt (∑ k' : K, ‖∑ c : Fin (3 - 1), J k' r c * geomFilterShift (3 - 1) v_min p (z r) c‖ ^ 2) : ℝ) : ℂ) =
        shellPolarIso3 b v_min p k.1 r.1 := fun k r => by
      rw [hT_match k r, hcol_norm_eq r]; rfl
    -- Translate all 5 conclusions of habs + compute exact row energy!
    have hU_iso_conc : ∀ r1 ∈ HR, ∀ r2 ∈ HR,
        ∑ k ∈ PK, starRingEnd ℂ (shellPolarIso3 b v_min p k r1) * shellPolarIso3 b v_min p k r2 =
          if r1 = r2 then 1 else 0 := by
      intro r1 hr1 r2 hr2
      let r1' : R := ⟨r1, (Finset.mem_filter.mp hr1).2⟩
      let r2' : R := ⟨r2, (Finset.mem_filter.mp hr2).2⟩
      have h1 := habs.1 r1' r2'
      dsimp only at h1
      simp_rw [hU_match] at h1
      have hsub : ∑ k : K, starRingEnd ℂ (shellPolarIso3 b v_min p k.1 r1) * shellPolarIso3 b v_min p k.1 r2 =
          ∑ k ∈ PK, starRingEnd ℂ (shellPolarIso3 b v_min p k r1) * shellPolarIso3 b v_min p k r2 :=
        hsum_PK (fun k => starRingEnd ℂ (shellPolarIso3 b v_min p k r1) * shellPolarIso3 b v_min p k r2)
      rw [← hsub]
      by_cases hr : r1 = r2
      · have hr' : r1' = r2' := Subtype.ext hr
        simp only [hr, hr', ↓reduceIte] at h1 ⊢; exact h1
      · have hr' : r1' ≠ r2' := fun h => hr (Subtype.ext_iff.mp h)
        simp only [hr, hr', ↓reduceIte] at h1 ⊢; exact h1
    have hU_row_conc : ∀ k ∈ PK, ∑ r ∈ HR, ‖shellPolarIso3 b v_min p k r‖ ^ 2 = 1 / 3 := by
      intro k hk
      let k' : K := ⟨k, (Finset.mem_filter.mp hk).2⟩
      have h1 := habs.2.1 k'
      dsimp only at h1
      simp_rw [hU_match] at h1
      have hsub : ∑ r : R, ‖shellPolarIso3 b v_min p k r.1‖ ^ 2 = ∑ r ∈ HR, ‖shellPolarIso3 b v_min p k r‖ ^ 2 :=
        hsum_HR (fun r => ‖shellPolarIso3 b v_min p k r‖ ^ 2)
      rw [← hsub]; exact h1
    have hU_entry_conc : ∀ k ∈ PK, ∀ r ∈ HR,
        ((2 * 3 ^ (b + 1) : ℕ) : ℝ) * ‖shellPolarIso3 b v_min p k r‖ ^ 2 =
          if (k.val % 3 = r.val % 3 ↔ v_min % 2 = 0)
          then 2 / (1 + (1 - p) ^ 2) else 2 * (1 - p) ^ 2 / (1 + (1 - p) ^ 2) := by
      intro k hk r hr
      let k' : K := ⟨k, (Finset.mem_filter.mp hk).2⟩
      let r' : R := ⟨r, (Finset.mem_filter.mp hr).2⟩
      have h1 := habs.2.2.1 k' r'
      dsimp only at h1
      rw [hU_match k' r', hcardK] at h1
      rw [h1]
      unfold geomBlockSpikeWeight
      dsimp only [tMod, k', r']
      have hq_ne : 1 - (1 - p) ^ 2 ≠ 0 := by nlinarith
      have h1pq2 : 1 + (1 - p) ^ 2 ≠ 0 := by positivity
      have hfac : 1 - (1 - p) ^ (2 * (3 - 1)) = (1 - (1 - p) ^ 2) * (1 + (1 - p) ^ 2) := by ring
      rw [hfac]
      by_cases hkr : k.val % 3 = r.val % 3 <;> by_cases hv : v_min % 2 = 0
      · simp only [hkr, hv, iff_self, ↓reduceIte, zero_add]
        have h0 : (3 - 1 - 0) % (3 - 1) = 0 := by decide
        rw [h0, mul_zero, pow_zero, mul_one, show ((3 - 1 : ℕ) : ℝ) = 2 by norm_num]
        generalize (1 - p) ^ 2 = q2 at hq_ne h1pq2 ⊢
        field_simp [hq_ne, h1pq2]
      · simp only [hkr, hv, true_iff, ↓reduceIte, zero_add]
        have h1' : (3 - 1 - v_min % (3 - 1)) % (3 - 1) = 1 := by omega
        rw [h1', mul_one, show ((3 - 1 : ℕ) : ℝ) = 2 by norm_num]
        generalize (1 - p) ^ 2 = q2 at hq_ne h1pq2 ⊢
        field_simp [hq_ne, h1pq2]
      · simp only [hkr, hv, false_iff, not_true_eq_false, ↓reduceIte]
        have h1' : (3 - 1 - (1 + v_min) % (3 - 1)) % (3 - 1) = 1 := by omega
        rw [h1', mul_one, show ((3 - 1 : ℕ) : ℝ) = 2 by norm_num]
        generalize (1 - p) ^ 2 = q2 at hq_ne h1pq2 ⊢
        field_simp [hq_ne, h1pq2]
      · simp only [hkr, hv, ↓reduceIte]
        have h0 : (3 - 1 - (1 + v_min) % (3 - 1)) % (3 - 1) = 0 := by omega
        rw [h0, mul_zero, pow_zero, mul_one, show ((3 - 1 : ℕ) : ℝ) = 2 by norm_num]
        generalize (1 - p) ^ 2 = q2 at hq_ne h1pq2 ⊢
        field_simp [hq_ne, h1pq2]
    -- Exact Row Energy diag(T_b T_b^*) = (1 / 3) * primMeanWeight3 b p!
    have hT_row_conc : ∀ k ∈ PK, ∑ r ∈ HR, ‖shellTransferMat3 b v_min p k r‖ ^ 2 =
        (1 / 3 : ℝ) * primMeanWeight3 b p := by
      intro k hk
      have hW_pos : ∀ r ∈ HR, 0 < shellColWeight3 b p r := fun r _ => by
        rw [shellColWeight3_closed_w15 b hp0 hp1]
        have hne : 1 - (((1 - p) ^ 2 : ℝ) : ℂ) * e3 (b + 1) (-((r.val : ℕ) : ZMod (3 ^ (b + 1)))) ≠ 0 := by
          intro h0
          have heq : (((1 - p) ^ 2 : ℝ) : ℂ) * e3 (b + 1) (-((r.val : ℕ) : ZMod (3 ^ (b + 1)))) = 1 := by
            linear_combination -h0
          have hn := congrArg norm heq
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_e3_w15, mul_one, norm_one] at hn
          nlinarith
        have hden : 0 < ‖1 - (((1 - p) ^ 2 : ℝ) : ℂ) * e3 (b + 1) (-((r.val : ℕ) : ZMod (3 ^ (b + 1))))‖ ^ 2 :=
          sq_pos_of_pos (norm_pos_iff.mpr hne)
        positivity
      have hT_eq_UW : ∀ r ∈ HR, ‖shellTransferMat3 b v_min p k r‖ ^ 2 =
          ‖shellPolarIso3 b v_min p k r‖ ^ 2 * shellColWeight3 b p r := fun r hr => by
        unfold shellPolarIso3
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow,
          Real.sq_sqrt (hW_pos r hr).le]
        field_simp [(hW_pos r hr).ne']
      rw [Finset.sum_congr rfl hT_eq_UW]
      -- Split HR into HR1 (r % 3 = 1) and HR2 (r % 3 = 2)!
      let HR1 := (Finset.univ : Finset (ZMod (2 * 3 ^ (b + 1)))).filter (fun r => r.val < 3 ^ (b + 1) ∧ r.val % 3 = 1)
      let HR2 := (Finset.univ : Finset (ZMod (2 * 3 ^ (b + 1)))).filter (fun r => r.val < 3 ^ (b + 1) ∧ r.val % 3 = 2)
      have hdisj : Disjoint HR1 HR2 := by
        rw [Finset.disjoint_left]; intro r h1 h2
        have := (Finset.mem_filter.mp h1).2.2; have := (Finset.mem_filter.mp h2).2.2; omega
      have hunion : HR1 ∪ HR2 = HR := by
        ext r; simp only [HR1, HR2, HR, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      rw [← hunion, Finset.sum_union hdisj]
      have hD_ne : ((2 * 3 ^ (b + 1) : ℕ) : ℝ) ≠ 0 := by positivity
      have hU_on : ∀ (c : ℕ), c = 1 ∨ c = 2 →
          let S := (Finset.univ : Finset (ZMod (2 * 3 ^ (b + 1)))).filter (fun r => r.val < 3 ^ (b + 1) ∧ r.val % 3 = c)
          ∑ r ∈ S, ‖shellPolarIso3 b v_min p k r‖ ^ 2 * shellColWeight3 b p r =
            ((if (k.val % 3 = c ↔ v_min % 2 = 0) then 2 / (1 + (1 - p) ^ 2)
              else 2 * (1 - p) ^ 2 / (1 + (1 - p) ^ 2)) / ((2 * 3 ^ (b + 1) : ℕ) : ℝ)) *
            (((3 ^ b : ℕ) : ℝ) * primMeanWeight3 b p) := by
        intro c hc S
        have hcon : ∑ r ∈ S, ‖shellPolarIso3 b v_min p k r‖ ^ 2 * shellColWeight3 b p r =
            ∑ r ∈ S, ((if (k.val % 3 = c ↔ v_min % 2 = 0) then 2 / (1 + (1 - p) ^ 2)
              else 2 * (1 - p) ^ 2 / (1 + (1 - p) ^ 2)) / ((2 * 3 ^ (b + 1) : ℕ) : ℝ)) *
              shellColWeight3 b p r := by
          refine Finset.sum_congr rfl fun r hr => ?_
          have hmem := (Finset.mem_filter.mp hr).2
          have hr_HR : r ∈ HR := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem.1, by omega⟩
          have hu := hU_entry_conc k hk r hr_HR
          rw [hmem.2] at hu
          have hval : ‖shellPolarIso3 b v_min p k r‖ ^ 2 =
              (if (k.val % 3 = c ↔ v_min % 2 = 0) then 2 / (1 + (1 - p) ^ 2)
                else 2 * (1 - p) ^ 2 / (1 + (1 - p) ^ 2)) / ((2 * 3 ^ (b + 1) : ℕ) : ℝ) := by
            rw [← hu]; field_simp [hD_ne]
          rw [hval]
        rw [hcon, ← Finset.mul_sum, sum_shellColWeight3_mod3_w15 b hp0 hp1 c hc]
      rw [hU_on 1 (Or.inl rfl), hU_on 2 (Or.inr rfl)]
      have hk12 : k.val % 3 = 1 ∨ k.val % 3 = 2 := by have := (Finset.mem_filter.mp hk).2; omega
      have hD_eq : ((2 * 3 ^ (b + 1) : ℕ) : ℝ) = 6 * ((3 ^ b : ℕ) : ℝ) := by
        rw [pow_succ' 3 b]; push_cast; ring
      have h3bne : ((3 ^ b : ℕ) : ℝ) ≠ 0 := by positivity
      have h1pq2 : 1 + (1 - p) ^ 2 ≠ 0 := by positivity
      rw [hD_eq]
      generalize (1 - p) ^ 2 = q2 at h1pq2 ⊢
      rcases hk12 with hkm | hkm <;> by_cases hv : v_min % 2 = 0 <;>
        simp [hkm, hv] <;> field_simp [h3bne, h1pq2] <;> ring
    have hkurt_conc : ∀ (s : ℕ), 1 ≤ s → ∀ r ∈ HR,
        (((2 * 3 ^ (b + 1) : ℕ) : ℝ) ^ (s - 1)) * (∑ k ∈ PK, ‖shellTransferMat3 b v_min p k r‖ ^ (2 * s)) /
          (∑ k ∈ PK, ‖shellTransferMat3 b v_min p k r‖ ^ 2) ^ s = spikeKurtosisPow 3 s p := by
      intro s hs r hr
      let r' : R := ⟨r, (Finset.mem_filter.mp hr).2⟩
      have h1 := habs.2.2.2.1 s hs r'
      dsimp only at h1
      simp_rw [hT_match] at h1
      rw [hcardK] at h1
      have hsub1 : ∑ k : K, ‖shellTransferMat3 b v_min p k.1 r‖ ^ (2 * s) =
          ∑ k ∈ PK, ‖shellTransferMat3 b v_min p k r‖ ^ (2 * s) :=
        hsum_PK (fun k => ‖shellTransferMat3 b v_min p k r‖ ^ (2 * s))
      have hsub2 : ∑ k : K, ‖shellTransferMat3 b v_min p k.1 r‖ ^ 2 =
          ∑ k ∈ PK, ‖shellTransferMat3 b v_min p k r‖ ^ 2 :=
        hsum_PK (fun k => ‖shellTransferMat3 b v_min p k r‖ ^ 2)
      rw [← hsub1, ← hsub2]; exact h1
    have hLinf_conc : ∀ r ∈ HR,
        (∀ k ∈ PK, ((2 * 3 ^ (b + 1) : ℕ) : ℝ) * ‖shellPolarIso3 b v_min p k r‖ ^ 2 ≤ spikeLinfSq 3 p) ∧
        ∃ k ∈ PK, ((2 * 3 ^ (b + 1) : ℕ) : ℝ) * ‖shellPolarIso3 b v_min p k r‖ ^ 2 = spikeLinfSq 3 p := by
      intro r hr
      let r' : R := ⟨r, (Finset.mem_filter.mp hr).2⟩
      have h1 := habs.2.2.2.2 r'
      refine ⟨fun k hk => ?_, ?_⟩
      · let k' : K := ⟨k, (Finset.mem_filter.mp hk).2⟩
        have hle := h1.1 k'
        dsimp only at hle
        rwa [hU_match k' r', hcardK] at hle
      · obtain ⟨k', hk'⟩ := h1.2
        dsimp only at hk'
        rw [hU_match k' r', hcardK] at hk'
        exact ⟨k'.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k'.2⟩, hk'⟩
    exact ⟨hcol_match, hU_iso_conc, hU_row_conc, hT_row_conc, hU_entry_conc, hkurt_conc, hLinf_conc⟩
  refine ⟨fun b k r hk hr => jacobiHadamardKernel_half_shift_w15 b k r hk hr,
    fun b p hp0 hp1 => primMeanWeight3_closed_and_lt_w15 b hp0 hp1, ?_, ?_, ?_⟩
  · -- §3.3: Polar isometry, equi-diagonal, row energy, & sharp L^2 → L^∞ dispersion!
    intro b v_min p hp0 hp1 PK HR
    have hs := hsingle b v_min p hp0 hp1
    refine ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, fun k hk => ⟨fun v => ?_, ?_⟩⟩
    · have hcs := complex_cauchy_schwarz_w15 HR (fun r => shellTransferMat3 b v_min p k r) v
      rwa [hs.2.2.2.1 k hk] at hcs
    · intro vstar
      have hsum_v : ∑ r ∈ HR, shellTransferMat3 b v_min p k r * vstar r =
          ((∑ r ∈ HR, ‖shellTransferMat3 b v_min p k r‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        dsimp only [vstar]; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hnorm_v : ∑ r ∈ HR, ‖vstar r‖ ^ 2 = ∑ r ∈ HR, ‖shellTransferMat3 b v_min p k r‖ ^ 2 :=
        Finset.sum_congr rfl fun r _ => by dsimp only [vstar]; rw [Complex.norm_conj]
      rw [hsum_v, hnorm_v, Complex.norm_real,
        Real.norm_of_nonneg (Finset.sum_nonneg fun r _ => sq_nonneg _), hs.2.2.2.1 k hk, sq]
  · -- §3.4: 1-Line Exact 2-Step Frobenius Energy-Decoupling!
    intro b v_min p hp0 hp1 PK2 HR1
    let PK1 := (Finset.univ : Finset (ZMod (3 ^ (b + 2)))).filter (fun k => k.val % 3 ≠ 0)
    let HR2 := (Finset.univ : Finset (ZMod (2 * 3 ^ (b + 2)))).filter
      (fun r => r.val < 3 ^ (b + 2) ∧ r.val % 3 ≠ 0)
    have hs0 := hsingle b v_min p hp0 hp1
    have hs1 := hsingle (b + 1) v_min p hp0 hp1
    -- For each fixed r1 ∈ HR1, ∑_{k2 ∈ PK2} ‖(T_{b+1} T_b)(k2, r1)‖^2 = ∑_{k1 ∈ PK1} W_{b+1}(k1) * ‖T_b(k1, r1)‖^2!
    have hcol_frob : ∀ r1 ∈ HR1,
        ∑ k2 ∈ PK2, ‖twoStepShellTransfer3 b v_min p k2 r1‖ ^ 2 =
          ∑ k1 ∈ PK1, shellColWeight3 (b + 1) p ((k1.val : ℕ) : ZMod (2 * 3 ^ (b + 2))) *
            ‖shellTransferMat3 b v_min p k1 r1‖ ^ 2 := by
      intro r1 _
      have hC : ((∑ k2 ∈ PK2, ‖twoStepShellTransfer3 b v_min p k2 r1‖ ^ 2 : ℝ) : ℂ) =
          ((∑ k1 ∈ PK1, shellColWeight3 (b + 1) p ((k1.val : ℕ) : ZMod (2 * 3 ^ (b + 2))) *
            ‖shellTransferMat3 b v_min p k1 r1‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum, Complex.ofReal_sum]
        have hexp : ∀ k2 ∈ PK2, ((‖twoStepShellTransfer3 b v_min p k2 r1‖ ^ 2 : ℝ) : ℂ) =
            ∑ k1 ∈ PK1, ∑ k1' ∈ PK1,
              (starRingEnd ℂ (shellTransferMat3 b v_min p k1 r1) * shellTransferMat3 b v_min p k1' r1) *
              (starRingEnd ℂ (shellTransferMat3 (b + 1) v_min p k2 ((k1.val : ℕ) : ZMod (2 * 3 ^ (b + 2)))) *
                shellTransferMat3 (b + 1) v_min p k2 ((k1'.val : ℕ) : ZMod (2 * 3 ^ (b + 2)))) := fun k2 _ => by
          rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, mul_comm]
          unfold twoStepShellTransfer3
          rw [map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k1 _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k1' _ => ?_
          rw [map_mul]; ring
        rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
        refine Finset.sum_congr rfl fun k1 hk1 => ?_
        rw [Finset.sum_comm]
        have hk1_HR2 : ((k1.val : ℕ) : ZMod (2 * 3 ^ (b + 2))) ∈ HR2 := by
          have hv : ((k1.val : ℕ) : ZMod (2 * 3 ^ (b + 2))).val = k1.val := by
            rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by have := k1.val_lt; omega)]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hv]; exact ⟨k1.val_lt, (Finset.mem_filter.mp hk1).2⟩⟩
        have hinner : ∀ k1' ∈ PK1,
            ∑ k2 ∈ PK2,
              (starRingEnd ℂ (shellTransferMat3 b v_min p k1 r1) * shellTransferMat3 b v_min p k1' r1) *
              (starRingEnd ℂ (shellTransferMat3 (b + 1) v_min p k2 ((k1.val : ℕ) : ZMod (2 * 3 ^ (b + 2)))) *
                shellTransferMat3 (b + 1) v_min p k2 ((k1'.val : ℕ) : ZMod (2 * 3 ^ (b + 2)))) =
            if k1' = k1 then
              ((shellColWeight3 (b + 1) p ((k1.val : ℕ) : ZMod (2 * 3 ^ (b + 2))) *
                ‖shellTransferMat3 b v_min p k1 r1‖ ^ 2 : ℝ) : ℂ)
            else 0 := by
          intro k1' hk1'
          rw [← Finset.mul_sum]
          have hk1'_HR2 : ((k1'.val : ℕ) : ZMod (2 * 3 ^ (b + 2))) ∈ HR2 := by
            have hv : ((k1'.val : ℕ) : ZMod (2 * 3 ^ (b + 2))).val = k1'.val := by
              rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by have := k1'.val_lt; omega)]
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hv]; exact ⟨k1'.val_lt, (Finset.mem_filter.mp hk1').2⟩⟩
          rw [hs1.1 _ hk1_HR2 _ hk1'_HR2]
          have hiff : ((k1.val : ℕ) : ZMod (2 * 3 ^ (b + 2))) = ((k1'.val : ℕ) : ZMod (2 * 3 ^ (b + 2))) ↔ k1' = k1 := by
            constructor
            · intro h
              have hv := congrArg ZMod.val h
              rw [ZMod.val_natCast, ZMod.val_natCast,
                Nat.mod_eq_of_lt (by have := k1.val_lt; omega),
                Nat.mod_eq_of_lt (by have := k1'.val_lt; omega)] at hv
              exact (ZMod.val_injective _ hv).symm
            · intro h; rw [h]
          by_cases heq : k1' = k1
          · subst heq
            simp only [↓reduceIte]
            rw [mul_comm (starRingEnd ℂ _), Complex.mul_conj, Complex.normSq_eq_norm_sq]
            push_cast; ring
          · have hne' : ((k1.val : ℕ) : ZMod (2 * 3 ^ (b + 2))) ≠ ((k1'.val : ℕ) : ZMod (2 * 3 ^ (b + 2))) :=
              fun h => heq (hiff.mp h)
            simp only [heq, hne', ↓reduceIte, mul_zero]
        rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq' PK1 k1]
        simp only [hk1, ↓reduceIte]
      exact Complex.ofReal_injective hC
    -- Sum over r1 ∈ HR1 and swap!
    have hfrob_eq : (1 / ((2 * 3 ^ b : ℕ) : ℝ)) *
          ∑ k2 ∈ PK2, ∑ r1 ∈ HR1, ‖twoStepShellTransfer3 b v_min p k2 r1‖ ^ 2 =
        primMeanWeight3 b p * primMeanWeight3 (b + 1) p := by
      rw [Finset.sum_comm, Finset.sum_congr rfl hcol_frob, Finset.sum_comm]
      have hrow_pull : ∑ k1 ∈ PK1, ∑ r1 ∈ HR1,
            shellColWeight3 (b + 1) p ((k1.val : ℕ) : ZMod (2 * 3 ^ (b + 2))) *
              ‖shellTransferMat3 b v_min p k1 r1‖ ^ 2 =
          ((1 / 3 : ℝ) * primMeanWeight3 b p) *
            ∑ k1 ∈ PK1, shellColWeight3 (b + 1) p ((k1.val : ℕ) : ZMod (2 * 3 ^ (b + 2))) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k1 hk1 => ?_
        rw [← Finset.mul_sum, hs0.2.2.2.1 k1 hk1]; ring
      rw [hrow_pull]
      -- Identify ∑_{k1 ∈ PK1} W_{b+1}(k1) = ∑_{r2 ∈ HR2} W_{b+1}(r2) = (2 * 3^(b+1)) * primMeanWeight3 (b+1) p!
      have hW_sum : ∑ k1 ∈ PK1, shellColWeight3 (b + 1) p ((k1.val : ℕ) : ZMod (2 * 3 ^ (b + 2))) =
          ((2 * 3 ^ (b + 1) : ℕ) : ℝ) * primMeanWeight3 (b + 1) p := by
        have hbij : ∑ k1 ∈ PK1, shellColWeight3 (b + 1) p ((k1.val : ℕ) : ZMod (2 * 3 ^ (b + 2))) =
            ∑ r2 ∈ HR2, shellColWeight3 (b + 1) p r2 := by
          refine Finset.sum_nbij (fun k1 : ZMod (3 ^ (b + 2)) => ((k1.val : ℕ) : ZMod (2 * 3 ^ (b + 2))))
            ?_ ?_ ?_ ?_
          · intro k1 hk1
            have hv : ((k1.val : ℕ) : ZMod (2 * 3 ^ (b + 2))).val = k1.val := by
              rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by have := k1.val_lt; omega)]
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hv]; exact ⟨k1.val_lt, (Finset.mem_filter.mp hk1).2⟩⟩
          · intro k1 _ k1' _ heq
            have hv := congrArg ZMod.val heq
            rw [ZMod.val_natCast, ZMod.val_natCast,
              Nat.mod_eq_of_lt (by have := k1.val_lt; omega),
              Nat.mod_eq_of_lt (by have := k1'.val_lt; omega)] at hv
            exact ZMod.val_injective _ hv
          · intro r2 hr2
            have h := (Finset.mem_filter.mp (Finset.mem_coe.mp hr2)).2
            let k1 : ZMod (3 ^ (b + 2)) := ((r2.val : ℕ) : ZMod (3 ^ (b + 2)))
            have hk1v : k1.val = r2.val := by dsimp only [k1]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt h.1]
            refine ⟨k1, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hk1v]; exact h.2⟩), ?_⟩
            dsimp only; rw [hk1v, ZMod.natCast_zmod_val]
          · intro _ _; rfl
        rw [hbij]
        unfold primMeanWeight3; dsimp only [HR2]
        have hne : ((2 * 3 ^ (b + 1) : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [hne]
      rw [hW_sum]
      have h3p : ((2 * 3 ^ (b + 1) : ℕ) : ℝ) = 3 * ((2 * 3 ^ b : ℕ) : ℝ) := by
        rw [pow_succ' 3 b]; push_cast; ring
      have hne : ((2 * 3 ^ b : ℕ) : ℝ) ≠ 0 := by positivity
      rw [h3p]; field_simp [hne]
    refine ⟨hfrob_eq, ?_⟩
    have hW0_lt := (primMeanWeight3_closed_and_lt_w15 b hp0 hp1).2
    have hW1_lt := (primMeanWeight3_closed_and_lt_w15 (b + 1) hp0 hp1).2
    have hW0_nn : 0 ≤ primMeanWeight3 b p := by
      unfold primMeanWeight3
      refine mul_nonneg (by positivity) (Finset.sum_nonneg fun r _ => ?_)
      unfold shellColWeight3; positivity
    have hlam_pos : 0 < 3 * p / (2 - p) := div_pos (by linarith) (by linarith)
    rw [sq]
    calc primMeanWeight3 b p * primMeanWeight3 (b + 1) p
        ≤ primMeanWeight3 b p * (3 * p / (2 - p)) := mul_le_mul_of_nonneg_left hW1_lt.le hW0_nn
      _ < (3 * p / (2 - p)) * (3 * p / (2 - p)) := mul_lt_mul_of_pos_right hW0_lt hlam_pos
  · -- §3.5: Concrete 3-adic 2-value geometric block-Hadamard, L^{2s} & L^∞ spike-crushing, & Barrier #19!
    intro b v_min p hp0 hp1
    have hs := hsingle b v_min p hp0 hp1
    exact ⟨hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2⟩

-- ============================================================================
-- §4. MASTER CAPSTONE
-- ============================================================================

/-- **PHASE 25 PILLAR 1 WAVE 15 MASTER CAPSTONE (`[KA1A]` + `[KB1A]` + `[JY1A]` + `[KC1A]` + `[KD1]` + `[KE1]`)**:
Combines all three unconditional Wall-1 breakthroughs:
1. Exact `2`-adic collision-free injectivity (`∀ odd m ≥ 3, v_min ≥ 1, L ≥ 1`), universal `L ≤ 3`
   zero-collision even at `v_min = 0`, universal `L = 4` `SHIFT` collision law (`m (m + 1) = 2^A - 2^B`,
   ALL Mersenne `m = 2^k - 1`, `m = 5`, `m = 21`, & `m = 9` at `L = 5`), AND rigorous strict subcritical
   `TRUE < 1 < SHIFT` separation at `p = 4999 / 10000 < 1 / 2` (and for ALL Mersenne `m = 2^k - 1`).
2. Universal `m`-adic geometric block-Hadamard, exact `L^2 → L^{2s}` / `L^∞` spike-crushing (`κ_4(3, 1/2) = 34/25`,
   `κ_6(3, 1/2) = 52/25`, `L^∞` squared `= 8/5`, `κ_4(5, 1/3) = 27268/16393`, `κ_4(7, 1/4) = 103851942/58020625`),
   Barrier #19 (`v_min`-invariance), & exact `2 coth(2)` critical asymptotic limit as `m → ∞`.
3. Concrete `3`-adic equi-diagonal polar isometry (`U^* U = I`, `diag(U U^*) = (1/3) I`, `diag(T T^*) = (1/3) W̄_p^{prim} I`),
   sharp `‖T_b‖_{2 → ∞} = √(W̄_p^{prim}(b) / 3)`, `1`-line exact `2`-step Frobenius energy-decoupling
   `(1 / d_b) ‖T_{b+1} T_b‖_F^2 = W̄_p^{prim}(b) W̄_p^{prim}(b + 1) < Λ(3, p)^2`, AND concrete `3`-adic `L^{2s}`
   spike-crushing + Barrier #19 across ALL `b : ℕ`, ALL `v_min : ℕ`, ALL `p ∈ (0, 1)`, ALL `s ≥ 1`! -/
theorem wall_one_two_adic_injectivity_equi_diagonal_polar_isometry_two_step_frobenius_and_block_hadamard_l4_crush_master :
    (∀ (m v_min L : ℕ), m % 2 = 1 → 1 ≤ v_min →
      ∀ (v w : Fin L → ℕ), (∀ i, v_min ≤ v i) → (∀ i, v_min ≤ w i) →
      syrTotalVal L v = syrTotalVal L w → syrAffineNum m L v = syrAffineNum m L w → v = w) ∧
    (∀ (m : ℕ), m % 2 = 1 →
      ∀ v w : Fin 3 → ℕ, syrTotalVal 3 v = syrTotalVal 3 w → syrAffineNum m 3 v = syrAffineNum m 3 w → v = w) ∧
    ((∀ V_max : ℕ, 1 ≤ V_max → syrBoxL2Moment 3 1 4 V_max (4999 / 10000) < 1) ∧
     (∀ V_max : ℕ, 6 ≤ V_max → 1 < syrBoxL2Moment 3 0 4 V_max (4999 / 10000))) ∧
    (spikeKurtosis4 3 (1 / 2) = 34 / 25 ∧
     spikeKurtosisPow 3 3 (1 / 2) = 52 / 25 ∧
     spikeLinfSq 3 (1 / 2) = 8 / 5 ∧
     Tendsto (fun m : ℕ => spikeKurtosis4 m (2 / ((m : ℝ) + 1))) atTop
       (𝓝 (2 * (Real.exp 2 + Real.exp (-2)) / (Real.exp 2 - Real.exp (-2))))) ∧
    (∀ (b v_min : ℕ) (p : ℝ), 0 < p → p < 1 →
      let PK := (Finset.univ : Finset (ZMod (3 ^ (b + 2)))).filter (fun k => k.val % 3 ≠ 0)
      let PK2 := (Finset.univ : Finset (ZMod (3 ^ (b + 3)))).filter (fun k => k.val % 3 ≠ 0)
      let HR := (Finset.univ : Finset (ZMod (2 * 3 ^ (b + 1)))).filter
        (fun r => r.val < 3 ^ (b + 1) ∧ r.val % 3 ≠ 0)
      (∀ k ∈ PK, ∑ r ∈ HR, ‖shellPolarIso3 b v_min p k r‖ ^ 2 = 1 / 3) ∧
      (∀ k ∈ PK, ∑ r ∈ HR, ‖shellTransferMat3 b v_min p k r‖ ^ 2 = (1 / 3 : ℝ) * primMeanWeight3 b p) ∧
      ((1 / ((2 * 3 ^ b : ℕ) : ℝ)) *
          ∑ k2 ∈ PK2, ∑ r1 ∈ HR, ‖twoStepShellTransfer3 b v_min p k2 r1‖ ^ 2 =
        primMeanWeight3 b p * primMeanWeight3 (b + 1) p) ∧
      (primMeanWeight3 b p * primMeanWeight3 (b + 1) p < (3 * p / (2 - p)) ^ 2) ∧
      (∀ (s : ℕ), 1 ≤ s → ∀ r ∈ HR,
        (((2 * 3 ^ (b + 1) : ℕ) : ℝ) ^ (s - 1)) * (∑ k ∈ PK, ‖shellTransferMat3 b v_min p k r‖ ^ (2 * s)) /
          (∑ k ∈ PK, ‖shellTransferMat3 b v_min p k r‖ ^ 2) ^ s = spikeKurtosisPow 3 s p)) := by
  have h1 := exact_two_adic_collision_free_injectivity_and_shift_subcritical_separation
  have h2 := universal_madic_geometric_block_hadamard_and_l2s_spike_crushing
  have h3 := concrete_three_adic_equi_diagonal_polar_isometry_two_step_frobenius_and_l2s_spike_crushing
  refine ⟨h1.1, fun m hm => (h1.2.2.1 m hm).2.2, ⟨h1.2.2.2.2.1.2.1, h1.2.2.2.2.1.2.2⟩,
    ⟨h2.2.2.2.1, h2.2.2.2.2.1, h2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2.2⟩, ?_⟩
  intro b v_min p hp0 hp1
  have hc := h3.2.2.1 b v_min p hp0 hp1
  have hf := h3.2.2.2.1 b v_min p hp0 hp1
  have hk := h3.2.2.2.2 b v_min p hp0 hp1
  exact ⟨hc.2.2.1, hc.2.2.2.1, hf.1, hf.2, hk.2.1⟩

end WallOneTwoAdicInjectivityEquiDiagonalPolarIsometryTwoStepFrobeniusAndGeometricBlockHadamardL4Crush

end
