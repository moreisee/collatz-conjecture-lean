module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Collatz.TaoFourier
public import Collatz.WallOneThreeAdicStationaryPhaseClosedFormTwoStepSemigroupCubicAiryGaussAndUniversalPhaseDiagram

@[expose] public section

/-!
# Phase 25 Pillar 1 Wave 16 — General-Base `(m, g)` `SHIFT` Dichotomy & `g = 2` Uniqueness (`[KH1A]`), Exact Physical-to-Fourier Poisson–Parseval Covariance Bridge (`[KG1]` + `[KH1B]`), Exact Mod-`3` Martingale Cancellation & Telescoping on Tao's `syrMeasure` (`[KI1]` + `[KJ1B]`), Universal `3`-Line All-`(m, g, p, v_min, N)` Shell-`L^2` Conservation Law & All-`v_min` Affine `R_N` Law (`[KJ1A]` + `[KJ1B]`), & Universal `m`-Adic Fermat-Quotient Hessian `k`-Independence + `v_min ↦ v_min + 2` Unitary Gauge (`[JW1A]` + `[KF1]`)

Pure deep Wall-1 `3`-adic / `m`-adic harmonic analysis, Syracuse density conservation,
martingale telescoping, and stationary-phase theory (ZERO prime tables, ZERO `4ℤ` witness
ladders, 100% standalone on `HEAD`):

1. **§1 (`[KH1A]`) General-Base `(m, g)` `g`-Adic Injectivity, Universal `L ≤ 3` Zero-Collision Law, & Exact `g = 2` Uniqueness of Mersenne `L = 4` `SHIFT` Collisions**:
   - Proves `syr_general_base_injective` for ALL `m, g, v_min, L` with `2 ≤ g`, `Nat.Coprime m g`, `1 ≤ v_min`.
   - Proves universal `L = 1, 2, 3` zero-collision EVEN at `v_min = 0` (`SHIFT`) for ALL `g ≥ 2` and `Nat.Coprime m g`.
   - Proves exact `L = 4` `SHIFT` collision equivalence: `W_{m,g}(![0,0,A,0]) = W_{m,g}(![1,0,B-1,A-B]) ↔ (g - 1) m (m + 1) = g^A - g^B`.
   - Proves **Exact `g = 2` Uniqueness of Mersenne `L = 4` `SHIFT` Collisions**: for ALL `g ≥ 2`, `a ≥ 1`, `m = g^a - 1`, and `1 ≤ B < A`, `(g - 1) m (m + 1) = g^A - g^B → g = 2 ∧ B = a ∧ A = 2 a`.
   - Certifies the controlled `(m, g)` dichotomy: `(3, 2), (5, 2), (7, 2)` collide vs `(3, 5), (5, 3), (7, 3), (7, 4)` are collision-free for ALL `1 ≤ B < A`.
2. **§2 (`[KG1]` + `[KH1B]`) Exact Physical-to-Fourier Poisson–Parseval Shell-Ratio & Lag-`d` Autocorrelation Bridge**:
   - Proves `poissonShellWeight N p r = tFourParsevalKernel p (2π r / 3^N)`, critical `p = 1/2` bounds `[3/5, 5/3]` and amplification cone `W_{1/2} > 1 ↔ cos θ > 1/4`.
   - Proves the exact infinite pointwise Poisson Fourier series (`HasSum`), finite-ring Wiener–Khinchin lag-`d` autocorrelation (`|C_d(f)| ≤ 1`), AND the **Exact `1`-Line Physical-to-Fourier Poisson–Parseval Bridge** (`HasSum` AND `0`-error finite wrapped sum):
     `∑_{3 ∤ r} W_p(r) p_N(r) = Λ · (1 + 2 ∑'_{d ≥ 1} q^{2 d} C_d(f))`,
     plus the exact lag-`1` dominance tail bound `|∑ W_p p_N - Λ (1 + 2 q^2 C_1)| ≤ Λ · (2 q^4 / (1 - q^2))` and exact `tFourIter` cycle-shift identification `T_4(tFourIter N u 0) = tFourIter N (u + 1) 0`!
3. **§3 (`[KI1]` + `[KJ1B]`) Exact `0.00` Mod-`3` Martingale Cancellation, Telescoping of `C_1(N)`, Universal Lag-`d` Zero-Class Law, & Concrete Instantiation on Tao's Actual `syrMeasure`**:
   - Proves for ALL `N ≥ 2` and ANY `(hN, hPrev)` obeying zero-on-`3 ∣ y` + `1`-step martingale:
     * Exact pointwise vanishing `δ(y) δ(4 y + 1) = 0` on ALL `y ≡ 0, 2 (mod 3)`,
     * Exact telescoping `(1/3^N) ∑_y δ(y) δ(4 y + 1) = (1/3) (E_{y ≡ 1}[hN(y) hN(4y+1)] - E_{x ≡ 1}[hPrev(x) hPrev(4x+1)])`,
     * Universal lag-`d` mod-`3` zero-class law: `(tFourIter N d y).val % 3 = (y.val + d) % 3`, so `y ≡ 0` or `(y + d) ≡ 0 (mod 3)` kills `δ(y) δ(T_4^d y) = 0` identically!
   - Instantiates ALL three unconditionally on **Tao's actual `3`-adic Syracuse density `taoFullDens N y = 3^N · syrMeasure N y` (`∀ N ≥ 2`)**!
4. **§4 (`[KJ1A]` + `[KJ1B]`) Universal `3`-Line All-`(m, g, p, v_min, N)` Exact Shell-`L^2` Conservation Law (ZERO Fourier!) & Universal All-`v_min` `1`-Step Affine `R_N` Correlation Identity**:
   - Proves the `3`-line bijection-cancellation law `E[h_N^2] = Λ_m E[h_{N-1}^2] + 2 Λ_m q^L E[h_{N-1}(y) G_{N-1}(T y)]` (abstract AND concrete on `ZMod (m * M)` for ALL `(m, g, L, p, v_min)`!), reducing critical `p = 2 / (m + 1)` shell energy to `shellL2 = 2 ((m - 1)/(m + 1))^L E[h(y) G(T y)]` with ZERO Fourier analysis!
   - Proves the universal ALL-`v_min` `1`-step affine `R_N` identity for `m = 3, g = 2`: `R_N = 9 p^2 q E_{w ≡ 1}[G((w-1)/3) G((a w + b - 1)/3)]` with `(a, b) = (8, 2 · 4^k)` for `v_min = 2 k` (`SHIFT: (8, 2)`, `V ≥ 2: (8, 8)`) and `(a, b) = (2, 2 · 4^k)` for `v_min = 2 k + 1` (`TRUE: (2, 2)`, fixed point `z_* = -1`!)!
5. **§5 (`[JW1A]` + `[KF1]`) Universal `m`-Adic Fermat-Quotient LTE & `k`-Independent Stationary-Phase Hessian Law + Exact `v_min ↦ v_min + 2` Unitary Gauge Law**:
   - Proves exact `m`-adic lifting-the-exponent `g ^ ((m - 1) m^n) ≡ 1 + m^(n+1) q_m(g) (mod m^(n+2))` and exact `k`-independence of the stationary-phase Hessian Legendre symbol `legendreSym m (-2 q_m(g) k^2 r⁻¹) = legendreSym m (-2 q_m(g) r)` for ALL odd primes `m ≥ 3` and non-Wieferich `g`, plus exact Fermat-quotient certificates for `m ∈ {3, 5, 7, 11, 13, 17, 19}`.
   - Proves the exact right-diagonal unitary gauge `shellTransfer3W16 b (v_min + 2) p k r = charTwoThreePow b (-r)^2 * shellTransfer3W16 b v_min p k r` directly on `HEAD`'s `jacobiHadamardKernel`!
-/

namespace WallOneGeneralBaseShiftDichotomyPoissonParsevalBridgeModThreeMartingaleTelescopingAndExactShellConservation

open scoped BigOperators
open Filter Topology
open WallOneTFourParsevalEquivalenceUniversalMersenneShiftBlowupAndJacobian
open WallOneThreeAdicStationaryPhaseClosedFormTwoStepSemigroupCubicAiryGaussAndUniversalPhaseDiagram

-- ============================================================================
-- §1. `[KH1A]` GENERAL-BASE `(m, g)` `g`-ADIC INJECTIVITY, UNIVERSAL `L ≤ 3`
--     ZERO-COLLISION LAW, & EXACT `g = 2` UNIQUENESS OF MERSENNE `L = 4`
-- ============================================================================

/-- Total valuation `S(v) = ∑_{i < L} v_i` of a length-`L` valuation tuple. -/
def syrTotalValG (L : ℕ) (v : Fin L → ℕ) : ℕ :=
  ∑ i : Fin L, v i

/-- Partial valuation prefix sum `s_j(v) = ∑_{i < j} v_i` of a length-`L` valuation tuple. -/
def syrPartialValG (L : ℕ) (v : Fin L → ℕ) (j : Fin L) : ℕ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin L => i < j), v i

/-- General-base `(m, g)` Syracuse affine numerator `W_{m, g}(v) = ∑_{j < L} m^{L - 1 - j} g^{s_j(v)}`. -/
def syrAffineNumG (m g L : ℕ) (v : Fin L → ℕ) : ℕ :=
  ∑ j : Fin L, m ^ (L - 1 - j.val) * g ^ (syrPartialValG L v j)

private theorem syrPartialValG_zero_w16 {L : ℕ} (hL : 0 < L) (v : Fin L → ℕ) :
    syrPartialValG L v ⟨0, hL⟩ = 0 := by
  unfold syrPartialValG
  have h : Finset.univ.filter (fun i : Fin L => i < ⟨0, hL⟩) = ∅ := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    exact not_lt.mpr (Nat.zero_le i.val)
  rw [h, Finset.sum_empty]

private theorem syrPartialValG_step_w16 {L : ℕ} (v : Fin L → ℕ) {j : ℕ} (hj : j + 1 < L) :
    syrPartialValG L v ⟨j + 1, hj⟩ =
      syrPartialValG L v ⟨j, Nat.lt_of_succ_lt hj⟩ + v ⟨j, Nat.lt_of_succ_lt hj⟩ := by
  unfold syrPartialValG
  have hset : Finset.univ.filter (fun i : Fin L => i < ⟨j + 1, hj⟩) =
      insert ⟨j, Nat.lt_of_succ_lt hj⟩
        (Finset.univ.filter (fun i : Fin L => i < ⟨j, Nat.lt_of_succ_lt hj⟩)) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.lt_def, Fin.ext_iff]
    omega
  have hnot : (⟨j, Nat.lt_of_succ_lt hj⟩ : Fin L) ∉
      Finset.univ.filter (fun i : Fin L => i < ⟨j, Nat.lt_of_succ_lt hj⟩) := by
    simp [Fin.lt_def]
  rw [hset, Finset.sum_insert hnot, add_comm]

private theorem syrPartialValG_mono_w16 {L : ℕ} (v : Fin L → ℕ) {i j : Fin L} (hij : i ≤ j) :
    syrPartialValG L v i ≤ syrPartialValG L v j := by
  unfold syrPartialValG
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.zero_le _)
  intro x hx
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  exact lt_of_lt_of_le hx hij

private theorem syrPartialValG_add_le_w16 {L : ℕ} (v : Fin L → ℕ) {i j : Fin L} (hij : i < j) :
    syrPartialValG L v i + v i ≤ syrPartialValG L v j := by
  have h1 : i.val + 1 < L := lt_of_le_of_lt (Nat.succ_le_of_lt hij) j.isLt
  calc syrPartialValG L v i + v i
      = syrPartialValG L v ⟨i.val + 1, h1⟩ := (syrPartialValG_step_w16 v h1).symm
    _ ≤ syrPartialValG L v j := syrPartialValG_mono_w16 v (Fin.mk_le_mk.mpr (Nat.succ_le_of_lt hij))

private theorem syrTotalValG_eq_last_w16 {L : ℕ} (hL : 0 < L) (v : Fin L → ℕ) :
    syrTotalValG L v = syrPartialValG L v ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩ +
      v ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩ := by
  unfold syrTotalValG syrPartialValG
  have hset : (Finset.univ : Finset (Fin L)) =
      insert ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩
        (Finset.univ.filter (fun i : Fin L => i < ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩)) := by
    ext i; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, Fin.ext_iff,
      Fin.lt_def, true_iff]
    have := i.isLt; omega
  have hnot : (⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩ : Fin L) ∉
      Finset.univ.filter (fun i : Fin L => i < ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩) := by
    simp [Fin.lt_def]
  conv_lhs => rw [hset, Finset.sum_insert hnot, add_comm]

private theorem pow_mul_coprime_eq_w16 {g a b x y : ℕ} (hg : 2 ≤ g)
    (hx : Nat.Coprime x g) (hy : Nat.Coprime y g) (h : g ^ a * x = g ^ b * y) : a = b := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hsub : b = a + (b - a) := by omega
    rw [hsub, pow_add, mul_assoc] at h
    have hgpos : 0 < g ^ a := Nat.pow_pos (by omega)
    have hx_eq : x = g ^ (b - a) * y := Nat.eq_of_mul_eq_mul_left hgpos h
    have hgdvd : g ∣ x := by
      have h1 : b - a = (b - a - 1) + 1 := by omega
      rw [hx_eq, h1, pow_succ', mul_assoc]; exact dvd_mul_right g _
    have hgcd : g ∣ Nat.gcd x g := Nat.dvd_gcd hgdvd (dvd_refl g)
    rw [hx.gcd_eq_one] at hgcd
    have := Nat.le_of_dvd (by decide) hgcd; omega
  · have hsub : a = b + (a - b) := by omega
    rw [hsub, pow_add, mul_assoc] at h
    have hgpos : 0 < g ^ b := Nat.pow_pos (by omega)
    have hy_eq : y = g ^ (a - b) * x := (Nat.eq_of_mul_eq_mul_left hgpos h).symm
    have hgdvd : g ∣ y := by
      have h1 : a - b = (a - b - 1) + 1 := by omega
      rw [hy_eq, h1, pow_succ', mul_assoc]; exact dvd_mul_right g _
    have hgcd : g ∣ Nat.gcd y g := Nat.dvd_gcd hgdvd (dvd_refl g)
    rw [hy.gcd_eq_one] at hgcd
    have := Nat.le_of_dvd (by decide) hgcd; omega

private theorem coprime_pow_sub_one_w16 {g k : ℕ} (hg : 2 ≤ g) (hk : 1 ≤ k) :
    Nat.Coprime (g ^ k - 1) g := by
  have h1 : 1 ≤ g ^ k := Nat.one_le_pow k g (by omega)
  have hgdvd : g ∣ g ^ k := by
    have : k = (k - 1) + 1 := by omega
    rw [this, pow_succ']; exact dvd_mul_right g _
  rw [Nat.coprime_iff_gcd_eq_one]
  set d := Nat.gcd (g ^ k - 1) g
  have hd1 : d ∣ g ^ k - 1 := Nat.gcd_dvd_left _ _
  have hd2 : d ∣ g := Nat.gcd_dvd_right _ _
  have hd3 : d ∣ g ^ k := dvd_trans hd2 hgdvd
  have hd_one : d ∣ 1 := by
    have heq : (g ^ k - 1) + 1 = g ^ k := Nat.sub_add_cancel h1
    exact (Nat.dvd_add_right hd1).mp (by rwa [heq])
  exact Nat.eq_one_of_dvd_one hd_one

private theorem syr_general_base_injective_w16 {m g v_min L : ℕ} (hg : 2 ≤ g)
    (hmg : Nat.Coprime m g) (hv : 1 ≤ v_min) {v w : Fin L → ℕ}
    (hv_ge : ∀ i, v_min ≤ v i) (hw_ge : ∀ i, v_min ≤ w i)
    (hS : syrTotalValG L v = syrTotalValG L w)
    (hW : syrAffineNumG m g L v = syrAffineNumG m g L w) : v = w := by
  -- Clean strong induction on k!
  have hstrong : ∀ k : ℕ, (hk : k < L) → syrPartialValG L v ⟨k, hk⟩ = syrPartialValG L w ⟨k, hk⟩ := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      cases k with
      | zero => rw [syrPartialValG_zero_w16 hk, syrPartialValG_zero_w16 hk]
      | succ j =>
        let jj : Fin L := ⟨j + 1, hk⟩
        have hlt_eq : ∀ i : Fin L, i < jj → syrPartialValG L v i = syrPartialValG L w i := fun i hi =>
          ih i.val hi i.isLt
        -- Split W_{m,g}(v) = W_{m,g}(w) into i < jj (equal) and jj ≤ i!
        have hsplit : ∀ f : Fin L → ℕ, syrAffineNumG m g L f =
            (∑ i ∈ Finset.univ.filter (fun i : Fin L => i < jj), m ^ (L - 1 - i.val) * g ^ syrPartialValG L f i) +
            (∑ i ∈ Finset.univ.filter (fun i : Fin L => ¬(i < jj)), m ^ (L - 1 - i.val) * g ^ syrPartialValG L f i) := by
          intro f; unfold syrAffineNumG
          exact (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin L => i < jj) _).symm
        have hhead : ∑ i ∈ Finset.univ.filter (fun i : Fin L => i < jj),
              m ^ (L - 1 - i.val) * g ^ syrPartialValG L v i =
            ∑ i ∈ Finset.univ.filter (fun i : Fin L => i < jj),
              m ^ (L - 1 - i.val) * g ^ syrPartialValG L w i :=
          Finset.sum_congr rfl fun i hi => by rw [hlt_eq i (Finset.mem_filter.mp hi).2]
        rw [hsplit v, hsplit w, hhead] at hW
        have htail := Nat.add_left_cancel hW
        -- Factor out g^{s_jj(f)} from the tail sum!
        have hfact : ∀ (f : Fin L → ℕ), (∀ i, v_min ≤ f i) →
            ∃ u : ℕ, Nat.Coprime u g ∧
              ∑ i ∈ Finset.univ.filter (fun i : Fin L => ¬(i < jj)),
                m ^ (L - 1 - i.val) * g ^ syrPartialValG L f i =
              g ^ syrPartialValG L f jj * u := by
          intro f hf_ge
          let T := Finset.univ.filter (fun i : Fin L => ¬(i < jj))
          have hjj_mem : jj ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_irrefl _⟩
          let T' := T.erase jj
          have hsum_split : ∑ i ∈ T, m ^ (L - 1 - i.val) * g ^ syrPartialValG L f i =
              m ^ (L - 1 - jj.val) * g ^ syrPartialValG L f jj +
              ∑ i ∈ T', m ^ (L - 1 - i.val) * g ^ syrPartialValG L f i := by
            rw [← Finset.add_sum_erase T _ hjj_mem]
          have hrest : ∃ q : ℕ, ∑ i ∈ T', m ^ (L - 1 - i.val) * g ^ syrPartialValG L f i =
              g ^ syrPartialValG L f jj * (g * q) := by
            refine ⟨∑ i ∈ T', m ^ (L - 1 - i.val) * g ^ (syrPartialValG L f i - syrPartialValG L f jj - 1), ?_⟩
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i hi => ?_
            have hmem := Finset.mem_erase.mp hi
            have hge : jj ≤ i := not_lt.mp (Finset.mem_filter.mp hmem.2).2
            have hgt : jj < i := lt_of_le_of_ne hge (Ne.symm hmem.1)
            have hadd := syrPartialValG_add_le_w16 f hgt
            have hstep : syrPartialValG L f jj + 1 ≤ syrPartialValG L f i := by
              have := hf_ge jj; omega
            have hpow : g ^ syrPartialValG L f jj * (g * g ^ (syrPartialValG L f i - syrPartialValG L f jj - 1)) =
                g ^ syrPartialValG L f i := by
              rw [← pow_succ' g, ← pow_add]; congr 1; omega
            calc m ^ (L - 1 - i.val) * g ^ syrPartialValG L f i
                = m ^ (L - 1 - i.val) * (g ^ syrPartialValG L f jj *
                    (g * g ^ (syrPartialValG L f i - syrPartialValG L f jj - 1))) := by rw [hpow]
              _ = g ^ syrPartialValG L f jj * (g * (m ^ (L - 1 - i.val) *
                    g ^ (syrPartialValG L f i - syrPartialValG L f jj - 1))) := by ring
          obtain ⟨q, hq⟩ := hrest
          refine ⟨m ^ (L - 1 - jj.val) + g * q, ?_, ?_⟩
          · have hmpow : Nat.Coprime (m ^ (L - 1 - jj.val)) g := hmg.pow_left _
            rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, add_comm (m ^ (L - 1 - jj.val)),
              Nat.gcd_mul_left_add_right, Nat.gcd_comm, ← Nat.coprime_iff_gcd_eq_one]
            exact hmpow
          · rw [hsum_split, hq]; ring
        obtain ⟨uv, huv, heqv⟩ := hfact v hv_ge
        obtain ⟨uw, huw, heqw⟩ := hfact w hw_ge
        rw [heqv, heqw] at htail
        exact pow_mul_coprime_eq_w16 hg huv huw htail
  -- Recover every coordinate v i = w i from equal prefix sums and equal total sum!
  funext i
  by_cases hlast : i.val + 1 < L
  · have h1 := hstrong i.val i.isLt
    have h2 := hstrong (i.val + 1) hlast
    rw [syrPartialValG_step_w16 v hlast, syrPartialValG_step_w16 w hlast] at h2
    have hi_eq : (⟨i.val, i.isLt⟩ : Fin L) = i := rfl
    rw [hi_eq] at h1 h2
    omega
  · have hLpos : 0 < L := lt_of_le_of_lt (Nat.zero_le _) i.isLt
    have hi_last : i = ⟨L - 1, Nat.sub_lt hLpos Nat.one_pos⟩ :=
      Fin.ext (by dsimp only; have := i.isLt; omega)
    have h1 := hstrong (L - 1) (Nat.sub_lt hLpos Nat.one_pos)
    rw [syrTotalValG_eq_last_w16 hLpos v, syrTotalValG_eq_last_w16 hLpos w] at hS
    rw [h1] at hS
    rw [hi_last]; omega

private theorem syr_L3_zero_collision_gen_w16 {m g : ℕ} (hg : 2 ≤ g) (hmg : Nat.Coprime m g)
    (v w : Fin 3 → ℕ) (hS : syrTotalValG 3 v = syrTotalValG 3 w)
    (hW : syrAffineNumG m g 3 v = syrAffineNumG m g 3 w) : v = w := by
  have hW_exp : ∀ f : Fin 3 → ℕ, syrAffineNumG m g 3 f = m ^ 2 + m * g ^ f 0 + g ^ (f 0 + f 1) := fun f => by
    unfold syrAffineNumG syrPartialValG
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
    unfold syrTotalValG at hS; rwa [Fin.sum_univ_three, Fin.sum_univ_three] at hS
  have hm_pos : 1 ≤ m := by
    by_contra hm0; have : m = 0 := by omega
    rw [this, Nat.coprime_zero_left] at hmg; omega
  have hcore : ∀ (a b a' b' : ℕ), a ≤ b → a' ≤ b' → a < a' →
      m * g ^ a + g ^ b ≠ m * g ^ a' + g ^ b' := by
    intro a b a' b' _ ha'b' haa' heq
    have hglt : g ^ a < g ^ a' := Nat.pow_lt_pow_right hg haa'
    have hmlt : m * g ^ a < m * g ^ a' := Nat.mul_lt_mul_of_pos_left hglt hm_pos
    have hgblt : g ^ b' < g ^ b := by omega
    have hb'lt : b' < b := by
      by_contra hge
      have := Nat.pow_le_pow_right (by omega : 0 < g) (Nat.le_of_not_lt hge); omega
    have hsub : g ^ a * (m * (g ^ (a' - a) - 1)) = g ^ b' * (g ^ (b - b') - 1) := by
      have ha1 : g ^ a * g ^ (a' - a) = g ^ a' := by rw [← pow_add]; congr 1; omega
      have hb1 : g ^ b' * g ^ (b - b') = g ^ b := by rw [← pow_add]; congr 1; omega
      have ha2 : 1 ≤ g ^ (a' - a) := Nat.one_le_pow _ _ (by omega)
      have hb2 : 1 ≤ g ^ (b - b') := Nat.one_le_pow _ _ (by omega)
      zify [ha2, hb2]
      have hz : (m : ℤ) * (g : ℤ) ^ a + (g : ℤ) ^ b = (m : ℤ) * (g : ℤ) ^ a' + (g : ℤ) ^ b' := by
        exact_mod_cast heq
      have hza : (g : ℤ) ^ a * (g : ℤ) ^ (a' - a) = (g : ℤ) ^ a' := by exact_mod_cast ha1
      have hzb : (g : ℤ) ^ b' * (g : ℤ) ^ (b - b') = (g : ℤ) ^ b := by exact_mod_cast hb1
      nlinarith
    have hc1 : Nat.Coprime (m * (g ^ (a' - a) - 1)) g :=
      hmg.mul_left (coprime_pow_sub_one_w16 hg (by omega))
    have hc2 : Nat.Coprime (g ^ (b - b') - 1) g :=
      coprime_pow_sub_one_w16 hg (by omega)
    have hab' := pow_mul_coprime_eq_w16 hg hc1 hc2 hsub
    omega
  have hv0w0 : v 0 = w 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hcore (v 0) (v 0 + v 1) (w 0) (w 0 + w 1) (by omega) (by omega) hlt (by omega)
    · exact hcore (w 0) (w 0 + w 1) (v 0) (v 0 + v 1) (by omega) (by omega) hgt (by omega)
  have hv1w1 : v 1 = w 1 := by
    rw [hv0w0] at hW
    have hgeq : g ^ (w 0 + v 1) = g ^ (w 0 + w 1) := by omega
    have heq := Nat.pow_right_injective hg hgeq
    omega
  have hv2w2 : v 2 = w 2 := by omega
  funext i; fin_cases i
  · exact hv0w0
  · exact hv1w1
  · exact hv2w2

private theorem syrAffineNumG_four_eval_w16 (m g : ℕ) (v : Fin 4 → ℕ) :
    syrAffineNumG m g 4 v =
      m ^ 3 + m ^ 2 * g ^ v 0 + m * g ^ (v 0 + v 1) + g ^ (v 0 + v 1 + v 2) := by
  unfold syrAffineNumG syrPartialValG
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

/-- **UNIVERSAL GENERAL-BASE `(m, g)` `g`-ADIC INJECTIVITY, `L ≤ 3` ZERO-COLLISION LAW, & EXACT `g = 2` UNIQUENESS OF MERSENNE `L = 4` `SHIFT` COLLISIONS (`[KH1A]`)**:
1. **Universal `g`-Adic Injectivity (`∀ m g v_min L`, `2 ≤ g`, `Nat.Coprime m g`, `1 ≤ v_min`)**:
   `v ↦ (syrTotalValG L v, syrAffineNumG m g L v)` is globally injective on `{v | ∀ i, v_min ≤ v i}`.
2. **Universal `L ≤ 3` Zero-Collision EVEN at `v_min = 0` (`∀ m g`, `2 ≤ g`, `Nat.Coprime m g`)**:
   For `L = 1, 2, 3`, `v ↦ (S(v), W_{m,g}(v))` is globally injective with NO lower bound (`v_min = 0`).
3. **Exact `L = 4` `SHIFT` Collision Criterion (`∀ m g A B`, `2 ≤ g`, `1 ≤ B < A`)**:
   `![0, 0, A, 0]` and `![1, 0, B - 1, A - B]` are distinct, share `S = A`, and collide in `W_{m,g}`
   if and only if `(g - 1) * m * (m + 1) = g ^ A - g ^ B`.
4. **Exact `g = 2` Uniqueness of Mersenne `L = 4` `SHIFT` Collisions**:
   For ALL `g ≥ 2`, `a ≥ 1`, `m = g ^ a - 1`, and ALL `1 ≤ B < A`:
   `(g - 1) * m * (m + 1) = g ^ A - g ^ B → g = 2 ∧ B = a ∧ A = 2 * a`!
5. **Controlled `(m, g)` Dichotomy Certificates**:
   Colliding pairs `(3, 2)`, `(5, 2)`, `(7, 2)` satisfy the `L = 4` law, whereas ALL four controlled
   pairs `(3, 5)`, `(5, 3)`, `(7, 3)`, `(7, 4)` satisfy `∀ A B, 1 ≤ B → B < A → (g - 1) m (m + 1) ≠ g^A - g^B`! -/
theorem universal_general_base_injectivity_L3_zero_collision_and_mersenne_g2_uniqueness :
    (∀ (m g v_min L : ℕ), 2 ≤ g → Nat.Coprime m g → 1 ≤ v_min →
      ∀ (v w : Fin L → ℕ), (∀ i, v_min ≤ v i) → (∀ i, v_min ≤ w i) →
      syrTotalValG L v = syrTotalValG L w → syrAffineNumG m g L v = syrAffineNumG m g L w → v = w) ∧
    (∀ (m g : ℕ), 2 ≤ g → Nat.Coprime m g →
      (∀ v w : Fin 1 → ℕ, syrTotalValG 1 v = syrTotalValG 1 w → v = w) ∧
      (∀ v w : Fin 2 → ℕ, syrTotalValG 2 v = syrTotalValG 2 w → syrAffineNumG m g 2 v = syrAffineNumG m g 2 w → v = w) ∧
      (∀ v w : Fin 3 → ℕ, syrTotalValG 3 v = syrTotalValG 3 w → syrAffineNumG m g 3 v = syrAffineNumG m g 3 w → v = w)) ∧
    (∀ (m g A B : ℕ), 2 ≤ g → 1 ≤ B → B < A →
      let v : Fin 4 → ℕ := ![0, 0, A, 0]
      let w : Fin 4 → ℕ := ![1, 0, B - 1, A - B]
      v ≠ w ∧ syrTotalValG 4 v = A ∧ syrTotalValG 4 w = A ∧
        (syrAffineNumG m g 4 v = syrAffineNumG m g 4 w ↔ (g - 1) * m * (m + 1) = g ^ A - g ^ B)) ∧
    (∀ (g a A B : ℕ), 2 ≤ g → 1 ≤ a → 1 ≤ B → B < A →
      let m := g ^ a - 1
      (g - 1) * m * (m + 1) = g ^ A - g ^ B → g = 2 ∧ B = a ∧ A = 2 * a) ∧
    (((2 - 1) * 3 * (3 + 1) = 2 ^ 4 - 2 ^ 2 ∧
      (2 - 1) * 5 * (5 + 1) = 2 ^ 5 - 2 ^ 1 ∧
      (2 - 1) * 7 * (7 + 1) = 2 ^ 6 - 2 ^ 3) ∧
     (∀ A B : ℕ, 1 ≤ B → B < A → (5 - 1) * 3 * (3 + 1) ≠ 5 ^ A - 5 ^ B) ∧
     (∀ A B : ℕ, 1 ≤ B → B < A → (3 - 1) * 5 * (5 + 1) ≠ 3 ^ A - 3 ^ B) ∧
     (∀ A B : ℕ, 1 ≤ B → B < A → (3 - 1) * 7 * (7 + 1) ≠ 3 ^ A - 3 ^ B) ∧
     (∀ A B : ℕ, 1 ≤ B → B < A → (4 - 1) * 7 * (7 + 1) ≠ 4 ^ A - 4 ^ B)) := by
  refine ⟨fun _ _ _ _ hg hmg hv _ _ h1 h2 hS hW => syr_general_base_injective_w16 hg hmg hv h1 h2 hS hW,
    ?_, ?_, ?_, ?_⟩
  · -- §1.2: L = 1, 2, 3 zero-collision!
    intro m g hg hmg
    refine ⟨?_, ?_, syr_L3_zero_collision_gen_w16 hg hmg⟩
    · intro v w hS
      unfold syrTotalValG at hS; rw [Fin.sum_univ_one, Fin.sum_univ_one] at hS
      funext i; fin_cases i; exact hS
    · intro v w hS hW
      have hS2 : v 0 + v 1 = w 0 + w 1 := by
        unfold syrTotalValG at hS; rwa [Fin.sum_univ_two, Fin.sum_univ_two] at hS
      have hW2 : ∀ f : Fin 2 → ℕ, syrAffineNumG m g 2 f = m + g ^ f 0 := fun f => by
        unfold syrAffineNumG syrPartialValG; rw [Fin.sum_univ_two]
        have h0 : Finset.univ.filter (fun i : Fin 2 => i < 0) = ∅ := by decide
        have h1 : Finset.univ.filter (fun i : Fin 2 => i < 1) = {0} := by decide
        rw [h0, h1]
        simp only [Finset.sum_empty, Finset.sum_singleton, Fin.val_zero, Fin.val_one, pow_zero, mul_one]
        norm_num
      rw [hW2 v, hW2 w] at hW
      have h0 : v 0 = w 0 := Nat.pow_right_injective hg (Nat.add_left_cancel hW)
      funext i; fin_cases i
      · exact h0
      · change v 1 = w 1; omega
  · -- §1.3: Exact L = 4 SHIFT collision iff!
    intro m g A B hg hB hBA v w
    have hne : v ≠ w := fun h => by
      have := congrFun h 0; simp only [v, w, Matrix.cons_val_zero] at this; omega
    have hSv : syrTotalValG 4 v = A := by
      unfold syrTotalValG; rw [Fin.sum_univ_four]; dsimp only [v]; simp
    have hSw : syrTotalValG 4 w = A := by
      unfold syrTotalValG; rw [Fin.sum_univ_four]; dsimp only [w]; simp; omega
    refine ⟨hne, hSv, hSw, ?_⟩
    rw [syrAffineNumG_four_eval_w16, syrAffineNumG_four_eval_w16]
    dsimp only [v, w]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, zero_add, add_zero, pow_zero, pow_one, mul_one]
    have h1B : 1 + (B - 1) = B := by omega
    have hgle : g ^ B ≤ g ^ A := Nat.pow_le_pow_right (by omega) (by omega)
    have hg1 : 1 ≤ g := by omega
    rw [h1B]
    constructor
    · intro heq; zify [hgle, hg1] at heq ⊢; nlinarith
    · intro heq; zify [hgle, hg1] at heq ⊢; nlinarith
  · -- §1.4: Exact g = 2 uniqueness of Mersenne L = 4 SHIFT collisions!
    intro g a A B hg ha hB hBA m heq
    have h1 : 1 ≤ g ^ a := Nat.one_le_pow a g (by omega)
    have hm1 : m + 1 = g ^ a := Nat.sub_add_cancel h1
    have hfact_rhs : g ^ A - g ^ B = g ^ B * (g ^ (A - B) - 1) := by
      have hgle : g ^ B ≤ g ^ A := Nat.pow_le_pow_right (by omega) (by omega)
      have h1' : 1 ≤ g ^ (A - B) := Nat.one_le_pow _ _ (by omega)
      have hpow : g ^ B * g ^ (A - B) = g ^ A := by rw [← pow_add]; congr 1; omega
      zify [hgle, h1']
      have hz : (g : ℤ) ^ B * (g : ℤ) ^ (A - B) = (g : ℤ) ^ A := by exact_mod_cast hpow
      nlinarith
    have hmul_eq : g ^ a * ((g - 1) * m) = g ^ B * (g ^ (A - B) - 1) := by
      calc g ^ a * ((g - 1) * m) = (g - 1) * m * (m + 1) := by rw [hm1]; ring
        _ = g ^ A - g ^ B := heq
        _ = g ^ B * (g ^ (A - B) - 1) := hfact_rhs
    have hc_gm1 : Nat.Coprime (g - 1) g := by
      have h := coprime_pow_sub_one_w16 hg (show 1 ≤ 1 by decide)
      rwa [pow_one] at h
    have hc_m : Nat.Coprime m g := coprime_pow_sub_one_w16 hg ha
    have hc_lhs : Nat.Coprime ((g - 1) * m) g := hc_gm1.mul_left hc_m
    have hc_rhs : Nat.Coprime (g ^ (A - B) - 1) g := coprime_pow_sub_one_w16 hg (by omega)
    have hBa : B = a := (pow_mul_coprime_eq_w16 hg hc_lhs hc_rhs hmul_eq).symm
    subst hBa
    have hcancel : (g - 1) * m = g ^ (A - B) - 1 :=
      Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by omega : 0 < g)) hmul_eq
    have h1_ab : 1 ≤ g ^ (A - B) := Nat.one_le_pow _ _ (by omega)
    have hmod_g : (g ^ (A - B)) % g = 0 := by
      have h1' : A - B = (A - B - 1) + 1 := by omega
      rw [h1', pow_succ']; exact Nat.mul_mod_right g _
    have hmod_gB : (g ^ B) % g = 0 := by
      have h1' : B = (B - 1) + 1 := by omega
      rw [h1', pow_succ']; exact Nat.mul_mod_right g _
    have hexp_eq : g ^ (A - B) + g ^ B + g = g * g ^ B + 2 := by
      dsimp only [m] at hcancel
      zify [h1_ab, h1, show 1 ≤ g by omega] at hcancel ⊢
      nlinarith
    have hdvd2 : g ∣ 2 := by
      have hmod := congrArg (fun n => n % g) hexp_eq
      rw [Nat.add_mod, Nat.add_mod (g ^ (A - B)), hmod_g, hmod_gB, zero_add, Nat.zero_mod,
        Nat.mod_self, add_zero, Nat.zero_mod, Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod] at hmod
      exact Nat.dvd_of_mod_eq_zero hmod.symm
    have hg2 : g = 2 := by have := Nat.le_of_dvd (by decide) hdvd2; omega
    subst hg2
    have h2eq : 2 ^ B = 2 ^ (A - B) := by
      dsimp only [m] at hcancel; simp only [show 2 - 1 = 1 by decide, one_mul] at hcancel
      omega
    have hA : A = 2 * B := by
      have := Nat.pow_right_injective (by decide : 2 ≤ 2) h2eq; omega
    exact ⟨rfl, rfl, hA⟩
  · -- §1.5: Controlled (m, g) dichotomy certificates!
    refine ⟨⟨by decide, by decide, by decide⟩, ?_, ?_, ?_, ?_⟩
    · -- (3, 5): 48 = 5^A - 5^B impossible since 5 ∣ 5^A - 5^B when B ≥ 1!
      intro A B hB hBA heq
      have h5dvd : 5 ∣ 5 ^ A - 5 ^ B := by
        have h1 : 5 ∣ 5 ^ A := by rw [show A = (A - 1) + 1 by omega, pow_succ']; exact dvd_mul_right 5 _
        have h2 : 5 ∣ 5 ^ B := by rw [show B = (B - 1) + 1 by omega, pow_succ']; exact dvd_mul_right 5 _
        exact Nat.dvd_sub h1 h2
      rw [← heq] at h5dvd; revert h5dvd; decide
    · -- (5, 3): 60 = 3^A - 3^B forces B = 1 and 3^(A-1) = 21 (impossible: 3^2 < 21 < 3^3)!
      intro A B hB hBA heq
      have hfact : 3 ^ A - 3 ^ B = 3 ^ B * (3 ^ (A - B) - 1) := by
        have hle : 3 ^ B ≤ 3 ^ A := Nat.pow_le_pow_right (by decide) (by omega)
        have h1 : 1 ≤ 3 ^ (A - B) := Nat.one_le_pow _ _ (by decide)
        have hp : 3 ^ B * 3 ^ (A - B) = 3 ^ A := by rw [← pow_add]; congr 1; omega
        zify [hle, h1]; have hz : (3 : ℤ) ^ B * (3 : ℤ) ^ (A - B) = (3 : ℤ) ^ A := by exact_mod_cast hp
        nlinarith
      rw [hfact] at heq
      have h60 : (3 - 1) * 5 * (5 + 1) = 3 ^ 1 * 20 := by decide
      rw [h60] at heq
      have hB1 : B = 1 :=
        (pow_mul_coprime_eq_w16 (g := 3) (by decide) (by decide) (coprime_pow_sub_one_w16 (by decide) (by omega)) heq).symm
      subst hB1
      have h21 : 3 ^ (A - 1) = 21 := by
        have h1 : 1 ≤ 3 ^ (A - 1) := Nat.one_le_pow _ _ (by decide)
        have hc := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3 ^ 1) heq
        omega
      have hlt3 : A - 1 < 3 := by
        by_contra hge
        have : 27 ≤ 3 ^ (A - 1) := by
          calc 27 = 3 ^ 3 := by decide
            _ ≤ 3 ^ (A - 1) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      interval_cases (A - 1) <;> norm_num at h21
    · -- (7, 3): 112 = 3^A - 3^B impossible since 3 ∣ 3^A - 3^B!
      intro A B hB hBA heq
      have h3dvd : 3 ∣ 3 ^ A - 3 ^ B := by
        have h1 : 3 ∣ 3 ^ A := by rw [show A = (A - 1) + 1 by omega, pow_succ']; exact dvd_mul_right 3 _
        have h2 : 3 ∣ 3 ^ B := by rw [show B = (B - 1) + 1 by omega, pow_succ']; exact dvd_mul_right 3 _
        exact Nat.dvd_sub h1 h2
      rw [← heq] at h3dvd; revert h3dvd; decide
    · -- (7, 4): 168 = 2^3 * 21 vs 4^A - 4^B = 2^(2B) * (4^(A-B) - 1) (odd vs even 2-adic valuation)!
      intro A B hB hBA heq
      have hfact : 4 ^ A - 4 ^ B = 2 ^ (2 * B) * (4 ^ (A - B) - 1) := by
        have hle : 4 ^ B ≤ 4 ^ A := Nat.pow_le_pow_right (by decide) (by omega)
        have h1 : 1 ≤ 4 ^ (A - B) := Nat.one_le_pow _ _ (by decide)
        have hp : 4 ^ B * 4 ^ (A - B) = 4 ^ A := by rw [← pow_add]; congr 1; omega
        have h42 : 4 ^ B = 2 ^ (2 * B) := by rw [pow_mul]; norm_num
        rw [← h42]
        zify [hle, h1]; have hz : (4 : ℤ) ^ B * (4 : ℤ) ^ (A - B) = (4 : ℤ) ^ A := by exact_mod_cast hp
        nlinarith
      rw [hfact] at heq
      have h168 : (4 - 1) * 7 * (7 + 1) = 2 ^ 3 * 21 := by decide
      rw [h168] at heq
      have hodd : Nat.Coprime (4 ^ (A - B) - 1) 2 := by
        have h1 : 1 ≤ 4 ^ (A - B) := Nat.one_le_pow _ _ (by decide)
        have h2e : 4 ^ (A - B) % 2 = 0 := by
          rw [show A - B = (A - B - 1) + 1 by omega, pow_succ']; omega
        have hodd_m : (4 ^ (A - B) - 1) % 2 = 1 := by omega
        exact Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hodd_m)
      have h2B := pow_mul_coprime_eq_w16 (g := 2) (by decide) (by decide) hodd heq
      omega

-- ============================================================================
-- §2. `[KG1]` + `[KH1B]` EXACT PHYSICAL-TO-FOURIER POISSON–PARSEVAL
--     SHELL-RATIO & LAG-`d` AUTOCORRELATION BRIDGE
-- ============================================================================

/-- Exact Poisson shell amplification weight `W_p(r)` on `ZMod (3^N)`:
`W_p(r) = (3 p / (2 - p)) · (1 - (1 - p)^4) / ‖1 - (1 - p)^2 e_N(-r)‖^2`. -/
noncomputable def poissonShellWeight (N : ℕ) (p : ℝ) (r : ZMod (3 ^ N)) : ℝ :=
  (3 * p / (2 - p)) * ((1 - (1 - p) ^ 4) / ‖1 - (((1 - p) ^ 2 : ℝ) : ℂ) * e3 N (-r)‖ ^ 2)

/-- Normalized discrete Fourier transform on `ZMod (3^N)`:
`c_r = 3^{-N} ∑_{u ∈ ZMod (3^N)} f(u) e_N(-r u)`. -/
noncomputable def dftZMod3 (N : ℕ) (f : ZMod (3 ^ N) → ℝ) (r : ZMod (3 ^ N)) : ℂ :=
  (((3 ^ N : ℕ) : ℂ)⁻¹) * ∑ u : ZMod (3 ^ N), (f u : ℂ) * e3 N (-(r * u))

/-- Normalized spectral probability mass `p_N(r)` on primitive modes `3 ∤ r` of `ZMod (3^N)`. -/
noncomputable def specProb3 (N : ℕ) (f : ZMod (3 ^ N) → ℝ) (r : ZMod (3 ^ N)) : ℝ :=
  ‖dftZMod3 N f r‖ ^ 2 /
    ∑ s ∈ (Finset.univ : Finset (ZMod (3 ^ N))).filter (fun s => s.val % 3 ≠ 0), ‖dftZMod3 N f s‖ ^ 2

/-- Normalized lag-`d` autocorrelation `C_d(f) = (∑_u f(u) f(u + d)) / (∑_u f(u)^2)` on `ZMod (3^N)`. -/
noncomputable def cycleLagCorr (N : ℕ) (f : ZMod (3 ^ N) → ℝ) (d : ℕ) : ℝ :=
  (∑ u : ZMod (3 ^ N), f u * f (u + (d : ZMod (3 ^ N)))) / ∑ u : ZMod (3 ^ N), f u ^ 2

private theorem norm_e3_w16 (m : ℕ) (x : ZMod (3 ^ m)) : ‖e3 m x‖ = 1 := by
  rw [e3_eq_exp_ofReal, Complex.norm_exp_ofReal_mul_I]

private theorem conj_e3_w16 (m : ℕ) (x : ZMod (3 ^ m)) :
    starRingEnd ℂ (e3 m x) = e3 m (-x) := by
  have hmul : e3 m x * starRingEnd ℂ (e3 m x) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_e3_w16]; norm_num
  have hmul2 : e3 m x * e3 m (-x) = 1 := by
    rw [← e3_add, add_neg_cancel]; exact e3_zero m
  have hne : e3 m x ≠ 0 := fun h0 => by rw [h0, zero_mul] at hmul; exact zero_ne_one hmul
  exact mul_left_cancel₀ hne (hmul.trans hmul2.symm)

private theorem e3_re_w16 (m : ℕ) (x : ZMod (3 ^ m)) :
    (e3 m x).re = Real.cos (2 * Real.pi * (x.val : ℝ) / ((3 ^ m : ℕ) : ℝ)) := by
  rw [e3_eq_exp_ofReal, Complex.exp_ofReal_mul_I_re]

private theorem e3_nat_mul_re_w16 (m : ℕ) (r : ZMod (3 ^ m)) (d : ℕ) :
    (e3 m (r * (d : ZMod (3 ^ m)))).re =
      Real.cos (2 * Real.pi * ((r.val * d : ℕ) : ℝ) / ((3 ^ m : ℕ) : ℝ)) := by
  have hc : r * (d : ZMod (3 ^ m)) = ((r.val * d : ℕ) : ZMod (3 ^ m)) := by
    push_cast; rw [ZMod.natCast_zmod_val]
  rw [hc, e3_natCast]
  have harg : 2 * Real.pi * Complex.I * (((r.val * d : ℕ) : ℂ)) / ((3 ^ m : ℕ) : ℂ) =
      ((2 * Real.pi * ((r.val * d : ℕ) : ℝ) / ((3 ^ m : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.exp_ofReal_mul_I_re]

private theorem sum_e3_w16 (m : ℕ) (a : ZMod (3 ^ m)) :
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
      rw [e3_eq_exp_ofReal, Complex.exp_eq_one_iff] at h1
      obtain ⟨n, hn⟩ := h1
      have hMne : ((3 ^ m : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
      have hpi_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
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

private theorem hasSum_finset_sum_w16 {ι : Type*} (S : Finset ι) (f : ι → ℕ → ℝ) (g : ι → ℝ)
    (h : ∀ i ∈ S, HasSum (f i) (g i)) :
    HasSum (fun d : ℕ => ∑ i ∈ S, f i d) (∑ i ∈ S, g i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact hasSum_zero
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (h a (Finset.mem_insert_self a s)).add
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem norm_one_sub_a_e3_sq_w16 (N : ℕ) (a : ℝ) (r : ZMod (3 ^ N)) :
    ‖1 - (a : ℂ) * e3 N (-r)‖ ^ 2 =
      1 - 2 * a * Real.cos (2 * Real.pi * (r.val : ℝ) / ((3 ^ N : ℕ) : ℝ)) + a ^ 2 := by
  have hC : ((‖1 - (a : ℂ) * e3 N (-r)‖ ^ 2 : ℝ) : ℂ) =
      ((1 - 2 * a * Real.cos (2 * Real.pi * (r.val : ℝ) / ((3 ^ N : ℕ) : ℝ)) + a ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    simp only [map_sub, map_one, map_mul, Complex.conj_ofReal, conj_e3_w16, neg_neg]
    have h1 : e3 N (-r) * e3 N r = 1 := by rw [← e3_add, neg_add_cancel]; exact e3_zero N
    have h2 : e3 N r + e3 N (-r) = ((2 * (e3 N r).re : ℝ) : ℂ) := by
      rw [← conj_e3_w16, Complex.add_conj]
    rw [e3_re_w16] at h2
    have h3 : (1 - (a : ℂ) * e3 N (-r)) * (1 - (a : ℂ) * e3 N r) =
        1 - (a : ℂ) * (e3 N r + e3 N (-r)) + (a : ℂ) ^ 2 * (e3 N (-r) * e3 N r) := by ring
    rw [h3, h1, h2]; push_cast; ring
  exact Complex.ofReal_injective hC

private theorem poisson_kernel_hasSum_w16 (N : ℕ) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (r : ZMod (3 ^ N)) :
    HasSum (fun d : ℕ => 2 * a ^ (d + 1) * Real.cos (2 * Real.pi * ((r.val * (d + 1) : ℕ) : ℝ) / ((3 ^ N : ℕ) : ℝ)))
      ((1 - a ^ 2) / ‖1 - (a : ℂ) * e3 N (-r)‖ ^ 2 - 1) := by
  let z : ℂ := (a : ℂ) * e3 N r
  have hz_norm : ‖z‖ < 1 := by
    dsimp only [z]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha0, norm_e3_w16, mul_one]
    exact ha1
  have hgeom : HasSum (fun n : ℕ => z ^ n) (1 - z)⁻¹ := hasSum_geometric_of_norm_lt_one hz_norm
  have hshift : HasSum (fun d : ℕ => z ^ (d + 1)) (z * (1 - z)⁻¹) := by
    simpa only [pow_succ'] using hgeom.mul_left z
  have hre : HasSum (fun d : ℕ => 2 * (z ^ (d + 1)).re) (2 * (z * (1 - z)⁻¹).re) :=
    (Complex.hasSum_re hshift).mul_left 2
  have hpow_re : ∀ d : ℕ, 2 * (z ^ (d + 1)).re =
      2 * a ^ (d + 1) * Real.cos (2 * Real.pi * ((r.val * (d + 1) : ℕ) : ℝ) / ((3 ^ N : ℕ) : ℝ)) := by
    intro d
    have he_pow : ∀ k : ℕ, (e3 N r) ^ k = e3 N (r * (k : ZMod (3 ^ N))) := fun k => by
      induction k with
      | zero => simp [e3_zero]
      | succ n ih => rw [pow_succ, ih, ← e3_add]; congr 1; push_cast; ring
    dsimp only [z]
    rw [mul_pow, he_pow, ← Complex.ofReal_pow, Complex.re_ofReal_mul, e3_nat_mul_re_w16]; ring
  have hsum_val : 2 * (z * (1 - z)⁻¹).re = (1 - a ^ 2) / ‖1 - (a : ℂ) * e3 N (-r)‖ ^ 2 - 1 := by
    have hden_ne : 1 - z ≠ 0 := by
      intro h0; have : z = 1 := by linear_combination -h0
      have := congrArg norm this; rw [norm_one] at this; linarith
    have hden_pos : 0 < ‖1 - (a : ℂ) * e3 N (-r)‖ ^ 2 := by
      have hconj : 1 - (a : ℂ) * e3 N (-r) = starRingEnd ℂ (1 - z) := by
        dsimp only [z]; simp only [map_sub, map_one, map_mul, Complex.conj_ofReal, conj_e3_w16]
      rw [hconj, Complex.norm_conj]
      exact sq_pos_of_pos (norm_pos_iff.mpr hden_ne)
    have hC : ((2 * (z * (1 - z)⁻¹).re : ℝ) : ℂ) =
        (((1 - a ^ 2) / ‖1 - (a : ℂ) * e3 N (-r)‖ ^ 2 - 1 : ℝ) : ℂ) := by
      have hre2 : ((2 * (z * (1 - z)⁻¹).re : ℝ) : ℂ) = z * (1 - z)⁻¹ + starRingEnd ℂ (z * (1 - z)⁻¹) := by
        rw [Complex.add_conj]
      have hconj_z : starRingEnd ℂ z = (a : ℂ) * e3 N (-r) := by
        dsimp only [z]; simp only [map_mul, Complex.conj_ofReal, conj_e3_w16]
      have hzz : z * starRingEnd ℂ z = ((a ^ 2 : ℝ) : ℂ) := by
        rw [hconj_z]; dsimp only [z]
        have h1 : e3 N r * e3 N (-r) = 1 := by rw [← e3_add, add_neg_cancel]; exact e3_zero N
        calc ((a : ℂ) * e3 N r) * ((a : ℂ) * e3 N (-r)) = (a : ℂ) ^ 2 * (e3 N r * e3 N (-r)) := by ring
          _ = ((a ^ 2 : ℝ) : ℂ) := by rw [h1, mul_one]; push_cast; rfl
      have hnorm_eq : ((‖1 - (a : ℂ) * e3 N (-r)‖ ^ 2 : ℝ) : ℂ) = (1 - z) * (1 - starRingEnd ℂ z) := by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← hconj_z]
        simp only [map_sub, map_one, starRingEnd_self_apply]; ring
      have hc1 : 1 - starRingEnd ℂ z ≠ 0 := by
        rw [← map_one (starRingEnd ℂ), ← map_sub]; exact (map_ne_zero (starRingEnd ℂ)).mpr hden_ne
      rw [hre2, map_mul, map_inv₀, map_sub, map_one, Complex.ofReal_sub, Complex.ofReal_div,
        Complex.ofReal_sub, Complex.ofReal_one, hnorm_eq, ← hzz]
      field_simp [hden_ne, hc1]; ring
    exact Complex.ofReal_injective hC
  rw [hsum_val] at hre
  exact hre.congr_fun fun d => (hpow_re d).symm

private theorem poisson_kernel_finite_wrap_w16 (N : ℕ) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1)
    (r : ZMod (3 ^ N)) :
    (1 - a ^ 2) / ‖1 - (a : ℂ) * e3 N (-r)‖ ^ 2 =
      ((1 + a ^ (3 ^ N)) +
        ∑ d ∈ Finset.Ico 1 (3 ^ N),
          (a ^ d + a ^ (3 ^ N - d)) * Real.cos (2 * Real.pi * ((r.val * d : ℕ) : ℝ) / ((3 ^ N : ℕ) : ℝ))) /
        (1 - a ^ (3 ^ N)) := by
  let M : ℕ := 3 ^ N
  have hM_pos : 1 ≤ M := Nat.one_le_pow N 3 (by decide)
  let z : ℂ := (a : ℂ) * e3 N r
  have hz_norm : ‖z‖ < 1 := by
    dsimp only [z]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha0, norm_e3_w16, mul_one]; exact ha1
  have he_pow : ∀ k : ℕ, (e3 N r) ^ k = e3 N (r * (k : ZMod M)) := fun k => by
    induction k with
    | zero => simp [e3_zero]
    | succ n ih => rw [pow_succ, ih, ← e3_add]; congr 1; push_cast; ring
  have hzM : z ^ M = ((a ^ M : ℝ) : ℂ) := by
    dsimp only [z]
    rw [mul_pow, he_pow, ZMod.natCast_self, mul_zero, e3_zero, mul_one, Complex.ofReal_pow]
  have hden_ne : 1 - z ≠ 0 := by
    intro h0; have : z = 1 := by linear_combination -h0
    have := congrArg norm this; rw [norm_one] at this; linarith
  have h1maM : 0 < 1 - a ^ M := sub_pos.mpr (pow_lt_one₀ ha0 ha1 (by omega))
  have hgeom : (1 - z) * ∑ d ∈ Finset.range M, z ^ d = ((1 - a ^ M : ℝ) : ℂ) := by
    have htele := mul_geom_sum z M
    rw [Complex.ofReal_sub, Complex.ofReal_one, ← hzM]; linear_combination -htele
  have hinv : (1 - z)⁻¹ = (((1 - a ^ M : ℝ) : ℂ)⁻¹) * ∑ d ∈ Finset.range M, z ^ d := by
    have h1 : ((1 - a ^ M : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1maM.ne'
    exact (eq_inv_of_mul_eq_one_right (by
      calc (1 - z) * ((((1 - a ^ M : ℝ) : ℂ)⁻¹) * ∑ d ∈ Finset.range M, z ^ d)
          = (((1 - a ^ M : ℝ) : ℂ)⁻¹) * ((1 - z) * ∑ d ∈ Finset.range M, z ^ d) := by ring
        _ = (((1 - a ^ M : ℝ) : ℂ)⁻¹) * ((1 - a ^ M : ℝ) : ℂ) := by rw [hgeom]
        _ = 1 := inv_mul_cancel₀ h1)).symm
  -- Identity: (1 - a^2) / ‖1 - a e(-r)‖^2 = 2 Re((1 - z)⁻¹) - 1!
  have hre_id : (1 - a ^ 2) / ‖1 - (a : ℂ) * e3 N (-r)‖ ^ 2 = 2 * ((1 - z)⁻¹).re - 1 := by
    have h1 : (1 - z)⁻¹ = 1 + z * (1 - z)⁻¹ := by field_simp [hden_ne]; ring
    have h2 : 2 * ((1 - z)⁻¹).re - 1 = 2 * (z * (1 - z)⁻¹).re + 1 := by
      have hre1 : ((1 - z)⁻¹).re = 1 + (z * (1 - z)⁻¹).re := by
        conv_lhs => rw [h1]
        rw [Complex.add_re, Complex.one_re]
      linarith
    rw [h2]
    have hhs := poisson_kernel_hasSum_w16 N ha0 ha1 r
    have hhs2 : HasSum (fun d : ℕ => 2 * (z ^ (d + 1)).re) (2 * (z * (1 - z)⁻¹).re) :=
      (Complex.hasSum_re (by simpa only [pow_succ'] using (hasSum_geometric_of_norm_lt_one hz_norm).mul_left z)).mul_left 2
    have heq_fn : (fun d : ℕ => 2 * (z ^ (d + 1)).re) =
        (fun d : ℕ => 2 * a ^ (d + 1) * Real.cos (2 * Real.pi * ((r.val * (d + 1) : ℕ) : ℝ) / ((3 ^ N : ℕ) : ℝ))) := by
      funext d; dsimp only [z]
      rw [mul_pow, he_pow, ← Complex.ofReal_pow, Complex.re_ofReal_mul, e3_nat_mul_re_w16]; ring
    rw [heq_fn] at hhs2
    have hu := hhs.unique hhs2
    linarith
  rw [hre_id, hinv, ← Complex.ofReal_inv, Complex.re_ofReal_mul, Complex.re_sum]
  have hre_term : ∀ d : ℕ, (z ^ d).re = a ^ d * Real.cos (2 * Real.pi * ((r.val * d : ℕ) : ℝ) / ((3 ^ N : ℕ) : ℝ)) := by
    intro d; dsimp only [z]
    rw [mul_pow, he_pow, ← Complex.ofReal_pow, Complex.re_ofReal_mul, e3_nat_mul_re_w16]
  simp_rw [hre_term]
  have hsplit : ∑ d ∈ Finset.range M, a ^ d * Real.cos (2 * Real.pi * ((r.val * d : ℕ) : ℝ) / ((3 ^ N : ℕ) : ℝ)) =
      1 + ∑ d ∈ Finset.Ico 1 M, a ^ d * Real.cos (2 * Real.pi * ((r.val * d : ℕ) : ℝ) / ((3 ^ N : ℕ) : ℝ)) := by
    have hset : Finset.range M = insert 0 (Finset.Ico 1 M) := by
      ext d; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    have hnot : (0 : ℕ) ∉ Finset.Ico 1 M := by simp
    rw [hset, Finset.sum_insert hnot]; simp
  -- Pair d with M - d in the sum over Ico 1 M!
  have hrev : ∑ d ∈ Finset.Ico 1 M, a ^ d * Real.cos (2 * Real.pi * ((r.val * d : ℕ) : ℝ) / ((3 ^ N : ℕ) : ℝ)) =
      ∑ d ∈ Finset.Ico 1 M, a ^ (M - d) * Real.cos (2 * Real.pi * ((r.val * d : ℕ) : ℝ) / ((3 ^ N : ℕ) : ℝ)) := by
    refine Finset.sum_nbij (fun d => M - d) ?_ ?_ ?_ ?_
    · intro d hd; rw [Finset.mem_Ico] at hd ⊢; omega
    · intro d1 hd1 d2 hd2 heq
      have h1 := Finset.mem_Ico.mp (Finset.mem_coe.mp hd1)
      have h2 := Finset.mem_Ico.mp (Finset.mem_coe.mp hd2)
      dsimp only at heq; omega
    · intro d hd
      have h1 := Finset.mem_Ico.mp (Finset.mem_coe.mp hd)
      exact ⟨M - d, Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨by omega, by omega⟩), by dsimp only; omega⟩
    · intro d hd
      have h1 := Finset.mem_Ico.mp hd
      rw [show M - (M - d) = d by omega]
      congr 1
      rw [← e3_nat_mul_re_w16, ← e3_nat_mul_re_w16]
      have hneg : r * ((M - d : ℕ) : ZMod M) = -(r * (d : ZMod M)) := by
        rw [eq_neg_iff_add_eq_zero, ← mul_add, ← Nat.cast_add,
          show M - d + d = M by omega, ZMod.natCast_self, mul_zero]
      rw [hneg, ← conj_e3_w16, Complex.conj_re]
  have h2sum : 2 * ∑ d ∈ Finset.Ico 1 M, a ^ d * Real.cos (2 * Real.pi * ((r.val * d : ℕ) : ℝ) / ((3 ^ N : ℕ) : ℝ)) =
      ∑ d ∈ Finset.Ico 1 M, (a ^ d + a ^ (M - d)) * Real.cos (2 * Real.pi * ((r.val * d : ℕ) : ℝ) / ((3 ^ N : ℕ) : ℝ)) := by
    calc 2 * ∑ d ∈ Finset.Ico 1 M, a ^ d * Real.cos (2 * Real.pi * ((r.val * d : ℕ) : ℝ) / ((3 ^ N : ℕ) : ℝ))
        = (∑ d ∈ Finset.Ico 1 M, a ^ d * Real.cos (2 * Real.pi * ((r.val * d : ℕ) : ℝ) / ((3 ^ N : ℕ) : ℝ))) +
          (∑ d ∈ Finset.Ico 1 M, a ^ (M - d) * Real.cos (2 * Real.pi * ((r.val * d : ℕ) : ℝ) / ((3 ^ N : ℕ) : ℝ))) := by
            conv_lhs => rw [two_mul]
            congr 1
      _ = _ := by rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun d _ => by ring
  rw [hsplit]
  have hne : 1 - a ^ M ≠ 0 := h1maM.ne'
  calc 2 * ((1 - a ^ M)⁻¹ * (1 + ∑ d ∈ Finset.Ico 1 M, a ^ d * Real.cos (2 * Real.pi * ((r.val * d : ℕ) : ℝ) / ((3 ^ N : ℕ) : ℝ)))) - 1
      = (2 + 2 * ∑ d ∈ Finset.Ico 1 M, a ^ d * Real.cos (2 * Real.pi * ((r.val * d : ℕ) : ℝ) / ((3 ^ N : ℕ) : ℝ)) - (1 - a ^ M)) / (1 - a ^ M) := by
          field_simp [hne]
    _ = ((1 + a ^ M) + ∑ d ∈ Finset.Ico 1 M, (a ^ d + a ^ (M - d)) * Real.cos (2 * Real.pi * ((r.val * d : ℕ) : ℝ) / ((3 ^ N : ℕ) : ℝ))) / (1 - a ^ M) := by
          rw [h2sum]; ring

private theorem wiener_khinchin_zmod3_w16 (N : ℕ) (f : ZMod (3 ^ N) → ℝ) (d : ℕ) :
    ∑ r : ZMod (3 ^ N), ‖dftZMod3 N f r‖ ^ 2 *
        Real.cos (2 * Real.pi * ((r.val * d : ℕ) : ℝ) / ((3 ^ N : ℕ) : ℝ)) =
      (((3 ^ N : ℕ) : ℝ)⁻¹) * ∑ u : ZMod (3 ^ N), f u * f (u + (d : ZMod (3 ^ N))) := by
  let M : ℕ := 3 ^ N
  have hC : ((∑ r : ZMod M, ‖dftZMod3 N f r‖ ^ 2 *
        Real.cos (2 * Real.pi * ((r.val * d : ℕ) : ℝ) / ((3 ^ N : ℕ) : ℝ)) : ℝ) : ℂ) =
      ((((M : ℕ) : ℝ)⁻¹ * ∑ u : ZMod M, f u * f (u + (d : ZMod M)) : ℝ) : ℂ) := by
    -- Compute ∑ r, ‖c_r‖^2 * e_N(r * d) = (1/M) ∑ u, f u * f (u + d) (purely real!)
    have hE : ∑ r : ZMod M, ((‖dftZMod3 N f r‖ ^ 2 : ℝ) : ℂ) * e3 N (r * (d : ZMod M)) =
        (((M : ℕ) : ℂ)⁻¹) * ∑ u : ZMod M, ((f u * f (u + (d : ZMod M)) : ℝ) : ℂ) := by
      have hexp : ∀ r : ZMod M, ((‖dftZMod3 N f r‖ ^ 2 : ℝ) : ℂ) * e3 N (r * (d : ZMod M)) =
          ((((M : ℕ) : ℂ) ^ 2)⁻¹) * ∑ u1 : ZMod M, ∑ u2 : ZMod M,
            ((f u1 * f u2 : ℝ) : ℂ) * e3 N (r * (u2 - u1 + (d : ZMod M))) := fun r => by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
        unfold dftZMod3
        rw [map_mul, map_inv₀, map_natCast, map_sum]
        let S1 : ℂ := ∑ u1 : ZMod M, (f u1 : ℂ) * e3 N (-(r * u1))
        let S2 : ℂ := ∑ u2 : ZMod M, starRingEnd ℂ ((f u2 : ℂ) * e3 N (-(r * u2)))
        change (((((M : ℕ) : ℂ)⁻¹) * S1) * ((((M : ℕ) : ℂ)⁻¹) * S2)) * e3 N (r * (d : ZMod M)) = _
        rw [sq, mul_inv]
        calc (((((M : ℕ) : ℂ)⁻¹) * S1) * ((((M : ℕ) : ℂ)⁻¹) * S2)) * e3 N (r * (d : ZMod M))
            = ((((M : ℕ) : ℂ)⁻¹) * (((M : ℕ) : ℂ)⁻¹)) * ((S1 * S2) * e3 N (r * (d : ZMod M))) := by ring
          _ = _ := by
              congr 1
              dsimp only [S1, S2]
              rw [Finset.sum_mul, Finset.sum_mul]
              refine Finset.sum_congr rfl fun u1 _ => ?_
              rw [Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun u2 _ => ?_
              rw [map_mul, Complex.conj_ofReal, conj_e3_w16, neg_neg]
              have he : e3 N (-(r * u1)) * e3 N (r * u2) * e3 N (r * (d : ZMod M)) =
                  e3 N (r * (u2 - u1 + (d : ZMod M))) := by
                rw [← e3_add, ← e3_add]; congr 1; ring
              calc ((f u1 : ℂ) * e3 N (-(r * u1))) * ((f u2 : ℂ) * e3 N (r * u2)) * e3 N (r * (d : ZMod M))
                  = ((f u1 * f u2 : ℝ) : ℂ) * (e3 N (-(r * u1)) * e3 N (r * u2) * e3 N (r * (d : ZMod M))) := by
                      push_cast; ring
                _ = _ := by rw [he]
      simp_rw [hexp, ← Finset.mul_sum]
      rw [Finset.sum_comm]
      have hinner : ∀ u1 : ZMod M,
          ∑ r : ZMod M, ∑ u2 : ZMod M, ((f u1 * f u2 : ℝ) : ℂ) * e3 N (r * (u2 - u1 + (d : ZMod M))) =
          ((M : ℕ) : ℂ) * ((f u1 * f (u1 - (d : ZMod M)) : ℝ) : ℂ) := by
        intro u1
        rw [Finset.sum_comm]
        have h2 : ∀ u2 : ZMod M,
            ∑ r : ZMod M, ((f u1 * f u2 : ℝ) : ℂ) * e3 N (r * (u2 - u1 + (d : ZMod M))) =
            if u2 = u1 - (d : ZMod M) then ((M : ℕ) : ℂ) * ((f u1 * f (u1 - (d : ZMod M)) : ℝ) : ℂ) else 0 := by
          intro u2
          rw [← Finset.mul_sum, sum_e3_w16]
          have hiff : u2 - u1 + (d : ZMod M) = 0 ↔ u2 = u1 - (d : ZMod M) := by
            constructor
            · intro h; linear_combination h
            · intro h; subst h; ring
          by_cases hu : u2 = u1 - (d : ZMod M)
          · subst hu; simp only [hiff.mpr rfl, ↓reduceIte]; ring
          · have hne : u2 - u1 + (d : ZMod M) ≠ 0 := fun h => hu (hiff.mp h)
            simp only [hu, hne, ↓reduceIte, mul_zero]
        simp_rw [h2]
        rw [Finset.sum_ite_eq' Finset.univ (u1 - (d : ZMod M))]
        simp only [Finset.mem_univ, ↓reduceIte]
      simp_rw [hinner, ← Finset.mul_sum]
      have hshift : ∑ u1 : ZMod M, ((f u1 * f (u1 - (d : ZMod M)) : ℝ) : ℂ) =
          ∑ u : ZMod M, ((f u * f (u + (d : ZMod M)) : ℝ) : ℂ) := by
        have he := Equiv.sum_comp (Equiv.addRight (d : ZMod M))
          (fun u1 : ZMod M => ((f u1 * f (u1 - (d : ZMod M)) : ℝ) : ℂ))
        rw [← he]
        refine Finset.sum_congr rfl fun u _ => ?_
        dsimp only [Equiv.coe_addRight]
        rw [add_sub_cancel_right, mul_comm (f (u + (d : ZMod M)))]
      rw [hshift]
      have hMne : ((M : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
      field_simp [hMne]
    -- Take real parts!
    have hre := congrArg Complex.re hE
    rw [Complex.re_sum, ← Complex.ofReal_sum, ← Complex.ofReal_natCast, ← Complex.ofReal_inv,
      ← Complex.ofReal_mul, Complex.ofReal_re] at hre
    have hterm_re : ∀ r : ZMod M,
        (((‖dftZMod3 N f r‖ ^ 2 : ℝ) : ℂ) * e3 N (r * (d : ZMod M))).re =
        ‖dftZMod3 N f r‖ ^ 2 * Real.cos (2 * Real.pi * ((r.val * d : ℕ) : ℝ) / ((3 ^ N : ℕ) : ℝ)) := fun r => by
      rw [Complex.re_ofReal_mul, e3_nat_mul_re_w16]
    simp_rw [hterm_re] at hre
    rw [hre]
  exact Complex.ofReal_injective hC

private theorem dftZMod3_zero_on_three_dvd_of_proj_zero_w16 {N : ℕ} (hN : 1 ≤ N)
    (f : ZMod (3 ^ N) → ℝ)
    (hproj : ∀ x : ZMod (3 ^ (N - 1)),
      ∑ z ∈ (Finset.univ : Finset (ZMod (3 ^ N))).filter
        (fun z => ((z.val : ℕ) : ZMod (3 ^ (N - 1))) = x), f z = 0) :
    ∀ r : ZMod (3 ^ N), r.val % 3 = 0 → dftZMod3 N f r = 0 := by
  intro r hr
  unfold dftZMod3
  suffices hsum : ∑ u : ZMod (3 ^ N), (f u : ℂ) * e3 N (-(r * u)) = 0 by rw [hsum, mul_zero]
  let g : ZMod (3 ^ N) → ZMod (3 ^ (N - 1)) := fun u => ((u.val : ℕ) : ZMod (3 ^ (N - 1)))
  rw [← Finset.sum_fiberwise_of_maps_to (g := g) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_eq_zero fun x _ => ?_
  have hconst : ∀ u ∈ (Finset.univ : Finset (ZMod (3 ^ N))).filter (fun u => g u = x),
      e3 N (-(r * u)) = e3 (N - 1) (-(((r.val / 3 : ℕ) : ZMod (3 ^ (N - 1))) * x)) := by
    intro u hu
    have hgx : ((u.val : ℕ) : ZMod (3 ^ (N - 1))) = x := (Finset.mem_filter.mp hu).2
    rw [← conj_e3_w16, ← conj_e3_w16]; congr 1
    have hpow : 3 ^ N = 3 * 3 ^ (N - 1) := by
      have : N = (N - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ']
    have hmod_u : u.val % 3 ^ (N - 1) = x.val := by
      have hv := congrArg ZMod.val hgx; rwa [ZMod.val_natCast] at hv
    have hr_eq : r.val = 3 * (r.val / 3) := by omega
    have hu_div := Nat.div_add_mod u.val (3 ^ (N - 1))
    rw [hmod_u] at hu_div
    have hru_eq : r * u = ((3 * ((r.val / 3) * x.val) : ℕ) : ZMod (3 ^ N)) := by
      apply ZMod.val_injective
      have hc : r * u = ((r.val * u.val : ℕ) : ZMod (3 ^ N)) := by
        push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      rw [hc, ZMod.val_natCast, ZMod.val_natCast]
      have hdiff : r.val * u.val = 3 ^ N * ((r.val / 3) * (u.val / 3 ^ (N - 1))) + 3 * ((r.val / 3) * x.val) := by
        calc r.val * u.val = (3 * (r.val / 3)) * (3 ^ (N - 1) * (u.val / 3 ^ (N - 1)) + x.val) := by
              rw [← hr_eq, hu_div]
          _ = (3 * 3 ^ (N - 1)) * ((r.val / 3) * (u.val / 3 ^ (N - 1))) + 3 * ((r.val / 3) * x.val) := by ring
          _ = 3 ^ N * ((r.val / 3) * (u.val / 3 ^ (N - 1))) + 3 * ((r.val / 3) * x.val) := by rw [← hpow]
      rw [hdiff, Nat.mul_add_mod]
    have hrx_eq : ((r.val / 3 : ℕ) : ZMod (3 ^ (N - 1))) * x =
        (((r.val / 3) * x.val : ℕ) : ZMod (3 ^ (N - 1))) := by
      push_cast; rw [ZMod.natCast_zmod_val]
    rw [hru_eq, hrx_eq, e3_natCast, e3_natCast]
    congr 1
    have hpowC : ((3 ^ N : ℕ) : ℂ) = 3 * ((3 ^ (N - 1) : ℕ) : ℂ) := by exact_mod_cast hpow
    have h3ne : ((3 ^ (N - 1) : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
    rw [hpowC]; push_cast; field_simp [h3ne]
  have hcon : ∑ u ∈ (Finset.univ : Finset (ZMod (3 ^ N))).filter (fun u => g u = x),
        (f u : ℂ) * e3 N (-(r * u)) =
      (∑ u ∈ (Finset.univ : Finset (ZMod (3 ^ N))).filter (fun u => g u = x), (f u : ℂ)) *
        e3 (N - 1) (-(((r.val / 3 : ℕ) : ZMod (3 ^ (N - 1))) * x)) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun u hu => by rw [hconst u hu]
  rw [hcon, ← Complex.ofReal_sum, hproj x, Complex.ofReal_zero, zero_mul]

/-- **EXACT PHYSICAL-TO-FOURIER POISSON–PARSEVAL SHELL-RATIO & LAG-`d` AUTOCORRELATION BRIDGE (`[KG1]` + `[KH1B]`)**:
Unconditionally for ALL `N ≥ 1` and ALL `p ∈ (0, 1)` (`q := 1 - p`, `Λ := 3 * p / (2 - p)`):
1. **Exact Trigonometric & `tFourParsevalKernel` Equivalence + Critical `p = 1/2` Cone**:
   - `poissonShellWeight N p r = tFourParsevalKernel p (2π r / 3^N)`,
   - At `p = 1/2`: `W_{1/2}(r) = 15 / (17 - 8 cos θ) ∈ [3/5, 5/3]` and `1 < W_{1/2}(r) ↔ 1/4 < cos θ`!
2. **Exact Pointwise Poisson Fourier Series (`HasSum`)**:
   `HasSum (fun d => 2 q^{2(d+1)} cos(2π r (d+1) / 3^N)) (W_p(r) / Λ - 1)`.
3. **Exact `1`-Line Physical-to-Fourier Poisson–Parseval Bridge & Lag-`1` Dominance Bound**:
   For ANY real vector `f : ZMod (3^N) → ℝ` with `∑ u, f u ^ 2 > 0` and zero coarse projection
   (`∀ x : ZMod (3^(N-1)), ∑_{u ≡ x} f u = 0`):
   - Zero-coarse DFT support (`r % 3 = 0 → dftZMod3 N f r = 0`) & exact Parseval `∑_{3 ∤ r} ‖c_r‖^2 = 3^{-N} ∑ f^2` & `∑_{3 ∤ r} p_N(r) = 1`;
   - Exact Wiener–Khinchin lag-`d` autocorrelation `C_d(f) = ∑_{3 ∤ r} p_N(r) cos(2π r d / 3^N)` and `|C_d(f)| ≤ 1`;
   - **Exact Infinite-Lag Bridge (`HasSum`)**:
     `∑_{3 ∤ r} W_p(r) p_N(r) = Λ * (1 + ∑' d : ℕ, 2 * q ^ (2 * (d + 1)) * C_{d+1}(f))`!
   - **Exact Lag-`1` Dominance Tail Bound**:
     `|∑_{3 ∤ r} W_p(r) p_N(r) - Λ * (1 + 2 * q^2 * C_1(f))| ≤ Λ * (2 * q^4 / (1 - q^2))`!
   - **Exact Finite-Ring Wrapped Bridge (`0` infinite series)**:
     `∑_{3 ∤ r} W_p(r) p_N(r) = (Λ / (1 - q^{2 · 3^N})) * ((1 + q^{2 · 3^N}) + ∑_{d=1}^{3^N - 1} (q^{2 d} + q^{2(3^N - d)}) C_d(f))`!
4. **Exact `4^u`-Cycle Shift Identification**:
   For ALL `N ≥ 1` and `u : ZMod (3^N)`, `tFourVec N μ (u + 1) = μ (4 * tFourIter N u.val 0 + 1)`
   (identifying `u ↦ u + 1` in `C_1` directly with Tao's `y ↦ 4 y + 1`!). -/
theorem exact_poisson_parseval_shell_ratio_and_lag_autocorrelation_bridge :
    (∀ (N : ℕ) (p : ℝ) (r : ZMod (3 ^ N)), 0 < p → p < 1 →
      poissonShellWeight N p r = tFourParsevalKernel p (2 * Real.pi * (r.val : ℝ) / ((3 ^ N : ℕ) : ℝ)) ∧
      (p = 1 / 2 →
        let θ := 2 * Real.pi * (r.val : ℝ) / ((3 ^ N : ℕ) : ℝ)
        poissonShellWeight N (1 / 2) r = 15 / (17 - 8 * Real.cos θ) ∧
        (3 / 5 : ℝ) ≤ poissonShellWeight N (1 / 2) r ∧
        poissonShellWeight N (1 / 2) r ≤ 5 / 3 ∧
        (1 < poissonShellWeight N (1 / 2) r ↔ 1 / 4 < Real.cos θ))) ∧
    (∀ (N : ℕ) (p : ℝ) (r : ZMod (3 ^ N)), 0 < p → p < 1 →
      let q := 1 - p
      let lam := 3 * p / (2 - p)
      HasSum (fun d : ℕ => 2 * q ^ (2 * (d + 1)) *
          Real.cos (2 * Real.pi * ((r.val * (d + 1) : ℕ) : ℝ) / ((3 ^ N : ℕ) : ℝ)))
        (poissonShellWeight N p r / lam - 1)) ∧
    (∀ (N : ℕ) (p : ℝ) (f : ZMod (3 ^ N) → ℝ), 1 ≤ N → 0 < p → p < 1 →
      0 < ∑ u : ZMod (3 ^ N), f u ^ 2 →
      (∀ x : ZMod (3 ^ (N - 1)),
        ∑ z ∈ (Finset.univ : Finset (ZMod (3 ^ N))).filter
          (fun z => ((z.val : ℕ) : ZMod (3 ^ (N - 1))) = x), f z = 0) →
      let PR := (Finset.univ : Finset (ZMod (3 ^ N))).filter (fun r => r.val % 3 ≠ 0)
      let q := 1 - p
      let lam := 3 * p / (2 - p)
      (∀ r : ZMod (3 ^ N), r.val % 3 = 0 → dftZMod3 N f r = 0) ∧
      (∑ r ∈ PR, ‖dftZMod3 N f r‖ ^ 2 = (((3 ^ N : ℕ) : ℝ)⁻¹) * ∑ u : ZMod (3 ^ N), f u ^ 2) ∧
      (∑ r ∈ PR, specProb3 N f r = 1) ∧
      (∀ d : ℕ, cycleLagCorr N f d =
        ∑ r ∈ PR, specProb3 N f r * Real.cos (2 * Real.pi * ((r.val * d : ℕ) : ℝ) / ((3 ^ N : ℕ) : ℝ)) ∧
        |cycleLagCorr N f d| ≤ 1) ∧
      HasSum (fun d : ℕ => 2 * q ^ (2 * (d + 1)) * cycleLagCorr N f (d + 1))
        ((∑ r ∈ PR, poissonShellWeight N p r * specProb3 N f r) / lam - 1) ∧
      ∑ r ∈ PR, poissonShellWeight N p r * specProb3 N f r =
        lam * (1 + ∑' d : ℕ, 2 * q ^ (2 * (d + 1)) * cycleLagCorr N f (d + 1)) ∧
      |(∑ r ∈ PR, poissonShellWeight N p r * specProb3 N f r) - lam * (1 + 2 * q ^ 2 * cycleLagCorr N f 1)| ≤
        lam * (2 * q ^ 4 / (1 - q ^ 2)) ∧
      ∑ r ∈ PR, poissonShellWeight N p r * specProb3 N f r =
        (lam / (1 - q ^ (2 * 3 ^ N))) *
          ((1 + q ^ (2 * 3 ^ N)) +
            ∑ d ∈ Finset.Ico 1 (3 ^ N), (q ^ (2 * d) + q ^ (2 * (3 ^ N - d))) * cycleLagCorr N f d)) ∧
    (∀ (N : ℕ) (μ : ZMod (3 ^ N) → ℝ) (u : ZMod (3 ^ N)),
      tFourVec N μ (u + 1) = μ (4 * tFourIter N u.val 0 + 1)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- §2.1: Trigonometric form & critical p = 1/2 cone!
    intro N p r hp0 hp1
    have hnum : (3 * p / (2 - p)) * (1 - (1 - p) ^ 4) = 3 * p ^ 2 * (1 + (1 - p) ^ 2) := by
      have h2 : 2 - p ≠ 0 := by linarith
      field_simp [h2]; ring
    have htrig : poissonShellWeight N p r =
        tFourParsevalKernel p (2 * Real.pi * (r.val : ℝ) / ((3 ^ N : ℕ) : ℝ)) := by
      unfold poissonShellWeight tFourParsevalKernel
      rw [norm_one_sub_a_e3_sq_w16 N ((1 - p) ^ 2) r, ← mul_div_assoc, hnum]
      congr 2; ring
    refine ⟨htrig, fun hp_half => ?_⟩
    subst hp_half
    intro θ
    have hW12 : poissonShellWeight N (1 / 2) r = 15 / (17 - 8 * Real.cos θ) := by
      rw [htrig]; unfold tFourParsevalKernel; dsimp only [θ]
      have hcos : -1 ≤ Real.cos θ ∧ Real.cos θ ≤ 1 := ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩
      have hd1 : 1 - 2 * (1 - (1 / 2 : ℝ)) ^ 2 * Real.cos θ + (1 - (1 / 2 : ℝ)) ^ 4 ≠ 0 := by nlinarith
      have hd2 : 17 - 8 * Real.cos θ ≠ 0 := by linarith
      field_simp [hd1, hd2]; ring
    have hcos : -1 ≤ Real.cos θ ∧ Real.cos θ ≤ 1 := ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩
    have hden_pos : 0 < 17 - 8 * Real.cos θ := by linarith
    refine ⟨hW12, ?_, ?_, ?_⟩
    · rw [hW12, le_div_iff₀ hden_pos]; linarith
    · rw [hW12, div_le_iff₀ hden_pos]; linarith
    · rw [hW12, lt_div_iff₀ hden_pos]; constructor <;> intro h <;> linarith
  · -- §2.2: Exact pointwise Poisson HasSum!
    intro N p r hp0 hp1 q lam
    have hlam_pos : 0 < lam := div_pos (by linarith) (by linarith)
    have hdiv : poissonShellWeight N p r / lam - 1 =
        (1 - (q ^ 2) ^ 2) / ‖1 - (((q ^ 2 : ℝ) : ℂ)) * e3 N (-r)‖ ^ 2 - 1 := by
      unfold poissonShellWeight; dsimp only [q, lam]
      rw [mul_div_cancel_left₀ _ hlam_pos.ne']
      congr 3; ring
    rw [hdiv]
    have hhs := poisson_kernel_hasSum_w16 N (a := q ^ 2) (by positivity) (by dsimp only [q]; nlinarith) r
    exact hhs.congr_fun fun d => by rw [← pow_mul]
  · -- §2.3: Exact Physical-to-Fourier Poisson–Parseval Bridge!
    intro N p f hN hp0 hp1 hf_pos hproj PR q lam
    have hq_nn : 0 ≤ q := by dsimp only [q]; linarith
    have hq_lt1 : q < 1 := by dsimp only [q]; linarith
    have hlam_pos : 0 < lam := div_pos (by linarith) (by linarith)
    have hzero := dftZMod3_zero_on_three_dvd_of_proj_zero_w16 hN f hproj
    have hMpos : (0 : ℝ) < ((3 ^ N : ℕ) : ℝ) := by positivity
    -- Parseval & lag-d Wiener-Khinchin restricted to PR!
    have hWK_PR : ∀ d : ℕ,
        ∑ r ∈ PR, ‖dftZMod3 N f r‖ ^ 2 *
          Real.cos (2 * Real.pi * ((r.val * d : ℕ) : ℝ) / ((3 ^ N : ℕ) : ℝ)) =
        (((3 ^ N : ℕ) : ℝ)⁻¹) * ∑ u : ZMod (3 ^ N), f u * f (u + (d : ZMod (3 ^ N))) := by
      intro d
      rw [← wiener_khinchin_zmod3_w16 N f d]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun r _ hr => ?_
      have hr0 : r.val % 3 = 0 := by
        simp only [PR, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, not_not] at hr; exact hr
      rw [hzero r hr0, norm_zero, zero_pow (by decide), zero_mul]
    have hPars : ∑ r ∈ PR, ‖dftZMod3 N f r‖ ^ 2 = (((3 ^ N : ℕ) : ℝ)⁻¹) * ∑ u : ZMod (3 ^ N), f u ^ 2 := by
      have h0 := hWK_PR 0
      simp only [mul_zero, Nat.cast_zero, zero_div, Real.cos_zero, mul_one, add_zero, ← sq] at h0
      exact h0
    have hPars_pos : 0 < ∑ r ∈ PR, ‖dftZMod3 N f r‖ ^ 2 := by rw [hPars]; positivity
    have hpN_sum : ∑ r ∈ PR, specProb3 N f r = 1 := by
      unfold specProb3; rw [← Finset.sum_div]; exact div_self hPars_pos.ne'
    have hpN_nn : ∀ r : ZMod (3 ^ N), 0 ≤ specProb3 N f r := fun r => by
      unfold specProb3; exact div_nonneg (sq_nonneg _) hPars_pos.le
    have hCd : ∀ d : ℕ, cycleLagCorr N f d =
        ∑ r ∈ PR, specProb3 N f r * Real.cos (2 * Real.pi * ((r.val * d : ℕ) : ℝ) / ((3 ^ N : ℕ) : ℝ)) ∧
        |cycleLagCorr N f d| ≤ 1 := by
      intro d
      have heq : cycleLagCorr N f d =
          ∑ r ∈ PR, specProb3 N f r * Real.cos (2 * Real.pi * ((r.val * d : ℕ) : ℝ) / ((3 ^ N : ℕ) : ℝ)) := by
        unfold cycleLagCorr specProb3
        have h1 : ∑ r ∈ PR, (‖dftZMod3 N f r‖ ^ 2 / ∑ s ∈ PR, ‖dftZMod3 N f s‖ ^ 2) *
              Real.cos (2 * Real.pi * ((r.val * d : ℕ) : ℝ) / ((3 ^ N : ℕ) : ℝ)) =
            (∑ r ∈ PR, ‖dftZMod3 N f r‖ ^ 2 *
              Real.cos (2 * Real.pi * ((r.val * d : ℕ) : ℝ) / ((3 ^ N : ℕ) : ℝ))) /
            (∑ s ∈ PR, ‖dftZMod3 N f s‖ ^ 2) := by
          rw [Finset.sum_div]; exact Finset.sum_congr rfl fun r _ => by ring
        rw [h1, hWK_PR d, hPars, mul_div_mul_left _ _ (inv_ne_zero hMpos.ne')]
      refine ⟨heq, ?_⟩
      rw [heq]
      calc |∑ r ∈ PR, specProb3 N f r * Real.cos (2 * Real.pi * ((r.val * d : ℕ) : ℝ) / ((3 ^ N : ℕ) : ℝ))|
          ≤ ∑ r ∈ PR, |specProb3 N f r * Real.cos (2 * Real.pi * ((r.val * d : ℕ) : ℝ) / ((3 ^ N : ℕ) : ℝ))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ r ∈ PR, specProb3 N f r := by
            refine Finset.sum_le_sum fun r _ => ?_
            rw [abs_mul, abs_of_nonneg (hpN_nn r)]
            exact mul_le_of_le_one_right (hpN_nn r) (Real.abs_cos_le_one _)
        _ = 1 := hpN_sum
    -- Exact HasSum bridge by finite sum over PR!
    have hHS_each : ∀ r ∈ PR, HasSum
        (fun d : ℕ => specProb3 N f r * (2 * q ^ (2 * (d + 1)) *
          Real.cos (2 * Real.pi * ((r.val * (d + 1) : ℕ) : ℝ) / ((3 ^ N : ℕ) : ℝ))))
        (specProb3 N f r * (poissonShellWeight N p r / lam - 1)) := by
      intro r _
      have h1 := poisson_kernel_hasSum_w16 N (a := q ^ 2) (by positivity) (by nlinarith) r
      have hdiv : poissonShellWeight N p r / lam - 1 =
          (1 - (q ^ 2) ^ 2) / ‖1 - (((q ^ 2 : ℝ) : ℂ)) * e3 N (-r)‖ ^ 2 - 1 := by
        unfold poissonShellWeight; dsimp only [q, lam]
        rw [mul_div_cancel_left₀ _ hlam_pos.ne']; congr 3; ring
      rw [← hdiv] at h1
      exact (h1.congr_fun fun d => by rw [← pow_mul]).mul_left (specProb3 N f r)
    have hHS_sum := hasSum_finset_sum_w16 PR _ _ hHS_each
    have hHS_lhs : (fun d : ℕ => ∑ r ∈ PR, specProb3 N f r * (2 * q ^ (2 * (d + 1)) *
          Real.cos (2 * Real.pi * ((r.val * (d + 1) : ℕ) : ℝ) / ((3 ^ N : ℕ) : ℝ)))) =
        (fun d : ℕ => 2 * q ^ (2 * (d + 1)) * cycleLagCorr N f (d + 1)) := by
      funext d
      rw [(hCd (d + 1)).1, Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ => by ring
    have hHS_rhs : ∑ r ∈ PR, specProb3 N f r * (poissonShellWeight N p r / lam - 1) =
        (∑ r ∈ PR, poissonShellWeight N p r * specProb3 N f r) / lam - 1 := by
      have h1 : ∑ r ∈ PR, specProb3 N f r * (poissonShellWeight N p r / lam - 1) =
          (∑ r ∈ PR, poissonShellWeight N p r * specProb3 N f r / lam) - ∑ r ∈ PR, specProb3 N f r := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun r _ => by ring
      rw [h1, ← Finset.sum_div, hpN_sum]
    rw [hHS_lhs, hHS_rhs] at hHS_sum
    have htsum_eq : ∑ r ∈ PR, poissonShellWeight N p r * specProb3 N f r =
        lam * (1 + ∑' d : ℕ, 2 * q ^ (2 * (d + 1)) * cycleLagCorr N f (d + 1)) := by
      rw [hHS_sum.tsum_eq]; field_simp [hlam_pos.ne']; ring
    -- Exact lag-1 dominance tail bound!
    have htail_bound : |(∑ r ∈ PR, poissonShellWeight N p r * specProb3 N f r) -
          lam * (1 + 2 * q ^ 2 * cycleLagCorr N f 1)| ≤ lam * (2 * q ^ 4 / (1 - q ^ 2)) := by
      have hshift_hs : HasSum (fun d : ℕ => 2 * q ^ (2 * (d + 2)) * cycleLagCorr N f (d + 2))
          ((∑ r ∈ PR, poissonShellWeight N p r * specProb3 N f r) / lam - 1 - 2 * q ^ 2 * cycleLagCorr N f 1) := by
        have h1 := (hasSum_nat_add_iff' 1).mpr hHS_sum
        simp only [Finset.sum_range_one, zero_add, mul_one] at h1
        exact h1.congr_fun fun d => by ring_nf
      have hdom_hs : HasSum (fun d : ℕ => 2 * q ^ (2 * (d + 2))) (2 * q ^ 4 / (1 - q ^ 2)) := by
        have hgeom := hasSum_geometric_of_norm_lt_one (ξ := q ^ 2) (by rw [Real.norm_of_nonneg (by positivity)]; nlinarith)
        have hm := hgeom.mul_left (2 * q ^ 4)
        have heq : 2 * q ^ 4 * (1 - q ^ 2)⁻¹ = 2 * q ^ 4 / (1 - q ^ 2) := by ring
        rw [heq] at hm
        exact hm.congr_fun fun d => by
          rw [← pow_mul, mul_assoc, ← pow_add]; congr 2; ring
      have habs_le : ∀ d : ℕ, |2 * q ^ (2 * (d + 2)) * cycleLagCorr N f (d + 2)| ≤ 2 * q ^ (2 * (d + 2)) := by
        intro d
        rw [abs_mul, abs_of_nonneg (by positivity)]
        exact mul_le_of_le_one_right (by positivity) (hCd (d + 2)).2
      have hle_sum : |(∑ r ∈ PR, poissonShellWeight N p r * specProb3 N f r) / lam - 1 -
            2 * q ^ 2 * cycleLagCorr N f 1| ≤ 2 * q ^ 4 / (1 - q ^ 2) := by
        refine abs_le.mpr ⟨?_, ?_⟩
        · exact hasSum_le (fun d => (abs_le.mp (habs_le d)).1) hdom_hs.neg hshift_hs
        · exact hasSum_le (fun d => (abs_le.mp (habs_le d)).2) hshift_hs hdom_hs
      have hfac : (∑ r ∈ PR, poissonShellWeight N p r * specProb3 N f r) -
            lam * (1 + 2 * q ^ 2 * cycleLagCorr N f 1) =
          lam * ((∑ r ∈ PR, poissonShellWeight N p r * specProb3 N f r) / lam - 1 -
            2 * q ^ 2 * cycleLagCorr N f 1) := by field_simp [hlam_pos.ne']; ring
      rw [hfac, abs_mul, abs_of_pos hlam_pos]
      exact mul_le_mul_of_nonneg_left hle_sum hlam_pos.le
    -- Exact finite-ring wrapped bridge!
    have hwrap : ∑ r ∈ PR, poissonShellWeight N p r * specProb3 N f r =
        (lam / (1 - q ^ (2 * 3 ^ N))) *
          ((1 + q ^ (2 * 3 ^ N)) +
            ∑ d ∈ Finset.Ico 1 (3 ^ N), (q ^ (2 * d) + q ^ (2 * (3 ^ N - d))) * cycleLagCorr N f d) := by
      have hterm : ∀ r ∈ PR, poissonShellWeight N p r * specProb3 N f r =
          (lam / (1 - q ^ (2 * 3 ^ N))) *
            ((1 + q ^ (2 * 3 ^ N)) * specProb3 N f r +
              ∑ d ∈ Finset.Ico 1 (3 ^ N),
                (q ^ (2 * d) + q ^ (2 * (3 ^ N - d))) *
                  (specProb3 N f r * Real.cos (2 * Real.pi * ((r.val * d : ℕ) : ℝ) / ((3 ^ N : ℕ) : ℝ)))) := by
        intro r _
        have hw := poisson_kernel_finite_wrap_w16 N (a := q ^ 2) (by positivity) (by nlinarith) r
        have hq4 : (q ^ 2) ^ 2 = (1 - p) ^ 4 := by dsimp only [q]; ring
        have hq2M : (q ^ 2) ^ (3 ^ N) = q ^ (2 * 3 ^ N) := by rw [← pow_mul]
        have hW : poissonShellWeight N p r = lam * ((1 - (q ^ 2) ^ 2) / ‖1 - (((q ^ 2 : ℝ) : ℂ)) * e3 N (-r)‖ ^ 2) := by
          unfold poissonShellWeight; dsimp only [q, lam]; rw [hq4]
        rw [hW, hw, hq2M]
        have hcon : ∑ d ∈ Finset.Ico 1 (3 ^ N),
              ((q ^ 2) ^ d + (q ^ 2) ^ (3 ^ N - d)) *
                Real.cos (2 * Real.pi * ((r.val * d : ℕ) : ℝ) / ((3 ^ N : ℕ) : ℝ)) =
            ∑ d ∈ Finset.Ico 1 (3 ^ N),
              (q ^ (2 * d) + q ^ (2 * (3 ^ N - d))) *
                Real.cos (2 * Real.pi * ((r.val * d : ℕ) : ℝ) / ((3 ^ N : ℕ) : ℝ)) :=
          Finset.sum_congr rfl fun d _ => by rw [← pow_mul, ← pow_mul]
        rw [hcon]
        have hdist : (∑ d ∈ Finset.Ico 1 (3 ^ N),
              (q ^ (2 * d) + q ^ (2 * (3 ^ N - d))) *
                Real.cos (2 * Real.pi * ((r.val * d : ℕ) : ℝ) / ((3 ^ N : ℕ) : ℝ))) * specProb3 N f r =
            ∑ d ∈ Finset.Ico 1 (3 ^ N),
              (q ^ (2 * d) + q ^ (2 * (3 ^ N - d))) *
                (specProb3 N f r * Real.cos (2 * Real.pi * ((r.val * d : ℕ) : ℝ) / ((3 ^ N : ℕ) : ℝ))) := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun d _ => by ring
        have h1 : lam * (((1 + q ^ (2 * 3 ^ N)) + ∑ d ∈ Finset.Ico 1 (3 ^ N),
              (q ^ (2 * d) + q ^ (2 * (3 ^ N - d))) *
                Real.cos (2 * Real.pi * ((r.val * d : ℕ) : ℝ) / ((3 ^ N : ℕ) : ℝ))) / (1 - q ^ (2 * 3 ^ N))) *
              specProb3 N f r =
            (lam / (1 - q ^ (2 * 3 ^ N))) * ((1 + q ^ (2 * 3 ^ N)) * specProb3 N f r +
              (∑ d ∈ Finset.Ico 1 (3 ^ N), (q ^ (2 * d) + q ^ (2 * (3 ^ N - d))) *
                Real.cos (2 * Real.pi * ((r.val * d : ℕ) : ℝ) / ((3 ^ N : ℕ) : ℝ))) * specProb3 N f r) := by ring
        rw [h1, hdist]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
        hpN_sum, mul_one, Finset.sum_comm]
      congr 2
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [← Finset.mul_sum, (hCd d).1]
    exact ⟨hzero, hPars, hpN_sum, hCd, hHS_sum, htsum_eq, htail_bound, hwrap⟩
  · -- §2.4: Exact 4^u-cycle shift identification!
    intro N μ u
    unfold tFourVec
    congr 1
    have hspec := tFourIter_eq_fourPowMod_div3_and_full_cycle N
    have hper : ∀ k : ℕ, tFourIter N (k + 3 ^ N) 0 = tFourIter N k 0 := by
      intro k
      induction k with
      | zero => rw [zero_add]; exact hspec.2.2
      | succ n ih => dsimp only [tFourIter]; rw [Nat.succ_add, tFourIter, ih]
    have hmod_per : ∀ k : ℕ, tFourIter N (k % 3 ^ N) 0 = tFourIter N k 0 := by
      intro k
      have hrec : ∀ q : ℕ, tFourIter N (k % 3 ^ N + q * 3 ^ N) 0 = tFourIter N (k % 3 ^ N) 0 := fun q => by
        induction q with
        | zero => simp
        | succ m ih => rw [Nat.succ_mul, ← add_assoc, hper, ih]
      have hd := Nat.div_add_mod k (3 ^ N)
      conv_rhs => rw [← hd, mul_comm, add_comm]
      exact (hrec (k / 3 ^ N)).symm
    have hval : (u + 1).val = (u.val + 1) % 3 ^ N := by
      have hc : u + 1 = ((u.val + 1 : ℕ) : ZMod (3 ^ N)) := by
        push_cast; rw [ZMod.natCast_zmod_val]
      rw [hc, ZMod.val_natCast]
    rw [hval, hmod_per]; rfl

-- ============================================================================
-- §3. `[KI1]` + `[KJ1B]` EXACT `0.00` MOD-`3` MARTINGALE CANCELLATION,
--     TELESCOPING OF `C_1(N)`, UNIVERSAL LAG-`d` ZERO-CLASS LAW, & CONCRETE
--     INSTANTIATION ON TAO'S ACTUAL `syrMeasure`
-- ============================================================================

/-- Tao's full normalized `3`-adic Syracuse density `h_N(y) = 3^N · μ_N(y)` on `ZMod (3^N)`. -/
noncomputable def taoFullDens (N : ℕ) (y : ZMod (3 ^ N)) : ℝ :=
  ((3 ^ N : ℕ) : ℝ) * syrMeasure N y

/-- `1`-step coarse pullback of `hPrev : ZMod (3^(N-1)) → ℝ` to `ZMod (3^N)`. -/
def coarseLift3 (N : ℕ) (hPrev : ZMod (3 ^ (N - 1)) → ℝ) (y : ZMod (3 ^ N)) : ℝ :=
  hPrev ((y.val : ℕ) : ZMod (3 ^ (N - 1)))

/-- `1`-step martingale shell increment `δ(y) = hN(y) - hPrev(y mod 3^(N-1))` on `ZMod (3^N)`. -/
def shellMartDiff3 (N : ℕ) (hN : ZMod (3 ^ N) → ℝ) (hPrev : ZMod (3 ^ (N - 1)) → ℝ)
    (y : ZMod (3 ^ N)) : ℝ :=
  hN y - coarseLift3 N hPrev y

/-- `y ≡ 1 (mod 3)` normalized cross-correlation `R_N = E_{y ≡ 1}[h(y) h(4y + 1)]` on `ZMod (3^N)`. -/
noncomputable def modOneCrossCorr3 (N : ℕ) (h : ZMod (3 ^ N) → ℝ) : ℝ :=
  (((3 ^ (N - 1) : ℕ) : ℝ)⁻¹) *
    ∑ y ∈ (Finset.univ : Finset (ZMod (3 ^ N))).filter (fun y => y.val % 3 = 1),
      h y * h (4 * y + 1)

private theorem tFourIter_val_mod3_w16 {N : ℕ} (hN : 1 ≤ N) (d : ℕ) (y : ZMod (3 ^ N)) :
    (tFourIter N d y).val % 3 = (y.val + d) % 3 := by
  have h3dvd : 3 ∣ 3 ^ N := by
    rw [show N = (N - 1) + 1 by omega, pow_succ']; exact dvd_mul_right 3 _
  induction d with
  | zero => simp [tFourIter]
  | succ k ih =>
      dsimp only [tFourIter]
      set u := tFourIter N k y
      have hc : 4 * u + 1 = ((4 * u.val + 1 : ℕ) : ZMod (3 ^ N)) := by
        push_cast; rw [ZMod.natCast_zmod_val]
      rw [hc, ZMod.val_natCast, Nat.mod_mod_of_dvd _ h3dvd]
      have h4 : (4 * u.val + 1) % 3 = (u.val % 3 + 1) % 3 := by omega
      rw [h4, ih, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]

private theorem zmod_mod3_proj_w16 {N : ℕ} (hN : 2 ≤ N) (y : ZMod (3 ^ N)) :
    (((y.val : ℕ) : ZMod (3 ^ (N - 1)))).val % 3 = y.val % 3 := by
  have h3dvd : 3 ∣ 3 ^ (N - 1) := by
    rw [show N - 1 = (N - 2) + 1 by omega, pow_succ']; exact dvd_mul_right 3 _
  rw [ZMod.val_natCast, Nat.mod_mod_of_dvd _ h3dvd]

private theorem taoFullDens_props_w16 (N : ℕ) (hN : 1 ≤ N) :
    (∀ y : ZMod (3 ^ N), y.val % 3 = 0 → taoFullDens N y = 0) ∧
    (∀ x : ZMod (3 ^ (N - 1)),
      (1 / 3 : ℝ) * ∑ j : Fin 3,
        taoFullDens N (((x.val + j.val * 3 ^ (N - 1) : ℕ) : ZMod (3 ^ N))) = taoFullDens (N - 1) x) := by
  cases N with
  | zero => omega
  | succ m =>
    simp only [Nat.add_sub_cancel]
    refine ⟨?_, ?_⟩
    · intro y hy
      unfold taoFullDens
      have hdvd : (3 : ZMod (3 ^ (m + 1))) ∣ y := by
        refine ⟨((y.val / 3 : ℕ) : ZMod (3 ^ (m + 1))), ?_⟩
        apply ZMod.val_injective
        have hc : (3 : ZMod (3 ^ (m + 1))) * ((y.val / 3 : ℕ) : ZMod (3 ^ (m + 1))) =
            ((3 * (y.val / 3) : ℕ) : ZMod (3 ^ (m + 1))) := by push_cast; rfl
        rw [hc, ZMod.val_natCast, show 3 * (y.val / 3) = y.val by omega, Nat.mod_eq_of_lt y.val_lt]
      rw [syrMeasure_zero_of_three_dvd (Nat.succ_pos m) hdvd, mul_zero]
    · intro x
      unfold taoFullDens
      rw [← Finset.mul_sum]
      have hproj := syrMeasure_proj_eq m x
      have hfib_sum : ∑ j : Fin 3, syrMeasure (m + 1) (((x.val + j.val * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1)))) =
          syrMeasure m x := by
        rw [← hproj]
        refine Finset.sum_nbij (fun j : Fin 3 => ((x.val + j.val * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1))))
          ?_ ?_ ?_ ?_
        · intro j _
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rw [map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero,
            ZMod.natCast_zmod_val]
        · intro j1 _ j2 _ heq
          have hxlt : x.val < 3 ^ m := x.val_lt
          have hlt1 : x.val + j1.val * 3 ^ m < 3 ^ (m + 1) := by
            have := j1.isLt; rw [pow_succ' 3 m]; nlinarith
          have hlt2 : x.val + j2.val * 3 ^ m < 3 ^ (m + 1) := by
            have := j2.isLt; rw [pow_succ' 3 m]; nlinarith
          have hv := congrArg ZMod.val heq
          dsimp only at hv
          rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hv
          have h3pos : 0 < 3 ^ m := by positivity
          have hj_eq : j1.val = j2.val := Nat.eq_of_mul_eq_mul_right h3pos (by omega)
          exact Fin.ext hj_eq
        · intro z hz
          have hpx : projThree m z = x := (Finset.mem_filter.mp (Finset.mem_coe.mp hz)).2
          have hmod : z.val % 3 ^ m = x.val := by
            have h1 : projThree m z = ((z.val : ℕ) : ZMod (3 ^ m)) := by
              conv_lhs => rw [← ZMod.natCast_zmod_val z]
              rw [map_natCast]
            rw [h1] at hpx
            have hv := congrArg ZMod.val hpx
            rwa [ZMod.val_natCast] at hv
          have hq_lt : z.val / 3 ^ m < 3 :=
            Nat.div_lt_of_lt_mul (by rw [← pow_succ 3 m]; exact z.val_lt)
          refine ⟨⟨z.val / 3 ^ m, hq_lt⟩, Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
          dsimp only
          apply ZMod.val_injective
          have hdiv := Nat.div_add_mod z.val (3 ^ m)
          have hrec : x.val + z.val / 3 ^ m * 3 ^ m = z.val := by
            rw [← hmod, mul_comm, add_comm]; exact hdiv
          rw [hrec, ZMod.natCast_zmod_val]
        · intro _ _; rfl
      change (1 / 3 : ℝ) * (((3 ^ (m + 1) : ℕ) : ℝ) *
          ∑ j : Fin 3, syrMeasure (m + 1) (((x.val + j.val * 3 ^ m : ℕ) : ZMod (3 ^ (m + 1))))) =
        ((3 ^ m : ℕ) : ℝ) * syrMeasure m x
      rw [hfib_sum]
      have h3p : ((3 ^ (m + 1) : ℕ) : ℝ) = 3 * ((3 ^ m : ℕ) : ℝ) := by
        rw [pow_succ']; push_cast; ring
      rw [h3p]; ring

/-- **EXACT `0.00` MOD-`3` MARTINGALE CANCELLATION, TELESCOPING OF `C_1(N)`, UNIVERSAL LAG-`d` ZERO-CLASS LAW, & CONCRETE INSTANTIATION ON TAO'S ACTUAL `syrMeasure` (`[KI1]` + `[KJ1B]`)**:
1. **Universal `∀ N ≥ 2` Mod-`3` Cancellation & Telescoping Identity**:
   For ANY `hN : ZMod (3^N) → ℝ` and `hPrev : ZMod (3^(N-1)) → ℝ` vanishing on `3 ∣ y` and
   obeying the `1`-step martingale condition:
   - **Exact Pointwise Zero-Annihilation**: `∀ y : ZMod (3^N)`, `y.val % 3 = 0 ∨ y.val % 3 = 2 → δ(y) · δ(4 y + 1) = 0`;
   - **Exact Telescoping Identity**:
     `(((3 ^ N : ℕ) : ℝ)⁻¹) * ∑ y, δ(y) · δ(4 y + 1) = (1 / 3 : ℝ) * (modOneCrossCorr3 N hN - modOneCrossCorr3 (N - 1) hPrev)`!
2. **Universal Lag-`d` Mod-`3` Zero-Class Law (`∀ N ≥ 1, ∀ d : ℕ`)**:
   - `(tFourIter N d y).val % 3 = (y.val + d) % 3`, so for ANY `δ : ZMod (3^N) → ℝ` vanishing on `3 ∣ u`,
     `y.val % 3 = 0 ∨ (y.val + d) % 3 = 0 → δ y * δ (tFourIter N d y) = 0`!
3. **Unconditional Concrete Instantiation on Tao's Actual Syracuse Density `taoFullDens N y = 3^N · syrMeasure N y` (`∀ N ≥ 2`)**:
   - Exact pointwise annihilation on `y ≡ 0, 2 (mod 3)`, exact telescoping `E[δ_N(y) δ_N(4y+1)] = (1/3) (R_N - R_{N-1})`,
     AND exact multi-step telescoping `∑_{k = 0}^{K - 1} E[δ_{N_0 + 1 + k}(y) δ_{N_0 + 1 + k}(4y+1)] = (1/3) (R_{N_0 + K} - R_{N_0})` (`∀ N_0 ≥ 1, ∀ K : ℕ`)! -/
theorem exact_mod_three_martingale_cancellation_telescoping_and_lag_d_zero_classes :
    (∀ (N : ℕ), 2 ≤ N → ∀ (fN : ZMod (3 ^ N) → ℝ) (fPrev : ZMod (3 ^ (N - 1)) → ℝ),
      (∀ y : ZMod (3 ^ N), y.val % 3 = 0 → fN y = 0) →
      (∀ x : ZMod (3 ^ (N - 1)), x.val % 3 = 0 → fPrev x = 0) →
      (∀ x : ZMod (3 ^ (N - 1)),
        (1 / 3 : ℝ) * ∑ j : Fin 3, fN (((x.val + j.val * 3 ^ (N - 1) : ℕ) : ZMod (3 ^ N))) = fPrev x) →
      let δ := shellMartDiff3 N fN fPrev
      (∀ y : ZMod (3 ^ N), y.val % 3 = 0 ∨ y.val % 3 = 2 → δ y * δ (4 * y + 1) = 0) ∧
      (((3 ^ N : ℕ) : ℝ)⁻¹) * ∑ y : ZMod (3 ^ N), δ y * δ (4 * y + 1) =
        (1 / 3 : ℝ) * (modOneCrossCorr3 N fN - modOneCrossCorr3 (N - 1) fPrev)) ∧
    (∀ (N d : ℕ), 1 ≤ N →
      (∀ y : ZMod (3 ^ N), (tFourIter N d y).val % 3 = (y.val + d) % 3) ∧
      (∀ (δ : ZMod (3 ^ N) → ℝ), (∀ u : ZMod (3 ^ N), u.val % 3 = 0 → δ u = 0) →
        ∀ y : ZMod (3 ^ N), y.val % 3 = 0 ∨ (y.val + d) % 3 = 0 → δ y * δ (tFourIter N d y) = 0)) ∧
    (∀ (N : ℕ), 2 ≤ N →
      let δ := shellMartDiff3 N (taoFullDens N) (taoFullDens (N - 1))
      (∀ y : ZMod (3 ^ N), y.val % 3 = 0 ∨ y.val % 3 = 2 → δ y * δ (4 * y + 1) = 0) ∧
      (((3 ^ N : ℕ) : ℝ)⁻¹) * ∑ y : ZMod (3 ^ N), δ y * δ (4 * y + 1) =
        (1 / 3 : ℝ) * (modOneCrossCorr3 N (taoFullDens N) - modOneCrossCorr3 (N - 1) (taoFullDens (N - 1)))) ∧
    (∀ (N0 K : ℕ), 1 ≤ N0 →
      ∑ k ∈ Finset.range K,
        (((3 ^ (N0 + k + 1) : ℕ) : ℝ)⁻¹) *
          ∑ y : ZMod (3 ^ (N0 + k + 1)),
            shellMartDiff3 (N0 + k + 1) (taoFullDens (N0 + k + 1)) (taoFullDens (N0 + k)) y *
              shellMartDiff3 (N0 + k + 1) (taoFullDens (N0 + k + 1)) (taoFullDens (N0 + k)) (4 * y + 1) =
        (1 / 3 : ℝ) * (modOneCrossCorr3 (N0 + K) (taoFullDens (N0 + K)) -
          modOneCrossCorr3 N0 (taoFullDens N0))) := by
  have hmain : ∀ (N : ℕ), 2 ≤ N → ∀ (fN : ZMod (3 ^ N) → ℝ) (fPrev : ZMod (3 ^ (N - 1)) → ℝ),
      (∀ y : ZMod (3 ^ N), y.val % 3 = 0 → fN y = 0) →
      (∀ x : ZMod (3 ^ (N - 1)), x.val % 3 = 0 → fPrev x = 0) →
      (∀ x : ZMod (3 ^ (N - 1)),
        (1 / 3 : ℝ) * ∑ j : Fin 3, fN (((x.val + j.val * 3 ^ (N - 1) : ℕ) : ZMod (3 ^ N))) = fPrev x) →
      let δ := shellMartDiff3 N fN fPrev
      (∀ y : ZMod (3 ^ N), y.val % 3 = 0 ∨ y.val % 3 = 2 → δ y * δ (4 * y + 1) = 0) ∧
      (((3 ^ N : ℕ) : ℝ)⁻¹) * ∑ y : ZMod (3 ^ N), δ y * δ (4 * y + 1) =
        (1 / 3 : ℝ) * (modOneCrossCorr3 N fN - modOneCrossCorr3 (N - 1) fPrev) := by
    intro N hN fN fPrev hfN0 hfP0 hmart δ
    have hδ0 : ∀ u : ZMod (3 ^ N), u.val % 3 = 0 → δ u = 0 := by
      intro u hu
      dsimp only [δ]; unfold shellMartDiff3 coarseLift3
      rw [hfN0 u hu, hfP0 _ (by rw [zmod_mod3_proj_w16 hN u]; exact hu), sub_self]
    have hkill : ∀ y : ZMod (3 ^ N), y.val % 3 = 0 ∨ y.val % 3 = 2 → δ y * δ (4 * y + 1) = 0 := by
      intro y hy
      rcases hy with h0 | h2
      · rw [hδ0 y h0, zero_mul]
      · have h41 : (4 * y + 1).val % 3 = 0 := by
          have h1 := tFourIter_val_mod3_w16 (by omega : 1 ≤ N) 1 y
          dsimp only [tFourIter] at h1; omega
        rw [hδ0 (4 * y + 1) h41, mul_zero]
    refine ⟨hkill, ?_⟩
    -- Restrict sum over ZMod (3^N) to y.val % 3 = 1!
    have hres : ∑ y : ZMod (3 ^ N), δ y * δ (4 * y + 1) =
        ∑ y ∈ (Finset.univ : Finset (ZMod (3 ^ N))).filter (fun y => y.val % 3 = 1),
          δ y * δ (4 * y + 1) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun y _ hy => ?_
      have hne1 : y.val % 3 ≠ 1 := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy; exact hy
      exact hkill y (by omega)
    rw [hres]
    -- Reindex {y : ZMod (3^N) | y % 3 = 1} by (x : {ZMod (3^(N-1)) | x % 3 = 1}) × (j : Fin 3)!
    let X1 := (Finset.univ : Finset (ZMod (3 ^ (N - 1)))).filter (fun x => x.val % 3 = 1)
    let Y1 := (Finset.univ : Finset (ZMod (3 ^ N))).filter (fun y => y.val % 3 = 1)
    have hpow : 3 ^ N = 3 * 3 ^ (N - 1) := by
      conv_lhs => rw [show N = (N - 1) + 1 by omega, pow_succ']
    have h3dvd_prev : 3 ∣ 3 ^ (N - 1) := by
      rw [show N - 1 = (N - 2) + 1 by omega, pow_succ']; exact dvd_mul_right 3 _
    have hmod3_step : ∀ a b : ℕ, (a + b * 3 ^ (N - 1)) % 3 = a % 3 := fun a b => by
      obtain ⟨k, hk⟩ := h3dvd_prev
      rw [hk, show a + b * (3 * k) = a + 3 * (b * k) by ring, Nat.add_mul_mod_self_left]
    have hbij : ∑ y ∈ Y1, δ y * δ (4 * y + 1) =
        ∑ x ∈ X1, ∑ j : Fin 3,
          δ (((x.val + j.val * 3 ^ (N - 1) : ℕ) : ZMod (3 ^ N))) *
            δ (4 * (((x.val + j.val * 3 ^ (N - 1) : ℕ) : ZMod (3 ^ N))) + 1) := by
      rw [← Finset.sum_product']
      symm
      refine Finset.sum_nbij (fun p : ZMod (3 ^ (N - 1)) × Fin 3 =>
          ((p.1.val + p.2.val * 3 ^ (N - 1) : ℕ) : ZMod (3 ^ N))) ?_ ?_ ?_ ?_
      · intro p hp
        have hx1 : p.1.val % 3 = 1 := (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
        have hlt : p.1.val + p.2.val * 3 ^ (N - 1) < 3 ^ N := by
          have := p.1.val_lt; have := p.2.isLt; nlinarith
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, hmod3_step, hx1]
      · intro p1 hp1 p2 hp2 heq
        have hlt1 : p1.1.val + p1.2.val * 3 ^ (N - 1) < 3 ^ N := by
          have := p1.1.val_lt; have := p1.2.isLt; nlinarith
        have hlt2 : p2.1.val + p2.2.val * 3 ^ (N - 1) < 3 ^ N := by
          have := p2.1.val_lt; have := p2.2.isLt; nlinarith
        have hv := congrArg ZMod.val heq
        dsimp only at hv
        rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hv
        have hx_eq : p1.1.val = p2.1.val := by
          have hmod := congrArg (fun n => n % 3 ^ (N - 1)) hv
          rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
            Nat.mod_eq_of_lt p1.1.val_lt, Nat.mod_eq_of_lt p2.1.val_lt] at hmod
          exact hmod
        have hj_eq : p1.2.val = p2.2.val :=
          Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 3 ^ (N - 1)) (by omega)
        exact Prod.ext (ZMod.val_injective _ hx_eq) (Fin.ext hj_eq)
      · intro y hy
        have hy1 : y.val % 3 = 1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2
        let x : ZMod (3 ^ (N - 1)) := ((y.val : ℕ) : ZMod (3 ^ (N - 1)))
        have hxv : x.val = y.val % 3 ^ (N - 1) := by dsimp only [x]; rw [ZMod.val_natCast]
        have hx1 : x.val % 3 = 1 := by rw [hxv, Nat.mod_mod_of_dvd _ h3dvd_prev, hy1]
        have hq_lt : y.val / 3 ^ (N - 1) < 3 :=
          Nat.div_lt_of_lt_mul (by rw [mul_comm, ← hpow]; exact y.val_lt)
        refine ⟨(x, ⟨y.val / 3 ^ (N - 1), hq_lt⟩),
          Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx1⟩, Finset.mem_univ _⟩), ?_⟩
        dsimp only
        have hdiv := Nat.div_add_mod y.val (3 ^ (N - 1))
        rw [hxv, show y.val % 3 ^ (N - 1) + y.val / 3 ^ (N - 1) * 3 ^ (N - 1) = y.val by
          rw [mul_comm, add_comm]; exact hdiv, ZMod.natCast_zmod_val]
      · intro _ _; rfl
    -- For each x ∈ X1, expand ∑_{j : Fin 3} δ(y_j) δ(4 y_j + 1) = ∑_j fN(y_j) fN(4 y_j + 1) - 3 fPrev(x) fPrev(4x + 1)!
    have hfiber : ∀ x ∈ X1,
        ∑ j : Fin 3,
          δ (((x.val + j.val * 3 ^ (N - 1) : ℕ) : ZMod (3 ^ N))) *
            δ (4 * (((x.val + j.val * 3 ^ (N - 1) : ℕ) : ZMod (3 ^ N))) + 1) =
        (∑ j : Fin 3,
          fN (((x.val + j.val * 3 ^ (N - 1) : ℕ) : ZMod (3 ^ N))) *
            fN (4 * (((x.val + j.val * 3 ^ (N - 1) : ℕ) : ZMod (3 ^ N))) + 1)) -
        3 * (fPrev x * fPrev (4 * x + 1)) := by
      intro x _
      have hlift1 : ∀ j : Fin 3,
          coarseLift3 N fPrev (((x.val + j.val * 3 ^ (N - 1) : ℕ) : ZMod (3 ^ N))) = fPrev x := by
        intro j; unfold coarseLift3; congr 1
        have hlt : x.val + j.val * 3 ^ (N - 1) < 3 ^ N := by have := x.val_lt; have := j.isLt; nlinarith
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self,
          mul_zero, add_zero, ZMod.natCast_zmod_val]
      have h4shift : ∀ j : Fin 3,
          ∃ j' : Fin 3,
            4 * (((x.val + j.val * 3 ^ (N - 1) : ℕ) : ZMod (3 ^ N))) + 1 =
            ((((4 * x + 1).val + j'.val * 3 ^ (N - 1) : ℕ) : ZMod (3 ^ N))) := by
        intro j
        set w : ZMod (3 ^ N) := 4 * (((x.val + j.val * 3 ^ (N - 1) : ℕ) : ZMod (3 ^ N))) + 1
        have hw_mod : w.val % 3 ^ (N - 1) = (4 * x + 1).val := by
          have h1 : w = ((4 * (x.val + j.val * 3 ^ (N - 1)) + 1 : ℕ) : ZMod (3 ^ N)) := by
            dsimp only [w]; push_cast; rfl
          have h2 : (4 * x + 1).val = (4 * x.val + 1) % 3 ^ (N - 1) := by
            have hc : 4 * x + 1 = ((4 * x.val + 1 : ℕ) : ZMod (3 ^ (N - 1))) := by
              push_cast; rw [ZMod.natCast_zmod_val]
            rw [hc, ZMod.val_natCast]
          rw [h1, ZMod.val_natCast, h2, Nat.mod_mod_of_dvd _ (by rw [hpow]; exact dvd_mul_left _ _),
            show 4 * (x.val + j.val * 3 ^ (N - 1)) + 1 = (4 * x.val + 1) + (4 * j.val) * 3 ^ (N - 1) by ring,
            Nat.add_mul_mod_self_right]
        have hq_lt : w.val / 3 ^ (N - 1) < 3 :=
          Nat.div_lt_of_lt_mul (by rw [mul_comm, ← hpow]; exact w.val_lt)
        refine ⟨⟨w.val / 3 ^ (N - 1), hq_lt⟩, ?_⟩
        apply ZMod.val_injective
        have hdiv := Nat.div_add_mod w.val (3 ^ (N - 1))
        have hrec : (4 * x + 1).val + w.val / 3 ^ (N - 1) * 3 ^ (N - 1) = w.val := by
          rw [← hw_mod, mul_comm, add_comm]; exact hdiv
        rw [hrec, ZMod.natCast_zmod_val]
      have hlift2 : ∀ j : Fin 3,
          coarseLift3 N fPrev (4 * (((x.val + j.val * 3 ^ (N - 1) : ℕ) : ZMod (3 ^ N))) + 1) = fPrev (4 * x + 1) := by
        intro j
        obtain ⟨j', hj'⟩ := h4shift j
        rw [hj']
        unfold coarseLift3; congr 1
        have hlt : (4 * x + 1).val + j'.val * 3 ^ (N - 1) < 3 ^ N := by
          have := (4 * x + 1).val_lt; have := j'.isLt; nlinarith
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self,
          mul_zero, add_zero, ZMod.natCast_zmod_val]
      have hexp_j : ∀ j : Fin 3,
          δ (((x.val + j.val * 3 ^ (N - 1) : ℕ) : ZMod (3 ^ N))) *
            δ (4 * (((x.val + j.val * 3 ^ (N - 1) : ℕ) : ZMod (3 ^ N))) + 1) =
          fN (((x.val + j.val * 3 ^ (N - 1) : ℕ) : ZMod (3 ^ N))) *
            fN (4 * (((x.val + j.val * 3 ^ (N - 1) : ℕ) : ZMod (3 ^ N))) + 1) -
          fN (((x.val + j.val * 3 ^ (N - 1) : ℕ) : ZMod (3 ^ N))) * fPrev (4 * x + 1) -
          fPrev x * fN (4 * (((x.val + j.val * 3 ^ (N - 1) : ℕ) : ZMod (3 ^ N))) + 1) +
          fPrev x * fPrev (4 * x + 1) := fun j => by
        dsimp only [δ]; unfold shellMartDiff3; rw [hlift1 j, hlift2 j]; ring
      simp_rw [hexp_j, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
      have hm1 : ∑ j : Fin 3, fN (((x.val + j.val * 3 ^ (N - 1) : ℕ) : ZMod (3 ^ N))) = 3 * fPrev x := by
        have := hmart x; linarith
      -- Bijection j ↦ j' on Fin 3 shows ∑_j fN(4 y_j + 1) = ∑_{j'} fN((4x+1) + j' * 3^(N-1)) = 3 * fPrev(4x+1)!
      have hm2 : ∑ j : Fin 3, fN (4 * (((x.val + j.val * 3 ^ (N - 1) : ℕ) : ZMod (3 ^ N))) + 1) =
          3 * fPrev (4 * x + 1) := by
        have h4x_q : (4 * x.val + 1) = (4 * x + 1).val + ((4 * x.val + 1) / 3 ^ (N - 1)) * 3 ^ (N - 1) := by
          have hc : (4 * x + 1).val = (4 * x.val + 1) % 3 ^ (N - 1) := by
            have h1 : 4 * x + 1 = ((4 * x.val + 1 : ℕ) : ZMod (3 ^ (N - 1))) := by
              push_cast; rw [ZMod.natCast_zmod_val]
            rw [h1, ZMod.val_natCast]
          have hd := Nat.div_add_mod (4 * x.val + 1) (3 ^ (N - 1))
          rw [hc]; linarith
        let q0 : ℕ := (4 * x.val + 1) / 3 ^ (N - 1)
        have hstep4 : ∀ j : Fin 3,
            4 * (((x.val + j.val * 3 ^ (N - 1) : ℕ) : ZMod (3 ^ N))) + 1 =
            ((((4 * x + 1).val + ((q0 + j.val) % 3) * 3 ^ (N - 1) : ℕ) : ZMod (3 ^ N))) := by
          intro j
          have hnat : 4 * (x.val + j.val * 3 ^ (N - 1)) + 1 =
              ((4 * x + 1).val + ((q0 + j.val) % 3) * 3 ^ (N - 1)) +
              3 ^ N * (j.val + (q0 + j.val) / 3) := by
            have hd := Nat.div_add_mod (q0 + j.val) 3
            have hqeq : 4 * x.val + 1 = (4 * x + 1).val + q0 * 3 ^ (N - 1) := h4x_q
            calc 4 * (x.val + j.val * 3 ^ (N - 1)) + 1
                = (4 * x.val + 1) + 4 * j.val * 3 ^ (N - 1) := by ring
              _ = (4 * x + 1).val + (q0 + j.val) * 3 ^ (N - 1) + (3 * 3 ^ (N - 1)) * j.val := by
                  rw [hqeq]; ring
              _ = (4 * x + 1).val + (3 * ((q0 + j.val) / 3) + (q0 + j.val) % 3) * 3 ^ (N - 1) +
                    (3 * 3 ^ (N - 1)) * j.val := by rw [hd]
              _ = ((4 * x + 1).val + ((q0 + j.val) % 3) * 3 ^ (N - 1)) +
                    (3 * 3 ^ (N - 1)) * (j.val + (q0 + j.val) / 3) := by ring
              _ = _ := by rw [← hpow]
          have hc1 : 4 * (((x.val + j.val * 3 ^ (N - 1) : ℕ) : ZMod (3 ^ N))) + 1 =
              ((4 * (x.val + j.val * 3 ^ (N - 1)) + 1 : ℕ) : ZMod (3 ^ N)) := by push_cast; rfl
          rw [hc1, hnat, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero]
        simp_rw [hstep4]
        have hperm : ∑ j : Fin 3, fN ((((4 * x + 1).val + ((q0 + j.val) % 3) * 3 ^ (N - 1) : ℕ) : ZMod (3 ^ N))) =
            ∑ j' : Fin 3, fN ((((4 * x + 1).val + j'.val * 3 ^ (N - 1) : ℕ) : ZMod (3 ^ N))) := by
          refine Finset.sum_nbij (fun j : Fin 3 => (⟨(q0 + j.val) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3))
            ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro j1 _ j2 _ heq
            have hv := congrArg Fin.val heq; dsimp only at hv
            have h1 := j1.isLt; have h2 := j2.isLt; exact Fin.ext (by omega)
          · intro j' _
            have hlt := j'.isLt
            let j0 : Fin 3 := ⟨(3 + j'.val - q0 % 3) % 3, Nat.mod_lt _ (by decide)⟩
            refine ⟨j0, Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
            ext; dsimp only [j0]; omega
          · intro _ _; rfl
        rw [hperm]
        have := hmart (4 * x + 1); linarith
      have hconst3 : ∑ _j : Fin 3, fPrev x = 3 * fPrev x := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
      rw [hm1, hm2, hconst3]; ring
    rw [hbij, Finset.sum_congr rfl hfiber, Finset.sum_sub_distrib, ← Finset.mul_sum]
    -- Reassemble ∑_{x ∈ X1} ∑_{j : Fin 3} fN(y_j) fN(4 y_j + 1) = ∑_{y ∈ Y1} fN(y) fN(4 y + 1)!
    have hreassem : ∑ x ∈ X1, ∑ j : Fin 3,
          fN (((x.val + j.val * 3 ^ (N - 1) : ℕ) : ZMod (3 ^ N))) *
            fN (4 * (((x.val + j.val * 3 ^ (N - 1) : ℕ) : ZMod (3 ^ N))) + 1) =
        ∑ y ∈ Y1, fN y * fN (4 * y + 1) := by
      rw [← Finset.sum_product']
      refine Finset.sum_nbij (fun p : ZMod (3 ^ (N - 1)) × Fin 3 =>
          ((p.1.val + p.2.val * 3 ^ (N - 1) : ℕ) : ZMod (3 ^ N))) ?_ ?_ ?_ ?_
      · intro p hp
        have hx1 : p.1.val % 3 = 1 := (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
        have hlt : p.1.val + p.2.val * 3 ^ (N - 1) < 3 ^ N := by have := p.1.val_lt; have := p.2.isLt; nlinarith
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, hmod3_step, hx1]
      · intro p1 _ p2 _ heq
        have hlt1 : p1.1.val + p1.2.val * 3 ^ (N - 1) < 3 ^ N := by have := p1.1.val_lt; have := p1.2.isLt; nlinarith
        have hlt2 : p2.1.val + p2.2.val * 3 ^ (N - 1) < 3 ^ N := by have := p2.1.val_lt; have := p2.2.isLt; nlinarith
        have hv := congrArg ZMod.val heq; dsimp only at hv
        rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hv
        have hx_eq : p1.1.val = p2.1.val := by
          have hmod := congrArg (fun n => n % 3 ^ (N - 1)) hv
          rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
            Nat.mod_eq_of_lt p1.1.val_lt, Nat.mod_eq_of_lt p2.1.val_lt] at hmod
          exact hmod
        have hj_eq : p1.2.val = p2.2.val :=
          Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 3 ^ (N - 1)) (by omega)
        exact Prod.ext (ZMod.val_injective _ hx_eq) (Fin.ext hj_eq)
      · intro y hy
        have hy1 : y.val % 3 = 1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2
        let x : ZMod (3 ^ (N - 1)) := ((y.val : ℕ) : ZMod (3 ^ (N - 1)))
        have hxv : x.val = y.val % 3 ^ (N - 1) := by dsimp only [x]; rw [ZMod.val_natCast]
        have hx1 : x.val % 3 = 1 := by rw [hxv, Nat.mod_mod_of_dvd _ h3dvd_prev, hy1]
        have hq_lt : y.val / 3 ^ (N - 1) < 3 :=
          Nat.div_lt_of_lt_mul (by rw [mul_comm, ← hpow]; exact y.val_lt)
        refine ⟨(x, ⟨y.val / 3 ^ (N - 1), hq_lt⟩),
          Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx1⟩, Finset.mem_univ _⟩), ?_⟩
        dsimp only
        have hdiv := Nat.div_add_mod y.val (3 ^ (N - 1))
        rw [hxv, show y.val % 3 ^ (N - 1) + y.val / 3 ^ (N - 1) * 3 ^ (N - 1) = y.val by
          rw [mul_comm, add_comm]; exact hdiv, ZMod.natCast_zmod_val]
      · intro _ _; rfl
    rw [hreassem]
    unfold modOneCrossCorr3
    have hpow2 : 3 ^ (N - 1) = 3 * 3 ^ (N - 1 - 1) := by
      conv_lhs => rw [show N - 1 = (N - 1 - 1) + 1 by omega, pow_succ']
    have h3N : ((3 ^ N : ℕ) : ℝ) = 3 * ((3 ^ (N - 1) : ℕ) : ℝ) := by exact_mod_cast hpow
    have h3Nm1 : ((3 ^ (N - 1) : ℕ) : ℝ) = 3 * ((3 ^ (N - 1 - 1) : ℕ) : ℝ) := by exact_mod_cast hpow2
    have hne : ((3 ^ (N - 1 - 1) : ℕ) : ℝ) ≠ 0 := by positivity
    dsimp only [Y1, X1]
    rw [h3N, h3Nm1]; field_simp [hne]
  have htao : ∀ (N : ℕ), 2 ≤ N →
      let δ := shellMartDiff3 N (taoFullDens N) (taoFullDens (N - 1))
      (∀ y : ZMod (3 ^ N), y.val % 3 = 0 ∨ y.val % 3 = 2 → δ y * δ (4 * y + 1) = 0) ∧
      (((3 ^ N : ℕ) : ℝ)⁻¹) * ∑ y : ZMod (3 ^ N), δ y * δ (4 * y + 1) =
        (1 / 3 : ℝ) * (modOneCrossCorr3 N (taoFullDens N) - modOneCrossCorr3 (N - 1) (taoFullDens (N - 1))) := by
    intro N hN
    exact hmain N hN (taoFullDens N) (taoFullDens (N - 1))
      (taoFullDens_props_w16 N (by omega)).1
      (taoFullDens_props_w16 (N - 1) (by omega)).1
      (taoFullDens_props_w16 N (by omega)).2
  refine ⟨hmain, ?_, htao, ?_⟩
  · intro N d hN
    refine ⟨tFourIter_val_mod3_w16 hN d, fun δ hδ0 y hy => ?_⟩
    rcases hy with h0 | hd0
    · rw [hδ0 y h0, zero_mul]
    · rw [hδ0 (tFourIter N d y) (by rw [tFourIter_val_mod3_w16 hN d]; exact hd0), mul_zero]
  · intro N0 K hN0
    induction K with
    | zero => simp
    | succ k ih =>
        rw [Finset.sum_range_succ, ih]
        have hk : (((3 ^ (N0 + k + 1) : ℕ) : ℝ)⁻¹) *
            ∑ y : ZMod (3 ^ (N0 + k + 1)),
              shellMartDiff3 (N0 + k + 1) (taoFullDens (N0 + k + 1)) (taoFullDens (N0 + k)) y *
                shellMartDiff3 (N0 + k + 1) (taoFullDens (N0 + k + 1)) (taoFullDens (N0 + k)) (4 * y + 1) =
            (1 / 3 : ℝ) * (modOneCrossCorr3 (N0 + k + 1) (taoFullDens (N0 + k + 1)) -
              modOneCrossCorr3 (N0 + k) (taoFullDens (N0 + k))) :=
          (htao (N0 + k + 1) (by omega)).2
        rw [← Nat.add_assoc, hk]; ring

-- ============================================================================
-- §4. `[KJ1A]` + `[KJ1B]` UNIVERSAL `3`-LINE ALL-`(m, g, p, v_min, N)` EXACT
--     SHELL-`L^2` CONSERVATION LAW (ZERO FOURIER!) & ALL-`v_min` AFFINE `R_N`
-- ============================================================================

/-- `1`-step concrete `m = 3, g = 2` Syracuse density lift `h_N` from resolvent `G : ZMod (3^N) → ℝ`
at arbitrary cutoff `v_min : ℕ` (`0 = SHIFT`, `1 = TRUE`, `2 = V ≥ 2`, ...). -/
def syrLift3FromG (N v_min : ℕ) (p : ℝ) (G : ZMod (3 ^ N) → ℝ) (u : ZMod (3 ^ (N + 1))) : ℝ :=
  if u.val % 3 = 0 then 0
  else
    let umin : ZMod (3 ^ (N + 1)) := ((2 ^ v_min : ℕ) : ZMod (3 ^ (N + 1))) * u
    if umin.val % 3 = 1 then
      3 * p * G (((umin.val / 3 : ℕ) : ZMod (3 ^ N)))
    else
      3 * p * (1 - p) * G ((((2 * umin).val / 3 : ℕ) : ZMod (3 ^ N)))

/-- General-base `(m, g)` `1`-step affine cycle map `y ↦ (g^L (m y + 1) - 1) / m` on `ZMod M`
(when `g^L ≡ 1 (mod m)` and `Nat.Coprime g (m * M)`). -/
def genCycleMap (m g L M : ℕ) (y : ZMod M) : ZMod M :=
  (((g ^ L * (m * y.val + 1) % (m * M) / m : ℕ) : ZMod M))

/-- **UNIVERSAL `3`-LINE ALL-`(m, g, p, v_min, N)` EXACT SHELL-`L^2` CONSERVATION LAW (ZERO FOURIER!) & UNIVERSAL ALL-`v_min` `1`-STEP AFFINE `R_N` CORRELATION IDENTITY (`[KJ1A]` + `[KJ1B]`)**:
1. **Abstract `3`-Line Bijection-Cancellation Shell-`L^2` Conservation Law (`∀ α` finite, `∀` bijection `T : α ≃ α`, `∀ m ≥ 2, L ≥ 1, p ∈ (0, 1)`)**:
   Whenever `∀ y, G y = h y + (1 - p)^L * G (T y)` and `E_next = (m * p^2 * ∑_{j < L} (1 - p)^(2 j)) * E[G^2]`:
   **`E_next = Λ_m * E[h^2] + 2 * Λ_m * (1 - p)^L * E[h(y) * G(T y)]`** (`Λ_m = m p / (2 - p)` —
   `(1 - (1 - p)^{2 L})` cancels identically with ZERO Fourier analysis!);
   and at critical `p = 2 / (m + 1)`:
   **`E_next - E[h^2] = 2 * ((m - 1) / (m + 1))^L * E[h(y) * G(T y)]`**!
2. **Concrete All-`(m, g, L, p, v_min)` Conservation Law on `ZMod (m * M)`**:
   For ANY `m ≥ 3`, `g ≥ 2`, `L ≥ 1`, `M ≥ 1` with `Nat.Coprime m g`, `g ^ L % m = 1`,
   `Nat.Coprime g M`, and `∀ y : ZMod M, G y = h y + (1 - p)^L G (genCycleMap m g L M y)`,
   `genCycleMap m g L M` is bijective on `ZMod M`, and the lifted density `h_N` on `ZMod (m * M)`
   satisfies the exact conservation law `E[h_N^2] = Λ_m E[h^2] + 2 Λ_m q^L E[h(y) G(T y)]`!
3. **Universal All-`v_min` `1`-Step Affine `R_N` Correlation Identity (`m = 3, g = 2`, ALL `N ≥ 1`, ALL `v_min : ℕ`, ALL `p ∈ (0, 1)`)**:
   For `h_N := syrLift3FromG N v_min p G`, letting `k := v_min / 2`,
   `(a, b) := if v_min % 2 = 0 then (8, 2 * 4 ^ k) else (2, 2 * 4 ^ k)`:
   **`modOneCrossCorr3 (N + 1) h_N = 9 * p ^ 2 * (1 - p) * (3^{-N} ∑_{w ≡ 1 (3^{N+1})} G((w-1)/3) · G((a w + b - 1)/3))`**!
   - `v_min = 0 (SHIFT)`: `(a, b) = (8, 2)` (fixed point `7 w + 2 = 0` in `ℤ_3`),
   - `v_min = 1 (TRUE)`: `(a, b) = (2, 2)` (fixed point `w = -2`, i.e., `z_* = (w - 1)/3 = -1`!),
   - `v_min = 2 (V ≥ 2)`: `(a, b) = (8, 8)` (fixed point `7 w + 8 = 0` in `ℤ_3`)! -/
theorem universal_all_mg_exact_shell_l2_conservation_and_all_vmin_affine_RN_identity :
    (∀ (α : Type) [Fintype α] (T : α ≃ α) (m L : ℕ) (p : ℝ) (h G : α → ℝ) (E_next : ℝ),
      0 < Fintype.card α → 1 ≤ L → 0 < p → p < 1 →
      (∀ y : α, G y = h y + (1 - p) ^ L * G (T y)) →
      E_next = ((m : ℝ) * p ^ 2 * ∑ j ∈ Finset.range L, (1 - p) ^ (2 * j)) *
        (((Fintype.card α : ℝ)⁻¹) * ∑ y : α, G y ^ 2) →
      let q := 1 - p
      let lam := (m : ℝ) * p / (2 - p)
      E_next = lam * (((Fintype.card α : ℝ)⁻¹) * ∑ y : α, h y ^ 2) +
        2 * lam * q ^ L * (((Fintype.card α : ℝ)⁻¹) * ∑ y : α, h y * G (T y)) ∧
      (2 ≤ m → p = 2 / ((m : ℝ) + 1) →
        E_next - (((Fintype.card α : ℝ)⁻¹) * ∑ y : α, h y ^ 2) =
          2 * (((m : ℝ) - 1) / ((m : ℝ) + 1)) ^ L *
            (((Fintype.card α : ℝ)⁻¹) * ∑ y : α, h y * G (T y)))) ∧
    (∀ (m g L M : ℕ), 2 ≤ m → 2 ≤ g → 1 ≤ L → 1 ≤ M →
      Nat.Coprime m g → g ^ L % m = 1 → Nat.Coprime g M →
      Function.Bijective (genCycleMap m g L M)) ∧
    (∀ (N v_min : ℕ) (p : ℝ) (G : ZMod (3 ^ N) → ℝ), 0 < p → p < 1 →
      let k := v_min / 2
      let a : ℕ := if v_min % 2 = 0 then 8 else 2
      let b : ℕ := 2 * 4 ^ k
      modOneCrossCorr3 (N + 1) (syrLift3FromG N v_min p G) =
        9 * p ^ 2 * (1 - p) * ((((3 ^ N : ℕ) : ℝ)⁻¹) *
          ∑ w ∈ (Finset.univ : Finset (ZMod (3 ^ (N + 1)))).filter (fun w => w.val % 3 = 1),
            G (((w.val / 3 : ℕ) : ZMod (3 ^ N))) *
              G (((((a : ZMod (3 ^ (N + 1))) * w + (b : ZMod (3 ^ (N + 1)))).val / 3 : ℕ) : ZMod (3 ^ N))))) := by
  refine ⟨?_, ?_, ?_⟩
  · -- §4.1: Abstract 3-line bijection-cancellation shell-L^2 conservation law!
    intro α _ T m L p h G E_next hcard hL hp0 hp1 hrec hEnext q lam
    have hq0 : 0 < q := by dsimp only [q]; linarith
    have hq1 : q < 1 := by dsimp only [q]; linarith
    have hT_sq : ∑ y : α, G (T y) ^ 2 = ∑ y : α, G y ^ 2 := Equiv.sum_comp T (fun y => G y ^ 2)
    have hsq_eq : ∑ y : α, G y ^ 2 =
        (∑ y : α, h y ^ 2) + 2 * q ^ L * (∑ y : α, h y * G (T y)) + (q ^ L) ^ 2 * (∑ y : α, G y ^ 2) := by
      have hexp : ∀ y : α, G y ^ 2 = h y ^ 2 + 2 * q ^ L * (h y * G (T y)) + (q ^ L) ^ 2 * G (T y) ^ 2 := fun y => by
        rw [hrec y]; dsimp only [q]; ring
      conv_lhs => rw [Finset.sum_congr rfl fun y _ => hexp y]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hT_sq]
    have h1mr2_G : (1 - q ^ (2 * L)) * ∑ y : α, G y ^ 2 =
        (∑ y : α, h y ^ 2) + 2 * q ^ L * ∑ y : α, h y * G (T y) := by
      have hpow : (q ^ L) ^ 2 = q ^ (2 * L) := by rw [← pow_mul, mul_comm]
      rw [hpow] at hsq_eq; linarith
    have hgeom : ∑ j ∈ Finset.range L, q ^ (2 * j) = (1 - q ^ (2 * L)) / (1 - q ^ 2) := by
      have hrew : ∀ j : ℕ, q ^ (2 * j) = (q ^ 2) ^ j := fun j => by rw [← pow_mul]
      simp_rw [hrew]
      have hne : q ^ 2 ≠ 1 := by nlinarith
      rw [geom_sum_eq hne, ← pow_mul]
      have h1 : 1 - q ^ 2 ≠ 0 := by nlinarith
      have h2 : q ^ 2 - 1 ≠ 0 := by nlinarith
      field_simp [h1, h2]; ring
    have h1mq2 : 1 - q ^ 2 = p * (2 - p) := by dsimp only [q]; ring
    have h2mp : 2 - p ≠ 0 := by linarith
    have hcons : E_next = lam * (((Fintype.card α : ℝ)⁻¹) * ∑ y : α, h y ^ 2) +
        2 * lam * q ^ L * (((Fintype.card α : ℝ)⁻¹) * ∑ y : α, h y * G (T y)) := by
      rw [hEnext]
      change (m : ℝ) * p ^ 2 * (∑ j ∈ Finset.range L, q ^ (2 * j)) * (((Fintype.card α : ℝ)⁻¹) * ∑ y : α, G y ^ 2) = _
      rw [hgeom, h1mq2]
      have hfac : (m : ℝ) * p ^ 2 * ((1 - q ^ (2 * L)) / (p * (2 - p))) * (((Fintype.card α : ℝ)⁻¹) * ∑ y : α, G y ^ 2) =
          lam * ((Fintype.card α : ℝ)⁻¹) * ((1 - q ^ (2 * L)) * ∑ y : α, G y ^ 2) := by
        dsimp only [lam]; field_simp [hp0.ne', h2mp]
      rw [hfac, h1mr2_G]; ring
    refine ⟨hcons, fun hm hp_crit => ?_⟩
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    have hm0 : (m : ℝ) ≠ 0 := by positivity
    have hlam1 : lam = 1 := by
      dsimp only [lam]; rw [hp_crit]
      have h2m : 2 - 2 / ((m : ℝ) + 1) ≠ 0 := by
        have : 2 - 2 / ((m : ℝ) + 1) = 2 * (m : ℝ) / ((m : ℝ) + 1) := by field_simp [hm1]; ring
        rw [this]; positivity
      field_simp [hm0, hm1, h2m]; ring
    have hq_crit : q = ((m : ℝ) - 1) / ((m : ℝ) + 1) := by
      dsimp only [q]; rw [hp_crit]; field_simp [hm1]; ring
    rw [hcons, hlam1, hq_crit]; ring
  · -- §4.2: Concrete bijectivity of genCycleMap m g L M on ZMod M!
    intro m g L M hm hg hL hM hmg hgL hgM
    cases M with
    | zero => omega
    | succ m' =>
      let M := m' + 1
      have hneMM : m * M ≠ 0 := Nat.mul_ne_zero (by omega) (Nat.succ_ne_zero m')
      refine (Finite.injective_iff_bijective (f := genCycleMap m g L (m' + 1))).mp ?_
      intro y1 y2 heq
      unfold genCycleMap at heq
      have hdiv_mod1 : (g ^ L * (m * y1.val + 1) % (m * M)) % m = 1 := by
        rw [Nat.mod_mod_of_dvd _ (dvd_mul_right m M), Nat.mul_mod, hgL, one_mul, Nat.mod_mod,
          Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : 1 < m)]
      have hdiv_mod2 : (g ^ L * (m * y2.val + 1) % (m * M)) % m = 1 := by
        rw [Nat.mod_mod_of_dvd _ (dvd_mul_right m M), Nat.mul_mod, hgL, one_mul, Nat.mod_mod,
          Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : 1 < m)]
      have hlt1 : g ^ L * (m * y1.val + 1) % (m * M) / m < M := by
        have hlt := Nat.mod_lt (g ^ L * (m * y1.val + 1)) (Nat.pos_of_ne_zero hneMM)
        exact Nat.div_lt_of_lt_mul hlt
      have hlt2 : g ^ L * (m * y2.val + 1) % (m * M) / m < M := by
        have hlt := Nat.mod_lt (g ^ L * (m * y2.val + 1)) (Nat.pos_of_ne_zero hneMM)
        exact Nat.div_lt_of_lt_mul hlt
      have hv := congrArg ZMod.val heq
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hv
      have hmod_eq : g ^ L * (m * y1.val + 1) % (m * M) = g ^ L * (m * y2.val + 1) % (m * M) := by
        have hd1 := Nat.div_add_mod (g ^ L * (m * y1.val + 1) % (m * M)) m
        have hd2 := Nat.div_add_mod (g ^ L * (m * y2.val + 1) % (m * M)) m
        rw [hv, hdiv_mod1] at hd1; rw [hdiv_mod2] at hd2; omega
      have hcop_gL : Nat.Coprime (m * M) (g ^ L) := (hmg.mul_left hgM.symm).pow_right L
      have hmeq : Nat.ModEq (m * M) (m * y1.val + 1) (m * y2.val + 1) :=
        Nat.ModEq.cancel_left_of_coprime hcop_gL hmod_eq
      have hy1_lt : m * y1.val + 1 < m * M := by
        have h1 : y1.val < M := y1.val_lt
        have hm2 : 2 ≤ m := hm
        nlinarith
      have hy2_lt : m * y2.val + 1 < m * M := by
        have h2 : y2.val < M := y2.val_lt
        have hm2 : 2 ≤ m := hm
        nlinarith
      rw [Nat.ModEq, Nat.mod_eq_of_lt hy1_lt, Nat.mod_eq_of_lt hy2_lt] at hmeq
      have hy_eq : y1.val = y2.val := Nat.eq_of_mul_eq_mul_left (by omega : 0 < m) (by omega)
      exact ZMod.val_injective _ hy_eq
  · -- §4.3: Universal All-v_min 1-step affine R_N correlation identity!
    intro N v_min p G hp0 hp1 k a b
    unfold modOneCrossCorr3
    simp only [Nat.add_sub_cancel]
    have h3dvd : 3 ∣ 3 ^ (N + 1) := by rw [pow_succ']; exact dvd_mul_right 3 _
    have h4mod3 : ∀ n : ℕ, 4 ^ n % 3 = 1 := fun n => by
      induction n with
      | zero => simp
      | succ r ih => rw [pow_succ, Nat.mul_mod, ih]
    have h2v_mod3 : 2 ^ v_min % 3 = if v_min % 2 = 0 then 1 else 2 := by
      have hgen : ∀ n : ℕ, 2 ^ n % 3 = if n % 2 = 0 then 1 else 2 := fun n => by
        induction n with
        | zero => simp
        | succ r ih =>
            rw [pow_succ, Nat.mul_mod, ih]
            by_cases hr : r % 2 = 0
            · simp only [hr, ↓reduceIte, show ¬((r + 1) % 2 = 0) by omega]
            · simp only [hr, ↓reduceIte, show (r + 1) % 2 = 0 by omega]
      exact hgen v_min
    -- Define the exact bijection y ↦ w on {u : ZMod (3^(N+1)) | u.val % 3 = 1}:
    -- w = 4^k * y if v_min = 2k, and w = 4^(k+1) * y if v_min = 2k + 1!
    let e : ℕ := if v_min % 2 = 0 then k else k + 1
    have h4e_unit : IsUnit ((4 ^ e : ℕ) : ZMod (3 ^ (N + 1))) := by
      have hcop : Nat.Coprime (4 ^ e) (3 ^ (N + 1)) :=
        ((by decide : Nat.Coprime 4 3).pow_left e).pow_right (N + 1)
      exact (ZMod.isUnit_iff_coprime _ _).mpr hcop
    let S1 := (Finset.univ : Finset (ZMod (3 ^ (N + 1)))).filter (fun u => u.val % 3 = 1)
    have hmul_val_mod3 : ∀ (c : ℕ) (u : ZMod (3 ^ (N + 1))),
        (((c : ℕ) : ZMod (3 ^ (N + 1))) * u).val % 3 = (c * u.val) % 3 := fun c u => by
      have hc : ((c : ℕ) : ZMod (3 ^ (N + 1))) * u = ((c * u.val : ℕ) : ZMod (3 ^ (N + 1))) := by
        push_cast; rw [ZMod.natCast_zmod_val]
      rw [hc, ZMod.val_natCast, Nat.mod_mod_of_dvd _ h3dvd]
    have hsum_eq : ∑ y ∈ S1, syrLift3FromG N v_min p G y * syrLift3FromG N v_min p G (4 * y + 1) =
        9 * p ^ 2 * (1 - p) * ∑ w ∈ S1,
          G (((w.val / 3 : ℕ) : ZMod (3 ^ N))) *
            G (((((a : ZMod (3 ^ (N + 1))) * w + (b : ZMod (3 ^ (N + 1)))).val / 3 : ℕ) : ZMod (3 ^ N))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_nbij (fun y : ZMod (3 ^ (N + 1)) => ((4 ^ e : ℕ) : ZMod (3 ^ (N + 1))) * y)
        ?_ ?_ ?_ ?_
      · intro y hy
        have hy1 : y.val % 3 = 1 := (Finset.mem_filter.mp hy).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [hmul_val_mod3, Nat.mul_mod, h4mod3 e, hy1]
      · intro y1 _ y2 _ heq; exact h4e_unit.mul_left_cancel heq
      · intro w hw
        have hw1 : w.val % 3 = 1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hw)).2
        obtain ⟨u4, hu4⟩ := h4e_unit
        let y : ZMod (3 ^ (N + 1)) := (u4⁻¹ : (ZMod (3 ^ (N + 1)))ˣ) * w
        have hyw : ((4 ^ e : ℕ) : ZMod (3 ^ (N + 1))) * y = w := by
          dsimp only [y]; rw [← hu4, ← mul_assoc, Units.mul_inv, one_mul]
        have hy1 : y.val % 3 = 1 := by
          have hm := congrArg (fun z : ZMod (3 ^ (N + 1)) => z.val % 3) hyw
          rw [hmul_val_mod3, Nat.mul_mod, h4mod3 e, one_mul, Nat.mod_mod] at hm
          rw [hm, hw1]
        exact ⟨y, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy1⟩), hyw⟩
      · intro y hy
        have hy1 : y.val % 3 = 1 := (Finset.mem_filter.mp hy).2
        have h4y1_mod3 : (4 * y + 1).val % 3 = 2 := by
          have hc : 4 * y + 1 = ((4 * y.val + 1 : ℕ) : ZMod (3 ^ (N + 1))) := by
            push_cast; rw [ZMod.natCast_zmod_val]
          rw [hc, ZMod.val_natCast, Nat.mod_mod_of_dvd _ h3dvd]; omega
        unfold syrLift3FromG
        simp only [show ¬(y.val % 3 = 0) by omega, show ¬((4 * y + 1).val % 3 = 0) by omega, ↓reduceIte]
        by_cases hev : v_min % 2 = 0
        · have hv_eq : v_min = 2 * k := by dsimp only [k]; omega
          have h2v : (2 ^ v_min : ℕ) = 4 ^ k := by rw [hv_eq, pow_mul]; norm_num
          have he_eq : e = k := by dsimp only [e]; simp [hev]
          have ha_eq : a = 8 := by dsimp only [a]; simp [hev]
          have hm1 : (((2 ^ v_min : ℕ) : ZMod (3 ^ (N + 1))) * y).val % 3 = 1 := by
            rw [hmul_val_mod3, Nat.mul_mod, h2v_mod3, ite_true_eq_one_w16 hev, hy1]
          have hm2 : (((2 ^ v_min : ℕ) : ZMod (3 ^ (N + 1))) * (4 * y + 1)).val % 3 = 2 := by
            rw [hmul_val_mod3, Nat.mul_mod, h2v_mod3, ite_true_eq_one_w16 hev, h4y1_mod3]
          simp only [hm1, show ¬((((2 ^ v_min : ℕ) : ZMod (3 ^ (N + 1))) * (4 * y + 1)).val % 3 = 1) by omega,
            ↓reduceIte]
          have harg1 : ((2 ^ v_min : ℕ) : ZMod (3 ^ (N + 1))) * y = ((4 ^ e : ℕ) : ZMod (3 ^ (N + 1))) * y := by
            rw [h2v, he_eq]
          have harg2 : 2 * (((2 ^ v_min : ℕ) : ZMod (3 ^ (N + 1))) * (4 * y + 1)) =
              (a : ZMod (3 ^ (N + 1))) * (((4 ^ e : ℕ) : ZMod (3 ^ (N + 1))) * y) + (b : ZMod (3 ^ (N + 1))) := by
            rw [h2v, he_eq, ha_eq]; dsimp only [b]; push_cast; ring
          rw [harg1, harg2]; ring
        · have hv_eq : v_min = 2 * k + 1 := by dsimp only [k]; omega
          have h2v : (2 ^ v_min : ℕ) = 2 * 4 ^ k := by rw [hv_eq, pow_succ', pow_mul]; norm_num
          have he_eq : e = k + 1 := by dsimp only [e]; simp [hev]
          have ha_eq : a = 2 := by dsimp only [a]; simp [hev]
          have hm1 : (((2 ^ v_min : ℕ) : ZMod (3 ^ (N + 1))) * y).val % 3 = 2 := by
            rw [hmul_val_mod3, Nat.mul_mod, h2v_mod3, show (if v_min % 2 = 0 then 1 else 2) = 2 by simp [hev], hy1]
          have hm2 : (((2 ^ v_min : ℕ) : ZMod (3 ^ (N + 1))) * (4 * y + 1)).val % 3 = 1 := by
            rw [hmul_val_mod3, Nat.mul_mod, h2v_mod3, show (if v_min % 2 = 0 then 1 else 2) = 2 by simp [hev], h4y1_mod3]
          simp only [show ¬((((2 ^ v_min : ℕ) : ZMod (3 ^ (N + 1))) * y).val % 3 = 1) by omega, hm2, ↓reduceIte]
          have harg1 : 2 * (((2 ^ v_min : ℕ) : ZMod (3 ^ (N + 1))) * y) = ((4 ^ e : ℕ) : ZMod (3 ^ (N + 1))) * y := by
            rw [h2v, he_eq, pow_succ' 4 k]; push_cast; ring
          have harg2 : ((2 ^ v_min : ℕ) : ZMod (3 ^ (N + 1))) * (4 * y + 1) =
              (a : ZMod (3 ^ (N + 1))) * (((4 ^ e : ℕ) : ZMod (3 ^ (N + 1))) * y) + (b : ZMod (3 ^ (N + 1))) := by
            rw [h2v, he_eq, ha_eq, pow_succ' 4 k]; dsimp only [b]; push_cast; ring
          rw [harg1, harg2]; ring
    rw [hsum_eq]; ring
where
  ite_true_eq_one_w16 {P : Prop} [Decidable P] (h : P) : (if P then 1 else 2) = 1 := by simp [h]

-- ============================================================================
-- §5. `[JW1A]` + `[KF1]` UNIVERSAL `m`-ADIC FERMAT-QUOTIENT LTE, `k`-INDEPENDENT
--     STATIONARY-PHASE HESSIAN LAW, & EXACT `v_min ↦ v_min + 2` UNITARY GAUGE
-- ============================================================================

/-- Fermat quotient `q_m(g) = ((g^(m - 1) - 1) / m) % m` base `m`. -/
def fermatQuot (m g : ℕ) : ℕ :=
  ((g ^ (m - 1) - 1) / m) % m

/-- `3`-adic geometric transfer filter `H_p^{(v_min)}(r) = p · χ(-r)^{v_min} / (1 - (1 - p) χ(-r))`. -/
noncomputable def geomFilter3W16 (b v_min : ℕ) (p : ℝ) (r : ZMod (2 * 3 ^ (b + 1))) : ℂ :=
  (p : ℂ) * (charTwoThreePow b (-r)) ^ v_min / (1 - ((1 - p : ℝ) : ℂ) * charTwoThreePow b (-r))

/-- Concrete `3`-adic shell transfer operator `T_b^{(v_min)}(p)` directly on `HEAD`'s `jacobiHadamardKernel b`. -/
noncomputable def shellTransfer3W16 (b v_min : ℕ) (p : ℝ)
    (k : ZMod (3 ^ (b + 2))) (r : ZMod (2 * 3 ^ (b + 1))) : ℂ :=
  let h : ZMod (2 * 3 ^ (b + 1)) := ((3 ^ (b + 1) : ℕ) : ZMod (2 * 3 ^ (b + 1)))
  jacobiHadamardKernel b k r * geomFilter3W16 b v_min p r +
    jacobiHadamardKernel b k (r + h) * geomFilter3W16 b v_min p (r + h)

private theorem charTwoThreePow_add_w16 (b : ℕ) (x y : ZMod (2 * 3 ^ (b + 1))) :
    charTwoThreePow b (x + y) = charTwoThreePow b x * charTwoThreePow b y := by
  unfold charTwoThreePow
  rw [← Complex.exp_add]
  have hT : 0 < 2 * 3 ^ (b + 1) := by positivity
  have hv : (x + y).val = (x.val + y.val) % (2 * 3 ^ (b + 1)) := by
    have hc : x + y = ((x.val + y.val : ℕ) : ZMod (2 * 3 ^ (b + 1))) := by
      push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    rw [hc, ZMod.val_natCast]
  have hdiv := Nat.div_add_mod (x.val + y.val) (2 * 3 ^ (b + 1))
  have hTne : ((2 * 3 ^ (b + 1) : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
  have hdiff : 2 * Real.pi * Complex.I * (((x.val + y.val : ℕ) : ℂ)) / ((2 * 3 ^ (b + 1) : ℕ) : ℂ) -
      2 * Real.pi * Complex.I * (((x + y).val : ℂ)) / ((2 * 3 ^ (b + 1) : ℕ) : ℂ) =
      (((((x.val + y.val) / (2 * 3 ^ (b + 1)) : ℕ) : ℤ) : ℂ)) * (2 * Real.pi * Complex.I) := by
    have hnat : ((x.val + y.val : ℕ) : ℂ) = ((2 * 3 ^ (b + 1) : ℕ) : ℂ) * (((x.val + y.val) / (2 * 3 ^ (b + 1)) : ℕ) : ℂ) +
        ((x + y).val : ℂ) := by
      rw [hv]; exact_mod_cast hdiv.symm
    rw [hnat, Int.cast_natCast]; field_simp [hTne]; ring
  have harg : 2 * Real.pi * Complex.I * (x.val : ℂ) / ((2 * 3 ^ (b + 1) : ℕ) : ℂ) +
      2 * Real.pi * Complex.I * (y.val : ℂ) / ((2 * 3 ^ (b + 1) : ℕ) : ℂ) =
      2 * Real.pi * Complex.I * ((x + y).val : ℂ) / ((2 * 3 ^ (b + 1) : ℕ) : ℂ) +
      (((((x.val + y.val) / (2 * 3 ^ (b + 1)) : ℕ) : ℤ) : ℂ)) * (2 * Real.pi * Complex.I) := by
    rw [← hdiff]; push_cast; ring
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private theorem charTwoThreePow_half_w16 (b : ℕ) :
    charTwoThreePow b ((3 ^ (b + 1) : ℕ) : ZMod (2 * 3 ^ (b + 1))) = -1 := by
  unfold charTwoThreePow
  have hv : ((3 ^ (b + 1) : ℕ) : ZMod (2 * 3 ^ (b + 1))).val = 3 ^ (b + 1) := by
    have hpos : 0 < 3 ^ (b + 1) := by positivity
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : 3 ^ (b + 1) < 2 * 3 ^ (b + 1))]
  rw [hv]
  have hne : ((3 ^ (b + 1) : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
  have harg : 2 * Real.pi * Complex.I * ((3 ^ (b + 1) : ℕ) : ℂ) / ((2 * 3 ^ (b + 1) : ℕ) : ℂ) =
      Real.pi * Complex.I := by
    have h2 : ((2 * 3 ^ (b + 1) : ℕ) : ℂ) = 2 * ((3 ^ (b + 1) : ℕ) : ℂ) := by push_cast; rfl
    rw [h2]; field_simp [hne]
  rw [harg, Complex.exp_pi_mul_I]

private theorem charTwoThreePow_neg_half_w16 (b : ℕ) :
    charTwoThreePow b (-((3 ^ (b + 1) : ℕ) : ZMod (2 * 3 ^ (b + 1)))) = -1 := by
  have heq : -((3 ^ (b + 1) : ℕ) : ZMod (2 * 3 ^ (b + 1))) = ((3 ^ (b + 1) : ℕ) : ZMod (2 * 3 ^ (b + 1))) := by
    rw [neg_eq_iff_add_eq_zero, ← Nat.cast_add, show 3 ^ (b + 1) + 3 ^ (b + 1) = 2 * 3 ^ (b + 1) by ring,
      ZMod.natCast_self]
  rw [heq]; exact charTwoThreePow_half_w16 b

private theorem norm_charTwoThreePow_w16 (b : ℕ) (x : ZMod (2 * 3 ^ (b + 1))) :
    ‖charTwoThreePow b x‖ = 1 := by
  unfold charTwoThreePow
  have harg : 2 * Real.pi * Complex.I * (x.val : ℂ) / ((2 * 3 ^ (b + 1) : ℕ) : ℂ) =
      ((2 * Real.pi * (x.val : ℝ) / ((2 * 3 ^ (b + 1) : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

private theorem fermat_quotient_lte_w16 {m g : ℕ} (hm : m.Prime) (hm_odd : m ≠ 2)
    (hcop : Nat.Coprime g m) :
    ∀ n : ℕ, ∃ w : ℕ, w % m = fermatQuot m g ∧ g ^ ((m - 1) * m ^ n) = 1 + m ^ (n + 1) * w := by
  have hm3 : 3 ≤ m := by have := hm.two_le; omega
  have hg_pos : 1 ≤ g := by
    by_contra h0; have : g = 0 := by omega
    rw [this, Nat.coprime_zero_left] at hcop; omega
  -- Base case n = 0: Fermat's Little Theorem m ∣ g^(m - 1) - 1!
  have hbase : ∃ w : ℕ, w % m = fermatQuot m g ∧ g ^ (m - 1) = 1 + m * w := by
    have hflt : ((g : ZMod m) ^ (m - 1)) = 1 := by
      have hne : (g : ZMod m) ≠ 0 := by
        intro h0
        have hd : m ∣ g := (ZMod.natCast_eq_zero_iff g m).mp h0
        have := Nat.dvd_gcd hd (dvd_refl m)
        rw [hcop.gcd_eq_one] at this; have := Nat.le_of_dvd (by decide) this; omega
      exact @ZMod.pow_card_sub_one_eq_one m ⟨hm⟩ (g : ZMod m) hne
    have hmod1 : g ^ (m - 1) % m = 1 := by
      have hv := congrArg ZMod.val hflt
      have hc : (g : ZMod m) ^ (m - 1) = ((g ^ (m - 1) : ℕ) : ZMod m) := by push_cast; rfl
      rw [hc, ZMod.val_natCast, ZMod.val_one'' (by omega)] at hv
      exact hv
    have hge1 : 1 ≤ g ^ (m - 1) := Nat.one_le_pow _ _ hg_pos
    have hdiv := Nat.div_add_mod (g ^ (m - 1)) m
    rw [hmod1] at hdiv
    have hq_eq : (g ^ (m - 1) - 1) / m = g ^ (m - 1) / m := by
      rw [show g ^ (m - 1) - 1 = m * (g ^ (m - 1) / m) by omega, Nat.mul_div_cancel_left _ (by omega)]
    refine ⟨g ^ (m - 1) / m, by unfold fermatQuot; rw [hq_eq], by omega⟩
  intro n
  induction n with
  | zero =>
      obtain ⟨w, hw, heq⟩ := hbase
      exact ⟨w, hw, by simpa using heq⟩
  | succ k ih =>
      obtain ⟨w, hw, heq⟩ := ih
      -- Binomial expansion (1 + m^(k+1) * w)^m = 1 + m^(k+2) * w + m^(2k+2) * (...) where 2k + 2 ≥ k + 3 for k ≥ 1,
      -- and for k = 0: C(m, 2) m^2 w^2 = m^3 * ((m - 1)/2) * w^2 since m is odd!
      have hexp : ∃ t : ℕ, (1 + m ^ (k + 1) * w) ^ m = 1 + m ^ (k + 2) * (w + m * t) := by
        have hbin := add_pow (m ^ (k + 1) * w) 1 m
        simp only [Nat.cast_id] at hbin
        -- Split Finset.range (m + 1) into j = 0, j = 1, and j ≥ 2!
        have hsplit : ∑ j ∈ Finset.range (m + 1), (m ^ (k + 1) * w) ^ j * 1 ^ (m - j) * m.choose j =
            1 + m ^ (k + 2) * w +
              ∑ j ∈ Finset.Ico 2 (m + 1), (m ^ (k + 1) * w) ^ j * m.choose j := by
          have hset : Finset.range (m + 1) = insert 0 (insert 1 (Finset.Ico 2 (m + 1))) := by
            ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
          rw [hset, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
          simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, pow_one, Nat.choose_one_right]
          have h1 : m ^ (k + 1) * w * m = m ^ (k + 2) * w := by rw [pow_succ m (k + 1)]; ring
          rw [h1, add_assoc]
        have htail_dvd : m ^ (k + 3) ∣ ∑ j ∈ Finset.Ico 2 (m + 1), (m ^ (k + 1) * w) ^ j * m.choose j := by
          refine Finset.dvd_sum fun j hj => ?_
          have hj_ge2 : 2 ≤ j := (Finset.mem_Ico.mp hj).1
          have hj_le : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hj).2
          rw [mul_pow, ← pow_mul]
          by_cases hj2 : j = 2 ∧ k = 0
          · obtain ⟨rfl, rfl⟩ := hj2
            -- C(m, 2) = m * (m - 1) / 2, and m is odd so 2 ∣ (m - 1) ⇒ m ∣ C(m, 2)!
            have hm_ch2 : m ∣ m.choose 2 := by
              have hodd : m % 2 = 1 := by
                rcases hm.eq_two_or_odd with h2 | ho
                · exact absurd h2 hm_odd
                · exact ho
              have hch : m.choose 2 = m * ((m - 1) / 2) := by
                rw [Nat.choose_two_right]
                have h2 : m - 1 = 2 * ((m - 1) / 2) := by omega
                conv_lhs => rw [h2]
                rw [show m * (2 * ((m - 1) / 2)) = 2 * (m * ((m - 1) / 2)) by ring,
                  Nat.mul_div_cancel_left _ (by decide)]
              exact ⟨(m - 1) / 2, hch⟩
            obtain ⟨c, hc⟩ := hm_ch2
            refine ⟨w ^ 2 * c, ?_⟩
            rw [hc]; ring
          · have hexp_ge : k + 3 ≤ (k + 1) * j := by
              by_cases hk0 : k = 0
              · subst hk0
                have hj3 : 3 ≤ j := by omega
                omega
              · have hk1 : 1 ≤ k := by omega
                nlinarith
            have hd : m ^ (k + 3) ∣ m ^ ((k + 1) * j) := Nat.pow_dvd_pow m hexp_ge
            exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _
        obtain ⟨t, ht⟩ := htail_dvd
        refine ⟨t, ?_⟩
        rw [add_comm 1, hbin, hsplit, ht]
        have h3 : m ^ (k + 3) = m ^ (k + 2) * m := pow_succ m (k + 2)
        rw [h3]; ring
      obtain ⟨t, ht⟩ := hexp
      refine ⟨w + m * t, by rw [Nat.add_mul_mod_self_left, hw], ?_⟩
      rw [pow_succ m k, ← mul_assoc, pow_mul, heq, ht]

/-- **UNIVERSAL `m`-ADIC FERMAT-QUOTIENT LTE, `k`-INDEPENDENT STATIONARY-PHASE HESSIAN LAW, & EXACT `v_min ↦ v_min + 2` RIGHT-DIAGONAL UNITARY GAUGE (`[JW1A]` + `[KF1]`)**:
1. **Universal `m`-Adic Lifting-The-Exponent (`∀` odd prime `m ≥ 3`, `∀ coprime g`)**:
   `∀ n : ℕ, ∃ w, w % m = fermatQuot m g ∧ g ^ ((m - 1) * m ^ n) = 1 + m ^ (n + 1) * w`.
2. **Exact `k`-Independence of the Stationary-Phase Hessian Legendre Symbol (`[JW1A]`)**:
   For EVERY odd prime `m ≥ 3` (`Fact m.Prime`), EVERY `g`, and ALL nonzero `k, r : ZMod m`,
   the stationary-phase Hessian `H(k, r) = -2 · q_m(g) · (k^2 r⁻¹)` satisfies
   `legendreSym m (H(k, r).val) = legendreSym m ((-2 * q_m(g) * r : ZMod m).val)` (**100% independent of `k`!**).
3. **Explicit Non-Wieferich Fermat-Quotient Certificates (`[JW1A]` Table)**:
   `q_3(2) = 1`, `q_5(2) = 3`, `q_5(3) = 1`, `q_7(3) = 6`, `q_11(2) = 5`, `q_13(2) = 3`, `q_17(3) = 10`, `q_19(2) = 3`.
4. **Exact `v_min ↦ v_min + 2` Right-Diagonal Unitary Gauge Law on Tao's `jacobiHadamardKernel` (`[KF1]`)**:
   For ALL `b, v_min : ℕ`, `p : ℝ`, `k : ZMod (3^(b+2))`, `r : ZMod (2 * 3^(b+1))`:
   - `shellTransfer3W16 b (v_min + 2) p k r = (charTwoThreePow b (-r)) ^ 2 * shellTransfer3W16 b v_min p k r`,
   - `‖shellTransfer3W16 b (v_min + 2) p k r‖ = ‖shellTransfer3W16 b v_min p k r‖`! -/
theorem universal_madic_fermat_quotient_hessian_k_independence_and_two_step_column_gauge :
    (∀ (m g : ℕ), m.Prime → m ≠ 2 → Nat.Coprime g m →
      ∀ n : ℕ, ∃ w : ℕ, w % m = fermatQuot m g ∧ g ^ ((m - 1) * m ^ n) = 1 + m ^ (n + 1) * w) ∧
    (∀ (m : ℕ) [Fact m.Prime] (g : ℕ) (k r : ZMod m), k ≠ 0 → r ≠ 0 →
      let qm : ZMod m := (fermatQuot m g : ZMod m)
      legendreSym m ((((-2 * qm * (k ^ 2 * r⁻¹) : ZMod m).val : ℕ) : ℤ)) =
        legendreSym m ((((-2 * qm * r : ZMod m).val : ℕ) : ℤ))) ∧
    (fermatQuot 3 2 = 1 ∧ fermatQuot 5 2 = 3 ∧ fermatQuot 5 3 = 1 ∧ fermatQuot 7 3 = 6 ∧
     fermatQuot 11 2 = 5 ∧ fermatQuot 13 2 = 3 ∧ fermatQuot 17 3 = 10 ∧ fermatQuot 19 2 = 3) ∧
    (∀ (b v_min : ℕ) (p : ℝ) (k : ZMod (3 ^ (b + 2))) (r : ZMod (2 * 3 ^ (b + 1))),
      shellTransfer3W16 b (v_min + 2) p k r =
        (charTwoThreePow b (-r)) ^ 2 * shellTransfer3W16 b v_min p k r ∧
      ‖shellTransfer3W16 b (v_min + 2) p k r‖ = ‖shellTransfer3W16 b v_min p k r‖) := by
  refine ⟨fun _ _ hm hodd hcop => fermat_quotient_lte_w16 hm hodd hcop, ?_, ?_, ?_⟩
  · -- §5.2: Exact k-independence of the Hessian Legendre symbol!
    intro m _ g k r hk hr qm
    have hrel : (-2 * qm * (k ^ 2 * r⁻¹) : ZMod m) = (-2 * qm * r) * (k * r⁻¹) ^ 2 := by
      have hr2 : r * (r⁻¹ ^ 2) = r⁻¹ := by rw [sq, ← mul_assoc, mul_inv_cancel₀ hr, one_mul]
      calc (-2 * qm * (k ^ 2 * r⁻¹) : ZMod m)
          = (-2 * qm) * (k ^ 2 * (r * r⁻¹ ^ 2)) := by rw [hr2]
        _ = (-2 * qm * r) * (k * r⁻¹) ^ 2 := by ring
    let a : ℤ := (((-2 * qm * r : ZMod m).val : ℕ) : ℤ)
    let c : ℤ := (((k * r⁻¹ : ZMod m).val : ℕ) : ℤ)
    have hcast_eq : (((((-2 * qm * (k ^ 2 * r⁻¹) : ZMod m).val : ℕ) : ℤ)) : ZMod m) =
        ((a * c ^ 2 : ℤ) : ZMod m) := by
      dsimp only [a, c]
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, hrel]
    have hmod_eq : ((((-2 * qm * (k ^ 2 * r⁻¹) : ZMod m).val : ℕ) : ℤ)) % (m : ℤ) = (a * c ^ 2) % (m : ℤ) := by
      exact (ZMod.intCast_eq_intCast_iff _ _ m).mp hcast_eq
    have hc_ne : (c : ZMod m) ≠ 0 := by
      dsimp only [c]; push_cast; rw [ZMod.natCast_zmod_val]
      exact mul_ne_zero hk (inv_ne_zero hr)
    calc legendreSym m ((((-2 * qm * (k ^ 2 * r⁻¹) : ZMod m).val : ℕ) : ℤ))
        = legendreSym m (((((-2 * qm * (k ^ 2 * r⁻¹) : ZMod m).val : ℕ) : ℤ)) % (m : ℤ)) := legendreSym.mod m _
      _ = legendreSym m ((a * c ^ 2) % (m : ℤ)) := by rw [hmod_eq]
      _ = legendreSym m (a * c ^ 2) := (legendreSym.mod m _).symm
      _ = legendreSym m a * legendreSym m (c ^ 2) := legendreSym.mul m a (c ^ 2)
      _ = legendreSym m a * 1 := by rw [legendreSym.sq_one' m hc_ne]
      _ = legendreSym m a := mul_one _
  · -- §5.3: Explicit Fermat-quotient certificates!
    unfold fermatQuot; refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · -- §5.4: Exact v_min ↦ v_min + 2 right-diagonal unitary gauge!
    intro b v_min p k r
    let h : ZMod (2 * 3 ^ (b + 1)) := ((3 ^ (b + 1) : ℕ) : ZMod (2 * 3 ^ (b + 1)))
    have hzh : charTwoThreePow b (-(r + h)) = -charTwoThreePow b (-r) := by
      rw [neg_add, charTwoThreePow_add_w16, charTwoThreePow_neg_half_w16]; ring
    have hf1 : geomFilter3W16 b (v_min + 2) p r = (charTwoThreePow b (-r)) ^ 2 * geomFilter3W16 b v_min p r := by
      unfold geomFilter3W16; rw [pow_add]; ring
    have hf2 : geomFilter3W16 b (v_min + 2) p (r + h) =
        (charTwoThreePow b (-r)) ^ 2 * geomFilter3W16 b v_min p (r + h) := by
      unfold geomFilter3W16; rw [pow_add, hzh, neg_sq]; ring
    have hgauge : shellTransfer3W16 b (v_min + 2) p k r =
        (charTwoThreePow b (-r)) ^ 2 * shellTransfer3W16 b v_min p k r := by
      unfold shellTransfer3W16; dsimp only
      change jacobiHadamardKernel b k r * geomFilter3W16 b (v_min + 2) p r +
          jacobiHadamardKernel b k (r + h) * geomFilter3W16 b (v_min + 2) p (r + h) =
        (charTwoThreePow b (-r)) ^ 2 * (jacobiHadamardKernel b k r * geomFilter3W16 b v_min p r +
          jacobiHadamardKernel b k (r + h) * geomFilter3W16 b v_min p (r + h))
      rw [hf1, hf2]; ring
    refine ⟨hgauge, ?_⟩
    rw [hgauge, norm_mul, norm_pow, norm_charTwoThreePow_w16, one_pow, one_mul]

-- ============================================================================
-- §6. MASTER CAPSTONE
-- ============================================================================

/-- **PHASE 25 PILLAR 1 WAVE 16 MASTER CAPSTONE (`[KH1A]` + `[KG1]` + `[KH1B]` + `[KI1]` + `[KJ1A]` + `[KJ1B]` + `[JW1A]` + `[KF1]`)**:
Combines all five unconditional Wall-1 breakthroughs:
1. Universal general-base `(m, g)` `g`-adic injectivity (`v_min ≥ 1`), universal `L ≤ 3` zero-collision
   even at `v_min = 0`, exact `L = 4` `SHIFT` criterion, exact `g = 2` uniqueness of Mersenne `L = 4`
   `SHIFT` collisions, and controlled `(m, g)` dichotomy (`(3,2),(5,2),(7,2)` vs `(3,5),(5,3),(7,3),(7,4)`).
2. Exact physical-to-Fourier Poisson–Parseval shell-ratio & lag-`d` autocorrelation bridge (`HasSum` +
   exact finite wrapped sum + lag-`1` dominance tail bound + `tFourIter` cycle-shift link + critical cone).
3. Exact `0.00` mod-`3` martingale cancellation & telescoping of `C_1(N)`, universal lag-`d` mod-`3`
   zero-class law, AND unconditional instantiation on Tao's actual `syrMeasure` (`taoFullDens`, single & multi-step).
4. Universal `3`-line ALL-`(m, g, p, v_min, N)` exact shell-`L^2` conservation law (ZERO Fourier!)
   and universal ALL-`v_min` `1`-step affine `R_N` correlation identity (`SHIFT (8,2)`, `TRUE (2,2)`, `V ≥ 2 (8,8)`).
5. Universal `m`-adic Fermat-quotient LTE & `k`-independent stationary-phase Hessian Legendre-symbol law
   + exact `v_min ↦ v_min + 2` right-diagonal unitary gauge on `jacobiHadamardKernel`. -/
theorem wall_one_general_base_shift_dichotomy_poisson_parseval_telescoping_and_exact_shell_conservation_master :
    (∀ (g a A B : ℕ), 2 ≤ g → 1 ≤ a → 1 ≤ B → B < A →
      (g - 1) * (g ^ a - 1) * ((g ^ a - 1) + 1) = g ^ A - g ^ B → g = 2 ∧ B = a ∧ A = 2 * a) ∧
    (∀ (N : ℕ) (p : ℝ) (f : ZMod (3 ^ N) → ℝ), 1 ≤ N → 0 < p → p < 1 →
      0 < ∑ u : ZMod (3 ^ N), f u ^ 2 →
      (∀ x : ZMod (3 ^ (N - 1)),
        ∑ z ∈ (Finset.univ : Finset (ZMod (3 ^ N))).filter
          (fun z => ((z.val : ℕ) : ZMod (3 ^ (N - 1))) = x), f z = 0) →
      let PR := (Finset.univ : Finset (ZMod (3 ^ N))).filter (fun r => r.val % 3 ≠ 0)
      ∑ r ∈ PR, poissonShellWeight N p r * specProb3 N f r =
        (3 * p / (2 - p)) * (1 + ∑' d : ℕ, 2 * (1 - p) ^ (2 * (d + 1)) * cycleLagCorr N f (d + 1))) ∧
    (∀ (N : ℕ), 2 ≤ N →
      let δ := shellMartDiff3 N (taoFullDens N) (taoFullDens (N - 1))
      (∀ y : ZMod (3 ^ N), y.val % 3 = 0 ∨ y.val % 3 = 2 → δ y * δ (4 * y + 1) = 0) ∧
      (((3 ^ N : ℕ) : ℝ)⁻¹) * ∑ y : ZMod (3 ^ N), δ y * δ (4 * y + 1) =
        (1 / 3 : ℝ) * (modOneCrossCorr3 N (taoFullDens N) - modOneCrossCorr3 (N - 1) (taoFullDens (N - 1)))) ∧
    (∀ (α : Type) [Fintype α] (T : α ≃ α) (m L : ℕ) (p : ℝ) (h G : α → ℝ) (E_next : ℝ),
      0 < Fintype.card α → 1 ≤ L → 0 < p → p < 1 →
      (∀ y : α, G y = h y + (1 - p) ^ L * G (T y)) →
      E_next = ((m : ℝ) * p ^ 2 * ∑ j ∈ Finset.range L, (1 - p) ^ (2 * j)) *
        (((Fintype.card α : ℝ)⁻¹) * ∑ y : α, G y ^ 2) →
      E_next = ((m : ℝ) * p / (2 - p)) * (((Fintype.card α : ℝ)⁻¹) * ∑ y : α, h y ^ 2) +
        2 * ((m : ℝ) * p / (2 - p)) * (1 - p) ^ L * (((Fintype.card α : ℝ)⁻¹) * ∑ y : α, h y * G (T y))) ∧
    (∀ (N v_min : ℕ) (p : ℝ) (G : ZMod (3 ^ N) → ℝ), 0 < p → p < 1 →
      let k := v_min / 2
      let a : ℕ := if v_min % 2 = 0 then 8 else 2
      let b : ℕ := 2 * 4 ^ k
      modOneCrossCorr3 (N + 1) (syrLift3FromG N v_min p G) =
        9 * p ^ 2 * (1 - p) * ((((3 ^ N : ℕ) : ℝ)⁻¹) *
          ∑ w ∈ (Finset.univ : Finset (ZMod (3 ^ (N + 1)))).filter (fun w => w.val % 3 = 1),
            G (((w.val / 3 : ℕ) : ZMod (3 ^ N))) *
              G (((((a : ZMod (3 ^ (N + 1))) * w + (b : ZMod (3 ^ (N + 1)))).val / 3 : ℕ) : ZMod (3 ^ N))))) ∧
    (∀ (b v_min : ℕ) (p : ℝ) (k : ZMod (3 ^ (b + 2))) (r : ZMod (2 * 3 ^ (b + 1))),
      shellTransfer3W16 b (v_min + 2) p k r =
        (charTwoThreePow b (-r)) ^ 2 * shellTransfer3W16 b v_min p k r) :=
  ⟨universal_general_base_injectivity_L3_zero_collision_and_mersenne_g2_uniqueness.2.2.2.1,
   fun N p f hN hp0 hp1 hf hproj =>
     (exact_poisson_parseval_shell_ratio_and_lag_autocorrelation_bridge.2.2.1 N p f hN hp0 hp1 hf hproj).2.2.2.2.2.1,
   exact_mod_three_martingale_cancellation_telescoping_and_lag_d_zero_classes.2.2.1,
   fun α _ T m L p h G E_next hc hL hp0 hp1 hrec hE =>
     (universal_all_mg_exact_shell_l2_conservation_and_all_vmin_affine_RN_identity.1 α T m L p h G E_next hc hL hp0 hp1 hrec hE).1,
   universal_all_mg_exact_shell_l2_conservation_and_all_vmin_affine_RN_identity.2.2,
   fun b v_min p k r =>
     (universal_madic_fermat_quotient_hessian_k_independence_and_two_step_column_gauge.2.2.2 b v_min p k r).1⟩

end WallOneGeneralBaseShiftDichotomyPoissonParsevalBridgeModThreeMartingaleTelescopingAndExactShellConservation

end
