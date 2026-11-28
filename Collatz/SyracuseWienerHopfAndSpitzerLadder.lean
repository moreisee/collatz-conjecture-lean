module

public import Collatz.CollatzArcsineLaw
public import Collatz.CollatzDonskerReflection
public import Collatz.CollatzDonskerTightness
public import Collatz.CollatzLocalTimeAndSignChanges
public import Collatz.CollatzMultiBlockTV
public import Collatz.CollatzRenewalAndInspectionParadox
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.ENat.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Exact Wiener–Hopf Factorization, Dual Catalan First-Passage Laws, & `2×` Spitzer Asymmetry for Syracuse Walks

This module formalizes the exact ladder-epoch / Wiener–Hopf structure of the zero-drift
asymmetric Syracuse valuation walk `Y_k := 2 k - ∑_{j=0}^{k-1} v_j` (`Δ_k = 2 - v_k ∈ {1, 0, -1, -2, ...}`,
skip-free upward with infinite geometric downward jumps `v_j ~ Geom(1/2)`), with zero infinite
series, zero measure-theoretic machinery, and strictly standard Lean foundations:

1. **Part 1 (`WienerHopfAndDualCatalanLaws`) — Dual Catalan First-Passage Laws, Exact `2×` Spitzer Asymmetry,
   & Rational Wiener–Hopf Factorization**:
   - Exact ascending first-passage law `ℙ(τ_+ = n) = catalanNum (n - 1) / 2^(2 * n - 1)` and survival tail
     `ℙ(τ_+ > N) = Nat.choose (2 * N) N / 2^(2 * N) = centralBinomProb N`.
   - Exact descending shifted-Catalan first-passage law `ℙ(τ_- = n) = catalanNum n / 2^(2 * n)` and survival tail
     `ℙ(τ_- > N) = (2 * N + 1) * Nat.choose (2 * N) N / ((N + 1) * 2^(2 * N)) = 2 * centralBinomProb (N + 1)`.
   - Exact `2×` Spitzer asymmetry: pointwise ratio `(2 * n - 1) / (n + 1)` (`< 1` at `n = 1`, `= 1` at `n = 2`,
     `> 1` for `n ≥ 3`, limit `2`) and survival ratio `(2 * N + 1) / (N + 1) = 2 - 1 / (N + 1) → 2`.
   - Exact generating functions `G_+(s) = 1 - √(1 - s)` and `G_-(s) = (2 - s - 2 √(1 - s)) / s` via finite-sum
     convergence on `[0, 1]`, polynomial Wiener–Hopf factorization
     `2 - s * z - z⁻¹ = (1 - G_+(s) * z) * (1 + √(1 - s) - z⁻¹)`, and three-factor Spitzer–Wiener–Hopf
     decomposition `1 - s * (z / (2 - z⁻¹)) = (1 - G_+(s) * z) * (1 - G_0(s)) * (1 - G_-(s) * (z⁻¹ / (2 - z⁻¹)))`.
2. **Part 2 (`MemorylessLadderHeightAndBallotLaw`) — Memoryless Descending Ladder Height & Ballot Maximum Law**:
   - Exact memoryless overshoot & independence from `τ_-`:
     `ℙ(τ_- = n ∧ H_- = r) = ℙ(τ_- = n) * 2^(-r)` (`H_- ~ Geom(1/2)`, mean `𝔼[H_-] = 2` vs `𝔼[H_+] = 1`).
   - Exact higher-level ballot first-passage law `ℙ(τ_r = n) = (r / (2 * n - r)) * C(2 * n - r, n) / 2^(2 * n - r)`
     and exact running-maximum identity `ℙ(max_{0 ≤ j ≤ k} Y_j ≥ r) = ∑_{n=r}^k ℙ(τ_r = n)`.
3. **Part 3 (`TwoAdicCylinderRealization`) — Exact Zero-Error `2`-Adic Cylinder Realization on Odd Collatz Integers**:
   - `syrAscFirstPass`, `syrDescFirstPass` (in `ℕ∞`), `syrDescOvershoot`, `syrMaxExcursion`, and
     exact finite-cylinder identities on `OddRes(2 n)`, `OddRes(2 N + 1)`, and `OddRes(2 n + r + 1)`.
4. **Part 4 (`OddIccTransportAndSpitzerAsymmetry`) — Natural-Density, Sharp Full-Terras, & `4.82×`-Past-Terras Transport**:
   - Exact fixed-`m` and fixed-`(m, r)` natural-density limits on `oddIcc X`.
   - Sharp full-Terras (`0 < c < 1 / (2 log 2)`) `1/√(π N)` ascending survival, `2/√(π N)` descending survival,
     and `2×` Spitzer asymmetry ratio with exponential power-saving error `≤ 2^(2 N + 1) / X`.
   - Full `4.82×`-past-Terras (`0 ≤ c < 1 / log(4/3)`) multi-block TV transport (`CollatzMultiBlockTV`)
     giving exact shifted-start `1/√(π m)`, `2/√(π m)`, and `2×` Spitzer asymmetry laws at every macroscopic time
     `t = ⌊c log X⌋₊` and window `m = ⌊c' log X⌋₊`, plus `t = 0` `O(1 / √N)` survival decay for all `0 < c < 1 / log(4/3)`.
5. **Part 5 (`SyracuseWienerHopfMaster`)**: Master Capstone `syracuse_wiener_hopf_and_spitzer_ladder_master`.
-/

@[expose] public section

open scoped BigOperators Classical

/-! ## Part 1: Exact Dual Catalan First-Passage Laws, `2×` Spitzer Asymmetry, & Wiener–Hopf Factorization -/

section WienerHopfAndDualCatalanLaws

/-- The `n`-th Catalan number `C_n = Nat.choose (2 * n) n / (n + 1)`. -/
def catalanNum (n : ℕ) : ℕ :=
  Nat.choose (2 * n) n / (n + 1)

theorem catalanNum_zero : catalanNum 0 = 1 := rfl
theorem catalanNum_one : catalanNum 1 = 1 := rfl
theorem catalanNum_two : catalanNum 2 = 2 := rfl
theorem catalanNum_three : catalanNum 3 = 5 := rfl

private theorem choose_two_mul_succ_mul (n : ℕ) :
    (n + 1) * Nat.choose (2 * n) (n + 1) = n * Nat.choose (2 * n) n := by
  have h := Nat.choose_succ_right_eq (2 * n) n
  have hsub : 2 * n - n = n := by omega
  rw [hsub] at h
  linarith only [h]

private theorem choose_two_mul_succ_le (n : ℕ) :
    Nat.choose (2 * n) (n + 1) ≤ Nat.choose (2 * n) n := by
  have h := choose_two_mul_succ_mul n
  nlinarith only [h]

/-- Exact difference identity `catalanNum n = C(2n, n) - C(2n, n + 1)`. -/
theorem catalanNum_eq_sub (n : ℕ) :
    catalanNum n = Nat.choose (2 * n) n - Nat.choose (2 * n) (n + 1) := by
  unfold catalanNum
  have hmul := choose_two_mul_succ_mul n
  have hle := choose_two_mul_succ_le n
  have hdiv : Nat.choose (2 * n) n = (n + 1) * (Nat.choose (2 * n) n - Nat.choose (2 * n) (n + 1)) := by
    have h1 : (n + 1) * (Nat.choose (2 * n) n - Nat.choose (2 * n) (n + 1)) +
        (n + 1) * Nat.choose (2 * n) (n + 1) = (n + 1) * Nat.choose (2 * n) n := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hle]
    nlinarith only [h1, hmul]
  nth_rw 1 [hdiv]
  rw [Nat.mul_div_cancel_left _ (Nat.succ_pos n)]

/-- Exact divisibility identity `(n + 1) * catalanNum n = C(2n, n)`. -/
theorem catalanNum_mul_succ (n : ℕ) :
    (n + 1) * catalanNum n = Nat.choose (2 * n) n := by
  rw [catalanNum_eq_sub]
  have hmul := choose_two_mul_succ_mul n
  have hle := choose_two_mul_succ_le n
  have h1 : (n + 1) * (Nat.choose (2 * n) n - Nat.choose (2 * n) (n + 1)) +
      (n + 1) * Nat.choose (2 * n) (n + 1) = (n + 1) * Nat.choose (2 * n) n := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hle]
  nlinarith only [h1, hmul]

theorem catalanNum_pos (n : ℕ) : 0 < catalanNum n := by
  have h := catalanNum_mul_succ n
  have hpos : 0 < Nat.choose (2 * n) n := Nat.choose_pos (by omega)
  nlinarith only [h, hpos]

private theorem choose_two_mul_succ_step (n : ℕ) :
    (n + 1) * Nat.choose (2 * (n + 1)) (n + 1) = 2 * (2 * n + 1) * Nat.choose (2 * n) n := by
  have h1 : Nat.choose (2 * n + 2) (n + 1) =
      Nat.choose (2 * n + 1) n + Nat.choose (2 * n + 1) (n + 1) :=
    Nat.choose_succ_succ (2 * n + 1) n
  have hsym : Nat.choose (2 * n + 1) (n + 1) = Nat.choose (2 * n + 1) n := by
    rw [← Nat.choose_symm (show n ≤ 2 * n + 1 by omega), show 2 * n + 1 - n = n + 1 by omega]
  have h2 : (n + 1) * Nat.choose (2 * n + 1) (n + 1) = (2 * n + 1) * Nat.choose (2 * n) n := by
    have := Nat.add_one_mul_choose_eq (2 * n) n
    linarith only [this]
  rw [show 2 * (n + 1) = 2 * n + 2 by omega, h1, hsym]
  nlinarith only [h2, hsym]

/-- Exact one-step Catalan ratio identity `(n + 2) * catalanNum (n + 1) = 2 * (2 * n + 1) * catalanNum n`. -/
theorem catalanNum_succ_mul (n : ℕ) :
    (n + 2) * catalanNum (n + 1) = 2 * (2 * n + 1) * catalanNum n := by
  have h1 := catalanNum_mul_succ (n + 1)
  have h2 := catalanNum_mul_succ n
  have h3 := choose_two_mul_succ_step n
  have h4 : (n + 1) * ((n + 2) * catalanNum (n + 1)) = (n + 1) * (2 * (2 * n + 1) * catalanNum n) := by
    calc (n + 1) * ((n + 2) * catalanNum (n + 1))
        = (n + 1) * Nat.choose (2 * (n + 1)) (n + 1) := by rw [h1]
      _ = 2 * (2 * n + 1) * Nat.choose (2 * n) n := h3
      _ = 2 * (2 * n + 1) * ((n + 1) * catalanNum n) := by rw [← h2]
      _ = (n + 1) * (2 * (2 * n + 1) * catalanNum n) := by ring
  exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos n) h4

/-- Exact ascending survival telescoping identity:
`centralBinomProb m - centralBinomProb (m + 1) = catalanNum m / 2^(2m + 1)`. -/
theorem centralBinomProb_sub_succ (m : ℕ) :
    centralBinomProb m - centralBinomProb (m + 1) =
      (catalanNum m : ℝ) / (2 : ℝ) ^ (2 * m + 1) := by
  unfold centralBinomProb
  have hstep : ((m + 1 : ℕ) : ℝ) * (Nat.choose (2 * (m + 1)) (m + 1) : ℝ) =
      2 * ((2 * m + 1 : ℕ) : ℝ) * (Nat.choose (2 * m) m : ℝ) := by
    exact_mod_cast choose_two_mul_succ_step m
  have hcat : ((m + 1 : ℕ) : ℝ) * (catalanNum m : ℝ) = (Nat.choose (2 * m) m : ℝ) := by
    exact_mod_cast catalanNum_mul_succ m
  have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  have h4pow : (4 : ℝ) ^ m = (2 : ℝ) ^ (2 * m) := by
    rw [pow_mul]; norm_num
  have h4succ : (4 : ℝ) ^ (m + 1) = 4 * (2 : ℝ) ^ (2 * m) := by
    rw [pow_succ, h4pow]; ring
  have h2succ : (2 : ℝ) ^ (2 * m + 1) = 2 * (2 : ℝ) ^ (2 * m) := by
    rw [pow_succ]; ring
  rw [h4pow, h4succ, h2succ]
  field_simp [hm1_ne]
  push_cast at hstep hcat ⊢
  nlinarith only [hstep, hcat]

/-- Exact descending survival closed form:
`2 * centralBinomProb (N + 1) = (2 * N + 1) * C(2 * N, N) / ((N + 1) * 2^(2 * N))`. -/
theorem two_centralBinomProb_succ_eq (N : ℕ) :
    2 * centralBinomProb (N + 1) =
      ((2 * N + 1 : ℕ) : ℝ) * (Nat.choose (2 * N) N : ℝ) /
        (((N + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (2 * N)) := by
  unfold centralBinomProb
  have hstep : ((N + 1 : ℕ) : ℝ) * (Nat.choose (2 * (N + 1)) (N + 1) : ℝ) =
      2 * ((2 * N + 1 : ℕ) : ℝ) * (Nat.choose (2 * N) N : ℝ) := by
    exact_mod_cast choose_two_mul_succ_step N
  have hN1_ne : ((N + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)
  have h4succ : (4 : ℝ) ^ (N + 1) = 4 * (2 : ℝ) ^ (2 * N) := by
    rw [pow_succ, show (4 : ℝ) ^ N = (2 : ℝ) ^ (2 * N) by rw [pow_mul]; norm_num]; ring
  rw [h4succ]
  field_simp [hN1_ne]
  linarith only [hstep]

/-- Exact descending survival ratio to `centralBinomProb N`:
`2 * centralBinomProb (N + 1) = ((2 * N + 1) / (N + 1)) * centralBinomProb N`. -/
theorem two_centralBinomProb_succ_eq_ratio (N : ℕ) :
    2 * centralBinomProb (N + 1) =
      (((2 * N + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ)) * centralBinomProb N := by
  rw [two_centralBinomProb_succ_eq]
  unfold centralBinomProb
  have h4pow : (4 : ℝ) ^ N = (2 : ℝ) ^ (2 * N) := by rw [pow_mul]; norm_num
  rw [h4pow]; ring

/-- Exact descending survival telescoping identity:
`2 * centralBinomProb n - 2 * centralBinomProb (n + 1) = catalanNum n / 2^(2 * n)`. -/
theorem two_centralBinomProb_sub_succ (n : ℕ) :
    2 * centralBinomProb n - 2 * centralBinomProb (n + 1) =
      (catalanNum n : ℝ) / (2 : ℝ) ^ (2 * n) := by
  have h := centralBinomProb_sub_succ n
  have h2 : (2 : ℝ) ^ (2 * n + 1) = 2 * (2 : ℝ) ^ (2 * n) := by rw [pow_succ]; ring
  rw [h2] at h
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (2 * n) := by positivity
  field_simp [hpos.ne'] at h ⊢
  linarith only [h]

/-! ### Exact SSRW Binomial, Dyck, Reflection, and Ballot Counts -/

private theorem ssrwStep_not (b : Bool) : ssrwStep (!b) = -ssrwStep b := by
  cases b <;> rfl

private theorem ssrwPos_pred_succ {N k : ℕ} (hk : 1 ≤ k) (hkN : k ≤ N) (w : Fin N → Bool) :
    ssrwPos k w = ssrwPos (k - 1) w + ssrwStep (w ⟨k - 1, by omega⟩) := by
  have h := ssrwPos_succ (N := N) (k := k - 1) (by omega) w
  rwa [show k - 1 + 1 = k by omega] at h

private theorem ssrwPos_mod_two {N : ℕ} (w : Fin N → Bool) {t : ℕ} (ht : t ≤ N) :
    ssrwPos t w % 2 = (t : ℤ) % 2 := by
  induction t with
  | zero => simp [ssrwPos_zero]
  | succ k ih =>
      rw [ssrwPos_succ (by omega : k < N), Int.add_emod, ih (by omega)]
      cases w ⟨k, by omega⟩ <;> simp [ssrwStep]

private theorem ssrwProb_eq_card_div {N : ℕ} (P : (Fin N → Bool) → Prop) [DecidablePred P] :
    ssrwProb N P = (((Finset.univ : Finset (Fin N → Bool)).filter P).card : ℝ) / (2 : ℝ) ^ N := by
  unfold ssrwProb
  congr 2
  exact congrArg Finset.card (Finset.filter_congr_decidable _ _ _)

/-- Exact SSRW endpoint probability `ℙ(W_N = 2 * k - N) = C(N, k) / 2^N` (`0 ≤ k ≤ N`). -/
theorem ssrwProb_pos_eq_choose {N k : ℕ} (hk : k ≤ N) :
    ssrwProb N (fun w => ssrwPos N w = 2 * (k : ℤ) - (N : ℤ)) =
      (Nat.choose N k : ℝ) / (2 : ℝ) ^ N := by
  have _ := hk
  unfold ssrwProb
  congr 1
  have hbij :
      ((Finset.univ : Finset (Fin N → Bool)).filter
          (fun w => ssrwPos N w = 2 * (k : ℤ) - (N : ℤ))).card =
        ((Finset.univ : Finset (Fin N)).powersetCard k).card := by
    refine Finset.card_bij (fun w _ => (Finset.univ : Finset (Fin N)).filter (fun i => w i = true)) ?_ ?_ ?_
    · intro w hw
      have heq : ssrwPos N w = 2 * (k : ℤ) - (N : ℤ) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw; exact hw
      rw [ssrwPos_eq_two_mul_card_sub] at heq
      have hcard : ((Finset.univ : Finset (Fin N)).filter (fun i => w i = true)).card = k := by omega
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard⟩
    · intro w₁ _ w₂ _ hEq
      funext i
      have hmem : (w₁ i = true) ↔ (w₂ i = true) := by
        have := Finset.ext_iff.mp hEq i
        simpa using this
      cases hw1 : w₁ i <;> cases hw2 : w₂ i <;> simp_all
    · intro s hs
      rcases Finset.mem_powersetCard.mp hs with ⟨_, hscard⟩
      refine ⟨fun i => decide (i ∈ s), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [ssrwPos_eq_two_mul_card_sub]
        have hfilt : (Finset.univ : Finset (Fin N)).filter (fun i => decide (i ∈ s) = true) = s := by
          ext i; simp
        rw [hfilt, hscard]
      · ext i; simp
  have hnat : ((Finset.univ : Finset (Fin N → Bool)).filter
      (fun w => ssrwPos N w = 2 * (k : ℤ) - (N : ℤ))).card = Nat.choose N k := by
    rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  exact_mod_cast hnat

/-- Exact SSRW stay-above-`-1` probability `ℙ(∀ t ≤ 2N, -1 ≤ W_t) = 2 * centralBinomProb (N + 1)`
via 1-step prepending bijection into `ssrwProb_stay_nonpos_odd N`! -/
theorem ssrwProb_stay_ge_neg_one_even (N : ℕ) :
    ssrwProb (2 * N) (fun w => ∀ t ≤ 2 * N, (-1 : ℤ) ≤ ssrwPos t w) =
      2 * centralBinomProb (N + 1) := by
  have hneg : ssrwProb (2 * N) (fun w => ∀ t ≤ 2 * N, (-1 : ℤ) ≤ ssrwPos t w) =
      ssrwProb (2 * N) (fun w => ∀ t ≤ 2 * N, ssrwPos t w ≤ 1) := by
    rw [← ssrwProb_neg]
    exact ssrwProb_congr _ fun w => forall₂_congr fun t _ => by rw [ssrwPos_neg]; omega
  rw [hneg, ← ssrwProb_stay_nonpos_odd N]
  unfold ssrwProb
  have hpow : (2 : ℝ) ^ (2 * N + 1) = 2 * (2 : ℝ) ^ (2 * N) := by rw [pow_succ]; ring
  rw [hpow, show ∀ a b : ℝ, 2 * (a / (2 * b)) = a / b from fun a b => by ring]
  congr 1; norm_cast
  -- Prepending `false` maps `{w : Fin (2N) → Bool | ∀ t ≤ 2N, W_t(w) ≤ 1}` bijectively
  -- onto `{w' : Fin (2N + 1) → Bool | ∀ t ≤ 2N + 1, W_t(w') ≤ 0}`!
  let prep : (Fin (2 * N) → Bool) → (Fin (2 * N + 1) → Bool) :=
    fun w i => if hi : i.val = 0 then false else w ⟨i.val - 1, by omega⟩
  have hprep_pos : ∀ (w : Fin (2 * N) → Bool) (t : ℕ), t ≤ 2 * N →
      ssrwPos (t + 1) (prep w) = ssrwPos t w - 1 := by
    intro w t ht
    induction t with
    | zero =>
        rw [ssrwPos_succ (by omega), ssrwPos_zero, ssrwPos_zero]
        simp [prep, ssrwStep]
    | succ m ih =>
        rw [ssrwPos_succ (by omega : m + 1 < 2 * N + 1), ih (by omega),
          ssrwPos_succ (by omega : m < 2 * N)]
        have hval : prep w ⟨m + 1, by omega⟩ = w ⟨m, by omega⟩ := by
          simp [prep]
        rw [hval]; ring
  refine Finset.card_bij (fun w _ => prep w) ?_ ?_ ?_
  · intro w hw
    have hwle := (Finset.mem_filter.mp hw).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun t ht => ?_⟩
    cases t with
    | zero => rw [ssrwPos_zero]
    | succ m =>
        rw [hprep_pos w m (by omega)]
        have := hwle m (by omega); omega
  · intro w₁ _ w₂ _ hEq
    funext i
    have h := congrFun hEq ⟨i.val + 1, by omega⟩
    simpa [prep] using h
  · intro w' hw'
    have hw'le := (Finset.mem_filter.mp hw').2
    have h0 : w' ⟨0, by omega⟩ = false := by
      have h1 := hw'le 1 (by omega)
      rw [ssrwPos_succ (by omega), ssrwPos_zero] at h1
      cases hb : w' ⟨0, by omega⟩
      · rfl
      · rw [hb] at h1; simp [ssrwStep] at h1
    let w : Fin (2 * N) → Bool := fun i => w' ⟨i.val + 1, by omega⟩
    have hpw : prep w = w' := by
      funext i
      by_cases hi : i.val = 0
      · simp only [prep, hi, ↓reduceDIte]
        have hfin : i = ⟨0, by omega⟩ := Fin.ext hi
        rw [hfin, h0]
      · simp only [prep, hi, ↓reduceDIte, w]
        have hfin : (⟨i.val - 1 + 1, by omega⟩ : Fin (2 * N + 1)) = i := Fin.ext (by dsimp; omega)
        rw [hfin]
    refine ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun t ht => ?_⟩, hpw⟩
    have h1 := hw'le (t + 1) (by omega)
    rw [← hpw, hprep_pos w t ht] at h1
    omega

/-- Exact ballot reflection identity for nonpositive paths ending at `-(r - 1)`:
for `1 ≤ r ≤ m` and `L := 2 * m - r - 1`:
`ssrwProb L (fun w => (∀ t ≤ L, ssrwPos t w ≤ 0) ∧ ssrwPos L w = -((r - 1 : ℕ) : ℤ)) = (r / (2 * m - r)) * C(2 * m - r, m) / 2 ^ L`. -/
private theorem ssrwProb_nonpos_end {r m : ℕ} (hr : 1 ≤ r) (hrm : r ≤ m) :
    ssrwProb (2 * m - r - 1)
        (fun w => (∀ t ≤ 2 * m - r - 1, ssrwPos t w ≤ 0) ∧ ssrwPos (2 * m - r - 1) w = -((r - 1 : ℕ) : ℤ)) =
      ((Nat.choose (2 * m - r - 1) (m - r) : ℝ) - (Nat.choose (2 * m - r - 1) m : ℝ)) /
        (2 : ℝ) ^ (2 * m - r - 1) := by
  set L : ℕ := 2 * m - r - 1
  set b : ℤ := -((r - 1 : ℕ) : ℤ)
  -- Split `W_L = b` into `(∀ t ≤ L, W_t ≤ 0) ∧ W_L = b` plus `(∃ t ≤ L, 1 ≤ W_t) ∧ W_L = b`:
  have hsplit : ssrwProb L (fun w => ssrwPos L w = b) =
      ssrwProb L (fun w => (∀ t ≤ L, ssrwPos t w ≤ 0) ∧ ssrwPos L w = b) +
      ssrwProb L (fun w => (∃ t ≤ L, (1 : ℤ) ≤ ssrwPos t w) ∧ ssrwPos L w = b) := by
    unfold ssrwProb; rw [← add_div]; congr 1; norm_cast
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      constructor
      · intro hb
        by_cases hall : ∀ t ≤ L, ssrwPos t w ≤ 0
        · exact Or.inl ⟨hall, hb⟩
        · push Not at hall; rcases hall with ⟨t, ht, hgt⟩; exact Or.inr ⟨⟨t, ht, by omega⟩, hb⟩
      · rintro (⟨_, hb⟩ | ⟨_, hb⟩) <;> exact hb
    · rw [Finset.disjoint_left]
      intro w h1 h2
      rcases (Finset.mem_filter.mp h1).2 with ⟨hall, _⟩
      rcases (Finset.mem_filter.mp h2).2 with ⟨⟨t, ht, hge⟩, _⟩
      have := hall t ht; omega
  -- Evaluate `(∃ t ≤ L, 1 ≤ W_t) ∧ W_L = b` via `ssrw_reflection_joint_max_endpoint` at `b` and `b - 1`:
  have hhit_eq : ssrwProb L (fun w => (∃ t ≤ L, (1 : ℤ) ≤ ssrwPos t w) ∧ ssrwPos L w = b) =
      ssrwProb L (fun w => ssrwPos L w = 2 - b) := by
    have hdiff1 : ssrwProb L (fun w => (∃ t ≤ L, (1 : ℤ) ≤ ssrwPos t w) ∧ ssrwPos L w ≤ b) =
        ssrwProb L (fun w => (∃ t ≤ L, (1 : ℤ) ≤ ssrwPos t w) ∧ ssrwPos L w = b) +
        ssrwProb L (fun w => (∃ t ≤ L, (1 : ℤ) ≤ ssrwPos t w) ∧ ssrwPos L w ≤ b - 1) := by
      unfold ssrwProb; rw [← add_div]; congr 1; norm_cast
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        constructor
        · rintro ⟨hex, hle⟩
          rcases eq_or_lt_of_le hle with heq | hlt
          · exact Or.inl ⟨hex, heq⟩
          · exact Or.inr ⟨hex, by omega⟩
        · rintro (⟨hex, heq⟩ | ⟨hex, hle⟩)
          · exact ⟨hex, heq.le⟩
          · exact ⟨hex, by omega⟩
      · rw [Finset.disjoint_left]; intro w h1 h2
        have h1' := (Finset.mem_filter.mp h1).2; have h2' := (Finset.mem_filter.mp h2).2; omega
    have hdiff2 : ssrwProb L (fun w => 2 - b ≤ ssrwPos L w) =
        ssrwProb L (fun w => ssrwPos L w = 2 - b) +
        ssrwProb L (fun w => 2 - (b - 1) ≤ ssrwPos L w) := by
      unfold ssrwProb; rw [← add_div]; congr 1; norm_cast
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; omega
      · rw [Finset.disjoint_left]; intro w h1 h2
        have h1' := (Finset.mem_filter.mp h1).2; have h2' := (Finset.mem_filter.mp h2).2; omega
    have hr1 := ssrw_reflection_joint_max_endpoint L (h := 1) (b := b) (by omega) (by dsimp only [b]; omega)
    have hr2 := ssrw_reflection_joint_max_endpoint L (h := 1) (b := b - 1) (by omega) (by dsimp only [b]; omega)
    have h2b1 : 2 * (1 : ℤ) - b = 2 - b := by ring
    have h2b2 : 2 * (1 : ℤ) - (b - 1) = 2 - (b - 1) := by ring
    rw [h2b1] at hr1; rw [h2b2] at hr2
    linarith only [hdiff1, hdiff2, hr1, hr2]
  -- Evaluate `ℙ(W_L = b)` and `ℙ(W_L = 2 - b)` via `ssrwProb_pos_eq_choose`:
  have hb_eq : b = 2 * ((m - r : ℕ) : ℤ) - (L : ℤ) := by
    dsimp only [b, L]; omega
  have hp1 : ssrwProb L (fun w => ssrwPos L w = b) = (Nat.choose L (m - r) : ℝ) / (2 : ℝ) ^ L := by
    rw [hb_eq]; exact ssrwProb_pos_eq_choose (by dsimp only [L]; omega)
  have hp2 : ssrwProb L (fun w => ssrwPos L w = 2 - b) = (Nat.choose L m : ℝ) / (2 : ℝ) ^ L := by
    by_cases hmr : m ≤ L
    · have h2b_eq : 2 - b = 2 * (m : ℤ) - (L : ℤ) := by dsimp only [b, L]; omega
      rw [h2b_eq]; exact ssrwProb_pos_eq_choose hmr
    · -- Here `m > L` (i.e. `r = m` so `L = m - 1`), so `2 - b = m + 1 > L`, both sides are `0`!
      have hch0 : Nat.choose L m = 0 := Nat.choose_eq_zero_of_lt (by omega)
      rw [hch0, Nat.cast_zero, zero_div]
      unfold ssrwProb; rw [div_eq_zero_iff]; left
      rw [Nat.cast_eq_zero, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro w hw
      have heq : ssrwPos L w = 2 - b := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw; exact hw
      rw [ssrwPos_eq_two_mul_card_sub] at heq
      have hcard_le : ((Finset.univ : Finset (Fin L)).filter (fun i => w i = true)).card ≤ L := by
        simpa using Finset.card_filter_le (Finset.univ : Finset (Fin L)) (fun i => w i = true)
      have hcard_leZ : (((Finset.univ : Finset (Fin L)).filter (fun i => w i = true)).card : ℤ) ≤ (L : ℤ) := by
        exact_mod_cast hcard_le
      dsimp only [b, L] at heq hcard_leZ; omega
  rw [sub_div]
  linarith only [hsplit, hhit_eq, hp1, hp2]

/-- **Exact SSRW Higher-Level First-Passage Ballot Theorem (`ssrwProb_firstHit_pos`)**:
for ALL `1 ≤ r ≤ m`, on `Fin (2 * m - r) → Bool`:
`ℙ((∀ t < 2 * m - r, W_t < r) ∧ W_{2 * m - r} = r) = (r / (2 * m - r)) * C(2 * m - r, m) / 2^(2 * m - r)`. -/
theorem ssrwProb_firstHit_pos {r m : ℕ} (hr : 1 ≤ r) (hrm : r ≤ m) :
    ssrwProb (2 * m - r)
        (fun w => (∀ t < 2 * m - r, ssrwPos t w < (r : ℤ)) ∧ ssrwPos (2 * m - r) w = (r : ℤ)) =
      ((r : ℝ) / ((2 * m - r : ℕ) : ℝ)) * (Nat.choose (2 * m - r) m : ℝ) /
        (2 : ℝ) ^ (2 * m - r) := by
  set T : ℕ := 2 * m - r
  have hT1 : 1 ≤ T := by dsimp only [T]; omega
  set L : ℕ := T - 1
  -- Bijection from `{w : Fin T → Bool | (∀ t < T, W_t(w) < r) ∧ W_T(w) = r}`
  -- to `{v : Fin L → Bool | (∀ t ≤ L, W_t(v) ≤ 0) ∧ W_L(v) = -(r - 1)}`
  -- via reversal (`rev w i = w (T - 1 - i)`), stripping the forced `true` at `0`, and negating!
  have hcard_eq :
      ssrwProb T (fun w => (∀ t < T, ssrwPos t w < (r : ℤ)) ∧ ssrwPos T w = (r : ℤ)) =
        ssrwProb L (fun v => (∀ t ≤ L, ssrwPos t v ≤ 0) ∧ ssrwPos L v = -((r - 1 : ℕ) : ℤ)) / 2 := by
    unfold ssrwProb
    have h2T : (2 : ℝ) ^ T = (2 : ℝ) ^ L * 2 := by
      rw [show T = L + 1 by dsimp only [L]; omega, pow_succ]
    rw [h2T, div_div]
    congr 1; norm_cast
    let fwd : (Fin T → Bool) → (Fin L → Bool) := fun w i => !(w ⟨L - 1 - i.val, by omega⟩)
    let bwd : (Fin L → Bool) → (Fin T → Bool) := fun v j =>
      if hj : j.val = L then true else !(v ⟨L - 1 - j.val, by omega⟩)
    have hpos_fwd : ∀ (w : Fin T → Bool) (t : ℕ), t ≤ L →
        ssrwPos t (fwd w) = ssrwPos (L - t) w - ssrwPos L w := by
      intro w t ht
      induction t with
      | zero => simp [ssrwPos_zero]
      | succ k ih =>
          rw [ssrwPos_succ (by omega : k < L), ih (by omega)]
          have hstep_w : ssrwPos (L - k) w = ssrwPos (L - (k + 1)) w + ssrwStep (w ⟨L - (k + 1), by omega⟩) := by
            rw [show L - k = (L - (k + 1)) + 1 by omega, ssrwPos_succ (by omega)]
          have hidx : (⟨L - 1 - k, by omega⟩ : Fin T) = ⟨L - (k + 1), by omega⟩ := Fin.ext (by dsimp; omega)
          have hsf : ssrwStep (fwd w ⟨k, by omega⟩) = -ssrwStep (w ⟨L - (k + 1), by omega⟩) := by
            dsimp only [fwd]; rw [hidx, ssrwStep_not]
          rw [hsf, hstep_w]; ring
    have hpos_bwd_last : ∀ (v : Fin L → Bool), ssrwPos T (bwd v) = ssrwPos L (bwd v) + 1 := by
      intro v
      rw [ssrwPos_pred_succ hT1 le_rfl (bwd v)]
      have hL_eq : T - 1 = L := rfl
      simp [bwd, hL_eq, ssrwStep]
    have hfb : ∀ (v : Fin L → Bool), fwd (bwd v) = v := by
      intro v; funext i
      have hne : L - 1 - i.val ≠ L := by omega
      simp only [fwd, bwd, hne, ↓reduceDIte, Bool.not_not]
      have hfin : (⟨L - 1 - (L - 1 - i.val), by omega⟩ : Fin L) = i := Fin.ext (by dsimp; omega)
      rw [hfin]
    refine Finset.card_bij (fun w _ => fwd w) ?_ ?_ ?_
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      rcases hw with ⟨hlt, hWT⟩
      have hlast_true : w ⟨L, by omega⟩ = true := by
        have hstep : ssrwPos T w = ssrwPos L w + ssrwStep (w ⟨L, by omega⟩) := ssrwPos_pred_succ hT1 le_rfl w
        have hLlt := hlt L (by omega)
        cases hb : w ⟨L, by omega⟩
        · rw [hb] at hstep; simp [ssrwStep] at hstep; omega
        · rfl
      have hWL : ssrwPos L w = (r : ℤ) - 1 := by
        have hstep : ssrwPos T w = ssrwPos L w + ssrwStep (w ⟨L, by omega⟩) := ssrwPos_pred_succ hT1 le_rfl w
        rw [hlast_true] at hstep; simp [ssrwStep] at hstep; omega
      refine ⟨?_, ?_⟩
      · intro t ht
        rw [hpos_fwd w t ht, hWL]
        have := hlt (L - t) (by omega); omega
      · rw [hpos_fwd w L le_rfl, Nat.sub_self, ssrwPos_zero, hWL]; omega
    · intro w₁ h1 w₂ h2 hEq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      have hl1 : w₁ ⟨L, by omega⟩ = true := by
        rcases h1 with ⟨hlt, hWT⟩
        have hstep : ssrwPos T w₁ = ssrwPos L w₁ + ssrwStep (w₁ ⟨L, by omega⟩) := ssrwPos_pred_succ hT1 le_rfl w₁
        have hLlt := hlt L (by omega)
        cases hb : w₁ ⟨L, by omega⟩
        · rw [hb] at hstep; simp [ssrwStep] at hstep; omega
        · rfl
      have hl2 : w₂ ⟨L, by omega⟩ = true := by
        rcases h2 with ⟨hlt, hWT⟩
        have hstep : ssrwPos T w₂ = ssrwPos L w₂ + ssrwStep (w₂ ⟨L, by omega⟩) := ssrwPos_pred_succ hT1 le_rfl w₂
        have hLlt := hlt L (by omega)
        cases hb : w₂ ⟨L, by omega⟩
        · rw [hb] at hstep; simp [ssrwStep] at hstep; omega
        · rfl
      funext j
      by_cases hj : j.val = L
      · have hfin : j = ⟨L, by omega⟩ := Fin.ext hj
        rw [hfin, hl1, hl2]
      · have h := congrFun hEq ⟨L - 1 - j.val, by omega⟩
        dsimp only [fwd] at h
        have hfin : (⟨L - 1 - (L - 1 - j.val), by omega⟩ : Fin T) = j := Fin.ext (by dsimp; omega)
        rw [hfin] at h
        cases hb1 : w₁ j <;> cases hb2 : w₂ j <;> simp_all
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      rcases hv with ⟨hvle, hvL⟩
      refine ⟨bwd v, ?_, hfb v⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, ?_⟩
      · intro t ht
        have h1 := hpos_fwd (bwd v) (L - t) (by omega)
        have h2 := hpos_fwd (bwd v) L le_rfl
        rw [hfb v] at h1 h2
        rw [Nat.sub_self, ssrwPos_zero] at h2
        rw [show L - (L - t) = t by omega] at h1
        have hle := hvle (L - t) (by omega)
        omega
      · rw [hpos_bwd_last v]
        have h2 := hpos_fwd (bwd v) L le_rfl
        rw [hfb v, Nat.sub_self, ssrwPos_zero] at h2
        omega
  rw [hcard_eq, ssrwProb_nonpos_end hr hrm]
  -- Algebraic binomial identity `(C(2m - r - 1, m - r) - C(2m - r - 1, m)) / 2 = (r / (2m - r)) * C(2m - r, m) / 2`:
  have h2pow : (2 : ℝ) ^ (2 * m - r - 1) * 2 = (2 : ℝ) ^ (2 * m - r) := by
    rw [← pow_succ, show 2 * m - r - 1 + 1 = 2 * m - r by omega]
  rw [div_div, h2pow]
  congr 1
  -- Prove `(2m - r) * (C(2m - r - 1, m - r) - C(2m - r - 1, m)) = r * C(2m - r, m)`:
  have hT_ne : ((2 * m - r : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 : m * Nat.choose (2 * m - r) m = (2 * m - r) * Nat.choose (2 * m - r - 1) (m - 1) := by
    have h := Nat.add_one_mul_choose_eq (2 * m - r - 1) (m - 1)
    rw [show 2 * m - r - 1 + 1 = 2 * m - r by omega, show m - 1 + 1 = m by omega] at h
    linarith only [h]
  have hsym : Nat.choose (2 * m - r - 1) (m - 1) = Nat.choose (2 * m - r - 1) (m - r) := by
    rw [← Nat.choose_symm (show m - 1 ≤ 2 * m - r - 1 by omega),
      show 2 * m - r - 1 - (m - 1) = m - r by omega]
  have h2 : (m - r) * Nat.choose (2 * m - r) m = (2 * m - r) * Nat.choose (2 * m - r - 1) m := by
    by_cases hmr : r = m
    · rw [hmr, Nat.sub_self, zero_mul, Nat.choose_eq_zero_of_lt (show 2 * m - m - 1 < m by omega), mul_zero]
    · have h := Nat.add_one_mul_choose_eq (2 * m - r - 1) (m - r - 1)
      rw [show 2 * m - r - 1 + 1 = 2 * m - r by omega, show m - r - 1 + 1 = m - r by omega] at h
      have hsym1 : Nat.choose (2 * m - r) (m - r) = Nat.choose (2 * m - r) m := by
        rw [← Nat.choose_symm (show m ≤ 2 * m - r by omega), show 2 * m - r - m = m - r by omega]
      have hsym2 : Nat.choose (2 * m - r - 1) (m - r - 1) = Nat.choose (2 * m - r - 1) m := by
        rw [← Nat.choose_symm (show m ≤ 2 * m - r - 1 by omega), show 2 * m - r - 1 - m = m - r - 1 by omega]
      rw [hsym1, hsym2] at h
      linarith only [h]
  have h1R : (m : ℝ) * (Nat.choose (2 * m - r) m : ℝ) =
      ((2 * m - r : ℕ) : ℝ) * (Nat.choose (2 * m - r - 1) (m - r) : ℝ) := by
    rw [← hsym]; exact_mod_cast h1
  have h2R : ((m - r : ℕ) : ℝ) * (Nat.choose (2 * m - r) m : ℝ) =
      ((2 * m - r : ℕ) : ℝ) * (Nat.choose (2 * m - r - 1) m : ℝ) := by
    exact_mod_cast h2
  have hsubR : ((m - r : ℕ) : ℝ) = (m : ℝ) - (r : ℝ) := Nat.cast_sub hrm
  rw [hsubR] at h2R
  field_simp [hT_ne]
  linarith only [h1R, h2R]

/-- Exact Dyck-path count on `Fin (2 * m) → Bool`:
`ℙ((∀ t ≤ 2 * m, 0 ≤ W_t) ∧ W_{2 * m} = 0) = catalanNum m / 2 ^ (2 * m)`. -/
theorem ssrwProb_dyck_even (m : ℕ) :
    ssrwProb (2 * m) (fun w => (∀ t ≤ 2 * m, 0 ≤ ssrwPos t w) ∧ ssrwPos (2 * m) w = 0) =
      (catalanNum m : ℝ) / (2 : ℝ) ^ (2 * m) := by
  have hneg : ssrwProb (2 * m) (fun w => (∀ t ≤ 2 * m, 0 ≤ ssrwPos t w) ∧ ssrwPos (2 * m) w = 0) =
      ssrwProb (2 * m) (fun w => (∀ t ≤ 2 * m, ssrwPos t w ≤ 0) ∧ ssrwPos (2 * m) w = 0) := by
    rw [← ssrwProb_neg (2 * m) (fun w => (∀ t ≤ 2 * m, ssrwPos t w ≤ 0) ∧ ssrwPos (2 * m) w = 0)]
    exact ssrwProb_congr _ fun w => by
      simp only [ssrwPos_neg]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨fun t ht => by have := h1 t ht; omega, by omega⟩
      · rintro ⟨h1, h2⟩; exact ⟨fun t ht => by have := h1 t ht; omega, by omega⟩
  rw [hneg]
  have hball := ssrwProb_nonpos_end (r := 1) (m := m + 1) le_rfl (by omega)
  have hL : 2 * (m + 1) - 1 - 1 = 2 * m := by omega
  have hm1 : m + 1 - 1 = m := by omega
  have h0 : -((1 - 1 : ℕ) : ℤ) = 0 := by norm_num
  rw [hL, hm1, h0] at hball
  rw [hball, catalanNum_eq_sub, Nat.cast_sub (choose_two_mul_succ_le m)]

/-- Exact shifted-Dyck count on `Fin (2 * (n - 1)) → Bool` (`n ≥ 1`):
`ℙ((∀ t ≤ 2 * (n - 1), -1 ≤ W_t) ∧ W_{2 * (n - 1)} = 0) = catalanNum n / 2 ^ (2 * (n - 1))`! -/
theorem ssrwProb_shifted_dyck {n : ℕ} (hn : 1 ≤ n) :
    ssrwProb (2 * (n - 1))
        (fun w => (∀ t ≤ 2 * (n - 1), (-1 : ℤ) ≤ ssrwPos t w) ∧ ssrwPos (2 * (n - 1)) w = 0) =
      (catalanNum n : ℝ) / (2 : ℝ) ^ (2 * (n - 1)) := by
  set m : ℕ := n - 1
  have hn_eq : n = m + 1 := by omega
  rw [hn_eq]
  have hdyck := ssrwProb_dyck_even (m + 1)
  rw [ssrwProb_eq_card_div] at hdyck ⊢
  have h2eq : (2 : ℝ) ^ (2 * (m + 1)) = 4 * (2 : ℝ) ^ (2 * m) := by
    rw [show 2 * (m + 1) = 2 * m + 2 by omega, pow_add]; ring
  rw [h2eq] at hdyck
  -- Every Dyck path of length `2(m + 1)` begins with `true` and ends with `false`;
  -- stripping those two steps is an exact bijection onto shifted-Dyck paths of length `2m`!
  have hcard :
      ((Finset.univ : Finset (Fin (2 * m) → Bool)).filter
          (fun w => (∀ t ≤ 2 * m, (-1 : ℤ) ≤ ssrwPos t w) ∧ ssrwPos (2 * m) w = 0)).card =
      ((Finset.univ : Finset (Fin (2 * (m + 1)) → Bool)).filter
          (fun w => (∀ t ≤ 2 * (m + 1), 0 ≤ ssrwPos t w) ∧ ssrwPos (2 * (m + 1)) w = 0)).card := by
    let wrap : (Fin (2 * m) → Bool) → (Fin (2 * (m + 1)) → Bool) := fun w i =>
      if hi0 : i.val = 0 then true
      else if hiL : i.val = 2 * m + 1 then false
      else w ⟨i.val - 1, by omega⟩
    have hwrap_pos : ∀ (w : Fin (2 * m) → Bool) (t : ℕ), t ≤ 2 * m →
        ssrwPos (t + 1) (wrap w) = ssrwPos t w + 1 := by
      intro w t ht
      induction t with
      | zero =>
          rw [ssrwPos_succ (by omega), ssrwPos_zero, ssrwPos_zero]; simp [wrap, ssrwStep]
      | succ k ih =>
          rw [ssrwPos_succ (by omega : k + 1 < 2 * (m + 1)), ih (by omega),
            ssrwPos_succ (by omega : k < 2 * m)]
          have hval : wrap w ⟨k + 1, by omega⟩ = w ⟨k, by omega⟩ := by
            simp only [wrap, show k + 1 ≠ 0 by omega, show k + 1 ≠ 2 * m + 1 by omega, ↓reduceDIte]
            congr 1
          rw [hval]; ring
    have hwrap_end : ∀ (w : Fin (2 * m) → Bool), ssrwPos (2 * (m + 1)) (wrap w) = ssrwPos (2 * m) w := by
      intro w
      rw [ssrwPos_pred_succ (by omega : 1 ≤ 2 * (m + 1)) le_rfl (wrap w)]
      have hsub : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
      simp only [hsub]
      rw [hwrap_pos w (2 * m) le_rfl]
      simp [wrap, ssrwStep]
    refine Finset.card_bij (fun w _ => wrap w) ?_ ?_ ?_
    · intro w hw
      rcases (Finset.mem_filter.mp hw).2 with ⟨hge, hend⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, by rw [hwrap_end, hend]⟩
      intro t ht
      cases t with
      | zero => rw [ssrwPos_zero]
      | succ k =>
          by_cases hk : k ≤ 2 * m
          · rw [hwrap_pos w k hk]; have := hge k hk; omega
          · have hkeq : k + 1 = 2 * (m + 1) := by omega
            rw [hkeq, hwrap_end, hend]
    · intro w₁ _ w₂ _ hEq
      funext i
      have h := congrFun hEq ⟨i.val + 1, by omega⟩
      simp only [wrap, show i.val + 1 ≠ 0 by omega, show i.val + 1 ≠ 2 * m + 1 by omega, ↓reduceDIte] at h
      simpa using h
    · intro w' hw'
      rcases (Finset.mem_filter.mp hw').2 with ⟨hge', hend'⟩
      have hfirst : w' ⟨0, by omega⟩ = true := by
        have h1 := hge' 1 (by omega)
        rw [ssrwPos_succ (by omega), ssrwPos_zero] at h1
        cases hb : w' ⟨0, by omega⟩
        · rw [hb] at h1; simp [ssrwStep] at h1
        · rfl
      have hlast : w' ⟨2 * m + 1, by omega⟩ = false := by
        have h1 := hge' (2 * m + 1) (by omega)
        have hstep : ssrwPos (2 * (m + 1)) w' = ssrwPos (2 * m + 1) w' + ssrwStep (w' ⟨2 * m + 1, by omega⟩) := by
          have h := ssrwPos_pred_succ (by omega : 1 ≤ 2 * (m + 1)) le_rfl w'
          simpa [show 2 * (m + 1) - 1 = 2 * m + 1 by omega] using h
        cases hb : w' ⟨2 * m + 1, by omega⟩
        · rfl
        · rw [hb] at hstep; simp [ssrwStep] at hstep; omega
      let w : Fin (2 * m) → Bool := fun i => w' ⟨i.val + 1, by omega⟩
      have hww : wrap w = w' := by
        funext i
        dsimp only [wrap]
        split_ifs with hi0 hiL
        · have hfin : i = ⟨0, by omega⟩ := Fin.ext hi0
          rw [hfin, hfirst]
        · have hfin : i = ⟨2 * m + 1, by omega⟩ := Fin.ext hiL
          rw [hfin, hlast]
        · dsimp only [w]
          have hfin : (⟨i.val - 1 + 1, by omega⟩ : Fin (2 * (m + 1))) = i := Fin.ext (by dsimp; omega)
          rw [hfin]
      refine ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, hww⟩
      · intro t ht
        have h1 := hge' (t + 1) (by omega)
        rw [← hww, hwrap_pos w t ht] at h1; omega
      · rw [← hwrap_end w, hww, hend']
  have h4ne : (4 : ℝ) * (2 : ℝ) ^ (2 * m) ≠ 0 := by positivity
  have hmul : (((Finset.univ : Finset (Fin (2 * (m + 1)) → Bool)).filter
        (fun w => (∀ t ≤ 2 * (m + 1), 0 ≤ ssrwPos t w) ∧ ssrwPos (2 * (m + 1)) w = 0)).card : ℝ) =
      (catalanNum (m + 1) : ℝ) := (div_left_inj₀ h4ne).mp hdyck
  have hcardR : (((Finset.univ : Finset (Fin (2 * m) → Bool)).filter
        (fun w => (∀ t ≤ 2 * m, (-1 : ℤ) ≤ ssrwPos t w) ∧ ssrwPos (2 * m) w = 0)).card : ℝ) =
      (catalanNum (m + 1) : ℝ) := by
    rw [← hmul]; exact_mod_cast hcard
  rw [hcardR]

/-- Exact Catalan convolution recurrence `catalanNum (n + 1) = ∑ i ≤ n, catalanNum i * catalanNum (n - i)`
proved via first-return decomposition of Dyck paths of length `2 * (n + 1)`! -/
theorem catalanNum_conv (n : ℕ) :
    catalanNum (n + 1) = ∑ i ∈ Finset.range (n + 1), catalanNum i * catalanNum (n - i) := by
  let dyckSet : ∀ m : ℕ, Finset (Fin (2 * m) → Bool) := fun m =>
    (Finset.univ : Finset (Fin (2 * m) → Bool)).filter
      (fun w => (∀ t ≤ 2 * m, 0 ≤ ssrwPos t w) ∧ ssrwPos (2 * m) w = 0)
  have hcard_dyck : ∀ m : ℕ, (dyckSet m).card = catalanNum m := by
    intro m
    have h := ssrwProb_dyck_even m
    rw [ssrwProb_eq_card_div] at h
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (2 * m) := by positivity
    have hR : ((dyckSet m).card : ℝ) = (catalanNum m : ℝ) := (div_left_inj₀ hpos.ne').mp h
    exact_mod_cast hR
  rw [← hcard_dyck (n + 1)]
  simp_rw [← hcard_dyck]
  -- Partition `dyckSet (n + 1)` by the first positive index `i ∈ range (n + 1)` with `W_{2*(i + 1)}(w) = 0`:
  have hret_exists : ∀ w ∈ dyckSet (n + 1), ∃ i, i < n + 1 ∧ ssrwPos (2 * (i + 1)) w = 0 := by
    intro w hw
    exact ⟨n, Nat.lt_succ_self n, (Finset.mem_filter.mp hw).2.2⟩
  let firstRet : ∀ w ∈ dyckSet (n + 1), ℕ := fun w hw => Nat.find (hret_exists w hw)
  have hpart : (dyckSet (n + 1)).card =
      ∑ i ∈ Finset.range (n + 1),
        ((dyckSet (n + 1)).filter (fun w =>
          ssrwPos (2 * (i + 1)) w = 0 ∧ ∀ j < i, ssrwPos (2 * (j + 1)) w ≠ 0)).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext w
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
      constructor
      · intro hw
        refine ⟨firstRet w hw, (Nat.find_spec (hret_exists w hw)).1, hw,
          (Nat.find_spec (hret_exists w hw)).2, fun j hj h0 =>
            Nat.find_min (hret_exists w hw) hj ⟨lt_trans hj (Nat.find_spec (hret_exists w hw)).1, h0⟩⟩
      · rintro ⟨_, _, hw, _, _⟩; exact hw
    · intro a _ b _ hab
      refine Finset.disjoint_left.mpr fun w h1 h2 => ?_
      rcases (Finset.mem_filter.mp h1).2 with ⟨ha0, hamin⟩
      rcases (Finset.mem_filter.mp h2).2 with ⟨hb0, hbmin⟩
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact hbmin a hlt ha0
      · exact hamin b hgt hb0
  rw [hpart]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  -- Biject each fiber onto `dyckSet i × dyckSet (n - i)`:
  rw [← Finset.card_product]
  let decompose : (Fin (2 * (n + 1)) → Bool) → (Fin (2 * i) → Bool) × (Fin (2 * (n - i)) → Bool) :=
    fun w => (fun a => w ⟨a.val + 1, by omega⟩, fun b => w ⟨2 * (i + 1) + b.val, by omega⟩)
  let combine : (Fin (2 * i) → Bool) × (Fin (2 * (n - i)) → Bool) → (Fin (2 * (n + 1)) → Bool) :=
    fun p k =>
      if hk0 : k.val = 0 then true
      else if hk1 : k.val < 2 * i + 1 then p.1 ⟨k.val - 1, by omega⟩
      else if hk2 : k.val = 2 * i + 1 then false
      else p.2 ⟨k.val - 2 * (i + 1), by omega⟩
  have hpos_left : ∀ (w : Fin (2 * (n + 1)) → Bool), w ⟨0, by omega⟩ = true →
      ∀ t ≤ 2 * i, ssrwPos (t + 1) w = ssrwPos t (decompose w).1 + 1 := by
    intro w hw0 t ht
    induction t with
    | zero => rw [ssrwPos_succ (by omega), ssrwPos_zero, ssrwPos_zero, hw0]; simp [ssrwStep]
    | succ k ih =>
        rw [ssrwPos_succ (by omega : k + 1 < 2 * (n + 1)), ih (by omega),
          ssrwPos_succ (by omega : k < 2 * i)]
        dsimp only [decompose]; ring
  have hpos_right : ∀ (w : Fin (2 * (n + 1)) → Bool), ssrwPos (2 * (i + 1)) w = 0 →
      ∀ t ≤ 2 * (n - i), ssrwPos (2 * (i + 1) + t) w = ssrwPos t (decompose w).2 := by
    intro w hwi t ht
    induction t with
    | zero => simpa [ssrwPos_zero] using hwi
    | succ k ih =>
        rw [show 2 * (i + 1) + (k + 1) = (2 * (i + 1) + k) + 1 by omega,
          ssrwPos_succ (by omega), ih (by omega), ssrwPos_succ (by omega)]
  have hpos_strict_odd : ∀ (w : Fin (2 * (n + 1)) → Bool),
      (∀ t ≤ 2 * (n + 1), 0 ≤ ssrwPos t w) →
      (∀ j < i, ssrwPos (2 * (j + 1)) w ≠ 0) →
      ∀ t, 1 ≤ t → t ≤ 2 * i + 1 → 1 ≤ ssrwPos t w := by
    intro w hge hne t ht1 ht2
    by_cases hev : t % 2 = 0
    · set j := t / 2 - 1
      have hteq : t = 2 * (j + 1) := by omega
      have hj : j < i := by omega
      have h0 := hge t (by omega)
      have hne0 := hne j hj
      rw [← hteq] at hne0; omega
    · -- Odd `t`: `ssrwPos t w` is odd and `≥ 0`, hence `≥ 1`!
      have hp := ssrwPos_mod_two w (by omega : t ≤ 2 * (n + 1))
      have h0 := hge t (by omega)
      omega
  have hdc : ∀ p : (Fin (2 * i) → Bool) × (Fin (2 * (n - i)) → Bool), decompose (combine p) = p := by
    intro p; ext a
    · simp only [decompose, combine, show a.val + 1 ≠ 0 by omega, show a.val + 1 < 2 * i + 1 by omega, ↓reduceDIte]
      have hfin : (⟨a.val + 1 - 1, by omega⟩ : Fin (2 * i)) = a := Fin.ext (by simp)
      rw [hfin]
    · simp only [decompose, combine, show 2 * (i + 1) + a.val ≠ 0 by omega,
        show ¬ (2 * (i + 1) + a.val < 2 * i + 1) by omega,
        show 2 * (i + 1) + a.val ≠ 2 * i + 1 by omega, ↓reduceDIte]
      have hfin : (⟨2 * (i + 1) + a.val - 2 * (i + 1), by omega⟩ : Fin (2 * (n - i))) = a := Fin.ext (by simp)
      rw [hfin]
  refine Finset.card_bij (fun w _ => decompose w) ?_ ?_ ?_
  · intro w hw
    rcases Finset.mem_filter.mp hw with ⟨hwD, hwi0, hmin⟩
    rcases (Finset.mem_filter.mp hwD).2 with ⟨hge, hwend⟩
    have hstrict := hpos_strict_odd w hge hmin
    have hw0 : w ⟨0, by omega⟩ = true := by
      have h1 := hstrict 1 le_rfl (by omega)
      rw [ssrwPos_succ (by omega), ssrwPos_zero] at h1
      cases hb : w ⟨0, by omega⟩
      · rw [hb] at h1; simp [ssrwStep] at h1
      · rfl
    have hwend_i : w ⟨2 * i + 1, by omega⟩ = false := by
      have hstep : ssrwPos (2 * (i + 1)) w = ssrwPos (2 * i + 1) w + ssrwStep (w ⟨2 * i + 1, by omega⟩) := by
        simpa [show 2 * (i + 1) - 1 = 2 * i + 1 by omega] using
          ssrwPos_pred_succ (by omega : 1 ≤ 2 * (i + 1)) (by omega : 2 * (i + 1) ≤ 2 * (n + 1)) w
      have h1 := hstrict (2 * i + 1) (by omega) le_rfl
      cases hb : w ⟨2 * i + 1, by omega⟩
      · rfl
      · rw [hb] at hstep; simp [ssrwStep] at hstep; omega
    refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
    · intro t ht
      have h1 := hstrict (t + 1) (by omega) (by omega)
      rw [hpos_left w hw0 t ht] at h1; omega
    · have hstep : ssrwPos (2 * (i + 1)) w = ssrwPos (2 * i + 1) w + ssrwStep (w ⟨2 * i + 1, by omega⟩) := by
        simpa [show 2 * (i + 1) - 1 = 2 * i + 1 by omega] using
          ssrwPos_pred_succ (by omega : 1 ≤ 2 * (i + 1)) (by omega : 2 * (i + 1) ≤ 2 * (n + 1)) w
      rw [hwend_i, hpos_left w hw0 (2 * i) le_rfl] at hstep
      simp [ssrwStep] at hstep; omega
    · intro t ht
      rw [← hpos_right w hwi0 t ht]
      exact hge (2 * (i + 1) + t) (by omega)
    · rw [← hpos_right w hwi0 (2 * (n - i)) le_rfl, show 2 * (i + 1) + 2 * (n - i) = 2 * (n + 1) by omega, hwend]
  · intro w₁ h1 w₂ h2 hEq
    rcases Finset.mem_filter.mp h1 with ⟨hwD1, hwi1, hmin1⟩
    rcases Finset.mem_filter.mp h2 with ⟨hwD2, hwi2, hmin2⟩
    rcases (Finset.mem_filter.mp hwD1).2 with ⟨hge1, _⟩
    rcases (Finset.mem_filter.mp hwD2).2 with ⟨hge2, _⟩
    have hs1 := hpos_strict_odd w₁ hge1 hmin1
    have hs2 := hpos_strict_odd w₂ hge2 hmin2
    have h01 : w₁ ⟨0, by omega⟩ = true := by
      have h := hs1 1 le_rfl (by omega); rw [ssrwPos_succ (by omega), ssrwPos_zero] at h
      cases hb : w₁ ⟨0, by omega⟩
      · rw [hb] at h; simp [ssrwStep] at h
      · rfl
    have h02 : w₂ ⟨0, by omega⟩ = true := by
      have h := hs2 1 le_rfl (by omega); rw [ssrwPos_succ (by omega), ssrwPos_zero] at h
      cases hb : w₂ ⟨0, by omega⟩
      · rw [hb] at h; simp [ssrwStep] at h
      · rfl
    have hl1 : w₁ ⟨2 * i + 1, by omega⟩ = false := by
      have hstep : ssrwPos (2 * (i + 1)) w₁ = ssrwPos (2 * i + 1) w₁ + ssrwStep (w₁ ⟨2 * i + 1, by omega⟩) := by
        simpa [show 2 * (i + 1) - 1 = 2 * i + 1 by omega] using
          ssrwPos_pred_succ (by omega : 1 ≤ 2 * (i + 1)) (by omega : 2 * (i + 1) ≤ 2 * (n + 1)) w₁
      have h := hs1 (2 * i + 1) (by omega) le_rfl
      cases hb : w₁ ⟨2 * i + 1, by omega⟩
      · rfl
      · rw [hb] at hstep; simp [ssrwStep] at hstep; omega
    have hl2 : w₂ ⟨2 * i + 1, by omega⟩ = false := by
      have hstep : ssrwPos (2 * (i + 1)) w₂ = ssrwPos (2 * i + 1) w₂ + ssrwStep (w₂ ⟨2 * i + 1, by omega⟩) := by
        simpa [show 2 * (i + 1) - 1 = 2 * i + 1 by omega] using
          ssrwPos_pred_succ (by omega : 1 ≤ 2 * (i + 1)) (by omega : 2 * (i + 1) ≤ 2 * (n + 1)) w₂
      have h := hs2 (2 * i + 1) (by omega) le_rfl
      cases hb : w₂ ⟨2 * i + 1, by omega⟩
      · rfl
      · rw [hb] at hstep; simp [ssrwStep] at hstep; omega
    funext k
    by_cases hk0 : k.val = 0
    · have hfin : k = ⟨0, by omega⟩ := Fin.ext hk0; rw [hfin, h01, h02]
    · by_cases hk1 : k.val < 2 * i + 1
      · have h := congrFun (congrArg Prod.fst hEq) ⟨k.val - 1, by omega⟩
        dsimp only [decompose] at h
        have hfin : (⟨k.val - 1 + 1, by omega⟩ : Fin (2 * (n + 1))) = k := Fin.ext (by dsimp; omega)
        rwa [hfin] at h
      · by_cases hk2 : k.val = 2 * i + 1
        · have hfin : k = ⟨2 * i + 1, by omega⟩ := Fin.ext hk2; rw [hfin, hl1, hl2]
        · have h := congrFun (congrArg Prod.snd hEq) ⟨k.val - 2 * (i + 1), by omega⟩
          dsimp only [decompose] at h
          have hfin : (⟨2 * (i + 1) + (k.val - 2 * (i + 1)), by omega⟩ : Fin (2 * (n + 1))) = k :=
            Fin.ext (by dsimp; omega)
          rwa [hfin] at h
  · intro p hp
    rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
    rcases (Finset.mem_filter.mp hp1).2 with ⟨hge1, hend1⟩
    rcases (Finset.mem_filter.mp hp2).2 with ⟨hge2, hend2⟩
    have hc0 : combine p ⟨0, by omega⟩ = true := by simp [combine]
    have hcl : combine p ⟨2 * i + 1, by omega⟩ = false := by
      simp [combine]
    have hci0 : ssrwPos (2 * (i + 1)) (combine p) = 0 := by
      have hstep : ssrwPos (2 * (i + 1)) (combine p) =
          ssrwPos (2 * i + 1) (combine p) + ssrwStep (combine p ⟨2 * i + 1, by omega⟩) := by
        simpa [show 2 * (i + 1) - 1 = 2 * i + 1 by omega] using
          ssrwPos_pred_succ (by omega : 1 ≤ 2 * (i + 1)) (by omega : 2 * (i + 1) ≤ 2 * (n + 1)) (combine p)
      rw [hstep, hcl, hpos_left (combine p) hc0 (2 * i) le_rfl,
        show (decompose (combine p)).1 = p.1 by rw [hdc p], hend1]
      simp [ssrwStep]
    refine ⟨combine p, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, hci0, ?_⟩, hdc p⟩
    · intro t ht
      by_cases ht0 : t = 0
      · rw [ht0, ssrwPos_zero]
      · by_cases ht1 : t ≤ 2 * i + 1
        · rw [show t = (t - 1) + 1 by omega, hpos_left (combine p) hc0 (t - 1) (by omega),
            show (decompose (combine p)).1 = p.1 by rw [hdc p]]
          have := hge1 (t - 1) (by omega); omega
        · rw [show t = 2 * (i + 1) + (t - 2 * (i + 1)) by omega,
            hpos_right (combine p) hci0 (t - 2 * (i + 1)) (by omega),
            show (decompose (combine p)).2 = p.2 by rw [hdc p]]
          exact hge2 (t - 2 * (i + 1)) (by omega)
    · have h2n : ssrwPos (2 * (n + 1)) (combine p) = ssrwPos (2 * (i + 1) + 2 * (n - i)) (combine p) := by
        congr 1; omega
      rw [h2n, hpos_right (combine p) hci0 (2 * (n - i)) le_rfl,
        show (decompose (combine p)).2 = p.2 by rw [hdc p], hend2]
    · intro j hj
      rw [show 2 * (j + 1) = (2 * j + 1) + 1 by omega,
        hpos_left (combine p) hc0 (2 * j + 1) (by omega),
        show (decompose (combine p)).1 = p.1 by rw [hdc p]]
      have := hge1 (2 * j + 1) (by omega); omega

/-! ### Exact Tuple-Level Syracuse Walk & Coin-Flip Bridge (`tupleToCoins`) -/

/-- The zero-drift Syracuse walk `Y_j(u) := 2 * j - (u.take j).sum` on a valuation list `u : List ℕ`. -/
def tupleWalk (j : ℕ) (u : List ℕ) : ℤ :=
  2 * (j : ℤ) - ((u.take j).sum : ℤ)

/-- Ascending survival event `τ_+ > N`: `Y_j ≤ 0` (i.e. `2 * j ≤ S_j`) for all `1 ≤ j ≤ N`. -/
def tupleAscSurvives (N : ℕ) (u : List ℕ) : Prop :=
  ∀ j, 1 ≤ j → j ≤ N → 2 * j ≤ (u.take j).sum

/-- Strict ascending first-passage event `τ_+ = n` (`n ≥ 1`): `τ_+ > n - 1` and `S_n < 2 * n`. -/
def tupleAscFirstPassEq (n : ℕ) (u : List ℕ) : Prop :=
  1 ≤ n ∧ tupleAscSurvives (n - 1) u ∧ (u.take n).sum < 2 * n

/-- Descending survival event `τ_- > N`: `Y_j ≥ 0` (i.e. `S_j ≤ 2 * j`) for all `1 ≤ j ≤ N`. -/
def tupleDescSurvives (N : ℕ) (u : List ℕ) : Prop :=
  ∀ j, 1 ≤ j → j ≤ N → (u.take j).sum ≤ 2 * j

/-- Strict descending first-passage event `τ_- = n` (`n ≥ 1`): `τ_- > n - 1` and `2 * n < S_n`. -/
def tupleDescFirstPassEq (n : ℕ) (u : List ℕ) : Prop :=
  1 ≤ n ∧ tupleDescSurvives (n - 1) u ∧ 2 * n < (u.take n).sum

/-- Joint descending first-passage & overshoot event `τ_- = n ∧ H_- = r` (`n ≥ 1, r ≥ 1`). -/
def tupleDescFirstPassAndOvershoot (n r : ℕ) (u : List ℕ) : Prop :=
  1 ≤ n ∧ 1 ≤ r ∧ tupleDescSurvives (n - 1) u ∧ (u.take n).sum = 2 * n + r

/-- Higher-level survival event `τ_r > N`: `Y_j < r` (i.e. `2 * j < S_j + r`) for all `1 ≤ j ≤ N`. -/
def tupleLevelSurvives (r N : ℕ) (u : List ℕ) : Prop :=
  ∀ j, 1 ≤ j → j ≤ N → 2 * j < (u.take j).sum + r

/-- Higher-level first-passage event `τ_r = n` (`1 ≤ r ≤ n`): `τ_r > n - 1` and `S_n + r = 2 * n`. -/
def tupleLevelFirstPassEq (r n : ℕ) (u : List ℕ) : Prop :=
  1 ≤ r ∧ r ≤ n ∧ tupleLevelSurvives r (n - 1) u ∧ (u.take n).sum + r = 2 * n

/-- Running maximum excursion `max_{0 ≤ j ≤ k} Y_j(u)` on a valuation list `u : List ℕ`. -/
def tupleMaxExcursion (k : ℕ) (u : List ℕ) : ℤ :=
  (Finset.range (k + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ k)⟩ (fun j => tupleWalk j u)

private theorem syrTupleLaw_congr_pos (m : ℕ) {P Q : List ℕ → Prop}
    (h : ∀ u : List ℕ, u.length = m → (∀ a ∈ u, 1 ≤ a) → (P u ↔ Q u)) :
    syrTupleLaw m P = syrTupleLaw m Q := by
  unfold syrTupleLaw; congr 1; ext y; simp only [Set.mem_range]
  refine exists_congr fun L => Eq.congr_left ?_
  unfold syrTupleLawTrunc
  by_cases hm0 : m = 0
  · subst hm0; simp only [↓reduceIte]
    exact if_congr (and_congr_right fun _ => h [] rfl (by simp)) rfl rfl
  · simp only [hm0, ↓reduceIte]
    refine Finset.sum_congr rfl fun S _ => Finset.sum_congr ?_ (fun _ _ => rfl)
    ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine and_congr_right fun _ => h _ (by simp) (fun a ha => by
      simp only [List.mem_ofFn] at ha; rcases ha with ⟨i, rfl⟩; omega)

private theorem list_sum_take_strictMono_wh {u : List ℕ} (hpos : ∀ a ∈ u, 1 ≤ a) :
    ∀ {a b : ℕ}, a < b → b ≤ u.length → (u.take a).sum < (u.take b).sum := by
  intro a b hab hb
  induction b with
  | zero => omega
  | succ k ih =>
      have htk : u.take (k + 1) = u.take k ++ [u[k]'(by omega)] := List.take_succ_eq_append_getElem (by omega)
      have hge1 : 1 ≤ u[k]'(by omega) := hpos _ (List.getElem_mem _)
      rw [htk, List.sum_append, List.sum_singleton]
      by_cases hka : a = k
      · subst hka; omega
      · have := ih (by omega) (by omega); omega

private theorem list_sum_take_mono_wh {u : List ℕ} (hpos : ∀ a ∈ u, 1 ≤ a) :
    ∀ {a b : ℕ}, a ≤ b → b ≤ u.length → (u.take a).sum ≤ (u.take b).sum := by
  intro a b hab hb
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · exact (list_sum_take_strictMono_wh hpos hlt hb).le

private theorem list_sum_take_ge_len_wh {u : List ℕ} (hpos : ∀ a ∈ u, 1 ≤ a) :
    ∀ {j : ℕ}, j ≤ u.length → j ≤ (u.take j).sum := by
  intro j hj
  induction j with
  | zero => simp
  | succ k ih =>
      have htk : u.take (k + 1) = u.take k ++ [u[k]'(by omega)] := List.take_succ_eq_append_getElem (by omega)
      have hge1 : 1 ≤ u[k]'(by omega) := hpos _ (List.getElem_mem _)
      rw [htk, List.sum_append, List.sum_singleton]
      have := ih (by omega); omega

private theorem tupleToCoins_eq_true_iff (M : ℕ) (u : List ℕ) (i : Fin M) :
    tupleToCoins M u i = true ↔ ∃ j ∈ Finset.Icc 1 M, (u.take j).sum = i.1 + 1 := by
  simp [tupleToCoins]

private theorem tupleToCoins_eq_false_iff (M : ℕ) (u : List ℕ) (i : Fin M) :
    tupleToCoins M u i = false ↔ ¬ ∃ j ∈ Finset.Icc 1 M, (u.take j).sum = i.1 + 1 := by
  simp [tupleToCoins]

/-- **Fundamental Valuation–SSRW Duality (`sum_take_le_iff_ssrwPos_tupleToCoins`)**:
For any positive valuation list `u` of length `≥ M` and any `j ≤ M`, `t ≤ M`:
`(u.take j).sum ≤ t ↔ 2 * j - t ≤ ssrwPos t (tupleToCoins M u)`! -/
theorem sum_take_le_iff_ssrwPos_tupleToCoins {M : ℕ} {u : List ℕ}
    (hpos : ∀ a ∈ u, 1 ≤ a) (hlen : M ≤ u.length) {j t : ℕ} (hj : j ≤ M) (ht : t ≤ M) :
    (u.take j).sum ≤ t ↔ 2 * (j : ℤ) - (t : ℤ) ≤ ssrwPos t (tupleToCoins M u) := by
  -- Express `ssrwPos t (tupleToCoins M u)` via the count of `true` entries in `i < t`:
  let S_true : Finset (Fin M) :=
    (Finset.univ : Finset (Fin M)).filter (fun i => i.val < t ∧ tupleToCoins M u i = true)
  have hpos_card : ssrwPos t (tupleToCoins M u) = 2 * (S_true.card : ℤ) - (t : ℤ) := by
    unfold ssrwPos
    have hstep : ∀ i : Fin M, ssrwStep (tupleToCoins M u i) =
        (if tupleToCoins M u i = true then (2 : ℤ) else 0) - 1 := by
      intro i; cases tupleToCoins M u i <;> simp [ssrwStep]
    calc ∑ i ∈ (Finset.univ : Finset (Fin M)).filter (fun i => i.val < t), ssrwStep (tupleToCoins M u i)
        = ∑ i ∈ (Finset.univ : Finset (Fin M)).filter (fun i => i.val < t),
            ((if tupleToCoins M u i = true then (2 : ℤ) else 0) - 1) :=
          Finset.sum_congr rfl fun i _ => hstep i
      _ = (∑ i ∈ (Finset.univ : Finset (Fin M)).filter (fun i => i.val < t),
            if tupleToCoins M u i = true then (2 : ℤ) else 0) -
          ∑ _i ∈ (Finset.univ : Finset (Fin M)).filter (fun i => i.val < t), (1 : ℤ) :=
          Finset.sum_sub_distrib _ _
      _ = 2 * (S_true.card : ℤ) - (t : ℤ) := by
          have hcard_lt : ((Finset.univ : Finset (Fin M)).filter (fun i => i.val < t)).card = t := by
            have hbij : ((Finset.univ : Finset (Fin M)).filter (fun i => i.val < t)).card = (Finset.range t).card :=
              Finset.card_bij (fun i _ => i.val)
                (fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
                (fun _ _ _ _ h => Fin.ext h)
                (fun k hk => ⟨⟨k, lt_of_lt_of_le (Finset.mem_range.mp hk) ht⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩)
            rw [hbij, Finset.card_range]
          have hfilt : ((Finset.univ : Finset (Fin M)).filter (fun i => i.val < t)).filter
              (fun i => tupleToCoins M u i = true) = S_true := by
            ext i; simp [S_true]
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, hfilt, Finset.sum_const, nsmul_eq_mul,
            mul_comm, Finset.sum_const, hcard_lt, nsmul_eq_mul, mul_one]
  -- Biject `S_true` with `J_le := (Finset.Icc 1 M).filter (fun m => (u.take m).sum ≤ t)`:
  let J_le : Finset ℕ := (Finset.Icc 1 M).filter (fun m => (u.take m).sum ≤ t)
  have hS_eq_J : S_true.card = J_le.card := by
    refine Finset.card_bij (fun i hi => Nat.find ((tupleToCoins_eq_true_iff M u i).mp (Finset.mem_filter.mp hi).2.2)) ?_ ?_ ?_
    · intro i hi
      have hlt : i.val < t := (Finset.mem_filter.mp hi).2.1
      have hex := (tupleToCoins_eq_true_iff M u i).mp (Finset.mem_filter.mp hi).2.2
      have hspec := Nat.find_spec hex
      exact Finset.mem_filter.mpr ⟨hspec.1, by omega⟩
    · intro i₁ h1 i₂ h2 hEq
      have hex1 := (tupleToCoins_eq_true_iff M u i₁).mp (Finset.mem_filter.mp h1).2.2
      have hex2 := (tupleToCoins_eq_true_iff M u i₂).mp (Finset.mem_filter.mp h2).2.2
      have hs1 := (Nat.find_spec hex1).2
      have hs2 := (Nat.find_spec hex2).2
      rw [hEq] at hs1
      exact Fin.ext (by omega)
    · intro m hm
      rcases Finset.mem_filter.mp hm with ⟨hmI, hmle⟩
      rcases Finset.mem_Icc.mp hmI with ⟨hm1, hmM⟩
      have hsum_ge : 1 ≤ (u.take m).sum := le_trans hm1 (list_sum_take_ge_len_wh hpos (le_trans hmM hlen))
      let i : Fin M := ⟨(u.take m).sum - 1, by omega⟩
      have hi_mem : i ∈ S_true := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only [i]; omega, ?_⟩
        exact (tupleToCoins_eq_true_iff M u i).mpr ⟨m, hmI, by dsimp only [i]; omega⟩
      refine ⟨i, hi_mem, ?_⟩
      have hex : ∃ r, r ∈ Finset.Icc 1 M ∧ (u.take r).sum = i.val + 1 := ⟨m, hmI, by dsimp only [i]; omega⟩
      have hspec := Nat.find_spec hex
      set r := Nat.find hex
      have hrM : r ≤ M := (Finset.mem_Icc.mp hspec.1).2
      have hreq : (u.take r).sum = (u.take m).sum := by dsimp only [i] at hspec; omega
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := list_sum_take_strictMono_wh hpos hlt (le_trans hmM hlen); omega
      · have := list_sum_take_strictMono_wh hpos hgt (le_trans hrM hlen); omega
  rw [hpos_card, hS_eq_J]
  constructor
  · intro hle
    have hsub : Finset.Icc 1 j ⊆ J_le := by
      intro m hm
      rcases Finset.mem_Icc.mp hm with ⟨hm1, hmj⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm1, le_trans hmj hj⟩,
        le_trans (list_sum_take_mono_wh hpos hmj (le_trans hj hlen)) hle⟩
    have hcard := Finset.card_le_card hsub
    rw [Nat.card_Icc] at hcard
    omega
  · intro hge
    by_cases hj0 : j = 0
    · subst hj0; simp
    · have hcard : j ≤ J_le.card := by omega
      by_contra hgt; push Not at hgt
      have hsub : J_le ⊆ Finset.Icc 1 (j - 1) := by
        intro m hm
        rcases Finset.mem_filter.mp hm with ⟨hmI, hmle⟩
        rcases Finset.mem_Icc.mp hmI with ⟨hm1, hmM⟩
        have hmj : m < j := by
          by_contra hge_m; push Not at hge_m
          have := list_sum_take_mono_wh hpos hge_m (le_trans hmM hlen); omega
        exact Finset.mem_Icc.mpr ⟨hm1, by omega⟩
      have hle_c := Finset.card_le_card hsub
      rw [Nat.card_Icc] at hle_c
      omega

private theorem tupleAscSurvives_iff_ssrw {N : ℕ} {u : List ℕ}
    (hpos : ∀ a ∈ u, 1 ≤ a) (hlen : 2 * N ≤ u.length) :
    tupleAscSurvives N u ↔ ∀ t ≤ 2 * N, ssrwPos t (tupleToCoins (2 * N) u) ≤ 0 := by
  constructor
  · intro hsurv t ht
    by_cases hev : t % 2 = 0
    · cases t with
      | zero => rw [ssrwPos_zero]
      | succ k =>
          set j := (k + 1) / 2
          have hkeq : k = 2 * j - 1 := by omega
          have hj1 : 1 ≤ j := by omega
          have hjN : j ≤ N := by omega
          have hnot_le : ¬ ((u.take j).sum ≤ 2 * j - 1) := by have := hsurv j hj1 hjN; omega
          have hW := (sum_take_le_iff_ssrwPos_tupleToCoins hpos hlen (by omega : j ≤ 2 * N) (by omega : 2 * j - 1 ≤ 2 * N)).not.mp hnot_le
          have hstep : ssrwPos (k + 1) (tupleToCoins (2 * N) u) =
              ssrwPos k (tupleToCoins (2 * N) u) + ssrwStep (tupleToCoins (2 * N) u ⟨k, by omega⟩) :=
            ssrwPos_succ (by omega) (tupleToCoins (2 * N) u)
          have hstep_le : ssrwStep (tupleToCoins (2 * N) u ⟨k, by omega⟩) ≤ 1 := by
            cases tupleToCoins (2 * N) u ⟨k, by omega⟩ <;> simp [ssrwStep]
          have hpar := ssrwPos_mod_two (tupleToCoins (2 * N) u) (by omega : k ≤ 2 * N)
          rw [← hkeq] at hW
          have hsub : ((2 * j - 1 : ℕ) : ℤ) = (k : ℤ) := by exact_mod_cast hkeq.symm
          omega
    · set j := (t + 1) / 2
      have hteq : t = 2 * j - 1 := by omega
      have hnot_le : ¬ ((u.take j).sum ≤ 2 * j - 1) := by have := hsurv j (by omega) (by omega); omega
      have hW := (sum_take_le_iff_ssrwPos_tupleToCoins hpos hlen (by omega : j ≤ 2 * N) (by omega : 2 * j - 1 ≤ 2 * N)).not.mp hnot_le
      rw [hteq]; omega
  · intro hW j hj1 hjN
    by_contra hlt; push Not at hlt
    have hle : (u.take j).sum ≤ 2 * j - 1 := by omega
    have hpos_ge := (sum_take_le_iff_ssrwPos_tupleToCoins hpos hlen (by omega : j ≤ 2 * N) (by omega : 2 * j - 1 ≤ 2 * N)).mp hle
    have hle0 := hW (2 * j - 1) (by omega)
    omega

private theorem tupleDescSurvives_iff_ssrw {N : ℕ} {u : List ℕ}
    (hpos : ∀ a ∈ u, 1 ≤ a) (hlen : 2 * N ≤ u.length) :
    tupleDescSurvives N u ↔ ∀ t ≤ 2 * N, (-1 : ℤ) ≤ ssrwPos t (tupleToCoins (2 * N) u) := by
  constructor
  · intro hsurv t ht
    by_cases hev : t % 2 = 0
    · set j := t / 2
      have hteq : t = 2 * j := by omega
      rw [hteq]
      by_cases hj0 : j = 0
      · rw [hj0, mul_zero, ssrwPos_zero]; omega
      · have hle := hsurv j (by omega) (by omega)
        have hW := (sum_take_le_iff_ssrwPos_tupleToCoins hpos hlen (by omega : j ≤ 2 * N) (by omega : 2 * j ≤ 2 * N)).mp hle
        omega
    · set j := (t + 1) / 2
      have hteq : t + 1 = 2 * j := by omega
      have hle := hsurv j (by omega) (by omega)
      have hW := (sum_take_le_iff_ssrwPos_tupleToCoins hpos hlen (by omega : j ≤ 2 * N) (by omega : 2 * j ≤ 2 * N)).mp hle
      have hstep : ssrwPos (t + 1) (tupleToCoins (2 * N) u) =
          ssrwPos t (tupleToCoins (2 * N) u) + ssrwStep (tupleToCoins (2 * N) u ⟨t, by omega⟩) :=
        ssrwPos_succ (by omega) (tupleToCoins (2 * N) u)
      have hstep_le : ssrwStep (tupleToCoins (2 * N) u ⟨t, by omega⟩) ≤ 1 := by
        cases tupleToCoins (2 * N) u ⟨t, by omega⟩ <;> simp [ssrwStep]
      rw [hteq] at hstep; omega
  · intro hW j hj1 hjN
    have hge := hW (2 * j) (by omega)
    have hp := ssrwPos_mod_two (tupleToCoins (2 * N) u) (by omega : 2 * j ≤ 2 * N)
    have hge0 : 0 ≤ ssrwPos (2 * j) (tupleToCoins (2 * N) u) := by omega
    exact (sum_take_le_iff_ssrwPos_tupleToCoins hpos hlen (by omega : j ≤ 2 * N) (by omega : 2 * j ≤ 2 * N)).mpr (by omega)

/-- **Theorem 1.1 (`syrTupleLaw_ascSurvives`) — Exact Ascending Catalan Survival Law**:
for ALL `N : ℕ`, `syrTupleLaw N (tupleAscSurvives N) = centralBinomProb N = C(2N, N) / 2^(2N)`. -/
theorem syrTupleLaw_ascSurvives (N : ℕ) :
    syrTupleLaw N (tupleAscSurvives N) = centralBinomProb N := by
  rw [← syrTupleLaw_take_eq (show N ≤ 2 * N by omega)]
  have hcongr : syrTupleLaw (2 * N) (fun u => tupleAscSurvives N (u.take N)) =
      syrTupleLaw (2 * N) (fun u => ∀ t ≤ 2 * N, ssrwPos t (tupleToCoins (2 * N) u) ≤ 0) := by
    refine syrTupleLaw_congr_pos (2 * N) fun u hlen hpos => ?_
    have htake : tupleAscSurvives N (u.take N) ↔ tupleAscSurvives N u := by
      unfold tupleAscSurvives
      refine forall₃_congr fun j _ hjN => ?_
      rw [List.take_take, min_eq_left hjN]
    rw [htake, tupleAscSurvives_iff_ssrw hpos hlen.ge]
  rw [hcongr, syrTupleLaw_tupleToCoins_eq_ssrwProb (2 * N) (fun w => ∀ t ≤ 2 * N, ssrwPos t w ≤ 0),
    ssrwProb_stay_nonpos_even N]

private theorem ssrwProb_prefix_eq {a b : ℕ} (Q : (Fin a → Bool) → Prop) :
    ssrwProb (a + b) (fun w => Q (fun i => w ⟨i.val, by omega⟩)) = ssrwProb a Q := by
  unfold ssrwProb
  rw [pow_add]
  have hcard :
      ((Finset.univ : Finset (Fin (a + b) → Bool)).filter (fun w => Q (fun i => w ⟨i.val, by omega⟩))).card =
        ((Finset.univ : Finset (Fin a → Bool)).filter Q).card * 2 ^ b := by
    have hbij :
        ((Finset.univ : Finset (Fin (a + b) → Bool)).filter (fun w => Q (fun i => w ⟨i.val, by omega⟩))).card =
          (((Finset.univ : Finset (Fin a → Bool)).filter Q) ×ˢ (Finset.univ : Finset (Fin b → Bool))).card := by
      refine Finset.card_bij (fun w _ => ssrwSplitEquiv a b w) ?_ ?_ ?_
      · intro w hw
        exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2⟩, Finset.mem_univ _⟩
      · intro w₁ _ w₂ _ hEq; exact (ssrwSplitEquiv a b).injective hEq
      · intro p hp
        refine ⟨(ssrwSplitEquiv a b).symm p, ?_, (ssrwSplitEquiv a b).apply_symm_apply p⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hp1 := (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
        have hfst : (fun i : Fin a => (ssrwSplitEquiv a b).symm p ⟨i.val, by omega⟩) = p.1 := by
          funext i; simp [ssrwSplitEquiv, i.isLt]
        rwa [hfst]
    rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rw [hcard, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have h2b : (2 : ℝ) ^ b ≠ 0 := by positivity
  field_simp [h2b]

private theorem ssrwPos_prefix_eq {a b : ℕ} (w : Fin (a + b) → Bool) {t : ℕ} (ht : t ≤ a) :
    ssrwPos t w = ssrwPos t (fun i : Fin a => w ⟨i.val, by omega⟩) := by
  induction t with
  | zero => simp [ssrwPos_zero]
  | succ k ih =>
      rw [ssrwPos_succ (by omega : k < a + b), ssrwPos_succ (by omega : k < a), ih (by omega)]

private theorem ssrwProb_disj_add (N : ℕ) {E F : (Fin N → Bool) → Prop} (hdisj : ∀ w, ¬ (E w ∧ F w)) :
    ssrwProb N (fun w => E w ∨ F w) = ssrwProb N E + ssrwProb N F := by
  unfold ssrwProb; rw [← add_div]; congr 1; norm_cast
  rw [← Finset.card_union_of_disjoint]
  · congr 1; ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
  · rw [Finset.disjoint_left]; intro w h1 h2
    exact hdisj w ⟨(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2⟩

private theorem tupleAscFirstPassEq_iff_ssrw {n : ℕ} (hn : 1 ≤ n) {u : List ℕ}
    (hpos : ∀ a ∈ u, 1 ≤ a) (hlen : 2 * n ≤ u.length) :
    tupleAscFirstPassEq n u ↔
      (∀ t ≤ 2 * (n - 1), ssrwPos t (tupleToCoins (2 * n) u) ≤ 0) ∧
      ¬ (∀ t ≤ 2 * n, ssrwPos t (tupleToCoins (2 * n) u) ≤ 0) := by
  have htake_prev : tupleAscSurvives (n - 1) u ↔
      ∀ t ≤ 2 * (n - 1), ssrwPos t (tupleToCoins (2 * n) u) ≤ 0 := by
    have h1 := tupleAscSurvives_iff_ssrw (N := n - 1) hpos (by omega : 2 * (n - 1) ≤ u.length)
    rw [h1]
    have hcoins : ∀ i : Fin (2 * (n - 1)),
        tupleToCoins (2 * (n - 1)) u i = tupleToCoins (2 * n) u ⟨i.val, by omega⟩ := by
      intro i; unfold tupleToCoins; simp only [decide_eq_decide]
      constructor
      · rintro ⟨j, hj, hsum⟩
        exact ⟨j, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, by have := (Finset.mem_Icc.mp hj).2; omega⟩, hsum⟩
      · rintro ⟨j, hj, hsum⟩
        have hlen_j : j ≤ (u.take j).sum := list_sum_take_ge_len_wh hpos (le_trans (Finset.mem_Icc.mp hj).2 hlen)
        exact ⟨j, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, by omega⟩, hsum⟩
    have hpos_eq : ∀ t ≤ 2 * (n - 1),
        ssrwPos t (tupleToCoins (2 * (n - 1)) u) = ssrwPos t (tupleToCoins (2 * n) u) := by
      intro t ht
      induction t with
      | zero => simp [ssrwPos_zero]
      | succ k ih =>
          rw [ssrwPos_succ (by omega : k < 2 * (n - 1)), ssrwPos_succ (by omega : k < 2 * n),
            ih (by omega), hcoins ⟨k, by omega⟩]
    exact forall₂_congr fun t ht => by rw [hpos_eq t ht]
  have hsurv_n := tupleAscSurvives_iff_ssrw (N := n) hpos hlen
  rw [← htake_prev, ← hsurv_n]
  unfold tupleAscFirstPassEq
  constructor
  · rintro ⟨_, hprev, hlt⟩
    refine ⟨hprev, fun hsurv => ?_⟩
    have := hsurv n hn le_rfl; omega
  · rintro ⟨hprev, hnot⟩
    refine ⟨hn, hprev, ?_⟩
    by_contra hge; push Not at hge
    apply hnot; intro j hj1 hjn
    rcases eq_or_lt_of_le hjn with rfl | hlt
    · exact hge
    · exact hprev j hj1 (by omega)

/-- **Theorem 1.2 (`syrTupleLaw_ascFirstPassEq`) — Exact Ascending Catalan First-Passage Law**:
for ALL `n ≥ 1`, `syrTupleLaw n (tupleAscFirstPassEq n) = catalanNum (n - 1) / 2^(2 * n - 1)`. -/
theorem syrTupleLaw_ascFirstPassEq {n : ℕ} (hn : 1 ≤ n) :
    syrTupleLaw n (tupleAscFirstPassEq n) =
      (catalanNum (n - 1) : ℝ) / (2 : ℝ) ^ (2 * n - 1) := by
  rw [← syrTupleLaw_take_eq (show n ≤ 2 * n by omega)]
  have hcongr : syrTupleLaw (2 * n) (fun u => tupleAscFirstPassEq n (u.take n)) =
      syrTupleLaw (2 * n) (fun u =>
        (∀ t ≤ 2 * (n - 1), ssrwPos t (tupleToCoins (2 * n) u) ≤ 0) ∧
        ¬ (∀ t ≤ 2 * n, ssrwPos t (tupleToCoins (2 * n) u) ≤ 0)) := by
    refine syrTupleLaw_congr_pos (2 * n) fun u hlen hpos => ?_
    have htake : tupleAscFirstPassEq n (u.take n) ↔ tupleAscFirstPassEq n u := by
      unfold tupleAscFirstPassEq tupleAscSurvives
      simp only [List.take_take, min_eq_left le_rfl]
      refine and_congr_right fun _ => and_congr_left fun _ => forall₃_congr fun j _ hj => ?_
      rw [min_eq_left (by omega : j ≤ n)]
    rw [htake, tupleAscFirstPassEq_iff_ssrw hn hpos hlen.ge]
  rw [hcongr, syrTupleLaw_tupleToCoins_eq_ssrwProb (2 * n) (fun w =>
    (∀ t ≤ 2 * (n - 1), ssrwPos t w ≤ 0) ∧ ¬ (∀ t ≤ 2 * n, ssrwPos t w ≤ 0))]
  have hsum : ssrwProb (2 * n) (fun w => ∀ t ≤ 2 * (n - 1), ssrwPos t w ≤ 0) =
      ssrwProb (2 * n) (fun w => ∀ t ≤ 2 * n, ssrwPos t w ≤ 0) +
      ssrwProb (2 * n) (fun w => (∀ t ≤ 2 * (n - 1), ssrwPos t w ≤ 0) ∧ ¬ (∀ t ≤ 2 * n, ssrwPos t w ≤ 0)) := by
    rw [← ssrwProb_disj_add (2 * n)
      (E := fun w => ∀ t ≤ 2 * n, ssrwPos t w ≤ 0)
      (F := fun w => (∀ t ≤ 2 * (n - 1), ssrwPos t w ≤ 0) ∧ ¬ (∀ t ≤ 2 * n, ssrwPos t w ≤ 0))
      (fun w h => h.2.2 h.1)]
    refine ssrwProb_congr (2 * n) fun w => ?_
    constructor
    · intro h1
      by_cases h2 : ∀ t ≤ 2 * n, ssrwPos t w ≤ 0
      · exact Or.inl h2
      · exact Or.inr ⟨h1, h2⟩
    · rintro (h2 | ⟨h1, _⟩)
      · exact fun t ht => h2 t (by omega)
      · exact h1
  have hprev_eq : ssrwProb (2 * n) (fun w => ∀ t ≤ 2 * (n - 1), ssrwPos t w ≤ 0) = centralBinomProb (n - 1) := by
    have h2n : 2 * n = 2 * (n - 1) + 2 := by omega
    rw [h2n]
    have hrew : ssrwProb (2 * (n - 1) + 2) (fun w => ∀ t ≤ 2 * (n - 1), ssrwPos t w ≤ 0) =
        ssrwProb (2 * (n - 1) + 2) (fun w => ∀ t ≤ 2 * (n - 1), ssrwPos t (fun i : Fin (2 * (n - 1)) => w ⟨i.val, by omega⟩) ≤ 0) :=
      ssrwProb_congr _ fun w => forall₂_congr fun t ht => by rw [ssrwPos_prefix_eq w ht]
    rw [hrew, ssrwProb_prefix_eq (a := 2 * (n - 1)) (b := 2) (Q := fun v => ∀ t ≤ 2 * (n - 1), ssrwPos t v ≤ 0),
      ssrwProb_stay_nonpos_even (n - 1)]
  rw [hprev_eq, ssrwProb_stay_nonpos_even n] at hsum
  have hsub := centralBinomProb_sub_succ (n - 1)
  rw [show n - 1 + 1 = n by omega, show 2 * (n - 1) + 1 = 2 * n - 1 by omega] at hsub
  linarith only [hsum, hsub]

/-- **Theorem 1.3 (`syrTupleLaw_descSurvives`) — Exact Descending Survival Law**:
for ALL `N : ℕ`,
`syrTupleLaw N (tupleDescSurvives N) = 2 * centralBinomProb (N + 1) = (2 * N + 1) * C(2 * N, N) / ((N + 1) * 2^(2 * N))`. -/
theorem syrTupleLaw_descSurvives (N : ℕ) :
    syrTupleLaw N (tupleDescSurvives N) =
      ((2 * N + 1 : ℕ) : ℝ) * (Nat.choose (2 * N) N : ℝ) /
        (((N + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (2 * N)) := by
  rw [← syrTupleLaw_take_eq (show N ≤ 2 * N by omega)]
  have hcongr : syrTupleLaw (2 * N) (fun u => tupleDescSurvives N (u.take N)) =
      syrTupleLaw (2 * N) (fun u => ∀ t ≤ 2 * N, (-1 : ℤ) ≤ ssrwPos t (tupleToCoins (2 * N) u)) := by
    refine syrTupleLaw_congr_pos (2 * N) fun u hlen hpos => ?_
    have htake : tupleDescSurvives N (u.take N) ↔ tupleDescSurvives N u := by
      unfold tupleDescSurvives
      refine forall₃_congr fun j _ hjN => ?_
      rw [List.take_take, min_eq_left hjN]
    rw [htake, tupleDescSurvives_iff_ssrw hpos hlen.ge]
  rw [hcongr, syrTupleLaw_tupleToCoins_eq_ssrwProb (2 * N) (fun w => ∀ t ≤ 2 * N, (-1 : ℤ) ≤ ssrwPos t w),
    ssrwProb_stay_ge_neg_one_even N, two_centralBinomProb_succ_eq N]

theorem syrTupleLaw_descSurvives_eq_two_central (N : ℕ) :
    syrTupleLaw N (tupleDescSurvives N) = 2 * centralBinomProb (N + 1) := by
  rw [syrTupleLaw_descSurvives, two_centralBinomProb_succ_eq]

private theorem tupleDescFirstPassEq_iff_ssrw {n : ℕ} (hn : 1 ≤ n) {u : List ℕ}
    (hpos : ∀ a ∈ u, 1 ≤ a) (hlen : 2 * n ≤ u.length) :
    tupleDescFirstPassEq n u ↔
      (∀ t ≤ 2 * (n - 1), (-1 : ℤ) ≤ ssrwPos t (tupleToCoins (2 * n) u)) ∧
      ¬ (∀ t ≤ 2 * n, (-1 : ℤ) ≤ ssrwPos t (tupleToCoins (2 * n) u)) := by
  have htake_prev : tupleDescSurvives (n - 1) u ↔
      ∀ t ≤ 2 * (n - 1), (-1 : ℤ) ≤ ssrwPos t (tupleToCoins (2 * n) u) := by
    have h1 := tupleDescSurvives_iff_ssrw (N := n - 1) hpos (by omega : 2 * (n - 1) ≤ u.length)
    rw [h1]
    have hcoins : ∀ i : Fin (2 * (n - 1)),
        tupleToCoins (2 * (n - 1)) u i = tupleToCoins (2 * n) u ⟨i.val, by omega⟩ := by
      intro i; unfold tupleToCoins; simp only [decide_eq_decide]
      constructor
      · rintro ⟨j, hj, hsum⟩
        exact ⟨j, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, by have := (Finset.mem_Icc.mp hj).2; omega⟩, hsum⟩
      · rintro ⟨j, hj, hsum⟩
        have hlen_j : j ≤ (u.take j).sum := list_sum_take_ge_len_wh hpos (le_trans (Finset.mem_Icc.mp hj).2 hlen)
        exact ⟨j, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, by omega⟩, hsum⟩
    have hpos_eq : ∀ t ≤ 2 * (n - 1),
        ssrwPos t (tupleToCoins (2 * (n - 1)) u) = ssrwPos t (tupleToCoins (2 * n) u) := by
      intro t ht
      induction t with
      | zero => simp [ssrwPos_zero]
      | succ k ih =>
          rw [ssrwPos_succ (by omega : k < 2 * (n - 1)), ssrwPos_succ (by omega : k < 2 * n),
            ih (by omega), hcoins ⟨k, by omega⟩]
    exact forall₂_congr fun t ht => by rw [hpos_eq t ht]
  have hsurv_n := tupleDescSurvives_iff_ssrw (N := n) hpos hlen
  rw [← htake_prev, ← hsurv_n]
  unfold tupleDescFirstPassEq
  constructor
  · rintro ⟨_, hprev, hgt⟩
    refine ⟨hprev, fun hsurv => ?_⟩
    have := hsurv n hn le_rfl; omega
  · rintro ⟨hprev, hnot⟩
    refine ⟨hn, hprev, ?_⟩
    by_contra hle; push Not at hle
    apply hnot; intro j hj1 hjn
    rcases eq_or_lt_of_le hjn with rfl | hlt
    · exact hle
    · exact hprev j hj1 (by omega)

/-- **Theorem 1.4 (`syrTupleLaw_descFirstPassEq`) — Exact Descending Shifted-Catalan First-Passage Law**:
for ALL `n ≥ 1`, `syrTupleLaw n (tupleDescFirstPassEq n) = catalanNum n / 2^(2 * n)`. -/
theorem syrTupleLaw_descFirstPassEq {n : ℕ} (hn : 1 ≤ n) :
    syrTupleLaw n (tupleDescFirstPassEq n) =
      (catalanNum n : ℝ) / (2 : ℝ) ^ (2 * n) := by
  rw [← syrTupleLaw_take_eq (show n ≤ 2 * n by omega)]
  have hcongr : syrTupleLaw (2 * n) (fun u => tupleDescFirstPassEq n (u.take n)) =
      syrTupleLaw (2 * n) (fun u =>
        (∀ t ≤ 2 * (n - 1), (-1 : ℤ) ≤ ssrwPos t (tupleToCoins (2 * n) u)) ∧
        ¬ (∀ t ≤ 2 * n, (-1 : ℤ) ≤ ssrwPos t (tupleToCoins (2 * n) u))) := by
    refine syrTupleLaw_congr_pos (2 * n) fun u hlen hpos => ?_
    have htake : tupleDescFirstPassEq n (u.take n) ↔ tupleDescFirstPassEq n u := by
      unfold tupleDescFirstPassEq tupleDescSurvives
      simp only [List.take_take, min_eq_left le_rfl]
      refine and_congr_right fun _ => and_congr_left fun _ => forall₃_congr fun j _ hj => ?_
      rw [min_eq_left (by omega : j ≤ n)]
    rw [htake, tupleDescFirstPassEq_iff_ssrw hn hpos hlen.ge]
  rw [hcongr, syrTupleLaw_tupleToCoins_eq_ssrwProb (2 * n) (fun w =>
    (∀ t ≤ 2 * (n - 1), (-1 : ℤ) ≤ ssrwPos t w) ∧ ¬ (∀ t ≤ 2 * n, (-1 : ℤ) ≤ ssrwPos t w))]
  have hsum : ssrwProb (2 * n) (fun w => ∀ t ≤ 2 * (n - 1), (-1 : ℤ) ≤ ssrwPos t w) =
      ssrwProb (2 * n) (fun w => ∀ t ≤ 2 * n, (-1 : ℤ) ≤ ssrwPos t w) +
      ssrwProb (2 * n) (fun w => (∀ t ≤ 2 * (n - 1), (-1 : ℤ) ≤ ssrwPos t w) ∧ ¬ (∀ t ≤ 2 * n, (-1 : ℤ) ≤ ssrwPos t w)) := by
    rw [← ssrwProb_disj_add (2 * n)
      (E := fun w => ∀ t ≤ 2 * n, (-1 : ℤ) ≤ ssrwPos t w)
      (F := fun w => (∀ t ≤ 2 * (n - 1), (-1 : ℤ) ≤ ssrwPos t w) ∧ ¬ (∀ t ≤ 2 * n, (-1 : ℤ) ≤ ssrwPos t w))
      (fun w h => h.2.2 h.1)]
    refine ssrwProb_congr (2 * n) fun w => ?_
    constructor
    · intro h1
      by_cases h2 : ∀ t ≤ 2 * n, (-1 : ℤ) ≤ ssrwPos t w
      · exact Or.inl h2
      · exact Or.inr ⟨h1, h2⟩
    · rintro (h2 | ⟨h1, _⟩)
      · exact fun t ht => h2 t (by omega)
      · exact h1
  have hprev_eq : ssrwProb (2 * n) (fun w => ∀ t ≤ 2 * (n - 1), (-1 : ℤ) ≤ ssrwPos t w) = 2 * centralBinomProb n := by
    have h2n : 2 * n = 2 * (n - 1) + 2 := by omega
    rw [h2n]
    have hrew : ssrwProb (2 * (n - 1) + 2) (fun w => ∀ t ≤ 2 * (n - 1), (-1 : ℤ) ≤ ssrwPos t w) =
        ssrwProb (2 * (n - 1) + 2) (fun w => ∀ t ≤ 2 * (n - 1), (-1 : ℤ) ≤ ssrwPos t (fun i : Fin (2 * (n - 1)) => w ⟨i.val, by omega⟩)) :=
      ssrwProb_congr _ fun w => forall₂_congr fun t ht => by rw [ssrwPos_prefix_eq w ht]
    rw [hrew, ssrwProb_prefix_eq (a := 2 * (n - 1)) (b := 2) (Q := fun v => ∀ t ≤ 2 * (n - 1), (-1 : ℤ) ≤ ssrwPos t v),
      ssrwProb_stay_ge_neg_one_even (n - 1), show n - 1 + 1 = n by omega]
  rw [hprev_eq, ssrwProb_stay_ge_neg_one_even n] at hsum
  have hsub := two_centralBinomProb_sub_succ n
  linarith only [hsum, hsub]

/-- **Theorem 1.5 (`spitzer_asymmetry_exact`) — Exact `2×` Spitzer Asymmetry Theorem**:
1. Pointwise ratio: `ℙ(τ_- = n) / ℙ(τ_+ = n) = (2 * n - 1) / (n + 1)` (`< 1` at `n = 1`, `= 1` at `n = 2`,
   `> 1` for all `n ≥ 3`), converging to `2` as `n → ∞`.
2. Survival-tail ratio: `ℙ(τ_- > N) / ℙ(τ_+ > N) = (2 * N + 1) / (N + 1) = 2 - 1 / (N + 1) → 2`! -/
theorem spitzer_asymmetry_exact :
    (∀ {n : ℕ}, 1 ≤ n →
      syrTupleLaw n (tupleDescFirstPassEq n) / syrTupleLaw n (tupleAscFirstPassEq n) =
        ((2 * n - 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) ∧
    (syrTupleLaw 1 (tupleDescFirstPassEq 1) < syrTupleLaw 1 (tupleAscFirstPassEq 1)) ∧
    (syrTupleLaw 2 (tupleDescFirstPassEq 2) = syrTupleLaw 2 (tupleAscFirstPassEq 2)) ∧
    (∀ {n : ℕ}, 3 ≤ n →
      syrTupleLaw n (tupleAscFirstPassEq n) < syrTupleLaw n (tupleDescFirstPassEq n)) ∧
    (∀ N : ℕ,
      syrTupleLaw N (tupleDescSurvives N) / syrTupleLaw N (tupleAscSurvives N) =
        ((2 * N + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ) ∧
      ((2 * N + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ) = 2 - 1 / ((N + 1 : ℕ) : ℝ)) ∧
    Filter.Tendsto (fun N : ℕ => syrTupleLaw N (tupleDescSurvives N) / syrTupleLaw N (tupleAscSurvives N))
      Filter.atTop (nhds 2) := by
  have hpt : ∀ {n : ℕ}, 1 ≤ n →
      syrTupleLaw n (tupleDescFirstPassEq n) / syrTupleLaw n (tupleAscFirstPassEq n) =
        ((2 * n - 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) := by
    intro n hn
    rw [syrTupleLaw_descFirstPassEq hn, syrTupleLaw_ascFirstPassEq hn]
    have hstep := catalanNum_succ_mul (n - 1)
    rw [show n - 1 + 1 = n by omega, show n - 1 + 2 = n + 1 by omega,
      show 2 * (n - 1) + 1 = 2 * n - 1 by omega] at hstep
    have hstepR : ((n + 1 : ℕ) : ℝ) * (catalanNum n : ℝ) =
        2 * ((2 * n - 1 : ℕ) : ℝ) * (catalanNum (n - 1) : ℝ) := by exact_mod_cast hstep
    have hcat_pos : (0 : ℝ) < (catalanNum (n - 1) : ℝ) := Nat.cast_pos.mpr (catalanNum_pos _)
    have h2eq : (2 : ℝ) ^ (2 * n) = 2 * (2 : ℝ) ^ (2 * n - 1) := by
      conv_lhs => rw [show 2 * n = (2 * n - 1) + 1 by omega, pow_succ']
    have hn1_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have h2pow_ne : (2 : ℝ) ^ (2 * n - 1) ≠ 0 := by positivity
    rw [h2eq]
    field_simp [hcat_pos.ne', hn1_ne, h2pow_ne]
    linarith only [hstepR]
  have hsurv : ∀ N : ℕ,
      syrTupleLaw N (tupleDescSurvives N) / syrTupleLaw N (tupleAscSurvives N) =
        ((2 * N + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ) ∧
      ((2 * N + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ) = 2 - 1 / ((N + 1 : ℕ) : ℝ) := by
    intro N
    have hpos : 0 < centralBinomProb N := by
      unfold centralBinomProb
      have : 0 < Nat.choose (2 * N) N := Nat.choose_pos (by omega)
      positivity
    rw [syrTupleLaw_descSurvives_eq_two_central, syrTupleLaw_ascSurvives,
      two_centralBinomProb_succ_eq_ratio, mul_div_cancel_right₀ _ hpos.ne']
    refine ⟨rfl, ?_⟩
    have hN1 : ((N + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)
    field_simp [hN1]; push_cast; ring
  refine ⟨hpt, ?_, ?_, ?_, hsurv, ?_⟩
  · rw [syrTupleLaw_descFirstPassEq le_rfl, syrTupleLaw_ascFirstPassEq le_rfl]
    norm_num [catalanNum, Nat.choose]
  · rw [syrTupleLaw_descFirstPassEq (by omega), syrTupleLaw_ascFirstPassEq (by omega)]
    norm_num [catalanNum, Nat.choose]
  · intro n hn
    have hpos_a : 0 < syrTupleLaw n (tupleAscFirstPassEq n) := by
      rw [syrTupleLaw_ascFirstPassEq (by omega)]
      have : 0 < catalanNum (n - 1) := catalanNum_pos _
      positivity
    have hrat := hpt (by omega : 1 ≤ n)
    have hgt1 : (1 : ℝ) < ((2 * n - 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) := by
      rw [one_lt_div (Nat.cast_pos.mpr (Nat.succ_pos n))]
      exact_mod_cast (show n + 1 < 2 * n - 1 by omega)
    rw [← hrat, one_lt_div hpos_a] at hgt1
    exact hgt1
  · have hlim : Filter.Tendsto (fun N : ℕ => (2 : ℝ) - 1 / ((N + 1 : ℕ) : ℝ)) Filter.atTop (nhds (2 - 0)) := by
      refine tendsto_const_nhds.sub ?_
      have h1 : Filter.Tendsto (fun N : ℕ => (((N + 1 : ℕ) : ℝ))⁻¹) Filter.atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1))
      simpa only [one_div] using h1
    rw [sub_zero] at hlim
    exact hlim.congr fun N => ((hsurv N).1.trans (hsurv N).2).symm

/-! ### Exact Generating Functions & Rational Wiener–Hopf Factorization -/

/-- Exact ascending ladder-time generating function `G_+(s) := 1 - √(1 - s)` (`s ≤ 1`). -/
noncomputable def syrAscPGF (s : ℝ) : ℝ :=
  1 - Real.sqrt (1 - s)

/-- Exact strict descending ladder-time generating function `G_-(s) := (2 - s - 2 √(1 - s)) / s`. -/
noncomputable def syrDescPGF (s : ℝ) : ℝ :=
  (2 - s - 2 * Real.sqrt (1 - s)) / s

/-- Exact zero-height weak-descending atom `G_0(s) := (1 - √(1 - s)) / 2 = G_+(s) / 2`
(`G_0(1) = 1/2`, explaining `1 / (1 - G_0(1)) = 2 = 𝔼[H_-] / 𝔼[H_+]`). -/
noncomputable def syrZeroAtomPGF (s : ℝ) : ℝ :=
  (1 - Real.sqrt (1 - s)) / 2

theorem syrAscPGF_quad {s : ℝ} (hs1 : s ≤ 1) :
    syrAscPGF s ^ 2 - 2 * syrAscPGF s + s = 0 := by
  unfold syrAscPGF
  have hsq : Real.sqrt (1 - s) ^ 2 = 1 - s := Real.sq_sqrt (by linarith only [hs1])
  linear_combination hsq

/-- **Theorem 1.6 (`tendsto_syrAscPGF_prefix` & `tendsto_syrDescPGF_prefix`) — Exact Finite-Sum
PGF Convergence (Zero Infinite-Series Machinery!)**:
1. For ALL `s ∈ [0, 1]`, `∑_{n=1}^N ℙ(τ_+ = n) * s^n → G_+(s) = 1 - √(1 - s)`.
2. For ALL `s ∈ (0, 1]`, `∑_{n=1}^N ℙ(τ_- = n) * s^n → G_-(s) = (2 - s - 2 √(1 - s)) / s`. -/
theorem tendsto_syrAscPGF_prefix {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    Filter.Tendsto
      (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, syrTupleLaw n (tupleAscFirstPassEq n) * s ^ n)
      Filter.atTop (nhds (syrAscPGF s)) := by
  let a : ℕ → ℝ := fun k => (catalanNum k : ℝ) / (2 : ℝ) ^ (2 * k + 1)
  let P : ℕ → ℝ := fun N => ∑ k ∈ Finset.range N, a k * s ^ (k + 1)
  have hP_eq : ∀ N : ℕ, ∑ n ∈ Finset.Icc 1 N, syrTupleLaw n (tupleAscFirstPassEq n) * s ^ n = P N := by
    intro N
    refine Finset.sum_bij (fun n _ => n - 1) ?_ ?_ ?_ ?_
    · intro n hn; rcases Finset.mem_Icc.mp hn with ⟨hn1, hnN⟩; exact Finset.mem_range.mpr (by omega)
    · intro n₁ h1 n₂ h2 hEq
      have := (Finset.mem_Icc.mp h1).1; have := (Finset.mem_Icc.mp h2).1; omega
    · intro k hk; refine ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩, by omega⟩
    · intro n hn
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      rw [syrTupleLaw_ascFirstPassEq hn1]
      dsimp only [a]
      rw [show 2 * (n - 1) + 1 = 2 * n - 1 by omega, show n - 1 + 1 = n by omega]
  have ha_nn : ∀ k, 0 ≤ a k := fun k => by dsimp only [a]; positivity
  have hP_sum_one : ∀ N : ℕ, ∑ k ∈ Finset.range N, a k = 1 - centralBinomProb N := by
    intro N
    induction N with
    | zero => simp [centralBinomProb]
    | succ m ih =>
        rw [Finset.sum_range_succ, ih]
        have hsub := centralBinomProb_sub_succ m
        dsimp only [a]; linarith only [hsub]
  have hP_mono : Monotone P := by
    intro M N hMN
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hMN)
      (fun k _ _ => mul_nonneg (ha_nn k) (pow_nonneg hs0 _))
  have hP_le1 : ∀ N : ℕ, P N ≤ 1 := by
    intro N
    have hle : P N ≤ ∑ k ∈ Finset.range N, a k := by
      refine Finset.sum_le_sum fun k _ => ?_
      have hsp : s ^ (k + 1) ≤ 1 := pow_le_one₀ hs0 hs1
      nlinarith only [ha_nn k, hsp]
    have hcb_nn : 0 ≤ centralBinomProb N := by unfold centralBinomProb; positivity
    linarith only [hle, hP_sum_one N, hcb_nn]
  have hP_nn : ∀ N : ℕ, 0 ≤ P N := fun N =>
    Finset.sum_nonneg fun k _ => mul_nonneg (ha_nn k) (pow_nonneg hs0 _)
  -- Monotone bounded sequence `P N` converges to `L := ⨆ N, P N ∈ [0, 1]`:
  have hbdd : BddAbove (Set.range P) := ⟨1, by rintro _ ⟨N, rfl⟩; exact hP_le1 N⟩
  have hlim_L : Filter.Tendsto P Filter.atTop (nhds (⨆ N, P N)) :=
    tendsto_atTop_ciSup hP_mono hbdd
  set L : ℝ := ⨆ N, P N
  have hL_nn : 0 ≤ L := le_trans (hP_nn 0) (le_ciSup hbdd 0)
  have hL_le1 : L ≤ 1 := ciSup_le hP_le1
  -- Exact Cauchy-product sandwich: `2 * P (N + 1) - s ≤ P N ^ 2 ≤ 2 * P (2 * N) - s`!
  have hconv_a : ∀ m : ℕ, 2 * a (m + 1) = ∑ i ∈ Finset.range (m + 1), a i * a (m - i) := by
    intro m
    have hc : (catalanNum (m + 1) : ℝ) = ∑ i ∈ Finset.range (m + 1), (catalanNum i : ℝ) * (catalanNum (m - i) : ℝ) := by
      exact_mod_cast catalanNum_conv m
    have h2split : ∀ i ∈ Finset.range (m + 1),
        a i * a (m - i) = ((catalanNum i : ℝ) * (catalanNum (m - i) : ℝ)) / (2 : ℝ) ^ (2 * m + 2) := by
      intro i hi
      have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      dsimp only [a]
      rw [div_mul_div_comm, ← pow_add, show (2 * i + 1) + (2 * (m - i) + 1) = 2 * m + 2 by omega]
    rw [Finset.sum_congr rfl h2split, ← Finset.sum_div, ← hc]
    dsimp only [a]
    rw [show 2 * (m + 1) + 1 = (2 * m + 2) + 1 by omega, pow_succ']
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (2 * m + 2) := by positivity
    field_simp [hpos.ne']
  have hP_two_sub : ∀ M : ℕ, 2 * P (M + 1) - s =
      ∑ m ∈ Finset.range M, (∑ i ∈ Finset.range (m + 1), a i * a (m - i)) * s ^ (m + 2) := by
    intro M
    dsimp only [P]
    rw [Finset.sum_range_succ']
    have ha0 : a 0 = 1 / 2 := by dsimp only [a]; norm_num [catalanNum]
    rw [ha0, pow_one, mul_add, Finset.mul_sum]
    have hcancel : 2 * ((1 / 2 : ℝ) * s) = s := by ring
    rw [add_sub_assoc, hcancel, sub_self, add_zero]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← mul_assoc, hconv_a m]
  have hP_sq_sand : ∀ N : ℕ, 1 ≤ N → 2 * P (N + 1) - s ≤ P N ^ 2 ∧ P N ^ 2 ≤ 2 * P (2 * N) - s := by
    intro N hN1
    have hsq_eq : P N ^ 2 = ∑ p ∈ Finset.range N ×ˢ Finset.range N, (a p.1 * a p.2) * s ^ (p.1 + p.2 + 2) := by
      rw [sq, Finset.sum_mul_sum, ← Finset.sum_product']
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [show p.1 + p.2 + 2 = (p.1 + 1) + (p.2 + 1) by omega, pow_add]; ring
    have hdiag : ∀ M : ℕ,
        ∑ m ∈ Finset.range M, (∑ i ∈ Finset.range (m + 1), a i * a (m - i)) * s ^ (m + 2) =
        ∑ p ∈ (Finset.range M ×ˢ Finset.range M).filter (fun p => p.1 + p.2 < M),
          (a p.1 * a p.2) * s ^ (p.1 + p.2 + 2) := by
      intro M
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_sigma']
      refine Finset.sum_bij (fun x _ => (x.2, x.1 - x.2)) ?_ ?_ ?_ ?_
      · intro x hx
        rcases Finset.mem_sigma.mp hx with ⟨hm, hi⟩
        have hm' := Finset.mem_range.mp hm
        have hi' := Finset.mem_range.mp hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
          Finset.mem_range.mpr (by omega)⟩, by omega⟩
      · intro x₁ h1 x₂ h2 hEq
        have hfst : x₁.2 = x₂.2 := congrArg Prod.fst hEq
        have hsnd : x₁.1 - x₁.2 = x₂.1 - x₂.2 := congrArg Prod.snd hEq
        have hi1 := Finset.mem_range.mp (Finset.mem_sigma.mp h1).2
        have hi2 := Finset.mem_range.mp (Finset.mem_sigma.mp h2).2
        exact Sigma.ext (by omega) (heq_of_eq hfst)
      · intro p hp
        rcases Finset.mem_filter.mp hp with ⟨_, hlt⟩
        refine ⟨⟨p.1 + p.2, p.1⟩, Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr hlt, Finset.mem_range.mpr (by dsimp; omega)⟩, ?_⟩
        ext <;> simp
      · intro x hx
        have hi := Finset.mem_range.mp (Finset.mem_sigma.mp hx).2
        rw [show x.2 + (x.1 - x.2) + 2 = x.1 + 2 by omega]
    have hterm_nn : ∀ p : ℕ × ℕ, 0 ≤ (a p.1 * a p.2) * s ^ (p.1 + p.2 + 2) := fun p =>
      mul_nonneg (mul_nonneg (ha_nn _) (ha_nn _)) (pow_nonneg hs0 _)
    constructor
    · rw [hP_two_sub N, hdiag N, hsq_eq]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun p _ _ => hterm_nn p)
    · rw [show 2 * N = (2 * N - 1) + 1 by omega, hP_two_sub (2 * N - 1), hdiag (2 * N - 1), hsq_eq]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _ => hterm_nn p)
      intro p hp
      rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
      have h1' := Finset.mem_range.mp h1
      have h2' := Finset.mem_range.mp h2
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
        Finset.mem_range.mpr (by omega)⟩, by omega⟩
  have hquad_L : L ^ 2 = 2 * L - s := by
    have hlim_sq : Filter.Tendsto (fun N => P N ^ 2) Filter.atTop (nhds (L ^ 2)) := hlim_L.pow 2
    have hlim_lo : Filter.Tendsto (fun N => 2 * P (N + 1) - s) Filter.atTop (nhds (2 * L - s)) :=
      ((hlim_L.comp (Filter.tendsto_add_atTop_nat 1)).const_mul 2).sub_const s
    have hlim_hi : Filter.Tendsto (fun N => 2 * P (2 * N) - s) Filter.atTop (nhds (2 * L - s)) := by
      have h2m : Filter.Tendsto (fun N : ℕ => 2 * N) Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun n hn => by omega⟩
      exact ((hlim_L.comp h2m).const_mul 2).sub_const s
    exact le_antisymm
      (le_of_tendsto_of_tendsto hlim_sq hlim_hi (Filter.eventually_ge_atTop 1 |>.mono fun N hN => (hP_sq_sand N hN).2))
      (le_of_tendsto_of_tendsto hlim_lo hlim_sq (Filter.eventually_ge_atTop 1 |>.mono fun N hN => (hP_sq_sand N hN).1))
  have hL_eq : L = syrAscPGF s := by
    unfold syrAscPGF
    have hsq : (1 - L) ^ 2 = 1 - s := by linarith only [hquad_L]
    have hrt : Real.sqrt (1 - s) = 1 - L := by
      rw [← hsq, Real.sqrt_sq (by linarith only [hL_le1])]
    linarith only [hrt]
  rw [← hL_eq]
  exact hlim_L.congr fun N => (hP_eq N).symm

theorem tendsto_syrDescPGF_prefix {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    Filter.Tendsto
      (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, syrTupleLaw n (tupleDescFirstPassEq n) * s ^ n)
      Filter.atTop (nhds (syrDescPGF s)) := by
  have hrel : ∀ N : ℕ,
      ∑ n ∈ Finset.Icc 1 N, syrTupleLaw n (tupleDescFirstPassEq n) * s ^ n =
        (2 * (∑ n ∈ Finset.Icc 1 (N + 1), syrTupleLaw n (tupleAscFirstPassEq n) * s ^ n) - s) / s := by
    intro N
    have hsplit : Finset.Icc 1 (N + 1) = insert 1 ((Finset.Icc 1 N).image (· + 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_image]
      constructor
      · intro ⟨h1, h2⟩
        by_cases hk1 : k = 1
        · exact Or.inl hk1
        · exact Or.inr ⟨k - 1, ⟨by omega, by omega⟩, by omega⟩
      · rintro (rfl | ⟨m, ⟨hm1, hmN⟩, rfl⟩) <;> omega
    have h1not : (1 : ℕ) ∉ (Finset.Icc 1 N).image (· + 1) := by
      simp only [Finset.mem_image, Finset.mem_Icc]; rintro ⟨m, ⟨hm1, _⟩, hEq⟩; omega
    rw [hsplit, Finset.sum_insert h1not, Finset.sum_image (fun _ _ _ _ h => by omega)]
    have ht1 : syrTupleLaw 1 (tupleAscFirstPassEq 1) * s ^ 1 = s / 2 := by
      rw [syrTupleLaw_ascFirstPassEq le_rfl, pow_one]; norm_num [catalanNum]; ring
    rw [ht1, mul_add, show 2 * (s / 2) = s by ring, add_sub_cancel_left, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    rw [syrTupleLaw_descFirstPassEq hn1, syrTupleLaw_ascFirstPassEq (by omega : 1 ≤ n + 1)]
    rw [show n + 1 - 1 = n by omega, show 2 * (n + 1) - 1 = 2 * n + 1 by omega, pow_succ, pow_succ]
    have h2n_ne : (2 : ℝ) ^ (2 * n) ≠ 0 := by positivity
    field_simp [hs0.ne', h2n_ne]
  have hasc := (tendsto_syrAscPGF_prefix hs0.le hs1).comp (Filter.tendsto_add_atTop_nat 1)
  have hlim : Filter.Tendsto
      (fun N : ℕ => (2 * (∑ n ∈ Finset.Icc 1 (N + 1), syrTupleLaw n (tupleAscFirstPassEq n) * s ^ n) - s) / s)
      Filter.atTop (nhds ((2 * syrAscPGF s - s) / s)) :=
    ((hasc.const_mul 2).sub_const s).div_const s
  have hGeq : (2 * syrAscPGF s - s) / s = syrDescPGF s := by
    unfold syrAscPGF syrDescPGF; ring
  rw [hGeq] at hlim
  exact hlim.congr fun N => (hrel N).symm

/-- **Theorem 1.7 (`wiener_hopf_factorization`) — Exact Rational Wiener–Hopf Factorization**:
1. Polynomial form (`∀ s ≤ 1, z ≠ 0`):
   `2 - s * z - z⁻¹ = (1 - syrAscPGF s * z) * (1 + √(1 - s) - z⁻¹)`.
2. Three-factor Spitzer–Wiener–Hopf decomposition (`∀ s ∈ (0, 1], z ≠ 0, 2 * z - 1 ≠ 0`):
   `1 - s * (z / (2 - z⁻¹)) = (1 - syrAscPGF s * z) * (1 - syrZeroAtomPGF s) * (1 - syrDescPGF s * (z⁻¹ / (2 - z⁻¹)))`. -/
theorem wiener_hopf_poly_factorization {s z : ℝ} (hs1 : s ≤ 1) (hz : z ≠ 0) :
    2 - s * z - z⁻¹ = (1 - syrAscPGF s * z) * (1 + Real.sqrt (1 - s) - z⁻¹) := by
  unfold syrAscPGF
  have hsq : Real.sqrt (1 - s) ^ 2 = 1 - s := Real.sq_sqrt (by linarith only [hs1])
  apply mul_right_cancel₀ hz
  have hL : (2 - s * z - z⁻¹) * z = 2 * z - s * z ^ 2 - 1 := by
    rw [sub_mul, sub_mul, inv_mul_cancel₀ hz]; ring
  have hR : (1 - (1 - Real.sqrt (1 - s)) * z) * (1 + Real.sqrt (1 - s) - z⁻¹) * z =
      (1 - (1 - Real.sqrt (1 - s)) * z) * ((1 + Real.sqrt (1 - s)) * z - 1) := by
    rw [mul_assoc]; congr 1; rw [sub_mul, inv_mul_cancel₀ hz]
  rw [hL, hR]
  linear_combination -(z ^ 2) * hsq

theorem wiener_hopf_spitzer_three_factor {s z : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1)
    (hz : z ≠ 0) (h2z : 2 * z - 1 ≠ 0) :
    1 - s * (z / (2 - z⁻¹)) =
      (1 - syrAscPGF s * z) * (1 - syrZeroAtomPGF s) *
        (1 - syrDescPGF s * (z⁻¹ / (2 - z⁻¹))) := by
  unfold syrAscPGF syrZeroAtomPGF syrDescPGF
  have hden : 2 - z⁻¹ ≠ 0 := by
    intro h0; apply h2z
    have := congrArg (· * z) h0
    rw [sub_mul, inv_mul_cancel₀ hz, zero_mul] at this
    exact this
  have hsq : Real.sqrt (1 - s) ^ 2 = 1 - s := Real.sq_sqrt (by linarith only [hs1])
  have h2z_eq : (2 - z⁻¹) * z = 2 * z - 1 := by rw [sub_mul, inv_mul_cancel₀ hz]
  have hq1 : z / (2 - z⁻¹) = z ^ 2 / (2 * z - 1) := by
    rw [div_eq_div_iff hden h2z]; rw [← h2z_eq]; ring
  have hq2 : z⁻¹ / (2 - z⁻¹) = 1 / (2 * z - 1) := by
    rw [div_eq_div_iff hden h2z, one_mul, ← h2z_eq, mul_comm (2 - z⁻¹) z, ← mul_assoc, inv_mul_cancel₀ hz, one_mul]
  rw [hq1, hq2]
  have hsne : s ≠ 0 := hs0.ne'
  have hmid : (1 - (1 - Real.sqrt (1 - s)) / 2) *
      (1 - (2 - s - 2 * Real.sqrt (1 - s)) / s * (1 / (2 * z - 1))) =
      ((1 + Real.sqrt (1 - s)) * z - 1) / (2 * z - 1) := by
    have hmul : 2 * s * (2 * z - 1) ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hsne) h2z
    apply mul_right_cancel₀ hmul
    have hL : (1 - (1 - Real.sqrt (1 - s)) / 2) *
        (1 - (2 - s - 2 * Real.sqrt (1 - s)) / s * (1 / (2 * z - 1))) * (2 * s * (2 * z - 1)) =
        (1 + Real.sqrt (1 - s)) * (s * (2 * z - 1) - (2 - s - 2 * Real.sqrt (1 - s))) := by
      field_simp [hsne, h2z]; ring
    have hR : ((1 + Real.sqrt (1 - s)) * z - 1) / (2 * z - 1) * (2 * s * (2 * z - 1)) =
        2 * s * ((1 + Real.sqrt (1 - s)) * z - 1) := by
      rw [mul_comm (2 * s), ← mul_assoc, div_mul_cancel₀ _ h2z]; ring
    rw [hL, hR]
    linear_combination 2 * hsq
  rw [mul_assoc, hmid]
  have hL : 1 - s * (z ^ 2 / (2 * z - 1)) = (2 * z - 1 - s * z ^ 2) / (2 * z - 1) := by
    rw [sub_div, div_self h2z, mul_div_assoc]
  have hR : (1 - (1 - Real.sqrt (1 - s)) * z) * (((1 + Real.sqrt (1 - s)) * z - 1) / (2 * z - 1)) =
      ((1 - (1 - Real.sqrt (1 - s)) * z) * ((1 + Real.sqrt (1 - s)) * z - 1)) / (2 * z - 1) := by
    ring
  rw [hL, hR]
  congr 1
  linear_combination -(z ^ 2) * hsq

end WienerHopfAndDualCatalanLaws

/-! ## Part 2: Memoryless Descending Ladder Height (`H_- ~ Geom(1/2)`) & Exact Ballot Maximum Law -/

section MemorylessLadderHeightAndBallotLaw

/-- Exact `ssrw` characterization of `tupleDescFirstPassAndOvershoot n r u`:
on `w := tupleToCoins (2 * n + r) u` (`n ≥ 1, r ≥ 1`), `τ_- = n ∧ H_- = r` holds iff:
1. the prefix `0..2*(n - 1)` stays `≥ -1` and ends at `0` (shifted Dyck path of length `2*(n - 1)`),
2. bits `2*(n - 1), ..., 2*n + r - 2` are all `false`,
3. bit `2*n + r - 1` is `true`! -/
private theorem tupleDescFirstPassAndOvershoot_iff_ssrw {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r)
    {u : List ℕ} (hpos : ∀ a ∈ u, 1 ≤ a) (hlen : 2 * n + r ≤ u.length) :
    tupleDescFirstPassAndOvershoot n r u ↔
      (∀ t ≤ 2 * (n - 1), (-1 : ℤ) ≤ ssrwPos t (tupleToCoins (2 * n + r) u)) ∧
      ssrwPos (2 * (n - 1)) (tupleToCoins (2 * n + r) u) = 0 ∧
      (∀ i : Fin (2 * n + r), 2 * (n - 1) ≤ i.val → i.val < 2 * n + r - 1 →
        tupleToCoins (2 * n + r) u i = false) ∧
      tupleToCoins (2 * n + r) u ⟨2 * n + r - 1, by omega⟩ = true := by
  have htake_prev : tupleDescSurvives (n - 1) u ↔ ∀ t ≤ 2 * (n - 1), (-1 : ℤ) ≤ ssrwPos t (tupleToCoins (2 * n + r) u) := by
    have h1 := tupleDescSurvives_iff_ssrw (N := n - 1) hpos (by omega : 2 * (n - 1) ≤ u.length)
    rw [h1]
    have hcoins : ∀ i : Fin (2 * (n - 1)),
        tupleToCoins (2 * (n - 1)) u i = tupleToCoins (2 * n + r) u ⟨i.val, by omega⟩ := by
      intro i; unfold tupleToCoins; simp only [decide_eq_decide]
      constructor
      · rintro ⟨j, hj, hsum⟩
        exact ⟨j, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, by have := (Finset.mem_Icc.mp hj).2; omega⟩, hsum⟩
      · rintro ⟨j, hj, hsum⟩
        have hlen_j : j ≤ (u.take j).sum := list_sum_take_ge_len_wh hpos (le_trans (Finset.mem_Icc.mp hj).2 hlen)
        exact ⟨j, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, by omega⟩, hsum⟩
    have hpos_eq : ∀ t ≤ 2 * (n - 1), ssrwPos t (tupleToCoins (2 * (n - 1)) u) = ssrwPos t (tupleToCoins (2 * n + r) u) := by
      intro t ht
      induction t with
      | zero => simp [ssrwPos_zero]
      | succ k ih =>
          rw [ssrwPos_succ (by omega : k < 2 * (n - 1)), ssrwPos_succ (by omega : k < 2 * n + r),
            ih (by omega), hcoins ⟨k, by omega⟩]
    exact forall₂_congr fun t ht => by rw [hpos_eq t ht]
  constructor
  · rintro ⟨_, _, hsurv, hsum_n⟩
    have hge_prev := htake_prev.mp hsurv
    have hSn_gt : ¬ ((u.take n).sum ≤ 2 * (n - 1)) := by omega
    have hW_lt2 : ssrwPos (2 * (n - 1)) (tupleToCoins (2 * n + r) u) < 2 := by
      have hnot := (sum_take_le_iff_ssrwPos_tupleToCoins hpos hlen (by omega : n ≤ 2 * n + r) (by omega : 2 * (n - 1) ≤ 2 * n + r)).not.mp hSn_gt
      omega
    have hW_ge0 : 0 ≤ ssrwPos (2 * (n - 1)) (tupleToCoins (2 * n + r) u) := by
      by_cases hn1 : n = 1
      · subst hn1; simp [ssrwPos_zero]
      · have hle := hsurv (n - 1) (by omega) le_rfl
        have hW := (sum_take_le_iff_ssrwPos_tupleToCoins hpos hlen (by omega : n - 1 ≤ 2 * n + r) (by omega : 2 * (n - 1) ≤ 2 * n + r)).mp hle
        omega
    have hp := ssrwPos_mod_two (tupleToCoins (2 * n + r) u) (by omega : 2 * (n - 1) ≤ 2 * n + r)
    have hW_eq0 : ssrwPos (2 * (n - 1)) (tupleToCoins (2 * n + r) u) = 0 := by omega
    refine ⟨hge_prev, hW_eq0, ?_, ?_⟩
    · intro i hi1 hi2
      refine (tupleToCoins_eq_false_iff (2 * n + r) u i).mpr ?_
      rintro ⟨j, hj, hsum_j⟩
      rcases Finset.mem_Icc.mp hj with ⟨hj1, hjM⟩
      by_cases hjn : j < n
      · have hle : (u.take j).sum ≤ 2 * (n - 1) := by
          have := hsurv j hj1 (by omega); omega
        omega
      · have hge : (u.take n).sum ≤ (u.take j).sum :=
          list_sum_take_mono_wh hpos (by omega) (le_trans hjM hlen)
        omega
    · refine (tupleToCoins_eq_true_iff (2 * n + r) u ⟨2 * n + r - 1, by omega⟩).mpr ?_
      exact ⟨n, Finset.mem_Icc.mpr ⟨hn, by omega⟩, by dsimp; omega⟩
  · rintro ⟨hge_prev, hW_eq0, hfalses, htrue⟩
    have hsurv := htake_prev.mpr hge_prev
    refine ⟨hn, hr, hsurv, ?_⟩
    have hdesc_pos : ∀ k, k ≤ r + 1 →
        ssrwPos (2 * (n - 1) + k) (tupleToCoins (2 * n + r) u) = -(k : ℤ) := by
      intro k hk
      induction k with
      | zero => simpa using hW_eq0
      | succ m ih =>
          rw [show 2 * (n - 1) + (m + 1) = (2 * (n - 1) + m) + 1 by omega,
            ssrwPos_succ (by omega : 2 * (n - 1) + m < 2 * n + r), ih (by omega)]
          have hf := hfalses ⟨2 * (n - 1) + m, by omega⟩ (by dsimp; omega) (by dsimp; omega)
          rw [hf]; simp [ssrwStep]; omega
    have hW_before : ssrwPos (2 * n + r - 1) (tupleToCoins (2 * n + r) u) = -((r + 1 : ℕ) : ℤ) := by
      have h := hdesc_pos (r + 1) le_rfl
      rwa [show 2 * (n - 1) + (r + 1) = 2 * n + r - 1 by omega] at h
    have hW_end : ssrwPos (2 * n + r) (tupleToCoins (2 * n + r) u) = -(r : ℤ) := by
      rw [ssrwPos_pred_succ (by omega : 1 ≤ 2 * n + r) le_rfl (tupleToCoins (2 * n + r) u),
        hW_before, htrue]
      simp [ssrwStep]
    have hle_M : (u.take n).sum ≤ 2 * n + r :=
      (sum_take_le_iff_ssrwPos_tupleToCoins hpos hlen (by omega : n ≤ 2 * n + r) le_rfl).mpr (by omega)
    have hnot_lt : ¬ ((u.take n).sum ≤ 2 * n + r - 1) :=
      (sum_take_le_iff_ssrwPos_tupleToCoins hpos hlen (by omega : n ≤ 2 * n + r) (by omega)).not.mpr (by omega)
    omega

/-- **Theorem 2.1 (`syrTupleLaw_descFirstPassAndOvershoot`) — Exact Memoryless Descending Ladder
Height & Independence from `τ_-`**:
for ALL `n ≥ 1` and `r ≥ 1`:
`ℙ(τ_- = n ∧ H_- = r) = ℙ(τ_- = n) * 2^(-r) = (catalanNum n / 2^(2 * n)) * 2^(-r)`! -/
theorem syrTupleLaw_descFirstPassAndOvershoot {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) :
    syrTupleLaw n (tupleDescFirstPassAndOvershoot n r) =
      syrTupleLaw n (tupleDescFirstPassEq n) * (2 : ℝ) ^ (-(r : ℤ)) := by
  rw [syrTupleLaw_descFirstPassEq hn]
  rw [← syrTupleLaw_take_eq (show n ≤ 2 * n + r by omega)]
  have hcongr : syrTupleLaw (2 * n + r) (fun u => tupleDescFirstPassAndOvershoot n r (u.take n)) =
      syrTupleLaw (2 * n + r) (fun u =>
        (∀ t ≤ 2 * (n - 1), (-1 : ℤ) ≤ ssrwPos t (tupleToCoins (2 * n + r) u)) ∧
        ssrwPos (2 * (n - 1)) (tupleToCoins (2 * n + r) u) = 0 ∧
        (∀ i : Fin (2 * n + r), 2 * (n - 1) ≤ i.val → i.val < 2 * n + r - 1 →
          tupleToCoins (2 * n + r) u i = false) ∧
        tupleToCoins (2 * n + r) u ⟨2 * n + r - 1, by omega⟩ = true) := by
    refine syrTupleLaw_congr_pos (2 * n + r) fun u hlen hpos => ?_
    have htake : tupleDescFirstPassAndOvershoot n r (u.take n) ↔ tupleDescFirstPassAndOvershoot n r u := by
      unfold tupleDescFirstPassAndOvershoot tupleDescSurvives
      simp only [List.take_take, min_eq_left le_rfl]
      refine and_congr_right fun _ => and_congr_right fun _ => and_congr_left fun _ =>
        forall₃_congr fun j _ hj => ?_
      rw [min_eq_left (by omega : j ≤ n)]
    rw [htake, tupleDescFirstPassAndOvershoot_iff_ssrw hn hr hpos hlen.ge]
  rw [hcongr, syrTupleLaw_tupleToCoins_eq_ssrwProb (2 * n + r) (fun w =>
    (∀ t ≤ 2 * (n - 1), (-1 : ℤ) ≤ ssrwPos t w) ∧
    ssrwPos (2 * (n - 1)) w = 0 ∧
    (∀ i : Fin (2 * n + r), 2 * (n - 1) ≤ i.val → i.val < 2 * n + r - 1 → w i = false) ∧
    w ⟨2 * n + r - 1, by omega⟩ = true)]
  -- The suffix `2*(n-1) .. 2*n+r-1` (`r + 2` bits) is completely fixed (`false, ..., false, true`),
  -- so the count equals the exact shifted-Dyck count `catalanNum n` on `Fin (2 * (n - 1)) → Bool`!
  set a : ℕ := 2 * (n - 1)
  set b : ℕ := r + 2
  have hab : 2 * n + r = a + b := by dsimp only [a, b]; omega
  have hdyck := ssrwProb_shifted_dyck hn
  rw [ssrwProb_eq_card_div] at hdyck ⊢
  have hcard :
      ((Finset.univ : Finset (Fin (2 * n + r) → Bool)).filter (fun w =>
        (∀ t ≤ 2 * (n - 1), (-1 : ℤ) ≤ ssrwPos t w) ∧
        ssrwPos (2 * (n - 1)) w = 0 ∧
        (∀ i : Fin (2 * n + r), 2 * (n - 1) ≤ i.val → i.val < 2 * n + r - 1 → w i = false) ∧
        w ⟨2 * n + r - 1, by omega⟩ = true)).card =
      ((Finset.univ : Finset (Fin (2 * (n - 1)) → Bool)).filter (fun v =>
        (∀ t ≤ 2 * (n - 1), (-1 : ℤ) ≤ ssrwPos t v) ∧ ssrwPos (2 * (n - 1)) v = 0)).card := by
    let restrict : (Fin (2 * n + r) → Bool) → (Fin (2 * (n - 1)) → Bool) :=
      fun w i => w ⟨i.val, by omega⟩
    let extend : (Fin (2 * (n - 1)) → Bool) → (Fin (2 * n + r) → Bool) :=
      fun v j => if hj : j.val < 2 * (n - 1) then v ⟨j.val, hj⟩
        else if j.val = 2 * n + r - 1 then true else false
    have hpos_res : ∀ (w : Fin (2 * n + r) → Bool) (t : ℕ), t ≤ 2 * (n - 1) →
        ssrwPos t (restrict w) = ssrwPos t w := by
      intro w t ht
      induction t with
      | zero => simp [ssrwPos_zero]
      | succ k ih =>
          rw [ssrwPos_succ (by omega : k < 2 * (n - 1)), ssrwPos_succ (by omega : k < 2 * n + r),
            ih (by omega)]
    refine Finset.card_bij (fun w _ => restrict w) ?_ ?_ ?_
    · intro w hw
      rcases (Finset.mem_filter.mp hw).2 with ⟨hge, h0, _, _⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · intro t ht; rw [hpos_res w t ht]; exact hge t ht
      · rw [hpos_res w (2 * (n - 1)) le_rfl]; exact h0
    · intro w₁ h1 w₂ h2 hEq
      rcases (Finset.mem_filter.mp h1).2 with ⟨_, _, hf1, ht1⟩
      rcases (Finset.mem_filter.mp h2).2 with ⟨_, _, hf2, ht2⟩
      funext j
      by_cases hj : j.val < 2 * (n - 1)
      · exact congrFun hEq ⟨j.val, hj⟩
      · by_cases hjL : j.val = 2 * n + r - 1
        · have hfin : j = ⟨2 * n + r - 1, by omega⟩ := Fin.ext hjL
          rw [hfin, ht1, ht2]
        · rw [hf1 j (by omega) (by omega), hf2 j (by omega) (by omega)]
    · intro v hv
      rcases (Finset.mem_filter.mp hv).2 with ⟨hge, h0⟩
      have hre : restrict (extend v) = v := by
        funext i; simp [restrict, extend, i.isLt]
      refine ⟨extend v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_, ?_⟩, hre⟩
      · intro t ht; rw [← hpos_res (extend v) t ht, hre]; exact hge t ht
      · rw [← hpos_res (extend v) (2 * (n - 1)) le_rfl, hre]; exact h0
      · intro i hi1 hi2; simp [extend, show ¬ (i.val < 2 * (n - 1)) by omega, show i.val ≠ 2 * n + r - 1 by omega]
      · simp [extend, show ¬ (2 * n + r - 1 < 2 * (n - 1)) by omega]
  have h2a_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * (n - 1)) := by positivity
  have hcat_eq : (((Finset.univ : Finset (Fin (2 * (n - 1)) → Bool)).filter (fun v =>
        (∀ t ≤ 2 * (n - 1), (-1 : ℤ) ≤ ssrwPos t v) ∧ ssrwPos (2 * (n - 1)) v = 0)).card : ℝ) =
      (catalanNum n : ℝ) := (div_left_inj₀ h2a_pos.ne').mp hdyck
  rw [hcard, hcat_eq, pow_add, zpow_neg, zpow_natCast]
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * n) := by positivity
  have h2r_pos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
  field_simp [h2n_pos.ne', h2r_pos.ne']

/-- Exact closed-form truncated mean of the `Geom(1/2)` descending ladder height `H_-`:
`∑_{r=1}^R r * 2^(-r) = 2 - (R + 2) / 2^R → 2`! -/
theorem geom_overshoot_mean_prefix (R : ℕ) :
    ∑ r ∈ Finset.Icc 1 R, (r : ℝ) * (2 : ℝ) ^ (-(r : ℤ)) =
      2 - ((R + 2 : ℕ) : ℝ) / (2 : ℝ) ^ R := by
  induction R with
  | zero => norm_num
  | succ m ih =>
      have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
      rw [hsplit, Finset.sum_insert hnot, ih, zpow_neg, zpow_natCast, pow_succ]
      have h2m : (2 : ℝ) ^ m ≠ 0 := by positivity
      field_simp [h2m]; push_cast; ring

theorem tendsto_geom_overshoot_mean :
    Filter.Tendsto
      (fun R : ℕ => ∑ r ∈ Finset.Icc 1 R, (r : ℝ) * (2 : ℝ) ^ (-(r : ℤ)))
      Filter.atTop (nhds 2) := by
  simp_rw [geom_overshoot_mean_prefix]
  have hzero : Filter.Tendsto (fun R : ℕ => ((R + 2 : ℕ) : ℝ) / (2 : ℝ) ^ R) Filter.atTop (nhds 0) := by
    refine squeeze_zero (fun R => by positivity) (fun R => ?_)
      (show Filter.Tendsto (fun R : ℕ => (6 : ℝ) / ((R + 1 : ℕ) : ℝ)) Filter.atTop (nhds 0) by
        simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1))).const_mul (6 : ℝ))
    have hnat : (R + 2) * (R + 1) ≤ 6 * 2 ^ R := by
      induction R with
      | zero => norm_num
      | succ k ih =>
          rw [pow_succ']
          by_cases hk : k ≤ 2
          · interval_cases k <;> norm_num
          · nlinarith only [ih, hk]
    rw [div_le_div_iff₀ (by positivity) (Nat.cast_pos.mpr (Nat.succ_pos R))]
    exact_mod_cast hnat
  simpa only [sub_zero] using tendsto_const_nhds.sub hzero

/-! ### Exact Higher-Level Ballot First-Passage Law (`τ_r = n`) & Running-Maximum Identity -/

private theorem tupleLevelFirstPassEq_iff_ssrw {r n : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n)
    {u : List ℕ} (hpos : ∀ a ∈ u, 1 ≤ a) (hlen : 2 * n - r ≤ u.length) :
    tupleLevelFirstPassEq r n u ↔
      (∀ t < 2 * n - r, ssrwPos t (tupleToCoins (2 * n - r) u) < (r : ℤ)) ∧
      ssrwPos (2 * n - r) (tupleToCoins (2 * n - r) u) = (r : ℤ) := by
  constructor
  · rintro ⟨_, _, hsurv, hsum_n⟩
    have hW_ge : (r : ℤ) ≤ ssrwPos (2 * n - r) (tupleToCoins (2 * n - r) u) := by
      have h := (sum_take_le_iff_ssrwPos_tupleToCoins hpos hlen (by omega : n ≤ 2 * n - r) le_rfl).mp (by omega)
      omega
    have hW_lt : ∀ t < 2 * n - r, ssrwPos t (tupleToCoins (2 * n - r) u) < (r : ℤ) := by
      intro t ht
      by_contra hge; push Not at hge
      have hhit : ∀ m, m < 2 * n - r → (r : ℤ) ≤ ssrwPos m (tupleToCoins (2 * n - r) u) →
          ∃ s ≤ m, ssrwPos s (tupleToCoins (2 * n - r) u) = (r : ℤ) := by
        intro m
        induction m with
        | zero => intro _ h0; rw [ssrwPos_zero] at h0; omega
        | succ k ih =>
            intro hk hge'
            by_cases hkr : (r : ℤ) ≤ ssrwPos k (tupleToCoins (2 * n - r) u)
            · rcases ih (by omega) hkr with ⟨s, hs, hseq⟩
              exact ⟨s, by omega, hseq⟩
            · have hstep := ssrwPos_succ (by omega : k < 2 * n - r) (tupleToCoins (2 * n - r) u)
              have hle1 : ssrwStep (tupleToCoins (2 * n - r) u ⟨k, by omega⟩) ≤ 1 := by
                cases tupleToCoins (2 * n - r) u ⟨k, by omega⟩ <;> simp [ssrwStep]
              exact ⟨k + 1, le_rfl, by omega⟩
      rcases hhit t ht hge with ⟨s, hst, hseq⟩
      have hps := ssrwPos_mod_two (tupleToCoins (2 * n - r) u) (by omega : s ≤ 2 * n - r)
      have hs_par : (s + r) % 2 = 0 := by omega
      set j := (s + r) / 2
      have hjeq : 2 * j = s + r := by omega
      have hj1 : 1 ≤ j := by omega
      have hjn : j ≤ n - 1 := by omega
      have hle_j : (u.take j).sum ≤ s :=
        (sum_take_le_iff_ssrwPos_tupleToCoins hpos hlen (by omega : j ≤ 2 * n - r) (by omega : s ≤ 2 * n - r)).mpr (by omega)
      have := hsurv j hj1 hjn
      omega
    have hW_end : ssrwPos (2 * n - r) (tupleToCoins (2 * n - r) u) = (r : ℤ) := by
      have hprev := hW_lt (2 * n - r - 1) (by omega)
      have hstep := ssrwPos_pred_succ (by omega : 1 ≤ 2 * n - r) le_rfl (tupleToCoins (2 * n - r) u)
      have hle1 : ssrwStep (tupleToCoins (2 * n - r) u ⟨2 * n - r - 1, by omega⟩) ≤ 1 := by
        cases tupleToCoins (2 * n - r) u ⟨2 * n - r - 1, by omega⟩ <;> simp [ssrwStep]
      omega
    exact ⟨hW_lt, hW_end⟩
  · rintro ⟨hW_lt, hW_end⟩
    refine ⟨hr, hrn, ?_, ?_⟩
    · intro j hj1 hjn
      by_cases h2jr : 2 * j < r
      · omega
      · by_contra hle; push Not at hle
        have hs_le : (u.take j).sum ≤ 2 * j - r := by omega
        have hW := (sum_take_le_iff_ssrwPos_tupleToCoins hpos hlen (by omega : j ≤ 2 * n - r) (by omega : 2 * j - r ≤ 2 * n - r)).mp hs_le
        have hlt := hW_lt (2 * j - r) (by omega)
        omega
    · have hle : (u.take n).sum ≤ 2 * n - r :=
        (sum_take_le_iff_ssrwPos_tupleToCoins hpos hlen (by omega : n ≤ 2 * n - r) le_rfl).mpr (by omega)
      have hnot_lt : ¬ ((u.take n).sum ≤ 2 * n - r - 1) := by
        intro hlt'
        have hW := (sum_take_le_iff_ssrwPos_tupleToCoins hpos hlen (by omega : n ≤ 2 * n - r) (by omega)).mp hlt'
        have hlt_prev := hW_lt (2 * n - r - 1) (by omega)
        omega
      omega

/-- **Theorem 2.2 (`syrTupleLaw_levelFirstPassEq`) — Exact Higher-Level Ballot First-Passage Law**:
for ALL `1 ≤ r ≤ n`:
`ℙ(τ_r = n) = (r / (2 * n - r)) * Nat.choose (2 * n - r) n / 2^(2 * n - r)`! -/
theorem syrTupleLaw_levelFirstPassEq {r n : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n) :
    syrTupleLaw n (tupleLevelFirstPassEq r n) =
      ((r : ℝ) / ((2 * n - r : ℕ) : ℝ)) * (Nat.choose (2 * n - r) n : ℝ) /
        (2 : ℝ) ^ (2 * n - r) := by
  rw [← syrTupleLaw_take_eq (show n ≤ 2 * n - r by omega)]
  have hcongr : syrTupleLaw (2 * n - r) (fun u => tupleLevelFirstPassEq r n (u.take n)) =
      syrTupleLaw (2 * n - r) (fun u =>
        (∀ t < 2 * n - r, ssrwPos t (tupleToCoins (2 * n - r) u) < (r : ℤ)) ∧
        ssrwPos (2 * n - r) (tupleToCoins (2 * n - r) u) = (r : ℤ)) := by
    refine syrTupleLaw_congr_pos (2 * n - r) fun u hlen hpos => ?_
    have htake : tupleLevelFirstPassEq r n (u.take n) ↔ tupleLevelFirstPassEq r n u := by
      unfold tupleLevelFirstPassEq tupleLevelSurvives
      simp only [List.take_take, min_eq_left le_rfl]
      refine and_congr_right fun _ => and_congr_right fun _ => and_congr_left fun _ =>
        forall₃_congr fun j _ hj => ?_
      rw [min_eq_left (by omega : j ≤ n)]
    rw [htake, tupleLevelFirstPassEq_iff_ssrw hr hrn hpos hlen.ge]
  rw [hcongr, syrTupleLaw_tupleToCoins_eq_ssrwProb (2 * n - r) (fun w =>
    (∀ t < 2 * n - r, ssrwPos t w < (r : ℤ)) ∧ ssrwPos (2 * n - r) w = (r : ℤ)),
    ssrwProb_firstHit_pos hr hrn]

/-- **Deterministic Skip-Free Running-Maximum Equivalence (`tupleMaxExcursion_ge_iff_exists_firstPass`)**:
for any positive valuation list `u` (`k ≤ u.length`) and `r ≥ 1`:
`max_{0 ≤ j ≤ k} (2 * j - S_j) ≥ r  ↔  ∃ n ∈ Finset.Icc r k, tupleLevelFirstPassEq r n u`! -/
theorem tupleMaxExcursion_ge_iff_exists_firstPass {r k : ℕ} (hr : 1 ≤ r) {u : List ℕ}
    (hpos : ∀ a ∈ u, 1 ≤ a) (hk : k ≤ u.length) :
    (r : ℤ) ≤ tupleMaxExcursion k u ↔ ∃ n ∈ Finset.Icc r k, tupleLevelFirstPassEq r n u := by
  unfold tupleMaxExcursion
  rw [Finset.le_sup'_iff ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ k)⟩]
  constructor
  · rintro ⟨m, hm, hge⟩
    have hmk : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hex : ∃ j, 1 ≤ j ∧ j ≤ k ∧ (r : ℤ) ≤ tupleWalk j u := by
      by_cases hm0 : m = 0
      · subst hm0; simp [tupleWalk] at hge; omega
      · exact ⟨m, by omega, hmk, hge⟩
    set n := Nat.find hex with hn_def
    have hspec : 1 ≤ n ∧ n ≤ k ∧ (r : ℤ) ≤ tupleWalk n u := by
      rw [hn_def]; exact Nat.find_spec hex
    have hmin : ∀ j < n, ¬ (1 ≤ j ∧ j ≤ k ∧ (r : ℤ) ≤ tupleWalk j u) := fun j hj => Nat.find_min hex hj
    have hlen_n : n ≤ (u.take n).sum := list_sum_take_ge_len_wh hpos (le_trans hspec.2.1 hk)
    have hrn : r ≤ n := by unfold tupleWalk at hspec; omega
    have hsurv : tupleLevelSurvives r (n - 1) u := by
      intro j hj1 hjn
      have hnot := hmin j (by omega)
      unfold tupleWalk at hnot
      have : ¬ ((r : ℤ) ≤ 2 * (j : ℤ) - ((u.take j).sum : ℤ)) := fun h => hnot ⟨hj1, by omega, h⟩
      omega
    have hstep_le : (u.take (n - 1)).sum + 1 ≤ (u.take n).sum := by
      have := list_sum_take_strictMono_wh hpos (show n - 1 < n by omega) (le_trans hspec.2.1 hk)
      omega
    have hprev_lt : 2 * (n - 1) < (u.take (n - 1)).sum + r := by
      by_cases hn1 : n = 1
      · rw [hn1]; simp; omega
      · exact hsurv (n - 1) (by omega) le_rfl
    have heq_r : (u.take n).sum + r = 2 * n := by
      unfold tupleWalk at hspec; omega
    exact ⟨n, Finset.mem_Icc.mpr ⟨hrn, hspec.2.1⟩, hr, hrn, hsurv, heq_r⟩
  · rintro ⟨n, hn, _, _, _, hsum⟩
    rcases Finset.mem_Icc.mp hn with ⟨_, hnk⟩
    refine ⟨n, Finset.mem_range.mpr (by omega), ?_⟩
    unfold tupleWalk; omega

/-- **Theorem 2.3 (`syrTupleLaw_maxExcursion_ge`) — Exact Running-Maximum Ballot Sum Identity**:
for ALL `r ≥ 1` and `k : ℕ`:
`syrTupleLaw k (fun u => (r : ℤ) ≤ tupleMaxExcursion k u) = ∑ n ∈ Finset.Icc r k, syrTupleLaw n (tupleLevelFirstPassEq r n)`! -/
theorem syrTupleLaw_maxExcursion_ge {r k : ℕ} (hr : 1 ≤ r) :
    syrTupleLaw k (fun u => (r : ℤ) ≤ tupleMaxExcursion k u) =
      ∑ n ∈ Finset.Icc r k, syrTupleLaw n (tupleLevelFirstPassEq r n) := by
  by_cases hkr : k < r
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    have hfalse : syrTupleLaw k (fun u => (r : ℤ) ≤ tupleMaxExcursion k u) = syrTupleLaw k (fun _ => False) := by
      refine syrTupleLaw_congr_pos k fun u hlen hpos => ?_
      rw [tupleMaxExcursion_ge_iff_exists_firstPass hr hpos hlen.ge]
      simp only [Finset.mem_Icc, iff_false, not_exists, not_and]
      intro x hx1 _; omega
    rw [hfalse]
    unfold syrTupleLaw
    have h0 : ∀ L, syrTupleLawTrunc k (fun _ => False) L = 0 := fun L => by
      unfold syrTupleLawTrunc; split_ifs <;> simp_all
    have hrange : Set.range (syrTupleLawTrunc k (fun _ => False)) = {0} := by
      ext y; simp only [Set.mem_range, Set.mem_singleton_iff, h0]
      exact ⟨fun ⟨_, h⟩ => h.symm, fun h => ⟨0, h.symm⟩⟩
    rw [hrange, csSup_singleton]
  · push Not at hkr
    set T : ℕ := 2 * k - r
    rw [← syrTupleLaw_take_eq (show k ≤ T by dsimp only [T]; omega)]
    have hL : syrTupleLaw T (fun u => (r : ℤ) ≤ tupleMaxExcursion k (u.take k)) =
        syrTupleLaw T (fun u => ∃ n ∈ Finset.Icc r k,
          (∀ t < 2 * n - r, ssrwPos t (tupleToCoins T u) < (r : ℤ)) ∧
          ssrwPos (2 * n - r) (tupleToCoins T u) = (r : ℤ)) := by
      refine syrTupleLaw_congr_pos T fun u hlen hpos => ?_
      have htake_max : tupleMaxExcursion k (u.take k) = tupleMaxExcursion k u := by
        unfold tupleMaxExcursion tupleWalk
        refine Finset.sup'_congr ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ k)⟩ rfl fun j hj => ?_
        have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [List.take_take, min_eq_left hjk]
      rw [htake_max, tupleMaxExcursion_ge_iff_exists_firstPass hr hpos (by dsimp only [T] at hlen; omega)]
      refine exists_congr fun n => and_congr_right fun hn => ?_
      rcases Finset.mem_Icc.mp hn with ⟨hrn, hnk⟩
      rw [tupleLevelFirstPassEq_iff_ssrw hr hrn hpos (by dsimp only [T] at hlen; omega)]
      have hcoins : ∀ i : Fin (2 * n - r), tupleToCoins (2 * n - r) u i = tupleToCoins T u ⟨i.val, by dsimp only [T]; omega⟩ := by
        intro i; unfold tupleToCoins; simp only [decide_eq_decide]
        constructor
        · rintro ⟨j, hj, hsum⟩
          exact ⟨j, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, by have := (Finset.mem_Icc.mp hj).2; dsimp only [T]; omega⟩, hsum⟩
        · rintro ⟨j, hj, hsum⟩
          have hlen_j : j ≤ (u.take j).sum := list_sum_take_ge_len_wh hpos (le_trans (Finset.mem_Icc.mp hj).2 hlen.ge)
          exact ⟨j, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, by omega⟩, hsum⟩
      have hpos_eq : ∀ t ≤ 2 * n - r, ssrwPos t (tupleToCoins (2 * n - r) u) = ssrwPos t (tupleToCoins T u) := by
        intro t ht; induction t with
        | zero => simp [ssrwPos_zero]
        | succ m ih =>
            rw [ssrwPos_succ (by omega : m < 2 * n - r), ssrwPos_succ (by dsimp only [T]; omega),
              ih (by omega), hcoins ⟨m, by omega⟩]
      exact and_congr (forall₂_congr fun t ht => by rw [hpos_eq t ht.le]) (by rw [hpos_eq _ le_rfl])
    rw [hL, syrTupleLaw_tupleToCoins_eq_ssrwProb T (fun w => ∃ n ∈ Finset.Icc r k,
      (∀ t < 2 * n - r, ssrwPos t w < (r : ℤ)) ∧ ssrwPos (2 * n - r) w = (r : ℤ))]
    -- Disjointness over `n ∈ Icc r k` on `Fin T → Bool`:
    have hdisj : ∀ n₁ ∈ Finset.Icc r k, ∀ n₂ ∈ Finset.Icc r k, n₁ ≠ n₂ →
        Disjoint
          ((Finset.univ : Finset (Fin T → Bool)).filter (fun w => (∀ t < 2 * n₁ - r, ssrwPos t w < (r : ℤ)) ∧ ssrwPos (2 * n₁ - r) w = (r : ℤ)))
          ((Finset.univ : Finset (Fin T → Bool)).filter (fun w => (∀ t < 2 * n₂ - r, ssrwPos t w < (r : ℤ)) ∧ ssrwPos (2 * n₂ - r) w = (r : ℤ))) := by
      intro n₁ h1 n₂ h2 hne
      rw [Finset.disjoint_left]; intro w hw1 hw2
      rcases (Finset.mem_filter.mp hw1).2 with ⟨hlt1, heq1⟩
      rcases (Finset.mem_filter.mp hw2).2 with ⟨hlt2, heq2⟩
      have := (Finset.mem_Icc.mp h1).1; have := (Finset.mem_Icc.mp h2).1
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := hlt2 (2 * n₁ - r) (by omega); omega
      · have := hlt1 (2 * n₂ - r) (by omega); omega
    have hcard_sum :
        ((Finset.univ : Finset (Fin T → Bool)).filter (fun w => ∃ n ∈ Finset.Icc r k,
          (∀ t < 2 * n - r, ssrwPos t w < (r : ℤ)) ∧ ssrwPos (2 * n - r) w = (r : ℤ))).card =
        ∑ n ∈ Finset.Icc r k,
          ((Finset.univ : Finset (Fin T → Bool)).filter (fun w =>
            (∀ t < 2 * n - r, ssrwPos t w < (r : ℤ)) ∧ ssrwPos (2 * n - r) w = (r : ℤ))).card := by
      rw [← Finset.card_biUnion hdisj]
      congr 1; ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    rw [ssrwProb_eq_card_div, hcard_sum, Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun n hn => ?_
    rcases Finset.mem_Icc.mp hn with ⟨hrn, hnk⟩
    rw [syrTupleLaw_levelFirstPassEq hr hrn, ← ssrwProb_firstHit_pos hr hrn, ← ssrwProb_eq_card_div]
    have hTeq : T = (2 * n - r) + (2 * k - 2 * n) := by dsimp only [T]; omega
    rw [hTeq]
    have hrew : ssrwProb ((2 * n - r) + (2 * k - 2 * n))
          (fun w => (∀ t < 2 * n - r, ssrwPos t w < (r : ℤ)) ∧ ssrwPos (2 * n - r) w = (r : ℤ)) =
        ssrwProb ((2 * n - r) + (2 * k - 2 * n))
          (fun w => (∀ t < 2 * n - r, ssrwPos t (fun i : Fin (2 * n - r) => w ⟨i.val, by omega⟩) < (r : ℤ)) ∧
            ssrwPos (2 * n - r) (fun i : Fin (2 * n - r) => w ⟨i.val, by omega⟩) = (r : ℤ)) :=
      ssrwProb_congr _ fun w => and_congr
        (forall₂_congr fun t ht => by rw [ssrwPos_prefix_eq w ht.le])
        (by rw [ssrwPos_prefix_eq w le_rfl])
    rw [hrew, ssrwProb_prefix_eq (a := 2 * n - r) (b := 2 * k - 2 * n)
      (Q := fun v => (∀ t < 2 * n - r, ssrwPos t v < (r : ℤ)) ∧ ssrwPos (2 * n - r) v = (r : ℤ))]

end MemorylessLadderHeightAndBallotLaw

/-! ## Part 3: Exact Zero-Error `2`-Adic Cylinder Realization on Odd Collatz Integers -/

section TwoAdicCylinderRealization

/-- Ascending survival event `τ_+^{syr}(n) > N` on concrete integers `n`:
`2 * j ≤ (syracuseVals j n).sum` for all `1 ≤ j ≤ N`. -/
def syrAscSurvives (N n : ℕ) : Prop :=
  tupleAscSurvives N (syracuseVals N n)

/-- Exact ascending first-passage event `τ_+^{syr}(n) = m` on concrete integers `n`. -/
def syrAscFirstPassEq (m n : ℕ) : Prop :=
  tupleAscFirstPassEq m (syracuseVals m n)

/-- Descending survival event `τ_-^{syr}(n) > N` on concrete integers `n`:
`(syracuseVals j n).sum ≤ 2 * j` for all `1 ≤ j ≤ N`. -/
def syrDescSurvives (N n : ℕ) : Prop :=
  tupleDescSurvives N (syracuseVals N n)

/-- Exact descending first-passage event `τ_-^{syr}(n) = m` on concrete integers `n`. -/
def syrDescFirstPassEq (m n : ℕ) : Prop :=
  tupleDescFirstPassEq m (syracuseVals m n)

/-- Exact joint descending first-passage and overshoot event `τ_-^{syr}(n) = m ∧ H_-^{syr}(n) = r`. -/
def syrDescFirstPassAndOvershoot (m r n : ℕ) : Prop :=
  tupleDescFirstPassAndOvershoot m r (syracuseVals m n)

/-- Exact higher-level ascending first-passage event `τ_r^{syr}(n) = m` (`r ≥ 1`). -/
def syrLevelFirstPassEq (r m n : ℕ) : Prop :=
  tupleLevelFirstPassEq r m (syracuseVals m n)

/-- Exact concrete running maximum `M_k^{syr}(n) = max_{0 ≤ j ≤ k} (2 * j - S_j(n))`. -/
def syrMaxExcursion (k n : ℕ) : ℤ :=
  tupleMaxExcursion k (syracuseVals k n)

/-- Exact `ℕ∞`-valued ascending ladder stopping time `τ_+^{syr}(n) = inf {j ≥ 1 : S_j(n) < 2 * j}`
(equal to `⊤` iff `S_j(n) ≥ 2 * j` for all `j ≥ 1`, e.g. at the fixed point `n = 1`). -/
noncomputable def syrAscFirstPass (n : ℕ) : ℕ∞ :=
  if h : ∃ j : ℕ, 1 ≤ j ∧ (syracuseVals j n).sum < 2 * j then (Nat.find h : ℕ∞) else ⊤

/-- Exact `ℕ∞`-valued descending ladder stopping time `τ_-^{syr}(n) = inf {j ≥ 1 : S_j(n) > 2 * j}`
(equal to `⊤` iff `S_j(n) ≤ 2 * j` for all `j ≥ 1`, e.g. at `n = 1`). -/
noncomputable def syrDescFirstPass (n : ℕ) : ℕ∞ :=
  if h : ∃ j : ℕ, 1 ≤ j ∧ 2 * j < (syracuseVals j n).sum then (Nat.find h : ℕ∞) else ⊤

/-- Exact descending ladder height (overshoot) `H_-^{syr}(n) = S_{τ_-}(n) - 2 * τ_-(n)` when `τ_-(n) < ⊤`,
and `0` when `τ_-(n) = ⊤`. -/
noncomputable def syrDescOvershoot (n : ℕ) : ℕ :=
  if h : ∃ j : ℕ, 1 ≤ j ∧ 2 * j < (syracuseVals j n).sum then
    (syracuseVals (Nat.find h) n).sum - 2 * Nat.find h
  else 0

private theorem syrAscSurvives_iff_forall (N n : ℕ) :
    syrAscSurvives N n ↔ ∀ j : ℕ, 1 ≤ j → j ≤ N → 2 * j ≤ (syracuseVals j n).sum := by
  unfold syrAscSurvives tupleAscSurvives
  refine forall₃_congr fun j _ hjN => ?_
  rw [syracuseVals_take hjN]

private theorem syrDescSurvives_iff_forall (N n : ℕ) :
    syrDescSurvives N n ↔ ∀ j : ℕ, 1 ≤ j → j ≤ N → (syracuseVals j n).sum ≤ 2 * j := by
  unfold syrDescSurvives tupleDescSurvives
  refine forall₃_congr fun j _ hjN => ?_
  rw [syracuseVals_take hjN]

private theorem syrAscFirstPassEq_iff_explicit (m n : ℕ) :
    syrAscFirstPassEq m n ↔
      1 ≤ m ∧ (∀ j : ℕ, 1 ≤ j → j ≤ m - 1 → 2 * j ≤ (syracuseVals j n).sum) ∧
        (syracuseVals m n).sum < 2 * m := by
  unfold syrAscFirstPassEq tupleAscFirstPassEq tupleAscSurvives
  rw [syracuseVals_take le_rfl]
  refine and_congr_right fun _ => and_congr_left fun _ => forall₃_congr fun j _ hjm => ?_
  rw [syracuseVals_take (by omega : j ≤ m)]

private theorem syrDescFirstPassEq_iff_explicit (m n : ℕ) :
    syrDescFirstPassEq m n ↔
      1 ≤ m ∧ (∀ j : ℕ, 1 ≤ j → j ≤ m - 1 → (syracuseVals j n).sum ≤ 2 * j) ∧
        2 * m < (syracuseVals m n).sum := by
  unfold syrDescFirstPassEq tupleDescFirstPassEq tupleDescSurvives
  rw [syracuseVals_take le_rfl]
  refine and_congr_right fun _ => and_congr_left fun _ => forall₃_congr fun j _ hjm => ?_
  rw [syracuseVals_take (by omega : j ≤ m)]

private theorem syrDescFirstPassAndOvershoot_iff_explicit (m r n : ℕ) :
    syrDescFirstPassAndOvershoot m r n ↔
      1 ≤ m ∧ 1 ≤ r ∧ (∀ j : ℕ, 1 ≤ j → j ≤ m - 1 → (syracuseVals j n).sum ≤ 2 * j) ∧
        (syracuseVals m n).sum = 2 * m + r := by
  unfold syrDescFirstPassAndOvershoot tupleDescFirstPassAndOvershoot tupleDescSurvives
  rw [syracuseVals_take le_rfl]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_left fun _ =>
    forall₃_congr fun j _ hjm => ?_
  rw [syracuseVals_take (by omega : j ≤ m)]

/-- Exact universal survival equivalence `(N : ℕ∞) < syrAscFirstPass n ↔ syrAscSurvives N n`
for EVERY `n : ℕ` (including the fixed point `n = 1`). -/
theorem lt_syrAscFirstPass_iff (N n : ℕ) :
    (N : ℕ∞) < syrAscFirstPass n ↔ syrAscSurvives N n := by
  rw [syrAscSurvives_iff_forall]
  unfold syrAscFirstPass
  split_ifs with h
  · rw [Nat.cast_lt]
    constructor
    · intro hlt j hj1 hjN
      by_contra hltj; push Not at hltj
      have hle := Nat.find_min' h ⟨hj1, hltj⟩
      omega
    · intro hall
      by_contra hle; push Not at hle
      have hspec := Nat.find_spec h
      have := hall (Nat.find h) hspec.1 hle
      omega
  · constructor
    · intro _ j hj1 _
      by_contra hltj; push Not at hltj
      exact h ⟨j, hj1, hltj⟩
    · intro _; exact WithTop.coe_lt_top N

/-- Exact universal ascending first-passage equivalence
`syrAscFirstPass n = (m : ℕ∞) ↔ syrAscFirstPassEq m n` for EVERY `m ≥ 1` and `n : ℕ`. -/
theorem syrAscFirstPass_eq_iff {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    syrAscFirstPass n = (m : ℕ∞) ↔ syrAscFirstPassEq m n := by
  rw [syrAscFirstPassEq_iff_explicit]
  unfold syrAscFirstPass
  split_ifs with h
  · rw [Nat.cast_inj]
    constructor
    · intro hfind
      have hspec := Nat.find_spec h
      rw [hfind] at hspec
      refine ⟨hm, fun j hj1 hjm => ?_, hspec.2⟩
      by_contra hltj; push Not at hltj
      have hle := Nat.find_min' h ⟨hj1, hltj⟩
      omega
    · rintro ⟨_, hprev, hlt⟩
      have hle : Nat.find h ≤ m := Nat.find_min' h ⟨hm, hlt⟩
      have hge : m ≤ Nat.find h := by
        by_contra hltf; push Not at hltf
        have hspec := Nat.find_spec h
        have := hprev (Nat.find h) hspec.1 (by omega)
        omega
      omega
  · constructor
    · intro htop; exact absurd htop (WithTop.top_ne_coe)
    · rintro ⟨_, _, hlt⟩; exact absurd ⟨m, hm, hlt⟩ h

/-- Exact universal descending survival equivalence
`(N : ℕ∞) < syrDescFirstPass n ↔ syrDescSurvives N n` for EVERY `n : ℕ`. -/
theorem lt_syrDescFirstPass_iff (N n : ℕ) :
    (N : ℕ∞) < syrDescFirstPass n ↔ syrDescSurvives N n := by
  rw [syrDescSurvives_iff_forall]
  unfold syrDescFirstPass
  split_ifs with h
  · rw [Nat.cast_lt]
    constructor
    · intro hlt j hj1 hjN
      by_contra hgtj; push Not at hgtj
      have hle := Nat.find_min' h ⟨hj1, hgtj⟩
      omega
    · intro hall
      by_contra hle; push Not at hle
      have hspec := Nat.find_spec h
      have := hall (Nat.find h) hspec.1 hle
      omega
  · constructor
    · intro _ j hj1 _
      by_contra hgtj; push Not at hgtj
      exact h ⟨j, hj1, hgtj⟩
    · intro _; exact WithTop.coe_lt_top N

/-- Exact universal descending first-passage equivalence
`syrDescFirstPass n = (m : ℕ∞) ↔ syrDescFirstPassEq m n` for EVERY `m ≥ 1` and `n : ℕ`. -/
theorem syrDescFirstPass_eq_iff {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    syrDescFirstPass n = (m : ℕ∞) ↔ syrDescFirstPassEq m n := by
  rw [syrDescFirstPassEq_iff_explicit]
  unfold syrDescFirstPass
  split_ifs with h
  · rw [Nat.cast_inj]
    constructor
    · intro hfind
      have hspec := Nat.find_spec h
      rw [hfind] at hspec
      refine ⟨hm, fun j hj1 hjm => ?_, hspec.2⟩
      by_contra hgtj; push Not at hgtj
      have hle := Nat.find_min' h ⟨hj1, hgtj⟩
      omega
    · rintro ⟨_, hprev, hgt⟩
      have hle : Nat.find h ≤ m := Nat.find_min' h ⟨hm, hgt⟩
      have hge : m ≤ Nat.find h := by
        by_contra hltf; push Not at hltf
        have hspec := Nat.find_spec h
        have := hprev (Nat.find h) hspec.1 (by omega)
        omega
      omega
  · constructor
    · intro htop; exact absurd htop (WithTop.top_ne_coe)
    · rintro ⟨_, _, hgt⟩; exact absurd ⟨m, hm, hgt⟩ h

/-- Exact universal joint descending first-passage & overshoot equivalence
`syrDescFirstPass n = m ∧ syrDescOvershoot n = r ↔ syrDescFirstPassAndOvershoot m r n`. -/
theorem syrDescFirstPass_and_overshoot_iff {m r : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r) (n : ℕ) :
    (syrDescFirstPass n = (m : ℕ∞) ∧ syrDescOvershoot n = r) ↔
      syrDescFirstPassAndOvershoot m r n := by
  rw [syrDescFirstPass_eq_iff hm, syrDescFirstPassEq_iff_explicit,
    syrDescFirstPassAndOvershoot_iff_explicit]
  constructor
  · rintro ⟨⟨_, hprev, hgt⟩, hov⟩
    have hhex : ∃ j : ℕ, 1 ≤ j ∧ 2 * j < (syracuseVals j n).sum := ⟨m, hm, hgt⟩
    have hfind : Nat.find hhex = m := by
      have hle : Nat.find hhex ≤ m := Nat.find_min' hhex ⟨hm, hgt⟩
      have hge : m ≤ Nat.find hhex := by
        by_contra hltf; push Not at hltf
        have hspec := Nat.find_spec hhex
        have := hprev (Nat.find hhex) hspec.1 (by omega)
        omega
      omega
    unfold syrDescOvershoot at hov
    simp only [hhex, ↓reduceDIte, hfind] at hov
    exact ⟨hm, hr, hprev, by omega⟩
  · rintro ⟨_, _, hprev, hsum⟩
    have hgt : 2 * m < (syracuseVals m n).sum := by omega
    have hhex : ∃ j : ℕ, 1 ≤ j ∧ 2 * j < (syracuseVals j n).sum := ⟨m, hm, hgt⟩
    have hfind : Nat.find hhex = m := by
      have hle : Nat.find hhex ≤ m := Nat.find_min' hhex ⟨hm, hgt⟩
      have hge : m ≤ Nat.find hhex := by
        by_contra hltf; push Not at hltf
        have hspec := Nat.find_spec hhex
        have := hprev (Nat.find hhex) hspec.1 (by omega)
        omega
      omega
    refine ⟨⟨hm, hprev, hgt⟩, ?_⟩
    unfold syrDescOvershoot
    simp only [hhex, ↓reduceDIte, hfind]
    omega

private theorem syracuseVals_sum_one (k : ℕ) : (syracuseVals k 1).sum = 2 * k := by
  induction k with
  | zero => simp [syracuseVals]
  | succ k ih =>
      rw [syracuseVals_sum_succ, ih]
      have hiter : syracuseIter k 1 = 1 := by
        have hstep1 : syracuseStep 1 = 1 := by decide
        clear ih
        induction k with
        | zero => rfl
        | succ m ihm => rw [syracuseIter_succ, hstep1, ihm]
      rw [hiter]
      have hval1 : syracuseVal 1 = 2 := by decide
      omega

/-- Exact fixed-point witness showing why `ℕ∞` is necessary: at `n = 1`, `S_j(1) = 2 * j` for all `j`,
so BOTH `syrAscFirstPass 1 = ⊤` and `syrDescFirstPass 1 = ⊤`! -/
theorem syrAscFirstPass_and_descFirstPass_one :
    syrAscFirstPass 1 = ⊤ ∧ syrDescFirstPass 1 = ⊤ := by
  constructor
  · unfold syrAscFirstPass
    split_ifs with h
    · rcases h with ⟨j, _, hlt⟩; rw [syracuseVals_sum_one] at hlt; omega
    · rfl
  · unfold syrDescFirstPass
    split_ifs with h
    · rcases h with ⟨j, _, hgt⟩; rw [syracuseVals_sum_one] at hgt; omega
    · rfl

/-- **Fundamental `2`-Adic Parity–Coin Identity (`oddCompParityTail_eq_tupleToCoins`)**:
For EVERY odd `n : ℕ` and EVERY `N : ℕ`, the Terras post-initial parity vector
`oddCompParityTail N n : Fin N → Bool` equals `tupleToCoins N (syracuseVals N n)` IDENTICALLY! -/
theorem oddCompParityTail_eq_tupleToCoins {N n : ℕ} (hodd : Odd n) :
    oddCompParityTail N n = tupleToCoins N (syracuseVals N n) := by
  funext i
  unfold oddCompParityTail tupleToCoins
  simp only [decide_eq_decide]
  have hi1 : 1 ≤ i.val + 1 := by omega
  rw [← Nat.odd_iff, ← syrHitsHeight_iff_odd_compIter hodd hi1]
  unfold syrHitsHeight
  constructor
  · rintro ⟨k, hk1, hSk⟩
    have hpos : ∀ a ∈ syracuseVals k n, 1 ≤ a := syracuseVals_pos_of_odd hodd
    have hlen : (syracuseVals k n).length = k := syracuseVals_length k n
    have hk_le_sum : k ≤ (syracuseVals k n).sum := by
      have h1 := list_sum_take_ge_len_wh hpos (le_of_eq hlen.symm)
      rwa [syracuseVals_take le_rfl] at h1
    rw [syracuseVals_sum_eq_expSum] at hk_le_sum
    have hkN : k ≤ N := by have := i.isLt; omega
    refine ⟨k, Finset.mem_Icc.mpr ⟨hk1, hkN⟩, ?_⟩
    rw [syracuseVals_take hkN, syracuseVals_sum_eq_expSum, hSk]
  · rintro ⟨k, hk, hsum⟩
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hkN⟩
    rw [syracuseVals_take hkN, syracuseVals_sum_eq_expSum] at hsum
    exact ⟨k, hk1, hsum⟩

/-- Exact reduction of `oddResProb k` on any function of `oddCompParityTail k` to `ssrwProb k`. -/
theorem oddResProb_oddCompParityTail_eq_ssrwProb (k : ℕ) (Q : (Fin k → Bool) → Prop) :
    oddResProb k (fun n => Q (oddCompParityTail k n)) = ssrwProb k Q := by
  classical
  rw [oddResProb_eq_bool_card k Q, ssrwProb_eq_card_div Q]

private theorem oddResProb_congr_odd (k : ℕ) {P Q : ℕ → Prop}
    (h : ∀ n : ℕ, Odd n → (P n ↔ Q n)) :
    oddResProb k P = oddResProb k Q := by
  unfold oddResProb
  congr 2
  exact congrArg Finset.card (Finset.filter_congr fun m _ => h (2 * m + 1) ⟨m, rfl⟩)

/-- Exact `oddCompParityTail` characterization of ascending survival on odd integers `n`:
`(N : ℕ∞) < syrAscFirstPass n ↔ ∀ t ≤ 2 * N, ssrwPos t (oddCompParityTail (2 * N) n) ≤ 0`. -/
theorem syrAscFirstPass_gt_iff_oddComp {N n : ℕ} (hodd : Odd n) :
    (N : ℕ∞) < syrAscFirstPass n ↔
      ∀ t ≤ 2 * N, ssrwPos t (oddCompParityTail (2 * N) n) ≤ 0 := by
  rw [lt_syrAscFirstPass_iff, oddCompParityTail_eq_tupleToCoins hodd]
  have htake : syrAscSurvives N n ↔ tupleAscSurvives N (syracuseVals (2 * N) n) := by
    rw [syrAscSurvives_iff_forall]
    unfold tupleAscSurvives
    refine forall₃_congr fun j _ hjN => ?_
    rw [syracuseVals_take (by omega : j ≤ 2 * N)]
  rw [htake]
  exact tupleAscSurvives_iff_ssrw (syracuseVals_pos_of_odd hodd)
    (by rw [syracuseVals_length])

/-- Exact `oddCompParityTail` characterization of ascending first passage on `OddRes(2 * m)` (`m ≥ 1`):
`syrAscFirstPass n = m ↔ (∀ t < 2 * m - 1, ssrwPos t w < 1) ∧ ssrwPos (2 * m - 1) w = 1`
where `w = oddCompParityTail (2 * m - 1) n`! -/
theorem syrAscFirstPass_eq_iff_oddComp {m n : ℕ} (hm : 1 ≤ m) (hodd : Odd n) :
    syrAscFirstPass n = (m : ℕ∞) ↔
      (∀ t < 2 * m - 1, ssrwPos t (oddCompParityTail (2 * m - 1) n) < 1) ∧
      ssrwPos (2 * m - 1) (oddCompParityTail (2 * m - 1) n) = 1 := by
  rw [syrAscFirstPass_eq_iff hm, syrAscFirstPassEq_iff_explicit,
    oddCompParityTail_eq_tupleToCoins hodd]
  have hlvl : (1 ≤ m ∧ (∀ j : ℕ, 1 ≤ j → j ≤ m - 1 → 2 * j ≤ (syracuseVals j n).sum) ∧
        (syracuseVals m n).sum < 2 * m) ↔
      tupleLevelFirstPassEq 1 m (syracuseVals (2 * m - 1) n) := by
    unfold tupleLevelFirstPassEq tupleLevelSurvives
    constructor
    · rintro ⟨_, hprev, hlt⟩
      refine ⟨le_rfl, hm, fun j hj1 hjm => ?_, ?_⟩
      · rw [syracuseVals_take (by omega : j ≤ 2 * m - 1)]
        have := hprev j hj1 hjm; omega
      · rw [syracuseVals_take (by omega : m ≤ 2 * m - 1)]
        have hstep : (syracuseVals (m - 1) n).sum + 1 ≤ (syracuseVals m n).sum := by
          have := list_sum_take_strictMono_wh (syracuseVals_pos_of_odd (k := m) hodd)
            (show m - 1 < m by omega) (by rw [syracuseVals_length])
          rw [syracuseVals_take (by omega : m - 1 ≤ m), syracuseVals_take le_rfl] at this
          omega
        by_cases hm1 : m = 1
        · subst hm1
          have hpos1 : 1 ≤ (syracuseVals 1 n).sum := by
            have := list_sum_take_ge_len_wh (syracuseVals_pos_of_odd (k := 1) hodd)
              (by rw [syracuseVals_length])
            rwa [syracuseVals_take le_rfl] at this
          omega
        · have := hprev (m - 1) (by omega) le_rfl; omega
    · rintro ⟨_, _, hsurv, heq⟩
      refine ⟨hm, fun j hj1 hjm => ?_, ?_⟩
      · have := hsurv j hj1 hjm
        rw [syracuseVals_take (by omega : j ≤ 2 * m - 1)] at this
        omega
      · rw [syracuseVals_take (by omega : m ≤ 2 * m - 1)] at heq
        omega
  rw [hlvl]
  exact tupleLevelFirstPassEq_iff_ssrw le_rfl hm (syracuseVals_pos_of_odd hodd)
    (by rw [syracuseVals_length])

/-- Exact `oddCompParityTail` characterization of descending survival on odd integers `n`:
`(N : ℕ∞) < syrDescFirstPass n ↔ ∀ t ≤ 2 * N, -1 ≤ ssrwPos t (oddCompParityTail (2 * N) n)`. -/
theorem syrDescFirstPass_gt_iff_oddComp {N n : ℕ} (hodd : Odd n) :
    (N : ℕ∞) < syrDescFirstPass n ↔
      ∀ t ≤ 2 * N, (-1 : ℤ) ≤ ssrwPos t (oddCompParityTail (2 * N) n) := by
  rw [lt_syrDescFirstPass_iff, oddCompParityTail_eq_tupleToCoins hodd]
  have htake : syrDescSurvives N n ↔ tupleDescSurvives N (syracuseVals (2 * N) n) := by
    rw [syrDescSurvives_iff_forall]
    unfold tupleDescSurvives
    refine forall₃_congr fun j _ hjN => ?_
    rw [syracuseVals_take (by omega : j ≤ 2 * N)]
  rw [htake]
  exact tupleDescSurvives_iff_ssrw (syracuseVals_pos_of_odd hodd)
    (by rw [syracuseVals_length])

/-- Exact `oddCompParityTail` characterization of descending first passage on `OddRes(2 * m + 1)`. -/
theorem syrDescFirstPass_eq_iff_oddComp {m n : ℕ} (hm : 1 ≤ m) (hodd : Odd n) :
    syrDescFirstPass n = (m : ℕ∞) ↔
      (∀ t ≤ 2 * (m - 1), (-1 : ℤ) ≤ ssrwPos t (oddCompParityTail (2 * m) n)) ∧
      ¬ (∀ t ≤ 2 * m, (-1 : ℤ) ≤ ssrwPos t (oddCompParityTail (2 * m) n)) := by
  rw [syrDescFirstPass_eq_iff hm, oddCompParityTail_eq_tupleToCoins hodd]
  have htake : syrDescFirstPassEq m n ↔ tupleDescFirstPassEq m (syracuseVals (2 * m) n) := by
    rw [syrDescFirstPassEq_iff_explicit]
    unfold tupleDescFirstPassEq tupleDescSurvives
    rw [syracuseVals_take (by omega : m ≤ 2 * m)]
    refine and_congr_right fun _ => and_congr_left fun _ => forall₃_congr fun j _ hjm => ?_
    rw [syracuseVals_take (by omega : j ≤ 2 * m)]
  rw [htake]
  exact tupleDescFirstPassEq_iff_ssrw hm (syracuseVals_pos_of_odd hodd)
    (by rw [syracuseVals_length])

/-- Exact `oddCompParityTail` characterization of joint `(τ_-, H_-)` on `OddRes(2 * m + r + 1)`. -/
theorem syrDescFirstPass_and_overshoot_iff_oddComp {m r n : ℕ}
    (hm : 1 ≤ m) (hr : 1 ≤ r) (hodd : Odd n) :
    (syrDescFirstPass n = (m : ℕ∞) ∧ syrDescOvershoot n = r) ↔
      (∀ t ≤ 2 * (m - 1), (-1 : ℤ) ≤ ssrwPos t (oddCompParityTail (2 * m + r) n)) ∧
      ssrwPos (2 * (m - 1)) (oddCompParityTail (2 * m + r) n) = 0 ∧
      (∀ i : Fin (2 * m + r), 2 * (m - 1) ≤ i.val → i.val < 2 * m + r - 1 →
        oddCompParityTail (2 * m + r) n i = false) ∧
      oddCompParityTail (2 * m + r) n ⟨2 * m + r - 1, by omega⟩ = true := by
  rw [syrDescFirstPass_and_overshoot_iff hm hr, oddCompParityTail_eq_tupleToCoins hodd]
  have htake : syrDescFirstPassAndOvershoot m r n ↔
      tupleDescFirstPassAndOvershoot m r (syracuseVals (2 * m + r) n) := by
    rw [syrDescFirstPassAndOvershoot_iff_explicit]
    unfold tupleDescFirstPassAndOvershoot tupleDescSurvives
    rw [syracuseVals_take (by omega : m ≤ 2 * m + r)]
    refine and_congr_right fun _ => and_congr_right fun _ => and_congr_left fun _ =>
      forall₃_congr fun j _ hjm => ?_
    rw [syracuseVals_take (by omega : j ≤ 2 * m + r)]
  rw [htake]
  exact tupleDescFirstPassAndOvershoot_iff_ssrw hm hr (syracuseVals_pos_of_odd hodd)
    (by rw [syracuseVals_length])

/-- Exact `oddCompParityTail` characterization of higher-level first passage `τ_r^{syr}(n) = m`
on `OddRes(2 * m - r + 1)`. -/
theorem syrLevelFirstPassEq_iff_oddComp {r m n : ℕ} (hr : 1 ≤ r) (hrm : r ≤ m) (hodd : Odd n) :
    syrLevelFirstPassEq r m n ↔
      (∀ t < 2 * m - r, ssrwPos t (oddCompParityTail (2 * m - r) n) < (r : ℤ)) ∧
      ssrwPos (2 * m - r) (oddCompParityTail (2 * m - r) n) = (r : ℤ) := by
  rw [oddCompParityTail_eq_tupleToCoins hodd]
  have htake : syrLevelFirstPassEq r m n ↔ tupleLevelFirstPassEq r m (syracuseVals (2 * m - r) n) := by
    unfold syrLevelFirstPassEq tupleLevelFirstPassEq tupleLevelSurvives
    rw [syracuseVals_take le_rfl, syracuseVals_take (by omega : m ≤ 2 * m - r)]
    refine and_congr_right fun _ => and_congr_right fun _ => and_congr_left fun _ =>
      forall₃_congr fun j _ hjm => ?_
    rw [syracuseVals_take (by omega : j ≤ m), syracuseVals_take (by omega : j ≤ 2 * m - r)]
  rw [htake]
  exact tupleLevelFirstPassEq_iff_ssrw hr hrm (syracuseVals_pos_of_odd hodd)
    (by rw [syracuseVals_length])

/-- **Theorem 3.1 (`oddResProb_syrAscFirstPass_gt`) — Exact Zero-Error Ascending Survival Cylinder Law**:
On `OddRes(2 * N + 1)` (`2^(2 * N)` odd residues mod `2^(2 * N + 1)`),
`oddResProb (2 * N) (fun n => (N : ℕ∞) < syrAscFirstPass n) = centralBinomProb N = C(2N, N) / 2^(2N)`
IDENTICALLY! -/
theorem oddResProb_syrAscFirstPass_gt (N : ℕ) :
    oddResProb (2 * N) (fun n => (N : ℕ∞) < syrAscFirstPass n) = centralBinomProb N := by
  rw [oddResProb_congr_odd (2 * N) (fun n hodd => syrAscFirstPass_gt_iff_oddComp hodd),
    oddResProb_oddCompParityTail_eq_ssrwProb (2 * N) (fun w => ∀ t ≤ 2 * N, ssrwPos t w ≤ 0),
    ssrwProb_stay_nonpos_even N]

/-- **Theorem 3.2 (`oddResProb_syrAscFirstPass_eq`) — Exact Zero-Error Ascending Catalan Cylinder Law**:
On `OddRes(2 * m)` (`2^(2 * m - 1)` odd residues mod `2^(2 * m)`), for ALL `m ≥ 1`:
`oddResProb (2 * m - 1) (fun n => syrAscFirstPass n = (m : ℕ∞)) = catalanNum (m - 1) / 2^(2 * m - 1)`
IDENTICALLY! -/
theorem oddResProb_syrAscFirstPass_eq {m : ℕ} (hm : 1 ≤ m) :
    oddResProb (2 * m - 1) (fun n => syrAscFirstPass n = (m : ℕ∞)) =
      (catalanNum (m - 1) : ℝ) / (2 : ℝ) ^ (2 * m - 1) := by
  have hfp := ssrwProb_firstHit_pos (r := 1) (m := m) le_rfl hm
  simp only [Nat.cast_one] at hfp
  rw [oddResProb_congr_odd (2 * m - 1) (fun n hodd => syrAscFirstPass_eq_iff_oddComp hm hodd),
    oddResProb_oddCompParityTail_eq_ssrwProb (2 * m - 1)
      (fun w => (∀ t < 2 * m - 1, ssrwPos t w < 1) ∧ ssrwPos (2 * m - 1) w = 1), hfp]
  have hch_cat : (Nat.choose (2 * m - 1) m : ℝ) = ((2 * m - 1 : ℕ) : ℝ) * (catalanNum (m - 1) : ℝ) := by
    have hnat : Nat.choose (2 * m - 1) m = (2 * m - 1) * catalanNum (m - 1) := by
      have h1 : m * Nat.choose (2 * m - 1) m = (2 * m - 1) * Nat.choose (2 * (m - 1)) (m - 1) := by
        have h := Nat.add_one_mul_choose_eq (2 * (m - 1)) (m - 1)
        rw [show 2 * (m - 1) + 1 = 2 * m - 1 by omega, show m - 1 + 1 = m by omega] at h
        linarith only [h]
      have h2 := catalanNum_mul_succ (m - 1)
      rw [show m - 1 + 1 = m by omega] at h2
      have h3 : m * Nat.choose (2 * m - 1) m = m * ((2 * m - 1) * catalanNum (m - 1)) := by
        calc m * Nat.choose (2 * m - 1) m
            = (2 * m - 1) * Nat.choose (2 * (m - 1)) (m - 1) := h1
          _ = (2 * m - 1) * (m * catalanNum (m - 1)) := by rw [← h2]
          _ = m * ((2 * m - 1) * catalanNum (m - 1)) := by ring
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < m) h3
    exact_mod_cast hnat
  have hden_ne : ((2 * m - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show 2 * m - 1 ≠ 0 by omega)
  rw [hch_cat]
  field_simp [hden_ne]

/-- **Theorem 3.3 (`oddResProb_syrDescFirstPass_gt`) — Exact Zero-Error Descending Survival Cylinder Law**:
On `OddRes(2 * N + 1)` (`2^(2 * N)` odd residues mod `2^(2 * N + 1)`), for ALL `N : ℕ`:
`oddResProb (2 * N) (fun n => (N : ℕ∞) < syrDescFirstPass n) = 2 * centralBinomProb (N + 1)`
(`= (2 * N + 1) * C(2 * N, N) / ((N + 1) * 2^(2 * N))`) IDENTICALLY! -/
theorem oddResProb_syrDescFirstPass_gt (N : ℕ) :
    oddResProb (2 * N) (fun n => (N : ℕ∞) < syrDescFirstPass n) =
      2 * centralBinomProb (N + 1) := by
  rw [oddResProb_congr_odd (2 * N) (fun n hodd => syrDescFirstPass_gt_iff_oddComp hodd),
    oddResProb_oddCompParityTail_eq_ssrwProb (2 * N) (fun w => ∀ t ≤ 2 * N, (-1 : ℤ) ≤ ssrwPos t w),
    ssrwProb_stay_ge_neg_one_even N]

/-- **Theorem 3.4 (`oddResProb_syrDescFirstPass_eq`) — Exact Zero-Error Descending Catalan Cylinder Law**:
On `OddRes(2 * m + 1)` (`2^(2 * m)` odd residues mod `2^(2 * m + 1)`), for ALL `m ≥ 1`:
`oddResProb (2 * m) (fun n => syrDescFirstPass n = (m : ℕ∞)) = catalanNum m / 2^(2 * m)`
IDENTICALLY! -/
theorem oddResProb_syrDescFirstPass_eq {m : ℕ} (hm : 1 ≤ m) :
    oddResProb (2 * m) (fun n => syrDescFirstPass n = (m : ℕ∞)) =
      (catalanNum m : ℝ) / (2 : ℝ) ^ (2 * m) := by
  rw [oddResProb_congr_odd (2 * m) (fun n hodd => syrDescFirstPass_eq_iff_oddComp hm hodd),
    oddResProb_oddCompParityTail_eq_ssrwProb (2 * m)
      (fun w => (∀ t ≤ 2 * (m - 1), (-1 : ℤ) ≤ ssrwPos t w) ∧ ¬ (∀ t ≤ 2 * m, (-1 : ℤ) ≤ ssrwPos t w)),
    ← syrTupleLaw_tupleToCoins_eq_ssrwProb (2 * m)
      (fun w => (∀ t ≤ 2 * (m - 1), (-1 : ℤ) ≤ ssrwPos t w) ∧ ¬ (∀ t ≤ 2 * m, (-1 : ℤ) ≤ ssrwPos t w))]
  rw [← syrTupleLaw_descFirstPassEq hm, ← syrTupleLaw_take_eq (show m ≤ 2 * m by omega)]
  refine syrTupleLaw_congr_pos (2 * m) fun u hlen hpos => ?_
  have htake : tupleDescFirstPassEq m (u.take m) ↔ tupleDescFirstPassEq m u := by
    unfold tupleDescFirstPassEq tupleDescSurvives
    simp only [List.take_take, min_eq_left le_rfl]
    refine and_congr_right fun _ => and_congr_left fun _ => forall₃_congr fun j _ hjm => ?_
    rw [min_eq_left (by omega : j ≤ m)]
  rw [htake, tupleDescFirstPassEq_iff_ssrw hm hpos hlen.ge]

/-- **Theorem 3.5 (`oddResProb_syrDescFirstPass_and_overshoot`) — Exact Zero-Error Memoryless
Overshoot Cylinder Law**:
On `OddRes(2 * m + r + 1)` (`2^(2 * m + r)` odd residues mod `2^(2 * m + r + 1)`), for ALL `m ≥ 1, r ≥ 1`:
`oddResProb (2 * m + r) (fun n => syrDescFirstPass n = m ∧ syrDescOvershoot n = r) = (catalanNum m / 2^(2 * m)) * 2^(-r)`
IDENTICALLY! -/
theorem oddResProb_syrDescFirstPass_and_overshoot {m r : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r) :
    oddResProb (2 * m + r) (fun n => syrDescFirstPass n = (m : ℕ∞) ∧ syrDescOvershoot n = r) =
      ((catalanNum m : ℝ) / (2 : ℝ) ^ (2 * m)) * (2 : ℝ) ^ (-(r : ℤ)) := by
  rw [oddResProb_congr_odd (2 * m + r) (fun n hodd => syrDescFirstPass_and_overshoot_iff_oddComp hm hr hodd),
    oddResProb_oddCompParityTail_eq_ssrwProb (2 * m + r)
      (fun w => (∀ t ≤ 2 * (m - 1), (-1 : ℤ) ≤ ssrwPos t w) ∧ ssrwPos (2 * (m - 1)) w = 0 ∧
        (∀ i : Fin (2 * m + r), 2 * (m - 1) ≤ i.val → i.val < 2 * m + r - 1 → w i = false) ∧
        w ⟨2 * m + r - 1, by omega⟩ = true),
    ← syrTupleLaw_tupleToCoins_eq_ssrwProb (2 * m + r)
      (fun w => (∀ t ≤ 2 * (m - 1), (-1 : ℤ) ≤ ssrwPos t w) ∧ ssrwPos (2 * (m - 1)) w = 0 ∧
        (∀ i : Fin (2 * m + r), 2 * (m - 1) ≤ i.val → i.val < 2 * m + r - 1 → w i = false) ∧
        w ⟨2 * m + r - 1, by omega⟩ = true)]
  rw [← syrTupleLaw_descFirstPassEq hm, ← syrTupleLaw_descFirstPassAndOvershoot hm hr,
    ← syrTupleLaw_take_eq (show m ≤ 2 * m + r by omega)]
  refine syrTupleLaw_congr_pos (2 * m + r) fun u hlen hpos => ?_
  have htake : tupleDescFirstPassAndOvershoot m r (u.take m) ↔ tupleDescFirstPassAndOvershoot m r u := by
    unfold tupleDescFirstPassAndOvershoot tupleDescSurvives
    simp only [List.take_take, min_eq_left le_rfl]
    refine and_congr_right fun _ => and_congr_right fun _ => and_congr_left fun _ =>
      forall₃_congr fun j _ hjm => ?_
    rw [min_eq_left (by omega : j ≤ m)]
  rw [htake, tupleDescFirstPassAndOvershoot_iff_ssrw hm hr hpos hlen.ge]

/-- **Theorem 3.6 (`oddResProb_syrLevelFirstPass_eq`) — Exact Zero-Error Higher-Level Ballot Cylinder Law**:
On `OddRes(2 * m - r + 1)`, for ALL `1 ≤ r ≤ m`:
`oddResProb (2 * m - r) (syrLevelFirstPassEq r m) = (r / (2 * m - r)) * C(2 * m - r, m) / 2^(2 * m - r)`
IDENTICALLY! -/
theorem oddResProb_syrLevelFirstPass_eq {r m : ℕ} (hr : 1 ≤ r) (hrm : r ≤ m) :
    oddResProb (2 * m - r) (syrLevelFirstPassEq r m) =
      ((r : ℝ) / ((2 * m - r : ℕ) : ℝ)) * (Nat.choose (2 * m - r) m : ℝ) / (2 : ℝ) ^ (2 * m - r) := by
  rw [oddResProb_congr_odd (2 * m - r) (fun n hodd => syrLevelFirstPassEq_iff_oddComp hr hrm hodd),
    oddResProb_oddCompParityTail_eq_ssrwProb (2 * m - r)
      (fun w => (∀ t < 2 * m - r, ssrwPos t w < (r : ℤ)) ∧ ssrwPos (2 * m - r) w = (r : ℤ)),
    ssrwProb_firstHit_pos hr hrm]

/-- **Theorem 3.7 (`oddResProb_spitzer_asymmetry_exact`) — Exact Zero-Error `2×` Spitzer Asymmetry
on Odd Collatz Cylinders `OddRes(2 * N + 1)`**:
for EVERY `N : ℕ`:
`oddResProb (2 * N) (fun n => (N : ℕ∞) < syrDescFirstPass n) / oddResProb (2 * N) (fun n => (N : ℕ∞) < syrAscFirstPass n) = (2 * N + 1) / (N + 1) = 2 - 1 / (N + 1)`! -/
theorem oddResProb_spitzer_asymmetry_exact (N : ℕ) :
    oddResProb (2 * N) (fun n => (N : ℕ∞) < syrDescFirstPass n) /
      oddResProb (2 * N) (fun n => (N : ℕ∞) < syrAscFirstPass n) =
      (2 * (N : ℝ) + 1) / ((N : ℝ) + 1) := by
  rw [oddResProb_syrDescFirstPass_gt N, oddResProb_syrAscFirstPass_gt N,
    ← syrTupleLaw_descSurvives_eq_two_central N, ← syrTupleLaw_ascSurvives N]
  simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using (spitzer_asymmetry_exact.2.2.2.2.1 N).1

end TwoAdicCylinderRealization

/-! ## Part 4: Unconditional `oddIcc X` Transport, Sharp Full-Terras & `4.82×`-Past-Terras Spitzer Asymmetry -/

section OddIccTransportAndSpitzerAsymmetry

private theorem log_four_thirds_pos_wh : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
private theorem log_two_pos_wh : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)

/-- Exact periodicity of `oddCompParityTail k n` modulo `2 ^ (k + 1)` via committed `compParityVec_mod`. -/
theorem oddCompParityTail_mod_two_pow (k n : ℕ) :
    oddCompParityTail k (n % 2 ^ (k + 1)) = oddCompParityTail k n := by
  have hvec := compParityVec_mod (k + 1) n
  funext i
  have hi := congrFun hvec i.succ
  simpa [compParityVec, oddCompParityTail] using hi

/-- **Uniform Odd-Interval Periodic-Cylinder Quantitative Bound (`probOddIcc_sub_oddResProb_le`)**:
For EVERY `X ≥ 1`, EVERY `k : ℕ`, and EVERY predicate `P : ℕ → Prop` determined on odd integers
by `oddCompParityTail k n`,
`|probOddIcc X P - oddResProb k P| ≤ 2^(k + 2) / X`! -/
theorem probOddIcc_sub_oddResProb_le {X k : ℕ} (hX : 1 ≤ X) {P : ℕ → Prop}
    {Q : (Fin k → Bool) → Prop} (hPQ : ∀ n : ℕ, Odd n → (P n ↔ Q (oddCompParityTail k n))) :
    |probOddIcc X P - oddResProb k P| ≤ (2 : ℝ) ^ (k + 2) / (X : ℝ) := by
  classical
  set S_Q : Finset ℕ := (Finset.range (2 ^ k)).filter (fun m => P (2 * m + 1))
  have hoddRes_eq : oddResProb k P = (S_Q.card : ℝ) / (2 : ℝ) ^ k := by
    unfold oddResProb; dsimp only [S_Q]
  have hflt : (oddIcc X).filter P =
      S_Q.biUnion (fun m => (Finset.Ioc 0 X).filter (fun n => n % 2 ^ (k + 1) = 2 * m + 1)) := by
    ext n
    simp only [oddIcc, Finset.mem_filter, Finset.mem_Icc, Finset.mem_biUnion, Finset.mem_Ioc,
      S_Q, Finset.mem_range]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, hodd⟩, hPn⟩
      have hmod_lt : n % 2 ^ (k + 1) < 2 ^ (k + 1) := Nat.mod_lt n (Nat.two_pow_pos (k + 1))
      have hmod_odd : n % 2 ^ (k + 1) % 2 = 1 := by
        have h2dvd : 2 ∣ 2 ^ (k + 1) := by rw [pow_succ']; exact dvd_mul_right 2 (2 ^ k)
        rw [Nat.mod_mod_of_dvd n h2dvd]
        exact Nat.odd_iff.mp hodd
      set m : ℕ := (n % 2 ^ (k + 1)) / 2
      have h2m1 : 2 * m + 1 = n % 2 ^ (k + 1) := by dsimp only [m]; omega
      have hm_lt : m < 2 ^ k := by rw [pow_succ'] at hmod_lt; omega
      have hPm : P (2 * m + 1) := by
        rw [hPQ (2 * m + 1) ⟨m, rfl⟩, h2m1, oddCompParityTail_mod_two_pow]
        exact (hPQ n hodd).mp hPn
      exact ⟨m, ⟨hm_lt, hPm⟩, ⟨by omega, h2⟩, h2m1.symm⟩
    · rintro ⟨m, ⟨hm_lt, hPm⟩, ⟨h1, h2⟩, hmod⟩
      have h2dvd : 2 ∣ 2 ^ (k + 1) := by rw [pow_succ']; exact dvd_mul_right 2 (2 ^ k)
      have hodd : Odd n := by
        rw [Nat.odd_iff, ← Nat.mod_mod_of_dvd n h2dvd, hmod]; omega
      have hPn : P n := by
        rw [hPQ n hodd, ← oddCompParityTail_mod_two_pow, hmod]
        exact (hPQ (2 * m + 1) ⟨m, rfl⟩).mp hPm
      exact ⟨⟨⟨by omega, h2⟩, hodd⟩, hPn⟩
  have hdisj : (S_Q : Set ℕ).PairwiseDisjoint
      (fun m => (Finset.Ioc 0 X).filter (fun n => n % 2 ^ (k + 1) = 2 * m + 1)) := by
    intro m₁ _ m₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro n h1 h2
    have hm1 := (Finset.mem_filter.mp h1).2
    have hm2 := (Finset.mem_filter.mp h2).2
    omega
  set C : ℝ := (((oddIcc X).filter P).card : ℝ)
  set D : ℝ := ((oddIcc X).card : ℝ)
  set E₀ : ℝ := (X : ℝ) / 2
  set p : ℝ := oddResProb k P
  have hp0 : 0 ≤ p := by rw [hoddRes_eq]; positivity
  have hp1 : p ≤ 1 := by
    rw [hoddRes_eq, div_le_one (by positivity)]
    have hle : S_Q.card ≤ 2 ^ k := by
      simpa using Finset.card_filter_le (Finset.range (2 ^ k)) (fun m => P (2 * m + 1))
    exact_mod_cast hle
  have hC_sum : C = ∑ m ∈ S_Q, (((Finset.Ioc 0 X).filter (fun n => n % 2 ^ (k + 1) = 2 * m + 1)).card : ℝ) := by
    dsimp only [C]; rw [hflt, Finset.card_biUnion hdisj, Nat.cast_sum]
  have hC_approx : |C - p * E₀| ≤ (S_Q.card : ℝ) := by
    have hpE : p * E₀ = ∑ _m ∈ S_Q, (X : ℝ) / ((2 ^ (k + 1) : ℕ) : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, hoddRes_eq]
      dsimp only [E₀]
      push_cast; rw [pow_succ]; ring
    rw [hC_sum, hpE, ← Finset.sum_sub_distrib]
    calc |∑ m ∈ S_Q, ((((Finset.Ioc 0 X).filter (fun n => n % 2 ^ (k + 1) = 2 * m + 1)).card : ℝ) -
            (X : ℝ) / ((2 ^ (k + 1) : ℕ) : ℝ))|
        ≤ ∑ m ∈ S_Q, |(((Finset.Ioc 0 X).filter (fun n => n % 2 ^ (k + 1) = 2 * m + 1)).card : ℝ) -
            (X : ℝ) / ((2 ^ (k + 1) : ℕ) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _m ∈ S_Q, (1 : ℝ) := by
          refine Finset.sum_le_sum fun m hm => ?_
          have hm_lt : m < 2 ^ k := Finset.mem_range.mp (Finset.mem_filter.mp hm).1
          have hr_lt : 2 * m + 1 < 2 ^ (k + 1) := by rw [pow_succ']; omega
          have hcb := card_Ioc_mod_bounds (Nat.one_le_pow (k + 1) 2 (by decide)) 0 X (2 * m + 1) (Nat.zero_le X)
          rw [Nat.mod_eq_of_lt hr_lt, Nat.sub_zero] at hcb
          rw [abs_le]; exact ⟨by linarith [hcb.1], by linarith [hcb.2]⟩
      _ = (S_Q.card : ℝ) := by simp
  have hD_eq : D = (((X + 1) / 2 : ℕ) : ℝ) := by dsimp only [D]; rw [oddIcc_card_eq]
  have hD_ge : E₀ ≤ D := by
    rw [hD_eq]; dsimp only [E₀]
    have h1 : (X : ℝ) ≤ 2 * (((X + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast (show X ≤ 2 * ((X + 1) / 2) by omega)
    linarith only [h1]
  have hD_approx : |D - E₀| ≤ 1 / 2 := by
    rw [hD_eq]; dsimp only [E₀]
    have h1 : (X : ℝ) ≤ 2 * (((X + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast (show X ≤ 2 * ((X + 1) / 2) by omega)
    have h2 : 2 * (((X + 1) / 2 : ℕ) : ℝ) ≤ (X : ℝ) + 1 := by exact_mod_cast (show 2 * ((X + 1) / 2) ≤ X + 1 by omega)
    rw [abs_le]; constructor <;> linarith only [h1, h2]
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX
  have hE₀_pos : 0 < E₀ := by dsimp only [E₀]; positivity
  have hD_pos : 0 < D := lt_of_lt_of_le hE₀_pos hD_ge
  have hprob_eq : probOddIcc X P = C / D := by
    unfold probOddIcc; dsimp only [C, D]
  rw [hprob_eq]
  have hsub : C / D - p = ((C - p * E₀) - p * (D - E₀)) / D := by
    field_simp [hD_pos.ne']; ring
  rw [hsub, abs_div, abs_of_pos hD_pos]
  have hnum_le : |(C - p * E₀) - p * (D - E₀)| ≤ (S_Q.card : ℝ) + 1 / 2 := by
    have h1 := abs_sub (C - p * E₀) (p * (D - E₀))
    rw [abs_mul, abs_of_nonneg hp0] at h1
    have h2 : p * |D - E₀| ≤ 1 * (1 / 2) := mul_le_mul hp1 hD_approx (abs_nonneg _) zero_le_one
    linarith only [h1, hC_approx, h2]
  have hS_le : (S_Q.card : ℝ) ≤ (2 : ℝ) ^ k := by
    have hle : S_Q.card ≤ 2 ^ k := by
      simpa using Finset.card_filter_le (Finset.range (2 ^ k)) (fun m => P (2 * m + 1))
    exact_mod_cast hle
  have h2k_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  calc |(C - p * E₀) - p * (D - E₀)| / D
      ≤ ((S_Q.card : ℝ) + 1 / 2) / E₀ := div_le_div₀ (by positivity) hnum_le hE₀_pos hD_ge
    _ = (2 * (S_Q.card : ℝ) + 1) / (X : ℝ) := by dsimp only [E₀]; field_simp [hX_pos.ne']
    _ ≤ (2 : ℝ) ^ (k + 2) / (X : ℝ) := by
        refine div_le_div_of_nonneg_right ?_ hX_pos.le
        rw [pow_add]; norm_num; linarith only [hS_le, h2k_ge1]

/-- **Theorem 4.1 (`tendsto_probOddIcc_syrAscFirstPass_eq`) — Exact Unconditional Fixed-`m` Ascending
Catalan Limit on `oddIcc X`**: for EVERY fixed `m ≥ 1`,
`probOddIcc X (fun n => syrAscFirstPass n = (m : ℕ∞)) → catalanNum (m - 1) / 2^(2 * m - 1)` with `O(1 / X)` error! -/
theorem tendsto_probOddIcc_syrAscFirstPass_eq {m : ℕ} (hm : 1 ≤ m) :
    Filter.Tendsto (fun X : ℕ => probOddIcc X (fun n => syrAscFirstPass n = (m : ℕ∞)))
      Filter.atTop (nhds ((catalanNum (m - 1) : ℝ) / (2 : ℝ) ^ (2 * m - 1))) := by
  have hbound : ∀ X : ℕ, 1 ≤ X →
      |probOddIcc X (fun n => syrAscFirstPass n = (m : ℕ∞)) -
        (catalanNum (m - 1) : ℝ) / (2 : ℝ) ^ (2 * m - 1)| ≤ (2 : ℝ) ^ (2 * m + 1) / (X : ℝ) := by
    intro X hX
    rw [← oddResProb_syrAscFirstPass_eq hm]
    have h := probOddIcc_sub_oddResProb_le hX (k := 2 * m - 1)
      (Q := fun w => (∀ t < 2 * m - 1, ssrwPos t w < 1) ∧ ssrwPos (2 * m - 1) w = 1)
      (fun n hodd => syrAscFirstPass_eq_iff_oddComp hm hodd)
    rwa [show 2 * m - 1 + 2 = 2 * m + 1 by omega] at h
  have h0 : Filter.Tendsto (fun X : ℕ => (2 : ℝ) ^ (2 * m + 1) / (X : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨X₁, hX₁⟩ := (Metric.tendsto_atTop.mp h0) ε hε
  refine ⟨max 1 X₁, fun X hX => ?_⟩
  rw [Real.dist_eq]
  have h1 := hbound X (le_trans (le_max_left _ _) hX)
  have h2 := hX₁ X (le_trans (le_max_right _ _) hX)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h2
  linarith only [h1, h2]

/-- **Theorem 4.2 (`tendsto_probOddIcc_syrDescFirstPass_eq`) — Exact Unconditional Fixed-`m` Descending
Catalan Limit on `oddIcc X`**: for EVERY fixed `m ≥ 1`,
`probOddIcc X (fun n => syrDescFirstPass n = (m : ℕ∞)) → catalanNum m / 2^(2 * m)` with `O(1 / X)` error! -/
theorem tendsto_probOddIcc_syrDescFirstPass_eq {m : ℕ} (hm : 1 ≤ m) :
    Filter.Tendsto (fun X : ℕ => probOddIcc X (fun n => syrDescFirstPass n = (m : ℕ∞)))
      Filter.atTop (nhds ((catalanNum m : ℝ) / (2 : ℝ) ^ (2 * m))) := by
  have hbound : ∀ X : ℕ, 1 ≤ X →
      |probOddIcc X (fun n => syrDescFirstPass n = (m : ℕ∞)) -
        (catalanNum m : ℝ) / (2 : ℝ) ^ (2 * m)| ≤ (2 : ℝ) ^ (2 * m + 2) / (X : ℝ) := by
    intro X hX
    rw [← oddResProb_syrDescFirstPass_eq hm]
    exact probOddIcc_sub_oddResProb_le hX (k := 2 * m)
      (Q := fun w => (∀ t ≤ 2 * (m - 1), (-1 : ℤ) ≤ ssrwPos t w) ∧ ¬ (∀ t ≤ 2 * m, (-1 : ℤ) ≤ ssrwPos t w))
      (fun n hodd => syrDescFirstPass_eq_iff_oddComp hm hodd)
  have h0 : Filter.Tendsto (fun X : ℕ => (2 : ℝ) ^ (2 * m + 2) / (X : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨X₁, hX₁⟩ := (Metric.tendsto_atTop.mp h0) ε hε
  refine ⟨max 1 X₁, fun X hX => ?_⟩
  rw [Real.dist_eq]
  have h1 := hbound X (le_trans (le_max_left _ _) hX)
  have h2 := hX₁ X (le_trans (le_max_right _ _) hX)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h2
  linarith only [h1, h2]

/-- **Theorem 4.3 (`tendsto_probOddIcc_syrDescFirstPass_and_overshoot`) — Exact Unconditional Fixed-`(m, r)`
Memoryless Overshoot Limit on `oddIcc X`**: for EVERY `m ≥ 1, r ≥ 1`,
`probOddIcc X (fun n => syrDescFirstPass n = m ∧ syrDescOvershoot n = r) → (catalanNum m / 2^(2 * m)) * 2^(-r)`! -/
theorem tendsto_probOddIcc_syrDescFirstPass_and_overshoot {m r : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r) :
    Filter.Tendsto (fun X : ℕ => probOddIcc X (fun n => syrDescFirstPass n = (m : ℕ∞) ∧ syrDescOvershoot n = r))
      Filter.atTop (nhds (((catalanNum m : ℝ) / (2 : ℝ) ^ (2 * m)) * (2 : ℝ) ^ (-(r : ℤ)))) := by
  have hbound : ∀ X : ℕ, 1 ≤ X →
      |probOddIcc X (fun n => syrDescFirstPass n = (m : ℕ∞) ∧ syrDescOvershoot n = r) -
        ((catalanNum m : ℝ) / (2 : ℝ) ^ (2 * m)) * (2 : ℝ) ^ (-(r : ℤ))| ≤ (2 : ℝ) ^ (2 * m + r + 2) / (X : ℝ) := by
    intro X hX
    rw [← oddResProb_syrDescFirstPass_and_overshoot hm hr]
    exact probOddIcc_sub_oddResProb_le hX (k := 2 * m + r)
      (Q := fun w => (∀ t ≤ 2 * (m - 1), (-1 : ℤ) ≤ ssrwPos t w) ∧ ssrwPos (2 * (m - 1)) w = 0 ∧
        (∀ i : Fin (2 * m + r), 2 * (m - 1) ≤ i.val → i.val < 2 * m + r - 1 → w i = false) ∧
        w ⟨2 * m + r - 1, by omega⟩ = true)
      (fun n hodd => syrDescFirstPass_and_overshoot_iff_oddComp hm hr hodd)
  have h0 : Filter.Tendsto (fun X : ℕ => (2 : ℝ) ^ (2 * m + r + 2) / (X : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨X₁, hX₁⟩ := (Metric.tendsto_atTop.mp h0) ε hε
  refine ⟨max 1 X₁, fun X hX => ?_⟩
  rw [Real.dist_eq]
  have h1 := hbound X (le_trans (le_max_left _ _) hX)
  have h2 := hX₁ X (le_trans (le_max_right _ _) hX)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h2
  linarith only [h1, h2]

/-- **Theorem 4.4 (`tendsto_probOddIcc_syrLevelFirstPass_eq`) — Exact Unconditional Fixed-`(r, m)`
Higher-Level Ballot Limit on `oddIcc X`**: for EVERY `1 ≤ r ≤ m`,
`probOddIcc X (syrLevelFirstPassEq r m) → (r / (2 * m - r)) * C(2 * m - r, m) / 2^(2 * m - r)`! -/
theorem tendsto_probOddIcc_syrLevelFirstPass_eq {r m : ℕ} (hr : 1 ≤ r) (hrm : r ≤ m) :
    Filter.Tendsto (fun X : ℕ => probOddIcc X (syrLevelFirstPassEq r m))
      Filter.atTop (nhds (((r : ℝ) / ((2 * m - r : ℕ) : ℝ)) * (Nat.choose (2 * m - r) m : ℝ) / (2 : ℝ) ^ (2 * m - r))) := by
  have hbound : ∀ X : ℕ, 1 ≤ X →
      |probOddIcc X (syrLevelFirstPassEq r m) -
        ((r : ℝ) / ((2 * m - r : ℕ) : ℝ)) * (Nat.choose (2 * m - r) m : ℝ) / (2 : ℝ) ^ (2 * m - r)| ≤
        (2 : ℝ) ^ (2 * m - r + 2) / (X : ℝ) := by
    intro X hX
    rw [← oddResProb_syrLevelFirstPass_eq hr hrm]
    exact probOddIcc_sub_oddResProb_le hX (k := 2 * m - r)
      (Q := fun w => (∀ t < 2 * m - r, ssrwPos t w < (r : ℤ)) ∧ ssrwPos (2 * m - r) w = (r : ℤ))
      (fun n hodd => syrLevelFirstPassEq_iff_oddComp hr hrm hodd)
  have h0 : Filter.Tendsto (fun X : ℕ => (2 : ℝ) ^ (2 * m - r + 2) / (X : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨X₁, hX₁⟩ := (Metric.tendsto_atTop.mp h0) ε hε
  refine ⟨max 1 X₁, fun X hX => ?_⟩
  rw [Real.dist_eq]
  have h1 := hbound X (le_trans (le_max_left _ _) hX)
  have h2 := hX₁ X (le_trans (le_max_right _ _) hX)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h2
  linarith only [h1, h2]

/-! ### 4.1 Sharp Full-Terras Horizon (`0 < c < 1 / (2 * log 2)`, `t = 0`) Exact `1/√(π N)`, `2/√(π N)`, and `2×` Spitzer Ratio -/

private theorem tendsto_sqrt_mul_centralBinomProb :
    Filter.Tendsto (fun N : ℕ => Real.sqrt (Real.pi * (N : ℝ)) * centralBinomProb N)
      Filter.atTop (nhds 1) := by
  have hlo : Filter.Tendsto (fun N : ℕ => 1 - 1 / (2 * (N : ℝ))) Filter.atTop (nhds 1) := by
    have h0 : Filter.Tendsto (fun N : ℕ => (1 : ℝ) / (2 * (N : ℝ))) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (Filter.Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop)
    simpa using tendsto_const_nhds.sub h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · refine (Filter.eventually_ge_atTop 1).mono fun N hN => ?_
    have hrt_pos : 0 < Real.sqrt (Real.pi * (N : ℝ)) := Real.sqrt_pos.mpr (mul_pos Real.pi_pos (Nat.cast_pos.mpr hN))
    have h1 := (centralBinomProb_bounds hN).1
    have := mul_le_mul_of_nonneg_left h1 hrt_pos.le
    rwa [mul_div_cancel₀ _ hrt_pos.ne'] at this
  · refine (Filter.eventually_ge_atTop 1).mono fun N hN => ?_
    have hrt_pos : 0 < Real.sqrt (Real.pi * (N : ℝ)) := Real.sqrt_pos.mpr (mul_pos Real.pi_pos (Nat.cast_pos.mpr hN))
    have h2 := (centralBinomProb_bounds hN).2
    have := mul_le_mul_of_nonneg_left h2 hrt_pos.le
    rwa [mul_div_cancel₀ _ hrt_pos.ne'] at this

private theorem tendsto_sqrt_mul_two_centralBinomProb_succ :
    Filter.Tendsto (fun N : ℕ => Real.sqrt (Real.pi * (N : ℝ)) * (2 * centralBinomProb (N + 1)))
      Filter.atTop (nhds 2) := by
  have h1 : Filter.Tendsto (fun N : ℕ => Real.sqrt (Real.pi * ((N + 1 : ℕ) : ℝ)) * centralBinomProb (N + 1))
      Filter.atTop (nhds 1) := tendsto_sqrt_mul_centralBinomProb.comp (Filter.tendsto_add_atTop_nat 1)
  have hrat : Filter.Tendsto (fun N : ℕ => (N : ℝ) / ((N + 1 : ℕ) : ℝ)) Filter.atTop (nhds 1) := by
    have h0 : Filter.Tendsto (fun N : ℕ => (1 : ℝ) / ((N + 1 : ℕ) : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1))
    have hsub : Filter.Tendsto (fun N : ℕ => 1 - (1 : ℝ) / ((N + 1 : ℕ) : ℝ)) Filter.atTop (nhds 1) := by
      simpa using tendsto_const_nhds.sub h0
    refine hsub.congr fun N => ?_
    have hne : ((N + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)
    push_cast; field_simp [hne]; ring
  have hsqrt : Filter.Tendsto (fun N : ℕ => Real.sqrt ((N : ℝ) / ((N + 1 : ℕ) : ℝ))) Filter.atTop (nhds 1) := by
    have h := (Real.continuous_sqrt.tendsto 1).comp hrat
    rwa [Real.sqrt_one] at h
  have hprod : Filter.Tendsto (fun N : ℕ =>
      2 * Real.sqrt ((N : ℝ) / ((N + 1 : ℕ) : ℝ)) *
        (Real.sqrt (Real.pi * ((N + 1 : ℕ) : ℝ)) * centralBinomProb (N + 1))) Filter.atTop (nhds 2) := by
    have h := (hsqrt.const_mul 2).mul h1
    simpa using h
  refine hprod.congr fun N => ?_
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hN1 : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos N)
  have hmul_rt : Real.sqrt ((N : ℝ) / ((N + 1 : ℕ) : ℝ)) * Real.sqrt (Real.pi * ((N + 1 : ℕ) : ℝ)) =
      Real.sqrt (Real.pi * (N : ℝ)) := by
    rw [← Real.sqrt_mul (by positivity)]
    congr 1; field_simp [hN1.ne']
  calc 2 * Real.sqrt ((N : ℝ) / ((N + 1 : ℕ) : ℝ)) *
        (Real.sqrt (Real.pi * ((N + 1 : ℕ) : ℝ)) * centralBinomProb (N + 1))
      = (Real.sqrt ((N : ℝ) / ((N + 1 : ℕ) : ℝ)) * Real.sqrt (Real.pi * ((N + 1 : ℕ) : ℝ))) *
          (2 * centralBinomProb (N + 1)) := by ring
    _ = Real.sqrt (Real.pi * (N : ℝ)) * (2 * centralBinomProb (N + 1)) := by rw [hmul_rt]

private theorem tendsto_floor_mul_log_atTop {c : ℝ} (hc0 : 0 < c) :
    Filter.Tendsto (fun X : ℕ => ⌊c * Real.log (X : ℝ)⌋₊) Filter.atTop Filter.atTop := by
  have hlog : Filter.Tendsto (fun X : ℕ => c * Real.log (X : ℝ)) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop hc0 (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  exact Filter.tendsto_atTop_atTop.mpr fun B => by
    obtain ⟨X₀, hX₀⟩ := (Filter.tendsto_atTop_atTop.mp hlog) (B : ℝ)
    exact ⟨X₀, fun X hX => Nat.le_floor (hX₀ X hX)⟩

private theorem tendsto_sqrt_mul_terras_err {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / (2 * Real.log 2)) :
    Filter.Tendsto (fun X : ℕ =>
      Real.sqrt (Real.pi * (⌊c * Real.log (X : ℝ)⌋₊ : ℝ)) *
        ((2 : ℝ) ^ (2 * ⌊c * Real.log (X : ℝ)⌋₊ + 2) / (X : ℝ))) Filter.atTop (nhds 0) := by
  set ε : ℝ := 1 - 2 * c * Real.log 2
  have hε : 0 < ε := by
    dsimp only [ε]
    have := (lt_div_iff₀ (mul_pos two_pos log_two_pos_wh)).mp hc1
    linarith only [this]
  have hdom : Filter.Tendsto (fun X : ℕ => (4 * Real.sqrt (Real.pi * c) * (2 / ε)) / (X : ℝ) ^ (ε / 2))
      Filter.atTop (nhds 0) := by
    have hp : Filter.Tendsto (fun X : ℕ => (X : ℝ) ^ (ε / 2)) Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop
    exact tendsto_const_nhds.div_atTop hp
  refine squeeze_zero_norm' ?_ hdom
  refine (Filter.eventually_ge_atTop 3).mono fun X hX => ?_
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hfl_le : (⌊c * Real.log (X : ℝ)⌋₊ : ℝ) ≤ c * Real.log (X : ℝ) := Nat.floor_le (by positivity)
  have hpow_le : (2 : ℝ) ^ (2 * ⌊c * Real.log (X : ℝ)⌋₊ + 2) ≤ 4 * (X : ℝ) ^ (2 * c * Real.log 2) := by
    rw [pow_add]; norm_num
    rw [mul_comm _ (4 : ℝ)]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have h1 : (2 : ℝ) ^ (2 * ⌊c * Real.log (X : ℝ)⌋₊) = Real.exp ((2 * (⌊c * Real.log (X : ℝ)⌋₊ : ℝ)) * Real.log 2) := by
      rw [show (2 * (⌊c * Real.log (X : ℝ)⌋₊ : ℝ)) = ((2 * ⌊c * Real.log (X : ℝ)⌋₊ : ℕ) : ℝ) by push_cast; ring,
        Real.exp_nat_mul, Real.exp_log (by norm_num)]
    rw [h1, Real.rpow_def_of_pos hX_pos]
    exact Real.exp_le_exp.mpr (by nlinarith only [hfl_le, log_two_pos_wh])
  have hsqrt_le : Real.sqrt (Real.pi * (⌊c * Real.log (X : ℝ)⌋₊ : ℝ)) ≤
      Real.sqrt (Real.pi * c) * Real.sqrt (Real.log (X : ℝ)) := by
    rw [← Real.sqrt_mul (by positivity), mul_assoc]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hfl_le Real.pi_pos.le)
  have hrt_le_rpow : Real.sqrt (Real.log (X : ℝ)) ≤ (2 / ε) * (X : ℝ) ^ (ε / 2) := by
    have h1 : Real.sqrt (Real.log (X : ℝ)) ≤ Real.log (X : ℝ) + 1 := by
      have hsq : Real.sqrt (Real.log (X : ℝ)) ≤ (Real.log (X : ℝ) + 1) / 2 := by
        nlinarith [Real.sq_sqrt hlogX_pos.le, sq_nonneg (Real.sqrt (Real.log (X : ℝ)) - 1)]
      linarith only [hsq, hlogX_pos]
    have h2 : (ε / 2) * Real.log (X : ℝ) + 1 ≤ (X : ℝ) ^ (ε / 2) := by
      rw [Real.rpow_def_of_pos hX_pos]
      have hexp := Real.add_one_le_exp (Real.log (X : ℝ) * (ε / 2))
      nlinarith only [hexp]
    have hε1 : ε ≤ 1 := by dsimp only [ε]; linarith only [mul_pos hc0 log_two_pos_wh]
    have h3 : (ε / 2) * (Real.log (X : ℝ) + 1) ≤ (X : ℝ) ^ (ε / 2) := by nlinarith only [h2, hε1]
    have h4 : Real.log (X : ℝ) + 1 ≤ (2 / ε) * (X : ℝ) ^ (ε / 2) := by
      have := mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ 2 / ε by positivity)
      have hcancel : (2 / ε) * ((ε / 2) * (Real.log (X : ℝ) + 1)) = Real.log (X : ℝ) + 1 := by
        field_simp [hε.ne']
      linarith only [this, hcancel]
    linarith only [h1, h4]
  have hrpow_div : (X : ℝ) ^ (2 * c * Real.log 2) / (X : ℝ) = 1 / (X : ℝ) ^ ε := by
    have h1 : (X : ℝ) ^ (2 * c * Real.log 2) * (X : ℝ) ^ ε = (X : ℝ) := by
      rw [← Real.rpow_add hX_pos]; dsimp only [ε]; norm_num
    rw [div_eq_div_iff hX_pos.ne' (Real.rpow_pos_of_pos hX_pos ε).ne', one_mul, h1]
  have hrpow_split : (X : ℝ) ^ ε = (X : ℝ) ^ (ε / 2) * (X : ℝ) ^ (ε / 2) := by
    rw [← Real.rpow_add hX_pos]; ring_nf
  calc Real.sqrt (Real.pi * (⌊c * Real.log (X : ℝ)⌋₊ : ℝ)) *
        ((2 : ℝ) ^ (2 * ⌊c * Real.log (X : ℝ)⌋₊ + 2) / (X : ℝ))
      ≤ (Real.sqrt (Real.pi * c) * ((2 / ε) * (X : ℝ) ^ (ε / 2))) *
          (4 * (X : ℝ) ^ (2 * c * Real.log 2) / (X : ℝ)) := by
        refine mul_le_mul (le_trans hsqrt_le (mul_le_mul_of_nonneg_left hrt_le_rpow (Real.sqrt_nonneg _)))
          (div_le_div_of_nonneg_right hpow_le hX_pos.le) (by positivity) (by positivity)
    _ = (4 * Real.sqrt (Real.pi * c) * (2 / ε)) * ((X : ℝ) ^ (ε / 2) * ((X : ℝ) ^ (2 * c * Real.log 2) / (X : ℝ))) := by ring
    _ = (4 * Real.sqrt (Real.pi * c) * (2 / ε)) / (X : ℝ) ^ (ε / 2) := by
        rw [hrpow_div, hrpow_split]
        have hpos := (Real.rpow_pos_of_pos hX_pos (ε / 2)).ne'
        field_simp [hpos]

/-- **Theorem 4.5 (`tendsto_sqrt_mul_probOddIcc_syrAscFirstPass_gt`) — Sharp Full-Terras Ascending
`1 / √(π N)` Survival Law on `oddIcc X`**:
for EVERY `0 < c < 1 / (2 * Real.log 2)` and `N(X) = ⌊c * Real.log X⌋₊`,
`√(π * N(X)) * probOddIcc X (fun n => (N(X) : ℕ∞) < syrAscFirstPass n) → 1`! -/
theorem tendsto_sqrt_mul_probOddIcc_syrAscFirstPass_gt {c : ℝ}
    (hc0 : 0 < c) (hc1 : c < 1 / (2 * Real.log 2)) :
    Filter.Tendsto
      (fun X : ℕ =>
        Real.sqrt (Real.pi * (⌊c * Real.log (X : ℝ)⌋₊ : ℝ)) *
          probOddIcc X (fun n => (⌊c * Real.log (X : ℝ)⌋₊ : ℕ∞) < syrAscFirstPass n))
      Filter.atTop (nhds 1) := by
  have hmain : Filter.Tendsto
      (fun X : ℕ =>
        Real.sqrt (Real.pi * (⌊c * Real.log (X : ℝ)⌋₊ : ℝ)) *
          centralBinomProb ⌊c * Real.log (X : ℝ)⌋₊) Filter.atTop (nhds 1) :=
    tendsto_sqrt_mul_centralBinomProb.comp (tendsto_floor_mul_log_atTop hc0)
  have herr : Filter.Tendsto
      (fun X : ℕ =>
        Real.sqrt (Real.pi * (⌊c * Real.log (X : ℝ)⌋₊ : ℝ)) *
          (probOddIcc X (fun n => (⌊c * Real.log (X : ℝ)⌋₊ : ℕ∞) < syrAscFirstPass n) -
            centralBinomProb ⌊c * Real.log (X : ℝ)⌋₊)) Filter.atTop (nhds 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_sqrt_mul_terras_err hc0 hc1)
    refine (Filter.eventually_ge_atTop 1).mono fun X hX => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), ← oddResProb_syrAscFirstPass_gt]
    exact mul_le_mul_of_nonneg_left
      (probOddIcc_sub_oddResProb_le hX (k := 2 * ⌊c * Real.log (X : ℝ)⌋₊)
        (Q := fun w => ∀ t ≤ 2 * ⌊c * Real.log (X : ℝ)⌋₊, ssrwPos t w ≤ 0)
        (fun n hodd => syrAscFirstPass_gt_iff_oddComp hodd))
      (Real.sqrt_nonneg _)
  have hsum := hmain.add herr
  rw [add_zero] at hsum
  exact hsum.congr fun X => by ring

/-- **Theorem 4.6 (`tendsto_sqrt_mul_probOddIcc_syrDescFirstPass_gt`) — Sharp Full-Terras Descending
`2 / √(π N)` Survival Law on `oddIcc X`**:
for EVERY `0 < c < 1 / (2 * Real.log 2)` and `N(X) = ⌊c * Real.log X⌋₊`,
`√(π * N(X)) * probOddIcc X (fun n => (N(X) : ℕ∞) < syrDescFirstPass n) → 2`! -/
theorem tendsto_sqrt_mul_probOddIcc_syrDescFirstPass_gt {c : ℝ}
    (hc0 : 0 < c) (hc1 : c < 1 / (2 * Real.log 2)) :
    Filter.Tendsto
      (fun X : ℕ =>
        Real.sqrt (Real.pi * (⌊c * Real.log (X : ℝ)⌋₊ : ℝ)) *
          probOddIcc X (fun n => (⌊c * Real.log (X : ℝ)⌋₊ : ℕ∞) < syrDescFirstPass n))
      Filter.atTop (nhds 2) := by
  have hmain : Filter.Tendsto
      (fun X : ℕ =>
        Real.sqrt (Real.pi * (⌊c * Real.log (X : ℝ)⌋₊ : ℝ)) *
          (2 * centralBinomProb (⌊c * Real.log (X : ℝ)⌋₊ + 1))) Filter.atTop (nhds 2) :=
    tendsto_sqrt_mul_two_centralBinomProb_succ.comp (tendsto_floor_mul_log_atTop hc0)
  have herr : Filter.Tendsto
      (fun X : ℕ =>
        Real.sqrt (Real.pi * (⌊c * Real.log (X : ℝ)⌋₊ : ℝ)) *
          (probOddIcc X (fun n => (⌊c * Real.log (X : ℝ)⌋₊ : ℕ∞) < syrDescFirstPass n) -
            2 * centralBinomProb (⌊c * Real.log (X : ℝ)⌋₊ + 1))) Filter.atTop (nhds 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_sqrt_mul_terras_err hc0 hc1)
    refine (Filter.eventually_ge_atTop 1).mono fun X hX => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), ← oddResProb_syrDescFirstPass_gt]
    exact mul_le_mul_of_nonneg_left
      (probOddIcc_sub_oddResProb_le hX (k := 2 * ⌊c * Real.log (X : ℝ)⌋₊)
        (Q := fun w => ∀ t ≤ 2 * ⌊c * Real.log (X : ℝ)⌋₊, (-1 : ℤ) ≤ ssrwPos t w)
        (fun n hodd => syrDescFirstPass_gt_iff_oddComp hodd))
      (Real.sqrt_nonneg _)
  have hsum := hmain.add herr
  rw [add_zero] at hsum
  exact hsum.congr fun X => by ring

/-- **Theorem 4.7 (`tendsto_probOddIcc_spitzer_asymmetry_ratio`) — Sharp Full-Terras `2×` Spitzer
Asymmetry Ratio on `oddIcc X`**:
for EVERY `0 < c < 1 / (2 * Real.log 2)` and `N(X) = ⌊c * Real.log X⌋₊`,
`probOddIcc X (N(X) < syrDescFirstPass n) / probOddIcc X (N(X) < syrAscFirstPass n) → 2`! -/
theorem tendsto_probOddIcc_spitzer_asymmetry_ratio {c : ℝ}
    (hc0 : 0 < c) (hc1 : c < 1 / (2 * Real.log 2)) :
    Filter.Tendsto
      (fun X : ℕ =>
        probOddIcc X (fun n => (⌊c * Real.log (X : ℝ)⌋₊ : ℕ∞) < syrDescFirstPass n) /
          probOddIcc X (fun n => (⌊c * Real.log (X : ℝ)⌋₊ : ℕ∞) < syrAscFirstPass n))
      Filter.atTop (nhds 2) := by
  have hnum := tendsto_sqrt_mul_probOddIcc_syrDescFirstPass_gt hc0 hc1
  have hden := tendsto_sqrt_mul_probOddIcc_syrAscFirstPass_gt hc0 hc1
  have hdiv : Filter.Tendsto
      (fun X : ℕ =>
        (Real.sqrt (Real.pi * (⌊c * Real.log (X : ℝ)⌋₊ : ℝ)) *
          probOddIcc X (fun n => (⌊c * Real.log (X : ℝ)⌋₊ : ℕ∞) < syrDescFirstPass n)) /
        (Real.sqrt (Real.pi * (⌊c * Real.log (X : ℝ)⌋₊ : ℝ)) *
          probOddIcc X (fun n => (⌊c * Real.log (X : ℝ)⌋₊ : ℕ∞) < syrAscFirstPass n)))
      Filter.atTop (nhds 2) := by
    have h := hnum.div hden one_ne_zero
    rwa [div_one] at h
  refine hdiv.congr' ?_
  have hN1 : ∀ᶠ X : ℕ in Filter.atTop, 1 ≤ ⌊c * Real.log (X : ℝ)⌋₊ :=
    (tendsto_floor_mul_log_atTop hc0).eventually (Filter.eventually_ge_atTop 1)
  refine hN1.mono fun X hN => ?_
  have hrt_ne : Real.sqrt (Real.pi * (⌊c * Real.log (X : ℝ)⌋₊ : ℝ)) ≠ 0 :=
    (Real.sqrt_pos.mpr (mul_pos Real.pi_pos (Nat.cast_pos.mpr hN))).ne'
  exact mul_div_mul_left _ _ hrt_ne

/-! ### 4.2 Unconditional `4.82×`-Past-Terras (`0 ≤ c < 1 / log(4/3)`) Multi-Block TV Transport -/

private theorem oddIcc_core_ratio_le_rpow_wh {X A : ℕ} {η : ℝ} (hA : 1 ≤ A) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hlogX : max 400 ((16 * (A : ℝ) / η) ^ (4 : ℕ)) ≤ Real.log (X : ℝ)) :
    let K : ℕ := ⌊(A : ℝ) * Real.log (Real.log (X : ℝ)) / Real.log 2⌋₊ + 1
    ((oddIcc (X / 2 ^ K)).card : ℝ) / ((oddIcc X).card : ℝ) ≤ 4 * (Real.log (X : ℝ)) ^ (-(A : ℝ)) ∧
    ∀ k < K,
      (1 - η / 2) * Real.log (X : ℝ) ≤ Real.log ((X / 2 ^ k : ℕ) : ℝ) ∧
      Real.log ((X / 2 ^ k : ℕ) : ℝ) ≤ Real.log (X : ℝ) := by
  have hlog400 : 400 ≤ Real.log (X : ℝ) := le_trans (le_max_left _ _) hlogX
  have hlogη : (16 * (A : ℝ) / η) ^ (4 : ℕ) ≤ Real.log (X : ℝ) := le_trans (le_max_right _ _) hlogX
  have hlog_pos : 0 < Real.log (X : ℝ) := by linarith only [hlog400]
  have hX1 : 1 ≤ X := by
    rcases Nat.eq_zero_or_pos X with rfl | hp
    · simp at hlog400; linarith
    · exact hp
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
  set K : ℕ := ⌊(A : ℝ) * Real.log (Real.log (X : ℝ)) / Real.log 2⌋₊ + 1
  have hK_lo : (Real.log (X : ℝ)) ^ (A : ℝ) ≤ (2 : ℝ) ^ K := by
    have hfl := Nat.lt_floor_add_one ((A : ℝ) * Real.log (Real.log (X : ℝ)) / Real.log 2)
    have h1 : (A : ℝ) * Real.log (Real.log (X : ℝ)) / Real.log 2 ≤ (K : ℝ) := by
      dsimp only [K]; push_cast; linarith only [hfl]
    have h2 : (A : ℝ) * Real.log (Real.log (X : ℝ)) ≤ (K : ℝ) * Real.log 2 :=
      (div_le_iff₀ log_two_pos_wh).mp h1
    rw [Real.rpow_def_of_pos hlog_pos]
    calc Real.exp (Real.log (Real.log (X : ℝ)) * (A : ℝ))
        ≤ Real.exp ((K : ℝ) * Real.log 2) := Real.exp_le_exp.mpr (by linarith only [h2])
      _ = (2 : ℝ) ^ K := by rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  have hloglog_le : Real.log (Real.log (X : ℝ)) ≤ 4 * (Real.log (X : ℝ)) ^ (1 / 4 : ℝ) := by
    have h1 : Real.log (Real.log (X : ℝ)) = 4 * Real.log ((Real.log (X : ℝ)) ^ (1 / 4 : ℝ)) := by
      rw [Real.log_rpow hlog_pos]; ring
    have h2 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hlog_pos (1 / 4 : ℝ))
    linarith only [h1, h2]
  have hK_hi : (K : ℝ) * Real.log 2 + 2 ≤ (η / 2) * Real.log (X : ℝ) := by
    have hq : 16 * (A : ℝ) / η ≤ (Real.log (X : ℝ)) ^ (1 / 4 : ℝ) := by
      have h1 := Real.rpow_le_rpow (by positivity) hlogη (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h1
      norm_num at h1; exact h1
    have hAlog : (A : ℝ) * Real.log (Real.log (X : ℝ)) ≤ (η / 4) * Real.log (X : ℝ) := by
      have hmul : (A : ℝ) * (4 * (Real.log (X : ℝ)) ^ (1 / 4 : ℝ)) ≤ (η / 4) * Real.log (X : ℝ) := by
        have h1 : 16 * (A : ℝ) ≤ (Real.log (X : ℝ)) ^ (1 / 4 : ℝ) * η := (div_le_iff₀ hη0).mp hq
        have hrt3 : (Real.log (X : ℝ)) ^ (1 / 4 : ℝ) * (Real.log (X : ℝ)) ^ (1 / 4 : ℝ) ≤ Real.log (X : ℝ) := by
          rw [← Real.rpow_add hlog_pos]
          simpa using Real.rpow_le_rpow_of_exponent_le (by linarith only [hlog400] : (1 : ℝ) ≤ Real.log (X : ℝ))
            (by norm_num : (1 / 4 : ℝ) + 1 / 4 ≤ 1)
        have h2 := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hlog_pos.le (1 / 4 : ℝ))
        nlinarith only [h2, hrt3, hη0]
      have h3 := mul_le_mul_of_nonneg_left hloglog_le (Nat.cast_nonneg (α := ℝ) A)
      linarith only [h3, hmul]
    have hfl : (⌊(A : ℝ) * Real.log (Real.log (X : ℝ)) / Real.log 2⌋₊ : ℝ) ≤
        (A : ℝ) * Real.log (Real.log (X : ℝ)) / Real.log 2 :=
      Nat.floor_le (div_nonneg (mul_nonneg (Nat.cast_nonneg A) (Real.log_nonneg (by linarith only [hlog400]))) log_two_pos_wh.le)
    have hKlog : (K : ℝ) * Real.log 2 ≤ (A : ℝ) * Real.log (Real.log (X : ℝ)) + Real.log 2 := by
      dsimp only [K]; push_cast
      have := mul_le_mul_of_nonneg_right hfl log_two_pos_wh.le
      rw [div_mul_cancel₀ _ log_two_pos_wh.ne'] at this
      linarith only [this]
    have hlog2_lt1 : Real.log 2 < 1 := by
      have h2e : (2 : ℝ) < Real.exp 1 := by
        have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 3
        norm_num [Finset.sum_range_succ, Nat.factorial] at h
        linarith only [h]
      have := Real.log_lt_log (by norm_num) h2e; rwa [Real.log_exp] at this
    have h3_le : (3 : ℝ) ≤ (η / 4) * Real.log (X : ℝ) := by
      have h1A : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
      have h1 : 16 / η ≤ 16 * (A : ℝ) / η :=
        div_le_div_of_nonneg_right (by linarith only [h1A]) hη0.le
      have h2 : 16 / η ≤ (Real.log (X : ℝ)) ^ (1 / 4 : ℝ) := le_trans h1 hq
      have h3 : (Real.log (X : ℝ)) ^ (1 / 4 : ℝ) ≤ Real.log (X : ℝ) := by
        simpa using Real.rpow_le_rpow_of_exponent_le (by linarith only [hlog400] : (1 : ℝ) ≤ Real.log (X : ℝ))
          (by norm_num : (1 / 4 : ℝ) ≤ 1)
      have h5 := (div_le_iff₀ hη0).mp (le_trans h2 h3)
      linarith only [h5]
    linarith only [hKlog, hAlog, hlog2_lt1, h3_le]
  have h2K_le : (2 : ℝ) ^ K * Real.exp 2 ≤ (X : ℝ) := by
    have h1 : (K : ℝ) * Real.log 2 + 2 ≤ Real.log (X : ℝ) := by nlinarith only [hK_hi, hη1, hlog_pos]
    have := Real.exp_le_exp.mpr h1
    rwa [Real.exp_add, Real.exp_nat_mul, Real.exp_log (by norm_num), Real.exp_log hX_pos] at this
  have h2K_le_X : (2 : ℝ) ^ K ≤ (X : ℝ) := by
    have h1 : (1 : ℝ) ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
    nlinarith only [h2K_le, h1, pow_pos (by norm_num : (0 : ℝ) < 2) K]
  refine ⟨?_, ?_⟩
  · rw [oddIcc_card_eq, oddIcc_card_eq]
    have hden_ge : (X : ℝ) / 2 ≤ (((X + 1) / 2 : ℕ) : ℝ) := by
      have hR : (X : ℝ) ≤ 2 * (((X + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast (show X ≤ 2 * ((X + 1) / 2) by omega)
      linarith only [hR]
    have hnum_le : (((X / 2 ^ K + 1) / 2 : ℕ) : ℝ) ≤ (X : ℝ) / (2 : ℝ) ^ K + 1 := by
      set q : ℕ := X / 2 ^ K
      have h1R : (((q + 1) / 2 : ℕ) : ℝ) ≤ (q : ℝ) + 1 := by exact_mod_cast Nat.div_le_self (q + 1) 2
      have h2 : (q : ℝ) ≤ (X : ℝ) / (2 : ℝ) ^ K := by
        rw [le_div_iff₀ (by positivity)]
        exact_mod_cast Nat.div_mul_le_self X (2 ^ K)
      linarith only [h1R, h2]
    have hinv_le : (1 : ℝ) / (2 : ℝ) ^ K ≤ (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
      rw [Real.rpow_neg hlog_pos.le, ← one_div]
      exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos hlog_pos _) hK_lo
    have h1X_le : 1 / (X : ℝ) ≤ (Real.log (X : ℝ)) ^ (-(A : ℝ)) :=
      le_trans (one_div_le_one_div_of_le (by positivity) h2K_le_X) hinv_le
    calc (((X / 2 ^ K + 1) / 2 : ℕ) : ℝ) / (((X + 1) / 2 : ℕ) : ℝ)
        ≤ ((X : ℝ) / (2 : ℝ) ^ K + 1) / ((X : ℝ) / 2) :=
          div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
      _ = 2 * (1 / (2 : ℝ) ^ K + 1 / (X : ℝ)) := by field_simp [hX_pos.ne']
      _ ≤ 4 * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by linarith only [hinv_le, h1X_le]
  · intro k hk
    have h2k_le : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ K := pow_le_pow_right₀ (by norm_num) hk.le
    have hdiv_ge : (X : ℝ) / ((2 : ℝ) ^ k * 2) ≤ ((X / 2 ^ k : ℕ) : ℝ) := by
      have h2k_ge4 : 2 * (2 : ℝ) ^ k ≤ (X : ℝ) := by
        have he2 : (2 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
        nlinarith only [h2K_le, h2k_le, he2, pow_pos (by norm_num : (0 : ℝ) < 2) k]
      have hnat : 2 * 2 ^ k ≤ X := by exact_mod_cast h2k_ge4
      have hq1 : 1 ≤ X / 2 ^ k := (Nat.le_div_iff_mul_le (Nat.two_pow_pos k)).mpr (by omega)
      have hrem : X < (X / 2 ^ k + 1) * 2 ^ k := by
        have := Nat.div_add_mod X (2 ^ k)
        have := Nat.mod_lt X (Nat.two_pow_pos k)
        nlinarith
      have hrem2 : X ≤ 2 * (X / 2 ^ k) * 2 ^ k := by nlinarith
      rw [div_le_iff₀ (by positivity)]
      have hR : (X : ℝ) ≤ 2 * ((X / 2 ^ k : ℕ) : ℝ) * (2 : ℝ) ^ k := by exact_mod_cast hrem2
      linarith only [hR]
    have hdiv_pos : (0 : ℝ) < ((X / 2 ^ k : ℕ) : ℝ) := lt_of_lt_of_le (by positivity) hdiv_ge
    refine ⟨?_, Real.log_le_log hdiv_pos (by exact_mod_cast Nat.div_le_self X (2 ^ k))⟩
    have hlog_ge : Real.log ((X : ℝ) / ((2 : ℝ) ^ k * 2)) ≤ Real.log ((X / 2 ^ k : ℕ) : ℝ) :=
      Real.log_le_log (by positivity) hdiv_ge
    rw [Real.log_div hX_pos.ne' (by positivity), Real.log_mul (by positivity) (by norm_num), Real.log_pow] at hlog_ge
    have hk_le : (k : ℝ) * Real.log 2 + Real.log 2 ≤ (K : ℝ) * Real.log 2 := by
      have : ((k + 1 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast (show k + 1 ≤ K by omega)
      push_cast at this
      nlinarith only [this, log_two_pos_wh]
    linarith only [hlog_ge, hk_le, hK_hi]

/-- **Theorem 4.8 (`syr_shifted_tuple_tv_past_terras`) — Unconditional `4.82×`-Past-Terras
Superpolynomial Shifted-Tuple TV Coupling on `oddIcc X`**:
For EVERY `A ≥ 1`, EVERY macroscopic shift constant `0 ≤ c < 1 / Real.log (4 / 3)` (`δ := 1 - c * log(4/3)`),
and EVERY window `d ≤ ⌊(δ / 10) * log X / log 2⌋₊`, with `t = ⌊c * log X⌋₊` and EVERY predicate
`Q : List ℕ → Prop` on `syracuseVals d (syracuseIter t n)`:
`|probOddIcc X (fun n => Q (syracuseVals d (syracuseIter t n))) - syrTupleLaw d Q| ≤ C * (Real.log X)^(-A)`! -/
theorem syr_shifted_tuple_tv_past_terras (A : ℕ) (hA : 1 ≤ A) {c : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c < 1 / Real.log (4 / 3 : ℝ)) :
    let δ : ℝ := 1 - c * Real.log (4 / 3 : ℝ)
    ∃ (C_blk : ℝ) (X₀ : ℕ), 0 < C_blk ∧ 1000 ≤ Real.log (X₀ : ℝ) ∧
      ∀ {X d : ℕ}, X₀ ≤ X →
        d ≤ ⌊(δ / 10 : ℝ) * Real.log (X : ℝ) / Real.log 2⌋₊ →
        ∀ Q : List ℕ → Prop,
          |probOddIcc X (fun n => Q (syracuseVals d (syracuseIter ⌊c * Real.log (X : ℝ)⌋₊ n))) -
            syrTupleLaw d Q| ≤ C_blk * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
  set δ : ℝ := 1 - c * Real.log (4 / 3 : ℝ)
  have hδ0 : 0 < δ := by
    dsimp only [δ]
    have := (lt_div_iff₀ log_four_thirds_pos_wh).mp hc1
    linarith only [this]
  have hδ1 : δ ≤ 1 := by
    dsimp only [δ]; linarith only [mul_nonneg hc0 log_four_thirds_pos_wh.le]
  set ρ : ℝ := if c = 0 then min ((2 / 5 : ℝ) * tvBeta) (δ / (20 * Real.log 2))
    else min (min ((2 / 5 : ℝ) * tvBeta) (δ / (20 * Real.log 2))) (c / 2)
  have htvB_pos : 0 < tvBeta := by unfold tvBeta; positivity [log_two_pos_wh]
  have hρ0 : 0 < ρ := by
    dsimp only [ρ]; split_ifs with hc_eq
    · exact lt_min (mul_pos (by norm_num) htvB_pos) (by positivity [log_two_pos_wh])
    · have hc_pos : 0 < c := lt_of_le_of_ne hc0 (Ne.symm hc_eq)
      exact lt_min (lt_min (mul_pos (by norm_num) htvB_pos) (by positivity [log_two_pos_wh])) (by positivity)
  have hρle : ρ ≤ (2 / 5 : ℝ) * tvBeta := by
    dsimp only [ρ]; split_ifs
    · exact min_le_left _ _
    · exact le_trans (min_le_left _ _) (min_le_left _ _)
  obtain ⟨D_A, L_0, C_dyn, hD_A_pos, hL_0_400, hC_dyn_pos, hdyn⟩ :=
    dynamic_pushforward_transfer_general A hA hρ0 hρle
  set η : ℝ := δ / 4
  have hη0 : 0 < η := by positivity
  have hη1 : η ≤ 1 := by dsimp only [η]; linarith only [hδ1]
  set L_exp : ℝ := ((400 * ((A + 1 : ℕ) : ℝ) / δ) * (A + 1 : ℕ) + 400) ^ (2 : ℕ)
  set L_shift : ℝ := if c = 0 then 1 else 2 / c
  set L_min : ℝ := max (max (max 1000 (2 * L_0 / δ)) L_shift)
    (max (max ((16 * (A : ℝ) / η) ^ (4 : ℕ)) ((8 * D_A / δ) ^ (4 : ℕ))) L_exp)
  set X₀ : ℕ := ⌈Real.exp L_min⌉₊ + 1
  set C_blk : ℝ := C_dyn * (δ / 2) ^ (-(A : ℝ)) + 40
  have hLmin_ge1000 : 1000 ≤ L_min := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)
  have hX₀_log : L_min ≤ Real.log (X₀ : ℝ) := by
    have h1 : Real.exp L_min ≤ (X₀ : ℝ) := by
      dsimp only [X₀]; push_cast; linarith only [Nat.le_ceil (Real.exp L_min)]
    have := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at this
  refine ⟨C_blk, X₀, by positivity, le_trans hLmin_ge1000 hX₀_log, fun {X d} hX hd Q => ?_⟩
  have hX₀_pos : (0 : ℝ) < (X₀ : ℝ) := by dsimp only [X₀]; positivity
  have hlogX_ge : L_min ≤ Real.log (X : ℝ) :=
    le_trans hX₀_log (Real.log_le_log hX₀_pos (by exact_mod_cast hX))
  have hlog1000 : 1000 ≤ Real.log (X : ℝ) := le_trans hLmin_ge1000 hlogX_ge
  have hlogX_pos : 0 < Real.log (X : ℝ) := by linarith only [hlog1000]
  have hX1 : 1 ≤ X := by
    have : (1 : ℝ) ≤ (X₀ : ℝ) := by dsimp only [X₀]; push_cast; linarith only [Nat.cast_nonneg (α := ℝ) ⌈Real.exp L_min⌉₊]
    have hX₀1 : 1 ≤ X₀ := by exact_mod_cast this
    omega
  set t : ℕ := ⌊c * Real.log (X : ℝ)⌋₊
  have hexp_dom : ∀ u : ℝ, (δ / 200) * Real.log (X : ℝ) ≤ u →
      34 * Real.exp (-u) ≤ 34 * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
    intro u hu
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [Real.rpow_neg hlogX_pos.le, ← one_div, Real.exp_neg, ← one_div]
    refine one_div_le_one_div_of_le (Real.rpow_pos_of_pos hlogX_pos _) ?_
    have hlog_le_rt : (A : ℝ) * Real.log (Real.log (X : ℝ)) ≤ u := by
      have hll : Real.log (Real.log (X : ℝ)) ≤ 2 * Real.sqrt (Real.log (X : ℝ)) := by
        have h1 : Real.log (Real.log (X : ℝ)) = 2 * Real.log (Real.sqrt (Real.log (X : ℝ))) := by
          rw [Real.log_sqrt hlogX_pos.le]; ring
        have h2 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hlogX_pos)
        linarith only [h1, h2]
      have hrt_ge : 400 * ((A + 1 : ℕ) : ℝ) / δ ≤ Real.sqrt (Real.log (X : ℝ)) := by
        have hLexp : L_exp ≤ Real.log (X : ℝ) := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hlogX_ge
        have h1 : (400 * ((A + 1 : ℕ) : ℝ) / δ) ^ (2 : ℕ) ≤ L_exp := by
          dsimp only [L_exp]
          apply pow_le_pow_left₀ (by positivity)
          have hA1 : (1 : ℝ) ≤ ((A + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ A + 1 by omega)
          nlinarith only [hA1, show (0 : ℝ) < 400 * ((A + 1 : ℕ) : ℝ) / δ by positivity]
        have h2 := Real.sqrt_le_sqrt (le_trans h1 hLexp)
        rwa [Real.sqrt_sq (by positivity)] at h2
      have hsq : Real.sqrt (Real.log (X : ℝ)) * Real.sqrt (Real.log (X : ℝ)) = Real.log (X : ℝ) :=
        Real.mul_self_sqrt hlogX_pos.le
      have hA_le : (A : ℝ) ≤ ((A + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ A
      have h1 : 400 * ((A + 1 : ℕ) : ℝ) ≤ Real.sqrt (Real.log (X : ℝ)) * δ := (div_le_iff₀ hδ0).mp hrt_ge
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg (Real.log (X : ℝ)))
      have h2' : 400 * ((A + 1 : ℕ) : ℝ) * Real.sqrt (Real.log (X : ℝ)) ≤ δ * Real.log (X : ℝ) := by
        have hrew : Real.sqrt (Real.log (X : ℝ)) * δ * Real.sqrt (Real.log (X : ℝ)) =
            δ * (Real.sqrt (Real.log (X : ℝ)) * Real.sqrt (Real.log (X : ℝ))) := by ring
        rw [hrew, hsq] at h2; exact h2
      have h3 : (A : ℝ) * (2 * Real.sqrt (Real.log (X : ℝ))) ≤ (δ / 200) * Real.log (X : ℝ) := by
        nlinarith only [h2', hA_le, Real.sqrt_nonneg (Real.log (X : ℝ))]
      have h4 := mul_le_mul_of_nonneg_left hll (Nat.cast_nonneg (α := ℝ) A)
      linarith only [h4, h3, hu]
    rw [Real.rpow_def_of_pos hlogX_pos]
    exact Real.exp_le_exp.mpr (by linarith only [hlog_le_rt])
  have hshells_ok := oddIcc_core_ratio_le_rpow_wh (X := X) (A := A) (η := η) hA hη0 hη1
    (max_le (by linarith only [hlog1000])
      (le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hlogX_ge))
  set K_sh : ℕ := ⌊(A : ℝ) * Real.log (Real.log (X : ℝ)) / Real.log 2⌋₊ + 1
  by_cases hc_zero : c = 0
  · have ht0 : t = 0 := by dsimp only [t]; rw [hc_zero, zero_mul, Nat.floor_zero]
    rw [ht0]
    have hcongr : probOddIcc X (fun n => Q (syracuseVals d (syracuseIter 0 n))) =
        probOddIcc X (fun n => Q (syracuseVals d n)) :=
      probOddIcc_congr X fun n _ => by simp [syracuseIter_zero]
    rw [hcongr]
    have hdy_each : ∀ k < K_sh,
        |probDyadicOddMod3 (X / 2 ^ k) 0 0 (fun n => Q (syracuseVals d n)) - syrTupleLaw d Q| ≤
          34 * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
      intro k hk
      obtain ⟨hlog_lo, _⟩ := hshells_ok.2 k hk
      have hhalf : (1 / 2 : ℝ) * Real.log (X : ℝ) ≤ Real.log ((X / 2 ^ k : ℕ) : ℝ) := by
        nlinarith only [hlog_lo, hη1, hlogX_pos]
      have hlogY400 : 400 ≤ Real.log ((X / 2 ^ k : ℕ) : ℝ) := by linarith only [hhalf, hlog1000]
      have hdY : d ≤ ⌊(1 / 5 : ℝ) * Real.log ((X / 2 ^ k : ℕ) : ℝ) / Real.log 2⌋₊ :=
        le_trans hd (Nat.floor_mono (div_le_div_of_nonneg_right (by nlinarith only [hhalf, hδ1, hlogX_pos]) log_two_pos_wh.le))
      have htb := tv_tuple_base_dyadicOddMod3 hlogY400 hdY (Nat.zero_le _) (0 : ZMod (3 ^ 0)) Q
      have hY_pos : (0 : ℝ) < ((X / 2 ^ k : ℕ) : ℝ) := by
        rcases Nat.eq_zero_or_pos (X / 2 ^ k) with h0 | hp
        · rw [h0] at hlogY400; simp at hlogY400; linarith
        · exact Nat.cast_pos.mpr hp
      have hrpow_eq : ((X / 2 ^ k : ℕ) : ℝ) ^ (-(1 / 100 : ℝ)) = Real.exp (-((1 / 100 : ℝ) * Real.log ((X / 2 ^ k : ℕ) : ℝ))) := by
        rw [Real.rpow_def_of_pos hY_pos]; congr 1; ring
      rw [hrpow_eq] at htb
      exact le_trans htb (hexp_dom _ (by nlinarith only [hhalf, hδ1, hlogX_pos]))
    have hlift := probOddIcc_sub_le_of_dyadic (K := K_sh) hX1 (fun n => Q (syracuseVals d n))
      (syrTupleLaw_nonneg d Q) (syrTupleLaw_le_one d Q) (by positivity) hdy_each
    have hcore := hshells_ok.1
    have hC_ge : 38 * (Real.log (X : ℝ)) ^ (-(A : ℝ)) ≤ C_blk * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hlogX_pos.le _)
      dsimp only [C_blk]; linarith only [mul_pos hC_dyn_pos (Real.rpow_pos_of_pos (by positivity : 0 < δ / 2) (-(A : ℝ)))]
    linarith only [hlift, hcore, hC_ge]
  · have hc_pos : 0 < c := lt_of_le_of_ne hc0 (Ne.symm hc_zero)
    have hρ_le_half : ρ ≤ c / 2 := by dsimp only [ρ]; simp only [hc_zero, ↓reduceIte]; exact min_le_right _ _
    have ht_ge : ρ * Real.log (X : ℝ) ≤ (t : ℝ) := by
      have hLsh : 2 / c ≤ Real.log (X : ℝ) := by
        have h1 : L_shift ≤ Real.log (X : ℝ) := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hlogX_ge
        simpa [L_shift, hc_zero] using h1
      have h1 : 1 ≤ (c / 2) * Real.log (X : ℝ) := by
        have := (div_le_iff₀ hc_pos).mp hLsh
        linarith only [this]
      have hfl := Nat.sub_one_lt_floor (c * Real.log (X : ℝ))
      dsimp only [t]
      nlinarith only [hρ_le_half, h1, hfl, hlogX_pos]
    set L_cur : ℝ := (δ / 2) * Real.log (X : ℝ)
    have hLcur_ge : L_0 ≤ L_cur := by
      have h1 : 2 * L_0 / δ ≤ Real.log (X : ℝ) :=
        le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hlogX_ge
      have := (div_le_iff₀ hδ0).mp h1
      dsimp only [L_cur]; linarith only [this]
    have hdy_each : ∀ k < K_sh,
        |probDyadicOddMod3 (X / 2 ^ k) 0 0 (fun n => Q (syracuseVals d (syracuseIter t n))) -
          syrTupleLaw d Q| ≤
          (C_dyn * (δ / 2) ^ (-(A : ℝ)) + 34) * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
      intro k hk
      obtain ⟨hlog_lo, hlog_hi⟩ := hshells_ok.2 k hk
      set Xk : ℕ := X / 2 ^ k
      have hhalf : (1 / 2 : ℝ) * Real.log (X : ℝ) ≤ Real.log (Xk : ℝ) := by nlinarith only [hlog_lo, hη1, hlogX_pos]
      have hlogXk_pos : 0 < Real.log (Xk : ℝ) := by linarith only [hhalf, hlog1000]
      have hslack : L_cur + D_A * Real.sqrt (Real.log (Xk : ℝ) * Real.log (Real.log (Xk : ℝ))) ≤
          Real.log (Xk : ℝ) - (t : ℝ) * Real.log (4 / 3 : ℝ) := by
        have ht_le : (t : ℝ) ≤ c * Real.log (X : ℝ) := Nat.floor_le (by positivity)
        have hrt_le : D_A * Real.sqrt (Real.log (Xk : ℝ) * Real.log (Real.log (Xk : ℝ))) ≤ (δ / 4) * Real.log (X : ℝ) := by
          have hll : Real.log (Real.log (X : ℝ)) ≤ 4 * (Real.log (X : ℝ)) ^ (1 / 4 : ℝ) := by
            have h1 : Real.log (Real.log (X : ℝ)) = 4 * Real.log ((Real.log (X : ℝ)) ^ (1 / 4 : ℝ)) := by
              rw [Real.log_rpow hlogX_pos]; ring
            linarith only [h1, Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hlogX_pos (1 / 4 : ℝ))]
          have hDA_le : 8 * D_A / δ ≤ (Real.log (X : ℝ)) ^ (1 / 4 : ℝ) := by
            have h1 : (8 * D_A / δ) ^ (4 : ℕ) ≤ Real.log (X : ℝ) :=
              le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hlogX_ge
            have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 4)
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h2; norm_num at h2; exact h2
          have hprod_le : Real.log (Xk : ℝ) * Real.log (Real.log (Xk : ℝ)) ≤
              Real.log (X : ℝ) * (4 * (Real.log (X : ℝ)) ^ (1 / 4 : ℝ)) :=
            mul_le_mul hlog_hi (le_trans (Real.log_le_log hlogXk_pos hlog_hi) hll)
              (Real.log_nonneg (by linarith only [hhalf, hlog1000])) hlogX_pos.le
          have hsq : Real.sqrt (Real.log (Xk : ℝ) * Real.log (Real.log (Xk : ℝ))) ≤ 2 * (Real.log (X : ℝ)) ^ (3 / 4 : ℝ) := by
            have h1 : Real.log (X : ℝ) * (4 * (Real.log (X : ℝ)) ^ (1 / 4 : ℝ)) ≤ (2 * (Real.log (X : ℝ)) ^ (3 / 4 : ℝ)) ^ 2 := by
              have hrpow_sq : ((Real.log (X : ℝ)) ^ (3 / 4 : ℝ)) ^ (2 : ℕ) = (Real.log (X : ℝ)) ^ (3 / 2 : ℝ) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul hlogX_pos.le]; norm_num
              rw [mul_pow, hrpow_sq]
              have h2 : Real.log (X : ℝ) * (Real.log (X : ℝ)) ^ (1 / 4 : ℝ) = (Real.log (X : ℝ)) ^ (5 / 4 : ℝ) := by
                calc Real.log (X : ℝ) * (Real.log (X : ℝ)) ^ (1 / 4 : ℝ)
                    = (Real.log (X : ℝ)) ^ (1 : ℝ) * (Real.log (X : ℝ)) ^ (1 / 4 : ℝ) := by rw [Real.rpow_one]
                  _ = (Real.log (X : ℝ)) ^ (5 / 4 : ℝ) := by rw [← Real.rpow_add hlogX_pos]; norm_num
              have h3 : (Real.log (X : ℝ)) ^ (5 / 4 : ℝ) ≤ (Real.log (X : ℝ)) ^ (3 / 2 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by linarith only [hlog1000]) (by norm_num)
              linarith only [h2, h3]
            have h2 := Real.sqrt_le_sqrt (le_trans hprod_le h1)
            rwa [Real.sqrt_sq (by positivity)] at h2
          have h3 : D_A * (2 * (Real.log (X : ℝ)) ^ (3 / 4 : ℝ)) ≤ (δ / 4) * Real.log (X : ℝ) := by
            have h4 : 8 * D_A ≤ (Real.log (X : ℝ)) ^ (1 / 4 : ℝ) * δ := (div_le_iff₀ hδ0).mp hDA_le
            have h5 := mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg hlogX_pos.le (3 / 4 : ℝ))
            have h6 : (Real.log (X : ℝ)) ^ (1 / 4 : ℝ) * (Real.log (X : ℝ)) ^ (3 / 4 : ℝ) = Real.log (X : ℝ) := by
              rw [← Real.rpow_add hlogX_pos]; norm_num
            have h5' : 8 * D_A * (Real.log (X : ℝ)) ^ (3 / 4 : ℝ) ≤ δ * Real.log (X : ℝ) := by
              have hrew : (Real.log (X : ℝ)) ^ (1 / 4 : ℝ) * δ * (Real.log (X : ℝ)) ^ (3 / 4 : ℝ) =
                  δ * ((Real.log (X : ℝ)) ^ (1 / 4 : ℝ) * (Real.log (X : ℝ)) ^ (3 / 4 : ℝ)) := by ring
              rw [hrew, h6] at h5; exact h5
            linarith only [h5']
          linarith only [mul_le_mul_of_nonneg_left hsq hD_A_pos.le, h3]
        have htl : (t : ℝ) * Real.log (4 / 3 : ℝ) ≤ (1 - δ) * Real.log (X : ℝ) := by
          have := mul_le_mul_of_nonneg_right ht_le log_four_thirds_pos_wh.le
          dsimp only [δ]; linarith only [this]
        dsimp only [L_cur, η] at hlog_lo ⊢
        nlinarith only [hlog_lo, htl, hrt_le, hδ0, hlogX_pos]
      have ht_Xk : t = 0 ∨ ρ * Real.log (Xk : ℝ) ≤ (t : ℝ) :=
        Or.inr (le_trans (mul_le_mul_of_nonneg_left hlog_hi hρ0.le) ht_ge)
      have hterm : ∀ (Y m' : ℕ) (Z' : ZMod (3 ^ m')) (_S : ℕ),
          L_cur ≤ Real.log (Y : ℝ) → Real.log (Y : ℝ) ≤ Real.log (Xk : ℝ) →
          m' ≤ ⌊Real.sqrt (min 1 (100 * ρ) * Real.log (Y : ℝ))⌋₊ →
          |probDyadicOddMod3 Y m' Z' (fun M => Q (syracuseVals d M)) - syrTupleLaw d Q| ≤
            34 * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
        intro Y m' Z' _ hY_lo _ hm'
        have hlogY400 : 400 ≤ Real.log (Y : ℝ) := le_trans hL_0_400 (le_trans hLcur_ge hY_lo)
        have hdY : d ≤ ⌊(1 / 5 : ℝ) * Real.log (Y : ℝ) / Real.log 2⌋₊ :=
          le_trans hd (Nat.floor_mono (div_le_div_of_nonneg_right (by dsimp only [L_cur] at hY_lo; linarith only [hY_lo]) log_two_pos_wh.le))
        have hm'Y : m' ≤ ⌊Real.sqrt (Real.log (Y : ℝ))⌋₊ :=
          le_trans hm' (Nat.floor_mono (Real.sqrt_le_sqrt (by
            have hmin : min 1 (100 * ρ) ≤ 1 := min_le_left _ _
            nlinarith only [hmin, hlogY400])))
        have htb := tv_tuple_base_dyadicOddMod3 hlogY400 hdY hm'Y Z' Q
        have hY_pos : (0 : ℝ) < (Y : ℝ) := by
          rcases Nat.eq_zero_or_pos Y with rfl | hp
          · simp at hlogY400; linarith
          · exact Nat.cast_pos.mpr hp
        have hrpow_eq : (Y : ℝ) ^ (-(1 / 100 : ℝ)) = Real.exp (-((1 / 100 : ℝ) * Real.log (Y : ℝ))) := by
          rw [Real.rpow_def_of_pos hY_pos]; congr 1; ring
        rw [hrpow_eq] at htb
        exact le_trans htb (hexp_dom _ (by dsimp only [L_cur] at hY_lo; linarith only [hY_lo]))
      have hres := hdyn hLcur_ge hslack ht_Xk (Nat.zero_le _) (0 : ZMod (3 ^ 0))
        (fun _ M => Q (syracuseVals d M)) (fun _ => syrTupleLaw d Q)
        (34 * (Real.log (X : ℝ)) ^ (-(A : ℝ)))
        (fun _ => ⟨syrTupleLaw_nonneg d Q, syrTupleLaw_le_one d Q⟩) (by positivity) hterm
      rw [syrSumExp_const t (syrTupleLaw_nonneg d Q) (syrTupleLaw_le_one d Q)] at hres
      have hLcur_pow : L_cur ^ (-(A : ℝ)) = (δ / 2) ^ (-(A : ℝ)) * (Real.log (X : ℝ)) ^ (-(A : ℝ)) := by
        dsimp only [L_cur]; rw [Real.mul_rpow (by positivity) hlogX_pos.le]
      rw [hLcur_pow] at hres
      linarith only [hres]
    have hlift := probOddIcc_sub_le_of_dyadic (K := K_sh) hX1
      (fun n => Q (syracuseVals d (syracuseIter t n)))
      (syrTupleLaw_nonneg d Q) (syrTupleLaw_le_one d Q) (by positivity) hdy_each
    have hcore := hshells_ok.1
    have hrpow_nn : 0 ≤ (Real.log (X : ℝ)) ^ (-(A : ℝ)) := Real.rpow_nonneg hlogX_pos.le _
    dsimp only [C_blk]
    linarith only [hlift, hcore, hrpow_nn]

private theorem tendsto_sqrt_mul_log_inv_sq {c' C_blk : ℝ} (hc'0 : 0 < c') :
    Filter.Tendsto (fun X : ℕ =>
      Real.sqrt (Real.pi * (⌊c' * Real.log (X : ℝ)⌋₊ : ℝ)) * (C_blk * (Real.log (X : ℝ)) ^ (-(2 : ℝ))))
      Filter.atTop (nhds 0) := by
  have hdom : Filter.Tendsto (fun X : ℕ =>
      (|C_blk| * Real.sqrt (Real.pi * c')) / (Real.log (X : ℝ)) ^ (3 / 2 : ℝ))
      Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 2)).comp
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  refine squeeze_zero_norm' ?_ hdom
  refine (Filter.eventually_ge_atTop 3).mono fun X hX => ?_
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
    abs_of_nonneg (Real.rpow_nonneg hlogX_pos.le _)]
  have hfl : (⌊c' * Real.log (X : ℝ)⌋₊ : ℝ) ≤ c' * Real.log (X : ℝ) := Nat.floor_le (by positivity)
  have hrt : Real.sqrt (Real.pi * (⌊c' * Real.log (X : ℝ)⌋₊ : ℝ)) ≤
      Real.sqrt (Real.pi * c') * (Real.log (X : ℝ)) ^ (1 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.mul_rpow (by positivity) hlogX_pos.le, mul_assoc]
    exact Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left hfl Real.pi_pos.le) (by norm_num)
  have hrpow : (Real.log (X : ℝ)) ^ (1 / 2 : ℝ) * (Real.log (X : ℝ)) ^ (-(2 : ℝ)) =
      1 / (Real.log (X : ℝ)) ^ (3 / 2 : ℝ) := by
    rw [← Real.rpow_add hlogX_pos, show (1 / 2 : ℝ) + -(2 : ℝ) = -(3 / 2 : ℝ) by norm_num,
      Real.rpow_neg hlogX_pos.le, one_div]
  calc Real.sqrt (Real.pi * (⌊c' * Real.log (X : ℝ)⌋₊ : ℝ)) * (|C_blk| * (Real.log (X : ℝ)) ^ (-(2 : ℝ)))
      ≤ (Real.sqrt (Real.pi * c') * (Real.log (X : ℝ)) ^ (1 / 2 : ℝ)) *
          (|C_blk| * (Real.log (X : ℝ)) ^ (-(2 : ℝ))) :=
        mul_le_mul_of_nonneg_right hrt (by positivity)
    _ = (|C_blk| * Real.sqrt (Real.pi * c')) * ((Real.log (X : ℝ)) ^ (1 / 2 : ℝ) * (Real.log (X : ℝ)) ^ (-(2 : ℝ))) := by ring
    _ = (|C_blk| * Real.sqrt (Real.pi * c')) / (Real.log (X : ℝ)) ^ (3 / 2 : ℝ) := by rw [hrpow, mul_one_div]

/-- **Theorem 4.9 (`syracuse_shifted_asc_survival_law_past_terras`) — Unconditional `4.82×`-Past-Terras
Shifted Ascending `1 / √(π m)` Survival Law on `oddIcc X`**:
For EVERY `0 ≤ c < 1 / Real.log (4 / 3)` and EVERY `0 < c' < (1 - c * Real.log (4 / 3)) / (10 * Real.log 2)`,
setting `t(X) = ⌊c * log X⌋₊` and `m(X) = ⌊c' * log X⌋₊`:
`√(π * m(X)) * probOddIcc X (fun n => (m(X) : ℕ∞) < syrAscFirstPass (syracuseIter t(X) n)) → 1`! -/
theorem syracuse_shifted_asc_survival_law_past_terras {c c' : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c < 1 / Real.log (4 / 3 : ℝ))
    (hc'0 : 0 < c') (hc'1 : c' < (1 - c * Real.log (4 / 3 : ℝ)) / (10 * Real.log 2)) :
    Filter.Tendsto
      (fun X : ℕ =>
        Real.sqrt (Real.pi * (⌊c' * Real.log (X : ℝ)⌋₊ : ℝ)) *
          probOddIcc X (fun n => (⌊c' * Real.log (X : ℝ)⌋₊ : ℕ∞) <
            syrAscFirstPass (syracuseIter ⌊c * Real.log (X : ℝ)⌋₊ n)))
      Filter.atTop (nhds 1) := by
  obtain ⟨C_blk, X₀, hC_pos, hX₀_log, htv⟩ := syr_shifted_tuple_tv_past_terras 2 (by decide) hc0 hc1
  have hmain : Filter.Tendsto
      (fun X : ℕ =>
        Real.sqrt (Real.pi * (⌊c' * Real.log (X : ℝ)⌋₊ : ℝ)) *
          centralBinomProb ⌊c' * Real.log (X : ℝ)⌋₊) Filter.atTop (nhds 1) :=
    tendsto_sqrt_mul_centralBinomProb.comp (tendsto_floor_mul_log_atTop hc'0)
  have herr : Filter.Tendsto
      (fun X : ℕ =>
        Real.sqrt (Real.pi * (⌊c' * Real.log (X : ℝ)⌋₊ : ℝ)) *
          (probOddIcc X (fun n => (⌊c' * Real.log (X : ℝ)⌋₊ : ℕ∞) <
              syrAscFirstPass (syracuseIter ⌊c * Real.log (X : ℝ)⌋₊ n)) -
            centralBinomProb ⌊c' * Real.log (X : ℝ)⌋₊)) Filter.atTop (nhds 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_sqrt_mul_log_inv_sq (C_blk := C_blk) hc'0)
    refine (Filter.eventually_ge_atTop X₀).mono fun X hX => ?_
    have hX₀_pos : (0 : ℝ) < (X₀ : ℝ) := by
      rcases Nat.eq_zero_or_pos X₀ with rfl | hp
      · simp at hX₀_log; linarith
      · exact Nat.cast_pos.mpr hp
    have hlogX_pos : 0 < Real.log (X : ℝ) := lt_of_lt_of_le (by linarith only [hX₀_log])
      (Real.log_le_log hX₀_pos (by exact_mod_cast hX))
    have hd_le : ⌊c' * Real.log (X : ℝ)⌋₊ ≤
        ⌊((1 - c * Real.log (4 / 3 : ℝ)) / 10 : ℝ) * Real.log (X : ℝ) / Real.log 2⌋₊ := by
      refine Nat.floor_mono ?_
      have h1 : c' * Real.log (X : ℝ) ≤ ((1 - c * Real.log (4 / 3 : ℝ)) / (10 * Real.log 2)) * Real.log (X : ℝ) :=
        mul_le_mul_of_nonneg_right hc'1.le hlogX_pos.le
      calc c' * Real.log (X : ℝ)
          ≤ ((1 - c * Real.log (4 / 3 : ℝ)) / (10 * Real.log 2)) * Real.log (X : ℝ) := h1
        _ = ((1 - c * Real.log (4 / 3 : ℝ)) / 10 : ℝ) * Real.log (X : ℝ) / Real.log 2 := by ring
    have hcongr : probOddIcc X (fun n => (⌊c' * Real.log (X : ℝ)⌋₊ : ℕ∞) <
          syrAscFirstPass (syracuseIter ⌊c * Real.log (X : ℝ)⌋₊ n)) =
        probOddIcc X (fun n => tupleAscSurvives ⌊c' * Real.log (X : ℝ)⌋₊
          (syracuseVals ⌊c' * Real.log (X : ℝ)⌋₊ (syracuseIter ⌊c * Real.log (X : ℝ)⌋₊ n))) :=
      probOddIcc_congr X fun n _ => lt_syrAscFirstPass_iff _ _
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), hcongr, ← syrTupleLaw_ascSurvives]
    have hbound := htv hX hd_le (tupleAscSurvives ⌊c' * Real.log (X : ℝ)⌋₊)
    rw [Nat.cast_ofNat] at hbound
    exact mul_le_mul_of_nonneg_left hbound (Real.sqrt_nonneg _)
  have hsum := hmain.add herr
  rw [add_zero] at hsum
  exact hsum.congr fun X => by ring

/-- **Theorem 4.10 (`syracuse_shifted_desc_survival_law_past_terras`) — Unconditional `4.82×`-Past-Terras
Shifted Descending `2 / √(π m)` Survival Law on `oddIcc X`**:
For EVERY `0 ≤ c < 1 / Real.log (4 / 3)` and EVERY `0 < c' < (1 - c * Real.log (4 / 3)) / (10 * Real.log 2)`,
setting `t(X) = ⌊c * log X⌋₊` and `m(X) = ⌊c' * log X⌋₊`:
`√(π * m(X)) * probOddIcc X (fun n => (m(X) : ℕ∞) < syrDescFirstPass (syracuseIter t(X) n)) → 2`! -/
theorem syracuse_shifted_desc_survival_law_past_terras {c c' : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c < 1 / Real.log (4 / 3 : ℝ))
    (hc'0 : 0 < c') (hc'1 : c' < (1 - c * Real.log (4 / 3 : ℝ)) / (10 * Real.log 2)) :
    Filter.Tendsto
      (fun X : ℕ =>
        Real.sqrt (Real.pi * (⌊c' * Real.log (X : ℝ)⌋₊ : ℝ)) *
          probOddIcc X (fun n => (⌊c' * Real.log (X : ℝ)⌋₊ : ℕ∞) <
            syrDescFirstPass (syracuseIter ⌊c * Real.log (X : ℝ)⌋₊ n)))
      Filter.atTop (nhds 2) := by
  obtain ⟨C_blk, X₀, hC_pos, hX₀_log, htv⟩ := syr_shifted_tuple_tv_past_terras 2 (by decide) hc0 hc1
  have hmain : Filter.Tendsto
      (fun X : ℕ =>
        Real.sqrt (Real.pi * (⌊c' * Real.log (X : ℝ)⌋₊ : ℝ)) *
          (2 * centralBinomProb (⌊c' * Real.log (X : ℝ)⌋₊ + 1))) Filter.atTop (nhds 2) :=
    tendsto_sqrt_mul_two_centralBinomProb_succ.comp (tendsto_floor_mul_log_atTop hc'0)
  have herr : Filter.Tendsto
      (fun X : ℕ =>
        Real.sqrt (Real.pi * (⌊c' * Real.log (X : ℝ)⌋₊ : ℝ)) *
          (probOddIcc X (fun n => (⌊c' * Real.log (X : ℝ)⌋₊ : ℕ∞) <
              syrDescFirstPass (syracuseIter ⌊c * Real.log (X : ℝ)⌋₊ n)) -
            2 * centralBinomProb (⌊c' * Real.log (X : ℝ)⌋₊ + 1))) Filter.atTop (nhds 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_sqrt_mul_log_inv_sq (C_blk := C_blk) hc'0)
    refine (Filter.eventually_ge_atTop X₀).mono fun X hX => ?_
    have hX₀_pos : (0 : ℝ) < (X₀ : ℝ) := by
      rcases Nat.eq_zero_or_pos X₀ with rfl | hp
      · simp at hX₀_log; linarith
      · exact Nat.cast_pos.mpr hp
    have hlogX_pos : 0 < Real.log (X : ℝ) := lt_of_lt_of_le (by linarith only [hX₀_log])
      (Real.log_le_log hX₀_pos (by exact_mod_cast hX))
    have hd_le : ⌊c' * Real.log (X : ℝ)⌋₊ ≤
        ⌊((1 - c * Real.log (4 / 3 : ℝ)) / 10 : ℝ) * Real.log (X : ℝ) / Real.log 2⌋₊ := by
      refine Nat.floor_mono ?_
      have h1 : c' * Real.log (X : ℝ) ≤ ((1 - c * Real.log (4 / 3 : ℝ)) / (10 * Real.log 2)) * Real.log (X : ℝ) :=
        mul_le_mul_of_nonneg_right hc'1.le hlogX_pos.le
      calc c' * Real.log (X : ℝ)
          ≤ ((1 - c * Real.log (4 / 3 : ℝ)) / (10 * Real.log 2)) * Real.log (X : ℝ) := h1
        _ = ((1 - c * Real.log (4 / 3 : ℝ)) / 10 : ℝ) * Real.log (X : ℝ) / Real.log 2 := by ring
    have hcongr : probOddIcc X (fun n => (⌊c' * Real.log (X : ℝ)⌋₊ : ℕ∞) <
          syrDescFirstPass (syracuseIter ⌊c * Real.log (X : ℝ)⌋₊ n)) =
        probOddIcc X (fun n => tupleDescSurvives ⌊c' * Real.log (X : ℝ)⌋₊
          (syracuseVals ⌊c' * Real.log (X : ℝ)⌋₊ (syracuseIter ⌊c * Real.log (X : ℝ)⌋₊ n))) :=
      probOddIcc_congr X fun n _ => lt_syrDescFirstPass_iff _ _
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), hcongr,
      ← syrTupleLaw_descSurvives_eq_two_central]
    have hbound := htv hX hd_le (tupleDescSurvives ⌊c' * Real.log (X : ℝ)⌋₊)
    rw [Nat.cast_ofNat] at hbound
    exact mul_le_mul_of_nonneg_left hbound (Real.sqrt_nonneg _)
  have hsum := hmain.add herr
  rw [add_zero] at hsum
  exact hsum.congr fun X => by ring

/-- **Theorem 4.11 (`syracuse_shifted_spitzer_asymmetry_past_terras`) — Unconditional `4.82×`-Past-Terras
Exact `2×` Spitzer Asymmetry Ratio on `oddIcc X`**:
For EVERY `0 ≤ c < 1 / Real.log (4 / 3)` and EVERY `0 < c' < (1 - c * Real.log (4 / 3)) / (10 * Real.log 2)`,
setting `t(X) = ⌊c * log X⌋₊` and `m(X) = ⌊c' * log X⌋₊`:
`probOddIcc X (m(X) < syrDescFirstPass (syracuseIter t(X) n)) / probOddIcc X (m(X) < syrAscFirstPass (syracuseIter t(X) n)) → 2`! -/
theorem syracuse_shifted_spitzer_asymmetry_past_terras {c c' : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c < 1 / Real.log (4 / 3 : ℝ))
    (hc'0 : 0 < c') (hc'1 : c' < (1 - c * Real.log (4 / 3 : ℝ)) / (10 * Real.log 2)) :
    Filter.Tendsto
      (fun X : ℕ =>
        probOddIcc X (fun n => (⌊c' * Real.log (X : ℝ)⌋₊ : ℕ∞) <
            syrDescFirstPass (syracuseIter ⌊c * Real.log (X : ℝ)⌋₊ n)) /
          probOddIcc X (fun n => (⌊c' * Real.log (X : ℝ)⌋₊ : ℕ∞) <
            syrAscFirstPass (syracuseIter ⌊c * Real.log (X : ℝ)⌋₊ n)))
      Filter.atTop (nhds 2) := by
  have hnum := syracuse_shifted_desc_survival_law_past_terras hc0 hc1 hc'0 hc'1
  have hden := syracuse_shifted_asc_survival_law_past_terras hc0 hc1 hc'0 hc'1
  have hdiv : Filter.Tendsto
      (fun X : ℕ =>
        (Real.sqrt (Real.pi * (⌊c' * Real.log (X : ℝ)⌋₊ : ℝ)) *
          probOddIcc X (fun n => (⌊c' * Real.log (X : ℝ)⌋₊ : ℕ∞) <
            syrDescFirstPass (syracuseIter ⌊c * Real.log (X : ℝ)⌋₊ n))) /
        (Real.sqrt (Real.pi * (⌊c' * Real.log (X : ℝ)⌋₊ : ℝ)) *
          probOddIcc X (fun n => (⌊c' * Real.log (X : ℝ)⌋₊ : ℕ∞) <
            syrAscFirstPass (syracuseIter ⌊c * Real.log (X : ℝ)⌋₊ n))))
      Filter.atTop (nhds 2) := by
    have h := hnum.div hden one_ne_zero
    rwa [div_one] at h
  refine hdiv.congr' ?_
  have hm1 : ∀ᶠ X : ℕ in Filter.atTop, 1 ≤ ⌊c' * Real.log (X : ℝ)⌋₊ :=
    (tendsto_floor_mul_log_atTop hc'0).eventually (Filter.eventually_ge_atTop 1)
  refine hm1.mono fun X hm => ?_
  have hrt_ne : Real.sqrt (Real.pi * (⌊c' * Real.log (X : ℝ)⌋₊ : ℝ)) ≠ 0 :=
    (Real.sqrt_pos.mpr (mul_pos Real.pi_pos (Nat.cast_pos.mpr hm))).ne'
  exact mul_div_mul_left _ _ hrt_ne

/-- **Theorem 4.12 (`syracuse_shifted_catalan_and_overshoot_past_terras`) — Unconditional `4.82×`-Past-Terras
Shifted Dual Catalan & Memoryless Overshoot Laws on `oddIcc X`**:
For EVERY `0 ≤ c < 1 / Real.log (4 / 3)` (`t(X) = ⌊c * log X⌋₊`) and EVERY fixed `m ≥ 1, r ≥ 1`:
1. `probOddIcc X (syrAscFirstPass (syracuseIter t(X) n) = m) → catalanNum (m - 1) / 2^(2 * m - 1)`,
2. `probOddIcc X (syrDescFirstPass (syracuseIter t(X) n) = m) → catalanNum m / 2^(2 * m)`,
3. `probOddIcc X (syrDescFirstPass (syracuseIter t(X) n) = m ∧ syrDescOvershoot (syracuseIter t(X) n) = r) → (catalanNum m / 2^(2 * m)) * 2^(-r)`! -/
theorem syracuse_shifted_catalan_and_overshoot_past_terras {c : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c < 1 / Real.log (4 / 3 : ℝ)) {m r : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r) :
    Filter.Tendsto
      (fun X : ℕ => probOddIcc X (fun n => syrAscFirstPass (syracuseIter ⌊c * Real.log (X : ℝ)⌋₊ n) = (m : ℕ∞)))
      Filter.atTop (nhds ((catalanNum (m - 1) : ℝ) / (2 : ℝ) ^ (2 * m - 1))) ∧
    Filter.Tendsto
      (fun X : ℕ => probOddIcc X (fun n => syrDescFirstPass (syracuseIter ⌊c * Real.log (X : ℝ)⌋₊ n) = (m : ℕ∞)))
      Filter.atTop (nhds ((catalanNum m : ℝ) / (2 : ℝ) ^ (2 * m))) ∧
    Filter.Tendsto
      (fun X : ℕ => probOddIcc X (fun n =>
        syrDescFirstPass (syracuseIter ⌊c * Real.log (X : ℝ)⌋₊ n) = (m : ℕ∞) ∧
        syrDescOvershoot (syracuseIter ⌊c * Real.log (X : ℝ)⌋₊ n) = r))
      Filter.atTop (nhds (((catalanNum m : ℝ) / (2 : ℝ) ^ (2 * m)) * (2 : ℝ) ^ (-(r : ℤ)))) := by
  obtain ⟨C_blk, X₀, _, _, htv⟩ := syr_shifted_tuple_tv_past_terras 1 le_rfl hc0 hc1
  set δ : ℝ := 1 - c * Real.log (4 / 3 : ℝ)
  have hδ0 : 0 < δ := by
    dsimp only [δ]; have := (lt_div_iff₀ log_four_thirds_pos_wh).mp hc1; linarith only [this]
  have hm_ev : ∀ᶠ X : ℕ in Filter.atTop, m ≤ ⌊(δ / 10 : ℝ) * Real.log (X : ℝ) / Real.log 2⌋₊ := by
    have hfl := tendsto_floor_mul_log_atTop (c := δ / (10 * Real.log 2)) (by positivity [log_two_pos_wh])
    have hev := hfl.eventually (Filter.eventually_ge_atTop m)
    refine hev.mono fun X hX => ?_
    have heq : (δ / (10 * Real.log 2)) * Real.log (X : ℝ) = (δ / 10 : ℝ) * Real.log (X : ℝ) / Real.log 2 := by ring
    rwa [heq] at hX
  have h0 : Filter.Tendsto (fun X : ℕ => C_blk * (Real.log (X : ℝ)) ^ (-(1 : ℝ))) Filter.atTop (nhds 0) := by
    have hlog_inv : Filter.Tendsto (fun X : ℕ => (Real.log (X : ℝ)) ^ (-(1 : ℝ))) Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun X : ℕ => (1 : ℝ) / Real.log (X : ℝ)) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
      refine h1.congr' ((Filter.eventually_ge_atTop 3).mono fun X hX => ?_)
      dsimp only
      have hpos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
      rw [Real.rpow_neg hpos.le, Real.rpow_one, one_div]
    have h := hlog_inv.const_mul C_blk
    rwa [mul_zero] at h
  have hhelper : ∀ (P : ℕ → Prop) (Q : List ℕ → Prop),
      (∀ n : ℕ, P n ↔ Q (syracuseVals m n)) →
      Filter.Tendsto (fun X : ℕ => probOddIcc X (fun n => P (syracuseIter ⌊c * Real.log (X : ℝ)⌋₊ n)))
        Filter.atTop (nhds (syrTupleLaw m Q)) := by
    intro P Q hPQ
    have hdiff : Filter.Tendsto (fun X : ℕ =>
        probOddIcc X (fun n => P (syracuseIter ⌊c * Real.log (X : ℝ)⌋₊ n)) - syrTupleLaw m Q)
        Filter.atTop (nhds 0) := by
      refine squeeze_zero_norm' ?_ h0
      refine ((Filter.eventually_ge_atTop X₀).and hm_ev).mono fun X ⟨hX, hmX⟩ => ?_
      rw [Real.norm_eq_abs, probOddIcc_congr X (fun n _ => hPQ _)]
      have h := htv hX hmX Q
      rwa [Nat.cast_one] at h
    have hadd := hdiff.add_const (syrTupleLaw m Q)
    rw [zero_add] at hadd
    exact hadd.congr fun X => by ring
  refine ⟨?_, ?_, ?_⟩
  · rw [← syrTupleLaw_ascFirstPassEq hm]
    exact hhelper (fun n => syrAscFirstPass n = (m : ℕ∞)) (tupleAscFirstPassEq m)
      (fun n => syrAscFirstPass_eq_iff hm n)
  · rw [← syrTupleLaw_descFirstPassEq hm]
    exact hhelper (fun n => syrDescFirstPass n = (m : ℕ∞)) (tupleDescFirstPassEq m)
      (fun n => syrDescFirstPass_eq_iff hm n)
  · rw [← syrTupleLaw_descFirstPassEq hm, ← syrTupleLaw_descFirstPassAndOvershoot hm hr]
    exact hhelper (fun n => syrDescFirstPass n = (m : ℕ∞) ∧ syrDescOvershoot n = r)
      (tupleDescFirstPassAndOvershoot m r)
      (fun n => syrDescFirstPass_and_overshoot_iff hm hr n)

/-- **Theorem 4.13 (`syracuse_survival_decay_past_terras`) — Unconditional `4.82×`-Past-Terras `t = 0`
`O(1 / √N)` Survival Decay on `oddIcc X`**:
For EVERY `0 < c < 1 / Real.log (4 / 3)` and `N(X) = ⌊c * Real.log X⌋₊`, BOTH ascending and descending
survival probabilities on `oddIcc X` vanish at rate `O(1 / √(N(X)))` (`→ 0`)! -/
theorem syracuse_survival_decay_past_terras {c : ℝ}
    (hc0 : 0 < c) (_hc1 : c < 1 / Real.log (4 / 3 : ℝ)) :
    Filter.Tendsto (fun X : ℕ => probOddIcc X (fun n => (⌊c * Real.log (X : ℝ)⌋₊ : ℕ∞) < syrAscFirstPass n))
      Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun X : ℕ => probOddIcc X (fun n => (⌊c * Real.log (X : ℝ)⌋₊ : ℕ∞) < syrDescFirstPass n))
      Filter.atTop (nhds 0) := by
  set c₀ : ℝ := min c (1 / (4 * Real.log 2))
  have hc₀_pos : 0 < c₀ := lt_min hc0 (by positivity [log_two_pos_wh])
  have hc₀_le : c₀ ≤ c := min_le_left _ _
  have hc₀_lt : c₀ < 1 / (2 * Real.log 2) := by
    have h1 : c₀ ≤ 1 / (4 * Real.log 2) := min_le_right _ _
    have h2 : 1 / (4 * Real.log 2) < 1 / (2 * Real.log 2) :=
      one_div_lt_one_div_of_lt (by positivity [log_two_pos_wh]) (by linarith only [log_two_pos_wh])
    exact lt_of_le_of_lt h1 h2
  have hrt_inv : Filter.Tendsto (fun X : ℕ => 1 / Real.sqrt (Real.pi * (⌊c₀ * Real.log (X : ℝ)⌋₊ : ℝ)))
      Filter.atTop (nhds 0) := by
    refine tendsto_const_nhds.div_atTop ?_
    exact (Real.tendsto_sqrt_atTop.comp
      (Filter.Tendsto.const_mul_atTop Real.pi_pos
        (tendsto_natCast_atTop_atTop.comp (tendsto_floor_mul_log_atTop hc₀_pos))))
  have hN0_le : ∀ᶠ X : ℕ in Filter.atTop, 1 ≤ ⌊c₀ * Real.log (X : ℝ)⌋₊ ∧
      ⌊c₀ * Real.log (X : ℝ)⌋₊ ≤ ⌊c * Real.log (X : ℝ)⌋₊ := by
    have h1 := (tendsto_floor_mul_log_atTop hc₀_pos).eventually (Filter.eventually_ge_atTop 1)
    refine (h1.and (Filter.eventually_ge_atTop 2)).mono fun X ⟨hge1, hX2⟩ => ⟨hge1, ?_⟩
    have hlog : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ X by omega))
    exact Nat.floor_mono (mul_le_mul_of_nonneg_right hc₀_le hlog)
  constructor
  · have hlim0 : Filter.Tendsto (fun X : ℕ =>
        probOddIcc X (fun n => (⌊c₀ * Real.log (X : ℝ)⌋₊ : ℕ∞) < syrAscFirstPass n)) Filter.atTop (nhds 0) := by
      have hmul := (tendsto_sqrt_mul_probOddIcc_syrAscFirstPass_gt hc₀_pos hc₀_lt).mul hrt_inv
      rw [mul_zero] at hmul
      refine hmul.congr' (hN0_le.mono fun X ⟨hge1, _⟩ => ?_)
      have hne : Real.sqrt (Real.pi * (⌊c₀ * Real.log (X : ℝ)⌋₊ : ℝ)) ≠ 0 :=
        (Real.sqrt_pos.mpr (mul_pos Real.pi_pos (Nat.cast_pos.mpr hge1))).ne'
      field_simp [hne]
    refine squeeze_zero' ((Filter.eventually_ge_atTop 1).mono fun X _ => probOddIcc_nonneg X _) ?_ hlim0
    refine hN0_le.mono fun X ⟨_, hle⟩ => probOddIcc_mono X fun n _ hlt => lt_of_le_of_lt (Nat.cast_le.mpr hle) hlt
  · have hlim0 : Filter.Tendsto (fun X : ℕ =>
        probOddIcc X (fun n => (⌊c₀ * Real.log (X : ℝ)⌋₊ : ℕ∞) < syrDescFirstPass n)) Filter.atTop (nhds 0) := by
      have hmul := (tendsto_sqrt_mul_probOddIcc_syrDescFirstPass_gt hc₀_pos hc₀_lt).mul hrt_inv
      rw [mul_zero] at hmul
      refine hmul.congr' (hN0_le.mono fun X ⟨hge1, _⟩ => ?_)
      have hne : Real.sqrt (Real.pi * (⌊c₀ * Real.log (X : ℝ)⌋₊ : ℝ)) ≠ 0 :=
        (Real.sqrt_pos.mpr (mul_pos Real.pi_pos (Nat.cast_pos.mpr hge1))).ne'
      field_simp [hne]
    refine squeeze_zero' ((Filter.eventually_ge_atTop 1).mono fun X _ => probOddIcc_nonneg X _) ?_ hlim0
    refine hN0_le.mono fun X ⟨_, hle⟩ => probOddIcc_mono X fun n _ hlt => lt_of_le_of_lt (Nat.cast_le.mpr hle) hlt

end OddIccTransportAndSpitzerAsymmetry

/-! ## Part 5: Master Capstone — Syracuse Wiener–Hopf Factorization & Spitzer Ladder Theory -/

section SyracuseWienerHopfMaster

/-- **Master Capstone (`syracuse_wiener_hopf_and_spitzer_ladder_master`)**:
Unifies all five layers of the Syracuse Wiener–Hopf & Spitzer Ladder Theory in one unconditional statement:
1. **Exact Dual Catalan First-Passage Laws & Exact `2×` Spitzer Asymmetry**:
   `ℙ(τ_+ = n) = C_{n-1} / 2^(2n - 1)`, `ℙ(τ_- = n) = C_n / 2^(2n)`,
   `ℙ(τ_- > N) / ℙ(τ_+ > N) = (2N + 1) / (N + 1) → 2`.
2. **Exact Rational Wiener–Hopf Factorization & PGF Convergence**:
   `2 - s z - z⁻¹ = (1 - G_+(s) z) (1 + √(1 - s) - z⁻¹)`,
   three-factor Spitzer–Wiener–Hopf decomposition, and exact finite-sum PGF convergence.
3. **Exact Memoryless Descending Ladder Height (`H_- ~ Geom(1/2)`, `𝔼[H_-] = 2`) & Higher-Level Ballot Maximum Law**:
   `ℙ(τ_- = n ∧ H_- = r) = ℙ(τ_- = n) · 2^(-r)`, `∑_{r=1}^R r 2^(-r) → 2`, and exact `M_k ≥ r` ballot sum.
4. **Exact Zero-Error `2`-Adic Cylinder Realization on Odd Collatz Integers**:
   Exact zero-error identities on `OddRes(2m)`, `OddRes(2N + 1)`, `OddRes(2m + r + 1)`, and `OddRes(2m - r + 1)`.
5. **Unconditional `oddIcc X` Transport (Fixed-`m`, Sharp Full-Terras `c < 1/(2 log 2)`, and `4.82×`-Past-Terras `c < 1/log(4/3)`)**:
   Exact fixed-`m` / fixed-`(m, r)` limits, sharp full-Terras `1/√(π N)`, `2/√(π N)`, and `2×` Spitzer ratio,
   AND full `4.82×`-past-Terras shifted-start `1/√(π m)`, `2/√(π m)`, `2×` Spitzer ratio, and Catalan/overshoot limits! -/
theorem syracuse_wiener_hopf_and_spitzer_ladder_master :
    -- (1) Dual Catalan First-Passage Laws & Exact `2×` Spitzer Asymmetry
    ((∀ {n : ℕ}, 1 ≤ n →
        syrTupleLaw n (tupleAscFirstPassEq n) = (catalanNum (n - 1) : ℝ) / (2 : ℝ) ^ (2 * n - 1) ∧
        syrTupleLaw n (tupleDescFirstPassEq n) = (catalanNum n : ℝ) / (2 : ℝ) ^ (2 * n)) ∧
      (∀ N : ℕ,
        syrTupleLaw N (tupleDescSurvives N) / syrTupleLaw N (tupleAscSurvives N) =
          ((2 * N + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ)) ∧
      Filter.Tendsto (fun N : ℕ => syrTupleLaw N (tupleDescSurvives N) / syrTupleLaw N (tupleAscSurvives N))
        Filter.atTop (nhds 2)) ∧
    -- (2) Rational Wiener–Hopf Factorization & Exact PGF Convergence
    ((∀ {s z : ℝ}, s ≤ 1 → z ≠ 0 →
        2 - s * z - z⁻¹ = (1 - syrAscPGF s * z) * (1 + Real.sqrt (1 - s) - z⁻¹)) ∧
      (∀ {s z : ℝ}, 0 < s → s ≤ 1 → z ≠ 0 → 2 * z - 1 ≠ 0 →
        1 - s * (z / (2 - z⁻¹)) =
          (1 - syrAscPGF s * z) * (1 - syrZeroAtomPGF s) * (1 - syrDescPGF s * (z⁻¹ / (2 - z⁻¹)))) ∧
      (∀ {s : ℝ}, 0 ≤ s → s ≤ 1 →
        Filter.Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, syrTupleLaw n (tupleAscFirstPassEq n) * s ^ n)
          Filter.atTop (nhds (syrAscPGF s))) ∧
      (∀ {s : ℝ}, 0 < s → s ≤ 1 →
        Filter.Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, syrTupleLaw n (tupleDescFirstPassEq n) * s ^ n)
          Filter.atTop (nhds (syrDescPGF s)))) ∧
    -- (3) Memoryless Descending Ladder Height (`H_- ~ Geom(1/2)`, `𝔼[H_-] = 2`) & Higher-Level Ballot Maximum Law
    ((∀ {n r : ℕ}, 1 ≤ n → 1 ≤ r →
        syrTupleLaw n (tupleDescFirstPassAndOvershoot n r) =
          syrTupleLaw n (tupleDescFirstPassEq n) * (2 : ℝ) ^ (-(r : ℤ))) ∧
      Filter.Tendsto (fun R : ℕ => ∑ r ∈ Finset.Icc 1 R, (r : ℝ) * (2 : ℝ) ^ (-(r : ℤ)))
        Filter.atTop (nhds 2) ∧
      (∀ {r m : ℕ}, 1 ≤ r → r ≤ m →
        syrTupleLaw m (tupleLevelFirstPassEq r m) =
          ((r : ℝ) / ((2 * m - r : ℕ) : ℝ)) * (Nat.choose (2 * m - r) m : ℝ) / (2 : ℝ) ^ (2 * m - r)) ∧
      (∀ {r k : ℕ}, 1 ≤ r →
        syrTupleLaw k (fun u => (r : ℤ) ≤ tupleMaxExcursion k u) =
          ∑ n ∈ Finset.Icc r k, syrTupleLaw n (tupleLevelFirstPassEq r n))) ∧
    -- (4) Exact Zero-Error `2`-Adic Cylinder Realization on Odd Collatz Integers
    ((∀ {m : ℕ}, 1 ≤ m →
        oddResProb (2 * m - 1) (fun n => syrAscFirstPass n = (m : ℕ∞)) =
          (catalanNum (m - 1) : ℝ) / (2 : ℝ) ^ (2 * m - 1) ∧
        oddResProb (2 * m) (fun n => syrDescFirstPass n = (m : ℕ∞)) =
          (catalanNum m : ℝ) / (2 : ℝ) ^ (2 * m)) ∧
      (∀ {m r : ℕ}, 1 ≤ m → 1 ≤ r →
        oddResProb (2 * m + r) (fun n => syrDescFirstPass n = (m : ℕ∞) ∧ syrDescOvershoot n = r) =
          ((catalanNum m : ℝ) / (2 : ℝ) ^ (2 * m)) * (2 : ℝ) ^ (-(r : ℤ))) ∧
      (∀ N : ℕ,
        oddResProb (2 * N) (fun n => (N : ℕ∞) < syrAscFirstPass n) = centralBinomProb N ∧
        oddResProb (2 * N) (fun n => (N : ℕ∞) < syrDescFirstPass n) = 2 * centralBinomProb (N + 1) ∧
        oddResProb (2 * N) (fun n => (N : ℕ∞) < syrDescFirstPass n) /
          oddResProb (2 * N) (fun n => (N : ℕ∞) < syrAscFirstPass n) =
          (2 * (N : ℝ) + 1) / ((N : ℝ) + 1))) ∧
    -- (5) Unconditional `oddIcc X` Transport: Fixed-`m`, Sharp Full-Terras, & `4.82×`-Past-Terras
    ((∀ {m r : ℕ}, 1 ≤ m → 1 ≤ r →
        Filter.Tendsto (fun X : ℕ => probOddIcc X (fun n => syrAscFirstPass n = (m : ℕ∞)))
          Filter.atTop (nhds ((catalanNum (m - 1) : ℝ) / (2 : ℝ) ^ (2 * m - 1))) ∧
        Filter.Tendsto (fun X : ℕ => probOddIcc X (fun n => syrDescFirstPass n = (m : ℕ∞)))
          Filter.atTop (nhds ((catalanNum m : ℝ) / (2 : ℝ) ^ (2 * m))) ∧
        Filter.Tendsto (fun X : ℕ => probOddIcc X (fun n => syrDescFirstPass n = (m : ℕ∞) ∧ syrDescOvershoot n = r))
          Filter.atTop (nhds (((catalanNum m : ℝ) / (2 : ℝ) ^ (2 * m)) * (2 : ℝ) ^ (-(r : ℤ))))) ∧
      (∀ {c : ℝ}, 0 < c → c < 1 / (2 * Real.log 2) →
        Filter.Tendsto
          (fun X : ℕ => Real.sqrt (Real.pi * (⌊c * Real.log (X : ℝ)⌋₊ : ℝ)) *
            probOddIcc X (fun n => (⌊c * Real.log (X : ℝ)⌋₊ : ℕ∞) < syrAscFirstPass n))
          Filter.atTop (nhds 1) ∧
        Filter.Tendsto
          (fun X : ℕ => Real.sqrt (Real.pi * (⌊c * Real.log (X : ℝ)⌋₊ : ℝ)) *
            probOddIcc X (fun n => (⌊c * Real.log (X : ℝ)⌋₊ : ℕ∞) < syrDescFirstPass n))
          Filter.atTop (nhds 2) ∧
        Filter.Tendsto
          (fun X : ℕ =>
            probOddIcc X (fun n => (⌊c * Real.log (X : ℝ)⌋₊ : ℕ∞) < syrDescFirstPass n) /
              probOddIcc X (fun n => (⌊c * Real.log (X : ℝ)⌋₊ : ℕ∞) < syrAscFirstPass n))
          Filter.atTop (nhds 2)) ∧
      (∀ {c c' : ℝ}, 0 ≤ c → c < 1 / Real.log (4 / 3 : ℝ) →
        0 < c' → c' < (1 - c * Real.log (4 / 3 : ℝ)) / (10 * Real.log 2) →
        Filter.Tendsto
          (fun X : ℕ => Real.sqrt (Real.pi * (⌊c' * Real.log (X : ℝ)⌋₊ : ℝ)) *
            probOddIcc X (fun n => (⌊c' * Real.log (X : ℝ)⌋₊ : ℕ∞) <
              syrAscFirstPass (syracuseIter ⌊c * Real.log (X : ℝ)⌋₊ n)))
          Filter.atTop (nhds 1) ∧
        Filter.Tendsto
          (fun X : ℕ => Real.sqrt (Real.pi * (⌊c' * Real.log (X : ℝ)⌋₊ : ℝ)) *
            probOddIcc X (fun n => (⌊c' * Real.log (X : ℝ)⌋₊ : ℕ∞) <
              syrDescFirstPass (syracuseIter ⌊c * Real.log (X : ℝ)⌋₊ n)))
          Filter.atTop (nhds 2) ∧
        Filter.Tendsto
          (fun X : ℕ =>
            probOddIcc X (fun n => (⌊c' * Real.log (X : ℝ)⌋₊ : ℕ∞) <
                syrDescFirstPass (syracuseIter ⌊c * Real.log (X : ℝ)⌋₊ n)) /
              probOddIcc X (fun n => (⌊c' * Real.log (X : ℝ)⌋₊ : ℕ∞) <
                syrAscFirstPass (syracuseIter ⌊c * Real.log (X : ℝ)⌋₊ n)))
          Filter.atTop (nhds 2))) := by
  refine ⟨⟨fun hn => ⟨syrTupleLaw_ascFirstPassEq hn, syrTupleLaw_descFirstPassEq hn⟩,
      fun N => (spitzer_asymmetry_exact.2.2.2.2.1 N).1,
      spitzer_asymmetry_exact.2.2.2.2.2⟩,
    ⟨fun hs1 hz => wiener_hopf_poly_factorization hs1 hz,
      fun hs0 hs1 hz h2z => wiener_hopf_spitzer_three_factor hs0 hs1 hz h2z,
      fun hs0 hs1 => tendsto_syrAscPGF_prefix hs0 hs1,
      fun hs0 hs1 => tendsto_syrDescPGF_prefix hs0 hs1⟩,
    ⟨fun hn hr => syrTupleLaw_descFirstPassAndOvershoot hn hr,
      tendsto_geom_overshoot_mean,
      fun hr hrm => syrTupleLaw_levelFirstPassEq hr hrm,
      fun hr => syrTupleLaw_maxExcursion_ge hr⟩,
    ⟨fun hm => ⟨oddResProb_syrAscFirstPass_eq hm, oddResProb_syrDescFirstPass_eq hm⟩,
      fun hm hr => oddResProb_syrDescFirstPass_and_overshoot hm hr,
      fun N => ⟨oddResProb_syrAscFirstPass_gt N, oddResProb_syrDescFirstPass_gt N,
        oddResProb_spitzer_asymmetry_exact N⟩⟩,
    ⟨fun hm hr => ⟨tendsto_probOddIcc_syrAscFirstPass_eq hm,
        tendsto_probOddIcc_syrDescFirstPass_eq hm,
        tendsto_probOddIcc_syrDescFirstPass_and_overshoot hm hr⟩,
      fun hc0 hc1 => ⟨tendsto_sqrt_mul_probOddIcc_syrAscFirstPass_gt hc0 hc1,
        tendsto_sqrt_mul_probOddIcc_syrDescFirstPass_gt hc0 hc1,
        tendsto_probOddIcc_spitzer_asymmetry_ratio hc0 hc1⟩,
      fun hc0 hc1 hc'0 hc'1 => ⟨syracuse_shifted_asc_survival_law_past_terras hc0 hc1 hc'0 hc'1,
        syracuse_shifted_desc_survival_law_past_terras hc0 hc1 hc'0 hc'1,
        syracuse_shifted_spitzer_asymmetry_past_terras hc0 hc1 hc'0 hc'1⟩⟩⟩

end SyracuseWienerHopfMaster

end
