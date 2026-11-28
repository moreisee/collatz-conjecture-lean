module

public import Collatz.Basic
public import Collatz.Terras
public import Collatz.StoppingTimeEquality
public import Collatz.StoppingTimePowerSaving
public import Collatz.StoppingTimeSpectrum
public import Collatz.CollatzStoppingTimeMoments
public import Collatz.CollatzDonskerReflection
public import Collatz.CollatzDonskerTightness
public import Collatz.CollatzGamblersRuinAndBridge
public import Collatz.CollatzCLT
public import Collatz.CollatzArcsineLaw
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Exact Fuss–Catalan / Raney Ballot Stopping-Time Theory, Wald's 1st & 2nd Identities,
# `3x + 1` Mean–Overshoot Identity, Doob Maximal `L^2` Inequality, & Azuma–Hoeffding Concentration (`4.82×` Past Terras)

Using purely finite sums, exact combinatorial bijections (Raney's Cycle Lemma and `r`-drop ballot
concatenation), discrete optional stopping, and elementary real analysis (with zero abstract
measure-library or infinite-series machinery), this module proves:

1. **Part 1 — Exact Fuss–Catalan / Raney Ballot Stopping-Time Law (`ballotStop d`, `d ≥ 2`) & Pure-Combinatorial Terras Density-`1`**:
   - For every `d ≥ 2`, defines the `d`-slope ballot stopping time `ballotStop d n := min {k ≥ 1 : d · compOddCount k n < k}`
     and proves the exact pointwise Terras majorant `genCoeffStop a n ≤ ballotStop d n` for every `a ≤ 2^d`
     (covering `3x + 1` at `d = 2` and `5x + 1`, `7x + 1` at `d = 3`).
   - Proves by Raney's Cycle Lemma (unique first cyclic minimizer on `Fin (d * m + 1)`) that `ballotStop d`
     is supported exclusively on `k = d * m + 1` with exact Fuss–Catalan PMF
     `ballotStopDensity d (d * m + 1) = Nat.choose (d * m) m / (((d - 1) * m + 1) * 2^(d * m + 1))`.
   - Proves the exact `d = 2` Catalan telescoping tail
     `ballotStopTailDensity 2 (2 * M + 1) = Nat.choose (2 * M + 1) M / 2^(2 * M + 1) ≤ 1 / √(2 * M + 3)`,
     giving a pure-combinatorial (zero Chernoff, zero Stirling) proof of Terras density-`1`,
     alongside critical null-recurrence `𝔼[ballotStop 2] = +∞`.
2. **Part 2 — Exact Algebraic Stopping-Probability Equation `p_d = (1 / 2) * (1 + p_d^d)`, Golden-Ratio `5x + 1 / 7x + 1` Bound, & Exact Conditioned Expectation**:
   - Proves via exact `r`-drop ballot concatenation and 1D Cauchy-product sandwiching that for every `d ≥ 3`,
     the stopping probability `ballotStopProb d := lim_{M → ∞} ballotStopCumDensity d (d * M + 1)`
     lies in `(1 / 2, 1)`, is the unique root in `(0, 1)` of `p = (1 / 2) * (1 + p^d)`, and strictly
     decreases to `1 / 2` as `d → ∞`.
   - Specializes at `d = 3` to the exact Golden-Ratio identity `ballotStopProb 3 = (√5 - 1) / 2`,
     proving that the `5x + 1` and `7x + 1` Terras coefficient stopping times have finite-stopping
     density `≥ (√5 - 1) / 2 > 0.618`.
   - Proves for every `d ≥ 3` the exact finite-event expectation
     `lim_{M → ∞} ∑_{m=0}^M (d * m + 1) * ballotStopDensity d (d * m + 1) = p_d / (1 - (d / 2) * p_d^(d - 1))`,
     specializing at `d = 3` to `1 + 1 / √5` (unconditioned) and `1 + 3 / √5` (conditioned on finiteness).
3. **Part 3 — Exact Finite-Horizon Optional Stopping, Wald's 1st & 2nd Identities, & Exact `3x + 1` Mean–Overshoot Identity (`Fin (2^N)`)**:
   - Proves exact finite-horizon Wald's 1st Identity `𝔼[o_τ] = (1 / 2) * 𝔼[τ]` and Wald's 2nd Identity
     `𝔼[(o_τ - τ / 2)^2] = (1 / 4) * 𝔼[τ]` for every adapted bounded stopping time `τ ≤ N` on `Fin (2^N)`.
   - Proves the exact `3x + 1` Stopping-Time Mean–Overshoot Identity at every finite horizon `N`
     (`𝔼[τ_N] = (2 / log(4 / 3)) * 𝔼[log(2^{τ_N} / 3^{o_{τ_N}})]`) and passes to `N → ∞`:
     `terrasMoment 1 = (2 / log(4 / 3)) * terrasMeanOvershoot`.
4. **Part 4 — Exact Discrete Doob Maximal `L^2` Inequality, Maximal Azuma–Hoeffding Concentration (`Fin (2^N)`), & Unconditional `4.82×`-Past-Terras Transport on `[1, X]`**:
   - Proves the general discrete submartingale maximal inequality on `Fin N → Bool`, deducing both the
     exact Doob maximal `L^2` inequality `𝔼[(max_{j ≤ N} |o_j - j / 2|)^2] ≤ 4 * 𝔼[(o_N - N / 2)^2] = N`
     and exact maximal Azuma–Hoeffding concentration `ℙ(max_{j ≤ N} |o_j - j / 2| ≥ λ) ≤ 2 * exp(-2 λ^2 / N)`.
   - Transports unconditionally to `[1, X]` across the full `4.82×`-past-Terras horizon `0 < c < 2 / log(4 / 3)`:
     maximal Azuma–Hoeffding concentration for both `compOddCount j n - j / 2` and the detrended log orbit
     `log(T^j n / n) + j * (log(4 / 3) / 2)`, Doob maximal `L^2` bound `≤ (4 + ε) * (k / 4)`, and
     empirical Wald's 1st & 2nd identities for bounded adapted stopping times.
5. **Part 5 — Master Capstone**: `fuss_catalan_stopping_time_and_wald_master`.
-/

@[expose] public section

open scoped BigOperators Classical

/-! ## Part 1: Exact Fuss–Catalan / Raney Ballot Stopping-Time Law & Pure-Combinatorial Terras Density-`1` -/

section FussCatalanBallot

/-- Number of `true` entries among the first `k` coordinates of a parity word `w : Fin N → Bool`. -/
def parityOddCount {N : ℕ} (k : ℕ) (w : Fin N → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin N => i.1 < k ∧ w i = true).card

theorem parityOddCount_zero {N : ℕ} (w : Fin N → Bool) : parityOddCount 0 w = 0 := by
  unfold parityOddCount
  simp

theorem parityOddCount_succ {N : ℕ} {k : ℕ} (hk : k < N) (w : Fin N → Bool) :
    parityOddCount (k + 1) w = parityOddCount k w + if w ⟨k, hk⟩ = true then 1 else 0 := by
  unfold parityOddCount
  by_cases hw : w ⟨k, hk⟩ = true
  · have hset : (Finset.univ.filter fun i : Fin N => i.1 < k + 1 ∧ w i = true) =
        insert ⟨k, hk⟩ (Finset.univ.filter fun i : Fin N => i.1 < k ∧ w i = true) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      constructor
      · rintro ⟨hlt, hwi⟩
        by_cases heq : i.1 = k
        · exact Or.inl heq
        · exact Or.inr ⟨by omega, hwi⟩
      · rintro (heq | ⟨hlt, hwi⟩)
        · refine ⟨by omega, ?_⟩
          have : i = ⟨k, hk⟩ := Fin.ext heq
          rwa [this]
        · exact ⟨by omega, hwi⟩
    have hnotmem : (⟨k, hk⟩ : Fin N) ∉ Finset.univ.filter (fun i : Fin N => i.1 < k ∧ w i = true) := by
      simp
    rw [hset, Finset.card_insert_of_notMem hnotmem]
    simp [hw]
  · have hset : (Finset.univ.filter fun i : Fin N => i.1 < k + 1 ∧ w i = true) =
        (Finset.univ.filter fun i : Fin N => i.1 < k ∧ w i = true) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hlt, hwi⟩
        refine ⟨?_, hwi⟩
        by_contra hge
        have heq : i = ⟨k, hk⟩ := Fin.ext (show i.1 = k by omega)
        exact hw (heq ▸ hwi)
      · rintro ⟨hlt, hwi⟩
        exact ⟨by omega, hwi⟩
    rw [hset]
    simp [hw]

theorem parityOddCount_le {N : ℕ} {k : ℕ} (hk : k ≤ N) (w : Fin N → Bool) :
    parityOddCount k w ≤ k := by
  induction k with
  | zero => simp [parityOddCount_zero]
  | succ k ih =>
      rw [parityOddCount_succ (by omega) w]
      have := ih (by omega)
      split_ifs <;> omega

theorem parityOddCount_mono {N : ℕ} {j k : ℕ} (hjk : j ≤ k) (w : Fin N → Bool) :
    parityOddCount j w ≤ parityOddCount k w := by
  unfold parityOddCount
  refine Finset.card_le_card fun i hi => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact ⟨lt_of_lt_of_le hi.1 hjk, hi.2⟩

theorem parityOddCount_prefix_eq {k K : ℕ} (hkK : k ≤ K) {j : ℕ} (hjk : j ≤ k) (w : Fin K → Bool) :
    parityOddCount j (fun i : Fin k => w ⟨i.1, by omega⟩) = parityOddCount j w := by
  induction j with
  | zero => simp [parityOddCount_zero]
  | succ j ih =>
      rw [parityOddCount_succ (by omega), parityOddCount_succ (by omega), ih (by omega)]

theorem ssrwPos_eq_two_mul_parityOddCount_sub {N : ℕ} {k : ℕ} (hk : k ≤ N) (w : Fin N → Bool) :
    ssrwPos k w = 2 * (parityOddCount k w : ℤ) - (k : ℤ) := by
  induction k with
  | zero => simp [ssrwPos_zero, parityOddCount_zero]
  | succ k ih =>
      rw [ssrwPos_succ (by omega) w, parityOddCount_succ (by omega) w, ih (by omega)]
      unfold ssrwStep
      cases w ⟨k, by omega⟩ <;> simp <;> omega

theorem parityOddCount_compParityVec {N k : ℕ} (hk : k ≤ N) (n : ℕ) :
    parityOddCount k (compParityVec N n) = compOddCount k n := by
  rw [compOddCount_eq_card_true k n]
  unfold parityOddCount
  refine Finset.card_bij (fun i hi => (⟨i.1, (Finset.mem_filter.mp hi).2.1⟩ : Fin k)) ?_ ?_ ?_
  · intro i hi
    rcases Finset.mem_filter.mp hi with ⟨_, hik, hwi⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa only [compParityVec] using hwi⟩
  · intro i₁ _ i₂ _ hEq
    exact Fin.ext (congrArg (Fin.val : Fin k → ℕ) hEq)
  · intro j hj
    rcases Finset.mem_filter.mp hj with ⟨_, hwj⟩
    refine ⟨⟨j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2, ?_⟩, Fin.ext rfl⟩
    simpa only [compParityVec] using hwj

/-- The `d`-slope ballot stopping predicate for `n : ℕ`: there exists `k ≥ 1` with `d * o_k(n) < k`. -/
def HasFiniteBallotStop (d n : ℕ) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ d * compOddCount k n < k

/-- The `d`-slope ballot stopping time `σ_d(n) := min {k ≥ 1 : d * o_k(n) < k}` (or `0` if none exists). -/
noncomputable def ballotStop (d n : ℕ) : ℕ :=
  if h : HasFiniteBallotStop d n then Nat.find h else 0

/-- Generalized `a`-slope Terras coefficient stopping predicate: `∃ k ≥ 1, a ^ o_k(n) < 2 ^ k`. -/
def HasFiniteGenCoeffStop (a n : ℕ) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ a ^ compOddCount k n < 2 ^ k

/-- Generalized `a`-slope Terras coefficient stopping time `σ^{(a)}(n)`. -/
noncomputable def genCoeffStop (a n : ℕ) : ℕ :=
  if h : HasFiniteGenCoeffStop a n then Nat.find h else 0

/-- Residue classes `r ∈ Fin (2 ^ k)` whose `d`-slope ballot stopping time equals `k`. -/
noncomputable def ballotStopClasses (d k : ℕ) : Finset (Fin (2 ^ k)) :=
  Finset.univ.filter fun r : Fin (2 ^ k) =>
    1 ≤ k ∧ d * compOddCount k r.1 < k ∧
      ∀ j, 1 ≤ j → j < k → j ≤ d * compOddCount j r.1

/-- Exact mod-`2^k` density of integers with `ballotStop d n = k`. -/
noncomputable def ballotStopDensity (d k : ℕ) : ℝ :=
  ((ballotStopClasses d k).card : ℝ) / (2 : ℝ) ^ k

/-- Cumulative `d`-slope ballot stopping-time distribution up to horizon `K`. -/
noncomputable def ballotStopCumDensity (d K : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 K, ballotStopDensity d k

/-- Survival tail `ℙ(σ_d > K) = 1 - ∑_{k=1}^K ballotStopDensity d k`. -/
noncomputable def ballotStopTailDensity (d K : ℕ) : ℝ :=
  1 - ballotStopCumDensity d K

/-- Cumulative generalized `a`-slope Terras coefficient stopping-time density up to horizon `K`. -/
noncomputable def genTerrasCumDensity (a K : ℕ) : ℝ :=
  ((Finset.univ.filter fun r : Fin (2 ^ K) =>
    ∃ j ∈ Finset.Icc 1 K, a ^ compOddCount j r.1 < 2 ^ j).card : ℝ) / (2 : ℝ) ^ K

/-- Parity-word predicate for exact `d`-slope ballot stopping at step `k`. -/
def isBallotStopWord (d k : ℕ) (w : Fin k → Bool) : Prop :=
  1 ≤ k ∧ d * parityOddCount k w < k ∧ ∀ j, 1 ≤ j → j < k → j ≤ d * parityOddCount j w

/-- Exact pointwise Terras majorant: for every `a ≤ 2 ^ d` (in particular `a = 3` for `d = 2`,
and `a ∈ {5, 7}` for `d = 3`), `ballotStop d n` majorizes `genCoeffStop a n`. -/
theorem genCoeffStop_le_ballotStop {a d n : ℕ} (ha : a ≤ 2 ^ d) (hfin : HasFiniteBallotStop d n) :
    HasFiniteGenCoeffStop a n ∧ genCoeffStop a n ≤ ballotStop d n := by
  have hk1 : 1 ≤ ballotStop d n := by
    simp only [ballotStop, hfin, ↓reduceDIte]; exact (Nat.find_spec hfin).1
  have hlt : d * compOddCount (ballotStop d n) n < ballotStop d n := by
    simp only [ballotStop, hfin, ↓reduceDIte]; exact (Nat.find_spec hfin).2
  have hpow : a ^ compOddCount (ballotStop d n) n < 2 ^ ballotStop d n := by
    calc a ^ compOddCount (ballotStop d n) n
        ≤ (2 ^ d) ^ compOddCount (ballotStop d n) n := Nat.pow_le_pow_left ha _
      _ = 2 ^ (d * compOddCount (ballotStop d n) n) := (pow_mul 2 d _).symm
      _ < 2 ^ ballotStop d n := Nat.pow_lt_pow_right (by decide) hlt
  have hgen : HasFiniteGenCoeffStop a n := ⟨ballotStop d n, hk1, hpow⟩
  refine ⟨hgen, ?_⟩
  simp only [genCoeffStop, hgen, ↓reduceDIte]
  exact Nat.find_min' hgen ⟨hk1, hpow⟩

/-- Specialization of `genCoeffStop_le_ballotStop` to `3x + 1` (`a = 3, d = 2`). -/
theorem coeffStoppingTime_le_ballotStop_two {n : ℕ} (hfin : HasFiniteBallotStop 2 n) :
    HasFiniteCoeffStoppingTime n ∧ coeffStoppingTime n ≤ ballotStop 2 n :=
  genCoeffStop_le_ballotStop (a := 3) (d := 2) (by decide) hfin

/-- Bijection between `Fin (2 ^ k)` and `Fin k → Bool` induced by `compParityVec k`. -/
private noncomputable def compParityEquiv (k : ℕ) : Fin (2 ^ k) ≃ (Fin k → Bool) :=
  Equiv.ofBijective (fun r : Fin (2 ^ k) => compParityVec k r.1) (compParityVec_bijective k)

/-- Exact card equality between `ballotStopClasses d k` and `isBallotStopWord d k`. -/
theorem ballotStopDensity_eq_ssrwProb (d k : ℕ) :
    ballotStopDensity d k = ssrwProb k (isBallotStopWord d k) := by
  unfold ballotStopDensity ssrwProb
  congr 1
  have hcard : (ballotStopClasses d k).card = (Finset.univ.filter (isBallotStopWord d k)).card := by
    refine Finset.card_bij (fun r _ => compParityEquiv k r) ?_ ?_ ?_
    · intro r hr
      simp only [ballotStopClasses, Finset.mem_filter, Finset.mem_univ, true_and] at hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, isBallotStopWord, compParityEquiv,
        Equiv.ofBijective_apply]
      refine ⟨hr.1, ?_, fun j hj1 hjk => ?_⟩
      · rw [parityOddCount_compParityVec le_rfl r.1]; exact hr.2.1
      · rw [parityOddCount_compParityVec (le_of_lt hjk) r.1]; exact hr.2.2 j hj1 hjk
    · intro r₁ _ r₂ _ hEq
      exact (compParityEquiv k).injective hEq
    · intro w hw
      refine ⟨(compParityEquiv k).symm w, ?_, (compParityEquiv k).apply_symm_apply w⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, isBallotStopWord] at hw
      simp only [ballotStopClasses, Finset.mem_filter, Finset.mem_univ, true_and]
      have hvec : compParityVec k ((compParityEquiv k).symm w).1 = w :=
        (compParityEquiv k).apply_symm_apply w
      refine ⟨hw.1, ?_, fun j hj1 hjk => ?_⟩
      · rw [← parityOddCount_compParityVec le_rfl, hvec]; exact hw.2.1
      · rw [← parityOddCount_compParityVec (le_of_lt hjk), hvec]; exact hw.2.2 j hj1 hjk
  exact_mod_cast hcard

/-- Exact cylinder invariance of `ssrwProb`: an event depending only on the first `k ≤ K` bits
has the exact same probability under `ssrwProb K` and `ssrwProb k`. -/
private theorem ssrwProb_prefix_eq {k K : ℕ} (hkK : k ≤ K) (P : (Fin k → Bool) → Prop) :
    ssrwProb K (fun w => P (fun i : Fin k => w ⟨i.1, by omega⟩)) = ssrwProb k P := by
  have hadd : k + (K - k) = K := Nat.add_sub_of_le hkK
  unfold ssrwProb
  have hcard : (Finset.univ.filter fun w : Fin K → Bool => P (fun i : Fin k => w ⟨i.1, by omega⟩)).card =
      (Finset.univ.filter P).card * 2 ^ (K - k) := by
    let e : (Fin K → Bool) ≃ (Fin k → Bool) × (Fin (K - k) → Bool) :=
      (Equiv.arrowCongr (finCongr hadd.symm) (Equiv.refl Bool)).trans (ssrwSplitEquiv k (K - k))
    have hbij : (Finset.univ.filter fun w : Fin K → Bool => P (fun i : Fin k => w ⟨i.1, by omega⟩)).card =
        ((Finset.univ.filter P) ×ˢ (Finset.univ : Finset (Fin (K - k) → Bool))).card := by
      refine Finset.card_bij (fun w _ => e w) ?_ ?_ ?_
      · intro w hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
        simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
        have heq : (e w).1 = fun i : Fin k => w ⟨i.1, by omega⟩ := by
          funext i; rfl
        rwa [heq]
      · intro w₁ _ w₂ _ hEq; exact e.injective hEq
      · intro p hp
        simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true] at hp
        refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have heq : (fun i : Fin k => e.symm p ⟨i.1, by omega⟩) = p.1 :=
          congrArg Prod.fst (e.apply_symm_apply p)
        rwa [heq]
    rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rw [hcard, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hpow : (2 : ℝ) ^ K = (2 : ℝ) ^ k * (2 : ℝ) ^ (K - k) := by
    rw [← pow_add, hadd]
  rw [hpow]
  have hne : (2 : ℝ) ^ (K - k) ≠ 0 := by positivity
  field_simp [hne]

/-- Exact characterization of `ballotStopCumDensity d K` as an `ssrwProb K` event probability. -/
theorem ballotStopCumDensity_eq_ssrwProb (d K : ℕ) :
    ballotStopCumDensity d K =
      ssrwProb K (fun w => ∃ j ∈ Finset.Icc 1 K, d * parityOddCount j w < j) := by
  let E : ℕ → (Fin K → Bool) → Prop := fun k w =>
    1 ≤ k ∧ k ≤ K ∧ d * parityOddCount k w < k ∧ ∀ j, 1 ≤ j → j < k → j ≤ d * parityOddCount j w
  have hterm : ∀ k ∈ Finset.Icc 1 K, ballotStopDensity d k = ssrwProb K (E k) := by
    intro k hk
    have hk1 := (Finset.mem_Icc.mp hk).1
    have hkK := (Finset.mem_Icc.mp hk).2
    rw [ballotStopDensity_eq_ssrwProb, ← ssrwProb_prefix_eq hkK (isBallotStopWord d k)]
    refine ssrwProb_congr K fun w => ?_
    simp only [isBallotStopWord, E]
    constructor
    · rintro ⟨h1, hlt, hmin⟩
      refine ⟨h1, hkK, ?_, fun j hj1 hjk => ?_⟩
      · rwa [parityOddCount_prefix_eq hkK le_rfl w] at hlt
      · have := hmin j hj1 hjk; rwa [parityOddCount_prefix_eq hkK (le_of_lt hjk) w] at this
    · rintro ⟨h1, _, hlt, hmin⟩
      refine ⟨h1, ?_, fun j hj1 hjk => ?_⟩
      · rwa [parityOddCount_prefix_eq hkK le_rfl w]
      · rw [parityOddCount_prefix_eq hkK (le_of_lt hjk) w]; exact hmin j hj1 hjk
  unfold ballotStopCumDensity
  rw [Finset.sum_congr rfl hterm]
  unfold ssrwProb
  rw [← Finset.sum_div]
  congr 1
  have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 K : Set ℕ) (fun k => Finset.univ.filter (E k)) := by
    intro k₁ _ k₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro w hw₁ hw₂
    have h1 := (Finset.mem_filter.mp hw₁).2
    have h2 := (Finset.mem_filter.mp hw₂).2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := h2.2.2.2 k₁ h1.1 hlt; omega
    · have := h1.2.2.2 k₂ h2.1 hgt; omega
  have hunion : (Finset.Icc 1 K).biUnion (fun k => Finset.univ.filter (E k)) =
      Finset.univ.filter (fun w : Fin K → Bool => ∃ j ∈ Finset.Icc 1 K, d * parityOddCount j w < j) := by
    ext w
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨k, hk, hEk⟩
      exact ⟨k, hk, hEk.2.2.1⟩
    · intro hex
      have hex' : ∃ j : ℕ, 1 ≤ j ∧ j ≤ K ∧ d * parityOddCount j w < j := by
        rcases hex with ⟨j, hj, hlt⟩
        exact ⟨j, (Finset.mem_Icc.mp hj).1, (Finset.mem_Icc.mp hj).2, hlt⟩
      refine ⟨Nat.find hex', Finset.mem_Icc.mpr ⟨(Nat.find_spec hex').1, (Nat.find_spec hex').2.1⟩,
        (Nat.find_spec hex').1, (Nat.find_spec hex').2.1, (Nat.find_spec hex').2.2, fun j hj1 hjl => ?_⟩
      have hnot := Nat.find_min hex' hjl
      push Not at hnot
      exact hnot hj1 (le_trans (le_of_lt hjl) (Nat.find_spec hex').2.1)
  have hcard_eq : (∑ k ∈ Finset.Icc 1 K, (Finset.univ.filter (E k)).card) =
      (Finset.univ.filter (fun w : Fin K → Bool => ∃ j ∈ Finset.Icc 1 K, d * parityOddCount j w < j)).card := by
    rw [← Finset.card_biUnion hdisj, hunion]
  have hdec1 : ∀ k ∈ Finset.Icc 1 K,
      (@Finset.filter (Fin K → Bool) (E k) (fun a => Classical.propDecidable (E k a)) Finset.univ).card =
        (Finset.univ.filter (E k)).card := fun k _ => by congr 1; ext w; simp
  have hdec2 : (@Finset.filter (Fin K → Bool) (fun w => ∃ j ∈ Finset.Icc 1 K, d * parityOddCount j w < j)
      (fun a => Classical.propDecidable _) Finset.univ).card =
      (Finset.univ.filter (fun w : Fin K → Bool => ∃ j ∈ Finset.Icc 1 K, d * parityOddCount j w < j)).card := by
    congr 1
  rw [Finset.sum_congr rfl fun k hk => by rw [hdec1 k hk], hdec2, ← Nat.cast_sum, hcard_eq]

theorem ballotStopDensity_nonneg (d k : ℕ) : 0 ≤ ballotStopDensity d k := by
  unfold ballotStopDensity; positivity

theorem ballotStopCumDensity_nonneg (d K : ℕ) : 0 ≤ ballotStopCumDensity d K := by
  rw [ballotStopCumDensity_eq_ssrwProb]; exact ssrwProb_nonneg _ _

theorem ballotStopCumDensity_le_one (d K : ℕ) : ballotStopCumDensity d K ≤ 1 := by
  rw [ballotStopCumDensity_eq_ssrwProb]; exact ssrwProb_le_one _ _

theorem ballotStopTailDensity_nonneg (d K : ℕ) : 0 ≤ ballotStopTailDensity d K := by
  unfold ballotStopTailDensity; linarith only [ballotStopCumDensity_le_one d K]

theorem ballotStopTailDensity_le_one (d K : ℕ) : ballotStopTailDensity d K ≤ 1 := by
  unfold ballotStopTailDensity; linarith only [ballotStopCumDensity_nonneg d K]

theorem ballotStopCumDensity_mono (d : ℕ) : Monotone (ballotStopCumDensity d) := by
  intro K₁ K₂ hle
  unfold ballotStopCumDensity
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hle) fun k _ _ =>
    ballotStopDensity_nonneg d k

theorem ballotStopTailDensity_antitone (d : ℕ) : Antitone (ballotStopTailDensity d) := by
  intro K₁ K₂ hle
  unfold ballotStopTailDensity
  linarith only [ballotStopCumDensity_mono d hle]

/-- Exact characterization of `genTerrasCumDensity a K` as an `ssrwProb K` event probability. -/
theorem genTerrasCumDensity_eq_ssrwProb (a K : ℕ) :
    genTerrasCumDensity a K =
      ssrwProb K (fun w => ∃ j ∈ Finset.Icc 1 K, a ^ parityOddCount j w < 2 ^ j) := by
  unfold genTerrasCumDensity ssrwProb
  congr 1
  have hcard : (Finset.univ.filter fun r : Fin (2 ^ K) =>
        ∃ j ∈ Finset.Icc 1 K, a ^ compOddCount j r.1 < 2 ^ j).card =
      (Finset.univ.filter fun w : Fin K → Bool =>
        ∃ j ∈ Finset.Icc 1 K, a ^ parityOddCount j w < 2 ^ j).card := by
    refine Finset.card_bij (fun r _ => compParityEquiv K r) ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      rcases hr with ⟨j, hj, hlt⟩
      refine ⟨j, hj, ?_⟩
      simpa only [compParityEquiv, Equiv.ofBijective_apply,
        parityOddCount_compParityVec (Finset.mem_Icc.mp hj).2 r.1] using hlt
    · intro r₁ _ r₂ _ hEq; exact (compParityEquiv K).injective hEq
    · intro w hw
      refine ⟨(compParityEquiv K).symm w, ?_, (compParityEquiv K).apply_symm_apply w⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      rcases hw with ⟨j, hj, hlt⟩
      refine ⟨j, hj, ?_⟩
      have hvec : compParityVec K ((compParityEquiv K).symm w).1 = w :=
        (compParityEquiv K).apply_symm_apply w
      rwa [← parityOddCount_compParityVec (Finset.mem_Icc.mp hj).2, hvec]
  exact_mod_cast hcard

/-- Exact density majorization: for every `a ≤ 2 ^ d` and horizon `K`,
`ballotStopCumDensity d K ≤ genTerrasCumDensity a K`. -/
theorem ballotStopCumDensity_le_genTerrasCumDensity {a d : ℕ} (ha : a ≤ 2 ^ d) (K : ℕ) :
    ballotStopCumDensity d K ≤ genTerrasCumDensity a K := by
  rw [ballotStopCumDensity_eq_ssrwProb, genTerrasCumDensity_eq_ssrwProb]
  refine ssrwProb_mono K fun w hw => ?_
  rcases hw with ⟨j, hj, hlt⟩
  refine ⟨j, hj, ?_⟩
  calc a ^ parityOddCount j w
      ≤ (2 ^ d) ^ parityOddCount j w := Nat.pow_le_pow_left ha _
    _ = 2 ^ (d * parityOddCount j w) := (pow_mul 2 d _).symm
    _ < 2 ^ j := Nat.pow_lt_pow_right (by decide) hlt

/-- Exact equality `genTerrasCumDensity 3 K = terrasCumDensity K` for all `K : ℕ`. -/
theorem genTerrasCumDensity_three_eq_terrasCumDensity (K : ℕ) :
    genTerrasCumDensity 3 K = terrasCumDensity K := by
  let E : ℕ → (Fin K → Bool) → Prop := fun k w =>
    1 ≤ k ∧ k ≤ K ∧ 3 ^ parityOddCount k w < 2 ^ k ∧ ∀ j, 1 ≤ j → j < k → 2 ^ j ≤ 3 ^ parityOddCount j w
  have hterm : ∀ k ∈ Finset.Icc 1 K, terrasDensity k = ssrwProb K (E k) := by
    intro k hk
    have hk1 := (Finset.mem_Icc.mp hk).1
    have hkK := (Finset.mem_Icc.mp hk).2
    let P : (Fin k → Bool) → Prop := fun w =>
      1 ≤ k ∧ 3 ^ parityOddCount k w < 2 ^ k ∧ ∀ j, 1 ≤ j → j < k → 2 ^ j ≤ 3 ^ parityOddCount j w
    have htd : terrasDensity k = ssrwProb k P := by
      unfold terrasDensity ssrwProb
      congr 1
      have hcard : (terrasStopClasses k).card = (Finset.univ.filter P).card := by
        refine Finset.card_bij (fun r _ => compParityEquiv k r) ?_ ?_ ?_
        · intro r hr
          simp only [terrasStopClasses, Finset.mem_filter, Finset.mem_univ, true_and] at hr
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, P, compParityEquiv, Equiv.ofBijective_apply]
          refine ⟨hr.1, ?_, fun j hj1 hjk => ?_⟩
          · rw [parityOddCount_compParityVec le_rfl r.1]; exact hr.2.1
          · rw [parityOddCount_compParityVec (le_of_lt hjk) r.1]; exact hr.2.2 j hj1 hjk
        · intro r₁ _ r₂ _ hEq; exact (compParityEquiv k).injective hEq
        · intro w hw
          refine ⟨(compParityEquiv k).symm w, ?_, (compParityEquiv k).apply_symm_apply w⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, P] at hw
          simp only [terrasStopClasses, Finset.mem_filter, Finset.mem_univ, true_and]
          have hvec : compParityVec k ((compParityEquiv k).symm w).1 = w :=
            (compParityEquiv k).apply_symm_apply w
          refine ⟨hw.1, ?_, fun j hj1 hjk => ?_⟩
          · rw [← parityOddCount_compParityVec le_rfl, hvec]; exact hw.2.1
          · rw [← parityOddCount_compParityVec (le_of_lt hjk), hvec]; exact hw.2.2 j hj1 hjk
      rw [show @Finset.filter (Fin k → Bool) P (fun a => Classical.propDecidable (P a)) Finset.univ =
          Finset.univ.filter P by ext w; simp]
      exact_mod_cast hcard
    rw [htd, ← ssrwProb_prefix_eq hkK P]
    refine ssrwProb_congr K fun w => ?_
    simp only [P, E]
    constructor
    · rintro ⟨h1, hlt, hmin⟩
      refine ⟨h1, hkK, ?_, fun j hj1 hjk => ?_⟩
      · rwa [parityOddCount_prefix_eq hkK le_rfl w] at hlt
      · have := hmin j hj1 hjk; rwa [parityOddCount_prefix_eq hkK (le_of_lt hjk) w] at this
    · rintro ⟨h1, _, hlt, hmin⟩
      refine ⟨h1, ?_, fun j hj1 hjk => ?_⟩
      · rwa [parityOddCount_prefix_eq hkK le_rfl w]
      · rw [parityOddCount_prefix_eq hkK (le_of_lt hjk) w]; exact hmin j hj1 hjk
  rw [genTerrasCumDensity_eq_ssrwProb, terrasCumDensity, Finset.sum_congr rfl hterm]
  unfold ssrwProb
  rw [← Finset.sum_div]
  congr 1
  have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 K : Set ℕ) (fun k => Finset.univ.filter (E k)) := by
    intro k₁ _ k₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro w hw₁ hw₂
    have h1 := (Finset.mem_filter.mp hw₁).2
    have h2 := (Finset.mem_filter.mp hw₂).2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := h2.2.2.2 k₁ h1.1 hlt; omega
    · have := h1.2.2.2 k₂ h2.1 hgt; omega
  have hunion : (Finset.Icc 1 K).biUnion (fun k => Finset.univ.filter (E k)) =
      Finset.univ.filter (fun w : Fin K → Bool => ∃ j ∈ Finset.Icc 1 K, 3 ^ parityOddCount j w < 2 ^ j) := by
    ext w
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨k, hk, hEk⟩; exact ⟨k, hk, hEk.2.2.1⟩
    · intro hex
      have hex' : ∃ j : ℕ, 1 ≤ j ∧ j ≤ K ∧ 3 ^ parityOddCount j w < 2 ^ j := by
        rcases hex with ⟨j, hj, hlt⟩
        exact ⟨j, (Finset.mem_Icc.mp hj).1, (Finset.mem_Icc.mp hj).2, hlt⟩
      refine ⟨Nat.find hex', Finset.mem_Icc.mpr ⟨(Nat.find_spec hex').1, (Nat.find_spec hex').2.1⟩,
        (Nat.find_spec hex').1, (Nat.find_spec hex').2.1, (Nat.find_spec hex').2.2, fun j hj1 hjl => ?_⟩
      have hnot := Nat.find_min hex' hjl
      push Not at hnot
      exact hnot hj1 (le_trans (le_of_lt hjl) (Nat.find_spec hex').2.1)
  have hcard_eq : (Finset.univ.filter (fun w : Fin K → Bool => ∃ j ∈ Finset.Icc 1 K, 3 ^ parityOddCount j w < 2 ^ j)).card =
      ∑ k ∈ Finset.Icc 1 K, (Finset.univ.filter (E k)).card := by
    rw [← hunion, Finset.card_biUnion hdisj]
  have hdec1 : ∀ k ∈ Finset.Icc 1 K,
      (@Finset.filter (Fin K → Bool) (E k) (fun a => Classical.propDecidable (E k a)) Finset.univ).card =
        (Finset.univ.filter (E k)).card := fun k _ => by congr 1; ext w; simp
  have hdec2 : (@Finset.filter (Fin K → Bool) (fun w => ∃ j ∈ Finset.Icc 1 K, 3 ^ parityOddCount j w < 2 ^ j)
      (fun a => Classical.propDecidable _) Finset.univ).card =
      (Finset.univ.filter (fun w : Fin K → Bool => ∃ j ∈ Finset.Icc 1 K, 3 ^ parityOddCount j w < 2 ^ j)).card := by
    congr 1; ext w; simp
  rw [Finset.sum_congr rfl fun k hk => by rw [hdec1 k hk], hdec2, ← Nat.cast_sum, hcard_eq]

/-- Exact tail domination for `3x + 1`: `terrasTailDensity K ≤ ballotStopTailDensity 2 K`. -/
theorem terrasTailDensity_le_ballotStopTailDensity_two (K : ℕ) :
    terrasTailDensity K ≤ ballotStopTailDensity 2 K := by
  have h1 := ballotStopCumDensity_le_genTerrasCumDensity (a := 3) (d := 2) (by decide) K
  rw [genTerrasCumDensity_three_eq_terrasCumDensity] at h1
  unfold terrasTailDensity ballotStopTailDensity
  linarith only [h1]

/-! ### Raney's Cycle Lemma & Exact Fuss–Catalan Stopping-Time PMF -/

/-- Support characterization: every `d`-slope ballot stopping word (`d ≥ 2`) has length
`k = d * parityOddCount k w + 1` and ends with `false`. -/
theorem isBallotStopWord_length_eq {d k : ℕ} (hd : 2 ≤ d) {w : Fin k → Bool}
    (hw : isBallotStopWord d k w) :
    k = d * parityOddCount k w + 1 ∧ w ⟨k - 1, by have := hw.1; omega⟩ = false := by
  rcases hw with ⟨hk1, hlt, hmin⟩
  by_cases hk : k = 1
  · subst hk
    have ho0 : parityOddCount 1 w = 0 := by nlinarith only [hd, hlt]
    refine ⟨by omega, ?_⟩
    rw [parityOddCount_succ (by omega), parityOddCount_zero, zero_add] at ho0
    cases h0 : w ⟨0, by omega⟩
    · rfl
    · rw [h0] at ho0; simp at ho0
  · have hk2 : 2 ≤ k := by omega
    have hprev : k - 1 ≤ d * parityOddCount (k - 1) w := hmin (k - 1) (by omega) (by omega)
    have hstep : parityOddCount k w = parityOddCount (k - 1) w + if w ⟨k - 1, by omega⟩ = true then 1 else 0 := by
      have h1 := parityOddCount_succ (k := k - 1) (by omega : k - 1 < k) w
      rwa [Nat.sub_add_cancel hk1] at h1
    cases hlast : w ⟨k - 1, by omega⟩
    · rw [hlast] at hstep; simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hstep
      rw [hstep] at hlt ⊢; exact ⟨by omega, rfl⟩
    · rw [hlast] at hstep; simp only [↓reduceIte] at hstep
      rw [hstep, mul_add, mul_one] at hlt; omega

/-- Exact support zeroing: `ballotStopDensity d k = 0` whenever `k = 0` or `¬ (d ∣ (k - 1))`. -/
theorem ballotStopDensity_eq_zero_of_not_dvd {d k : ℕ} (hd : 2 ≤ d)
    (hnot : k = 0 ∨ ¬ (d ∣ (k - 1))) : ballotStopDensity d k = 0 := by
  rw [ballotStopDensity_eq_ssrwProb]
  unfold ssrwProb
  have hemp : Finset.univ.filter (isBallotStopWord d k) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro w _ hw
    have hlen := (isBallotStopWord_length_eq hd hw).1
    rcases hnot with rfl | hndvd
    · have := hw.1; omega
    · exact hndvd ⟨parityOddCount k w, by omega⟩
  rw [hemp, Finset.card_empty, Nat.cast_zero, zero_div]

/-- Cyclic rotation of a length-`k` binary word by `r : Fin k`. -/
private def rotWord {k : ℕ} (hk : 0 < k) (r : Fin k) (w : Fin k → Bool) : Fin k → Bool :=
  fun i => w ⟨(i.1 + r.1) % k, Nat.mod_lt _ hk⟩

/-- Cyclic weight prefix sum `Q_w(t) = ∑_{i < t} (if w(i % k) then d - 1 else -1)`. -/
private def cyclicDrift (d k : ℕ) (hk : 0 < k) (w : Fin k → Bool) (t : ℕ) : ℤ :=
  ∑ i ∈ Finset.range t, if w ⟨i % k, Nat.mod_lt _ hk⟩ then (d : ℤ) - 1 else -1

private theorem cyclicDrift_zero (d k : ℕ) (hk : 0 < k) (w : Fin k → Bool) :
    cyclicDrift d k hk w 0 = 0 := by
  simp [cyclicDrift]

private theorem cyclicDrift_le_k (d k : ℕ) (hk : 0 < k) (w : Fin k → Bool) {t : ℕ} (ht : t ≤ k) :
    cyclicDrift d k hk w t = (d : ℤ) * (parityOddCount t w : ℤ) - (t : ℤ) := by
  induction t with
  | zero => simp [cyclicDrift, parityOddCount_zero]
  | succ t ih =>
      unfold cyclicDrift
      rw [Finset.sum_range_succ]
      have hprev := ih (by omega)
      unfold cyclicDrift at hprev
      rw [hprev, parityOddCount_succ (by omega) w]
      have hmod : t % k = t := Nat.mod_eq_of_lt (by omega)
      have hfin : (⟨t % k, Nat.mod_lt _ hk⟩ : Fin k) = ⟨t, by omega⟩ := Fin.ext hmod
      rw [hfin]
      cases w ⟨t, by omega⟩ <;> simp <;> ring

private theorem cyclicDrift_add_period (d m : ℕ) (w : Fin (d * m + 1) → Bool)
    (ho : parityOddCount (d * m + 1) w = m) (t : ℕ) :
    cyclicDrift d (d * m + 1) (Nat.succ_pos _) w (t + (d * m + 1)) =
      cyclicDrift d (d * m + 1) (Nat.succ_pos _) w t - 1 := by
  have hk : 0 < d * m + 1 := Nat.succ_pos _
  have hfull : cyclicDrift d (d * m + 1) hk w (d * m + 1) = -1 := by
    rw [cyclicDrift_le_k d (d * m + 1) hk w le_rfl, ho]; push_cast; ring
  induction t with
  | zero => simp [cyclicDrift_zero, hfull]
  | succ t ih =>
      have hrew : t + 1 + (d * m + 1) = (t + (d * m + 1)) + 1 := by omega
      unfold cyclicDrift at ih ⊢
      rw [hrew, Finset.sum_range_succ, Finset.sum_range_succ, ih]
      have hmod : (t + (d * m + 1)) % (d * m + 1) = t % (d * m + 1) := Nat.add_mod_right t (d * m + 1)
      have hfin : (⟨(t + (d * m + 1)) % (d * m + 1), Nat.mod_lt _ hk⟩ : Fin (d * m + 1)) =
          ⟨t % (d * m + 1), Nat.mod_lt _ hk⟩ := Fin.ext hmod
      rw [hfin]; ring

private theorem cyclicDrift_rotWord (d k : ℕ) (hk : 0 < k) (r : Fin k) (w : Fin k → Bool) (j : ℕ) :
    cyclicDrift d k hk (rotWord hk r w) j =
      cyclicDrift d k hk w (r.1 + j) - cyclicDrift d k hk w r.1 := by
  induction j with
  | zero => simp [cyclicDrift_zero]
  | succ j ih =>
      unfold cyclicDrift at ih ⊢
      rw [Finset.sum_range_succ, ih, show r.1 + (j + 1) = (r.1 + j) + 1 by omega, Finset.sum_range_succ]
      dsimp only [rotWord]
      have hmod : (j % k + r.1) % k = (r.1 + j) % k := by
        rw [Nat.mod_add_mod, add_comm]
      have hfin : (⟨(j % k + r.1) % k, Nat.mod_lt _ hk⟩ : Fin k) = ⟨(r.1 + j) % k, Nat.mod_lt _ hk⟩ :=
        Fin.ext hmod
      have hite : w ⟨(j % k + r.1) % k, Nat.mod_lt _ hk⟩ = w ⟨(r.1 + j) % k, Nat.mod_lt _ hk⟩ :=
        congrArg w hfin
      simp only [hite]; ring

private theorem parityOddCount_rotWord {k : ℕ} (hk : 0 < k) (r : Fin k) (w : Fin k → Bool) :
    parityOddCount k (rotWord hk r w) = parityOddCount k w := by
  unfold parityOddCount
  refine Finset.card_bij (fun i _ => (⟨(i.1 + r.1) % k, Nat.mod_lt _ hk⟩ : Fin k)) ?_ ?_ ?_
  · intro i hi
    rcases Finset.mem_filter.mp hi with ⟨_, _, hwi⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.mod_lt _ hk, by simpa only [rotWord] using hwi⟩
  · intro i₁ _ i₂ _ hEq
    simp only [Fin.ext_iff] at hEq
    have h1 : (i₁.1 + r.1) % k = (i₂.1 + r.1) % k := hEq
    have h2 : ((i₁.1 + r.1) + (k - r.1)) % k = ((i₂.1 + r.1) + (k - r.1)) % k := by
      rw [Nat.add_mod, h1, ← Nat.add_mod]
    have h3 : (i₁.1 + r.1) + (k - r.1) = i₁.1 + k := by omega
    have h4 : (i₂.1 + r.1) + (k - r.1) = i₂.1 + k := by omega
    rw [h3, h4, Nat.add_mod_right, Nat.add_mod_right, Nat.mod_eq_of_lt i₁.2, Nat.mod_eq_of_lt i₂.2] at h2
    exact Fin.ext h2
  · intro j hj
    rcases Finset.mem_filter.mp hj with ⟨_, _, hwj⟩
    refine ⟨⟨(j.1 + (k - r.1)) % k, Nat.mod_lt _ hk⟩, ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.mod_lt _ hk, ?_⟩
      dsimp only [rotWord]
      have hmod : ((j.1 + (k - r.1)) % k + r.1) % k = j.1 := by
        rw [Nat.mod_add_mod, show j.1 + (k - r.1) + r.1 = j.1 + k by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt j.2]
      have hfin : (⟨((j.1 + (k - r.1)) % k + r.1) % k, Nat.mod_lt _ hk⟩ : Fin k) = j := Fin.ext hmod
      rwa [hfin]
    · apply Fin.ext
      dsimp only
      rw [Nat.mod_add_mod, show j.1 + (k - r.1) + r.1 = j.1 + k by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt j.2]

private theorem rotWord_add {k : ℕ} (hk : 0 < k) (r₁ r₂ : Fin k) (w : Fin k → Bool) :
    rotWord hk r₁ (rotWord hk r₂ w) = rotWord hk ⟨(r₁.1 + r₂.1) % k, Nat.mod_lt _ hk⟩ w := by
  funext i
  dsimp only [rotWord]
  congr 1; apply Fin.ext; dsimp only
  rw [Nat.mod_add_mod, Nat.add_mod_mod, add_assoc]

private theorem rotWord_zero {k : ℕ} (hk : 0 < k) (w : Fin k → Bool) :
    rotWord hk ⟨0, hk⟩ w = w := by
  funext i; dsimp only [rotWord]; simp [Nat.mod_eq_of_lt i.2]

/-- **Raney's Cycle Lemma (`existsUnique_rot_isBallotStopWord`)**:
for every `d ≥ 2`, `m : ℕ`, and binary word `w : Fin (d * m + 1) → Bool` with exactly `m` `true`s,
there exists a UNIQUE cyclic rotation `r : Fin (d * m + 1)` making `rotWord _ r w` a `d`-slope
ballot stopping word. -/
private theorem existsUnique_rot_isBallotStopWord (d m : ℕ) (w : Fin (d * m + 1) → Bool)
    (ho : parityOddCount (d * m + 1) w = m) :
    ∃! r : Fin (d * m + 1), isBallotStopWord d (d * m + 1) (rotWord (Nat.succ_pos _) r w) := by
  let k := d * m + 1
  have hk : 0 < k := Nat.succ_pos _
  have hQ_iff : ∀ r : Fin k, isBallotStopWord d k (rotWord hk r w) ↔
      ∀ j : ℕ, 1 ≤ j → j < k → cyclicDrift d k hk w r.1 ≤ cyclicDrift d k hk w (r.1 + j) := by
    intro r
    have hro : parityOddCount k (rotWord hk r w) = m := by rw [parityOddCount_rotWord, ho]
    unfold isBallotStopWord
    constructor
    · intro hr j hj1 hjk
      have hge := hr.2.2 j hj1 hjk
      have hq := cyclicDrift_le_k d k hk (rotWord hk r w) (le_of_lt hjk)
      rw [cyclicDrift_rotWord] at hq
      have : (0 : ℤ) ≤ (d : ℤ) * (parityOddCount j (rotWord hk r w) : ℤ) - (j : ℤ) := by
        have hR : (j : ℤ) ≤ (d : ℤ) * (parityOddCount j (rotWord hk r w) : ℤ) := by exact_mod_cast hge
        omega
      omega
    · intro hmin
      refine ⟨by omega, by rw [hro]; omega, fun j hj1 hjk => ?_⟩
      have hq := cyclicDrift_le_k d k hk (rotWord hk r w) (le_of_lt hjk)
      rw [cyclicDrift_rotWord] at hq
      have hle := hmin j hj1 hjk
      have hZ : (j : ℤ) ≤ (d : ℤ) * (parityOddCount j (rotWord hk r w) : ℤ) := by omega
      exact_mod_cast hZ
  -- Existence via the unique first global minimizer of `Q` on `Fin k`:
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  obtain ⟨r_ex, _, hr_min⟩ := Finset.exists_min_image Finset.univ (fun r : Fin k => cyclicDrift d k hk w r.1) hne
  have hex_nat : ∃ t : ℕ, ∃ ht : t < k, cyclicDrift d k hk w t = cyclicDrift d k hk w r_ex.1 :=
    ⟨r_ex.1, r_ex.2, rfl⟩
  set t₀ : ℕ := Nat.find hex_nat
  have ht₀_lt : t₀ < k := (Nat.find_spec hex_nat).1
  have ht₀_eq : cyclicDrift d k hk w t₀ = cyclicDrift d k hk w r_ex.1 := (Nat.find_spec hex_nat).2
  let r₀ : Fin k := ⟨t₀, ht₀_lt⟩
  have hr₀_ok : isBallotStopWord d k (rotWord hk r₀ w) := by
    rw [hQ_iff]
    intro j hj1 hjk
    by_cases hsum : t₀ + j < k
    · have h1 := hr_min ⟨t₀ + j, hsum⟩ (Finset.mem_univ _)
      dsimp only [r₀]; linarith only [h1, ht₀_eq]
    · set s : ℕ := t₀ + j - k
      have hs_lt : s < t₀ := by omega
      have hs_k : s < k := by omega
      have hge_min : cyclicDrift d k hk w r_ex.1 ≤ cyclicDrift d k hk w s :=
        hr_min ⟨s, hs_k⟩ (Finset.mem_univ _)
      have hne_min : cyclicDrift d k hk w s ≠ cyclicDrift d k hk w r_ex.1 := by
        intro heq
        exact Nat.find_min hex_nat hs_lt ⟨hs_k, heq⟩
      have hgt_min : cyclicDrift d k hk w r_ex.1 < cyclicDrift d k hk w s :=
        lt_of_le_of_ne hge_min hne_min.symm
      have hper := cyclicDrift_add_period d m w ho s
      have hrew : t₀ + j = s + k := by omega
      dsimp only [r₀, k] at ht₀_eq hgt_min hrew ⊢
      rw [hrew, hper]; omega
  refine ⟨r₀, hr₀_ok, fun r hr => ?_⟩
  by_contra hne_r
  have h1 := (hQ_iff r).mp hr
  have h2 := (hQ_iff r₀).mp hr₀_ok
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne_r) with hlt | hgt
  · have ha := h1 (r₀.1 - r.1) (by omega) (by omega)
    rw [show r.1 + (r₀.1 - r.1) = r₀.1 by omega] at ha
    have hb := h2 (k + r.1 - r₀.1) (by omega) (by omega)
    rw [show r₀.1 + (k + r.1 - r₀.1) = r.1 + k by omega] at hb
    dsimp only [k] at ha hb
    rw [cyclicDrift_add_period d m w ho r.1] at hb
    omega
  · have ha := h2 (r.1 - r₀.1) (by omega) (by omega)
    rw [show r₀.1 + (r.1 - r₀.1) = r.1 by omega] at ha
    have hb := h1 (k + r₀.1 - r.1) (by omega) (by omega)
    rw [show r.1 + (k + r₀.1 - r.1) = r₀.1 + k by omega] at hb
    dsimp only [k] at ha hb
    rw [cyclicDrift_add_period d m w ho r₀.1] at hb
    omega

/-- Exact count of length-`N` binary words having exactly `m` `true`s is `Nat.choose N m`. -/
private theorem card_parityOddCount_eq (N m : ℕ) :
    (Finset.univ.filter fun w : Fin N → Bool => parityOddCount N w = m).card = Nat.choose N m := by
  have hcard : (Finset.univ.filter fun w : Fin N → Bool => parityOddCount N w = m).card =
      (Finset.powersetCard m (Finset.univ : Finset (Fin N))).card := by
    refine Finset.card_bij (fun w _ => Finset.univ.filter fun i : Fin N => w i = true) ?_ ?_ ?_
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.subset_univ _, ?_⟩
      rw [← hw]; unfold parityOddCount; congr 1; ext i; simp
    · intro w₁ _ w₂ _ hEq
      funext i
      have hmem : i ∈ Finset.univ.filter (fun j : Fin N => w₁ j = true) ↔
          i ∈ Finset.univ.filter (fun j : Fin N => w₂ j = true) := by rw [hEq]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      cases h1 : w₁ i <;> cases h2 : w₂ i <;> simp [h1, h2] at hmem ⊢
    · intro s hs
      rw [Finset.mem_powersetCard] at hs
      refine ⟨fun i => decide (i ∈ s), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        unfold parityOddCount
        have heq : (Finset.univ.filter fun i : Fin N => i.1 < N ∧ decide (i ∈ s) = true) = s := by
          ext i; simp
        rw [heq, hs.2]
      · ext i; simp
  rw [hcard, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Exact Fuss–Catalan cardinality of `d`-slope ballot stopping words at length `d * m + 1`:
`((d - 1) * m + 1) * |BallotWords(d, m)| = Nat.choose (d * m) m`. -/
theorem card_ballotStopWords_eq {d : ℕ} (hd : 2 ≤ d) (m : ℕ) :
    ((d - 1) * m + 1) * (Finset.univ.filter (isBallotStopWord d (d * m + 1))).card =
      Nat.choose (d * m) m := by
  let k := d * m + 1
  have hk : 0 < k := Nat.succ_pos _
  let negFin : Fin k → Fin k := fun r => ⟨(k - r.1) % k, Nat.mod_lt _ hk⟩
  have hneg_add : ∀ r : Fin k, (r.1 + (negFin r).1) % k = 0 := fun r => by
    dsimp only [negFin]
    rw [Nat.add_mod_mod, show r.1 + (k - r.1) = k by omega, Nat.mod_self]
  have hneg_inv : ∀ r : Fin k, negFin (negFin r) = r := fun r => by
    apply Fin.ext; dsimp only [negFin]
    by_cases hr0 : r.1 = 0
    · simp [hr0]
    · have h1 : (k - r.1) % k = k - r.1 := Nat.mod_eq_of_lt (by omega)
      rw [h1, show k - (k - r.1) = r.1 by omega, Nat.mod_eq_of_lt r.2]
  have hrot_cancel : ∀ (r : Fin k) (w : Fin k → Bool), rotWord hk (negFin r) (rotWord hk r w) = w := fun r w => by
    rw [rotWord_add]
    have hfin : (⟨((negFin r).1 + r.1) % k, Nat.mod_lt _ hk⟩ : Fin k) = ⟨0, hk⟩ :=
      Fin.ext (by rw [add_comm]; exact hneg_add r)
    rw [hfin, rotWord_zero]
  have hbij : ((Finset.univ.filter (isBallotStopWord d k)) ×ˢ (Finset.univ : Finset (Fin k))).card =
      (Finset.univ.filter fun v : Fin k → Bool => parityOddCount k v = m).card := by
    refine Finset.card_bij (fun p _ => rotWord hk p.2 p.1) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true] at hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hlen := (isBallotStopWord_length_eq hd hp).1
      rw [parityOddCount_rotWord]; dsimp only [k] at hlen; nlinarith only [hlen, hd]
    · intro p₁ hp₁ p₂ hp₂ hEq
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true] at hp₁ hp₂
      let v := rotWord hk p₁.2 p₁.1
      have hv_odd : parityOddCount k v = m := by
        have hlen := (isBallotStopWord_length_eq hd hp₁).1
        dsimp only [v]; rw [parityOddCount_rotWord]; dsimp only [k] at hlen; nlinarith only [hlen, hd]
      have h1 : rotWord hk (negFin p₁.2) v = p₁.1 := hrot_cancel p₁.2 p₁.1
      have h2 : rotWord hk (negFin p₂.2) v = p₂.1 := by dsimp only [v]; rw [hEq]; exact hrot_cancel p₂.2 p₂.1
      obtain ⟨r_star, _, hr_uniq⟩ := existsUnique_rot_isBallotStopWord d m v hv_odd
      have hneg_eq : negFin p₁.2 = negFin p₂.2 := by
        rw [hr_uniq (negFin p₁.2) (by dsimp only; rwa [h1]), hr_uniq (negFin p₂.2) (by dsimp only; rwa [h2])]
      have hr_eq : p₁.2 = p₂.2 := by
        have := congrArg negFin hneg_eq; rwa [hneg_inv, hneg_inv] at this
      have hw_eq : p₁.1 = p₂.1 := by rw [← h1, ← h2, hneg_eq]
      exact Prod.ext hw_eq hr_eq
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      obtain ⟨s, hs, _⟩ := existsUnique_rot_isBallotStopWord d m v hv
      refine ⟨(rotWord hk s v, negFin s), ?_, ?_⟩
      · simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
        exact hs
      · exact hrot_cancel s v
  rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, card_parityOddCount_eq] at hbij
  have hbinom : ((d - 1) * m + 1) * Nat.choose (d * m + 1) m = (d * m + 1) * Nat.choose (d * m) m := by
    have h2 : (d * m + 1 - m) * Nat.choose (d * m + 1) m = (d * m + 1) * Nat.choose (d * m) m := by
      have hsym1 := Nat.choose_symm (show m ≤ d * m + 1 by nlinarith only [hd])
      have hsym2 := Nat.choose_symm (show m ≤ d * m by nlinarith only [hd])
      have hstep := Nat.add_one_mul_choose_eq (d * m) (d * m - m)
      have hsub1 : d * m + 1 - m = d * m - m + 1 := by
        have : m ≤ d * m := by nlinarith only [hd]
        omega
      rw [← hsub1, hsym1, hsym2] at hstep
      linarith only [hstep]
    have hsub : d * m + 1 - m = (d - 1) * m + 1 := by
      have hdm : m ≤ d * m := by nlinarith only [hd]
      have hmul : (d - 1) * m + m = d * m := by
        have : d = (d - 1) + 1 := by omega
        conv_rhs => rw [this]
        ring
      omega
    rwa [hsub] at h2
  have hmul : k * (((d - 1) * m + 1) * (Finset.univ.filter (isBallotStopWord d k)).card) =
      k * Nat.choose (d * m) m := by
    calc k * (((d - 1) * m + 1) * (Finset.univ.filter (isBallotStopWord d k)).card)
        = ((d - 1) * m + 1) * ((Finset.univ.filter (isBallotStopWord d k)).card * k) := by ring
      _ = ((d - 1) * m + 1) * Nat.choose k m := by rw [hbij]
      _ = k * Nat.choose (d * m) m := hbinom
  exact Nat.eq_of_mul_eq_mul_left hk hmul

/-- **Theorem 1.1 (`ballotStopDensity_exact`) — Exact Fuss–Catalan Stopping-Time PMF**:
for every `d ≥ 2` and `m : ℕ`,
`ballotStopDensity d (d * m + 1) = Nat.choose (d * m) m / (((d - 1) * m + 1) * 2 ^ (d * m + 1))`. -/
theorem ballotStopDensity_exact {d : ℕ} (hd : 2 ≤ d) (m : ℕ) :
    ballotStopDensity d (d * m + 1) =
      (Nat.choose (d * m) m : ℝ) / ((((d - 1) * m + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (d * m + 1)) := by
  rw [ballotStopDensity_eq_ssrwProb]
  unfold ssrwProb
  have hcardR : (((d - 1) * m + 1 : ℕ) : ℝ) *
      ((Finset.univ.filter (isBallotStopWord d (d * m + 1))).card : ℝ) = (Nat.choose (d * m) m : ℝ) := by
    exact_mod_cast card_ballotStopWords_eq hd m
  have hne1 : (((d - 1) * m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hne2 : (2 : ℝ) ^ (d * m + 1) ≠ 0 := by positivity
  rw [div_eq_div_iff hne2 (mul_ne_zero hne1 hne2)]
  linear_combination (2 : ℝ) ^ (d * m + 1) * hcardR

/-! ### Exact `d = 2` Catalan Telescoping Tail, Pure-Combinatorial Terras Density-`1`, & Diverging Mean -/

/-- Exact `d = 2` Catalan density at `2 * m + 1`:
`ballotStopDensity 2 (2 * m + 1) = Nat.choose (2 * m) m / ((m + 1) * 2 ^ (2 * m + 1))`. -/
theorem ballotStopDensity_two_exact (m : ℕ) :
    ballotStopDensity 2 (2 * m + 1) =
      (Nat.choose (2 * m) m : ℝ) / (((m + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (2 * m + 1)) := by
  have h := ballotStopDensity_exact (d := 2) (by decide) m
  simpa only [show 2 - 1 = 1 by decide, one_mul] using h

/-- **Theorem 1.2 (`ballotStopTailDensity_two_exact`) — Exact Catalan Telescoping Tail**:
for every `M : ℕ`,
`ballotStopTailDensity 2 (2 * M + 1) = Nat.choose (2 * M + 1) M / 2 ^ (2 * M + 1)`. -/
theorem ballotStopTailDensity_two_exact (M : ℕ) :
    ballotStopTailDensity 2 (2 * M + 1) =
      (Nat.choose (2 * M + 1) M : ℝ) / (2 : ℝ) ^ (2 * M + 1) := by
  induction M with
  | zero =>
      unfold ballotStopTailDensity ballotStopCumDensity
      simp only [mul_zero, zero_add, Finset.Icc_self, Finset.sum_singleton, Nat.choose_zero_right,
        pow_one, Nat.cast_one]
      have h0 := ballotStopDensity_two_exact 0
      norm_num at h0 ⊢; linarith only [h0]
  | succ M ih =>
      have hsplit : ballotStopCumDensity 2 (2 * (M + 1) + 1) =
          ballotStopCumDensity 2 (2 * M + 1) + ballotStopDensity 2 (2 * M + 2) +
            ballotStopDensity 2 (2 * M + 3) := by
        unfold ballotStopCumDensity
        rw [show 2 * (M + 1) + 1 = (2 * M + 2) + 1 by omega,
          Finset.sum_Icc_succ_top (by omega : 1 ≤ 2 * M + 2 + 1),
          show 2 * M + 2 = (2 * M + 1) + 1 by omega,
          Finset.sum_Icc_succ_top (by omega : 1 ≤ 2 * M + 1 + 1)]
      have heven : ballotStopDensity 2 (2 * M + 2) = 0 :=
        ballotStopDensity_eq_zero_of_not_dvd (by decide) (Or.inr (by omega))
      have htail : ballotStopTailDensity 2 (2 * (M + 1) + 1) =
          ballotStopTailDensity 2 (2 * M + 1) - ballotStopDensity 2 (2 * (M + 1) + 1) := by
        unfold ballotStopTailDensity
        rw [hsplit, heven]
        have h3 : 2 * M + 3 = 2 * (M + 1) + 1 := by omega
        rw [h3]; ring
      rw [htail, ih, ballotStopDensity_two_exact (M + 1)]
      -- Exact binomial identities:
      -- `2 * C(2M + 1, M) = C(2M + 2, M + 1)` and `(M + 2) * C(2M + 3, M + 1) = (2M + 3) * C(2M + 2, M + 1)`!
      have hb1 : 2 * Nat.choose (2 * M + 1) M = Nat.choose (2 * M + 2) (M + 1) := by
        have hpas := Nat.choose_succ_succ (2 * M + 1) M
        simp only [Nat.succ_eq_add_one] at hpas
        have hsym : Nat.choose (2 * M + 1) (M + 1) = Nat.choose (2 * M + 1) M := by
          have := Nat.choose_symm (show M + 1 ≤ 2 * M + 1 by omega)
          rw [show 2 * M + 1 - (M + 1) = M by omega] at this; exact this.symm
        rw [hsym, show 2 * M + 1 + 1 = 2 * M + 2 by omega] at hpas
        omega
      have hb2 : (M + 2) * Nat.choose (2 * M + 3) (M + 1) = (2 * M + 3) * Nat.choose (2 * M + 2) (M + 1) := by
        have hstep := Nat.add_one_mul_choose_eq (2 * M + 2) (M + 1)
        have hsym : Nat.choose (2 * M + 3) (M + 2) = Nat.choose (2 * M + 3) (M + 1) := by
          have := Nat.choose_symm (show M + 2 ≤ 2 * M + 3 by omega)
          rw [show 2 * M + 3 - (M + 2) = M + 1 by omega] at this; exact this.symm
        rw [hsym] at hstep; linarith only [hstep]
      have hb1R : 2 * (Nat.choose (2 * M + 1) M : ℝ) = (Nat.choose (2 * M + 2) (M + 1) : ℝ) := by
        exact_mod_cast hb1
      have hb2R : ((M + 2 : ℕ) : ℝ) * (Nat.choose (2 * M + 3) (M + 1) : ℝ) =
          ((2 * M + 3 : ℕ) : ℝ) * (Nat.choose (2 * M + 2) (M + 1) : ℝ) := by
        exact_mod_cast hb2
      have hpow : (2 : ℝ) ^ (2 * (M + 1) + 1) = 4 * (2 : ℝ) ^ (2 * M + 1) := by
        rw [show 2 * (M + 1) + 1 = (2 * M + 1) + 2 by omega, pow_add]; ring
      have hne1 : (2 : ℝ) ^ (2 * M + 1) ≠ 0 := by positivity
      have hne2 : (((M + 1 + 1 : ℕ) : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [hpow, show 2 * (M + 1) = 2 * M + 2 by omega]
      rw [show 2 * M + 2 + 1 = 2 * M + 3 by omega]
      field_simp [hne1, hne2]
      push_cast at hb2R ⊢
      nlinarith only [hb1R, hb2R]

/-- Elementary two-sided Wallis square bounds on the central binomial probability `C(2n, n) / 4^n`
(ZERO Stirling, ZERO integrals): `1 / (4 n + 1) ≤ (C(2n, n) / 2^(2n))^2 ≤ 1 / (2 n + 1)`. -/
theorem centralBinom_sq_bounds (n : ℕ) :
    1 / (4 * (n : ℝ) + 1) ≤ ((Nat.choose (2 * n) n : ℝ) / (2 : ℝ) ^ (2 * n)) ^ 2 ∧
      ((Nat.choose (2 * n) n : ℝ) / (2 : ℝ) ^ (2 * n)) ^ 2 ≤ 1 / (2 * (n : ℝ) + 1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      have hstep : ((Nat.choose (2 * (n + 1)) (n + 1) : ℝ) / (2 : ℝ) ^ (2 * (n + 1))) =
          ((2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 2)) * ((Nat.choose (2 * n) n : ℝ) / (2 : ℝ) ^ (2 * n)) := by
        have hb1 : (n + 1) * Nat.choose (2 * n + 2) (n + 1) = (2 * n + 2) * Nat.choose (2 * n + 1) n := by
          have := Nat.add_one_mul_choose_eq (2 * n + 1) n; linarith only [this]
        have hb2 : (n + 1) * Nat.choose (2 * n + 1) n = (2 * n + 1) * Nat.choose (2 * n) n := by
          have h1 := Nat.add_one_mul_choose_eq (2 * n) n
          have hsym : Nat.choose (2 * n + 1) (n + 1) = Nat.choose (2 * n + 1) n := by
            have := Nat.choose_symm (show n + 1 ≤ 2 * n + 1 by omega)
            rw [show 2 * n + 1 - (n + 1) = n by omega] at this; exact this.symm
          rw [hsym] at h1; linarith only [h1]
        have hb : (n + 1) * Nat.choose (2 * (n + 1)) (n + 1) = 2 * (2 * n + 1) * Nat.choose (2 * n) n := by
          have hmul : (n + 1) * ((n + 1) * Nat.choose (2 * n + 2) (n + 1)) =
              (n + 1) * (2 * (2 * n + 1) * Nat.choose (2 * n) n) := by
            calc (n + 1) * ((n + 1) * Nat.choose (2 * n + 2) (n + 1))
                = (n + 1) * ((2 * n + 2) * Nat.choose (2 * n + 1) n) := by rw [hb1]
              _ = (2 * n + 2) * ((n + 1) * Nat.choose (2 * n + 1) n) := by ring
              _ = (2 * n + 2) * ((2 * n + 1) * Nat.choose (2 * n) n) := by rw [hb2]
              _ = (n + 1) * (2 * (2 * n + 1) * Nat.choose (2 * n) n) := by ring
          exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos n) hmul
        have hbR : ((n : ℝ) + 1) * (Nat.choose (2 * (n + 1)) (n + 1) : ℝ) =
            2 * (2 * (n : ℝ) + 1) * (Nat.choose (2 * n) n : ℝ) := by exact_mod_cast hb
        have hpow : (2 : ℝ) ^ (2 * (n + 1)) = 4 * (2 : ℝ) ^ (2 * n) := by
          rw [show 2 * (n + 1) = 2 * n + 2 by omega, pow_add]; ring
        rw [hpow]
        have hne1 : (2 : ℝ) ^ (2 * n) ≠ 0 := by positivity
        have hne2 : 2 * (n : ℝ) + 2 ≠ 0 := by positivity
        field_simp [hne1, hne2]
        nlinarith only [hbR]
      rw [hstep, mul_pow]
      set r : ℝ := ((2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 2)) ^ 2
      have hr_nn : 0 ≤ r := sq_nonneg _
      have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      constructor
      · refine le_trans ?_ (mul_le_mul_of_nonneg_left ih.1 hr_nn)
        dsimp only [r]; rw [div_pow, mul_one_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
        push_cast
        have hdiff : (2 * (n : ℝ) + 1) ^ 2 * (4 * ((n : ℝ) + 1) + 1) -
            1 * ((2 * (n : ℝ) + 2) ^ 2 * (4 * (n : ℝ) + 1)) = 1 := by ring
        linarith only [hdiff]
      · refine le_trans (mul_le_mul_of_nonneg_left ih.2 hr_nn) ?_
        dsimp only [r]; rw [div_pow, mul_one_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
        push_cast
        have hdiff : 1 * ((2 * (n : ℝ) + 2) ^ 2 * (2 * (n : ℝ) + 1)) -
            (2 * (n : ℝ) + 1) ^ 2 * (2 * ((n : ℝ) + 1) + 1) = 2 * (n : ℝ) + 1 := by ring
        linarith only [hdiff, hn_nn]

/-- Elementary `1 / √(2 M + 3)` Catalan survival tail bound (ZERO Stirling!). -/
theorem ballotStopTailDensity_two_le (M : ℕ) :
    ballotStopTailDensity 2 (2 * M + 1) ≤ 1 / Real.sqrt (2 * (M : ℝ) + 3) := by
  rw [ballotStopTailDensity_two_exact]
  have hb : (Nat.choose (2 * M + 1) M : ℝ) / (2 : ℝ) ^ (2 * M + 1) =
      (Nat.choose (2 * (M + 1)) (M + 1) : ℝ) / (2 : ℝ) ^ (2 * (M + 1)) := by
    have hb1 : 2 * Nat.choose (2 * M + 1) M = Nat.choose (2 * M + 2) (M + 1) := by
      have hpas := Nat.choose_succ_succ (2 * M + 1) M
      simp only [Nat.succ_eq_add_one] at hpas
      have hsym : Nat.choose (2 * M + 1) (M + 1) = Nat.choose (2 * M + 1) M := by
        have := Nat.choose_symm (show M + 1 ≤ 2 * M + 1 by omega)
        rw [show 2 * M + 1 - (M + 1) = M by omega] at this; exact this.symm
      rw [hsym, show 2 * M + 1 + 1 = 2 * M + 2 by omega] at hpas
      omega
    have hb1R : 2 * (Nat.choose (2 * M + 1) M : ℝ) = (Nat.choose (2 * (M + 1)) (M + 1) : ℝ) := by
      exact_mod_cast hb1
    have hpow : (2 : ℝ) ^ (2 * (M + 1)) = 2 * (2 : ℝ) ^ (2 * M + 1) := by
      rw [show 2 * (M + 1) = (2 * M + 1) + 1 by omega, pow_succ]; ring
    rw [hpow, ← hb1R]
    have hne : (2 : ℝ) ^ (2 * M + 1) ≠ 0 := by positivity
    field_simp [hne]
  rw [hb]
  have hsq := (centralBinom_sq_bounds (M + 1)).2
  have hrew : 2 * ((M + 1 : ℕ) : ℝ) + 1 = 2 * (M : ℝ) + 3 := by push_cast; ring
  rw [hrew] at hsq
  have hrt := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq (by positivity), Real.sqrt_div (by norm_num), Real.sqrt_one] at hrt
  exact hrt

/-- **Theorem 1.3 (`terras_density_one_via_catalan`) — Pure-Combinatorial Terras Density-`1` Proof
(ZERO Chernoff, ZERO Stirling!)**:
both `ballotStopTailDensity 2 K → 0` and `terrasTailDensity K → 0`, hence `terrasCumDensity K → 1`. -/
theorem terras_density_one_via_catalan :
    Filter.Tendsto (ballotStopTailDensity 2) Filter.atTop (nhds 0) ∧
    Filter.Tendsto terrasTailDensity Filter.atTop (nhds 0) ∧
    Filter.Tendsto terrasCumDensity Filter.atTop (nhds 1) := by
  have hcat : Filter.Tendsto (ballotStopTailDensity 2) Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    refine ⟨2 * ⌈1 / ε ^ 2⌉₊ + 1, fun K hK => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (ballotStopTailDensity_nonneg 2 K)]
    have hmono := ballotStopTailDensity_antitone 2 hK
    have hbd := ballotStopTailDensity_two_le ⌈1 / ε ^ 2⌉₊
    have hlt : 1 / Real.sqrt (2 * (⌈1 / ε ^ 2⌉₊ : ℝ) + 3) < ε := by
      rw [div_lt_iff₀ (Real.sqrt_pos.mpr (by positivity))]
      have h1 : 1 / ε ^ 2 ≤ (⌈1 / ε ^ 2⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : 1 / ε ^ 2 < 2 * (⌈1 / ε ^ 2⌉₊ : ℝ) + 3 := by
        linarith only [h1, Nat.cast_nonneg (α := ℝ) ⌈1 / ε ^ 2⌉₊]
      have h3 : 1 < ε ^ 2 * (2 * (⌈1 / ε ^ 2⌉₊ : ℝ) + 3) := by
        have := (div_lt_iff₀ (sq_pos_of_pos hε)).mp h2
        linarith only [this]
      have h4 : (1 : ℝ) < (ε * Real.sqrt (2 * (⌈1 / ε ^ 2⌉₊ : ℝ) + 3)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]; exact h3
      have h5 := Real.sqrt_lt_sqrt (by norm_num) h4
      rw [Real.sqrt_one, Real.sqrt_sq (by positivity)] at h5
      exact h5
    exact lt_of_le_of_lt (le_trans hmono hbd) hlt
  have hter : Filter.Tendsto terrasTailDensity Filter.atTop (nhds 0) := by
    refine squeeze_zero terrasTailDensity_nonneg terrasTailDensity_le_ballotStopTailDensity_two hcat
  have hcum : Filter.Tendsto terrasCumDensity Filter.atTop (nhds 1) := by
    have hsub := tendsto_const_nhds (x := (1 : ℝ)) |>.sub hter
    simp only [sub_zero] at hsub
    refine hsub.congr fun K => ?_
    unfold terrasTailDensity; ring
  exact ⟨hcat, hter, hcum⟩

/-- **Theorem 1.4 (`ballotStop_two_mean_tendsto_atTop`) — Critical Null-Recurrence (`𝔼[σ_2] = +∞`)**:
although `ℙ(σ_2 < ∞) = 1`, the truncated expectation `∑_{k=1}^{2M+1} k * ballotStopDensity 2 k`
diverges to `+∞` at rate `Ω(√M)`. -/
theorem ballotStop_two_mean_tendsto_atTop :
    Filter.Tendsto (fun M : ℕ => ∑ k ∈ Finset.Icc 1 (2 * M + 1), (k : ℝ) * ballotStopDensity 2 k)
      Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro B
  refine ⟨⌈max B 0 * 8⌉₊ ^ 2 + 1, fun M hM => ?_⟩
  have hsum_ge : ∑ m ∈ Finset.range M, ((2 * m + 1 : ℕ) : ℝ) * ballotStopDensity 2 (2 * m + 1) ≤
      ∑ k ∈ Finset.Icc 1 (2 * M + 1), (k : ℝ) * ballotStopDensity 2 k := by
    have hinj : ∀ m₁ ∈ Finset.range M, ∀ m₂ ∈ Finset.range M, 2 * m₁ + 1 = 2 * m₂ + 1 → m₁ = m₂ := by
      intro _ _ _ _ h; omega
    have himg : (Finset.range M).image (fun m => 2 * m + 1) ⊆ Finset.Icc 1 (2 * M + 1) := by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨m, hm, rfl⟩
      exact Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hm; omega⟩
    calc ∑ m ∈ Finset.range M, ((2 * m + 1 : ℕ) : ℝ) * ballotStopDensity 2 (2 * m + 1)
        = ∑ k ∈ (Finset.range M).image (fun m : ℕ => 2 * m + 1), (k : ℝ) * ballotStopDensity 2 k := by
            rw [Finset.sum_image (f := fun k : ℕ => (k : ℝ) * ballotStopDensity 2 k) hinj]
      _ ≤ ∑ k ∈ Finset.Icc 1 (2 * M + 1), (k : ℝ) * ballotStopDensity 2 k :=
            Finset.sum_le_sum_of_subset_of_nonneg himg fun k _ _ =>
              mul_nonneg (Nat.cast_nonneg k) (ballotStopDensity_nonneg 2 k)
  have hterm_ge : ∀ m ∈ Finset.range M, 1 / (8 * Real.sqrt (M : ℝ)) ≤
      ((2 * m + 1 : ℕ) : ℝ) * ballotStopDensity 2 (2 * m + 1) := by
    intro m hm
    have hmM : m < M := Finset.mem_range.mp hm
    rw [ballotStopDensity_two_exact m]
    have hcb : 1 / Real.sqrt (4 * (m : ℝ) + 1) ≤ (Nat.choose (2 * m) m : ℝ) / (2 : ℝ) ^ (2 * m) := by
      have hlo := (centralBinom_sq_bounds m).1
      have hrt := Real.sqrt_le_sqrt hlo
      rwa [Real.sqrt_div (by norm_num), Real.sqrt_one, Real.sqrt_sq (by positivity)] at hrt
    have hrt_le : Real.sqrt (4 * (m : ℝ) + 1) ≤ 2 * Real.sqrt (M : ℝ) := by
      have hsq : 4 * (m : ℝ) + 1 ≤ 4 * (M : ℝ) := by
        have hM1 : (m : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast hmM
        linarith only [hM1]
      calc Real.sqrt (4 * (m : ℝ) + 1) ≤ Real.sqrt (4 * (M : ℝ)) := Real.sqrt_le_sqrt hsq
        _ = Real.sqrt 4 * Real.sqrt (M : ℝ) := Real.sqrt_mul (by norm_num) _
        _ = 2 * Real.sqrt (M : ℝ) := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
    have hrtM_pos : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr hMpos
    have hcb2 : 1 / (2 * Real.sqrt (M : ℝ)) ≤ (Nat.choose (2 * m) m : ℝ) / (2 : ℝ) ^ (2 * m) :=
      le_trans (one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity)) hrt_le) hcb
    have hpow : (2 : ℝ) ^ (2 * m + 1) = 2 * (2 : ℝ) ^ (2 * m) := by rw [pow_succ]; ring
    have hrew : ((2 * m + 1 : ℕ) : ℝ) * ((Nat.choose (2 * m) m : ℝ) / (((m + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (2 * m + 1))) =
        (((2 * m + 1 : ℕ) : ℝ) / (2 * ((m + 1 : ℕ) : ℝ))) * ((Nat.choose (2 * m) m : ℝ) / (2 : ℝ) ^ (2 * m)) := by
      rw [hpow]; ring
    rw [hrew]
    have hfrac : (1 / 4 : ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ) / (2 * ((m + 1 : ℕ) : ℝ)) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      push_cast; linarith only [Nat.cast_nonneg (α := ℝ) m]
    have hmul := mul_le_mul hfrac hcb2 (by positivity) (by positivity)
    linarith only [hmul, show (1 / 4 : ℝ) * (1 / (2 * Real.sqrt (M : ℝ))) = 1 / (8 * Real.sqrt (M : ℝ)) by ring]
  have hsum_lb : Real.sqrt (M : ℝ) / 8 ≤ ∑ m ∈ Finset.range M, ((2 * m + 1 : ℕ) : ℝ) * ballotStopDensity 2 (2 * m + 1) := by
    have h1 := Finset.sum_le_sum hterm_ge
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
    have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
    have hrt_pos : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr hMpos
    have hrew : (M : ℝ) * (1 / (8 * Real.sqrt (M : ℝ))) = Real.sqrt (M : ℝ) / 8 := by
      rw [mul_one_div, div_eq_div_iff (by positivity) (by norm_num)]
      have hsq := Real.mul_self_sqrt hMpos.le
      nlinarith only [hsq]
    rwa [hrew] at h1
  have hB_le : B ≤ Real.sqrt (M : ℝ) / 8 := by
    have h1 : (⌈max B 0 * 8⌉₊ : ℝ) ≤ Real.sqrt (M : ℝ) := by
      have hsq : (⌈max B 0 * 8⌉₊ : ℝ) ^ 2 ≤ (M : ℝ) := by
        exact_mod_cast le_trans (Nat.le_add_right _ 1) hM
      have := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (Nat.cast_nonneg _)] at this
    have h2 : max B 0 * 8 ≤ (⌈max B 0 * 8⌉₊ : ℝ) := Nat.le_ceil _
    linarith only [h1, h2, le_max_left B 0]
  linarith only [hB_le, hsum_lb, hsum_ge]

end FussCatalanBallot

/-! ## Part 2: Exact Algebraic Stopping-Probability Equation `p_d = (1 / 2) * (1 + p_d ^ d)`, Golden Ratio `d = 3`, & Exact Conditioned Expectation -/

section FussCatalanAlgebraicRoots

/-- Exact `d`-slope stopping probability `p_d := sup_K ℙ(σ_d ≤ K)`. -/
noncomputable def ballotStopProb (d : ℕ) : ℝ :=
  sSup (Set.range (ballotStopCumDensity d))

/-- Truncated finite-event expectation `∑_{k = 1}^{d * M + 1} k * ℙ(σ_d = k)`. -/
noncomputable def ballotStopMeanTrunc (d M : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 (d * M + 1), (k : ℝ) * ballotStopDensity d k

/-- Exact finite-event expectation `𝔼[σ_d · 1_{σ_d < ∞}] := sup_M ballotStopMeanTrunc d M`. -/
noncomputable def ballotStopMean (d : ℕ) : ℝ :=
  sSup (Set.range (ballotStopMeanTrunc d))

theorem ballotStopCumDensity_bddAbove (d : ℕ) : BddAbove (Set.range (ballotStopCumDensity d)) :=
  ⟨1, by rintro _ ⟨K, rfl⟩; exact ballotStopCumDensity_le_one d K⟩

theorem tendsto_ballotStopCumDensity (d : ℕ) :
    Filter.Tendsto (ballotStopCumDensity d) Filter.atTop (nhds (ballotStopProb d)) :=
  tendsto_atTop_ciSup (ballotStopCumDensity_mono d) (ballotStopCumDensity_bddAbove d)

theorem ballotStopCumDensity_le_ballotStopProb (d K : ℕ) :
    ballotStopCumDensity d K ≤ ballotStopProb d :=
  le_ciSup (ballotStopCumDensity_bddAbove d) K

theorem ballotStopProb_le_one (d : ℕ) : ballotStopProb d ≤ 1 :=
  ciSup_le (ballotStopCumDensity_le_one d)

theorem ballotStopProb_two : ballotStopProb 2 = 1 := by
  have h1 : Filter.Tendsto (ballotStopCumDensity 2) Filter.atTop (nhds 1) := by
    have hsub := tendsto_const_nhds (x := (1 : ℝ)) |>.sub terras_density_one_via_catalan.1
    simp only [sub_zero] at hsub
    refine hsub.congr fun K => ?_
    unfold ballotStopTailDensity; ring
  exact tendsto_nhds_unique (tendsto_ballotStopCumDensity 2) h1

/-- Exact `r`-drop ballot word predicate on `Fin L → Bool`: final weight sum is `-r` and every strict
prefix `j < L` stays strictly above `-r`. -/
private def dropRWord (d r L : ℕ) (w : Fin L → Bool) : Prop :=
  (d : ℤ) * (parityOddCount L w : ℤ) - (L : ℤ) = -(r : ℤ) ∧
    ∀ j < L, -(r : ℤ) < (d : ℤ) * (parityOddCount j w : ℤ) - (j : ℤ)

/-- Probability of an `r`-drop ballot word of length `d * m + r`. -/
private noncomputable def dropRProb (d r m : ℕ) : ℝ :=
  ssrwProb (d * m + r) (dropRWord d r (d * m + r))

private theorem dropRProb_nonneg (d r m : ℕ) : 0 ≤ dropRProb d r m :=
  ssrwProb_nonneg _ _

private theorem dropRProb_zero_zero (d : ℕ) : dropRProb d 0 0 = 1 := by
  unfold dropRProb ssrwProb dropRWord
  simp only [mul_zero, add_zero, pow_zero, div_one, Nat.cast_zero, neg_zero]
  have hcard : (@Finset.filter (Fin 0 → Bool)
      (fun w => (d : ℤ) * (parityOddCount 0 w : ℤ) - 0 = 0 ∧
        ∀ j < 0, (0 : ℤ) < (d : ℤ) * (parityOddCount j w : ℤ) - (j : ℤ))
      (fun a => Classical.propDecidable _) Finset.univ).card = 1 := by
    have huniv : (@Finset.filter (Fin 0 → Bool)
        (fun w => (d : ℤ) * (parityOddCount 0 w : ℤ) - 0 = 0 ∧
          ∀ j < 0, (0 : ℤ) < (d : ℤ) * (parityOddCount j w : ℤ) - (j : ℤ))
        (fun a => Classical.propDecidable _) Finset.univ) = Finset.univ := by
      ext w; simp [parityOddCount_zero]
    rw [huniv, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, pow_zero]
  exact_mod_cast hcard

private theorem dropRProb_zero_succ {d : ℕ} (hd : 2 ≤ d) (m : ℕ) : dropRProb d 0 (m + 1) = 0 := by
  unfold dropRProb ssrwProb dropRWord
  have hemp : (Finset.univ.filter fun w : Fin (d * (m + 1) + 0) → Bool =>
      (d : ℤ) * (parityOddCount (d * (m + 1) + 0) w : ℤ) - ((d * (m + 1) + 0 : ℕ) : ℤ) = -(0 : ℕ) ∧
      ∀ j < d * (m + 1) + 0, -(0 : ℕ) < (d : ℤ) * (parityOddCount j w : ℤ) - (j : ℤ)) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro w _ hw
    have h0 := hw.2 0 (by nlinarith only [hd])
    simp [parityOddCount_zero] at h0
  rw [show @Finset.filter (Fin (d * (m + 1) + 0) → Bool) _ (fun a => Classical.propDecidable _) Finset.univ =
      Finset.univ.filter (fun w : Fin (d * (m + 1) + 0) → Bool =>
        (d : ℤ) * (parityOddCount (d * (m + 1) + 0) w : ℤ) - ((d * (m + 1) + 0 : ℕ) : ℤ) = -(0 : ℕ) ∧
        ∀ j < d * (m + 1) + 0, -(0 : ℕ) < (d : ℤ) * (parityOddCount j w : ℤ) - (j : ℤ)) by ext w; simp]
  rw [hemp, Finset.card_empty, Nat.cast_zero, zero_div]

/-- Exact equivalence `dropRWord d 1 L w ↔ isBallotStopWord d L w` for `d ≥ 2`. -/
private theorem dropRWord_one_iff {d : ℕ} (hd : 2 ≤ d) (L : ℕ) (w : Fin L → Bool) :
    dropRWord d 1 L w ↔ isBallotStopWord d L w := by
  unfold dropRWord isBallotStopWord
  constructor
  · rintro ⟨hend, hstrict⟩
    have hL1 : 1 ≤ L := by
      by_contra h0
      have hL0 : L = 0 := by omega
      subst hL0; simp [parityOddCount_zero] at hend
    refine ⟨hL1, by omega, fun j hj1 hjL => ?_⟩
    have h := hstrict j hjL
    omega
  · intro hw
    have hlen := (isBallotStopWord_length_eq hd hw).1
    refine ⟨by omega, fun j hjL => ?_⟩
    by_cases hj0 : j = 0
    · subst hj0; simp [parityOddCount_zero]
    · have h := hw.2.2 j (by omega) hjL
      omega

private theorem ssrwSplitEquiv_symm_left {a b : ℕ} (w₁ : Fin a → Bool) (w₂ : Fin b → Bool)
    {k : ℕ} (hk : k < a + b) (hi : k < a) :
    (ssrwSplitEquiv a b).symm (w₁, w₂) ⟨k, hk⟩ = w₁ ⟨k, hi⟩ := by
  dsimp only [ssrwSplitEquiv, Equiv.coe_fn_symm_mk]
  simp [hi]

private theorem ssrwSplitEquiv_symm_right {a b : ℕ} (w₁ : Fin a → Bool) (w₂ : Fin b → Bool)
    {k : ℕ} (hk : k < a + b) (hi : a ≤ k) :
    (ssrwSplitEquiv a b).symm (w₁, w₂) ⟨k, hk⟩ = w₂ ⟨k - a, by omega⟩ := by
  dsimp only [ssrwSplitEquiv, Equiv.coe_fn_symm_mk]
  have hnot : ¬ (k < a) := by omega
  simp [hnot]

/-- Helper: splitting `parityOddCount` across `(ssrwSplitEquiv a b).symm (w₁, w₂)` transported to `Fin L`. -/
private theorem parityOddCount_concat {a b L : ℕ} (hadd : a + b = L)
    (w₁ : Fin a → Bool) (w₂ : Fin b → Bool) :
    let w : Fin L → Bool := fun i =>
      (ssrwSplitEquiv a b).symm (w₁, w₂) ⟨i.1, by omega⟩
    (∀ j ≤ a, parityOddCount j w = parityOddCount j w₁) ∧
    (∀ j ≤ b, parityOddCount (a + j) w = parityOddCount a w₁ + parityOddCount j w₂) := by
  intro w
  have h1 : ∀ j ≤ a, parityOddCount j w = parityOddCount j w₁ := by
    intro j hj
    induction j with
    | zero => simp [parityOddCount_zero]
    | succ j ih =>
        rw [parityOddCount_succ (by omega) w, parityOddCount_succ (by omega) w₁, ih (by omega)]
        have hwj : w ⟨j, by omega⟩ = w₁ ⟨j, by omega⟩ :=
          ssrwSplitEquiv_symm_left w₁ w₂ (k := j) (by omega) (by omega)
        rw [hwj]
  have h2 : ∀ j ≤ b, parityOddCount (a + j) w = parityOddCount a w₁ + parityOddCount j w₂ := by
    intro j hj
    induction j with
    | zero => simpa [parityOddCount_zero] using h1 a le_rfl
    | succ j ih =>
        rw [show a + (j + 1) = (a + j) + 1 by omega,
          parityOddCount_succ (by omega) w, parityOddCount_succ (by omega) w₂, ih (by omega), add_assoc]
        have hwj : w ⟨a + j, by omega⟩ = w₂ ⟨j, by omega⟩ := by
          simpa using ssrwSplitEquiv_symm_right w₁ w₂ (k := a + j) (by omega) (by omega)
        rw [hwj]
  exact ⟨h1, h2⟩

/-- Discrete IVT for `Q(j) = d * parityOddCount j w - j`: if `Q(L) ≤ -1`, there exists a first
`t ≤ L` with `Q(t) = -1` (and `1 ≤ t`, `∀ j < t, 0 ≤ Q(j)`). -/
private theorem exists_first_drop_one {d L : ℕ} (hd : 2 ≤ d) (w : Fin L → Bool)
    (hL : (d : ℤ) * (parityOddCount L w : ℤ) - (L : ℤ) ≤ -1) :
    ∃ t ≤ L, 1 ≤ t ∧ (d : ℤ) * (parityOddCount t w : ℤ) - (t : ℤ) = -1 ∧
      ∀ j < t, (0 : ℤ) ≤ (d : ℤ) * (parityOddCount j w : ℤ) - (j : ℤ) := by
  have hex : ∃ t : ℕ, t ≤ L ∧ (d : ℤ) * (parityOddCount t w : ℤ) - (t : ℤ) ≤ -1 := ⟨L, le_rfl, hL⟩
  set t := Nat.find hex
  have ht_le : t ≤ L := (Nat.find_spec hex).1
  have ht_neg : (d : ℤ) * (parityOddCount t w : ℤ) - (t : ℤ) ≤ -1 := (Nat.find_spec hex).2
  have ht1 : 1 ≤ t := by
    by_contra h0
    have ht0 : t = 0 := by omega
    rw [ht0, parityOddCount_zero] at ht_neg; omega
  have hprev : ∀ j < t, (0 : ℤ) ≤ (d : ℤ) * (parityOddCount j w : ℤ) - (j : ℤ) := by
    intro j hj
    have hnot := Nat.find_min hex hj
    push Not at hnot
    have := hnot (le_trans (le_of_lt hj) ht_le)
    omega
  have hprev1 := hprev (t - 1) (by omega)
  have hstep : parityOddCount t w = parityOddCount (t - 1) w + if w ⟨t - 1, by omega⟩ = true then 1 else 0 := by
    have h1 := parityOddCount_succ (k := t - 1) (by omega : t - 1 < L) w
    rwa [Nat.sub_add_cancel ht1] at h1
  have hteq : (d : ℤ) * (parityOddCount t w : ℤ) - (t : ℤ) = -1 := by
    cases hlast : w ⟨t - 1, by omega⟩
    · rw [hlast] at hstep; simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hstep
      have htZ : (t : ℤ) = ((t - 1 : ℕ) : ℤ) + 1 := by exact_mod_cast (Nat.sub_add_cancel ht1).symm
      rw [hstep, htZ] at ht_neg ⊢; omega
    · rw [hlast] at hstep; simp only [↓reduceIte] at hstep
      have htZ : (t : ℤ) = ((t - 1 : ℕ) : ℤ) + 1 := by exact_mod_cast (Nat.sub_add_cancel ht1).symm
      rw [hstep, htZ] at ht_neg
      push_cast at ht_neg
      nlinarith only [hd, hprev1, ht_neg]
  exact ⟨t, ht_le, ht1, hteq, hprev⟩

/-- **Exact 1D Cauchy-Product Recurrence for `dropRProb`**:
for every `d ≥ 2`, `r : ℕ`, `m : ℕ`,
`dropRProb d (r + 1) m = ∑ i ∈ Finset.range (m + 1), ballotStopDensity d (d * i + 1) * dropRProb d r (m - i)`. -/
private theorem dropRProb_succ {d : ℕ} (hd : 2 ≤ d) (r m : ℕ) :
    dropRProb d (r + 1) m =
      ∑ i ∈ Finset.range (m + 1), ballotStopDensity d (d * i + 1) * dropRProb d r (m - i) := by
  let L := d * m + (r + 1)
  have hcard_eq : (Finset.univ.filter (dropRWord d (r + 1) L)).card =
      ∑ i ∈ Finset.range (m + 1),
        (Finset.univ.filter (isBallotStopWord d (d * i + 1))).card *
        (Finset.univ.filter (dropRWord d r (d * (m - i) + r))).card := by
    let part : ℕ → Finset (Fin L → Bool) := fun i =>
      Finset.univ.filter fun w : Fin L → Bool =>
        dropRWord d (r + 1) L w ∧
        d * i + 1 ≤ L ∧
        (d : ℤ) * (parityOddCount (d * i + 1) w : ℤ) - ((d * i + 1 : ℕ) : ℤ) = -1 ∧
        ∀ j < d * i + 1, (0 : ℤ) ≤ (d : ℤ) * (parityOddCount j w : ℤ) - (j : ℤ)
    have hdisj : Set.PairwiseDisjoint (Finset.range (m + 1) : Set ℕ) part := by
      intro i₁ _ i₂ _ hne
      dsimp only [Function.onFun, part]
      rw [Finset.disjoint_left]
      intro w hw₁ hw₂
      have h1 := (Finset.mem_filter.mp hw₁).2
      have h2 := (Finset.mem_filter.mp hw₂).2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hlt' : d * i₁ + 1 < d * i₂ + 1 := by nlinarith only [hd, hlt]
        have := h2.2.2.2 (d * i₁ + 1) hlt'; omega
      · have hgt' : d * i₂ + 1 < d * i₁ + 1 := by nlinarith only [hd, hgt]
        have := h1.2.2.2 (d * i₂ + 1) hgt'; omega
    have hunion : (Finset.range (m + 1)).biUnion part = Finset.univ.filter (dropRWord d (r + 1) L) := by
      ext w
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_univ, true_and, part]
      constructor
      · rintro ⟨_, _, hw, _⟩; exact hw
      · intro hw
        have hL_neg : (d : ℤ) * (parityOddCount L w : ℤ) - (L : ℤ) ≤ -1 := by
          have := hw.1; omega
        obtain ⟨t, htL, ht1, hteq, hprev⟩ := exists_first_drop_one hd w hL_neg
        set i := parityOddCount t w
        have ht_eq : t = d * i + 1 := by omega
        have hi_le : i ≤ m := by
          have ho_tot : parityOddCount L w = m := by
            have h1 := hw.1; dsimp only [L] at h1; push_cast at h1; nlinarith only [hd, h1]
          have hmono := parityOddCount_mono htL w
          omega
        exact ⟨i, by omega, hw, by omega, by rwa [← ht_eq], fun j hj => hprev j (by omega)⟩
    have hpart_card : ∀ i ∈ Finset.range (m + 1),
        (part i).card =
          (Finset.univ.filter (isBallotStopWord d (d * i + 1))).card *
          (Finset.univ.filter (dropRWord d r (d * (m - i) + r))).card := by
      intro i hi
      have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hadd : (d * i + 1) + (d * (m - i) + r) = L := by
        dsimp only [L]
        have hdm : d * i + d * (m - i) = d * m := by rw [← mul_add, Nat.add_sub_of_le him]
        omega
      rw [← Finset.card_product]
      refine Finset.card_bij
        (fun w _ => (fun j : Fin (d * i + 1) => w ⟨j.1, by omega⟩,
                     fun j : Fin (d * (m - i) + r) => w ⟨(d * i + 1) + j.1, by omega⟩)) ?_ ?_ ?_
      · intro w hw
        simp only [part, Finset.mem_filter, Finset.mem_univ, true_and] at hw
        simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
        let w₁ : Fin (d * i + 1) → Bool := fun j => w ⟨j.1, by omega⟩
        let w₂ : Fin (d * (m - i) + r) → Bool := fun j => w ⟨(d * i + 1) + j.1, by omega⟩
        have hw_eq : w = fun j : Fin L => (ssrwSplitEquiv (d * i + 1) (d * (m - i) + r)).symm (w₁, w₂) ⟨j.1, by omega⟩ := by
          funext j
          by_cases hlt : j.1 < d * i + 1
          · rw [ssrwSplitEquiv_symm_left w₁ w₂ (by omega) hlt]
          · rw [ssrwSplitEquiv_symm_right w₁ w₂ (by omega) (by omega)]
            dsimp only [w₂]; congr 1; exact Fin.ext (show j.1 = (d * i + 1) + (j.1 - (d * i + 1)) by omega)
        have hc := parityOddCount_concat hadd w₁ w₂
        rw [← hw_eq] at hc
        constructor
        · rw [← dropRWord_one_iff hd]
          refine ⟨by rw [← hc.1 (d * i + 1) le_rfl]; exact hw.2.2.1, fun j hj => ?_⟩
          rw [← hc.1 j (le_of_lt hj)]; have := hw.2.2.2 j hj; omega
        · refine ⟨?_, fun j hj => ?_⟩
          · have htot : parityOddCount L w = parityOddCount (d * i + 1) w₁ + parityOddCount (d * (m - i) + r) w₂ :=
              (congrArg (fun n => parityOddCount n w) hadd).symm.trans (hc.2 (d * (m - i) + r) le_rfl)
            have h1 := hw.1.1; have h2 := hw.2.2.1
            have ha := hc.1 (d * i + 1) le_rfl
            have hL_cast : (L : ℤ) = ((d * i + 1 : ℕ) : ℤ) + ((d * (m - i) + r : ℕ) : ℤ) := by exact_mod_cast hadd.symm
            rw [htot, ← ha] at h1; push_cast at h1 h2 hL_cast ⊢; linarith only [h1, h2, hL_cast]
          · have hmid := hc.2 j (le_of_lt hj)
            have hst := hw.1.2 ((d * i + 1) + j) (by omega)
            have h2 := hw.2.2.1
            have ha := hc.1 (d * i + 1) le_rfl
            rw [hmid, ← ha] at hst; push_cast at hst h2 ⊢; linarith only [hst, h2]
      · intro w₁ _ w₂ _ hEq
        have h1 := congrArg Prod.fst hEq
        have h2 := congrArg Prod.snd hEq
        funext j
        by_cases hj : j.1 < d * i + 1
        · exact congrFun h1 ⟨j.1, hj⟩
        · have h : w₁ ⟨(d * i + 1) + (j.1 - (d * i + 1)), by omega⟩ =
              w₂ ⟨(d * i + 1) + (j.1 - (d * i + 1)), by omega⟩ :=
            congrFun h2 ⟨j.1 - (d * i + 1), by omega⟩
          have hfin : (⟨(d * i + 1) + (j.1 - (d * i + 1)), by omega⟩ : Fin L) = j :=
            Fin.ext (show (d * i + 1) + (j.1 - (d * i + 1)) = j.1 by omega)
          rwa [hfin] at h
      · intro p hp
        simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        let w : Fin L → Bool := fun j => (ssrwSplitEquiv (d * i + 1) (d * (m - i) + r)).symm (p.1, p.2) ⟨j.1, by omega⟩
        have hc := parityOddCount_concat hadd p.1 p.2
        have hp1 : dropRWord d 1 (d * i + 1) p.1 := (dropRWord_one_iff hd _ _).mpr hp.1
        refine ⟨w, ?_, ?_⟩
        · simp only [part, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨⟨?_, fun j hj => ?_⟩, by omega, ?_, fun j hj => ?_⟩
          · have htot : parityOddCount L w = parityOddCount (d * i + 1) p.1 + parityOddCount (d * (m - i) + r) p.2 :=
              (congrArg (fun n => parityOddCount n w) hadd).symm.trans (hc.2 (d * (m - i) + r) le_rfl)
            have hL_cast : (L : ℤ) = ((d * i + 1 : ℕ) : ℤ) + ((d * (m - i) + r : ℕ) : ℤ) := by exact_mod_cast hadd.symm
            have h1 := hp1.1; have h2 := hp.2.1
            rw [htot]; push_cast at h1 h2 hL_cast ⊢
            linarith only [h1, h2, hL_cast]
          · by_cases hja : j < d * i + 1
            · dsimp only [w]; rw [hc.1 j (le_of_lt hja)]; have := hp1.2 j hja; omega
            · set j₂ := j - (d * i + 1)
              have hj_eq : j = (d * i + 1) + j₂ := by omega
              have hmid := hc.2 j₂ (by omega)
              have h1 := hp1.1; have h2 := hp.2.2 j₂ (by omega)
              dsimp only [w]; rw [hj_eq, hmid]; push_cast at h1 h2 ⊢; linarith only [h1, h2]
          · dsimp only [w]; rw [hc.1 (d * i + 1) le_rfl]; exact hp1.1
          · dsimp only [w]; rw [hc.1 j (le_of_lt hj)]; have := hp1.2 j hj; omega
        · apply Prod.ext
          · funext j; exact ssrwSplitEquiv_symm_left p.1 p.2 (by omega) j.2
          · funext j
            simpa using ssrwSplitEquiv_symm_right p.1 p.2 (k := (d * i + 1) + j.1) (by omega) (by omega)
    rw [← hunion, Finset.card_biUnion hdisj]
    exact Finset.sum_congr rfl hpart_card
  have hdecL : (@Finset.filter (Fin L → Bool) (dropRWord d (r + 1) L)
      (fun a => Classical.propDecidable _) Finset.univ).card =
      (Finset.univ.filter (dropRWord d (r + 1) L)).card := by congr 1
  unfold dropRProb
  dsimp only [L] at hcard_eq hdecL
  conv_lhs => unfold ssrwProb
  rw [hdecL, hcard_eq, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi => ?_
  have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [ballotStopDensity_eq_ssrwProb]
  unfold ssrwProb
  rw [show @Finset.filter (Fin (d * i + 1) → Bool) (isBallotStopWord d (d * i + 1))
      (fun a => Classical.propDecidable _) Finset.univ =
      Finset.univ.filter (isBallotStopWord d (d * i + 1)) by ext w; simp]
  rw [show @Finset.filter (Fin (d * (m - i) + r) → Bool) (dropRWord d r (d * (m - i) + r))
      (fun a => Classical.propDecidable _) Finset.univ =
      Finset.univ.filter (dropRWord d r (d * (m - i) + r)) by ext w; simp]
  have hpow : (2 : ℝ) ^ (d * m + (r + 1)) = (2 : ℝ) ^ (d * i + 1) * (2 : ℝ) ^ (d * (m - i) + r) := by
    rw [← pow_add]
    congr 1
    have hdm : d * i + d * (m - i) = d * m := by rw [← mul_add, Nat.add_sub_of_le him]
    omega
  rw [Nat.cast_mul, hpow, mul_div_mul_comm]

/-- **Exact First-Step `true :: tail` Recurrence**:
for every `d ≥ 2` and `m : ℕ`,
`ballotStopDensity d (d * (m + 1) + 1) = (1 / 2) * dropRProb d d m`. -/
private theorem ballotStopDensity_succ_eq_half_dropRProb {d : ℕ} (hd : 2 ≤ d) (m : ℕ) :
    ballotStopDensity d (d * (m + 1) + 1) = (1 / 2) * dropRProb d d m := by
  let L := d * (m + 1) + 1
  have hadd : 1 + (d * m + d) = L := by dsimp only [L]; ring
  have hcard : (Finset.univ.filter (isBallotStopWord d L)).card =
      (Finset.univ.filter (dropRWord d d (d * m + d))).card := by
    refine Finset.card_bij (fun w _ => fun j : Fin (d * m + d) => w ⟨1 + j.1, by omega⟩) ?_ ?_ ?_
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      have hw_drop := (dropRWord_one_iff hd L w).mpr hw
      have hw0 : w ⟨0, by omega⟩ = true := by
        cases h0 : w ⟨0, by omega⟩
        · have h1 := hw.2.2 1 le_rfl (by dsimp only [L]; nlinarith only [hd])
          rw [parityOddCount_succ (by omega), parityOddCount_zero, h0] at h1
          simp at h1
        · rfl
      let w₁ : Fin 1 → Bool := fun _ => true
      let w₂ : Fin (d * m + d) → Bool := fun j => w ⟨1 + j.1, by omega⟩
      have hw_eq : w = fun j : Fin L => (ssrwSplitEquiv 1 (d * m + d)).symm (w₁, w₂) ⟨j.1, by omega⟩ := by
        funext j
        by_cases hlt : j.1 < 1
        · rw [ssrwSplitEquiv_symm_left w₁ w₂ (by omega) hlt]
          dsimp only [w₁]
          have hj0 : j = ⟨0, by omega⟩ := Fin.ext (show j.1 = 0 by omega)
          rw [hj0, hw0]
        · rw [ssrwSplitEquiv_symm_right w₁ w₂ (by omega) (by omega)]
          dsimp only [w₂]; congr 1; exact Fin.ext (show j.1 = 1 + (j.1 - 1) by omega)
      have hc := parityOddCount_concat hadd w₁ w₂
      rw [← hw_eq] at hc
      have ho1 : parityOddCount 1 w₁ = 1 := by
        rw [parityOddCount_succ (by omega), parityOddCount_zero]; simp [w₁]
      refine ⟨?_, fun j hj => ?_⟩
      · have htot : parityOddCount L w = parityOddCount 1 w₁ + parityOddCount (d * m + d) w₂ :=
          (congrArg (fun n => parityOddCount n w) hadd).symm.trans (hc.2 (d * m + d) le_rfl)
        rw [ho1] at htot
        have h1 := hw_drop.1
        have hL_cast : (L : ℤ) = 1 + ((d * m + d : ℕ) : ℤ) := by exact_mod_cast hadd.symm
        rw [htot] at h1; push_cast at h1 hL_cast ⊢; linarith only [h1, hL_cast]
      · have hmid := hc.2 j (le_of_lt hj)
        rw [ho1] at hmid
        have hst := hw_drop.2 (1 + j) (by omega)
        rw [hmid] at hst; push_cast at hst ⊢; linarith only [hst]
    · intro w₁ hw₁ w₂ hw₂ hEq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw₁ hw₂
      have h0_eq : ∀ w, isBallotStopWord d L w → w ⟨0, by omega⟩ = true := fun w hw => by
        cases h0 : w ⟨0, by omega⟩
        · have h1 := hw.2.2 1 le_rfl (by dsimp only [L]; nlinarith only [hd])
          rw [parityOddCount_succ (by omega), parityOddCount_zero, h0] at h1
          simp at h1
        · rfl
      funext j
      by_cases hj : j.1 = 0
      · have hfin : j = ⟨0, by omega⟩ := Fin.ext hj
        rw [hfin, h0_eq w₁ hw₁, h0_eq w₂ hw₂]
      · have h := congrFun hEq ⟨j.1 - 1, by omega⟩
        have hfin : (⟨1 + (j.1 - 1), by omega⟩ : Fin L) = j := Fin.ext (show 1 + (j.1 - 1) = j.1 by omega)
        rwa [hfin] at h
    · intro w₂ hw₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw₂
      let w₁ : Fin 1 → Bool := fun _ => true
      let w : Fin L → Bool := fun j => (ssrwSplitEquiv 1 (d * m + d)).symm (w₁, w₂) ⟨j.1, by omega⟩
      have hc := parityOddCount_concat hadd w₁ w₂
      have ho1 : parityOddCount 1 w₁ = 1 := by
        rw [parityOddCount_succ (by omega), parityOddCount_zero]; simp [w₁]
      refine ⟨w, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← dropRWord_one_iff hd]
        refine ⟨?_, fun j hj => ?_⟩
        · have htot : parityOddCount L w = parityOddCount 1 w₁ + parityOddCount (d * m + d) w₂ :=
            (congrArg (fun n => parityOddCount n w) hadd).symm.trans (hc.2 (d * m + d) le_rfl)
          rw [ho1] at htot
          have hL_cast : (L : ℤ) = 1 + ((d * m + d : ℕ) : ℤ) := by exact_mod_cast hadd.symm
          have h2 := hw₂.1
          rw [htot]; push_cast at h2 hL_cast ⊢; linarith only [h2, hL_cast]
        · by_cases hj0 : j = 0
          · subst hj0; simp [parityOddCount_zero]
          · have hmid := hc.2 (j - 1) (by omega)
            rw [ho1] at hmid
            have hst := hw₂.2 (j - 1) (by omega)
            have hj_eq : j = 1 + (j - 1) := by omega
            dsimp only [w]; rw [hj_eq, hmid]; push_cast at hst ⊢; linarith only [hst]
      · funext j
        simpa using ssrwSplitEquiv_symm_right w₁ w₂ (k := 1 + j.1) (by omega) (by omega)
  rw [ballotStopDensity_eq_ssrwProb]
  unfold dropRProb ssrwProb
  dsimp only [L] at hcard
  rw [show @Finset.filter (Fin (d * (m + 1) + 1) → Bool) (isBallotStopWord d (d * (m + 1) + 1))
      (fun a => Classical.propDecidable _) Finset.univ =
      Finset.univ.filter (isBallotStopWord d (d * (m + 1) + 1)) by ext w; simp]
  rw [show @Finset.filter (Fin (d * m + d) → Bool) (dropRWord d d (d * m + d))
      (fun a => Classical.propDecidable _) Finset.univ =
      Finset.univ.filter (dropRWord d d (d * m + d)) by ext w; simp]
  rw [hcard]
  have hpow : (2 : ℝ) ^ (d * (m + 1) + 1) = 2 * (2 : ℝ) ^ (d * m + d) := by
    rw [show d * (m + 1) + 1 = (d * m + d) + 1 by ring, pow_succ]; ring
  rw [hpow]; ring

/-- Cumulative `d`-slope ballot density at `d * M + 1` equals `∑_{m=0}^M ballotStopDensity d (d * m + 1)`. -/
private theorem ballotStopCumDensity_block_eq {d : ℕ} (hd : 2 ≤ d) (M : ℕ) :
    ballotStopCumDensity d (d * M + 1) =
      ∑ m ∈ Finset.range (M + 1), ballotStopDensity d (d * m + 1) := by
  induction M with
  | zero =>
      unfold ballotStopCumDensity
      simp
  | succ M ih =>
      rw [Finset.sum_range_succ, ← ih]
      unfold ballotStopCumDensity
      have hsplit : Finset.Icc 1 (d * (M + 1) + 1) =
          Finset.Icc 1 (d * M + 1) ∪ Finset.Ioc (d * M + 1) (d * (M + 1) + 1) := by
        have hmul : d * (M + 1) = d * M + d := by ring
        ext k; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
      have hdisj : Disjoint (Finset.Icc 1 (d * M + 1)) (Finset.Ioc (d * M + 1) (d * (M + 1) + 1)) := by
        rw [Finset.disjoint_left]; intro k h1 h2
        have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Ioc.mp h2).1; omega
      rw [hsplit, Finset.sum_union hdisj]
      congr 1
      have hsing : ∑ k ∈ Finset.Ioc (d * M + 1) (d * (M + 1) + 1), ballotStopDensity d k =
          ballotStopDensity d (d * (M + 1) + 1) := by
        rw [Finset.sum_eq_single (d * (M + 1) + 1)]
        · intro k hk hne
          have hk1 := (Finset.mem_Ioc.mp hk).1
          have hk2 := (Finset.mem_Ioc.mp hk).2
          refine ballotStopDensity_eq_zero_of_not_dvd hd (Or.inr fun hdvd => ?_)
          rcases hdvd with ⟨q, hq⟩
          have hmul : d * (M + 1) = d * M + d := by ring
          have hk_eq : k = d * q + 1 := by omega
          have hq1 : M < q := by nlinarith only [hd, hk1, hk_eq]
          have hq_le : q ≤ M + 1 := by nlinarith only [hd, hk2, hk_eq, hmul]
          have hq_ne : q ≠ M + 1 := fun h => hne (by rw [hk_eq, h])
          omega
        · intro hnot
          exfalso; apply hnot
          exact Finset.mem_Ioc.mpr ⟨by nlinarith only [hd], le_rfl⟩
      exact hsing

/-- Truncated finite-event expectation at `d * M + 1` equals `∑_{m=0}^M (d * m + 1) * a_m`. -/
private theorem ballotStopMeanTrunc_eq_sum_range {d : ℕ} (hd : 2 ≤ d) (M : ℕ) :
    ballotStopMeanTrunc d M =
      ∑ m ∈ Finset.range (M + 1), ((d * m + 1 : ℕ) : ℝ) * ballotStopDensity d (d * m + 1) := by
  induction M with
  | zero =>
      unfold ballotStopMeanTrunc; simp
  | succ M ih =>
      rw [Finset.sum_range_succ, ← ih]
      unfold ballotStopMeanTrunc
      have hsplit : Finset.Icc 1 (d * (M + 1) + 1) =
          Finset.Icc 1 (d * M + 1) ∪ Finset.Ioc (d * M + 1) (d * (M + 1) + 1) := by
        have hmul : d * (M + 1) = d * M + d := by ring
        ext k; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
      have hdisj : Disjoint (Finset.Icc 1 (d * M + 1)) (Finset.Ioc (d * M + 1) (d * (M + 1) + 1)) := by
        rw [Finset.disjoint_left]; intro k h1 h2
        have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Ioc.mp h2).1; omega
      rw [hsplit, Finset.sum_union hdisj]
      congr 1
      rw [Finset.sum_eq_single (d * (M + 1) + 1)]
      · intro k hk hne
        have hk1 := (Finset.mem_Ioc.mp hk).1
        have hk2 := (Finset.mem_Ioc.mp hk).2
        have hz : ballotStopDensity d k = 0 :=
          ballotStopDensity_eq_zero_of_not_dvd hd (Or.inr fun hdvd => by
            rcases hdvd with ⟨q, hq⟩
            have hmul : d * (M + 1) = d * M + d := by ring
            have hk_eq : k = d * q + 1 := by omega
            have hq1 : M < q := by nlinarith only [hd, hk1, hk_eq]
            have hq_le : q ≤ M + 1 := by nlinarith only [hd, hk2, hk_eq, hmul]
            have hq_ne : q ≠ M + 1 := fun h => hne (by rw [hk_eq, h])
            omega)
        rw [hz, mul_zero]
      · intro hnot
        exfalso; apply hnot
        exact Finset.mem_Ioc.mpr ⟨by nlinarith only [hd], le_rfl⟩

/-- 1D Cauchy-product upper & lower sandwiching for nonnegative sequences `a, b`. -/
private theorem cauchy_sum_le_mul {a b : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) (M : ℕ) :
    (∑ m ∈ Finset.range (M + 1), ∑ i ∈ Finset.range (m + 1), a i * b (m - i)) ≤
      (∑ i ∈ Finset.range (M + 1), a i) * (∑ j ∈ Finset.range (M + 1), b j) := by
  rw [Finset.sum_mul]
  have h1 : (∑ m ∈ Finset.range (M + 1), ∑ i ∈ Finset.range (m + 1), a i * b (m - i)) =
      ∑ p ∈ (Finset.range (M + 1) ×ˢ Finset.range (M + 1)).filter (fun p => p.1 + p.2 ≤ M),
        a p.1 * b p.2 := by
    have hsigma : (∑ m ∈ Finset.range (M + 1), ∑ i ∈ Finset.range (m + 1), a i * b (m - i)) =
        ∑ x ∈ (Finset.range (M + 1)).sigma (fun m => Finset.range (m + 1)), a x.2 * b (x.1 - x.2) := by
      rw [Finset.sum_sigma]
    rw [hsigma]
    refine Finset.sum_bij (fun x _ => (x.2, x.1 - x.2)) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_sigma, Finset.mem_range] at hx
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      omega
    · intro x₁ hx₁ x₂ hx₂ hEq
      simp only [Finset.mem_sigma, Finset.mem_range] at hx₁ hx₂
      have hf := congrArg Prod.fst hEq; have hs := congrArg Prod.snd hEq
      dsimp only at hf hs
      exact Sigma.ext (by omega) (heq_of_eq hf)
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      refine ⟨⟨p.1 + p.2, p.1⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_range]; omega
      · ext <;> simp
    · intro x _; rfl
  rw [h1]
  have h2 : (∑ i ∈ Finset.range (M + 1), a i * ∑ j ∈ Finset.range (M + 1), b j) =
      ∑ p ∈ Finset.range (M + 1) ×ˢ Finset.range (M + 1), a p.1 * b p.2 := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
  rw [h2]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun p _ _ =>
    mul_nonneg (ha p.1) (hb p.2)

private theorem mul_le_cauchy_sum {a b : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) (K L : ℕ) :
    (∑ i ∈ Finset.range (K + 1), a i) * (∑ j ∈ Finset.range (L + 1), b j) ≤
      ∑ m ∈ Finset.range (K + L + 1), ∑ i ∈ Finset.range (m + 1), a i * b (m - i) := by
  have h1 : (∑ m ∈ Finset.range (K + L + 1), ∑ i ∈ Finset.range (m + 1), a i * b (m - i)) =
      ∑ p ∈ (Finset.range (K + L + 1) ×ˢ Finset.range (K + L + 1)).filter (fun p => p.1 + p.2 ≤ K + L),
        a p.1 * b p.2 := by
    have hsigma : (∑ m ∈ Finset.range (K + L + 1), ∑ i ∈ Finset.range (m + 1), a i * b (m - i)) =
        ∑ x ∈ (Finset.range (K + L + 1)).sigma (fun m => Finset.range (m + 1)), a x.2 * b (x.1 - x.2) := by
      rw [Finset.sum_sigma]
    rw [hsigma]
    refine Finset.sum_bij (fun x _ => (x.2, x.1 - x.2)) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_sigma, Finset.mem_range] at hx
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
    · intro x₁ hx₁ x₂ hx₂ hEq
      simp only [Finset.mem_sigma, Finset.mem_range] at hx₁ hx₂
      have hf := congrArg Prod.fst hEq; have hs := congrArg Prod.snd hEq
      dsimp only at hf hs
      exact Sigma.ext (by omega) (heq_of_eq hf)
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      refine ⟨⟨p.1 + p.2, p.1⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_range]; omega
      · ext <;> simp
    · intro x _; rfl
  have h2 : (∑ i ∈ Finset.range (K + 1), a i) * (∑ j ∈ Finset.range (L + 1), b j) =
      ∑ p ∈ Finset.range (K + 1) ×ˢ Finset.range (L + 1), a p.1 * b p.2 := by
    rw [Finset.sum_product, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
  rw [h1, h2]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun p _ _ => mul_nonneg (ha p.1) (hb p.2)
  simp only [Finset.mem_product, Finset.mem_range] at hp
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega

/-- **Exact Finite Sandwich Inequalities for `S_M = ballotStopCumDensity d (d * M + 1)`** (`d ≥ 2`):
`S (M + 1) ≤ (1 / 2) * (1 + (S M) ^ d)` and `(1 / 2) * (1 + (S K) ^ d) ≤ S (d * K + 1)`. -/
private theorem ballotStopCumDensity_block_sandwich {d : ℕ} (hd : 2 ≤ d) :
    (∀ M : ℕ, ballotStopCumDensity d (d * (M + 1) + 1) ≤
      (1 / 2 : ℝ) * (1 + (ballotStopCumDensity d (d * M + 1)) ^ d)) ∧
    (∀ K : ℕ, (1 / 2 : ℝ) * (1 + (ballotStopCumDensity d (d * K + 1)) ^ d) ≤
      ballotStopCumDensity d (d * (d * K + 1) + 1)) := by
  let a : ℕ → ℝ := fun m => ballotStopDensity d (d * m + 1)
  have ha_nn : ∀ m, 0 ≤ a m := fun m => ballotStopDensity_nonneg d _
  have ha0 : a 0 = 1 / 2 := by
    dsimp only [a]; rw [ballotStopDensity_exact hd 0]; norm_num
  have hG_le : ∀ r M, (∑ m ∈ Finset.range (M + 1), dropRProb d r m) ≤
      (∑ i ∈ Finset.range (M + 1), a i) ^ r := by
    intro r
    induction r with
    | zero =>
        intro M
        rw [pow_zero, Finset.sum_range_succ', dropRProb_zero_zero]
        have hrest : ∑ k ∈ Finset.range M, dropRProb d 0 (k + 1) = 0 :=
          Finset.sum_eq_zero fun k _ => dropRProb_zero_succ hd k
        rw [hrest, zero_add]
    | succ r ih =>
        intro M
        calc ∑ m ∈ Finset.range (M + 1), dropRProb d (r + 1) m
            = ∑ m ∈ Finset.range (M + 1), ∑ i ∈ Finset.range (m + 1), a i * dropRProb d r (m - i) :=
              Finset.sum_congr rfl fun m _ => dropRProb_succ hd r m
          _ ≤ (∑ i ∈ Finset.range (M + 1), a i) * (∑ j ∈ Finset.range (M + 1), dropRProb d r j) :=
              cauchy_sum_le_mul ha_nn (dropRProb_nonneg d r) M
          _ ≤ (∑ i ∈ Finset.range (M + 1), a i) * (∑ i ∈ Finset.range (M + 1), a i) ^ r :=
              mul_le_mul_of_nonneg_left (ih M) (Finset.sum_nonneg fun i _ => ha_nn i)
          _ = (∑ i ∈ Finset.range (M + 1), a i) ^ (r + 1) := by rw [pow_succ']
  have hG_ge : ∀ r K, (∑ i ∈ Finset.range (K + 1), a i) ^ r ≤
      ∑ m ∈ Finset.range (r * K + 1), dropRProb d r m := by
    intro r
    induction r with
    | zero =>
        intro K; simp [dropRProb_zero_zero]
    | succ r ih =>
        intro K
        calc (∑ i ∈ Finset.range (K + 1), a i) ^ (r + 1)
            = (∑ i ∈ Finset.range (K + 1), a i) * (∑ i ∈ Finset.range (K + 1), a i) ^ r := by rw [pow_succ']
          _ ≤ (∑ i ∈ Finset.range (K + 1), a i) * (∑ j ∈ Finset.range (r * K + 1), dropRProb d r j) :=
              mul_le_mul_of_nonneg_left (ih K) (Finset.sum_nonneg fun i _ => ha_nn i)
          _ ≤ ∑ m ∈ Finset.range (K + r * K + 1), ∑ i ∈ Finset.range (m + 1), a i * dropRProb d r (m - i) :=
              mul_le_cauchy_sum ha_nn (dropRProb_nonneg d r) K (r * K)
          _ = ∑ m ∈ Finset.range ((r + 1) * K + 1), dropRProb d (r + 1) m := by
              rw [show K + r * K = (r + 1) * K by ring]
              exact Finset.sum_congr rfl fun m _ => (dropRProb_succ hd r m).symm
  have hS_step : ∀ N : ℕ, ∑ m ∈ Finset.range (N + 2), a m =
      (1 / 2 : ℝ) * (1 + ∑ m ∈ Finset.range (N + 1), dropRProb d d m) := by
    intro N
    rw [Finset.sum_range_succ', ha0]
    have hsum : ∑ m ∈ Finset.range (N + 1), a (m + 1) =
        (1 / 2 : ℝ) * ∑ m ∈ Finset.range (N + 1), dropRProb d d m := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ => ballotStopDensity_succ_eq_half_dropRProb hd m
    rw [hsum]; ring
  constructor
  · intro M
    rw [ballotStopCumDensity_block_eq hd (M + 1), ballotStopCumDensity_block_eq hd M, hS_step M]
    linarith only [hG_le d M]
  · intro K
    rw [ballotStopCumDensity_block_eq hd (d * K + 1), ballotStopCumDensity_block_eq hd K, hS_step (d * K)]
    linarith only [hG_ge d K]

/-- Existence, uniqueness, and derivative sign of the root in `(0, 1)` of `x = (1 / 2) * (1 + x ^ d)`
for every `d ≥ 3`. -/
theorem existsUnique_ballot_root {d : ℕ} (hd : 3 ≤ d) :
    ∃! r : ℝ, 0 < r ∧ r < 1 ∧ r = (1 / 2 : ℝ) * (1 + r ^ d) := by
  let f : ℝ → ℝ := fun x => (1 / 2 : ℝ) * (1 + x ^ d) - x
  have hf_deriv : ∀ x : ℝ, HasDerivAt f (((d : ℝ) / 2) * x ^ (d - 1) - 1) x := by
    intro x
    have hp : HasDerivAt (fun y : ℝ => y ^ d) ((d : ℝ) * x ^ (d - 1)) x := by
      simpa using hasDerivAt_pow d x
    have h1 : HasDerivAt (fun y : ℝ => (1 / 2 : ℝ) * (1 + y ^ d)) ((1 / 2 : ℝ) * ((d : ℝ) * x ^ (d - 1))) x := by
      simpa using (hp.const_add 1).const_mul (1 / 2 : ℝ)
    have h2 := h1.sub (hasDerivAt_id x)
    have hrew : (1 / 2 : ℝ) * ((d : ℝ) * x ^ (d - 1)) - 1 = ((d : ℝ) / 2) * x ^ (d - 1) - 1 := by ring
    rwa [hrew] at h2
  have hf_cont : Continuous f := by
    dsimp only [f]; continuity
  have hf_half : 0 < f (1 / 2) := by
    dsimp only [f]
    have hpow : (0 : ℝ) < (1 / 2 : ℝ) ^ d := by positivity
    linarith only [hpow]
  have hf1 : f 1 = 0 := by dsimp only [f]; norm_num
  -- Since `f'(1) = d / 2 - 1 > 0` and `f(1) = 0`, there exists `u ∈ (1/2, 1)` with `f(u) < 0`!
  have hex_neg : ∃ u ∈ Set.Ioo (1 / 2 : ℝ) 1, f u < 0 := by
    have hd1 : (0 : ℝ) < ((d : ℝ) / 2) * (1 : ℝ) ^ (d - 1) - 1 := by
      have hdR : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      rw [one_pow, mul_one]; linarith only [hdR]
    have hslope := (hasDerivAt_iff_tendsto_slope.mp (hf_deriv 1))
    have hseq : Filter.Tendsto (fun n : ℕ => (1 : ℝ) - 1 / ((n + 4 : ℕ) : ℝ)) Filter.atTop (nhdsWithin 1 {1}ᶜ) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Filter.Eventually.of_forall fun n => ?_⟩
      · have h0 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n + 4 : ℕ) : ℝ)) Filter.atTop (nhds 0) :=
          (tendsto_one_div_add_atTop_nhds_zero_nat.comp (Filter.tendsto_add_atTop_nat 3)).congr
            fun n => by dsimp only [Function.comp_apply]; push_cast; ring_nf
        simpa using tendsto_const_nhds.sub h0
      · simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        have hpos : (0 : ℝ) < 1 / ((n + 4 : ℕ) : ℝ) := by positivity
        linarith only [hpos]
    have hcomp := hslope.comp hseq
    have hev := (tendsto_order.mp hcomp).1 0 hd1
    rcases Filter.eventually_atTop.mp hev with ⟨n, hn⟩
    have hn_pos := hn n le_rfl
    set u : ℝ := 1 - 1 / ((n + 4 : ℕ) : ℝ)
    have hu_lo : (1 / 2 : ℝ) < u := by
      dsimp only [u]
      have h4 : (4 : ℝ) ≤ ((n + 4 : ℕ) : ℝ) := by exact_mod_cast (show 4 ≤ n + 4 by omega)
      have hdiv : 1 / ((n + 4 : ℕ) : ℝ) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) h4
      linarith only [hdiv]
    have hu_hi : u < 1 := by
      dsimp only [u]
      have hpos : (0 : ℝ) < 1 / ((n + 4 : ℕ) : ℝ) := by positivity
      linarith only [hpos]
    have hfu_neg : f u < 0 := by
      dsimp only [Function.comp_apply, slope] at hn_pos
      rw [smul_eq_mul, vsub_eq_sub, hf1, sub_zero] at hn_pos
      have hu1_neg : u - 1 < 0 := by linarith only [hu_hi]
      have hinv_neg : (u - 1)⁻¹ < 0 := inv_lt_zero.mpr hu1_neg
      nlinarith only [hn_pos, hinv_neg]
    exact ⟨u, ⟨hu_lo, hu_hi⟩, hfu_neg⟩
  rcases hex_neg with ⟨u, ⟨hu_lo, hu_hi⟩, hfu_neg⟩
  have h0_mem : (0 : ℝ) ∈ Set.Icc (f u) (f (1 / 2)) := ⟨hfu_neg.le, hf_half.le⟩
  have hIVT := intermediate_value_Icc' (le_of_lt hu_lo) hf_cont.continuousOn h0_mem
  rcases hIVT with ⟨r₀, ⟨hr₀_lo, hr₀_hi⟩, hfr₀⟩
  have hr₀_pos : 0 < r₀ := by linarith only [hr₀_lo]
  have hr₀_lt1 : r₀ < 1 := lt_of_le_of_lt hr₀_hi hu_hi
  have hr₀_eq : r₀ = (1 / 2 : ℝ) * (1 + r₀ ^ d) := by dsimp only [f] at hfr₀; linarith only [hfr₀]
  refine ⟨r₀, ⟨hr₀_pos, hr₀_lt1, hr₀_eq⟩, fun r ⟨hr_pos, hr_lt1, hr_eq⟩ => ?_⟩
  by_contra hne
  have hfr : f r = 0 := by dsimp only [f]; linarith only [hr_eq]
  have hf'_strict : ∀ {x y : ℝ}, 0 < x → x < y →
      ((d : ℝ) / 2) * x ^ (d - 1) - 1 < ((d : ℝ) / 2) * y ^ (d - 1) - 1 := by
    intro x y hx hxy
    have hpow : x ^ (d - 1) < y ^ (d - 1) := pow_lt_pow_left₀ hxy hx.le (by omega)
    have hd_pos : (0 : ℝ) < (d : ℝ) / 2 := by positivity
    nlinarith only [mul_lt_mul_of_pos_left hpow hd_pos]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨c₁, ⟨hc1a, hc1b⟩, hdc1⟩ := exists_hasDerivAt_eq_zero hlt hf_cont.continuousOn (hfr.trans hfr₀.symm)
      (fun x _ => hf_deriv x)
    obtain ⟨c₂, ⟨hc2a, _⟩, hdc2⟩ := exists_hasDerivAt_eq_zero hr₀_lt1 hf_cont.continuousOn (hfr₀.trans hf1.symm)
      (fun x _ => hf_deriv x)
    have := hf'_strict (lt_trans hr_pos hc1a) (lt_trans hc1b hc2a)
    linarith only [this, hdc1, hdc2]
  · obtain ⟨c₁, ⟨hc1a, hc1b⟩, hdc1⟩ := exists_hasDerivAt_eq_zero hgt hf_cont.continuousOn (hfr₀.trans hfr.symm)
      (fun x _ => hf_deriv x)
    obtain ⟨c₂, ⟨hc2a, _⟩, hdc2⟩ := exists_hasDerivAt_eq_zero hr_lt1 hf_cont.continuousOn (hfr.trans hf1.symm)
      (fun x _ => hf_deriv x)
    have := hf'_strict (lt_trans hr₀_pos hc1a) (lt_trans hc1b hc2a)
    linarith only [this, hdc1, hdc2]

/-- **Theorem 2.1 (`ballotStopProb_eq_root`) — Exact Algebraic Equation `p_d = (1 / 2) * (1 + p_d ^ d)`**:
for every `d ≥ 3`, `ballotStopProb d` lies in `(1 / 2, 1)`, satisfies `p_d = (1 / 2) * (1 + p_d ^ d)`,
is the unique root of that equation in `(0, 1)`, and satisfies `(d / 2) * p_d ^ (d - 1) < 1`. -/
theorem ballotStopProb_eq_root {d : ℕ} (hd : 3 ≤ d) :
    (1 / 2 : ℝ) < ballotStopProb d ∧ ballotStopProb d < 1 ∧
      ballotStopProb d = (1 / 2 : ℝ) * (1 + (ballotStopProb d) ^ d) ∧
      ((d : ℝ) / 2) * (ballotStopProb d) ^ (d - 1) < 1 := by
  have hd2 : 2 ≤ d := by omega
  obtain ⟨r, ⟨hr0, hr1, hr_eq⟩, hr_uniq⟩ := existsUnique_ballot_root hd
  have hS_le_r : ∀ M : ℕ, ballotStopCumDensity d (d * M + 1) ≤ r := by
    intro M
    induction M with
    | zero =>
        rw [ballotStopCumDensity_block_eq hd2 0, Finset.sum_range_one, ballotStopDensity_exact hd2 0]
        norm_num
        have hpow_pos : (0 : ℝ) < r ^ d := pow_pos hr0 d
        linarith only [hr_eq, hpow_pos]
    | succ M ih =>
        have hup := (ballotStopCumDensity_block_sandwich hd2).1 M
        have hpow : (ballotStopCumDensity d (d * M + 1)) ^ d ≤ r ^ d :=
          pow_le_pow_left₀ (ballotStopCumDensity_nonneg d _) ih d
        linarith only [hup, hpow, hr_eq]
  have hsubseq : Filter.Tendsto (fun M : ℕ => ballotStopCumDensity d (d * M + 1)) Filter.atTop (nhds (ballotStopProb d)) := by
    refine (tendsto_ballotStopCumDensity d).comp ?_
    rw [Filter.tendsto_atTop_atTop]
    intro B; refine ⟨B, fun M hM => by nlinarith only [hd2, hM]⟩
  have hp_le_r : ballotStopProb d ≤ r :=
    le_of_tendsto hsubseq (Filter.Eventually.of_forall hS_le_r)
  have hp_ge_half : (1 / 2 : ℝ) ≤ ballotStopProb d := by
    have h0 := ballotStopCumDensity_le_ballotStopProb d 1
    have heq0 : ballotStopCumDensity d 1 = 1 / 2 := by
      have h := ballotStopCumDensity_block_eq hd2 0
      simp only [mul_zero, zero_add, Finset.sum_range_one] at h
      have h0 := ballotStopDensity_exact hd2 0
      simp only [mul_zero, zero_add] at h0
      rw [h, h0]; norm_num
    linarith only [h0, heq0]
  have hp_eq : ballotStopProb d = (1 / 2 : ℝ) * (1 + (ballotStopProb d) ^ d) := by
    have hlim_rhs : Filter.Tendsto (fun M : ℕ => (1 / 2 : ℝ) * (1 + (ballotStopCumDensity d (d * M + 1)) ^ d))
        Filter.atTop (nhds ((1 / 2 : ℝ) * (1 + (ballotStopProb d) ^ d))) :=
      (tendsto_const_nhds.add (hsubseq.pow d)).const_mul (1 / 2 : ℝ)
    have hle : ballotStopProb d ≤ (1 / 2 : ℝ) * (1 + (ballotStopProb d) ^ d) := by
      have hshift : Filter.Tendsto (fun M : ℕ => ballotStopCumDensity d (d * (M + 1) + 1))
          Filter.atTop (nhds (ballotStopProb d)) :=
        hsubseq.comp (Filter.tendsto_add_atTop_nat 1)
      exact le_of_tendsto_of_tendsto hshift hlim_rhs (Filter.Eventually.of_forall (ballotStopCumDensity_block_sandwich hd2).1)
    have hge : (1 / 2 : ℝ) * (1 + (ballotStopProb d) ^ d) ≤ ballotStopProb d := by
      have hcomp : Filter.Tendsto (fun K : ℕ => ballotStopCumDensity d (d * (d * K + 1) + 1))
          Filter.atTop (nhds (ballotStopProb d)) := by
        refine hsubseq.comp ?_
        rw [Filter.tendsto_atTop_atTop]
        intro B; refine ⟨B, fun K hK => by nlinarith only [hd2, hK]⟩
      exact le_of_tendsto_of_tendsto hlim_rhs hcomp (Filter.Eventually.of_forall (ballotStopCumDensity_block_sandwich hd2).2)
    exact le_antisymm hle hge
  have hp_pos : 0 < ballotStopProb d := by linarith only [hp_ge_half]
  have hp_lt1 : ballotStopProb d < 1 := lt_of_le_of_lt hp_le_r hr1
  have hp_gt_half : (1 / 2 : ℝ) < ballotStopProb d := by
    have hpow : (0 : ℝ) < (ballotStopProb d) ^ d := pow_pos hp_pos d
    linarith only [hp_eq, hpow]
  -- Derivative `< 0` at `p_d` by Rolle's theorem on `[p_d, 1]`:
  have hderiv_lt : ((d : ℝ) / 2) * (ballotStopProb d) ^ (d - 1) < 1 := by
    let f : ℝ → ℝ := fun x => (1 / 2 : ℝ) * (1 + x ^ d) - x
    have hf_deriv : ∀ x : ℝ, HasDerivAt f (((d : ℝ) / 2) * x ^ (d - 1) - 1) x := by
      intro x
      have h1 : HasDerivAt (fun y : ℝ => (1 / 2 : ℝ) * (1 + y ^ d)) ((1 / 2 : ℝ) * ((d : ℝ) * x ^ (d - 1))) x := by
        simpa using ((hasDerivAt_pow d x).const_add 1).const_mul (1 / 2 : ℝ)
      have h2 := h1.sub (hasDerivAt_id x)
      have hrew : (1 / 2 : ℝ) * ((d : ℝ) * x ^ (d - 1)) - 1 = ((d : ℝ) / 2) * x ^ (d - 1) - 1 := by ring
      rwa [hrew] at h2
    have hfp : f (ballotStopProb d) = 0 := by dsimp only [f]; linarith only [hp_eq]
    have hf1 : f 1 = 0 := by dsimp only [f]; norm_num
    have hf_cont : Continuous f :=
      (((continuous_pow d).const_add (1 : ℝ)).const_mul (1 / 2 : ℝ)).sub continuous_id
    obtain ⟨c, ⟨hca, _⟩, hdc⟩ := exists_hasDerivAt_eq_zero hp_lt1
      hf_cont.continuousOn (hfp.trans hf1.symm)
      (fun x _ => hf_deriv x)
    have hpow : (ballotStopProb d) ^ (d - 1) < c ^ (d - 1) := pow_lt_pow_left₀ hca hp_pos.le (by omega)
    have hd_pos : (0 : ℝ) < (d : ℝ) / 2 := by positivity
    have hmul := mul_lt_mul_of_pos_left hpow hd_pos
    linarith only [hmul, hdc]
  exact ⟨hp_gt_half, hp_lt1, hp_eq, hderiv_lt⟩

/-- **Theorem 2.2 (`ballotStopProb_three`) — Exact Golden-Ratio Stopping Probability for `d = 3`**:
`ballotStopProb 3 = (Real.sqrt 5 - 1) / 2` (`= φ⁻¹ ≈ 0.6180339887...`). -/
theorem ballotStopProb_three : ballotStopProb 3 = (Real.sqrt 5 - 1) / 2 := by
  obtain ⟨r, _, huniq⟩ := existsUnique_ballot_root (d := 3) le_rfl
  have hrt5_lo : (2 : ℝ) < Real.sqrt 5 := by
    have := Real.sqrt_lt_sqrt (by norm_num) (by norm_num : (4 : ℝ) < 5)
    rwa [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
  have hrt5_hi : Real.sqrt 5 < 3 := by
    have := Real.sqrt_lt_sqrt (by norm_num) (by norm_num : (5 : ℝ) < 9)
    rwa [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
  have hsq5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hphi_eq : (Real.sqrt 5 - 1) / 2 = (1 / 2 : ℝ) * (1 + ((Real.sqrt 5 - 1) / 2) ^ 3) := by
    have hcube : ((Real.sqrt 5 - 1) / 2) ^ 3 = ((Real.sqrt 5) ^ 2 * Real.sqrt 5 - 3 * (Real.sqrt 5) ^ 2 + 3 * Real.sqrt 5 - 1) / 8 := by ring
    rw [hcube, hsq5]; ring
  have h3 := ballotStopProb_eq_root (d := 3) le_rfl
  have h1 := huniq (ballotStopProb 3) ⟨by linarith only [h3.1], h3.2.1, h3.2.2.1⟩
  have h2 := huniq ((Real.sqrt 5 - 1) / 2) ⟨by linarith only [hrt5_lo], by linarith only [hrt5_hi], hphi_eq⟩
  exact h1.trans h2.symm

/-- **Theorem 2.3 (`genTerrasCumDensity_le_eight_ge_inv_phi`) — Unconditional Golden-Ratio Stopping
Density for `5x + 1` and `7x + 1`**:
for EVERY `a ≤ 8` (in particular `a = 5` and `a = 7`) and EVERY `ε > 0`, eventually for all `K`,
`genTerrasCumDensity a K ≥ (Real.sqrt 5 - 1) / 2 - ε` (and `sSup_K genTerrasCumDensity a K ≥ (√5 - 1) / 2 > 618 / 1000`). -/
theorem genTerrasCumDensity_le_eight_ge_inv_phi {a : ℕ} (ha : a ≤ 8) :
    (∀ ε : ℝ, 0 < ε → ∃ K₀ : ℕ, ∀ K ≥ K₀, (Real.sqrt 5 - 1) / 2 - ε ≤ genTerrasCumDensity a K) ∧
    (618 / 1000 : ℝ) < (Real.sqrt 5 - 1) / 2 := by
  constructor
  · intro ε hε
    have hlim := tendsto_ballotStopCumDensity 3
    rw [ballotStopProb_three, Metric.tendsto_atTop] at hlim
    obtain ⟨K₀, hK₀⟩ := hlim ε hε
    refine ⟨K₀, fun K hK => ?_⟩
    have hdist := hK₀ K hK
    rw [Real.dist_eq, abs_lt] at hdist
    have hmaj := ballotStopCumDensity_le_genTerrasCumDensity (a := a) (d := 3) (by omega) K
    linarith only [hdist.1, hmaj]
  · have hsq : ((2236 / 1000 : ℝ)) ^ 2 < 5 := by norm_num
    have hrt : (2236 / 1000 : ℝ) < Real.sqrt 5 := by
      have := Real.sqrt_lt_sqrt (by positivity) hsq
      rwa [Real.sqrt_sq (by positivity)] at this
    linarith only [hrt]

/-- **Theorem 2.4 (`ballotStopProb_strictAnti_and_tendsto_half`)**:
`1 = ballotStopProb 2 > ballotStopProb 3 > ballotStopProb 4 > ...` strictly for all `d ≥ 2`,
and `ballotStopProb d → 1 / 2` as `d → ∞`. -/
theorem ballotStopProb_strictAnti_and_tendsto_half :
    (∀ d : ℕ, 2 ≤ d → ballotStopProb (d + 1) < ballotStopProb d) ∧
    Filter.Tendsto ballotStopProb Filter.atTop (nhds (1 / 2 : ℝ)) := by
  have hanti : ∀ d : ℕ, 2 ≤ d → ballotStopProb (d + 1) < ballotStopProb d := by
    intro d hd
    by_cases hd2 : d = 2
    · subst hd2
      rw [ballotStopProb_two]
      exact (ballotStopProb_eq_root (d := 3) le_rfl).2.1
    · have hd3 : 3 ≤ d := by omega
      have hp := ballotStopProb_eq_root hd3
      have hq := ballotStopProb_eq_root (show 3 ≤ d + 1 by omega)
      -- Let `g(x) = (1 / 2) * (1 + x^(d+1)) - x`. We have `g(p_{d+1}) = 0`, `g(1) = 0`, `g(p_d) < 0`!
      -- If `p_d ≤ p_{d+1}`, then `p_{d+1} = (1/2)(1 + p_{d+1}^{d+1}) < (1/2)(1 + p_{d+1}^d)` so `f_d(p_{d+1}) > 0`,
      -- impossible since `f_d` is negative on `(p_d, 1)`!
      by_contra hge
      push Not at hge
      have hpow_lt : (ballotStopProb (d + 1)) ^ (d + 1) < (ballotStopProb (d + 1)) ^ d := by
        rw [pow_succ]
        have hpos : 0 < (ballotStopProb (d + 1)) ^ d := pow_pos (by linarith only [hq.1]) d
        nlinarith only [hpos, hq.2.1]
      have hf_pos : (0 : ℝ) < (1 / 2 : ℝ) * (1 + (ballotStopProb (d + 1)) ^ d) - ballotStopProb (d + 1) := by
        linarith only [hq.2.2.1, hpow_lt]
      -- On `[p_d, 1]`, `f_d(p_d) = 0 = f_d(1)` and `f_d` has strictly increasing derivative, so `f_d ≤ 0` on `[p_d, 1]`!
      let f : ℝ → ℝ := fun x => (1 / 2 : ℝ) * (1 + x ^ d) - x
      have hf_deriv : ∀ x : ℝ, HasDerivAt f (((d : ℝ) / 2) * x ^ (d - 1) - 1) x := fun x => by
        have h1 : HasDerivAt (fun y : ℝ => (1 / 2 : ℝ) * (1 + y ^ d)) ((1 / 2 : ℝ) * ((d : ℝ) * x ^ (d - 1))) x := by
          simpa using ((hasDerivAt_pow d x).const_add 1).const_mul (1 / 2 : ℝ)
        have h2 := h1.sub (hasDerivAt_id x)
        have hrew : (1 / 2 : ℝ) * ((d : ℝ) * x ^ (d - 1)) - 1 = ((d : ℝ) / 2) * x ^ (d - 1) - 1 := by ring
        rwa [hrew] at h2
      have hfp : f (ballotStopProb d) = 0 := by dsimp only [f]; linarith only [hp.2.2.1]
      have hf1 : f 1 = 0 := by dsimp only [f]; norm_num
      have hfq : 0 < f (ballotStopProb (d + 1)) := hf_pos
      have hgt : ballotStopProb d < ballotStopProb (d + 1) := by
        rcases eq_or_lt_of_le hge with heq | hlt
        · rw [← heq] at hfq; linarith only [hfp, hfq]
        · exact hlt
      have hf_cont : Continuous f :=
        (((continuous_pow d).const_add (1 : ℝ)).const_mul (1 / 2 : ℝ)).sub continuous_id
      obtain ⟨c₁, ⟨hc1a, hc1b⟩, hdc1⟩ := exists_hasDerivAt_eq_slope f _ hgt
        hf_cont.continuousOn (fun x _ => hf_deriv x)
      obtain ⟨c₂, ⟨hc2a, _⟩, hdc2⟩ := exists_hasDerivAt_eq_slope f _ hq.2.1
        hf_cont.continuousOn (fun x _ => hf_deriv x)
      have hpos1 : 0 < ((d : ℝ) / 2) * c₁ ^ (d - 1) - 1 := by
        rw [hdc1, hfp, sub_zero]; exact div_pos hfq (by linarith only [hgt])
      have hneg2 : ((d : ℝ) / 2) * c₂ ^ (d - 1) - 1 < 0 := by
        rw [hdc2, hf1, zero_sub]; exact div_neg_of_neg_of_pos (by linarith only [hfq]) (by linarith only [hq.2.1])
      have hpow_c : c₁ ^ (d - 1) < c₂ ^ (d - 1) :=
        pow_lt_pow_left₀ (lt_trans hc1b hc2a) (by linarith only [hp.1, hc1a]) (by omega)
      have hd_pos : (0 : ℝ) < (d : ℝ) / 2 := by positivity
      have hmul := mul_lt_mul_of_pos_left hpow_c hd_pos
      linarith only [hpos1, hneg2, hmul]
  refine ⟨hanti, ?_⟩
  have hle3 : ∀ d : ℕ, 3 ≤ d → ballotStopProb d ≤ ballotStopProb 3 := by
    intro d hd
    induction d with
    | zero => omega
    | succ d ih =>
        by_cases h3 : d = 2
        · subst h3; exact le_rfl
        · exact le_trans (le_of_lt (hanti d (by omega))) (ih (by omega))
  have hup : Filter.Tendsto (fun d : ℕ => (1 / 2 : ℝ) * (1 + (ballotStopProb 3) ^ d))
      Filter.atTop (nhds (1 / 2 : ℝ)) := by
    have hp3 := ballotStopProb_eq_root (d := 3) le_rfl
    have hpow0 : Filter.Tendsto (fun d : ℕ => (ballotStopProb 3) ^ d) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith only [hp3.1]) hp3.2.1
    have h := (tendsto_const_nhds (x := (1 : ℝ)) |>.add hpow0).const_mul (1 / 2 : ℝ)
    simpa using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · rw [Filter.eventually_atTop]
    exact ⟨3, fun d hd => (ballotStopProb_eq_root hd).1.le⟩
  · rw [Filter.eventually_atTop]
    refine ⟨3, fun d hd => ?_⟩
    have hpd := ballotStopProb_eq_root hd
    rw [hpd.2.2.1]
    have hpow : (ballotStopProb d) ^ d ≤ (ballotStopProb 3) ^ d :=
      pow_le_pow_left₀ (by linarith only [hpd.1]) (hle3 d hd) d
    linarith only [hpow]

/-- **Theorem 2.5 (`tendsto_ballotStopMeanTrunc`) — Exact Finite-Event Expectation Formula for ALL `d ≥ 3`**:
`lim_{M → ∞} ballotStopMeanTrunc d M = p_d / (1 - (d / 2) * p_d ^ (d - 1))`,
and `ballotStopMean d = p_d / (1 - (d / 2) * p_d ^ (d - 1))`. -/
theorem tendsto_ballotStopMeanTrunc {d : ℕ} (hd : 3 ≤ d) :
    Filter.Tendsto (ballotStopMeanTrunc d) Filter.atTop
      (nhds (ballotStopProb d / (1 - ((d : ℝ) / 2) * (ballotStopProb d) ^ (d - 1)))) ∧
    ballotStopMean d = ballotStopProb d / (1 - ((d : ℝ) / 2) * (ballotStopProb d) ^ (d - 1)) := by
  have hd2 : 2 ≤ d := by omega
  let a : ℕ → ℝ := fun m => ballotStopDensity d (d * m + 1)
  let wa : ℕ → ℝ := fun m => ((d * m + 1 : ℕ) : ℝ) * a m
  have ha_nn : ∀ m, 0 ≤ a m := fun m => ballotStopDensity_nonneg d _
  have hwa_nn : ∀ m, 0 ≤ wa m := fun m => mul_nonneg (Nat.cast_nonneg _) (ha_nn m)
  have ha0 : a 0 = 1 / 2 := by dsimp only [a]; rw [ballotStopDensity_exact hd2 0]; norm_num
  -- Weighted `r`-drop sums `W r M := ∑_{m=0}^M (d * m + r) * dropRProb d r m`:
  have hG_le : ∀ r M, (∑ m ∈ Finset.range (M + 1), dropRProb d r m) ≤
      (∑ i ∈ Finset.range (M + 1), a i) ^ r := by
    intro r
    induction r with
    | zero =>
        intro M
        rw [pow_zero, Finset.sum_range_succ', dropRProb_zero_zero]
        have hrest : ∑ k ∈ Finset.range M, dropRProb d 0 (k + 1) = 0 :=
          Finset.sum_eq_zero fun k _ => dropRProb_zero_succ hd2 k
        rw [hrest, zero_add]
    | succ r ih =>
        intro M
        calc ∑ m ∈ Finset.range (M + 1), dropRProb d (r + 1) m
            = ∑ m ∈ Finset.range (M + 1), ∑ i ∈ Finset.range (m + 1), a i * dropRProb d r (m - i) :=
              Finset.sum_congr rfl fun m _ => dropRProb_succ hd2 r m
          _ ≤ (∑ i ∈ Finset.range (M + 1), a i) * (∑ j ∈ Finset.range (M + 1), dropRProb d r j) :=
              cauchy_sum_le_mul ha_nn (dropRProb_nonneg d r) M
          _ ≤ (∑ i ∈ Finset.range (M + 1), a i) * (∑ i ∈ Finset.range (M + 1), a i) ^ r :=
              mul_le_mul_of_nonneg_left (ih M) (Finset.sum_nonneg fun i _ => ha_nn i)
          _ = (∑ i ∈ Finset.range (M + 1), a i) ^ (r + 1) := by rw [pow_succ']
  have hG_ge : ∀ r K, (∑ i ∈ Finset.range (K + 1), a i) ^ r ≤
      ∑ m ∈ Finset.range (r * K + 1), dropRProb d r m := by
    intro r
    induction r with
    | zero => intro K; simp [dropRProb_zero_zero]
    | succ r ih =>
        intro K
        calc (∑ i ∈ Finset.range (K + 1), a i) ^ (r + 1)
            = (∑ i ∈ Finset.range (K + 1), a i) * (∑ i ∈ Finset.range (K + 1), a i) ^ r := by rw [pow_succ']
          _ ≤ (∑ i ∈ Finset.range (K + 1), a i) * (∑ j ∈ Finset.range (r * K + 1), dropRProb d r j) :=
              mul_le_mul_of_nonneg_left (ih K) (Finset.sum_nonneg fun i _ => ha_nn i)
          _ ≤ ∑ m ∈ Finset.range (K + r * K + 1), ∑ i ∈ Finset.range (m + 1), a i * dropRProb d r (m - i) :=
              mul_le_cauchy_sum ha_nn (dropRProb_nonneg d r) K (r * K)
          _ = ∑ m ∈ Finset.range ((r + 1) * K + 1), dropRProb d (r + 1) m := by
              rw [show K + r * K = (r + 1) * K by ring]
              exact Finset.sum_congr rfl fun m _ => (dropRProb_succ hd2 r m).symm
  have hW_step : ∀ r m, ((d * m + (r + 1) : ℕ) : ℝ) * dropRProb d (r + 1) m =
      (∑ i ∈ Finset.range (m + 1), wa i * dropRProb d r (m - i)) +
      (∑ i ∈ Finset.range (m + 1), a i * (((d * (m - i) + r : ℕ) : ℝ) * dropRProb d r (m - i))) := by
    intro r m
    rw [dropRProb_succ hd2 r m, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hsplit : ((d * m + (r + 1) : ℕ) : ℝ) = ((d * i + 1 : ℕ) : ℝ) + ((d * (m - i) + r : ℕ) : ℝ) := by
      have hdm : d * i + d * (m - i) = d * m := by rw [← mul_add, Nat.add_sub_of_le him]
      exact_mod_cast (show d * m + (r + 1) = (d * i + 1) + (d * (m - i) + r) by omega)
    dsimp only [wa]; rw [hsplit]; ring
  have hW_le : ∀ r M, 1 ≤ r →
      (∑ m ∈ Finset.range (M + 1), ((d * m + r : ℕ) : ℝ) * dropRProb d r m) ≤
        (r : ℝ) * (∑ i ∈ Finset.range (M + 1), wa i) * (∑ i ∈ Finset.range (M + 1), a i) ^ (r - 1) := by
    intro r
    induction r with
    | zero => intro _ h; omega
    | succ r ih =>
        intro M _
        have hS_nn : 0 ≤ ∑ i ∈ Finset.range (M + 1), a i := Finset.sum_nonneg fun i _ => ha_nn i
        have hE_nn : 0 ≤ ∑ i ∈ Finset.range (M + 1), wa i := Finset.sum_nonneg fun i _ => hwa_nn i
        have hsum_eq : (∑ m ∈ Finset.range (M + 1), ((d * m + (r + 1) : ℕ) : ℝ) * dropRProb d (r + 1) m) =
            (∑ m ∈ Finset.range (M + 1), ∑ i ∈ Finset.range (m + 1), wa i * dropRProb d r (m - i)) +
            (∑ m ∈ Finset.range (M + 1), ∑ i ∈ Finset.range (m + 1), a i * (((d * (m - i) + r : ℕ) : ℝ) * dropRProb d r (m - i))) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun m _ => hW_step r m
        rw [hsum_eq]
        have h1 := cauchy_sum_le_mul hwa_nn (dropRProb_nonneg d r) M
        have h2 := cauchy_sum_le_mul ha_nn (b := fun j => ((d * j + r : ℕ) : ℝ) * dropRProb d r j)
          (fun j => mul_nonneg (Nat.cast_nonneg _) (dropRProb_nonneg d r j)) M
        have h1' : (∑ i ∈ Finset.range (M + 1), wa i) * (∑ j ∈ Finset.range (M + 1), dropRProb d r j) ≤
            (∑ i ∈ Finset.range (M + 1), wa i) * (∑ i ∈ Finset.range (M + 1), a i) ^ r :=
          mul_le_mul_of_nonneg_left (hG_le r M) hE_nn
        by_cases hr0 : r = 0
        · subst hr0
          have hW0 : ∑ j ∈ Finset.range (M + 1), ((d * j + 0 : ℕ) : ℝ) * dropRProb d 0 j = 0 := by
            rw [Finset.sum_range_succ']; simp [dropRProb_zero_zero]
            exact Finset.sum_eq_zero fun k _ => by rw [dropRProb_zero_succ hd2 k, mul_zero]
          rw [hW0, mul_zero] at h2
          simp only [zero_add, Nat.sub_self, pow_zero, mul_one, Nat.cast_one, one_mul] at h1' ⊢
          linarith only [h1, h1', h2]
        · have hr1 : 1 ≤ r := by omega
          have h2' : (∑ i ∈ Finset.range (M + 1), a i) *
                (∑ j ∈ Finset.range (M + 1), ((d * j + r : ℕ) : ℝ) * dropRProb d r j) ≤
              (r : ℝ) * (∑ i ∈ Finset.range (M + 1), wa i) * (∑ i ∈ Finset.range (M + 1), a i) ^ r := by
            have hih := mul_le_mul_of_nonneg_left (ih M hr1) hS_nn
            have hpow : (∑ i ∈ Finset.range (M + 1), a i) * ((r : ℝ) * (∑ i ∈ Finset.range (M + 1), wa i) *
                (∑ i ∈ Finset.range (M + 1), a i) ^ (r - 1)) =
                (r : ℝ) * (∑ i ∈ Finset.range (M + 1), wa i) * (∑ i ∈ Finset.range (M + 1), a i) ^ r := by
              have hr_eq : (∑ i ∈ Finset.range (M + 1), a i) * (∑ i ∈ Finset.range (M + 1), a i) ^ (r - 1) =
                  (∑ i ∈ Finset.range (M + 1), a i) ^ r := by
                rw [← pow_succ', Nat.sub_add_cancel hr1]
              rw [← hr_eq]; ring
            linarith only [hih, hpow]
          rw [Nat.add_sub_cancel, show ((r + 1 : ℕ) : ℝ) = (r : ℝ) + 1 by push_cast; rfl]
          linarith only [h1, h1', h2, h2',
            show ((r : ℝ) + 1) * (∑ i ∈ Finset.range (M + 1), wa i) * (∑ i ∈ Finset.range (M + 1), a i) ^ r =
              (∑ i ∈ Finset.range (M + 1), wa i) * (∑ i ∈ Finset.range (M + 1), a i) ^ r +
              (r : ℝ) * (∑ i ∈ Finset.range (M + 1), wa i) * (∑ i ∈ Finset.range (M + 1), a i) ^ r by ring]
  have hW_ge : ∀ (r K : ℕ), 1 ≤ r →
      (r : ℝ) * (∑ i ∈ Finset.range (K + 1), wa i) * (∑ i ∈ Finset.range (K + 1), a i) ^ (r - 1) ≤
        ∑ m ∈ Finset.range (r * K + 1), ((d * m + r : ℕ) : ℝ) * dropRProb d r m := by
    intro r
    induction r with
    | zero => intro _ h; omega
    | succ r ih =>
        intro K _
        have hS_nn : 0 ≤ ∑ i ∈ Finset.range (K + 1), a i := Finset.sum_nonneg fun i _ => ha_nn i
        have hE_nn : 0 ≤ ∑ i ∈ Finset.range (K + 1), wa i := Finset.sum_nonneg fun i _ => hwa_nn i
        have hsum_eq : (∑ m ∈ Finset.range ((r + 1) * K + 1), ((d * m + (r + 1) : ℕ) : ℝ) * dropRProb d (r + 1) m) =
            (∑ m ∈ Finset.range (K + r * K + 1), ∑ i ∈ Finset.range (m + 1), wa i * dropRProb d r (m - i)) +
            (∑ m ∈ Finset.range (K + r * K + 1), ∑ i ∈ Finset.range (m + 1), a i * (((d * (m - i) + r : ℕ) : ℝ) * dropRProb d r (m - i))) := by
          rw [show (r + 1) * K = K + r * K by ring, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun m _ => hW_step r m
        rw [hsum_eq]
        have h1 := mul_le_cauchy_sum hwa_nn (dropRProb_nonneg d r) K (r * K)
        have h2 := mul_le_cauchy_sum ha_nn (b := fun j => ((d * j + r : ℕ) : ℝ) * dropRProb d r j)
          (fun j => mul_nonneg (Nat.cast_nonneg _) (dropRProb_nonneg d r j)) K (r * K)
        have h1' : (∑ i ∈ Finset.range (K + 1), wa i) * (∑ i ∈ Finset.range (K + 1), a i) ^ r ≤
            (∑ i ∈ Finset.range (K + 1), wa i) * (∑ j ∈ Finset.range (r * K + 1), dropRProb d r j) :=
          mul_le_mul_of_nonneg_left (hG_ge r K) hE_nn
        by_cases hr0 : r = 0
        · subst hr0
          have h2_nn : 0 ≤ ∑ m ∈ Finset.range (K + 0 * K + 1), ∑ i ∈ Finset.range (m + 1),
              a i * (((d * (m - i) + 0 : ℕ) : ℝ) * dropRProb d 0 (m - i)) :=
            Finset.sum_nonneg fun m _ => Finset.sum_nonneg fun i _ =>
              mul_nonneg (ha_nn i) (mul_nonneg (Nat.cast_nonneg _) (dropRProb_nonneg d 0 _))
          simp only [zero_add, Nat.sub_self, pow_zero, mul_one, Nat.cast_one, one_mul] at h1' ⊢
          linarith only [h1, h1', h2_nn]
        · have hr1 : 1 ≤ r := by omega
          have h2' : (r : ℝ) * (∑ i ∈ Finset.range (K + 1), wa i) * (∑ i ∈ Finset.range (K + 1), a i) ^ r ≤
              (∑ i ∈ Finset.range (K + 1), a i) *
                (∑ j ∈ Finset.range (r * K + 1), ((d * j + r : ℕ) : ℝ) * dropRProb d r j) := by
            have hih := mul_le_mul_of_nonneg_left (ih K hr1) hS_nn
            have hpow : (∑ i ∈ Finset.range (K + 1), a i) * ((r : ℝ) * (∑ i ∈ Finset.range (K + 1), wa i) *
                (∑ i ∈ Finset.range (K + 1), a i) ^ (r - 1)) =
                (r : ℝ) * (∑ i ∈ Finset.range (K + 1), wa i) * (∑ i ∈ Finset.range (K + 1), a i) ^ r := by
              have hr_eq : (∑ i ∈ Finset.range (K + 1), a i) * (∑ i ∈ Finset.range (K + 1), a i) ^ (r - 1) =
                  (∑ i ∈ Finset.range (K + 1), a i) ^ r := by
                rw [← pow_succ', Nat.sub_add_cancel hr1]
              rw [← hr_eq]; ring
            linarith only [hih, hpow]
          rw [Nat.add_sub_cancel, show ((r + 1 : ℕ) : ℝ) = (r : ℝ) + 1 by push_cast; rfl]
          linarith only [h1, h1', h2, h2',
            show ((r : ℝ) + 1) * (∑ i ∈ Finset.range (K + 1), wa i) * (∑ i ∈ Finset.range (K + 1), a i) ^ r =
              (∑ i ∈ Finset.range (K + 1), wa i) * (∑ i ∈ Finset.range (K + 1), a i) ^ r +
              (r : ℝ) * (∑ i ∈ Finset.range (K + 1), wa i) * (∑ i ∈ Finset.range (K + 1), a i) ^ r by ring]
  have hE_step : ∀ N : ℕ, (∑ m ∈ Finset.range (N + 2), wa m) =
      (∑ m ∈ Finset.range (N + 2), a m) +
        (1 / 2 : ℝ) * (∑ m ∈ Finset.range (N + 1), ((d * m + d : ℕ) : ℝ) * dropRProb d d m) := by
    intro N
    conv_lhs => rw [Finset.sum_range_succ']
    conv_rhs => rw [Finset.sum_range_succ']
    have hwa0 : wa 0 = a 0 := by dsimp only [wa]; simp
    rw [hwa0, Finset.mul_sum]
    have htail : (∑ m ∈ Finset.range (N + 1), wa (m + 1)) =
        (∑ m ∈ Finset.range (N + 1), a (m + 1)) +
          ∑ m ∈ Finset.range (N + 1), (1 / 2 : ℝ) * (((d * m + d : ℕ) : ℝ) * dropRProb d d m) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      dsimp only [wa, a]
      rw [ballotStopDensity_succ_eq_half_dropRProb hd2 m]
      have hcast : ((d * (m + 1) + 1 : ℕ) : ℝ) = 1 + ((d * m + d : ℕ) : ℝ) := by
        exact_mod_cast (show d * (m + 1) + 1 = 1 + (d * m + d) by ring)
      rw [hcast]; ring
    rw [htail]; ring
  have hpd := ballotStopProb_eq_root hd
  set D : ℝ := 1 - ((d : ℝ) / 2) * (ballotStopProb d) ^ (d - 1)
  have hD_pos : 0 < D := by dsimp only [D]; linarith only [hpd.2.2.2]
  have hE_mono : Monotone (ballotStopMeanTrunc d) := by
    intro M₁ M₂ hM
    rw [ballotStopMeanTrunc_eq_sum_range hd2 M₁, ballotStopMeanTrunc_eq_sum_range hd2 M₂]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun m _ _ => hwa_nn m
  have hE_up : ∀ M : ℕ, ballotStopMeanTrunc d M ≤ ballotStopProb d / D := by
    intro M
    have hle_D : D * ballotStopMeanTrunc d M ≤ ballotStopProb d := by
      cases M with
      | zero =>
          rw [ballotStopMeanTrunc_eq_sum_range hd2 0, Finset.sum_range_one]
          have hw0 : ((d * 0 + 1 : ℕ) : ℝ) * ballotStopDensity d (d * 0 + 1) = 1 / 2 := by
            rw [ballotStopDensity_exact hd2 0]; norm_num
          rw [hw0]
          have hD_le1 : D ≤ 1 := by
            dsimp only [D]
            have : 0 ≤ ((d : ℝ) / 2) * (ballotStopProb d) ^ (d - 1) :=
              mul_nonneg (by positivity) (pow_nonneg (by linarith only [hpd.1]) _)
            linarith only [this]
          linarith only [hD_le1, hpd.1]
      | succ M =>
          rw [ballotStopMeanTrunc_eq_sum_range hd2 (M + 1)]
          have hstep := hE_step M
          have hW := hW_le d M (by omega)
          have hS_le : ∑ i ∈ Finset.range (M + 1), a i ≤ ballotStopProb d := by
            rw [← ballotStopCumDensity_block_eq hd2 M]
            exact ballotStopCumDensity_le_ballotStopProb d _
          have hS1_le : ∑ i ∈ Finset.range (M + 2), a i ≤ ballotStopProb d := by
            rw [← ballotStopCumDensity_block_eq hd2 (M + 1)]
            exact ballotStopCumDensity_le_ballotStopProb d _
          have hE_le : ∑ i ∈ Finset.range (M + 1), wa i ≤ ∑ i ∈ Finset.range (M + 2), wa i :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun i _ _ => hwa_nn i
          have hpow : (∑ i ∈ Finset.range (M + 1), a i) ^ (d - 1) ≤ (ballotStopProb d) ^ (d - 1) :=
            pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => ha_nn i) hS_le (d - 1)
          have hW2 : (d : ℝ) * (∑ i ∈ Finset.range (M + 1), wa i) * (∑ i ∈ Finset.range (M + 1), a i) ^ (d - 1) ≤
              (d : ℝ) * (∑ i ∈ Finset.range (M + 2), wa i) * (ballotStopProb d) ^ (d - 1) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hE_le (by positivity)) hpow
              (pow_nonneg (Finset.sum_nonneg fun i _ => ha_nn i) _)
              (mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => hwa_nn i))
          dsimp only [wa, a, D] at hstep hW hW2 hS1_le ⊢
          linarith only [hstep, hW, hW2, hS1_le]
    exact (le_div_iff₀ hD_pos).mpr (by linarith only [hle_D, mul_comm D (ballotStopMeanTrunc d M)])
  have hE_bdd : BddAbove (Set.range (ballotStopMeanTrunc d)) := ⟨ballotStopProb d / D, by rintro _ ⟨M, rfl⟩; exact hE_up M⟩
  have hE_lim : Filter.Tendsto (ballotStopMeanTrunc d) Filter.atTop (nhds (ballotStopMean d)) :=
    tendsto_atTop_ciSup hE_mono hE_bdd
  have hmean_le : ballotStopMean d ≤ ballotStopProb d / D := ciSup_le hE_up
  have hmean_ge : ballotStopProb d / D ≤ ballotStopMean d := by
    have hS_lim : Filter.Tendsto (fun K : ℕ => ballotStopCumDensity d (d * K + 1)) Filter.atTop (nhds (ballotStopProb d)) :=
      (tendsto_ballotStopCumDensity d).comp (by
        rw [Filter.tendsto_atTop_atTop]; intro B; exact ⟨B, fun K hK => by nlinarith only [hd2, hK]⟩)
    have hE_comp : Filter.Tendsto (fun K : ℕ => ballotStopMeanTrunc d (d * K + 1)) Filter.atTop (nhds (ballotStopMean d)) :=
      hE_lim.comp (by
        rw [Filter.tendsto_atTop_atTop]; intro B; exact ⟨B, fun K hK => by nlinarith only [hd2, hK]⟩)
    have hS_comp : Filter.Tendsto (fun K : ℕ => ballotStopCumDensity d (d * (d * K + 1) + 1)) Filter.atTop (nhds (ballotStopProb d)) :=
      hS_lim.comp (by
        rw [Filter.tendsto_atTop_atTop]; intro B; exact ⟨B, fun K hK => by nlinarith only [hd2, hK]⟩)
    have hlo_ineq : ∀ K : ℕ,
        ballotStopCumDensity d (d * (d * K + 1) + 1) +
          ((d : ℝ) / 2) * ballotStopMeanTrunc d K * (ballotStopCumDensity d (d * K + 1)) ^ (d - 1) ≤
        ballotStopMeanTrunc d (d * K + 1) := by
      intro K
      rw [ballotStopMeanTrunc_eq_sum_range hd2 (d * K + 1), ballotStopMeanTrunc_eq_sum_range hd2 K,
        ballotStopCumDensity_block_eq hd2 (d * K + 1), ballotStopCumDensity_block_eq hd2 K]
      have hst := hE_step (d * K)
      have hWg := hW_ge d K (by omega)
      dsimp only [wa, a] at hst hWg ⊢
      linarith only [hst, hWg]
    have hlhs_lim : Filter.Tendsto (fun K : ℕ =>
        ballotStopCumDensity d (d * (d * K + 1) + 1) +
          ((d : ℝ) / 2) * ballotStopMeanTrunc d K * (ballotStopCumDensity d (d * K + 1)) ^ (d - 1))
        Filter.atTop (nhds (ballotStopProb d + ((d : ℝ) / 2) * ballotStopMean d * (ballotStopProb d) ^ (d - 1))) :=
      hS_comp.add (((hE_lim.const_mul ((d : ℝ) / 2)).mul (hS_lim.pow (d - 1))))
    have hlim_le := le_of_tendsto_of_tendsto hlhs_lim hE_comp (Filter.Eventually.of_forall hlo_ineq)
    rw [div_le_iff₀ hD_pos]; dsimp only [D]; linarith only [hlim_le]
  have hmean_eq : ballotStopMean d = ballotStopProb d / D := le_antisymm hmean_le hmean_ge
  exact ⟨hmean_eq ▸ hE_lim, hmean_eq⟩

/-- **Theorem 2.6 (`ballotStopMean_three`) — Exact Golden-Ratio Expectation for `d = 3`**:
`ballotStopMean 3 = 1 + 1 / Real.sqrt 5` (unconditioned) and
`ballotStopMean 3 / ballotStopProb 3 = 1 + 3 / Real.sqrt 5` (conditioned on finiteness). -/
theorem ballotStopMean_three :
    ballotStopMean 3 = 1 + 1 / Real.sqrt 5 ∧
    ballotStopMean 3 / ballotStopProb 3 = 1 + 3 / Real.sqrt 5 := by
  have h3 := (tendsto_ballotStopMeanTrunc (d := 3) le_rfl).2
  rw [ballotStopProb_three] at h3 ⊢
  have hrt5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hsq5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hrt5_lo : (2 : ℝ) < Real.sqrt 5 := by
    have := Real.sqrt_lt_sqrt (by norm_num) (by norm_num : (4 : ℝ) < 5)
    rwa [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
  have hden_ne : 1 - ((3 : ℕ) : ℝ) / 2 * ((Real.sqrt 5 - 1) / 2) ^ (3 - 1) ≠ 0 := by
    norm_num
    have hrew : (1 : ℝ) - 3 / 2 * ((Real.sqrt 5 - 1) / 2) ^ 2 = (3 * Real.sqrt 5 - 5) / 4 := by
      have : ((Real.sqrt 5 - 1) / 2) ^ 2 = ((Real.sqrt 5) ^ 2 - 2 * Real.sqrt 5 + 1) / 4 := by ring
      rw [this, hsq5]; ring
    rw [hrew]; linarith only [hrt5_lo]
  have hmean : ballotStopMean 3 = 1 + 1 / Real.sqrt 5 := by
    rw [h3]
    rw [div_eq_iff hden_ne]
    norm_num
    have hpow : ((Real.sqrt 5 - 1) / 2) ^ 2 = ((Real.sqrt 5) ^ 2 - 2 * Real.sqrt 5 + 1) / 4 := by ring
    rw [hpow, hsq5]
    field_simp [hrt5_pos.ne']
    nlinarith only [hsq5]
  refine ⟨hmean, ?_⟩
  rw [hmean]
  have hphi_ne : (Real.sqrt 5 - 1) / 2 ≠ 0 := by linarith only [hrt5_lo]
  rw [div_eq_iff hphi_ne]
  field_simp [hrt5_pos.ne']
  nlinarith only [hsq5]

end FussCatalanAlgebraicRoots

/-! ## Part 3: Exact Finite-Horizon Optional Stopping, Wald's 1st & 2nd Identities, & Exact `3x + 1` Mean–Overshoot Identity -/

section OptionalStoppingAndWald

/-- Uniform expectation on the `2`-adic residue ring `Fin (2 ^ N)`. -/
noncomputable def resExp (N : ℕ) (f : Fin (2 ^ N) → ℝ) : ℝ :=
  (∑ r : Fin (2 ^ N), f r) / (2 : ℝ) ^ N

/-- Uniform probability on `Fin (2 ^ N)`. -/
noncomputable def resProb (N : ℕ) (E : Fin (2 ^ N) → Prop) : ℝ :=
  ((Finset.univ.filter E).card : ℝ) / (2 : ℝ) ^ N

/-- Adapted bounded stopping time on binary parity words `Fin N → Bool`: `τ w ≤ N`, and `{τ = k}`
depends only on the first `k` bits. -/
def IsAdaptedWordStop (N : ℕ) (τ : (Fin N → Bool) → ℕ) : Prop :=
  (∀ w, τ w ≤ N) ∧
    ∀ (k : ℕ) (w₁ w₂ : Fin N → Bool), k ≤ N →
      (∀ i : Fin N, i.1 < k → w₁ i = w₂ i) → (τ w₁ = k ↔ τ w₂ = k)

/-- Adapted bounded stopping time on `Fin (2 ^ N)` with respect to the `2`-adic parity filtration. -/
def IsAdaptedStoppingTime (N : ℕ) (τ : Fin (2 ^ N) → ℕ) : Prop :=
  (∀ r, τ r ≤ N) ∧
    ∀ (k : ℕ) (r₁ r₂ : Fin (2 ^ N)), k ≤ N →
      (∀ i : Fin N, i.1 < k → compParityVec N r₁.1 i = compParityVec N r₂.1 i) → (τ r₁ = k ↔ τ r₂ = k)

theorem resExp_compParityVec (N : ℕ) (f : (Fin N → Bool) → ℝ) :
    resExp N (fun r => f (compParityVec N r.1)) = ssrwExp N f := by
  unfold resExp ssrwExp
  congr 1
  exact Equiv.sum_comp (compParityEquiv N) f

theorem resProb_compParityVec (N : ℕ) (E : (Fin N → Bool) → Prop) :
    resProb N (fun r => E (compParityVec N r.1)) = ssrwProb N E := by
  unfold resProb ssrwProb
  congr 1
  have hcard : (Finset.univ.filter fun r : Fin (2 ^ N) => E (compParityVec N r.1)).card =
      (Finset.univ.filter E).card := by
    refine Finset.card_bij (fun r _ => compParityEquiv N r) ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      exact hr
    · intro r₁ _ r₂ _ hEq; exact (compParityEquiv N).injective hEq
    · intro w hw
      refine ⟨(compParityEquiv N).symm w, ?_, (compParityEquiv N).apply_symm_apply w⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      have hvec : compParityVec N ((compParityEquiv N).symm w).1 = w :=
        (compParityEquiv N).apply_symm_apply w
      rwa [hvec]
  rw [show @Finset.filter (Fin (2 ^ N)) (fun r => E (compParityVec N r.1)) (fun a => Classical.propDecidable _) Finset.univ =
      Finset.univ.filter (fun r : Fin (2 ^ N) => E (compParityVec N r.1)) by ext r; simp]
  rw [show @Finset.filter (Fin N → Bool) E (fun a => Classical.propDecidable _) Finset.univ =
      Finset.univ.filter E by ext w; simp]
  exact_mod_cast hcard

/-- Flip coordinate `j` of a parity word `w : Fin N → Bool`. -/
private def flipBit {N : ℕ} (j : Fin N) (w : Fin N → Bool) : Fin N → Bool :=
  fun i => if i = j then !w j else w i

private theorem flipBit_involutive {N : ℕ} (j : Fin N) : Function.Involutive (flipBit j) := by
  intro w; funext i; by_cases h : i = j <;> simp [flipBit, h]

private theorem flipBit_eq_of_lt {N : ℕ} (j : Fin N) (w : Fin N → Bool) {i : Fin N} (hi : i.1 < j.1) :
    flipBit j w i = w i := by
  dsimp only [flipBit]
  have hne : i ≠ j := fun h => by subst h; omega
  simp [hne]

/-- **Core Martingale-Increment Cancellation Lemma (`ssrwExp_predictable_mul_step_zero`)**:
for any `j : Fin N` and any `< j`-measurable function `g : (Fin N → Bool) → ℝ`,
`ssrwExp N (fun w => g w * ssrwStep (w j)) = 0`. -/
private theorem ssrwExp_predictable_mul_step_zero {N : ℕ} (j : Fin N) {g : (Fin N → Bool) → ℝ}
    (hg : ∀ w₁ w₂ : Fin N → Bool, (∀ i : Fin N, i.1 < j.1 → w₁ i = w₂ i) → g w₁ = g w₂) :
    ssrwExp N (fun w => g w * (ssrwStep (w j) : ℝ)) = 0 := by
  unfold ssrwExp
  suffices hsum : ∑ w : Fin N → Bool, g w * (ssrwStep (w j) : ℝ) = 0 by
    rw [hsum, zero_div]
  have hneg : ∑ w : Fin N → Bool, g w * (ssrwStep (w j) : ℝ) =
      -(∑ w : Fin N → Bool, g w * (ssrwStep (w j) : ℝ)) := by
    let e : (Fin N → Bool) ≃ (Fin N → Bool) := (flipBit_involutive j).toPerm (flipBit j)
    calc ∑ w : Fin N → Bool, g w * (ssrwStep (w j) : ℝ)
        = ∑ w : Fin N → Bool, g (e w) * (ssrwStep ((e w) j) : ℝ) := (Equiv.sum_comp e _).symm
      _ = ∑ w : Fin N → Bool, -(g w * (ssrwStep (w j) : ℝ)) := by
          refine Finset.sum_congr rfl fun w _ => ?_
          have hgw : g (e w) = g w := hg (e w) w fun i hi => flipBit_eq_of_lt j w hi
          have hstep : (ssrwStep ((e w) j) : ℝ) = -(ssrwStep (w j) : ℝ) := by
            dsimp only [e, Function.Involutive.toPerm, Equiv.coe_fn_mk, flipBit, ssrwStep]
            simp only [↓reduceIte]
            cases w j <;> norm_num
          rw [hgw, hstep]; ring
      _ = -(∑ w : Fin N → Bool, g w * (ssrwStep (w j) : ℝ)) :=
          Finset.sum_neg_distrib (f := fun w => g w * (ssrwStep (w j) : ℝ))
  linarith only [hneg]

private theorem ssrwPos_depend_lt {N k : ℕ} (hk : k ≤ N) {w₁ w₂ : Fin N → Bool}
    (h : ∀ i : Fin N, i.1 < k → w₁ i = w₂ i) : ssrwPos k w₁ = ssrwPos k w₂ := by
  induction k with
  | zero => simp [ssrwPos_zero]
  | succ k ih =>
      rw [ssrwPos_succ (by omega) w₁, ssrwPos_succ (by omega) w₂,
        ih (by omega) (fun i hi => h i (by omega)),
        h ⟨k, by omega⟩ (show (⟨k, by omega⟩ : Fin N).1 < k + 1 by dsimp; omega)]

private theorem isAdaptedWordStop_lt_iff {N : ℕ} {τ : (Fin N → Bool) → ℕ}
    (hτ : IsAdaptedWordStop N τ) (j : Fin N) {w₁ w₂ : Fin N → Bool}
    (h : ∀ i : Fin N, i.1 < j.1 → w₁ i = w₂ i) : j.1 < τ w₁ ↔ j.1 < τ w₂ := by
  have hnot : ∀ w, j.1 < τ w ↔ ∀ k ≤ j.1, τ w ≠ k := fun w => by
    constructor
    · intro hlt k hk heq; omega
    · intro hall; by_contra hle; push Not at hle; exact hall (τ w) hle rfl
  rw [hnot w₁, hnot w₂]
  refine forall_congr' fun k => imp_congr_right fun hk => not_congr ?_
  exact hτ.2 k w₁ w₂ (by omega) fun i hi => h i (by omega)

/-- Telescoping representation of `ssrwPos m w` and `(ssrwPos m w)^2` over `j : Fin N` for `m ≤ N`. -/
private theorem ssrwPos_telescope {N m : ℕ} (hm : m ≤ N) (w : Fin N → Bool) :
    (ssrwPos m w : ℝ) = ∑ j : Fin N, (if j.1 < m then (1 : ℝ) else 0) * (ssrwStep (w j) : ℝ) ∧
    ((ssrwPos m w : ℝ)) ^ 2 =
      ∑ j : Fin N, (if j.1 < m then (1 : ℝ) else 0) * (2 * (ssrwPos j.1 w : ℝ) * (ssrwStep (w j) : ℝ) + 1) := by
  induction m with
  | zero =>
      simp [ssrwPos_zero]
  | succ m ih =>
      obtain ⟨ih1, ih2⟩ := ih (by omega)
      have hsplit : ∀ f : Fin N → ℝ,
          (∑ j : Fin N, (if j.1 < m + 1 then (1 : ℝ) else 0) * f j) =
          (∑ j : Fin N, (if j.1 < m then (1 : ℝ) else 0) * f j) + f ⟨m, by omega⟩ := by
        intro f
        have hsub : (∑ j : Fin N, ((if j.1 < m + 1 then (1 : ℝ) else 0) * f j -
            (if j.1 < m then (1 : ℝ) else 0) * f j)) = f ⟨m, by omega⟩ := by
          rw [Finset.sum_eq_single ⟨m, by omega⟩]
          · simp
          · intro j _ hne
            have hjne : j.1 ≠ m := fun h => hne (Fin.ext h)
            split_ifs with h1 h2 <;> first | omega | ring
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        rw [Finset.sum_sub_distrib] at hsub
        linarith only [hsub]
      rw [hsplit, hsplit, ← ih1, ← ih2, ssrwPos_succ (by omega) w]
      push_cast
      have hsq : ((ssrwStep (w ⟨m, by omega⟩) : ℝ)) ^ 2 = 1 := by
        unfold ssrwStep; cases w ⟨m, by omega⟩ <;> norm_num
      constructor
      · rfl
      · linear_combination hsq

/-- **Theorem 3.1 (`wald_first_identity_word`) — Exact Finite-Horizon Wald's 1st Identity on `Fin N → Bool`**:
for EVERY adapted bounded stopping time `τ ≤ N`, `𝔼[o_τ] = (1 / 2) * 𝔼[τ]`. -/
theorem wald_first_identity_word {N : ℕ} {τ : (Fin N → Bool) → ℕ} (hτ : IsAdaptedWordStop N τ) :
    ssrwExp N (fun w => (parityOddCount (τ w) w : ℝ)) =
      (1 / 2 : ℝ) * ssrwExp N (fun w => (τ w : ℝ)) := by
  have hzero : ssrwExp N (fun w => (ssrwPos (τ w) w : ℝ)) = 0 := by
    have hrew : (fun w => (ssrwPos (τ w) w : ℝ)) =
        fun w => ∑ j : Fin N, (if j.1 < τ w then (1 : ℝ) else 0) * (ssrwStep (w j) : ℝ) := by
      funext w; exact (ssrwPos_telescope (hτ.1 w) w).1
    rw [hrew]
    unfold ssrwExp
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_eq_zero fun j _ => ?_
    exact ssrwExp_predictable_mul_step_zero j (g := fun w => if j.1 < τ w then (1 : ℝ) else 0)
      fun w₁ w₂ h => by simp only [isAdaptedWordStop_lt_iff hτ j h]
  have hrel : ssrwExp N (fun w => (ssrwPos (τ w) w : ℝ)) =
      2 * ssrwExp N (fun w => (parityOddCount (τ w) w : ℝ)) - ssrwExp N (fun w => (τ w : ℝ)) := by
    unfold ssrwExp
    have hpt : ∀ w : Fin N → Bool, (ssrwPos (τ w) w : ℝ) =
        2 * (parityOddCount (τ w) w : ℝ) - (τ w : ℝ) := fun w => by
      have hZ := ssrwPos_eq_two_mul_parityOddCount_sub (hτ.1 w) w
      exact_mod_cast hZ
    rw [Finset.sum_congr rfl fun w _ => hpt w, Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  linarith only [hzero, hrel]

/-- **Theorem 3.2 (`wald_second_identity_word`) — Exact Finite-Horizon Wald's 2nd Identity on `Fin N → Bool`**:
for EVERY adapted bounded stopping time `τ ≤ N`, `𝔼[(o_τ - τ / 2) ^ 2] = (1 / 4) * 𝔼[τ]`. -/
theorem wald_second_identity_word {N : ℕ} {τ : (Fin N → Bool) → ℕ} (hτ : IsAdaptedWordStop N τ) :
    ssrwExp N (fun w => ((parityOddCount (τ w) w : ℝ) - (1 / 2 : ℝ) * (τ w : ℝ)) ^ 2) =
      (1 / 4 : ℝ) * ssrwExp N (fun w => (τ w : ℝ)) := by
  have hsq_eq : ssrwExp N (fun w => ((ssrwPos (τ w) w : ℝ)) ^ 2) = ssrwExp N (fun w => (τ w : ℝ)) := by
    have hrew : (fun w => ((ssrwPos (τ w) w : ℝ)) ^ 2) =
        fun w => (∑ j : Fin N, (if j.1 < τ w then (1 : ℝ) else 0) * (2 * (ssrwPos j.1 w : ℝ)) * (ssrwStep (w j) : ℝ)) +
          (τ w : ℝ) := by
      funext w
      rw [(ssrwPos_telescope (hτ.1 w) w).2]
      have hcard : (∑ j : Fin N, if j.1 < τ w then (1 : ℝ) else 0) = (τ w : ℝ) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hbij : (Finset.univ.filter fun j : Fin N => j.1 < τ w).card = (Finset.range (τ w)).card := by
          refine Finset.card_bij (fun j _ => j.1) ?_ ?_ ?_
          · intro j hj; exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
          · intro j₁ _ j₂ _ hEq; exact Fin.ext hEq
          · intro k hk
            have hklt := Finset.mem_range.mp hk
            have hle := hτ.1 w
            exact ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hklt⟩, rfl⟩
        rw [hbij, Finset.card_range]
      rw [← hcard, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_; ring
    rw [hrew]
    unfold ssrwExp
    rw [Finset.sum_add_distrib, add_div]
    have hcross : (∑ w : Fin N → Bool, ∑ j : Fin N,
        ((if j.1 < τ w then (1 : ℝ) else 0) * (2 * (ssrwPos j.1 w : ℝ))) * (ssrwStep (w j) : ℝ)) / (2 : ℝ) ^ N = 0 := by
      rw [Finset.sum_comm, Finset.sum_div]
      refine Finset.sum_eq_zero fun j _ => ?_
      exact ssrwExp_predictable_mul_step_zero j
        (g := fun w => (if j.1 < τ w then (1 : ℝ) else 0) * (2 * (ssrwPos j.1 w : ℝ)))
        fun w₁ w₂ h => by
          simp only [isAdaptedWordStop_lt_iff hτ j h]
          rw [ssrwPos_depend_lt (le_of_lt j.2) h]
    rw [hcross, zero_add]
  have hrel : ssrwExp N (fun w => ((parityOddCount (τ w) w : ℝ) - (1 / 2 : ℝ) * (τ w : ℝ)) ^ 2) =
      (1 / 4 : ℝ) * ssrwExp N (fun w => ((ssrwPos (τ w) w : ℝ)) ^ 2) := by
    unfold ssrwExp
    rw [mul_div_assoc', Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun w _ => ?_
    have hZ : (ssrwPos (τ w) w : ℝ) = 2 * (parityOddCount (τ w) w : ℝ) - (τ w : ℝ) := by
      exact_mod_cast ssrwPos_eq_two_mul_parityOddCount_sub (hτ.1 w) w
    rw [hZ]; ring
  rw [hrel, hsq_eq]

private theorem isAdaptedWordStop_of_fin {N : ℕ} {τ : Fin (2 ^ N) → ℕ}
    (hτ : IsAdaptedStoppingTime N τ) :
    IsAdaptedWordStop N (fun w => τ ((compParityEquiv N).symm w)) := by
  refine ⟨fun w => hτ.1 _, fun k w₁ w₂ hk hbits => ?_⟩
  refine hτ.2 k ((compParityEquiv N).symm w₁) ((compParityEquiv N).symm w₂) hk fun i hi => ?_
  have hv₁ : compParityVec N ((compParityEquiv N).symm w₁).1 = w₁ := (compParityEquiv N).apply_symm_apply w₁
  have hv₂ : compParityVec N ((compParityEquiv N).symm w₂).1 = w₂ := (compParityEquiv N).apply_symm_apply w₂
  rw [hv₁, hv₂]; exact hbits i hi

/-- **Theorem 3.3 (`wald_first_identity_fin`) — Exact Finite-Horizon Wald's 1st Identity on `Fin (2 ^ N)`**:
for EVERY adapted bounded stopping time `τ : Fin (2 ^ N) → ℕ` (`τ ≤ N`),
`resExp N (fun r => compOddCount (τ r) r.1) = (1 / 2) * resExp N (fun r => τ r)`. -/
theorem wald_first_identity_fin {N : ℕ} {τ : Fin (2 ^ N) → ℕ} (hτ : IsAdaptedStoppingTime N τ) :
    resExp N (fun r => (compOddCount (τ r) r.1 : ℝ)) =
      (1 / 2 : ℝ) * resExp N (fun r => (τ r : ℝ)) := by
  let τw : (Fin N → Bool) → ℕ := fun w => τ ((compParityEquiv N).symm w)
  have h1 := wald_first_identity_word (isAdaptedWordStop_of_fin hτ)
  have hτ_eq : ∀ r : Fin (2 ^ N), τw (compParityVec N r.1) = τ r := fun r => by
    dsimp only [τw]; congr 1; exact (compParityEquiv N).symm_apply_apply r
  have hlhs : resExp N (fun r => (compOddCount (τ r) r.1 : ℝ)) =
      ssrwExp N (fun w => (parityOddCount (τw w) w : ℝ)) := by
    rw [← resExp_compParityVec]
    unfold resExp; congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    dsimp only; rw [hτ_eq r, parityOddCount_compParityVec (hτ.1 r) r.1]
  have hrhs : resExp N (fun r => (τ r : ℝ)) = ssrwExp N (fun w => (τw w : ℝ)) := by
    rw [← resExp_compParityVec]
    unfold resExp; congr 1
    refine Finset.sum_congr rfl fun r _ => by dsimp only; rw [hτ_eq r]
  rw [hlhs, hrhs]; exact h1

/-- **Theorem 3.4 (`wald_second_identity_fin`) — Exact Finite-Horizon Wald's 2nd Identity on `Fin (2 ^ N)`**:
for EVERY adapted bounded stopping time `τ : Fin (2 ^ N) → ℕ` (`τ ≤ N`),
`resExp N (fun r => (compOddCount (τ r) r.1 - (1 / 2) * τ r) ^ 2) = (1 / 4) * resExp N (fun r => τ r)`. -/
theorem wald_second_identity_fin {N : ℕ} {τ : Fin (2 ^ N) → ℕ} (hτ : IsAdaptedStoppingTime N τ) :
    resExp N (fun r => ((compOddCount (τ r) r.1 : ℝ) - (1 / 2 : ℝ) * (τ r : ℝ)) ^ 2) =
      (1 / 4 : ℝ) * resExp N (fun r => (τ r : ℝ)) := by
  let τw : (Fin N → Bool) → ℕ := fun w => τ ((compParityEquiv N).symm w)
  have h2 := wald_second_identity_word (isAdaptedWordStop_of_fin hτ)
  have hτ_eq : ∀ r : Fin (2 ^ N), τw (compParityVec N r.1) = τ r := fun r => by
    dsimp only [τw]; congr 1; exact (compParityEquiv N).symm_apply_apply r
  have hlhs : resExp N (fun r => ((compOddCount (τ r) r.1 : ℝ) - (1 / 2 : ℝ) * (τ r : ℝ)) ^ 2) =
      ssrwExp N (fun w => ((parityOddCount (τw w) w : ℝ) - (1 / 2 : ℝ) * (τw w : ℝ)) ^ 2) := by
    rw [← resExp_compParityVec]
    unfold resExp; congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    dsimp only; rw [hτ_eq r, parityOddCount_compParityVec (hτ.1 r) r.1]
  have hrhs : resExp N (fun r => (τ r : ℝ)) = ssrwExp N (fun w => (τw w : ℝ)) := by
    rw [← resExp_compParityVec]
    unfold resExp; congr 1
    refine Finset.sum_congr rfl fun r _ => by dsimp only; rw [hτ_eq r]
  rw [hlhs, hrhs]; exact h2

/-! ### Exact `3x + 1` Stopping-Time Mean–Overshoot Identity (`Fin (2 ^ N)` & `N → ∞`) -/

/-- Truncated `3x + 1` Terras coefficient stopping time `σ ∧ N` on `Fin (2 ^ N)`. -/
noncomputable def terrasTruncStop (N : ℕ) (r : Fin (2 ^ N)) : ℕ :=
  if h : ∃ k : ℕ, 1 ≤ k ∧ k ≤ N ∧ 3 ^ compOddCount k r.1 < 2 ^ k then Nat.find h else N

/-- Truncated `d`-slope ballot stopping time `σ_d ∧ N` on `Fin (2 ^ N)`. -/
noncomputable def ballotTruncStop (d N : ℕ) (r : Fin (2 ^ N)) : ℕ :=
  if h : ∃ k : ℕ, 1 ≤ k ∧ k ≤ N ∧ d * compOddCount k r.1 < k then Nat.find h else N

private theorem compOddCount_eq_of_parityVec_lt {N k : ℕ} (hk : k ≤ N) {r₁ r₂ : Fin (2 ^ N)}
    (h : ∀ i : Fin N, i.1 < k → compParityVec N r₁.1 i = compParityVec N r₂.1 i) :
    compOddCount k r₁.1 = compOddCount k r₂.1 := by
  rw [← parityOddCount_compParityVec hk r₁.1, ← parityOddCount_compParityVec hk r₂.1]
  unfold parityOddCount
  congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact and_congr_right fun hi => by rw [h i hi]

theorem isAdaptedStoppingTime_terrasTruncStop (N : ℕ) :
    IsAdaptedStoppingTime N (terrasTruncStop N) := by
  refine ⟨fun r => ?_, fun k r₁ r₂ hk hbits => ?_⟩
  · unfold terrasTruncStop; split_ifs with h
    · exact (Nat.find_spec h).2.1
    · exact le_rfl
  · have hodd : ∀ j ≤ k, compOddCount j r₁.1 = compOddCount j r₂.1 := fun j hj =>
      compOddCount_eq_of_parityVec_lt (le_trans hj hk) fun i hi => hbits i (lt_of_lt_of_le hi hj)
    have hchar : ∀ r : Fin (2 ^ N), terrasTruncStop N r = k ↔
        (if k < N then (1 ≤ k ∧ 3 ^ compOddCount k r.1 < 2 ^ k ∧ ∀ j, 1 ≤ j → j < k → 2 ^ j ≤ 3 ^ compOddCount j r.1)
         else ∀ j, 1 ≤ j → j < N → 2 ^ j ≤ 3 ^ compOddCount j r.1) := by
      intro r
      unfold terrasTruncStop
      by_cases hkn : k < N
      · simp only [hkn, ↓reduceIte]
        split_ifs with h
        · constructor
          · intro heq
            have hspec := Nat.find_spec h; rw [heq] at hspec
            refine ⟨hspec.1, hspec.2.2, fun j hj1 hjk => ?_⟩
            have hmin := Nat.find_min h (by omega : j < Nat.find h)
            push Not at hmin
            exact hmin hj1 (by omega)
          · rintro ⟨hk1, hlt, hmin⟩
            refine le_antisymm (Nat.find_min' h ⟨hk1, hk, hlt⟩) ?_
            by_contra hlt2; push Not at hlt2
            have hspec := Nat.find_spec h
            have := hmin (Nat.find h) hspec.1 hlt2
            omega
        · constructor
          · intro heq; omega
          · rintro ⟨hk1, hlt, _⟩; exact absurd ⟨k, hk1, hk, hlt⟩ h
      · simp only [hkn, ↓reduceIte]
        have hkN : k = N := by omega
        subst hkN
        split_ifs with h
        · constructor
          · intro heq j hj1 hjN
            have hmin := Nat.find_min h (by omega : j < Nat.find h)
            push Not at hmin
            exact hmin hj1 (le_of_lt hjN)
          · intro hall
            have hle := (Nat.find_spec h).2.1
            refine le_antisymm hle ?_
            by_contra hlt; push Not at hlt
            have hspec := Nat.find_spec h
            have := hall (Nat.find h) hspec.1 hlt
            omega
        · constructor
          · intro _ j hj1 hjN
            by_contra hlt; push Not at hlt
            exact h ⟨j, hj1, le_of_lt hjN, hlt⟩
          · intro _; rfl
    rw [hchar r₁, hchar r₂]
    split_ifs
    · refine and_congr_right fun _ => and_congr (by rw [hodd k le_rfl]) ?_
      exact forall_congr' fun j => imp_congr_right fun _ => imp_congr_right fun hjk => by rw [hodd j (le_of_lt hjk)]
    · have hkN : k = N := by omega
      exact forall_congr' fun j => imp_congr_right fun _ => imp_congr_right fun hjN => by rw [hodd j (by omega)]

theorem isAdaptedStoppingTime_ballotTruncStop (d N : ℕ) :
    IsAdaptedStoppingTime N (ballotTruncStop d N) := by
  refine ⟨fun r => ?_, fun k r₁ r₂ hk hbits => ?_⟩
  · unfold ballotTruncStop; split_ifs with h
    · exact (Nat.find_spec h).2.1
    · exact le_rfl
  · have hodd : ∀ j ≤ k, compOddCount j r₁.1 = compOddCount j r₂.1 := fun j hj =>
      compOddCount_eq_of_parityVec_lt (le_trans hj hk) fun i hi => hbits i (lt_of_lt_of_le hi hj)
    have hchar : ∀ r : Fin (2 ^ N), ballotTruncStop d N r = k ↔
        (if k < N then (1 ≤ k ∧ d * compOddCount k r.1 < k ∧ ∀ j, 1 ≤ j → j < k → j ≤ d * compOddCount j r.1)
         else ∀ j, 1 ≤ j → j < N → j ≤ d * compOddCount j r.1) := by
      intro r
      unfold ballotTruncStop
      by_cases hkn : k < N
      · simp only [hkn, ↓reduceIte]
        split_ifs with h
        · constructor
          · intro heq
            have hspec := Nat.find_spec h; rw [heq] at hspec
            refine ⟨hspec.1, hspec.2.2, fun j hj1 hjk => ?_⟩
            have hmin := Nat.find_min h (by omega : j < Nat.find h)
            push Not at hmin
            exact hmin hj1 (by omega)
          · rintro ⟨hk1, hlt, hmin⟩
            refine le_antisymm (Nat.find_min' h ⟨hk1, hk, hlt⟩) ?_
            by_contra hlt2; push Not at hlt2
            have hspec := Nat.find_spec h
            have := hmin (Nat.find h) hspec.1 hlt2
            omega
        · constructor
          · intro heq; omega
          · rintro ⟨hk1, hlt, _⟩; exact absurd ⟨k, hk1, hk, hlt⟩ h
      · simp only [hkn, ↓reduceIte]
        have hkN : k = N := by omega
        subst hkN
        split_ifs with h
        · constructor
          · intro heq j hj1 hjN
            have hmin := Nat.find_min h (by omega : j < Nat.find h)
            push Not at hmin
            exact hmin hj1 (le_of_lt hjN)
          · intro hall
            have hle := (Nat.find_spec h).2.1
            refine le_antisymm hle ?_
            by_contra hlt; push Not at hlt
            have hspec := Nat.find_spec h
            have := hall (Nat.find h) hspec.1 hlt
            omega
        · constructor
          · intro _ j hj1 hjN
            by_contra hlt; push Not at hlt
            exact h ⟨j, hj1, le_of_lt hjN, hlt⟩
          · intro _; rfl
    rw [hchar r₁, hchar r₂]
    split_ifs
    · refine and_congr_right fun _ => and_congr (by rw [hodd k le_rfl]) ?_
      exact forall_congr' fun j => imp_congr_right fun _ => imp_congr_right fun hjk => by rw [hodd j (le_of_lt hjk)]
    · have hkN : k = N := by omega
      exact forall_congr' fun j => imp_congr_right fun _ => imp_congr_right fun hjN => by rw [hodd j (by omega)]

/-- **Theorem 3.5 (`mean_overshoot_identity_fin`) — Exact Finite-Horizon Mean–Overshoot Identity**:
for EVERY adapted bounded stopping time `τ : Fin (2 ^ N) → ℕ` (in particular `terrasTruncStop N`),
`𝔼[τ] = (2 / log(4 / 3)) * 𝔼[log(2 ^ τ / 3 ^ o_τ)]`. -/
theorem mean_overshoot_identity_fin {N : ℕ} {τ : Fin (2 ^ N) → ℕ} (hτ : IsAdaptedStoppingTime N τ) :
    resExp N (fun r => (τ r : ℝ)) =
      (2 / Real.log (4 / 3 : ℝ)) *
        resExp N (fun r => Real.log ((2 : ℝ) ^ (τ r) / (3 : ℝ) ^ (compOddCount (τ r) r.1))) := by
  have hlog43_pos : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
  have hlog43 : Real.log (4 / 3 : ℝ) = 2 * Real.log 2 - Real.log 3 := by
    rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
  have hwald := wald_first_identity_fin hτ
  have hexp_log : resExp N (fun r => Real.log ((2 : ℝ) ^ (τ r) / (3 : ℝ) ^ (compOddCount (τ r) r.1))) =
      Real.log 2 * resExp N (fun r => (τ r : ℝ)) -
        Real.log 3 * resExp N (fun r => (compOddCount (τ r) r.1 : ℝ)) := by
    unfold resExp
    have hpt : ∀ r : Fin (2 ^ N),
        Real.log ((2 : ℝ) ^ (τ r) / (3 : ℝ) ^ (compOddCount (τ r) r.1)) =
        Real.log 2 * (τ r : ℝ) - Real.log 3 * (compOddCount (τ r) r.1 : ℝ) := fun r => by
      rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]; ring
    rw [Finset.sum_congr rfl fun r _ => hpt r, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    ring
  rw [hexp_log, hwald]
  have hrew : Real.log 2 * resExp N (fun r => (τ r : ℝ)) -
      Real.log 3 * ((1 / 2 : ℝ) * resExp N (fun r => (τ r : ℝ))) =
      (Real.log (4 / 3 : ℝ) / 2) * resExp N (fun r => (τ r : ℝ)) := by
    rw [hlog43]; ring
  rw [hrew]
  field_simp [hlog43_pos.ne']

/-- Exact contribution of stopping class `k` to the mean log-overshoot `𝔼[log(2^σ / 3^{o_σ}) · 1_{σ = k}]`. -/
noncomputable def terrasOvershootClass (k : ℕ) : ℝ :=
  (∑ r ∈ terrasStopClasses k, Real.log ((2 : ℝ) ^ k / (3 : ℝ) ^ (compOddCount k r.1))) / (2 : ℝ) ^ k

/-- Truncated Terras mean log-overshoot up to horizon `N`. -/
noncomputable def terrasOvershootTrunc (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 N, terrasOvershootClass k

/-- Exact infinite-horizon Terras mean log-overshoot `𝔼[log(2^σ / 3^{o_σ})]`. -/
noncomputable def terrasMeanOvershoot : ℝ :=
  sSup (Set.range terrasOvershootTrunc)

theorem terrasOvershootClass_nonneg (k : ℕ) : 0 ≤ terrasOvershootClass k := by
  unfold terrasOvershootClass
  refine div_nonneg (Finset.sum_nonneg fun r hr => ?_) (by positivity)
  simp only [terrasStopClasses, Finset.mem_filter, Finset.mem_univ, true_and] at hr
  refine Real.log_nonneg ?_
  rw [one_le_div (by positivity)]
  exact_mod_cast le_of_lt hr.2.1

theorem terrasOvershootTrunc_mono : Monotone terrasOvershootTrunc := by
  intro N₁ N₂ hN
  unfold terrasOvershootTrunc
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hN) fun k _ _ =>
    terrasOvershootClass_nonneg k

/-- Helper: cylinder sum identity on `Fin (2 ^ N)` for a function depending only on `r % 2 ^ k` (`k ≤ N`). -/
private theorem resExp_mod_pow_two_eq {k N : ℕ} (hkN : k ≤ N) (f : Fin (2 ^ k) → ℝ) :
    resExp N (fun r => f ⟨r.1 % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩) = resExp k f := by
  let e : Fin (2 ^ N) ≃ Fin (2 ^ k) × Fin (2 ^ (N - k)) :=
    (finCongr (by rw [← pow_add, Nat.add_sub_of_le hkN] : 2 ^ N = 2 ^ k * 2 ^ (N - k))).trans
      (finProdFinEquiv.symm)
  -- Direct quotient-remainder bijection `r ↦ (r % 2^k, r / 2^k)`!
  unfold resExp
  have hsum : (∑ r : Fin (2 ^ N), f ⟨r.1 % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩) =
      (2 : ℝ) ^ (N - k) * ∑ s : Fin (2 ^ k), f s := by
    have hbij : (∑ r : Fin (2 ^ N), f ⟨r.1 % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩) =
        ∑ p ∈ (Finset.univ : Finset (Fin (2 ^ k))) ×ˢ (Finset.univ : Finset (Fin (2 ^ (N - k)))), f p.1 := by
      refine Finset.sum_bij
        (fun r _ => (⟨r.1 % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩,
                     ⟨r.1 / 2 ^ k, Nat.div_lt_of_lt_mul (by rw [← pow_add, Nat.add_sub_of_le hkN]; exact r.2)⟩))
        (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
      · intro r₁ _ r₂ _ hEq
        have h1 : r₁.1 % 2 ^ k = r₂.1 % 2 ^ k := congrArg (fun p => p.1.1) hEq
        have h2 : r₁.1 / 2 ^ k = r₂.1 / 2 ^ k := congrArg (fun p => p.2.1) hEq
        apply Fin.ext
        rw [← Nat.div_add_mod r₁.1 (2 ^ k), ← Nat.div_add_mod r₂.1 (2 ^ k), h1, h2]
      · intro p _
        have hlt : p.2.1 * 2 ^ k + p.1.1 < 2 ^ N := by
          have hpow : 2 ^ k * 2 ^ (N - k) = 2 ^ N := by rw [← pow_add, Nat.add_sub_of_le hkN]
          have h1 : (p.2.1 + 1) * 2 ^ k ≤ 2 ^ (N - k) * 2 ^ k := Nat.mul_le_mul_right _ p.2.2
          rw [Nat.add_one_mul] at h1
          have h2 := p.1.2
          linarith only [h1, h2, hpow, show 2 ^ (N - k) * 2 ^ k = 2 ^ k * 2 ^ (N - k) by ring]
        refine ⟨⟨p.2.1 * 2 ^ k + p.1.1, hlt⟩, Finset.mem_univ _, ?_⟩
        apply Prod.ext
        · apply Fin.ext; dsimp only
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt p.1.2]
        · apply Fin.ext; dsimp only
          rw [add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos k), Nat.div_eq_of_lt p.1.2, zero_add]
    rw [hbij, Finset.sum_product]
    have hinner : ∀ s : Fin (2 ^ k), (∑ _y : Fin (2 ^ (N - k)), f s) = (2 : ℝ) ^ (N - k) * f s := fun s => by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    dsimp only
    rw [Finset.sum_congr rfl fun s _ => hinner s, ← Finset.mul_sum]
  rw [hsum, show (2 : ℝ) ^ N = (2 : ℝ) ^ k * (2 : ℝ) ^ (N - k) by rw [← pow_add, Nat.add_sub_of_le hkN]]
  have hne : (2 : ℝ) ^ (N - k) ≠ 0 := by positivity
  field_simp [hne]

/-- Exact finite-horizon decomposition of `terrasTruncStop N` expectation and log-overshoot. -/
private theorem terrasTruncStop_decomp (N : ℕ) :
    resExp N (fun r => (terrasTruncStop N r : ℝ)) =
      terrasMomentTrunc 1 (N + 1) + (N : ℝ) * terrasTailDensity N ∧
    |resExp N (fun r => Real.log ((2 : ℝ) ^ (terrasTruncStop N r) / (3 : ℝ) ^ (compOddCount (terrasTruncStop N r) r.1))) -
        terrasOvershootTrunc N| ≤ (N : ℝ) * Real.log 3 * terrasTailDensity N := by
  let StopAt : ℕ → Finset (Fin (2 ^ N)) := fun k =>
    Finset.univ.filter fun r : Fin (2 ^ N) =>
      ⟨r.1 % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩ ∈ terrasStopClasses k
  let TailSet : Finset (Fin (2 ^ N)) :=
    Finset.univ.filter fun r : Fin (2 ^ N) =>
      ¬ ∃ k : ℕ, 1 ≤ k ∧ k ≤ N ∧ 3 ^ compOddCount k r.1 < 2 ^ k
  have hodd_mod : ∀ {j k : ℕ} (hjk : j ≤ k) (n : ℕ), compOddCount j (n % 2 ^ k) = compOddCount j n := by
    intro j k hjk n
    rw [← compOddCount_mod j (n % 2 ^ k), Nat.mod_mod_of_dvd n (Nat.pow_dvd_pow 2 hjk), compOddCount_mod j n]
  have hmem_stop : ∀ {k : ℕ}, k ∈ Finset.Icc 1 N → ∀ r : Fin (2 ^ N),
      r ∈ StopAt k ↔
        (∃ j : ℕ, 1 ≤ j ∧ j ≤ N ∧ 3 ^ compOddCount j r.1 < 2 ^ j) ∧ terrasTruncStop N r = k := by
    intro k hk r
    have hk1 := (Finset.mem_Icc.mp hk).1; have hkN := (Finset.mem_Icc.mp hk).2
    simp only [StopAt, terrasStopClasses, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hodd_mod le_rfl]
    have hmin_rew : (∀ j, 1 ≤ j → j < k → 2 ^ j ≤ 3 ^ compOddCount j (r.1 % 2 ^ k)) ↔
        (∀ j, 1 ≤ j → j < k → 2 ^ j ≤ 3 ^ compOddCount j r.1) :=
      forall_congr' fun j => imp_congr_right fun _ => imp_congr_right fun hjk => by
        rw [hodd_mod (le_of_lt hjk)]
    rw [hmin_rew]
    constructor
    · rintro ⟨_, hlt, hmin⟩
      have hex : ∃ j : ℕ, 1 ≤ j ∧ j ≤ N ∧ 3 ^ compOddCount j r.1 < 2 ^ j := ⟨k, hk1, hkN, hlt⟩
      refine ⟨hex, ?_⟩
      unfold terrasTruncStop; simp only [hex, ↓reduceDIte]
      refine le_antisymm (Nat.find_min' hex ⟨hk1, hkN, hlt⟩) ?_
      by_contra hlt2; push Not at hlt2
      have hspec := Nat.find_spec hex
      have := hmin (Nat.find hex) hspec.1 hlt2; omega
    · rintro ⟨hex, heq⟩
      unfold terrasTruncStop at heq; simp only [hex, ↓reduceDIte] at heq
      have hspec := Nat.find_spec hex; rw [heq] at hspec
      refine ⟨hk1, hspec.2.2, fun j hj1 hjk => ?_⟩
      have hmin := Nat.find_min hex (by omega : j < Nat.find hex)
      push Not at hmin
      exact hmin hj1 (by omega)
  have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 N : Set ℕ) StopAt := by
    intro k₁ hk₁ k₂ hk₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro r hr₁ hr₂
    have h1 := ((hmem_stop hk₁ r).mp hr₁).2
    have h2 := ((hmem_stop hk₂ r).mp hr₂).2
    exact hne (h1.symm.trans h2)
  have hdisj_tail : Disjoint ((Finset.Icc 1 N).biUnion StopAt) TailSet := by
    rw [Finset.disjoint_left]
    intro r hr1 hr2
    rcases Finset.mem_biUnion.mp hr1 with ⟨k, hk, hrk⟩
    exact (Finset.mem_filter.mp hr2).2 ((hmem_stop hk r).mp hrk).1
  have huniv : (Finset.Icc 1 N).biUnion StopAt ∪ TailSet = Finset.univ := by
    ext r
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, iff_true]
    by_cases hex : ∃ k : ℕ, 1 ≤ k ∧ k ≤ N ∧ 3 ^ compOddCount k r.1 < 2 ^ k
    · left
      set k := Nat.find hex
      have hk_mem : k ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨(Nat.find_spec hex).1, (Nat.find_spec hex).2.1⟩
      refine ⟨k, hk_mem, (hmem_stop hk_mem r).mpr ⟨hex, ?_⟩⟩
      unfold terrasTruncStop; simp only [hex, ↓reduceDIte]; rfl
    · right; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hex⟩
  have htail_card : (TailSet.card : ℝ) / (2 : ℝ) ^ N = terrasTailDensity N := by
    have h1 : (TailSet.card : ℝ) / (2 : ℝ) ^ N = 1 - genTerrasCumDensity 3 N := by
      unfold genTerrasCumDensity
      have hcompl : (Finset.univ.filter fun r : Fin (2 ^ N) =>
          ∃ j ∈ Finset.Icc 1 N, 3 ^ compOddCount j r.1 < 2 ^ j).card + TailSet.card = 2 ^ N := by
        have hadd := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (2 ^ N))))
          (p := fun r : Fin (2 ^ N) => ∃ j ∈ Finset.Icc 1 N, 3 ^ compOddCount j r.1 < 2 ^ j)
        rw [Finset.card_univ, Fintype.card_fin] at hadd
        have htail_eq : Finset.univ.filter (fun r : Fin (2 ^ N) => ¬ ∃ j ∈ Finset.Icc 1 N, 3 ^ compOddCount j r.1 < 2 ^ j) = TailSet := by
          ext r; simp only [TailSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc]
          exact not_congr ⟨fun ⟨j, ⟨h1, h2⟩, h3⟩ => ⟨j, h1, h2, h3⟩, fun ⟨j, h1, h2, h3⟩ => ⟨j, ⟨h1, h2⟩, h3⟩⟩
        rw [htail_eq] at hadd; exact hadd
      rw [show @Finset.filter (Fin (2 ^ N)) (fun r => ∃ j ∈ Finset.Icc 1 N, 3 ^ compOddCount j r.1 < 2 ^ j)
          (fun a => Classical.propDecidable _) Finset.univ =
          Finset.univ.filter (fun r : Fin (2 ^ N) => ∃ j ∈ Finset.Icc 1 N, 3 ^ compOddCount j r.1 < 2 ^ j) by ext r; simp]
      have hR : ((Finset.univ.filter fun r : Fin (2 ^ N) =>
          ∃ j ∈ Finset.Icc 1 N, 3 ^ compOddCount j r.1 < 2 ^ j).card : ℝ) + (TailSet.card : ℝ) = (2 : ℝ) ^ N := by
        exact_mod_cast hcompl
      have hne : (2 : ℝ) ^ N ≠ 0 := by positivity
      field_simp [hne]; linarith only [hR]
    rw [h1, genTerrasCumDensity_three_eq_terrasCumDensity]; rfl
  -- General partition sum formula on `Fin (2 ^ N)`:
  have hpart_sum : ∀ g : Fin (2 ^ N) → ℝ,
      resExp N g =
        (∑ k ∈ Finset.Icc 1 N, (∑ r ∈ StopAt k, g r) / (2 : ℝ) ^ N) +
        (∑ r ∈ TailSet, g r) / (2 : ℝ) ^ N := by
    intro g
    unfold resExp
    rw [← Finset.sum_div, ← add_div]
    congr 1
    rw [← huniv, Finset.sum_union hdisj_tail, Finset.sum_biUnion hdisj]
  -- Part 1: exact mean of `terrasTruncStop N`:
  constructor
  · rw [hpart_sum]
    have hmain : (∑ k ∈ Finset.Icc 1 N, (∑ r ∈ StopAt k, (terrasTruncStop N r : ℝ)) / (2 : ℝ) ^ N) =
        terrasMomentTrunc 1 (N + 1) := by
      have hterm : ∀ k ∈ Finset.Icc 1 N,
          (∑ r ∈ StopAt k, (terrasTruncStop N r : ℝ)) / (2 : ℝ) ^ N = (k : ℝ) * terrasDensity k := by
        intro k hk
        have hkN := (Finset.mem_Icc.mp hk).2
        have hsum_k : (∑ r ∈ StopAt k, (terrasTruncStop N r : ℝ)) / (2 : ℝ) ^ N =
            resExp N (fun r => if ⟨r.1 % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩ ∈ terrasStopClasses k then (k : ℝ) else 0) := by
          unfold resExp; congr 1
          rw [← Finset.sum_filter]
          refine Finset.sum_congr rfl fun r hr => ?_
          rw [((hmem_stop hk r).mp hr).2]
        rw [hsum_k, resExp_mod_pow_two_eq hkN (fun s => if s ∈ terrasStopClasses k then (k : ℝ) else 0)]
        unfold resExp terrasDensity
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Finset.filter_mem_eq_inter, Finset.univ_inter]
        ring
      rw [Finset.sum_congr rfl hterm]
      unfold terrasMomentTrunc
      rw [Finset.sum_range_succ', terrasDensity_zero, mul_zero, add_zero]
      have hbij : ∑ k ∈ Finset.Icc 1 N, (k : ℝ) * terrasDensity k =
          ∑ x ∈ Finset.range N, ((x + 1 : ℕ) : ℝ) ^ 1 * terrasDensity (x + 1) := by
        refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
        · intro k hk; have := Finset.mem_Icc.mp hk; exact Finset.mem_range.mpr (by omega)
        · intro k₁ hk₁ k₂ hk₂ hEq
          have := (Finset.mem_Icc.mp hk₁).1; have := (Finset.mem_Icc.mp hk₂).1; omega
        · intro x hx; refine ⟨x + 1, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hx; omega⟩, by omega⟩
        · intro k hk
          have hk1 := (Finset.mem_Icc.mp hk).1
          rw [Nat.sub_add_cancel hk1, pow_one]
      exact hbij
    have htail : (∑ r ∈ TailSet, (terrasTruncStop N r : ℝ)) / (2 : ℝ) ^ N = (N : ℝ) * terrasTailDensity N := by
      have hpt : ∀ r ∈ TailSet, (terrasTruncStop N r : ℝ) = (N : ℝ) := fun r hr => by
        have hnot := (Finset.mem_filter.mp hr).2
        unfold terrasTruncStop; simp only [hnot, ↓reduceDIte]
      rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul, mul_comm, mul_div_assoc, htail_card]
    rw [hmain, htail]
  -- Part 2: exact log-overshoot truncation error:
  · rw [hpart_sum]
    have hmain : (∑ k ∈ Finset.Icc 1 N,
        (∑ r ∈ StopAt k, Real.log ((2 : ℝ) ^ (terrasTruncStop N r) / (3 : ℝ) ^ (compOddCount (terrasTruncStop N r) r.1))) /
          (2 : ℝ) ^ N) = terrasOvershootTrunc N := by
      unfold terrasOvershootTrunc
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkN := (Finset.mem_Icc.mp hk).2
      have hsum_k : (∑ r ∈ StopAt k, Real.log ((2 : ℝ) ^ (terrasTruncStop N r) / (3 : ℝ) ^ (compOddCount (terrasTruncStop N r) r.1))) /
            (2 : ℝ) ^ N =
          resExp N (fun r => if ⟨r.1 % 2 ^ k, Nat.mod_lt _ (Nat.two_pow_pos k)⟩ ∈ terrasStopClasses k then
            Real.log ((2 : ℝ) ^ k / (3 : ℝ) ^ (compOddCount k (r.1 % 2 ^ k))) else 0) := by
        unfold resExp; congr 1
        rw [← Finset.sum_filter]
        refine Finset.sum_congr rfl fun r hr => ?_
        rw [((hmem_stop hk r).mp hr).2, hodd_mod le_rfl]
      rw [hsum_k, resExp_mod_pow_two_eq hkN (fun s => if s ∈ terrasStopClasses k then
        Real.log ((2 : ℝ) ^ k / (3 : ℝ) ^ (compOddCount k s.1)) else 0)]
      unfold resExp terrasOvershootClass
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [hmain, add_sub_cancel_left, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ N)]
    have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
    have hlog2_lt : Real.log 2 ≤ Real.log 3 := Real.log_le_log (by norm_num) (by norm_num)
    have hbound : |∑ r ∈ TailSet, Real.log ((2 : ℝ) ^ (terrasTruncStop N r) / (3 : ℝ) ^ (compOddCount (terrasTruncStop N r) r.1))| ≤
        (TailSet.card : ℝ) * ((N : ℝ) * Real.log 3) := by
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      calc ∑ r ∈ TailSet, |Real.log ((2 : ℝ) ^ (terrasTruncStop N r) / (3 : ℝ) ^ (compOddCount (terrasTruncStop N r) r.1))|
          ≤ ∑ _r ∈ TailSet, ((N : ℝ) * Real.log 3) := by
            refine Finset.sum_le_sum fun r hr => ?_
            have hnot := (Finset.mem_filter.mp hr).2
            have hτN : terrasTruncStop N r = N := by unfold terrasTruncStop; simp only [hnot, ↓reduceDIte]
            rw [hτN, Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
            have ho_le : (compOddCount N r.1 : ℝ) ≤ (N : ℝ) := by
              rw [← parityOddCount_compParityVec le_rfl]
              exact_mod_cast parityOddCount_le le_rfl (compParityVec N r.1)
            have ho_nn : (0 : ℝ) ≤ (compOddCount N r.1 : ℝ) := Nat.cast_nonneg _
            have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg _
            have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
            rw [abs_le]; constructor <;> nlinarith only [ho_le, ho_nn, hN_nn, hlog2_pos, hlog3_pos, hlog2_lt]
        _ = (TailSet.card : ℝ) * ((N : ℝ) * Real.log 3) := by rw [Finset.sum_const, nsmul_eq_mul]
    calc |∑ r ∈ TailSet, Real.log ((2 : ℝ) ^ (terrasTruncStop N r) / (3 : ℝ) ^ (compOddCount (terrasTruncStop N r) r.1))| / (2 : ℝ) ^ N
        ≤ ((TailSet.card : ℝ) * ((N : ℝ) * Real.log 3)) / (2 : ℝ) ^ N := div_le_div_of_nonneg_right hbound (by positivity)
      _ = (N : ℝ) * Real.log 3 * ((TailSet.card : ℝ) / (2 : ℝ) ^ N) := by ring
      _ = (N : ℝ) * Real.log 3 * terrasTailDensity N := by rw [htail_card]

/-- **Theorem 3.6 (`terras_mean_overshoot_limit`) — Infinite-Horizon `3x + 1` Mean–Overshoot Identity**:
`terrasOvershootTrunc N → terrasMeanOvershoot` and
`terrasMoment 1 = (2 / Real.log (4 / 3)) * terrasMeanOvershoot`! -/
theorem terras_mean_overshoot_limit :
    Filter.Tendsto terrasOvershootTrunc Filter.atTop (nhds terrasMeanOvershoot) ∧
    terrasMoment 1 = (2 / Real.log (4 / 3 : ℝ)) * terrasMeanOvershoot := by
  have hlog43_pos : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  -- Show `(N : ℝ) * terrasTailDensity N → 0` via `terrasTailDensity N ≤ rhoHalf ^ N`:
  have hN_tail_zero : Filter.Tendsto (fun N : ℕ => (N : ℝ) * terrasTailDensity N) Filter.atTop (nhds 0) := by
    have hq_pos : 0 < (1 + rhoHalf) / 2 := by have := rhoHalf_pos; linarith
    have hq_lt1 : (1 + rhoHalf) / 2 < 1 := by have := rhoHalf_lt_one; linarith
    have hratio : rhoHalf < (1 + rhoHalf) / 2 := by have := rhoHalf_lt_one; linarith
    -- For every `N`, `(N : ℝ) * rhoHalf ^ N ≤ C * ((1 + rhoHalf)/2) ^ N → 0`:
    have hN_rho : Filter.Tendsto (fun N : ℕ => (N : ℝ) * rhoHalf ^ N) Filter.atTop (nhds 0) := by
      set α : ℝ := ((1 + rhoHalf) / 2) / rhoHalf - 1
      have hα_pos : 0 < α := by
        dsimp only [α]; rw [sub_pos, one_lt_div rhoHalf_pos]; exact hratio
      have hbd : ∀ N : ℕ, (N : ℝ) * rhoHalf ^ N ≤ (1 / α) * ((1 + rhoHalf) / 2) ^ N := by
        intro N
        have h1 : 1 + (N : ℝ) * α ≤ (1 + α) ^ N := one_add_mul_le_pow (by linarith only [hα_pos]) N
        have h1α : 1 + α = ((1 + rhoHalf) / 2) / rhoHalf := by dsimp only [α]; ring
        rw [h1α, div_pow] at h1
        have hmul := mul_le_mul_of_nonneg_right (show (N : ℝ) * α ≤ ((1 + rhoHalf) / 2) ^ N / rhoHalf ^ N by linarith only [h1])
          (pow_nonneg rhoHalf_pos.le N)
        rw [div_mul_cancel₀ _ (pow_ne_zero N rhoHalf_pos.ne')] at hmul
        have hdiv := div_le_div_of_nonneg_right hmul hα_pos.le
        have hlhs : (N : ℝ) * α * rhoHalf ^ N / α = (N : ℝ) * rhoHalf ^ N := by field_simp [hα_pos.ne']
        have hrhs : ((1 + rhoHalf) / 2) ^ N / α = (1 / α) * ((1 + rhoHalf) / 2) ^ N := by ring
        linarith only [hdiv, hlhs, hrhs]
      have hlim_hi : Filter.Tendsto (fun N : ℕ => (1 / α) * ((1 + rhoHalf) / 2) ^ N) Filter.atTop (nhds 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq_pos.le hq_lt1).const_mul (1 / α)
      exact squeeze_zero (fun N => mul_nonneg (Nat.cast_nonneg N) (pow_nonneg rhoHalf_pos.le N)) hbd hlim_hi
    refine squeeze_zero (fun N => mul_nonneg (Nat.cast_nonneg N) (terrasTailDensity_nonneg N)) ?_ hN_rho
    intro N
    exact mul_le_mul_of_nonneg_left (terrasTailDensity_le_rhoHalf_pow N) (Nat.cast_nonneg N)
  have hmean_lim : Filter.Tendsto (fun N : ℕ => resExp N (fun r => (terrasTruncStop N r : ℝ)))
      Filter.atTop (nhds (terrasMoment 1)) := by
    have h1 := ((tendsto_terrasMomentTrunc 1).comp (Filter.tendsto_add_atTop_nat 1)).add hN_tail_zero
    simp only [add_zero] at h1
    refine h1.congr fun N => ?_
    dsimp only [Function.comp_apply]
    exact (terrasTruncStop_decomp N).1.symm
  have hlog_lim : Filter.Tendsto
      (fun N : ℕ => resExp N (fun r => Real.log ((2 : ℝ) ^ (terrasTruncStop N r) / (3 : ℝ) ^ (compOddCount (terrasTruncStop N r) r.1))))
      Filter.atTop (nhds ((Real.log (4 / 3 : ℝ) / 2) * terrasMoment 1)) := by
    have h1 := hmean_lim.const_mul (Real.log (4 / 3 : ℝ) / 2)
    refine h1.congr fun N => ?_
    have hm := mean_overshoot_identity_fin (isAdaptedStoppingTime_terrasTruncStop N)
    rw [hm]; field_simp [hlog43_pos.ne']
  have hovershoot_lim : Filter.Tendsto terrasOvershootTrunc Filter.atTop
      (nhds ((Real.log (4 / 3 : ℝ) / 2) * terrasMoment 1)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hlog_lim (ε / 2) (by positivity)
    have herr_lim : Filter.Tendsto (fun N : ℕ => (N : ℝ) * Real.log 3 * terrasTailDensity N) Filter.atTop (nhds 0) := by
      have h := hN_tail_zero.const_mul (Real.log 3)
      simp only [mul_zero] at h
      exact h.congr fun N => by ring
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp herr_lim (ε / 2) (by positivity)
    refine ⟨max N₁ N₂, fun N hN => ?_⟩
    have h1 := hN₁ N (le_trans (le_max_left _ _) hN)
    have h2 := hN₂ N (le_trans (le_max_right _ _) hN)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg N) hlog3_pos.le) (terrasTailDensity_nonneg N))] at h2
    have hd := (terrasTruncStop_decomp N).2
    rw [Real.dist_eq] at h1 ⊢
    have htri := abs_sub_le (terrasOvershootTrunc N)
      (resExp N (fun r => Real.log ((2 : ℝ) ^ (terrasTruncStop N r) / (3 : ℝ) ^ (compOddCount (terrasTruncStop N r) r.1))))
      ((Real.log (4 / 3 : ℝ) / 2) * terrasMoment 1)
    rw [abs_sub_comm] at hd
    linarith only [htri, hd, h1, h2]
  have hbdd : BddAbove (Set.range terrasOvershootTrunc) := by
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hovershoot_lim 1 one_pos
    refine ⟨(Real.log (4 / 3 : ℝ) / 2) * terrasMoment 1 + 1, ?_⟩
    rintro _ ⟨N, rfl⟩
    have hle : terrasOvershootTrunc N ≤ terrasOvershootTrunc (max N M) :=
      terrasOvershootTrunc_mono (le_max_left N M)
    have hdist := hM (max N M) (le_max_right N M)
    rw [Real.dist_eq, abs_lt] at hdist
    linarith only [hle, hdist.2]
  have hsup_lim : Filter.Tendsto terrasOvershootTrunc Filter.atTop (nhds terrasMeanOvershoot) :=
    tendsto_atTop_ciSup terrasOvershootTrunc_mono hbdd
  have heq : terrasMeanOvershoot = (Real.log (4 / 3 : ℝ) / 2) * terrasMoment 1 :=
    tendsto_nhds_unique hsup_lim hovershoot_lim
  refine ⟨hsup_lim, ?_⟩
  rw [heq]; field_simp [hlog43_pos.ne']

end OptionalStoppingAndWald

/-! ## Part 4: Discrete Doob Maximal `L^2` Inequality, Maximal Azuma–Hoeffding Concentration, & `4.82×`-Past-Terras Transport -/

section DoobMaximalAndAzumaHoeffding

/-- Replace coordinate `j` of a parity word `w : Fin N → Bool` with `b : Bool`. -/
def setBit {N : ℕ} (j : Fin N) (b : Bool) (w : Fin N → Bool) : Fin N → Bool :=
  fun i => if i = j then b else w i

private theorem ssrwPos_succ_setBit {N : ℕ} (j : Fin N) (b : Bool) (w : Fin N → Bool) :
    ssrwPos (j.1 + 1) (setBit j b w) = ssrwPos j.1 w + ssrwStep b := by
  rw [ssrwPos_succ j.2]
  have hpre : ssrwPos j.1 (setBit j b w) = ssrwPos j.1 w :=
    ssrwPos_depend_lt (le_of_lt j.2) fun i hi => by
      dsimp only [setBit]
      have hne : i ≠ j := fun h => by subst h; omega
      simp [hne]
  have hbit : setBit j b w j = b := by simp [setBit]
  have hfin : (⟨j.1, j.2⟩ : Fin N) = j := Fin.eta j j.2
  rw [hpre, hfin, hbit]

/-- Nonnegative adapted discrete submartingale on `Fin N → Bool`. -/
def IsWordSubmartingale (N : ℕ) (Z : ℕ → (Fin N → Bool) → ℝ) : Prop :=
  (∀ j ≤ N, ∀ w, 0 ≤ Z j w) ∧
  (∀ j ≤ N, ∀ w₁ w₂ : Fin N → Bool, (∀ i : Fin N, i.1 < j → w₁ i = w₂ i) → Z j w₁ = Z j w₂) ∧
  (∀ (j : Fin N) (w : Fin N → Bool),
    Z j.1 w ≤ (1 / 2 : ℝ) * (Z (j.1 + 1) (setBit j false w) + Z (j.1 + 1) (setBit j true w)))

/-- Running maximum `max_{0 ≤ j ≤ N} Z j w` of a discrete process `Z` on `Fin N → Bool`. -/
noncomputable def wordRunningMax (N : ℕ) (Z : ℕ → (Fin N → Bool) → ℝ) (w : Fin N → Bool) : ℝ :=
  Finset.sup' (Finset.Icc 0 N) ⟨0, by simp⟩ (fun j => Z j w)

/-- Running maximum deviation `max_{0 ≤ j ≤ N} |compOddCount j n - j / 2|` of a Collatz trajectory. -/
noncomputable def compMaxDev (N n : ℕ) : ℝ :=
  Finset.sup' (Finset.Icc 0 N) ⟨0, by simp⟩ (fun j => |(compOddCount j n : ℝ) - (j : ℝ) / 2|)

private theorem ssrwExp_submartingale_step {N : ℕ} {Z : ℕ → (Fin N → Bool) → ℝ}
    (hZ : IsWordSubmartingale N Z) (j : Fin N) {E : (Fin N → Bool) → Prop}
    (hE : ∀ w₁ w₂ : Fin N → Bool, (∀ i : Fin N, i.1 < j.1 → w₁ i = w₂ i) → (E w₁ ↔ E w₂)) :
    ssrwExp N (fun w => if E w then Z j.1 w else 0) ≤
      ssrwExp N (fun w => if E w then Z (j.1 + 1) w else 0) := by
  unfold ssrwExp
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  let e : (Fin N → Bool) ≃ (Fin N → Bool) := (flipBit_involutive j).toPerm (flipBit j)
  have hsum_flip : (∑ w : Fin N → Bool, if E w then Z (j.1 + 1) w else 0) =
      ∑ w : Fin N → Bool, if E w then Z (j.1 + 1) (flipBit j w) else 0 := by
    calc ∑ w : Fin N → Bool, (if E w then Z (j.1 + 1) w else 0)
        = ∑ w : Fin N → Bool, (if E (e w) then Z (j.1 + 1) (e w) else 0) := (Equiv.sum_comp e _).symm
      _ = ∑ w : Fin N → Bool, (if E w then Z (j.1 + 1) (flipBit j w) else 0) := by
          refine Finset.sum_congr rfl fun w _ => ?_
          have hiff : E (e w) ↔ E w := hE (e w) w fun i hi => flipBit_eq_of_lt j w hi
          simp only [hiff]; rfl
  have hpt : ∀ w : Fin N → Bool,
      2 * (if E w then Z j.1 w else 0) ≤
        (if E w then Z (j.1 + 1) w else 0) + (if E w then Z (j.1 + 1) (flipBit j w) else 0) := by
    intro w
    by_cases hEw : E w
    · simp only [hEw, ↓reduceIte]
      have hsub := hZ.2.2 j w
      have hpair : Z (j.1 + 1) w + Z (j.1 + 1) (flipBit j w) =
          Z (j.1 + 1) (setBit j false w) + Z (j.1 + 1) (setBit j true w) := by
        cases hbj : w j
        · have hw_eq : w = setBit j false w := by
            funext i; dsimp only [setBit]; split_ifs with h
            · subst h; exact hbj
            · rfl
          have hf_eq : flipBit j w = setBit j true w := by
            funext i; dsimp only [flipBit, setBit]; split_ifs with h
            · simp [hbj]
            · rfl
          rw [← hw_eq, ← hf_eq]
        · have hw_eq : w = setBit j true w := by
            funext i; dsimp only [setBit]; split_ifs with h
            · subst h; exact hbj
            · rfl
          have hf_eq : flipBit j w = setBit j false w := by
            funext i; dsimp only [flipBit, setBit]; split_ifs with h
            · simp [hbj]
            · rfl
          rw [← hw_eq, ← hf_eq, add_comm]
      linarith only [hsub, hpair]
    · simp [hEw]
  have h2 := Finset.sum_le_sum fun w (_ : w ∈ Finset.univ) => hpt w
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← hsum_flip] at h2
  linarith only [h2]

private theorem ssrwExp_submartingale_le {N : ℕ} {Z : ℕ → (Fin N → Bool) → ℝ}
    (hZ : IsWordSubmartingale N Z) {k : ℕ} (hk : k ≤ N) {E : (Fin N → Bool) → Prop}
    (hE : ∀ w₁ w₂ : Fin N → Bool, (∀ i : Fin N, i.1 < k → w₁ i = w₂ i) → (E w₁ ↔ E w₂)) :
    ssrwExp N (fun w => if E w then Z k w else 0) ≤
      ssrwExp N (fun w => if E w then Z N w else 0) := by
  have hgen : ∀ m, k ≤ m → m ≤ N →
      ssrwExp N (fun w => if E w then Z k w else 0) ≤
        ssrwExp N (fun w => if E w then Z m w else 0) := by
    intro m hkm hmN
    induction m with
    | zero =>
        have hk0 : k = 0 := by omega
        subst hk0; exact le_rfl
    | succ m ih =>
        by_cases hkm' : k ≤ m
        · refine le_trans (ih hkm' (by omega)) ?_
          exact ssrwExp_submartingale_step hZ ⟨m, by omega⟩ fun w₁ w₂ h =>
            hE w₁ w₂ fun i hi => h i (by dsimp only; omega)
        · have hkeq : k = m + 1 := by omega
          subst hkeq; exact le_rfl
  exact hgen N hk le_rfl

/-- **Theorem 4.1 (`doob_submartingale_maximal_word`) — Exact Discrete Doob Submartingale Maximal Inequality**:
for EVERY nonnegative adapted submartingale `Z` on `Fin N → Bool` and EVERY `λ > 0`,
`λ * ℙ(max_{0 ≤ j ≤ N} Z j ≥ λ) ≤ 𝔼[Z_N · 1_{max Z ≥ λ}] ≤ 𝔼[Z_N]`. -/
theorem doob_submartingale_maximal_word {N : ℕ} {Z : ℕ → (Fin N → Bool) → ℝ}
    (hZ : IsWordSubmartingale N Z) {lam : ℝ} (_hlam : 0 < lam) :
    lam * ssrwProb N (fun w => lam ≤ wordRunningMax N Z w) ≤
      ssrwExp N (fun w => if lam ≤ wordRunningMax N Z w then Z N w else 0) ∧
    ssrwExp N (fun w => if lam ≤ wordRunningMax N Z w then Z N w else 0) ≤
      ssrwExp N (Z N) := by
  let E : ℕ → (Fin N → Bool) → Prop := fun k w =>
    lam ≤ Z k w ∧ ∀ j < k, Z j w < lam
  have hE_adapt : ∀ k ≤ N, ∀ w₁ w₂ : Fin N → Bool, (∀ i : Fin N, i.1 < k → w₁ i = w₂ i) → (E k w₁ ↔ E k w₂) := by
    intro k hk w₁ w₂ hbits
    dsimp only [E]
    refine and_congr (by rw [hZ.2.1 k hk w₁ w₂ hbits]) ?_
    exact forall_congr' fun j => imp_congr_right fun hjk => by
      rw [hZ.2.1 j (le_trans (le_of_lt hjk) hk) w₁ w₂ fun i hi => hbits i (lt_trans hi hjk)]
  have hdisj : Set.PairwiseDisjoint (Finset.Icc 0 N : Set ℕ) (fun k => Finset.univ.filter (E k)) := by
    intro k₁ _ k₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro w hw₁ hw₂
    have h1 := (Finset.mem_filter.mp hw₁).2
    have h2 := (Finset.mem_filter.mp hw₂).2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · linarith only [h1.1, h2.2 k₁ hlt]
    · linarith only [h2.1, h1.2 k₂ hgt]
  have hunion : (Finset.Icc 0 N).biUnion (fun k => Finset.univ.filter (E k)) =
      Finset.univ.filter (fun w : Fin N → Bool => lam ≤ wordRunningMax N Z w) := by
    ext w
    constructor
    · intro hw
      rcases Finset.mem_biUnion.mp hw with ⟨k, hk, hEk⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      unfold wordRunningMax
      exact le_trans (Finset.mem_filter.mp hEk).2.1 (Finset.le_sup' (fun j => Z j w) hk)
    · intro hw
      have hmax : lam ≤ wordRunningMax N Z w := (Finset.mem_filter.mp hw).2
      unfold wordRunningMax at hmax
      obtain ⟨j, hj, hjeq⟩ := Finset.exists_mem_eq_sup' (s := Finset.Icc 0 N) ⟨0, by simp⟩ (fun j => Z j w)
      rw [hjeq] at hmax
      have hex : ∃ k : ℕ, k ≤ N ∧ lam ≤ Z k w := ⟨j, (Finset.mem_Icc.mp hj).2, hmax⟩
      refine Finset.mem_biUnion.mpr ⟨Nat.find hex, Finset.mem_Icc.mpr ⟨Nat.zero_le _, (Nat.find_spec hex).1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Nat.find_spec hex).2, fun t ht => ?_⟩⟩
      have hnot := Nat.find_min hex ht
      push Not at hnot
      exact hnot (le_trans (le_of_lt ht) (Nat.find_spec hex).1)
  have hpart1 : lam * ssrwProb N (fun w => lam ≤ wordRunningMax N Z w) ≤
      ssrwExp N (fun w => if lam ≤ wordRunningMax N Z w then Z N w else 0) := by
    have hstep_k : ∀ k ∈ Finset.Icc 0 N,
        lam * ssrwProb N (E k) ≤ ssrwExp N (fun w => if E k w then Z N w else 0) := by
      intro k hk
      have hkN := (Finset.mem_Icc.mp hk).2
      have h1 : lam * ssrwProb N (E k) ≤ ssrwExp N (fun w => if E k w then Z k w else 0) := by
        rw [← ssrwExp_indicator]
        unfold ssrwExp
        rw [mul_div_assoc', Finset.mul_sum]
        refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun w _ => ?_) (by positivity)
        by_cases hEw : E k w
        · simp only [hEw, ↓reduceIte, mul_one]; exact hEw.1
        · simp [hEw]
      have hsub := ssrwExp_submartingale_le hZ hkN (hE_adapt k hkN)
      have hdec1 : ssrwExp N (fun w => if E k w then Z k w else 0) =
          ssrwExp N (fun w => @ite ℝ (E k w) (Classical.propDecidable (E k w)) (Z k w) 0) := by
        unfold ssrwExp; congr 1; refine Finset.sum_congr rfl fun w _ => by dsimp only; split_ifs <;> rfl
      have hdec2 : ssrwExp N (fun w => @ite ℝ (E k w) (Classical.propDecidable (E k w)) (Z N w) 0) =
          ssrwExp N (fun w => if E k w then Z N w else 0) := by
        unfold ssrwExp; congr 1; refine Finset.sum_congr rfl fun w _ => by dsimp only; split_ifs <;> rfl
      exact le_trans h1 (le_trans (le_of_eq hdec1) (le_trans hsub (le_of_eq hdec2)))
    have hsum_lhs : ∑ k ∈ Finset.Icc 0 N, lam * ssrwProb N (E k) =
        lam * ssrwProb N (fun w => lam ≤ wordRunningMax N Z w) := by
      rw [← Finset.mul_sum]
      congr 1
      unfold ssrwProb
      rw [← Finset.sum_div]
      congr 1
      have hdec1 : ∀ k ∈ Finset.Icc 0 N,
          (@Finset.filter (Fin N → Bool) (E k) (fun a => Classical.propDecidable (E k a)) Finset.univ).card =
            (Finset.univ.filter (E k)).card := fun k _ => by congr 1; ext w; simp
      have hdec2 : (@Finset.filter (Fin N → Bool) (fun w => lam ≤ wordRunningMax N Z w)
          (fun a => Classical.propDecidable _) Finset.univ).card =
          (Finset.univ.filter (fun w : Fin N → Bool => lam ≤ wordRunningMax N Z w)).card := by
        congr 1
      rw [Finset.sum_congr rfl fun k hk => by rw [hdec1 k hk], hdec2, ← Nat.cast_sum,
        ← Finset.card_biUnion hdisj, hunion]
    have hsum_rhs : ∑ k ∈ Finset.Icc 0 N, ssrwExp N (fun w => if E k w then Z N w else 0) =
        ssrwExp N (fun w => if lam ≤ wordRunningMax N Z w then Z N w else 0) := by
      unfold ssrwExp
      rw [← Finset.sum_div]
      congr 1
      have hfilt : ∀ k ∈ Finset.Icc 0 N,
          (∑ w : Fin N → Bool, if E k w then Z N w else 0) = ∑ w ∈ Finset.univ.filter (E k), Z N w :=
        fun k _ => by rw [← Finset.sum_filter]
      rw [Finset.sum_congr rfl hfilt, ← Finset.sum_biUnion hdisj, hunion, Finset.sum_filter]
    rw [← hsum_lhs, ← hsum_rhs]
    exact Finset.sum_le_sum hstep_k
  refine ⟨hpart1, ?_⟩
  unfold ssrwExp
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun w _ => ?_) (by positivity)
  split_ifs
  · exact le_rfl
  · exact hZ.1 N le_rfl w

/-- **Theorem 4.2 (`doob_L2_maximal_fin`) — Exact Discrete Doob Maximal `L^2` Inequality on `Fin (2 ^ N)`**:
for EVERY `N : ℕ`,
`𝔼[(max_{0 ≤ j ≤ N} |compOddCount j r - j / 2|) ^ 2] ≤ 4 * 𝔼[(compOddCount N r - N / 2) ^ 2] = N`. -/
theorem doob_L2_maximal_fin (N : ℕ) :
    resExp N (fun r => (compMaxDev N r.1) ^ 2) ≤
      4 * resExp N (fun r => ((compOddCount N r.1 : ℝ) - (N : ℝ) / 2) ^ 2) ∧
    4 * resExp N (fun r => ((compOddCount N r.1 : ℝ) - (N : ℝ) / 2) ^ 2) = (N : ℝ) := by
  -- First prove exact second moment `4 * 𝔼[(o_N - N / 2)^2] = N` via `wald_second_identity_fin` at `τ ≡ N`:
  have hconst_adapt : IsAdaptedStoppingTime N (fun _ : Fin (2 ^ N) => N) :=
    ⟨fun _ => le_rfl, fun _ _ _ _ _ => Iff.rfl⟩
  have hvar : 4 * resExp N (fun r => ((compOddCount N r.1 : ℝ) - (N : ℝ) / 2) ^ 2) = (N : ℝ) := by
    have hw2 := wald_second_identity_fin hconst_adapt
    have hconst_exp : resExp N (fun _ : Fin (2 ^ N) => (N : ℝ)) = (N : ℝ) := by
      unfold resExp
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      have hne : (2 : ℝ) ^ N ≠ 0 := by positivity
      field_simp [hne]
    rw [hconst_exp] at hw2
    have hrew : resExp N (fun r => ((compOddCount N r.1 : ℝ) - (N : ℝ) / 2) ^ 2) =
        resExp N (fun r => ((compOddCount N r.1 : ℝ) - (1 / 2 : ℝ) * (N : ℝ)) ^ 2) := by
      unfold resExp; congr 1; refine Finset.sum_congr rfl fun r _ => by ring
    rw [hrew, hw2]; ring
  -- Now prove the Doob `L^2` maximal inequality on `Fin N → Bool` for `Z_j(w) = |ssrwPos j w|`:
  let Z : ℕ → (Fin N → Bool) → ℝ := fun j w => |(ssrwPos j w : ℝ)|
  have hZ_sub : IsWordSubmartingale N Z := by
    refine ⟨fun _ _ _ => abs_nonneg _, fun j hj w₁ w₂ hbits => ?_, fun j w => ?_⟩
    · dsimp only [Z]; rw [ssrwPos_depend_lt hj hbits]
    · dsimp only [Z]
      rw [ssrwPos_succ_setBit j false w, ssrwPos_succ_setBit j true w]
      simp only [ssrwStep, Bool.false_eq_true, ↓reduceIte]
      push_cast
      have htri := abs_add_le ((ssrwPos j.1 w : ℝ) + -1) ((ssrwPos j.1 w : ℝ) + 1)
      have hrew : ((ssrwPos j.1 w : ℝ) + -1) + ((ssrwPos j.1 w : ℝ) + 1) = 2 * (ssrwPos j.1 w : ℝ) := by ring
      rw [hrew, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri
      linarith only [htri]
  let S : (Fin N → Bool) → ℕ := fun w =>
    Finset.sup' (Finset.Icc 0 N) ⟨0, by simp⟩ (fun j => (ssrwPos j w).natAbs)
  have hS_eq : ∀ w : Fin N → Bool, (S w : ℝ) = wordRunningMax N Z w := by
    intro w
    dsimp only [S, wordRunningMax, Z]
    have hcast : ∀ j : ℕ, ((ssrwPos j w).natAbs : ℝ) = |(ssrwPos j w : ℝ)| := fun j => by
      rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp
    refine le_antisymm ?_ ?_
    · obtain ⟨j, hj, hjeq⟩ := Finset.exists_mem_eq_sup' (s := Finset.Icc 0 N) ⟨0, by simp⟩
        (fun j => (ssrwPos j w).natAbs)
      rw [hjeq, hcast j]
      exact Finset.le_sup' (fun j => |(ssrwPos j w : ℝ)|) hj
    · refine Finset.sup'_le _ _ fun j hj => ?_
      rw [← hcast j]
      exact_mod_cast Finset.le_sup' (fun j => (ssrwPos j w).natAbs) hj
  have hS_le_N : ∀ w : Fin N → Bool, S w ≤ N := by
    intro w
    dsimp only [S]
    refine Finset.sup'_le _ _ fun j hj => ?_
    have hjN := (Finset.mem_Icc.mp hj).2
    have hpos := ssrwPos_eq_two_mul_parityOddCount_sub hjN w
    have hole := parityOddCount_le hjN w
    omega
  have hsum_odd_sq : ∀ s : ℕ, s ≤ N →
      (s : ℝ) ^ 2 = ∑ k ∈ Finset.Icc 1 N, (2 * (k : ℝ) - 1) * (if k ≤ s then (1 : ℝ) else 0) := by
    intro s hs
    induction s with
    | zero =>
        simp only [Nat.cast_zero, sq, mul_zero]
        symm
        refine Finset.sum_eq_zero fun k hk => ?_
        have hk1 := (Finset.mem_Icc.mp hk).1
        have hnot : ¬ (k ≤ 0) := by omega
        simp [hnot]
    | succ s ih =>
        have hprev := ih (by omega)
        have hdiff : (∑ k ∈ Finset.Icc 1 N, (2 * (k : ℝ) - 1) * (if k ≤ s + 1 then (1 : ℝ) else 0)) -
            (∑ k ∈ Finset.Icc 1 N, (2 * (k : ℝ) - 1) * (if k ≤ s then (1 : ℝ) else 0)) =
            2 * ((s + 1 : ℕ) : ℝ) - 1 := by
          rw [← Finset.sum_sub_distrib, Finset.sum_eq_single (s + 1)]
          · simp
          · intro k _ hne
            split_ifs with h1 h2 <;> first | omega | ring
          · intro hnot; exact absurd (Finset.mem_Icc.mpr ⟨by omega, hs⟩) hnot
        push_cast at hdiff ⊢
        linarith only [hprev, hdiff]
  have hsum_ind : ∀ s : ℕ, s ≤ N →
      (s : ℝ) = ∑ k ∈ Finset.Icc 1 N, (if k ≤ s then (1 : ℝ) else 0) := by
    intro s hs
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hset : (Finset.Icc 1 N).filter (fun k => k ≤ s) = Finset.Icc 1 s := by
      ext k; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    rw [hset, Nat.card_Icc, Nat.add_sub_cancel]
  have hL2_word : ssrwExp N (fun w => (S w : ℝ) ^ 2) ≤ 2 * ssrwExp N (fun w => (S w : ℝ) * |(ssrwPos N w : ℝ)|) := by
    have h1 : ssrwExp N (fun w => (S w : ℝ) ^ 2) ≤
        2 * ∑ k ∈ Finset.Icc 1 N, (k : ℝ) * ssrwProb N (fun w => (k : ℝ) ≤ wordRunningMax N Z w) := by
      have hle_sum : ssrwExp N (fun w => (S w : ℝ) ^ 2) ≤
          ∑ k ∈ Finset.Icc 1 N, (2 * (k : ℝ)) * ssrwProb N (fun w => (k : ℝ) ≤ wordRunningMax N Z w) := by
        have hrew : (fun w : Fin N → Bool => (S w : ℝ) ^ 2) =
            fun w => ∑ k ∈ Finset.Icc 1 N, (2 * (k : ℝ) - 1) * (if k ≤ S w then (1 : ℝ) else 0) := by
          funext w; exact hsum_odd_sq (S w) (hS_le_N w)
        rw [hrew]
        unfold ssrwExp
        rw [Finset.sum_comm, Finset.sum_div]
        refine Finset.sum_le_sum fun k hk => ?_
        have hk1 := (Finset.mem_Icc.mp hk).1
        rw [← ssrwExp_indicator]
        unfold ssrwExp
        rw [mul_div_assoc', Finset.mul_sum]
        refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun w _ => ?_) (by positivity)
        have hiff : k ≤ S w ↔ (k : ℝ) ≤ wordRunningMax N Z w := by
          rw [← hS_eq w]; exact Nat.cast_le.symm
        by_cases hkw : k ≤ S w
        · have hkwR : (k : ℝ) ≤ wordRunningMax N Z w := hiff.mp hkw
          simp only [hkw, hkwR, ↓reduceIte, mul_one]; linarith
        · have hkwR : ¬ ((k : ℝ) ≤ wordRunningMax N Z w) := fun h => hkw (hiff.mpr h)
          simp [hkw, hkwR]
      rw [Finset.mul_sum]
      refine le_trans hle_sum (le_of_eq (Finset.sum_congr rfl fun k _ => by ring))
    have h2 : ∑ k ∈ Finset.Icc 1 N, (k : ℝ) * ssrwProb N (fun w => (k : ℝ) ≤ wordRunningMax N Z w) ≤
        ssrwExp N (fun w => (S w : ℝ) * |(ssrwPos N w : ℝ)|) := by
      have hdoob : ∀ k ∈ Finset.Icc 1 N,
          (k : ℝ) * ssrwProb N (fun w => (k : ℝ) ≤ wordRunningMax N Z w) ≤
          ssrwExp N (fun w => if k ≤ S w then |(ssrwPos N w : ℝ)| else 0) := by
        intro k hk
        have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hk).1
        have hd := (doob_submartingale_maximal_word hZ_sub hkpos).1
        refine le_trans hd (le_of_eq ?_)
        unfold ssrwExp; congr 1
        refine Finset.sum_congr rfl fun w _ => ?_
        have hiff : (k : ℝ) ≤ wordRunningMax N Z w ↔ k ≤ S w := by
          rw [← hS_eq w]; exact Nat.cast_le
        simp only [hiff, Z]
      refine le_trans (Finset.sum_le_sum hdoob) (le_of_eq ?_)
      unfold ssrwExp
      rw [← Finset.sum_div, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun w _ => ?_
      dsimp only
      rw [hsum_ind (S w) (hS_le_N w), Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs <;> ring
    linarith only [h1, h2]
  have hAMGM : 2 * ssrwExp N (fun w => (S w : ℝ) * |(ssrwPos N w : ℝ)|) ≤
      (1 / 2 : ℝ) * ssrwExp N (fun w => (S w : ℝ) ^ 2) + 2 * ssrwExp N (fun w => ((ssrwPos N w : ℝ)) ^ 2) := by
    unfold ssrwExp
    rw [mul_div_assoc', mul_div_assoc', mul_div_assoc', ← add_div,
      Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun w _ => ?_) (by positivity)
    have hsq : 0 ≤ ((S w : ℝ) - 2 * |(ssrwPos N w : ℝ)|) ^ 2 := sq_nonneg _
    have habs_sq : |(ssrwPos N w : ℝ)| ^ 2 = ((ssrwPos N w : ℝ)) ^ 2 := sq_abs _
    nlinarith only [hsq, habs_sq]
  have h4word : ssrwExp N (fun w => (S w : ℝ) ^ 2) ≤ 4 * ssrwExp N (fun w => ((ssrwPos N w : ℝ)) ^ 2) := by
    linarith only [hL2_word, hAMGM]
  -- Transport `S / 2 = compMaxDev` and `ssrwPos N / 2 = compOddCount N - N / 2` to `Fin (2 ^ N)`:
  have hmax_eq : ∀ r : Fin (2 ^ N), compMaxDev N r.1 = (S (compParityVec N r.1) : ℝ) / 2 := by
    intro r
    rw [hS_eq (compParityVec N r.1)]
    unfold compMaxDev wordRunningMax
    dsimp only [Z]
    have hpt : ∀ j ∈ Finset.Icc 0 N,
        |(compOddCount j r.1 : ℝ) - (j : ℝ) / 2| = |(ssrwPos j (compParityVec N r.1) : ℝ)| / 2 := by
      intro j hj
      have hjN := (Finset.mem_Icc.mp hj).2
      have hpos : (ssrwPos j (compParityVec N r.1) : ℝ) = 2 * (compOddCount j r.1 : ℝ) - (j : ℝ) := by
        have hZ := ssrwPos_eq_two_mul_parityOddCount_sub hjN (compParityVec N r.1)
        rw [parityOddCount_compParityVec hjN r.1] at hZ
        exact_mod_cast hZ
      rw [hpos, ← abs_of_pos (by norm_num : (0 : ℝ) < 2), ← abs_div]
      congr 1; ring
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun j hj => ?_
      rw [hpt j hj]
      exact div_le_div_of_nonneg_right (Finset.le_sup' (fun j => |(ssrwPos j (compParityVec N r.1) : ℝ)|) hj) (by norm_num)
    · rw [div_le_iff₀ (by norm_num)]
      refine Finset.sup'_le _ _ fun j hj => ?_
      have hle := Finset.le_sup' (fun j => |(compOddCount j r.1 : ℝ) - (j : ℝ) / 2|) hj
      rw [hpt j hj] at hle
      linarith only [hle]
  have hres_lhs : resExp N (fun r => (compMaxDev N r.1) ^ 2) =
      (1 / 4 : ℝ) * ssrwExp N (fun w => (S w : ℝ) ^ 2) := by
    rw [← resExp_compParityVec]
    unfold resExp
    rw [mul_div_assoc', Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    dsimp only; rw [hmax_eq r]; ring
  have hres_rhs : resExp N (fun r => ((compOddCount N r.1 : ℝ) - (N : ℝ) / 2) ^ 2) =
      (1 / 4 : ℝ) * ssrwExp N (fun w => ((ssrwPos N w : ℝ)) ^ 2) := by
    rw [← resExp_compParityVec]
    unfold resExp
    rw [mul_div_assoc', Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    dsimp only
    have hpos : (ssrwPos N (compParityVec N r.1) : ℝ) = 2 * (compOddCount N r.1 : ℝ) - (N : ℝ) := by
      have hZ := ssrwPos_eq_two_mul_parityOddCount_sub le_rfl (compParityVec N r.1)
      rw [parityOddCount_compParityVec le_rfl r.1] at hZ
      exact_mod_cast hZ
    rw [hpos]; ring
  refine ⟨?_, hvar⟩
  rw [hres_lhs, hres_rhs]
  linarith only [h4word]

/-- Elementary calculus inequality `1 ≤ (exp t + exp (-t)) / 2 ≤ exp (t ^ 2 / 2)` for all `t : ℝ`. -/
private theorem one_le_cosh_le_exp_sq_half (t : ℝ) :
    1 ≤ (Real.exp t + Real.exp (-t)) / 2 ∧ (Real.exp t + Real.exp (-t)) / 2 ≤ Real.exp (t ^ 2 / 2) := by
  have h1 : 1 ≤ (Real.exp t + Real.exp (-t)) / 2 := by
    have hsq : 0 ≤ (Real.exp (t / 2) - Real.exp (-(t / 2))) ^ 2 := sq_nonneg _
    have hmul : Real.exp (t / 2) * Real.exp (-(t / 2)) = 1 := by
      rw [← Real.exp_add]; simp
    have hsq1 : Real.exp (t / 2) ^ 2 = Real.exp t := by rw [sq, ← Real.exp_add]; congr 1; ring
    have hsq2 : Real.exp (-(t / 2)) ^ 2 = Real.exp (-t) := by rw [sq, ← Real.exp_add]; congr 1; ring
    nlinarith only [hsq, hmul, hsq1, hsq2]
  refine ⟨h1, ?_⟩
  clear h1
  wlog ht : 0 ≤ t generalizing t
  · have h := this (-t) (by linarith)
    simpa [neg_sq, add_comm] using h
  -- Prove `g(x) = x * cosh x - sinh x ≥ 0` on `[0, ∞)`, then `F(x) = exp(x^2/2) - cosh x` has `F' ≥ 0`!
  have hg : ∀ u : ℝ, 0 ≤ u → (Real.exp u - Real.exp (-u)) / 2 ≤ u * ((Real.exp u + Real.exp (-u)) / 2) := by
    intro u hu
    let g : ℝ → ℝ := fun x => x * ((Real.exp x + Real.exp (-x)) / 2) - (Real.exp x - Real.exp (-x)) / 2
    have hdg : ∀ x : ℝ, HasDerivAt g (x * ((Real.exp x - Real.exp (-x)) / 2)) x := by
      intro x
      have hexp_neg : HasDerivAt (fun y : ℝ => Real.exp (-y)) (-Real.exp (-x)) x := by
        simpa [mul_neg_one] using (hasDerivAt_neg x).exp
      have hc : HasDerivAt (fun y : ℝ => (Real.exp y + Real.exp (-y)) / 2) ((Real.exp x - Real.exp (-x)) / 2) x := by
        have h := ((Real.hasDerivAt_exp x).add hexp_neg).div_const 2
        have hrew : (Real.exp x + -Real.exp (-x)) / 2 = (Real.exp x - Real.exp (-x)) / 2 := by ring
        rwa [hrew] at h
      have hs : HasDerivAt (fun y : ℝ => (Real.exp y - Real.exp (-y)) / 2) ((Real.exp x + Real.exp (-x)) / 2) x := by
        have h := ((Real.hasDerivAt_exp x).sub hexp_neg).div_const 2
        have hrew : (Real.exp x - -Real.exp (-x)) / 2 = (Real.exp x + Real.exp (-x)) / 2 := by ring
        rwa [hrew] at h
      have hsub := ((hasDerivAt_id x).mul hc).sub hs
      have hfn : ((id * fun y => (Real.exp y + Real.exp (-y)) / 2) - fun y => (Real.exp y - Real.exp (-y)) / 2) = g := by
        funext y; rfl
      rw [hfn, id_eq] at hsub
      have hrew : 1 * ((Real.exp x + Real.exp (-x)) / 2) + x * ((Real.exp x - Real.exp (-x)) / 2) -
          (Real.exp x + Real.exp (-x)) / 2 = x * ((Real.exp x - Real.exp (-x)) / 2) := by ring
      rwa [hrew] at hsub
    have hmono : MonotoneOn g (Set.Icc 0 u) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
      · exact fun x _ => (hdg x).continuousAt.continuousWithinAt
      · exact fun x _ => (hdg x).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        rw [(hdg x).deriv]
        have hxpos : 0 ≤ x := hx.1.le
        have hsinh : 0 ≤ (Real.exp x - Real.exp (-x)) / 2 := by
          have : Real.exp (-x) ≤ Real.exp x := Real.exp_le_exp.mpr (by linarith)
          linarith only [this]
        exact mul_nonneg hxpos hsinh
    have h0 := hmono (Set.left_mem_Icc.mpr hu) (Set.right_mem_Icc.mpr hu) hu
    dsimp only [g] at h0; norm_num at h0; linarith only [h0]
  -- Now `H(x) := exp(-x^2 / 2) * cosh x` has `H'(x) = exp(-x^2 / 2) * (sinh x - x * cosh x) ≤ 0`!
  let H : ℝ → ℝ := fun x => Real.exp (-(x ^ 2 / 2)) * ((Real.exp x + Real.exp (-x)) / 2)
  have hdH : ∀ x : ℝ, HasDerivAt H (Real.exp (-(x ^ 2 / 2)) *
      ((Real.exp x - Real.exp (-x)) / 2 - x * ((Real.exp x + Real.exp (-x)) / 2))) x := by
    intro x
    have hexp_neg : HasDerivAt (fun y : ℝ => Real.exp (-y)) (-Real.exp (-x)) x := by
      simpa [mul_neg_one] using (hasDerivAt_neg x).exp
    have hc : HasDerivAt (fun y : ℝ => (Real.exp y + Real.exp (-y)) / 2) ((Real.exp x - Real.exp (-x)) / 2) x := by
      have h := ((Real.hasDerivAt_exp x).add hexp_neg).div_const 2
      have hrew : (Real.exp x + -Real.exp (-x)) / 2 = (Real.exp x - Real.exp (-x)) / 2 := by ring
      rwa [hrew] at h
    have hsq : HasDerivAt (fun y : ℝ => -(y ^ 2 / 2)) (-x) x := by
      have h := ((hasDerivAt_pow 2 x).div_const 2).neg
      have hrew : -(((2 : ℕ) : ℝ) * x ^ (2 - 1) / 2) = -x := by norm_num
      rwa [hrew] at h
    have he := hsq.exp
    have hmul := he.mul hc
    have hfn : ((fun y => Real.exp (-(y ^ 2 / 2))) * fun y => (Real.exp y + Real.exp (-y)) / 2) = H := by
      funext y; rfl
    rw [hfn] at hmul
    have hrew : Real.exp (-(x ^ 2 / 2)) * -x * ((Real.exp x + Real.exp (-x)) / 2) +
        Real.exp (-(x ^ 2 / 2)) * ((Real.exp x - Real.exp (-x)) / 2) =
        Real.exp (-(x ^ 2 / 2)) * ((Real.exp x - Real.exp (-x)) / 2 - x * ((Real.exp x + Real.exp (-x)) / 2)) := by ring
    rwa [hrew] at hmul
  have hanti : AntitoneOn H (Set.Icc 0 t) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 t)
    · exact fun x _ => (hdH x).continuousAt.continuousWithinAt
    · exact fun x _ => (hdH x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hdH x).deriv]
      have hgx := hg x hx.1.le
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith only [hgx])
  have hHt := hanti (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht) ht
  dsimp only [H] at hHt
  norm_num at hHt
  rw [Real.exp_neg] at hHt
  have hmul := mul_le_mul_of_nonneg_left hHt (Real.exp_pos (t ^ 2 / 2)).le
  rw [← mul_assoc, mul_inv_cancel₀ (Real.exp_pos _).ne', one_mul, mul_one] at hmul
  exact hmul

/-- Exact exponential MGF of `ssrwPos N w`: `𝔼[exp(t * ssrwPos N)] = cosh(t) ^ N`. -/
private theorem ssrwExp_exp_ssrwPos (N : ℕ) (t : ℝ) :
    ssrwExp N (fun w => Real.exp (t * (ssrwPos N w : ℝ))) = ((Real.exp t + Real.exp (-t)) / 2) ^ N := by
  induction N with
  | zero =>
      unfold ssrwExp
      simp only [ssrwPos_zero, Int.cast_zero, mul_zero, Real.exp_zero, pow_zero, div_one,
        Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, mul_one]
      norm_num
  | succ N ih =>
      rw [show N + 1 = N + 1 by rfl]
      have hsplit := ssrwExp_split_add N 1 (fun w => Real.exp (t * (ssrwPos (N + 1) w : ℝ)))
      rw [hsplit]
      have hinner : ∀ w₁ : Fin N → Bool,
          ssrwExp 1 (fun w₂ => Real.exp (t * (ssrwPos (N + 1) ((ssrwSplitEquiv N 1).symm (w₁, w₂)) : ℝ))) =
            Real.exp (t * (ssrwPos N w₁ : ℝ)) * ((Real.exp t + Real.exp (-t)) / 2) := by
        intro w₁
        have hstep : ∀ w₂ : Fin 1 → Bool,
            ssrwPos (N + 1) ((ssrwSplitEquiv N 1).symm (w₁, w₂)) =
              ssrwPos N w₁ + ssrwStep (w₂ ⟨0, by omega⟩) := by
          intro w₂
          rw [ssrwPos_succ (by omega)]
          have hpre : ssrwPos N ((ssrwSplitEquiv N 1).symm (w₁, w₂)) = ssrwPos N w₁ := by
            have hgen : ∀ k ≤ N, ssrwPos k ((ssrwSplitEquiv N 1).symm (w₁, w₂)) = ssrwPos k w₁ := by
              intro k hk
              induction k with
              | zero => simp [ssrwPos_zero]
              | succ k ihk =>
                  rw [ssrwPos_succ (by omega), ssrwPos_succ (by omega), ihk (by omega)]
                  rw [ssrwSplitEquiv_symm_left w₁ w₂ (k := k) (by omega) (by omega)]
            exact hgen N le_rfl
          have hlast : (ssrwSplitEquiv N 1).symm (w₁, w₂) ⟨N, by omega⟩ = w₂ ⟨0, by omega⟩ := by
            simpa using ssrwSplitEquiv_symm_right w₁ w₂ (k := N) (by omega) le_rfl
          rw [hpre, hlast]
        unfold ssrwExp
        have hsum1 : ∑ w₂ : Fin 1 → Bool, Real.exp (t * (ssrwPos (N + 1) ((ssrwSplitEquiv N 1).symm (w₁, w₂)) : ℝ)) =
            Real.exp (t * ((ssrwPos N w₁ : ℝ) + 1)) + Real.exp (t * ((ssrwPos N w₁ : ℝ) - 1)) := by
          let e1 : (Fin 1 → Bool) ≃ Bool := Equiv.funUnique (Fin 1) Bool
          rw [← Equiv.sum_comp e1.symm]
          simp only [Fintype.sum_bool, e1, Equiv.funUnique_symm_apply]
          rw [hstep (uniqueElim true), hstep (uniqueElim false)]
          have ht1 : uniqueElim (α := fun _ : Fin 1 => Bool) true ⟨0, by omega⟩ = true := by simp [uniqueElim]
          have hf1 : uniqueElim (α := fun _ : Fin 1 => Bool) false ⟨0, by omega⟩ = false := by simp [uniqueElim]
          rw [ht1, hf1]
          simp only [ssrwStep, ↓reduceIte, Bool.false_eq_true, Int.cast_add, Int.cast_one, Int.cast_neg]
          ring_nf
        rw [hsum1, pow_one,
          show t * ((ssrwPos N w₁ : ℝ) + 1) = t * (ssrwPos N w₁ : ℝ) + t by ring,
          show t * ((ssrwPos N w₁ : ℝ) - 1) = t * (ssrwPos N w₁ : ℝ) + (-t) by ring,
          Real.exp_add, Real.exp_add]
        ring
      have hfac : ssrwExp N (fun w₁ => ssrwExp 1 (fun w₂ => Real.exp (t * (ssrwPos (N + 1) ((ssrwSplitEquiv N 1).symm (w₁, w₂)) : ℝ)))) =
          ssrwExp N (fun w₁ => Real.exp (t * (ssrwPos N w₁ : ℝ))) * ((Real.exp t + Real.exp (-t)) / 2) := by
        rw [show (fun w₁ => ssrwExp 1 (fun w₂ => Real.exp (t * (ssrwPos (N + 1) ((ssrwSplitEquiv N 1).symm (w₁, w₂)) : ℝ)))) =
            (fun w₁ => Real.exp (t * (ssrwPos N w₁ : ℝ)) * ((Real.exp t + Real.exp (-t)) / 2)) from funext hinner]
        unfold ssrwExp
        rw [← Finset.sum_mul, mul_div_right_comm]
      rw [hfac, ih, pow_succ]

/-- **Theorem 4.3 (`azuma_hoeffding_maximal_fin`) — Exact Discrete Maximal Azuma–Hoeffding Inequality on `Fin (2 ^ N)`**:
for EVERY `N ≥ 1` and EVERY `λ > 0`,
`resProb N (fun r => λ ≤ compMaxDev N r.1) ≤ 2 * Real.exp (-2 * λ ^ 2 / N)`. -/
theorem azuma_hoeffding_maximal_fin {N : ℕ} (hN : 1 ≤ N) {lam : ℝ} (hlam : 0 < lam) :
    resProb N (fun r => lam ≤ compMaxDev N r.1) ≤ 2 * Real.exp (-2 * lam ^ 2 / (N : ℝ)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  set t : ℝ := 2 * lam / (N : ℝ)
  have ht_pos : 0 < t := by positivity
  -- One-sided maximal exponential bound for `ssrwPos j w ≥ 2 * lam`:
  have hone_sided : ssrwProb N (fun w => ∃ j ≤ N, 2 * lam ≤ (ssrwPos j w : ℝ)) ≤
      Real.exp (-2 * lam ^ 2 / (N : ℝ)) := by
    let Z : ℕ → (Fin N → Bool) → ℝ := fun j w => Real.exp (t * (ssrwPos j w : ℝ))
    have hZ_sub : IsWordSubmartingale N Z := by
      refine ⟨fun _ _ _ => (Real.exp_pos _).le, fun j hj w₁ w₂ hbits => ?_, fun j w => ?_⟩
      · dsimp only [Z]; rw [ssrwPos_depend_lt hj hbits]
      · dsimp only [Z]
        rw [ssrwPos_succ_setBit j false w, ssrwPos_succ_setBit j true w]
        simp only [ssrwStep, Bool.false_eq_true, ↓reduceIte]
        push_cast
        rw [show t * ((ssrwPos j.1 w : ℝ) + -1) = t * (ssrwPos j.1 w : ℝ) + (-t) by ring,
          show t * ((ssrwPos j.1 w : ℝ) + 1) = t * (ssrwPos j.1 w : ℝ) + t by ring,
          Real.exp_add, Real.exp_add]
        have hc := (one_le_cosh_le_exp_sq_half t).1
        have hepos := Real.exp_pos (t * (ssrwPos j.1 w : ℝ))
        nlinarith only [hc, hepos]
    have hdoob := doob_submartingale_maximal_word hZ_sub (Real.exp_pos (t * (2 * lam)))
    have hmono : ssrwProb N (fun w => ∃ j ≤ N, 2 * lam ≤ (ssrwPos j w : ℝ)) ≤
        ssrwProb N (fun w => Real.exp (t * (2 * lam)) ≤ wordRunningMax N Z w) := by
      refine ssrwProb_mono N fun w ⟨j, hj, hge⟩ => ?_
      unfold wordRunningMax
      refine le_trans ?_ (Finset.le_sup' (fun k => Z k w) (Finset.mem_Icc.mpr ⟨Nat.zero_le _, hj⟩))
      dsimp only [Z]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hge ht_pos.le)
    have hprob_le : ssrwProb N (fun w => Real.exp (t * (2 * lam)) ≤ wordRunningMax N Z w) ≤
        Real.exp (-(t * (2 * lam))) * ssrwExp N (Z N) := by
      have h1 := le_trans hdoob.1 hdoob.2
      rw [Real.exp_neg, inv_mul_eq_div, le_div_iff₀ (Real.exp_pos _), mul_comm]
      exact h1
    have hmgf : ssrwExp N (Z N) ≤ Real.exp ((N : ℝ) * (t ^ 2 / 2)) := by
      dsimp only [Z]
      rw [ssrwExp_exp_ssrwPos N t]
      calc ((Real.exp t + Real.exp (-t)) / 2) ^ N
          ≤ (Real.exp (t ^ 2 / 2)) ^ N := pow_le_pow_left₀ (by positivity) (one_le_cosh_le_exp_sq_half t).2 N
        _ = Real.exp ((N : ℝ) * (t ^ 2 / 2)) := (Real.exp_nat_mul _ N).symm
    have hopt : -(t * (2 * lam)) + (N : ℝ) * (t ^ 2 / 2) = -2 * lam ^ 2 / (N : ℝ) := by
      dsimp only [t]; field_simp [hNpos.ne']; ring
    calc ssrwProb N (fun w => ∃ j ≤ N, 2 * lam ≤ (ssrwPos j w : ℝ))
        ≤ Real.exp (-(t * (2 * lam))) * ssrwExp N (Z N) := le_trans hmono hprob_le
      _ ≤ Real.exp (-(t * (2 * lam))) * Real.exp ((N : ℝ) * (t ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le
      _ = Real.exp (-2 * lam ^ 2 / (N : ℝ)) := by rw [← Real.exp_add, hopt]
  -- Two-sided bound by negation symmetry `ssrwProb_neg` + union bound:
  have htwo_sided : ssrwProb N (fun w => ∃ j ≤ N, 2 * lam ≤ |(ssrwPos j w : ℝ)|) ≤
      2 * Real.exp (-2 * lam ^ 2 / (N : ℝ)) := by
    have hneg_prob : ssrwProb N (fun w => ∃ j ≤ N, 2 * lam ≤ -(ssrwPos j w : ℝ)) =
        ssrwProb N (fun w => ∃ j ≤ N, 2 * lam ≤ (ssrwPos j w : ℝ)) := by
      rw [← ssrwProb_neg N (fun w => ∃ j ≤ N, 2 * lam ≤ (ssrwPos j w : ℝ))]
      refine ssrwProb_congr N fun w => exists_congr fun j => and_congr_right fun _ => ?_
      rw [ssrwPos_neg]; simp
    have hsplit : ssrwProb N (fun w => ∃ j ≤ N, 2 * lam ≤ |(ssrwPos j w : ℝ)|) ≤
        ssrwProb N (fun w => (∃ j ≤ N, 2 * lam ≤ (ssrwPos j w : ℝ)) ∨ (∃ j ≤ N, 2 * lam ≤ -(ssrwPos j w : ℝ))) := by
      refine ssrwProb_mono N fun w ⟨j, hj, habs⟩ => ?_
      rcases le_abs.mp habs with h1 | h2
      · exact Or.inl ⟨j, hj, h1⟩
      · exact Or.inr ⟨j, hj, h2⟩
    have hunion := ssrwProb_union_le N (fun w => ∃ j ≤ N, 2 * lam ≤ (ssrwPos j w : ℝ))
      (fun w => ∃ j ≤ N, 2 * lam ≤ -(ssrwPos j w : ℝ))
    linarith only [hsplit, hunion, hneg_prob, hone_sided]
  -- Transport to `Fin (2 ^ N)`:
  have heq : resProb N (fun r => lam ≤ compMaxDev N r.1) =
      ssrwProb N (fun w => ∃ j ≤ N, 2 * lam ≤ |(ssrwPos j w : ℝ)|) := by
    rw [← resProb_compParityVec]
    unfold resProb
    refine congrArg (fun s : Finset (Fin (2 ^ N)) => (s.card : ℝ) / (2 : ℝ) ^ N) ?_
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    unfold compMaxDev
    constructor
    · intro hle
      obtain ⟨j, hj, hjeq⟩ := Finset.exists_mem_eq_sup' (s := Finset.Icc 0 N) ⟨0, by simp⟩
        (fun j => |(compOddCount j r.1 : ℝ) - (j : ℝ) / 2|)
      rw [hjeq] at hle
      have hjN := (Finset.mem_Icc.mp hj).2
      refine ⟨j, hjN, ?_⟩
      have hpos : (ssrwPos j (compParityVec N r.1) : ℝ) = 2 * (compOddCount j r.1 : ℝ) - (j : ℝ) := by
        have hZ := ssrwPos_eq_two_mul_parityOddCount_sub hjN (compParityVec N r.1)
        rw [parityOddCount_compParityVec hjN r.1] at hZ
        exact_mod_cast hZ
      rw [hpos, show 2 * (compOddCount j r.1 : ℝ) - (j : ℝ) = 2 * ((compOddCount j r.1 : ℝ) - (j : ℝ) / 2) by ring,
        abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith only [hle]
    · rintro ⟨j, hjN, hle⟩
      have hpos : (ssrwPos j (compParityVec N r.1) : ℝ) = 2 * (compOddCount j r.1 : ℝ) - (j : ℝ) := by
        have hZ := ssrwPos_eq_two_mul_parityOddCount_sub hjN (compParityVec N r.1)
        rw [parityOddCount_compParityVec hjN r.1] at hZ
        exact_mod_cast hZ
      rw [hpos, show 2 * (compOddCount j r.1 : ℝ) - (j : ℝ) = 2 * ((compOddCount j r.1 : ℝ) - (j : ℝ) / 2) by ring,
        abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hle
      exact le_trans (by linarith only [hle])
        (Finset.le_sup' (fun j => |(compOddCount j r.1 : ℝ) - (j : ℝ) / 2|) (Finset.mem_Icc.mpr ⟨Nat.zero_le _, hjN⟩))
  rw [heq]; exact htwo_sided

/-! ### Unconditional Empirical Wald's 1st & 2nd Identities on `[1, X]` -/

/-- Exact complete-block discrepancy bound for any periodic function mod `2 ^ M` averaged over `Icc 1 X`:
if `|f r| ≤ B` for all `r : Fin (2 ^ M)`, then `|(∑ n ∈ Icc 1 X, f (n % 2^M)) / X - resExp M f| ≤ 2 * B * 2^M / X`. -/
private theorem avgIcc_mod_pow_two_sub_resExp_le {M X : ℕ} (hX : 1 ≤ X) {f : Fin (2 ^ M) → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hf : ∀ r : Fin (2 ^ M), |f r| ≤ B) :
    |(∑ n ∈ Finset.Icc 1 X, f ⟨n % 2 ^ M, Nat.mod_lt n (Nat.two_pow_pos M)⟩) / (X : ℝ) - resExp M f| ≤
      2 * B * (2 : ℝ) ^ M / (X : ℝ) := by
  let P : ℕ := 2 ^ M
  have hP_pos : 0 < P := Nat.two_pow_pos M
  have hPR_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hP_pos
  have hXpos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX
  set q : ℕ := X / P
  set rem : ℕ := X % P
  have hXeq : q * P + rem = X := by dsimp only [q, rem]; rw [mul_comm]; exact Nat.div_add_mod X P
  have hrem_lt : rem < P := Nat.mod_lt X hP_pos
  -- Each complete block `Icc (b * P + 1) ((b + 1) * P)` sums to `∑ r : Fin P, f r`!
  have hblock : ∀ b : ℕ, (∑ n ∈ Finset.Icc (b * P + 1) ((b + 1) * P), f ⟨n % P, Nat.mod_lt n hP_pos⟩) =
      ∑ r : Fin P, f r := by
    intro b
    refine Finset.sum_bij (fun n _ => (⟨n % P, Nat.mod_lt n hP_pos⟩ : Fin P))
      (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
    · intro n₁ hn₁ n₂ hn₂ hEq
      have hmod : n₁ % P = n₂ % P := congrArg Fin.val hEq
      have h1 := Finset.mem_Icc.mp hn₁; have h2 := Finset.mem_Icc.mp hn₂
      by_cases hz : n₁ % P = 0
      · have hz2 : n₂ % P = 0 := by omega
        have hd1 : n₁ = (b + 1) * P := by
          obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero hz
          have ht1 : b < t := by nlinarith only [h1.1, ht]
          have ht2 : t ≤ b + 1 := by nlinarith only [h1.2, ht, hP_pos]
          have : t = b + 1 := by omega
          rw [ht, this]; ring
        have hd2 : n₂ = (b + 1) * P := by
          obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero hz2
          have ht1 : b < t := by nlinarith only [h2.1, ht]
          have ht2 : t ≤ b + 1 := by nlinarith only [h2.2, ht, hP_pos]
          have : t = b + 1 := by omega
          rw [ht, this]; ring
        omega
      · have hd1 : n₁ / P = b := by
          have hlt1 : n₁ < (b + 1) * P := by
            rcases lt_or_eq_of_le h1.2 with hlt | heq
            · exact hlt
            · exfalso; apply hz; rw [heq, Nat.mul_mod_left]
          have hge1 : b * P ≤ n₁ := by omega
          exact (Nat.div_eq_of_lt_le hge1 hlt1)
        have hd2 : n₂ / P = b := by
          have hlt2 : n₂ < (b + 1) * P := by
            rcases lt_or_eq_of_le h2.2 with hlt | heq
            · exact hlt
            · exfalso; apply hz; rw [hmod, heq, Nat.mul_mod_left]
          have hge2 : b * P ≤ n₂ := by omega
          exact (Nat.div_eq_of_lt_le hge2 hlt2)
        rw [← Nat.div_add_mod n₁ P, ← Nat.div_add_mod n₂ P, hd1, hd2, hmod]
    · intro r _
      by_cases hr0 : r.1 = 0
      · refine ⟨(b + 1) * P, Finset.mem_Icc.mpr ⟨by nlinarith only [hP_pos], le_rfl⟩, ?_⟩
        apply Fin.ext; dsimp only; rw [Nat.mul_mod_left, hr0]
      · refine ⟨b * P + r.1, Finset.mem_Icc.mpr ⟨by omega, by have := r.2; nlinarith only [this]⟩, ?_⟩
        apply Fin.ext; dsimp only; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt r.2]
  have hblocks_sum : ∀ m : ℕ, (∑ n ∈ Finset.Icc 1 (m * P), f ⟨n % P, Nat.mod_lt n hP_pos⟩) =
      (m : ℝ) * ∑ r : Fin P, f r := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
        have hsplit : Finset.Icc 1 ((m + 1) * P) =
            Finset.Icc 1 (m * P) ∪ Finset.Icc (m * P + 1) ((m + 1) * P) := by
          ext n; simp only [Finset.mem_Icc, Finset.mem_union]
          have h1 : m * P ≤ (m + 1) * P := Nat.mul_le_mul_right P (Nat.le_succ m)
          omega
        have hdisj : Disjoint (Finset.Icc 1 (m * P)) (Finset.Icc (m * P + 1) ((m + 1) * P)) := by
          rw [Finset.disjoint_left]; intro n h1 h2
          have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Icc.mp h2).1; omega
        rw [hsplit, Finset.sum_union hdisj, ih, hblock m]
        push_cast; ring
  have hsplit_X : Finset.Icc 1 X = Finset.Icc 1 (q * P) ∪ Finset.Icc (q * P + 1) X := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj_X : Disjoint (Finset.Icc 1 (q * P)) (Finset.Icc (q * P + 1) X) := by
    rw [Finset.disjoint_left]; intro n h1 h2
    have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Icc.mp h2).1; omega
  have hsum_X : (∑ n ∈ Finset.Icc 1 X, f ⟨n % P, Nat.mod_lt n hP_pos⟩) =
      (q : ℝ) * (∑ r : Fin P, f r) + ∑ n ∈ Finset.Icc (q * P + 1) X, f ⟨n % P, Nat.mod_lt n hP_pos⟩ := by
    rw [hsplit_X, Finset.sum_union hdisj_X, hblocks_sum q]
  have hres_eq : resExp M f = (∑ r : Fin P, f r) / (P : ℝ) := by
    unfold resExp; dsimp only [P]; rw [Nat.cast_pow, Nat.cast_ofNat]
  have hres_bd : |resExp M f| ≤ B := by
    rw [hres_eq, abs_div, abs_of_pos hPR_pos, div_le_iff₀ hPR_pos]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    calc ∑ r : Fin P, |f r| ≤ ∑ _r : Fin P, B := Finset.sum_le_sum fun r _ => hf r
      _ = B * (P : ℝ) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
  have hrem_bd : |∑ n ∈ Finset.Icc (q * P + 1) X, f ⟨n % P, Nat.mod_lt n hP_pos⟩| ≤ (rem : ℝ) * B := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    calc ∑ n ∈ Finset.Icc (q * P + 1) X, |f ⟨n % P, Nat.mod_lt n hP_pos⟩|
        ≤ ∑ _n ∈ Finset.Icc (q * P + 1) X, B := Finset.sum_le_sum fun n _ => hf _
      _ = (rem : ℝ) * B := by
          rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]
          have : X + 1 - (q * P + 1) = rem := by omega
          rw [this]
  have hXeqR : (X : ℝ) = (q : ℝ) * (P : ℝ) + (rem : ℝ) := by exact_mod_cast hXeq.symm
  have hdiff_eq : (∑ n ∈ Finset.Icc 1 X, f ⟨n % P, Nat.mod_lt n hP_pos⟩) / (X : ℝ) - resExp M f =
      ((∑ n ∈ Finset.Icc (q * P + 1) X, f ⟨n % P, Nat.mod_lt n hP_pos⟩) - (rem : ℝ) * resExp M f) / (X : ℝ) := by
    rw [hsum_X, hres_eq]
    have hsum_P : (∑ r : Fin P, f r) = (P : ℝ) * ((∑ r : Fin P, f r) / (P : ℝ)) := by
      field_simp [hPR_pos.ne']
    rw [div_sub' hXpos.ne']
    congr 1
    rw [hXeqR]
    linear_combination (q : ℝ) * hsum_P
  rw [hdiff_eq, abs_div, abs_of_pos hXpos]
  refine div_le_div_of_nonneg_right ?_ hXpos.le
  have htri := abs_sub (∑ n ∈ Finset.Icc (q * P + 1) X, f ⟨n % P, Nat.mod_lt n hP_pos⟩) ((rem : ℝ) * resExp M f)
  have hrem_le : (rem : ℝ) ≤ (2 : ℝ) ^ M := by
    have : (rem : ℝ) ≤ (P : ℝ) := by exact_mod_cast hrem_lt.le
    dsimp only [P] at this; exact_mod_cast this
  have hrem_abs : |(rem : ℝ) * resExp M f| = (rem : ℝ) * |resExp M f| := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg rem)]
  rw [hrem_abs] at htri
  have hmul_bd : (rem : ℝ) * |resExp M f| ≤ (rem : ℝ) * B := mul_le_mul_of_nonneg_left hres_bd (Nat.cast_nonneg rem)
  have h2rem : 2 * (rem : ℝ) * B ≤ 2 * B * (2 : ℝ) ^ M := by nlinarith only [hrem_le, hB]
  linarith only [htri, hrem_bd, hmul_bd, h2rem]

/-- **Theorem 4.4 (`compressed_wald_identities_Icc`) — Unconditional Empirical Wald's 1st & 2nd Identities
on `[1, X]`**:
for EVERY `M : ℕ`, EVERY adapted stopping time `τ : Fin (2 ^ M) → ℕ` (in particular `terrasTruncStop M`
and `ballotTruncStop d M`), and EVERY `X ≥ 1`, writing `τ_n := τ ⟨n % 2 ^ M, _⟩`:
1. `|(∑ n ∈ Icc 1 X, compOddCount τ_n n) / X - (1 / 2) * (∑ n ∈ Icc 1 X, τ_n) / X| ≤ M * 2 ^ M / X`,
2. `|(∑ n ∈ Icc 1 X, (compOddCount τ_n n - τ_n / 2) ^ 2) / X - (1 / 4) * (∑ n ∈ Icc 1 X, τ_n) / X| ≤ (M ^ 2 / 2) * 2 ^ M / X`. -/
theorem compressed_wald_identities_Icc {M : ℕ} {τ : Fin (2 ^ M) → ℕ} (hτ : IsAdaptedStoppingTime M τ)
    {X : ℕ} (hX : 1 ≤ X) :
    |(∑ n ∈ Finset.Icc 1 X, (compOddCount (τ ⟨n % 2 ^ M, Nat.mod_lt n (Nat.two_pow_pos M)⟩) n : ℝ)) / (X : ℝ) -
      (1 / 2 : ℝ) * (∑ n ∈ Finset.Icc 1 X, (τ ⟨n % 2 ^ M, Nat.mod_lt n (Nat.two_pow_pos M)⟩ : ℝ)) / (X : ℝ)| ≤
      (M : ℝ) * (2 : ℝ) ^ M / (X : ℝ) ∧
    |(∑ n ∈ Finset.Icc 1 X, ((compOddCount (τ ⟨n % 2 ^ M, Nat.mod_lt n (Nat.two_pow_pos M)⟩) n : ℝ) -
        (1 / 2 : ℝ) * (τ ⟨n % 2 ^ M, Nat.mod_lt n (Nat.two_pow_pos M)⟩ : ℝ)) ^ 2) / (X : ℝ) -
      (1 / 4 : ℝ) * (∑ n ∈ Finset.Icc 1 X, (τ ⟨n % 2 ^ M, Nat.mod_lt n (Nat.two_pow_pos M)⟩ : ℝ)) / (X : ℝ)| ≤
      ((M : ℝ) ^ 2 / 2) * (2 : ℝ) ^ M / (X : ℝ) := by
  have hodd_mod : ∀ (n : ℕ),
      compOddCount (τ ⟨n % 2 ^ M, Nat.mod_lt n (Nat.two_pow_pos M)⟩) n =
      compOddCount (τ ⟨n % 2 ^ M, Nat.mod_lt n (Nat.two_pow_pos M)⟩) (n % 2 ^ M) := by
    intro n
    have hle := hτ.1 ⟨n % 2 ^ M, Nat.mod_lt n (Nat.two_pow_pos M)⟩
    have hdvd : 2 ^ τ ⟨n % 2 ^ M, Nat.mod_lt n (Nat.two_pow_pos M)⟩ ∣ 2 ^ M := Nat.pow_dvd_pow 2 hle
    rw [← compOddCount_mod _ (n % 2 ^ M), Nat.mod_mod_of_dvd n hdvd, compOddCount_mod]
  -- Part 1: apply `avgIcc_mod_pow_two_sub_resExp_le` to `f₁ r := o_{τ r}(r) - (1 / 2) * τ r` (`|f₁ r| ≤ M / 2`):
  constructor
  · let f₁ : Fin (2 ^ M) → ℝ := fun r => (compOddCount (τ r) r.1 : ℝ) - (1 / 2 : ℝ) * (τ r : ℝ)
    have hf₁_exp : resExp M f₁ = 0 := by
      have hw1 := wald_first_identity_fin hτ
      unfold resExp at hw1 ⊢
      dsimp only [f₁]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sub_div, mul_div_assoc, hw1, sub_self]
    have hf₁_bd : ∀ r : Fin (2 ^ M), |f₁ r| ≤ (M : ℝ) / 2 := by
      intro r; dsimp only [f₁]
      have hτM : (τ r : ℝ) ≤ (M : ℝ) := by exact_mod_cast hτ.1 r
      have ho_le : (compOddCount (τ r) r.1 : ℝ) ≤ (τ r : ℝ) := by
        rw [← parityOddCount_compParityVec (hτ.1 r)]
        exact_mod_cast parityOddCount_le (hτ.1 r) (compParityVec M r.1)
      have ho_nn : (0 : ℝ) ≤ (compOddCount (τ r) r.1 : ℝ) := Nat.cast_nonneg _
      rw [abs_le]; constructor <;> linarith only [hτM, ho_le, ho_nn]
    have hbd := avgIcc_mod_pow_two_sub_resExp_le hX (B := (M : ℝ) / 2) (by positivity) hf₁_bd
    rw [hf₁_exp, sub_zero] at hbd
    have hlhs_eq : (∑ n ∈ Finset.Icc 1 X, f₁ ⟨n % 2 ^ M, Nat.mod_lt n (Nat.two_pow_pos M)⟩) / (X : ℝ) =
        (∑ n ∈ Finset.Icc 1 X, (compOddCount (τ ⟨n % 2 ^ M, Nat.mod_lt n (Nat.two_pow_pos M)⟩) n : ℝ)) / (X : ℝ) -
        (1 / 2 : ℝ) * (∑ n ∈ Finset.Icc 1 X, (τ ⟨n % 2 ^ M, Nat.mod_lt n (Nat.two_pow_pos M)⟩ : ℝ)) / (X : ℝ) := by
      dsimp only [f₁]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sub_div]
      congr 1; congr 1
      refine Finset.sum_congr rfl fun n _ => by rw [hodd_mod n]
    rw [← hlhs_eq]
    refine le_trans hbd (le_of_eq (by ring))
  -- Part 2: apply `avgIcc_mod_pow_two_sub_resExp_le` to `f₂ r := (o_{τ r} - τ r / 2)^2 - τ r / 4` (`|f₂ r| ≤ M^2 / 4`):
  · let f₂ : Fin (2 ^ M) → ℝ := fun r =>
      ((compOddCount (τ r) r.1 : ℝ) - (1 / 2 : ℝ) * (τ r : ℝ)) ^ 2 - (1 / 4 : ℝ) * (τ r : ℝ)
    have hf₂_exp : resExp M f₂ = 0 := by
      have hw2 := wald_second_identity_fin hτ
      unfold resExp at hw2 ⊢
      dsimp only [f₂]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sub_div, mul_div_assoc, hw2, sub_self]
    have hf₂_bd : ∀ r : Fin (2 ^ M), |f₂ r| ≤ (M : ℝ) ^ 2 / 4 := by
      intro r; dsimp only [f₂]
      have hτM : (τ r : ℝ) ≤ (M : ℝ) := by exact_mod_cast hτ.1 r
      have hτ_nn : (0 : ℝ) ≤ (τ r : ℝ) := Nat.cast_nonneg _
      have ho_le : (compOddCount (τ r) r.1 : ℝ) ≤ (τ r : ℝ) := by
        rw [← parityOddCount_compParityVec (hτ.1 r)]
        exact_mod_cast parityOddCount_le (hτ.1 r) (compParityVec M r.1)
      have ho_nn : (0 : ℝ) ≤ (compOddCount (τ r) r.1 : ℝ) := Nat.cast_nonneg _
      have hsq_le : ((compOddCount (τ r) r.1 : ℝ) - (1 / 2 : ℝ) * (τ r : ℝ)) ^ 2 ≤ (M : ℝ) ^ 2 / 4 := by
        have habs : |(compOddCount (τ r) r.1 : ℝ) - (1 / 2 : ℝ) * (τ r : ℝ)| ≤ (M : ℝ) / 2 := by
          rw [abs_le]; constructor <;> linarith only [hτM, ho_le, ho_nn]
        have h1 : ((compOddCount (τ r) r.1 : ℝ) - (1 / 2 : ℝ) * (τ r : ℝ)) ^ 2 ≤ ((M : ℝ) / 2) ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) habs 2
        linarith only [h1, show ((M : ℝ) / 2) ^ 2 = (M : ℝ) ^ 2 / 4 by ring]
      have hM_le_sq : (τ r : ℝ) ≤ (M : ℝ) ^ 2 := by
        have hnat : τ r ≤ M * M := by
          rcases Nat.eq_zero_or_pos M with rfl | hMpos
          · have := hτ.1 r; omega
          · exact le_trans (hτ.1 r) (Nat.le_mul_of_pos_right M hMpos)
        have hR : (τ r : ℝ) ≤ ((M * M : ℕ) : ℝ) := by exact_mod_cast hnat
        push_cast at hR; linarith only [hR, show (M : ℝ) * (M : ℝ) = (M : ℝ) ^ 2 by ring]
      rw [abs_le]; constructor
      · nlinarith only [sq_nonneg ((compOddCount (τ r) r.1 : ℝ) - (1 / 2 : ℝ) * (τ r : ℝ)), hM_le_sq]
      · linarith only [hsq_le, hτ_nn]
    have hbd := avgIcc_mod_pow_two_sub_resExp_le hX (B := (M : ℝ) ^ 2 / 4) (by positivity) hf₂_bd
    rw [hf₂_exp, sub_zero] at hbd
    have hlhs_eq : (∑ n ∈ Finset.Icc 1 X, f₂ ⟨n % 2 ^ M, Nat.mod_lt n (Nat.two_pow_pos M)⟩) / (X : ℝ) =
        (∑ n ∈ Finset.Icc 1 X, ((compOddCount (τ ⟨n % 2 ^ M, Nat.mod_lt n (Nat.two_pow_pos M)⟩) n : ℝ) -
          (1 / 2 : ℝ) * (τ ⟨n % 2 ^ M, Nat.mod_lt n (Nat.two_pow_pos M)⟩ : ℝ)) ^ 2) / (X : ℝ) -
        (1 / 4 : ℝ) * (∑ n ∈ Finset.Icc 1 X, (τ ⟨n % 2 ^ M, Nat.mod_lt n (Nat.two_pow_pos M)⟩ : ℝ)) / (X : ℝ) := by
      dsimp only [f₂]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sub_div]
      congr 1; congr 1
      refine Finset.sum_congr rfl fun n _ => by rw [hodd_mod n]
    rw [← hlhs_eq]
    refine le_trans hbd (le_of_eq (by ring))

/-! ### Unconditional `4.82×`-Past-Terras Collatz Maximal Azuma–Hoeffding & Doob `L^2` Bounds (`0 < c < 2 / log(4 / 3)`) -/

/-- Strict elementary Gaussian tail inequality: for EVERY `z > 0`,
`1 - gaussianCDF z < (1 / 2) * Real.exp (-(z ^ 2 / 2))` (hence `4 * (1 - gaussianCDF z) < 2 * exp(-z^2/2)`). -/
theorem one_sub_gaussianCDF_lt_half_exp {z : ℝ} (hz : 0 < z) :
    1 - gaussianCDF z < (1 / 2 : ℝ) * Real.exp (-(z ^ 2 / 2)) := by
  let h : ℝ → ℝ := fun x => (1 / 2 : ℝ) * Real.exp (-(x ^ 2 / 2)) - (1 - gaussianCDF x)
  have hdh : ∀ x : ℝ, HasDerivAt h ((1 / Real.sqrt (2 * Real.pi) - x / 2) * Real.exp (-(x ^ 2 / 2))) x := by
    intro x
    have hsq : HasDerivAt (fun y : ℝ => -(y ^ 2 / 2)) (-x) x := by
      have h1 := ((hasDerivAt_pow 2 x).div_const 2).neg
      have hrew : -(((2 : ℕ) : ℝ) * x ^ (2 - 1) / 2) = -x := by norm_num
      rwa [hrew] at h1
    have h1 := (hsq.exp).const_mul (1 / 2 : ℝ)
    have h2 : HasDerivAt (fun y : ℝ => 1 - gaussianCDF y) (-gaussianPDF x) x := by
      have hsub := (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_gaussianCDF x)
      have hfeq : ((fun _ : ℝ => (1 : ℝ)) - gaussianCDF) = (fun y : ℝ => 1 - gaussianCDF y) := rfl
      rw [hfeq, zero_sub] at hsub
      exact hsub
    have h3 := h1.sub h2
    have hfn : ((fun y => (1 / 2 : ℝ) * Real.exp (-(y ^ 2 / 2))) - fun y => 1 - gaussianCDF y) = h := by
      funext y; rfl
    rw [hfn] at h3
    unfold gaussianPDF at h3
    have hrew : (1 / 2 : ℝ) * (Real.exp (-(x ^ 2 / 2)) * -x) -
        -(1 / Real.sqrt (2 * Real.pi) * Real.exp (-(x ^ 2 / 2))) =
        (1 / Real.sqrt (2 * Real.pi) - x / 2) * Real.exp (-(x ^ 2 / 2)) := by ring
    rwa [hrew] at h3
  have h0 : h 0 = 0 := by dsimp only [h]; rw [gaussianCDF_zero]; norm_num
  set z₀ : ℝ := 2 / Real.sqrt (2 * Real.pi)
  have hz₀_pos : 0 < z₀ := div_pos (by norm_num) (Real.sqrt_pos.mpr (by positivity [Real.pi_pos]))
  have hstrict_up : StrictMonoOn h (Set.Icc 0 z₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 z₀)
    · exact fun x _ => (hdh x).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hdh x).deriv]
      have hpos_f : 0 < 1 / Real.sqrt (2 * Real.pi) - x / 2 := by
        have hlt : x < 2 / Real.sqrt (2 * Real.pi) := hx.2
        have hrew : 2 / Real.sqrt (2 * Real.pi) = 2 * (1 / Real.sqrt (2 * Real.pi)) := by ring
        linarith only [hlt, hrew]
      exact mul_pos hpos_f (Real.exp_pos _)
  have hstrict_dn : StrictAntiOn h (Set.Ici z₀) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici z₀)
    · exact fun x _ => (hdh x).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      rw [(hdh x).deriv]
      have hneg_f : 1 / Real.sqrt (2 * Real.pi) - x / 2 < 0 := by
        have hgt : 2 / Real.sqrt (2 * Real.pi) < x := hx
        have hrew : 2 / Real.sqrt (2 * Real.pi) = 2 * (1 / Real.sqrt (2 * Real.pi)) := by ring
        linarith only [hgt, hrew]
      exact mul_neg_of_neg_of_pos hneg_f (Real.exp_pos _)
  have hlim_zero : Filter.Tendsto h Filter.atTop (nhds 0) := by
    have hexp0 : Filter.Tendsto (fun x : ℝ => (1 / 2 : ℝ) * Real.exp (-(x ^ 2 / 2))) Filter.atTop (nhds 0) := by
      have hneg : Filter.Tendsto (fun x : ℝ => -(x ^ 2 / 2)) Filter.atTop Filter.atBot := by
        rw [Filter.tendsto_atTop_atBot]
        intro B
        refine ⟨max 1 (Real.sqrt (2 * max (-B) 0) + 1), fun x hx => ?_⟩
        have hx1 : Real.sqrt (2 * max (-B) 0) + 1 ≤ x := le_trans (le_max_right _ _) hx
        have hsq : 2 * max (-B) 0 ≤ x ^ 2 := by
          have h1 : Real.sqrt (2 * max (-B) 0) ≤ x := by linarith only [hx1]
          have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
          rwa [Real.sq_sqrt (by positivity)] at h2
        linarith only [hsq, le_max_left (-B) 0]
      rw [show (0 : ℝ) = (1 / 2 : ℝ) * 0 by norm_num]
      exact (Real.tendsto_exp_atBot.comp hneg).const_mul (1 / 2 : ℝ)
    have hcdf0 : Filter.Tendsto (fun x : ℝ => 1 - gaussianCDF x) Filter.atTop (nhds 0) := by
      rw [show (0 : ℝ) = (1 : ℝ) - 1 by norm_num]
      exact (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_gaussianCDF_atTop
    rw [show (0 : ℝ) = (0 : ℝ) - 0 by norm_num]
    exact hexp0.sub hcdf0
  suffices hpos : 0 < h z by dsimp only [h] at hpos; linarith only [hpos]
  by_cases hle : z ≤ z₀
  · rw [← h0]
    exact hstrict_up (Set.left_mem_Icc.mpr hz₀_pos.le) ⟨hz.le, hle⟩ hz
  · push Not at hle
    have hz_mem : z ∈ Set.Ici z₀ := hle.le
    have hz1_mem : z + 1 ∈ Set.Ici z₀ := show z₀ ≤ z + 1 by linarith only [hle]
    have hlt1 : h (z + 1) < h z := hstrict_dn hz_mem hz1_mem (by linarith)
    have hge0 : 0 ≤ h (z + 1) := by
      refine le_of_tendsto hlim_zero ?_
      rw [Filter.eventually_atTop]
      refine ⟨z + 1, fun y hy => ?_⟩
      rcases eq_or_lt_of_le hy with rfl | hlt
      · exact le_rfl
      · exact (hstrict_dn hz1_mem (show z₀ ≤ y by linarith only [hle, hlt]) hlt).le
    linarith only [hlt1, hge0]

/-- Deterministic lower bound on `compIter j n`: `(3 ^ compOddCount j n) * n ≤ 2 ^ j * compIter j n`. -/
private theorem compIter_ge_pow_three_div_two_pow : ∀ (j n : ℕ),
    (3 : ℝ) ^ (compOddCount j n) * (n : ℝ) ≤ (2 : ℝ) ^ j * (compIter j n : ℝ)
  | 0, n => by simp [compOddCount, compIter_zero]
  | j + 1, n => by
      rw [compOddCount, compIter_succ]
      have ih := compIter_ge_pow_three_div_two_pow j (compStep n)
      by_cases hev : n % 2 = 0
      · simp only [hev, ↓reduceIte, zero_add]
        have hstep : 2 * compStep n = n := by
          unfold compStep; simp only [hev, ↓reduceIte]; omega
        have hstepR : 2 * (compStep n : ℝ) = (n : ℝ) := by exact_mod_cast hstep
        rw [pow_succ', mul_assoc]
        have h2 := mul_le_mul_of_nonneg_left ih (by norm_num : (0 : ℝ) ≤ 2)
        have hrew2 : 2 * ((3 : ℝ) ^ compOddCount j (compStep n) * (compStep n : ℝ)) =
            (3 : ℝ) ^ compOddCount j (compStep n) * (2 * (compStep n : ℝ)) := by ring
        rw [hstepR] at hrew2
        linarith only [h2, hrew2]
      · simp only [hev, ↓reduceIte, pow_add, pow_one]
        have hstep : 3 * n ≤ 2 * compStep n := by
          unfold compStep; simp only [hev, ↓reduceIte]; omega
        have hstepR : 3 * (n : ℝ) ≤ 2 * (compStep n : ℝ) := by exact_mod_cast hstep
        have h2 := mul_le_mul_of_nonneg_left ih (by norm_num : (0 : ℝ) ≤ 2)
        have h3 : (3 : ℝ) ^ compOddCount j (compStep n) * (3 * (n : ℝ)) ≤
            (3 : ℝ) ^ compOddCount j (compStep n) * (2 * (compStep n : ℝ)) :=
          mul_le_mul_of_nonneg_left hstepR (by positivity)
        have ha : 2 * ((3 : ℝ) ^ compOddCount j (compStep n) * (compStep n : ℝ)) =
            (3 : ℝ) ^ compOddCount j (compStep n) * (2 * (compStep n : ℝ)) := by ring
        have hb : 3 * (3 : ℝ) ^ compOddCount j (compStep n) * (n : ℝ) =
            (3 : ℝ) ^ compOddCount j (compStep n) * (3 * (n : ℝ)) := by ring
        have hc : (2 : ℝ) ^ j * 2 * (compIter j (compStep n) : ℝ) =
            2 * ((2 : ℝ) ^ j * (compIter j (compStep n) : ℝ)) := by ring
        linarith only [h2, h3, ha, hb, hc]

/-- Deterministic upper bound on `compIter j n` when `compIter i n ≥ M ≥ 1` for all `i < j`. -/
private theorem compIter_le_pow_three_mul_exp : ∀ {j M n : ℕ}, 1 ≤ M → (∀ i < j, M ≤ compIter i n) →
    (2 : ℝ) ^ j * (compIter j n : ℝ) ≤
      (3 : ℝ) ^ (compOddCount j n) * (n : ℝ) * Real.exp ((j : ℝ) / (3 * (M : ℝ)))
  | 0, _, n, _, _ => by simp [compOddCount, compIter_zero]
  | j + 1, M, n, hM, hstay => by
      have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
      have hstay' : ∀ i < j, M ≤ compIter i (compStep n) := fun i hi => by
        have := hstay (i + 1) (by omega)
        rwa [compIter_succ] at this
      have ih := compIter_le_pow_three_mul_exp hM hstay'
      have hnM : M ≤ n := by simpa [compIter_zero] using hstay 0 (Nat.succ_pos j)
      have hnR : (M : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnM
      rw [compOddCount, compIter_succ, pow_succ', mul_assoc]
      have h2 := mul_le_mul_of_nonneg_left ih (by norm_num : (0 : ℝ) ≤ 2)
      have hexp_split : Real.exp (((j + 1 : ℕ) : ℝ) / (3 * (M : ℝ))) =
          Real.exp ((j : ℝ) / (3 * (M : ℝ))) * Real.exp (1 / (3 * (M : ℝ))) := by
        rw [← Real.exp_add]; congr 1; push_cast; ring
      rw [hexp_split]
      by_cases hev : n % 2 = 0
      · simp only [hev, ↓reduceIte, zero_add]
        have hstep : 2 * compStep n = n := by unfold compStep; simp only [hev, ↓reduceIte]; omega
        have hstepR : 2 * (compStep n : ℝ) = (n : ℝ) := by exact_mod_cast hstep
        have he1 : 1 ≤ Real.exp (1 / (3 * (M : ℝ))) := Real.one_le_exp (by positivity)
        have hrew : 2 * ((3 : ℝ) ^ compOddCount j (compStep n) * (compStep n : ℝ) *
              Real.exp ((j : ℝ) / (3 * (M : ℝ)))) =
            (3 : ℝ) ^ compOddCount j (compStep n) * (n : ℝ) * Real.exp ((j : ℝ) / (3 * (M : ℝ))) := by
          rw [← hstepR]; ring
        rw [hrew] at h2
        have hge : (3 : ℝ) ^ compOddCount j (compStep n) * (n : ℝ) * Real.exp ((j : ℝ) / (3 * (M : ℝ))) ≤
            (3 : ℝ) ^ compOddCount j (compStep n) * (n : ℝ) *
              (Real.exp ((j : ℝ) / (3 * (M : ℝ))) * Real.exp (1 / (3 * (M : ℝ)))) := by
          rw [← mul_assoc]; exact le_mul_of_one_le_right (by positivity) he1
        exact le_trans h2 hge
      · simp only [hev, ↓reduceIte, pow_add, pow_one]
        have hstep : 2 * compStep n = 3 * n + 1 := by unfold compStep; simp only [hev, ↓reduceIte]; omega
        have hstepR : 2 * (compStep n : ℝ) = 3 * (n : ℝ) + 1 := by exact_mod_cast hstep
        have hstep_exp : 3 * (n : ℝ) + 1 ≤ 3 * (n : ℝ) * Real.exp (1 / (3 * (M : ℝ))) := by
          have h1 : 1 + 1 / (3 * (M : ℝ)) ≤ Real.exp (1 / (3 * (M : ℝ))) := by
            linarith only [Real.add_one_le_exp (1 / (3 * (M : ℝ)))]
          have h2' : 3 * (n : ℝ) + 1 ≤ 3 * (n : ℝ) * (1 + 1 / (3 * (M : ℝ))) := by
            have hdiv : 1 ≤ (n : ℝ) / (M : ℝ) := (one_le_div hMpos).mpr hnR
            have hrew : 3 * (n : ℝ) * (1 + 1 / (3 * (M : ℝ))) = 3 * (n : ℝ) + (n : ℝ) / (M : ℝ) := by
              field_simp [hMpos.ne']
            linarith only [hdiv, hrew]
          exact le_trans h2' (mul_le_mul_of_nonneg_left h1 (by positivity))
        have hrew : 2 * ((3 : ℝ) ^ compOddCount j (compStep n) * (compStep n : ℝ) *
              Real.exp ((j : ℝ) / (3 * (M : ℝ)))) =
            (3 : ℝ) ^ compOddCount j (compStep n) * (3 * (n : ℝ) + 1) * Real.exp ((j : ℝ) / (3 * (M : ℝ))) := by
          rw [← hstepR]; ring
        rw [hrew] at h2
        refine le_trans h2 ?_
        have hmul := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hstep_exp (Real.exp_pos ((j : ℝ) / (3 * (M : ℝ)))).le)
          (by positivity : (0 : ℝ) ≤ (3 : ℝ) ^ compOddCount j (compStep n))
        linarith only [hmul,
          show (3 : ℝ) ^ compOddCount j (compStep n) * (3 * (n : ℝ) + 1) * Real.exp ((j : ℝ) / (3 * (M : ℝ))) =
            (3 : ℝ) ^ compOddCount j (compStep n) * ((3 * (n : ℝ) + 1) * Real.exp ((j : ℝ) / (3 * (M : ℝ)))) by ring,
          show (3 : ℝ) ^ compOddCount j (compStep n) * (3 * (n : ℝ) * Real.exp (1 / (3 * (M : ℝ))) *
              Real.exp ((j : ℝ) / (3 * (M : ℝ)))) =
            3 * (3 : ℝ) ^ compOddCount j (compStep n) * (n : ℝ) *
              (Real.exp ((j : ℝ) / (3 * (M : ℝ))) * Real.exp (1 / (3 * (M : ℝ)))) by ring]

/-- Pointwise log-orbit vs odd-count deviation bound when `compIter i n ≥ M ≥ 1` for all `i < j`. -/
private theorem compLog_sub_compOddCount_le {j M n : ℕ} (hM : 1 ≤ M) (hn : 1 ≤ n)
    (hstay : ∀ i < j, M ≤ compIter i n) :
    |(Real.log (compIter j n : ℝ) - Real.log (n : ℝ) + (j : ℝ) * (Real.log (4 / 3 : ℝ) / 2)) -
      Real.log 3 * ((compOddCount j n : ℝ) - (j : ℝ) / 2)| ≤ (j : ℝ) / (3 * (M : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlo := compIter_ge_pow_three_div_two_pow j n
  have hhi := compIter_le_pow_three_mul_exp hM hstay
  have hc_pos : (0 : ℝ) < (compIter j n : ℝ) := by
    have h1 : (0 : ℝ) < (3 : ℝ) ^ compOddCount j n * (n : ℝ) := by positivity
    have h2 : (0 : ℝ) < (2 : ℝ) ^ j * (compIter j n : ℝ) := lt_of_lt_of_le h1 hlo
    exact pos_of_mul_pos_right h2 (by positivity)
  have hlog43 : Real.log (4 / 3 : ℝ) = 2 * Real.log 2 - Real.log 3 := by
    rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
  have hlog_lo := Real.log_le_log (by positivity) hlo
  rw [Real.log_mul (by positivity) hn_pos.ne', Real.log_mul (by positivity) hc_pos.ne',
    Real.log_pow, Real.log_pow] at hlog_lo
  have hlog_hi := Real.log_le_log (by positivity) hhi
  rw [Real.log_mul (by positivity) hc_pos.ne', Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_mul (by positivity) hn_pos.ne', Real.log_pow, Real.log_pow, Real.log_exp] at hlog_hi
  have hdiff_eq : (Real.log (compIter j n : ℝ) - Real.log (n : ℝ) + (j : ℝ) * (Real.log (4 / 3 : ℝ) / 2)) -
      Real.log 3 * ((compOddCount j n : ℝ) - (j : ℝ) / 2) =
      ((j : ℝ) * Real.log 2 + Real.log (compIter j n : ℝ)) -
        ((compOddCount j n : ℝ) * Real.log 3 + Real.log (n : ℝ)) := by
    rw [hlog43]; ring
  rw [hdiff_eq, abs_le]; constructor <;> linarith only [hlog_lo, hlog_hi, show (0 : ℝ) ≤ (j : ℝ) / (3 * (M : ℝ)) by positivity]

/-- Helper: `probIcc X (P ∨ Q) ≤ probIcc X P + probIcc X Q`. -/
private theorem probIcc_union_le_fc (X : ℕ) (P Q : ℕ → Prop) :
    probIcc X (fun n => P n ∨ Q n) ≤ probIcc X P + probIcc X Q := by
  unfold probIcc
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg X)
  rw [show @Finset.filter ℕ (fun n => P n ∨ Q n) (fun a => Classical.propDecidable (P a ∨ Q a)) (Finset.Icc 1 X) =
      (Finset.Icc 1 X).filter (fun n => P n ∨ Q n) by ext n; simp]
  rw [← Nat.cast_add]
  refine Nat.cast_le.mpr (le_trans (Finset.card_le_card fun n hn => ?_) (Finset.card_union_le _ _))
  rcases Finset.mem_filter.mp hn with ⟨hnIcc, hP | hQ⟩
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hnIcc, hP⟩)
  · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hnIcc, hQ⟩)

/-- Helper: `probIcc X (¬ P) = 1 - probIcc X P` for `X ≥ 1`. -/
private theorem probIcc_not_eq_fc {X : ℕ} (hX : 1 ≤ X) (P : ℕ → Prop) :
    probIcc X (fun n => ¬ P n) = 1 - probIcc X P := by
  unfold probIcc
  have hadd := Finset.card_filter_add_card_filter_not (s := Finset.Icc 1 X) (p := P)
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hadd
  rw [show @Finset.filter ℕ (fun n => ¬ P n) (fun a => Classical.propDecidable (¬ P a)) (Finset.Icc 1 X) =
      (Finset.Icc 1 X).filter (fun n => ¬ P n) by ext n; simp]
  have hR : (((Finset.Icc 1 X).filter P).card : ℝ) +
      (((Finset.Icc 1 X).filter (fun n => ¬ P n)).card : ℝ) = (X : ℝ) := by exact_mod_cast hadd
  have hXne : (X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hXne]; linarith only [hR]

/-- High-probability uniform coupling between `compLogProcess X (j / log X) n` and
`2 * (compOddCount j n - j / 2) / √(log X)` across the ENTIRE `4.82×`-past-Terras horizon `0 < c < 2 / log(4 / 3)`. -/
private theorem compOddCount_log_coupling_tendsto_zero {c : ℝ} (hc0 : 0 < c)
    (hc1 : c < 2 / Real.log (4 / 3 : ℝ)) {δ : ℝ} (hδ : 0 < δ) :
    Filter.Tendsto (fun X : ℕ =>
      probIcc X (fun n => ∃ j ≤ ⌊c * Real.log (X : ℝ)⌋₊,
        δ ≤ |compLogProcess X ((j : ℝ) / Real.log (X : ℝ)) n -
          2 * ((compOddCount j n : ℝ) - (j : ℝ) / 2) / Real.sqrt (Real.log (X : ℝ))|))
      Filter.atTop (nhds 0) := by
  have hlog43_pos : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  set η : ℝ := (1 - c * (Real.log (4 / 3 : ℝ) / 2)) / 4
  have hη_pos : 0 < η := by
    dsimp only [η]
    have hlt := (lt_div_iff₀ hlog43_pos).mp hc1
    linarith only [hlt]
  rw [Metric.tendsto_atTop]
  intro γ hγ
  -- Choose `z_min > 0` so `2 * (1 - gaussianCDF z_min) < γ / 4`:
  have hcdf_lim := tendsto_gaussianCDF_atTop
  have h2sub : Filter.Tendsto (fun z : ℝ => 2 * (1 - gaussianCDF z)) Filter.atTop (nhds 0) := by
    rw [show (0 : ℝ) = 2 * ((1 : ℝ) - 1) by norm_num]
    exact ((tendsto_const_nhds (x := (1 : ℝ))).sub hcdf_lim).const_mul 2
  obtain ⟨z_min, hz_min⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp h2sub).2 (γ / 4) (by positivity))
  set z : ℝ := max z_min 1
  have hz_pos : 0 < z := lt_of_lt_of_le one_pos (le_max_right _ _)
  have htail_z : 2 * (1 - gaussianCDF z) < γ / 4 := hz_min z (le_max_left _ _)
  -- From `compressed_running_min_clt` at `z`:
  have hmin_lim := compressed_running_min_clt hc0 hc1 hz_pos.le
  obtain ⟨X₁, hX₁⟩ := Metric.tendsto_atTop.mp hmin_lim (γ / 4) (by positivity)
  -- Choose `L_req` large enough so `exp(-η L) < γ / 4`, `z * √c * (log 3 / 2) * √L ≤ η L`, and `c L / (3 * exp(η L)) ≤ δ * (log 3 / 2) * √L`!
  set L_req : ℝ := max (max 16 (Real.log (4 / γ + 2) / η + 4))
    (max ((z * Real.sqrt c * (Real.log 3 / 2) / η) ^ 2 + 4)
         ((2 * c / (3 * δ * (Real.log 3 / 2) * η) + 4) / η + 4))
  refine ⟨max (max X₁ 16) (⌈Real.exp L_req⌉₊ + 4), fun X hX => ?_⟩
  have hX16 : 16 ≤ X := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hX)
  have hX1 : 1 ≤ X := by omega
  have hXpos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
  have hlogX_ge : L_req ≤ Real.log (X : ℝ) := by
    have h1 : Real.exp L_req ≤ (X : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast (show ⌈Real.exp L_req⌉₊ ≤ X by
        have := le_trans (le_max_right _ _) hX; omega))
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at h2
  have hlogX_ge16 : 16 ≤ Real.log (X : ℝ) :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hlogX_ge
  have hlogX_pos : 0 < Real.log (X : ℝ) := by linarith only [hlogX_ge16]
  have hrtL_pos : 0 < Real.sqrt (Real.log (X : ℝ)) := Real.sqrt_pos.mpr hlogX_pos
  set M_floor : ℕ := ⌊Real.exp (η * Real.log (X : ℝ))⌋₊
  have hexp_ge2 : 2 ≤ Real.exp (η * Real.log (X : ℝ)) := by
    have h1 : Real.log (4 / γ + 2) / η ≤ Real.log (X : ℝ) := by
      have := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hlogX_ge
      linarith only [this]
    have h2 : Real.log (4 / γ + 2) ≤ η * Real.log (X : ℝ) := by
      have := (div_le_iff₀ hη_pos).mp h1; linarith only [this]
    have h3 : 4 / γ + 2 ≤ Real.exp (η * Real.log (X : ℝ)) := by
      calc 4 / γ + 2 = Real.exp (Real.log (4 / γ + 2)) := (Real.exp_log (by positivity)).symm
        _ ≤ Real.exp (η * Real.log (X : ℝ)) := Real.exp_le_exp.mpr h2
    linarith only [h3, div_pos (by norm_num : (0 : ℝ) < 4) hγ]
  have hMfloor_ge1 : 1 ≤ M_floor := Nat.le_floor (by rw [Nat.cast_one]; linarith only [hexp_ge2])
  have hMfloor_ge_half : Real.exp (η * Real.log (X : ℝ)) / 2 ≤ (M_floor : ℝ) := by
    have hlt := Nat.lt_floor_add_one (Real.exp (η * Real.log (X : ℝ)))
    linarith only [hlt, hexp_ge2]
  -- Bad event is contained in `(n ≤ X / exp(η L)) ∨ (∃ i ≤ k, compLogProcess < -z √c)`:
  set k : ℕ := ⌊c * Real.log (X : ℝ)⌋₊
  let SmallN : ℕ → Prop := fun n => (n : ℝ) ≤ (X : ℝ) / Real.exp (η * Real.log (X : ℝ))
  let LowMin : ℕ → Prop := fun n => ¬ (∀ i ≤ k, -(z * Real.sqrt c) ≤ compLogProcess X ((i : ℝ) / Real.log (X : ℝ)) n)
  have hsub : probIcc X (fun n => ∃ j ≤ k,
        δ ≤ |compLogProcess X ((j : ℝ) / Real.log (X : ℝ)) n -
          2 * ((compOddCount j n : ℝ) - (j : ℝ) / 2) / Real.sqrt (Real.log (X : ℝ))|) ≤
      probIcc X SmallN + probIcc X LowMin := by
    refine le_trans (probIcc_mono X fun n hnIcc ⟨j, hjk, hdev⟩ => ?_) (probIcc_union_le_fc X SmallN LowMin)
    by_cases hsm : SmallN n
    · exact Or.inl hsm
    · right
      intro hall
      dsimp only [SmallN] at hsm; push Not at hsm
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hnIcc).1
      -- Show `M_floor ≤ compIter i n` for all `i < j`:
      have hstay : ∀ i < j, M_floor ≤ compIter i n := by
        intro i hij
        have hik : i ≤ k := le_trans (le_of_lt hij) hjk
        have hmin_i := hall i hik
        have hfl_i : ⌊((i : ℝ) / Real.log (X : ℝ)) * Real.log (X : ℝ)⌋₊ = i := by
          rw [div_mul_cancel₀ _ hlogX_pos.ne', Nat.floor_natCast]
        unfold compLogProcess at hmin_i
        rw [hfl_i] at hmin_i
        have hdenom_pos : 0 < (Real.log 3 / 2) * Real.sqrt (Real.log (X : ℝ)) := by positivity
        have hmul := (le_div_iff₀ hdenom_pos).mp hmin_i
        have hlogn_ge : (1 - η) * Real.log (X : ℝ) ≤ Real.log (n : ℝ) := by
          have h1 := Real.log_le_log (by positivity) hsm.le
          rw [Real.log_div hXpos.ne' (Real.exp_pos _).ne', Real.log_exp] at h1
          linarith only [h1]
        have hz_le : z * Real.sqrt c * ((Real.log 3 / 2) * Real.sqrt (Real.log (X : ℝ))) ≤ η * Real.log (X : ℝ) := by
          have h1 : (z * Real.sqrt c * (Real.log 3 / 2) / η) ^ 2 ≤ Real.log (X : ℝ) := by
            have := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hlogX_ge
            linarith only [this]
          have h2 : z * Real.sqrt c * (Real.log 3 / 2) / η ≤ Real.sqrt (Real.log (X : ℝ)) := by
            have := Real.sqrt_le_sqrt h1
            rwa [Real.sqrt_sq (by positivity)] at this
          have h3 := (div_le_iff₀ hη_pos).mp h2
          have h4 := mul_le_mul_of_nonneg_right h3 hrtL_pos.le
          have hsq := Real.mul_self_sqrt hlogX_pos.le
          have hrhs : Real.sqrt (Real.log (X : ℝ)) * η * Real.sqrt (Real.log (X : ℝ)) = η * Real.log (X : ℝ) := by
            rw [mul_comm (Real.sqrt _) η, mul_assoc, hsq]
          have hrew : z * Real.sqrt c * ((Real.log 3 / 2) * Real.sqrt (Real.log (X : ℝ))) =
              z * Real.sqrt c * (Real.log 3 / 2) * Real.sqrt (Real.log (X : ℝ)) := by ring
          linarith only [h4, hrhs, hrew]
        have hi_le : (i : ℝ) * (Real.log (4 / 3 : ℝ) / 2) ≤ c * (Real.log (4 / 3 : ℝ) / 2) * Real.log (X : ℝ) := by
          have h1 : (i : ℝ) ≤ c * Real.log (X : ℝ) := le_trans (by exact_mod_cast hik) (Nat.floor_le (by positivity))
          have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ Real.log (4 / 3 : ℝ) / 2)
          linarith only [h2, show c * Real.log (X : ℝ) * (Real.log (4 / 3 : ℝ) / 2) =
            c * (Real.log (4 / 3 : ℝ) / 2) * Real.log (X : ℝ) by ring]
        have hlogc_ge : η * Real.log (X : ℝ) ≤ Real.log (compIter i n : ℝ) := by
          have h4η : 1 - c * (Real.log (4 / 3 : ℝ) / 2) = 4 * η := by dsimp only [η]; ring
          have hlin : (1 - η - c * (Real.log (4 / 3 : ℝ) / 2) - η) * Real.log (X : ℝ) =
              2 * η * Real.log (X : ℝ) := by rw [show 1 - η - c * (Real.log (4 / 3 : ℝ) / 2) - η =
                (1 - c * (Real.log (4 / 3 : ℝ) / 2)) - 2 * η by ring, h4η]; ring
          linarith only [hmul, hlogn_ge, hz_le, hi_le, hlin, mul_pos hη_pos hlogX_pos]
        have hc_pos : (0 : ℝ) < (compIter i n : ℝ) := by
          have hlo := compIter_ge_pow_three_div_two_pow i n
          have h1 : (0 : ℝ) < (3 : ℝ) ^ compOddCount i n * (n : ℝ) := by
            have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1; positivity
          exact pos_of_mul_pos_right (lt_of_lt_of_le h1 hlo) (by positivity)
        have hcexp : Real.exp (η * Real.log (X : ℝ)) ≤ (compIter i n : ℝ) := by
          have := Real.exp_le_exp.mpr hlogc_ge
          rwa [Real.exp_log hc_pos] at this
        have : (M_floor : ℝ) ≤ (compIter i n : ℝ) := le_trans (Nat.floor_le (Real.exp_pos _).le) hcexp
        exact_mod_cast this
      have hdiff := compLog_sub_compOddCount_le hMfloor_ge1 hn1 hstay
      have hfl_j : ⌊((j : ℝ) / Real.log (X : ℝ)) * Real.log (X : ℝ)⌋₊ = j := by
        rw [div_mul_cancel₀ _ hlogX_pos.ne', Nat.floor_natCast]
      unfold compLogProcess at hdev
      rw [hfl_j] at hdev
      have hdenom_pos : 0 < (Real.log 3 / 2) * Real.sqrt (Real.log (X : ℝ)) := by positivity
      have hrewrite : (Real.log (compIter j n : ℝ) - Real.log (n : ℝ) + (j : ℝ) * (Real.log (4 / 3 : ℝ) / 2)) /
            ((Real.log 3 / 2) * Real.sqrt (Real.log (X : ℝ))) -
          2 * ((compOddCount j n : ℝ) - (j : ℝ) / 2) / Real.sqrt (Real.log (X : ℝ)) =
          ((Real.log (compIter j n : ℝ) - Real.log (n : ℝ) + (j : ℝ) * (Real.log (4 / 3 : ℝ) / 2)) -
            Real.log 3 * ((compOddCount j n : ℝ) - (j : ℝ) / 2)) /
            ((Real.log 3 / 2) * Real.sqrt (Real.log (X : ℝ))) := by
        field_simp [hlog3_pos.ne', hrtL_pos.ne']
      rw [hrewrite, abs_div, abs_of_pos hdenom_pos, le_div_iff₀ hdenom_pos] at hdev
      -- Contradiction: `j / (3 * M_floor) < δ * (log 3 / 2) * √(log X)`!
      have hj_le : (j : ℝ) ≤ c * Real.log (X : ℝ) :=
        le_trans (by exact_mod_cast hjk) (Nat.floor_le (by positivity))
      -- Direct bound using `exp(u) > u^2 / 4` and `√L ≥ 4`:
      have hexp_lb : (η * Real.log (X : ℝ)) ^ 2 / 4 < Real.exp (η * Real.log (X : ℝ)) := by
        have hu : 0 < η * Real.log (X : ℝ) := mul_pos hη_pos hlogX_pos
        have h1 : 1 + (η * Real.log (X : ℝ)) / 2 ≤ Real.exp ((η * Real.log (X : ℝ)) / 2) := by
          linarith only [Real.add_one_le_exp ((η * Real.log (X : ℝ)) / 2)]
        have h2 := pow_le_pow_left₀ (by positivity) h1 2
        have hsq : (Real.exp ((η * Real.log (X : ℝ)) / 2)) ^ 2 = Real.exp (η * Real.log (X : ℝ)) := by
          rw [sq, ← Real.exp_add]; congr 1; ring
        rw [hsq] at h2; nlinarith only [h2, hu]
      have hM_gt : (η * Real.log (X : ℝ)) ^ 2 / 8 < (M_floor : ℝ) := by
        linarith only [hexp_lb, hMfloor_ge_half]
      have hL_big : (2 * c / (3 * δ * (Real.log 3 / 2) * η) + 4) / η < Real.log (X : ℝ) := by
        have := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hlogX_ge
        linarith only [this]
      have hηL_big : 2 * c / (3 * δ * (Real.log 3 / 2) * η) < η * Real.log (X : ℝ) := by
        have := (div_lt_iff₀ hη_pos).mp hL_big; linarith only [this]
      have hrt_ge1 : 1 ≤ Real.sqrt (Real.log (X : ℝ)) := by
        have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ Real.log (X : ℝ) by linarith only [hlogX_ge16])
        rwa [Real.sqrt_one] at this
      -- Wait: `j / (3 M_floor) < 8 c / (3 η^2 L) < δ (log 3 / 2) ≤ δ (log 3 / 2) √L`? Check factor `8` vs `2`!
      -- Use `1 + (η L) / 1`? No, check `8 c / (3 η^2 L)` vs `2 c / (3 δ (log 3 / 2) η^2)`: we need factor `8` in `L_req`!
      -- Even better: `exp(u) ≥ 1 + u + u^2/2` via `Real.sum_le_exp_of_nonneg` gives `M_floor > u^2 / 4`, factor `4`!
      -- Let's use `exp(u) ≥ u^2 / 2`? No, `exp(u) = exp(u/3)^3 ≥ (1 + u/3)^3 > u^3 / 27`, OR just put `8` in `L_req`!
      have hlt_dev : (j : ℝ) / (3 * (M_floor : ℝ)) < δ * ((Real.log 3 / 2) * Real.sqrt (Real.log (X : ℝ))) := by
        have hM_pos : (0 : ℝ) < (M_floor : ℝ) := Nat.cast_pos.mpr hMfloor_ge1
        rw [div_lt_iff₀ (by positivity)]
        have h1 : (j : ℝ) ≤ c * Real.log (X : ℝ) := hj_le
        -- Note `√L ≥ 4` since `L ≥ 16`!! So `4 * δ * (log 3 / 2) ≤ δ * (log 3 / 2) * √L`!
        have hrt4 : 4 ≤ Real.sqrt (Real.log (X : ℝ)) := by
          have := Real.sqrt_le_sqrt hlogX_ge16
          rwa [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
        have h2 : 8 * c < 3 * δ * (Real.log 3 / 2) * η * (η * Real.log (X : ℝ)) * 4 := by
          have hmul := (div_lt_iff₀ (by positivity : 0 < 3 * δ * (Real.log 3 / 2) * η)).mp hηL_big
          linarith only [hmul]
        have h3 : 8 * c * Real.log (X : ℝ) < 3 * δ * (Real.log 3 / 2) * 4 * (η * Real.log (X : ℝ)) ^ 2 := by
          have := mul_lt_mul_of_pos_right h2 hlogX_pos
          linarith only [this,
            show 3 * δ * (Real.log 3 / 2) * η * (η * Real.log (X : ℝ)) * 4 * Real.log (X : ℝ) =
              3 * δ * (Real.log 3 / 2) * 4 * (η * Real.log (X : ℝ)) ^ 2 by ring]
        have h4 : c * Real.log (X : ℝ) < δ * ((Real.log 3 / 2) * 4) * (3 * (M_floor : ℝ)) := by
          have h3' : c * Real.log (X : ℝ) < δ * ((Real.log 3 / 2) * 4) * (3 * ((η * Real.log (X : ℝ)) ^ 2 / 8)) := by
            linarith only [h3]
          have hM3 : 3 * ((η * Real.log (X : ℝ)) ^ 2 / 8) < 3 * (M_floor : ℝ) := by linarith only [hM_gt]
          exact lt_trans h3' (mul_lt_mul_of_pos_left hM3 (by positivity))
        have h5 : δ * ((Real.log 3 / 2) * 4) * (3 * (M_floor : ℝ)) ≤
            δ * ((Real.log 3 / 2) * Real.sqrt (Real.log (X : ℝ))) * (3 * (M_floor : ℝ)) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hrt4 (by positivity)) hδ.le) (by positivity)
        linarith only [h1, h4, h5]
      linarith only [hdev, hdiff, hlt_dev]
  -- Bound `probIcc X SmallN < γ / 4` and `probIcc X LowMin < γ / 2`:
  have hP1 : probIcc X SmallN < γ / 4 := by
    unfold probIcc
    set U : ℕ := ⌊(X : ℝ) / Real.exp (η * Real.log (X : ℝ))⌋₊
    have hsub_u : (Finset.Icc 1 X).filter SmallN ⊆ Finset.Icc 1 U := fun n hn => by
      rcases Finset.mem_filter.mp hn with ⟨hnIcc, hle⟩
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hnIcc).1, Nat.le_floor hle⟩
    have hcard : ((Finset.Icc 1 X).filter SmallN).card ≤ U :=
      le_trans (Finset.card_le_card hsub_u) (by rw [Nat.card_Icc, Nat.add_sub_cancel])
    rw [show @Finset.filter ℕ SmallN (fun a => Classical.propDecidable (SmallN a)) (Finset.Icc 1 X) =
        (Finset.Icc 1 X).filter SmallN by ext n; simp]
    have h1 : (((Finset.Icc 1 X).filter SmallN).card : ℝ) ≤ (X : ℝ) / Real.exp (η * Real.log (X : ℝ)) :=
      le_trans (by exact_mod_cast hcard) (Nat.floor_le (by positivity))
    have h2 : 4 / γ < Real.exp (η * Real.log (X : ℝ)) := by
      have ha : Real.log (4 / γ + 2) / η ≤ Real.log (X : ℝ) := by
        have := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hlogX_ge; linarith only [this]
      have hb : Real.log (4 / γ + 2) ≤ η * Real.log (X : ℝ) := by
        have := (div_le_iff₀ hη_pos).mp ha; linarith only [this]
      have hc' : 4 / γ + 2 ≤ Real.exp (η * Real.log (X : ℝ)) := by
        calc 4 / γ + 2 = Real.exp (Real.log (4 / γ + 2)) := (Real.exp_log (by positivity)).symm
          _ ≤ Real.exp (η * Real.log (X : ℝ)) := Real.exp_le_exp.mpr hb
      linarith only [hc']
    calc (((Finset.Icc 1 X).filter SmallN).card : ℝ) / (X : ℝ)
        ≤ ((X : ℝ) / Real.exp (η * Real.log (X : ℝ))) / (X : ℝ) := div_le_div_of_nonneg_right h1 hXpos.le
      _ = 1 / Real.exp (η * Real.log (X : ℝ)) := by field_simp [hXpos.ne', (Real.exp_pos _).ne']
      _ < γ / 4 := by
          rw [div_lt_div_iff₀ (Real.exp_pos _) (by norm_num)]
          have := (div_lt_iff₀ hγ).mp h2; linarith only [this]
  have hP2 : probIcc X LowMin < γ / 2 := by
    dsimp only [LowMin]
    rw [probIcc_not_eq_fc hX1]
    have hdist := hX₁ X (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hX))
    rw [Real.dist_eq, abs_lt] at hdist
    linarith only [hdist.1, htail_z]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (probIcc_nonneg X _)]
  linarith only [hsub, hP1, hP2, hγ]

/-- **Theorem 4.5 (`compressed_azuma_hoeffding_maximal_Icc`) — Unconditional `4.82×`-Past-Terras Collatz
Maximal Azuma–Hoeffding Concentration (`0 < c < 2 / log(4 / 3)`)**:
for EVERY `0 < c < 2 / Real.log (4 / 3)` and EVERY `z > 0`, eventually for all `X`
(with `k := ⌊c * Real.log (X : ℝ)⌋₊`, matching `λ = (z / 2) * √k` so `-2 λ^2 / k = -z^2 / 2`):
1. `probIcc X (fun n => (z / 2) * √k ≤ compMaxDev k n) ≤ 2 * Real.exp (-(z ^ 2 / 2))`,
2. `probIcc X (fun n => ∃ j ≤ k, (z * log 3 / 2) * √k ≤ |log(T^j n) - log n + j * (log(4/3)/2)|) ≤ 2 * Real.exp (-(z ^ 2 / 2))`. -/
theorem compressed_azuma_hoeffding_maximal_Icc {c : ℝ} (hc0 : 0 < c)
    (hc1 : c < 2 / Real.log (4 / 3 : ℝ)) {z : ℝ} (hz : 0 < z) :
    ∃ X₀ : ℕ, ∀ {X : ℕ}, X₀ ≤ X →
      let k := ⌊c * Real.log (X : ℝ)⌋₊
      probIcc X (fun n => (z / 2) * Real.sqrt (k : ℝ) ≤ compMaxDev k n) ≤ 2 * Real.exp (-(z ^ 2 / 2)) ∧
      probIcc X (fun n => ∃ j ≤ k, (z * Real.log 3 / 2) * Real.sqrt (k : ℝ) ≤
        |Real.log (compIter j n : ℝ) - Real.log (n : ℝ) + (j : ℝ) * (Real.log (4 / 3 : ℝ) / 2)|) ≤
        2 * Real.exp (-(z ^ 2 / 2)) := by
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hstrict : 4 * (1 - gaussianCDF z) < 2 * Real.exp (-(z ^ 2 / 2)) := by
    have := one_sub_gaussianCDF_lt_half_exp hz; linarith only [this]
  set gap : ℝ := 2 * Real.exp (-(z ^ 2 / 2)) - 4 * (1 - gaussianCDF z)
  have hgap_pos : 0 < gap := by dsimp only [gap]; linarith only [hstrict]
  -- Pick `z' ∈ (0, z)` with `4 * (1 - gaussianCDF z') ≤ 4 * (1 - gaussianCDF z) + gap / 2`:
  have hcont : ContinuousAt (fun u : ℝ => 4 * (1 - gaussianCDF u)) z :=
    ((continuous_const.sub gaussianCDF_continuous).const_mul 4).continuousAt
  obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.continuousAt_iff.mp hcont (gap / 2) (by positivity)
  set z' : ℝ := max (z / 2) (z - ρ / 2)
  have hz'_pos : 0 < z' := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hz'_lt : z' < z := max_lt (by linarith only [hz]) (by linarith only [hρ_pos])
  have hz'_dist : dist z' z < ρ := by
    rw [Real.dist_eq, abs_of_neg (by linarith only [hz'_lt])]
    have h1 : z - ρ / 2 ≤ z' := le_max_right _ _
    linarith only [h1, hρ_pos]
  have h4z' : 4 * (1 - gaussianCDF z') < 2 * Real.exp (-(z ^ 2 / 2)) - gap / 2 := by
    have h1 := hρ hz'_dist
    rw [Real.dist_eq, abs_lt] at h1
    dsimp only [gap] at h1 ⊢
    linarith only [h1.2]
  set δ : ℝ := (z - z') * Real.sqrt c / 4
  have hδ_pos : 0 < δ := mul_pos (mul_pos (by linarith only [hz'_lt]) (Real.sqrt_pos.mpr hc0)) (by norm_num)
  have hmax_lim := compressed_running_max_clt hc0 hc1 hz'_pos.le
  have hmin_lim := compressed_running_min_clt hc0 hc1 hz'_pos.le
  have hcpl_lim := compOddCount_log_coupling_tendsto_zero hc0 hc1 hδ_pos
  obtain ⟨X₁, hX₁⟩ := Metric.tendsto_atTop.mp hmax_lim (gap / 8) (by positivity)
  obtain ⟨X₂, hX₂⟩ := Metric.tendsto_atTop.mp hmin_lim (gap / 8) (by positivity)
  obtain ⟨X₃, hX₃⟩ := Metric.tendsto_atTop.mp hcpl_lim (gap / 4) (by positivity)
  -- Need `X` large enough so `z' * √c + δ < z * √(⌊c log X⌋₊ / log X)`!
  set ε_k : ℝ := 1 - ((z' + (z - z') / 2) / z) ^ 2
  have hεk_pos : 0 < ε_k := by
    dsimp only [ε_k]
    have hfrac_lt1 : (z' + (z - z') / 2) / z < 1 := by
      rw [div_lt_one hz]; linarith only [hz'_lt]
    have hfrac_nn : 0 ≤ (z' + (z - z') / 2) / z := by positivity
    have hsq_lt1 : ((z' + (z - z') / 2) / z) ^ 2 < 1 := by nlinarith only [hfrac_lt1, hfrac_nn]
    linarith only [hsq_lt1]
  set L_k : ℝ := max 16 (2 / (c * ε_k) + 4)
  refine ⟨max (max (max X₁ X₂) X₃) (⌈Real.exp L_k⌉₊ + 4), fun {X} hX => ?_⟩
  intro k
  have hX16 : 16 ≤ X := by
    have h1 : Real.exp 16 ≤ (X : ℝ) := le_trans (Real.exp_le_exp.mpr (le_max_left _ _))
      (le_trans (Nat.le_ceil _) (by exact_mod_cast (show ⌈Real.exp L_k⌉₊ ≤ X by
        have := le_trans (le_max_right _ _) hX; omega)))
    have h2 : (16 : ℝ) ≤ Real.exp 16 := by linarith only [Real.add_one_le_exp (16 : ℝ)]
    exact_mod_cast le_trans h2 h1
  have hX1 : 1 ≤ X := by omega
  have hlogX_ge : L_k ≤ Real.log (X : ℝ) := by
    have h1 : Real.exp L_k ≤ (X : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast (show ⌈Real.exp L_k⌉₊ ≤ X by
        have := le_trans (le_max_right _ _) hX; omega))
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at h2
  have hlogX_pos : 0 < Real.log (X : ℝ) := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 16) (le_trans (le_max_left _ _) hlogX_ge)
  have hrtL_pos : 0 < Real.sqrt (Real.log (X : ℝ)) := Real.sqrt_pos.mpr hlogX_pos
  have hk_ratio : (z' + (z - z') / 2) * Real.sqrt c ≤ z * Real.sqrt ((k : ℝ) / Real.log (X : ℝ)) := by
    have h1 : 1 / (c * ε_k) < Real.log (X : ℝ) := by
      have hge := le_trans (le_max_right _ _) hlogX_ge
      have h2eq : 2 / (c * ε_k) = 2 * (1 / (c * ε_k)) := by ring
      linarith only [hge, h2eq, div_pos one_pos (mul_pos hc0 hεk_pos)]
    have h2 : 1 < c * ε_k * Real.log (X : ℝ) := by
      have := (div_lt_iff₀ (mul_pos hc0 hεk_pos)).mp h1; linarith only [this]
    have h3 : (1 - ε_k) * c * Real.log (X : ℝ) ≤ (k : ℝ) := by
      have hfl := Nat.lt_floor_add_one (c * Real.log (X : ℝ))
      dsimp only [k]; linarith only [hfl, h2]
    have h4 : (1 - ε_k) * c ≤ (k : ℝ) / Real.log (X : ℝ) := (le_div_iff₀ hlogX_pos).mpr h3
    have h1m : 1 - ε_k = ((z' + (z - z') / 2) / z) ^ 2 := by dsimp only [ε_k]; ring
    rw [h1m] at h4
    have hrt := Real.sqrt_le_sqrt h4
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)] at hrt
    have hmul := mul_le_mul_of_nonneg_left hrt hz.le
    have hlhs : z * ((z' + (z - z') / 2) / z * Real.sqrt c) = (z' + (z - z') / 2) * Real.sqrt c := by
      field_simp [hz.ne']
    linarith only [hmul, hlhs]
  -- Bound the two-sided exceedance of `compLogProcess` above `z' * √c`:
  have hlog_exc : probIcc X (fun n => ∃ j ≤ k, z' * Real.sqrt c < |compLogProcess X ((j : ℝ) / Real.log (X : ℝ)) n|) <
      2 * Real.exp (-(z ^ 2 / 2)) - gap / 4 := by
    let Ehi : ℕ → Prop := fun n => ¬ (∀ j ≤ k, compLogProcess X ((j : ℝ) / Real.log (X : ℝ)) n ≤ z' * Real.sqrt c)
    let Elo : ℕ → Prop := fun n => ¬ (∀ j ≤ k, -(z' * Real.sqrt c) ≤ compLogProcess X ((j : ℝ) / Real.log (X : ℝ)) n)
    have hsub : probIcc X (fun n => ∃ j ≤ k, z' * Real.sqrt c < |compLogProcess X ((j : ℝ) / Real.log (X : ℝ)) n|) ≤
        probIcc X Ehi + probIcc X Elo := by
      refine le_trans (probIcc_mono X fun n _ ⟨j, hjk, hgt⟩ => ?_) (probIcc_union_le_fc X Ehi Elo)
      rcases lt_abs.mp hgt with h1 | h2
      · left; intro hall; linarith only [h1, hall j hjk]
      · right; intro hall; linarith only [h2, hall j hjk]
    have hhi_bd : probIcc X Ehi < 2 * (1 - gaussianCDF z') + gap / 8 := by
      dsimp only [Ehi]; rw [probIcc_not_eq_fc hX1]
      have hd := hX₁ X (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hX)))
      rw [Real.dist_eq, abs_lt] at hd; linarith only [hd.1]
    have hlo_bd : probIcc X Elo < 2 * (1 - gaussianCDF z') + gap / 8 := by
      dsimp only [Elo]; rw [probIcc_not_eq_fc hX1]
      have hd := hX₂ X (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hX)))
      rw [Real.dist_eq, abs_lt] at hd; linarith only [hd.1]
    linarith only [hsub, hhi_bd, hlo_bd, h4z']
  have hcpl_bd : probIcc X (fun n => ∃ j ≤ k,
        δ ≤ |compLogProcess X ((j : ℝ) / Real.log (X : ℝ)) n -
          2 * ((compOddCount j n : ℝ) - (j : ℝ) / 2) / Real.sqrt (Real.log (X : ℝ))|) < gap / 4 := by
    have hd := hX₃ X (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hX))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (probIcc_nonneg X _)] at hd
    exact hd
  constructor
  -- Part 1: `compMaxDev k n ≥ (z / 2) * √k`:
  · have hsub1 : probIcc X (fun n => (z / 2) * Real.sqrt (k : ℝ) ≤ compMaxDev k n) ≤
        probIcc X (fun n => ∃ j ≤ k, z' * Real.sqrt c < |compLogProcess X ((j : ℝ) / Real.log (X : ℝ)) n|) +
        probIcc X (fun n => ∃ j ≤ k, δ ≤ |compLogProcess X ((j : ℝ) / Real.log (X : ℝ)) n -
          2 * ((compOddCount j n : ℝ) - (j : ℝ) / 2) / Real.sqrt (Real.log (X : ℝ))|) := by
      refine le_trans (probIcc_mono X fun n _ hmax => ?_) (probIcc_union_le_fc X _ _)
      unfold compMaxDev at hmax
      obtain ⟨j, hjIcc, hjeq⟩ := Finset.exists_mem_eq_sup' (s := Finset.Icc 0 k) ⟨0, by simp⟩
        (fun j => |(compOddCount j n : ℝ) - (j : ℝ) / 2|)
      rw [hjeq] at hmax
      have hjk : j ≤ k := (Finset.mem_Icc.mp hjIcc).2
      have h2dev : z * Real.sqrt ((k : ℝ) / Real.log (X : ℝ)) ≤
          |2 * ((compOddCount j n : ℝ) - (j : ℝ) / 2) / Real.sqrt (Real.log (X : ℝ))| := by
        rw [Real.sqrt_div (Nat.cast_nonneg k), abs_div, abs_of_pos hrtL_pos, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 2), mul_div_assoc', div_le_div_iff_of_pos_right hrtL_pos]
        linarith only [hmax]
      by_cases hcpl : δ ≤ |compLogProcess X ((j : ℝ) / Real.log (X : ℝ)) n -
          2 * ((compOddCount j n : ℝ) - (j : ℝ) / 2) / Real.sqrt (Real.log (X : ℝ))|
      · exact Or.inr ⟨j, hjk, hcpl⟩
      · push Not at hcpl
        left; refine ⟨j, hjk, ?_⟩
        have htri := abs_sub_abs_le_abs_sub
          (2 * ((compOddCount j n : ℝ) - (j : ℝ) / 2) / Real.sqrt (Real.log (X : ℝ)))
          (compLogProcess X ((j : ℝ) / Real.log (X : ℝ)) n)
        rw [abs_sub_comm] at htri
        dsimp only [δ] at hcpl
        have hgap_z : 0 < (z - z') * Real.sqrt c := mul_pos (by linarith only [hz'_lt]) (Real.sqrt_pos.mpr hc0)
        linarith only [h2dev, hk_ratio, htri, hcpl, hgap_z]
    linarith only [hsub1, hlog_exc, hcpl_bd]
  -- Part 2: detrended log orbit `|log(T^j n) - log n + j * (log(4/3)/2)| ≥ (z * log 3 / 2) * √k`:
  · have hsub2 : probIcc X (fun n => ∃ j ≤ k, (z * Real.log 3 / 2) * Real.sqrt (k : ℝ) ≤
          |Real.log (compIter j n : ℝ) - Real.log (n : ℝ) + (j : ℝ) * (Real.log (4 / 3 : ℝ) / 2)|) ≤
        probIcc X (fun n => ∃ j ≤ k, z' * Real.sqrt c < |compLogProcess X ((j : ℝ) / Real.log (X : ℝ)) n|) := by
      refine probIcc_mono X fun n _ ⟨j, hjk, hdev⟩ => ⟨j, hjk, ?_⟩
      have hfl_j : ⌊((j : ℝ) / Real.log (X : ℝ)) * Real.log (X : ℝ)⌋₊ = j := by
        rw [div_mul_cancel₀ _ hlogX_pos.ne', Nat.floor_natCast]
      unfold compLogProcess
      rw [hfl_j, abs_div, abs_of_pos (by positivity : 0 < (Real.log 3 / 2) * Real.sqrt (Real.log (X : ℝ)))]
      have hge : z * Real.sqrt ((k : ℝ) / Real.log (X : ℝ)) ≤
          |Real.log (compIter j n : ℝ) - Real.log (n : ℝ) + (j : ℝ) * (Real.log (4 / 3 : ℝ) / 2)| /
            ((Real.log 3 / 2) * Real.sqrt (Real.log (X : ℝ))) := by
        rw [Real.sqrt_div (Nat.cast_nonneg k), le_div_iff₀ (by positivity)]
        have hrew : z * (Real.sqrt (k : ℝ) / Real.sqrt (Real.log (X : ℝ))) *
            ((Real.log 3 / 2) * Real.sqrt (Real.log (X : ℝ))) = (z * Real.log 3 / 2) * Real.sqrt (k : ℝ) := by
          field_simp [hrtL_pos.ne']
        linarith only [hdev, hrew]
      have hgap_z : 0 < (z - z') * Real.sqrt c := mul_pos (by linarith only [hz'_lt]) (Real.sqrt_pos.mpr hc0)
      linarith only [hge, hk_ratio, hgap_z]
    linarith only [hsub2, hlog_exc, hgap_pos]

/-! ### Exact Syracuse-to-Compressed `compOddCount` Bridge & Unconditional `4.82×`-Past-Terras Doob `L^2` Maximal Bound -/

private theorem compOddCount_add (a b n : ℕ) :
    compOddCount (a + b) n = compOddCount a n + compOddCount b (compIter a n) := by
  induction a generalizing n with
  | zero => simp [compOddCount, compIter_zero]
  | succ a ih =>
      rw [Nat.succ_add, compOddCount, compOddCount, ih (compStep n),
        compIter_succ, add_assoc]

private theorem compOddCount_two_pow_mul_le (N : ℕ) : ∀ {v j : ℕ}, j ≤ v →
    compOddCount j (2 ^ v * N) = 0 ∧ compIter j (2 ^ v * N) = 2 ^ (v - j) * N
  | v, 0, _ => by simp [compOddCount, compIter_zero]
  | v, j + 1, hjv => by
      have hv1 : 1 ≤ v := by omega
      have hpow : 2 ^ v * N = 2 * (2 ^ (v - 1) * N) := by
        rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hv1]
      have hev : (2 ^ v * N) % 2 = 0 := by rw [hpow]; omega
      have hstep : compStep (2 ^ v * N) = 2 ^ (v - 1) * N := by
        unfold compStep; simp only [hev, ↓reduceIte]; rw [hpow]; omega
      have ih := compOddCount_two_pow_mul_le N (v := v - 1) (j := j) (by omega)
      rw [compOddCount, compIter_succ, hstep, show v - (j + 1) = v - 1 - j by omega]
      simp only [hev, ↓reduceIte, zero_add]
      exact ih

private theorem compOddCount_one_syracuseStep {N : ℕ} (hodd : N % 2 = 1) :
    compOddCount (syracuseVal N) N = 1 ∧ compIter (syracuseVal N) N = syracuseStep N := by
  have hv1 : 1 ≤ syracuseVal N := syracuseVal_pos hodd
  have hneq : N % 2 ≠ 0 := by omega
  have hstep : compStep N = (3 * N + 1) / 2 := by unfold compStep; simp only [hneq, ↓reduceIte]
  have hdecomp : 2 ^ syracuseVal N * syracuseStep N = 3 * N + 1 := syracuseVal_mul_syracuseStep N
  set v : ℕ := syracuseVal N - 1
  have hv_eq : syracuseVal N = v + 1 := by omega
  have hhalf : compStep N = 2 ^ v * syracuseStep N := by
    rw [hstep]
    have h2 : 2 * (2 ^ v * syracuseStep N) = 3 * N + 1 := by
      rw [← mul_assoc, ← pow_succ', ← hv_eq]; exact hdecomp
    omega
  have hrest := compOddCount_two_pow_mul_le (syracuseStep N) (v := v) (j := v) le_rfl
  rw [Nat.sub_self, pow_zero, one_mul] at hrest
  constructor
  · rw [hv_eq, compOddCount, hhalf, hrest.1]
    simp [hneq]
  · rw [hv_eq, compIter_succ, hhalf, hrest.2]

private theorem compOddCount_syracuseVals_sum {N : ℕ} (hodd : N % 2 = 1) : ∀ r : ℕ,
    compOddCount (syracuseVals r N).sum N = r ∧ compIter (syracuseVals r N).sum N = syracuseIter r N
  | 0 => by simp [syracuseVals, compOddCount, compIter_zero, syracuseIter_zero]
  | r + 1 => by
      have ih := compOddCount_syracuseVals_sum hodd r
      have hadd := syracuseVals_sum_add r 1 N
      have hval1 : (syracuseVals 1 (syracuseIter r N)).sum = syracuseVal (syracuseIter r N) := by
        simp [syracuseVals]
      rw [hval1] at hadd
      have hodd_r : syracuseIter r N % 2 = 1 := syracuseIter_mod_two hodd r
      have h1 := compOddCount_one_syracuseStep hodd_r
      refine ⟨?_, compIter_syracuseVals_eq hodd (r + 1)⟩
      rw [hadd, compOddCount_add, ih.1, ih.2, h1.1]

private theorem compOddCount_mono_j {j₁ j₂ n : ℕ} (h : j₁ ≤ j₂) : compOddCount j₁ n ≤ compOddCount j₂ n := by
  have heq : j₂ = j₁ + (j₂ - j₁) := by omega
  rw [heq, compOddCount_add]; omega

/-- Pointwise bridge bounding `|2 * compOddCount j (2^v * N) - j|` by Syracuse walk deviation + step jump. -/
private theorem compOddCount_two_pow_mul_dev_le {v N m j : ℕ} (hodd : N % 2 = 1)
    {B₁ B₂ : ℝ} (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (hw : ∀ r ≤ m, |2 * (r : ℝ) - ((syracuseVals r N).sum : ℝ)| ≤ B₁)
    (hjmp : ∀ r < m, (syracuseVal (syracuseIter r N) : ℝ) ≤ B₂)
    (hj : j ≤ v + (syracuseVals m N).sum) :
    |2 * (compOddCount j (2 ^ v * N) : ℝ) - (j : ℝ)| ≤ (v : ℝ) + B₁ + B₂ + 2 := by
  by_cases hjv : j ≤ v
  · rw [(compOddCount_two_pow_mul_le N hjv).1]
    simp only [Nat.cast_zero, mul_zero, zero_sub, abs_neg, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) j)]
    have hjvR : (j : ℝ) ≤ (v : ℝ) := by exact_mod_cast hjv
    linarith only [hjvR, hB₁, hB₂]
  · set j' : ℕ := j - v
    have hj_eq : j = v + j' := by omega
    have hj'_le : j' ≤ (syracuseVals m N).sum := by omega
    have hcomp_eq : compOddCount j (2 ^ v * N) = compOddCount j' N := by
      rw [hj_eq, compOddCount_add, (compOddCount_two_pow_mul_le N le_rfl).1,
        (compOddCount_two_pow_mul_le N le_rfl).2, Nat.sub_self, pow_zero, one_mul, zero_add]
    rw [hcomp_eq]
    have hex : ∃ r : ℕ, r ≤ m ∧ j' ≤ (syracuseVals r N).sum := ⟨m, le_rfl, hj'_le⟩
    set r₁ : ℕ := Nat.find hex
    have hr₁_le : r₁ ≤ m := (Nat.find_spec hex).1
    have hr₁_ge : j' ≤ (syracuseVals r₁ N).sum := (Nat.find_spec hex).2
    by_cases hr0 : r₁ = 0
    · have hj'0 : j' = 0 := by rw [hr0] at hr₁_ge; simp [syracuseVals] at hr₁_ge; omega
      rw [hj'0, compOddCount, hj_eq, hj'0, add_zero]
      simp only [Nat.cast_zero, mul_zero, zero_sub, abs_neg, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) v)]
      linarith only [hB₁, hB₂]
    · set r : ℕ := r₁ - 1
      have hrm : r < m := by omega
      have hr_lt : (syracuseVals r N).sum < j' := by
        have hnot := Nat.find_min hex (show r < r₁ by omega)
        push Not at hnot
        exact hnot (by omega)
      have hsum_step : (syracuseVals r₁ N).sum = (syracuseVals r N).sum + syracuseVal (syracuseIter r N) := by
        have hadd := syracuseVals_sum_add r 1 N
        have h1 : (syracuseVals 1 (syracuseIter r N)).sum = syracuseVal (syracuseIter r N) := by simp [syracuseVals]
        rw [h1, show r + 1 = r₁ by omega] at hadd; exact hadd
      have ho_lo : r ≤ compOddCount j' N := by
        rw [← (compOddCount_syracuseVals_sum hodd r).1]
        exact compOddCount_mono_j hr_lt.le
      have ho_hi : compOddCount j' N ≤ r + 1 := by
        have h1 : compOddCount j' N ≤ compOddCount (syracuseVals r₁ N).sum N := compOddCount_mono_j hr₁_ge
        rw [(compOddCount_syracuseVals_sum hodd r₁).1] at h1
        omega
      have hdev_r : |2 * (r : ℝ) - ((syracuseVals r N).sum : ℝ)| ≤ B₁ := hw r (le_of_lt hrm)
      have hval_r : (syracuseVal (syracuseIter r N) : ℝ) ≤ B₂ := hjmp r hrm
      have hjR_lo : ((syracuseVals r N).sum : ℝ) ≤ (j' : ℝ) := by exact_mod_cast hr_lt.le
      have hjR_hi : (j' : ℝ) ≤ ((syracuseVals r N).sum : ℝ) + (syracuseVal (syracuseIter r N) : ℝ) := by
        exact_mod_cast (show j' ≤ (syracuseVals r N).sum + syracuseVal (syracuseIter r N) by omega)
      have hoR_lo : (r : ℝ) ≤ (compOddCount j' N : ℝ) := by exact_mod_cast ho_lo
      have hoR_hi : (compOddCount j' N : ℝ) ≤ (r : ℝ) + 1 := by exact_mod_cast ho_hi
      have hj_cast : (j : ℝ) = (v : ℝ) + (j' : ℝ) := by exact_mod_cast hj_eq
      rw [hj_cast]
      have habs := abs_le.mp hdev_r
      rw [abs_le]; constructor
      · linarith only [habs.1, hjR_hi, hoR_lo, hval_r, Nat.cast_nonneg (α := ℝ) v]
      · linarith only [habs.2, hjR_lo, hoR_hi, hB₂, Nat.cast_nonneg (α := ℝ) v]

/-- Uniform Syracuse walk supremum + step-jump tail directly from `collatz_donsker_tightness_walk` at `A = 3`. -/
private theorem syr_walk_sup_and_jump_tail {c' : ℝ} (hc0 : 0 < c') (hc1 : c' < 1 / Real.log (4 / 3 : ℝ)) :
    ∃ (C_w c_w : ℝ), 0 < C_w ∧ 0 < c_w ∧
      ∀ {Y : ℕ}, 2 ≤ Y → ∀ {z : ℝ}, 0 < z →
        probOddIcc Y (fun N =>
          (∃ r ≤ ⌊c' * Real.log (Y : ℝ)⌋₊, z * Real.sqrt (Real.log (Y : ℝ)) ≤ |2 * (r : ℝ) - ((syracuseVals r N).sum : ℝ)|) ∨
          (∃ r < ⌊c' * Real.log (Y : ℝ)⌋₊, z * Real.sqrt (Real.log (Y : ℝ)) ≤ (syracuseVal (syracuseIter r N) : ℝ))) ≤
        C_w * (Real.exp (-c_w * min (z ^ 2) (z * Real.sqrt (Real.log (Y : ℝ)))) + (Real.log (Y : ℝ)) ^ (-(3 : ℝ))) := by
  set K₀ : ℕ := ⌈25 * c' * Real.log 2 / (1 - c' * Real.log (4 / 3 : ℝ))⌉₊ + 2
  have hK₀_pos : (0 : ℝ) < (K₀ : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨C_t, hCt_pos, ht⟩ := collatz_donsker_tightness_walk hc0 hc1 3 (by decide)
  set c_w : ℝ := min (1 / (31104 * (K₀ : ℝ) * c')) (1 / (432 * (K₀ : ℝ)))
  have hcw_pos : 0 < c_w := lt_min (by positivity) (by positivity)
  set L_thr : ℝ := max (2 * (K₀ : ℝ) / c') 16
  have hLthr_pos : 0 < L_thr := by positivity
  set C_w : ℝ := max (L_thr ^ (3 : ℕ)) (max (24 * (K₀ : ℝ)) (2 * C_t * (K₀ : ℝ)))
  have hCw_pos : 0 < C_w := lt_of_lt_of_le (pow_pos hLthr_pos 3) (le_max_left _ _)
  refine ⟨C_w, c_w, hCw_pos, hcw_pos, fun {Y} hY2 {z} hz => ?_⟩
  set L : ℝ := Real.log (Y : ℝ)
  have hL_pos : 0 < L := Real.log_pos (by exact_mod_cast (show 1 < Y by omega))
  have hrt2L_pos : 0 < Real.sqrt (2 * L) := Real.sqrt_pos.mpr (by positivity)
  by_cases hlarge : L_thr ≤ L
  · set h_step : ℕ := ⌊(c' / (K₀ : ℝ)) * L⌋₊
    have hh_ge : (c' / (2 * (K₀ : ℝ))) * L ≤ (h_step : ℝ) := by
      have h1 : (2 : ℝ) ≤ (c' / (K₀ : ℝ)) * L := by
        have hL1 : 2 * (K₀ : ℝ) / c' ≤ L := le_trans (le_max_left _ _) hlarge
        have h2 : 2 * (K₀ : ℝ) ≤ L * c' := (div_le_iff₀ hc0).mp hL1
        have hrew : (c' / (K₀ : ℝ)) * L = (L * c') / (K₀ : ℝ) := by ring
        rw [hrew, le_div_iff₀ hK₀_pos]; linarith only [h2]
      have hlt := Nat.lt_floor_add_one ((c' / (K₀ : ℝ)) * L)
      linarith only [h1, hlt, show (c' / (2 * (K₀ : ℝ))) * L = ((c' / (K₀ : ℝ)) * L) / 2 by ring]
    have hh_ge1 : 1 ≤ h_step := by
      have h1 : (2 : ℝ) ≤ (c' / (K₀ : ℝ)) * L := by
        have hL1 : 2 * (K₀ : ℝ) / c' ≤ L := le_trans (le_max_left _ _) hlarge
        have h2 := (div_le_iff₀ hc0).mp hL1
        have hrew : (c' / (K₀ : ℝ)) * L = (L * c') / (K₀ : ℝ) := by ring
        rw [hrew, le_div_iff₀ hK₀_pos]; linarith only [h2]
      exact Nat.le_floor (by linarith only [h1])
    have hcover : ⌊c' * L⌋₊ ≤ 2 * K₀ * h_step := by
      have h1 : (⌊c' * L⌋₊ : ℝ) ≤ ((2 * K₀ * h_step : ℕ) : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
        calc (⌊c' * L⌋₊ : ℝ) ≤ c' * L := Nat.floor_le (by positivity)
          _ = 2 * (K₀ : ℝ) * ((c' / (2 * (K₀ : ℝ))) * L) := by field_simp [hK₀_pos.ne']
          _ ≤ 2 * (K₀ : ℝ) * (h_step : ℝ) := mul_le_mul_of_nonneg_left hh_ge (by positivity)
      exact_mod_cast h1
    by_cases hz_sm : z * Real.sqrt L ≤ 4
    · have hcw_le : c_w ≤ 1 / 432 := by
        refine le_trans (min_le_right _ _) ?_
        have hK1 : (1 : ℝ) ≤ (K₀ : ℝ) := by exact_mod_cast (show 1 ≤ K₀ by omega)
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hK1]
      have hmin_le : c_w * min (z ^ 2) (z * Real.sqrt L) ≤ 1 / 2 := by
        have h1 : min (z ^ 2) (z * Real.sqrt L) ≤ 4 := le_trans (min_le_right _ _) hz_sm
        have h2 := mul_le_mul_of_nonneg_left h1 hcw_pos.le
        nlinarith only [h2, hcw_le]
      have hexp_ge : 1 / 2 ≤ Real.exp (-c_w * min (z ^ 2) (z * Real.sqrt L)) := by
        have h1 : 1 / 2 ≤ Real.exp (-(1 / 2 : ℝ)) := by
          have := Real.add_one_le_exp (-(1 / 2 : ℝ)); linarith only [this]
        exact le_trans h1 (Real.exp_le_exp.mpr (by linarith only [hmin_le]))
      have hCw_ge2 : 2 ≤ C_w := le_trans (by
        have hK1 : (1 : ℝ) ≤ (K₀ : ℝ) := by exact_mod_cast (show 1 ≤ K₀ by omega)
        linarith only [hK1]) (le_trans (le_max_left _ _) (le_max_right _ _))
      have hrp_nn : 0 ≤ L ^ (-(3 : ℝ)) := Real.rpow_nonneg hL_pos.le _
      exact le_trans (probOddIcc_le_one Y _) (by nlinarith only [hexp_ge, hCw_ge2, hrp_nn])
    · push Not at hz_sm
      set η : ℝ := z / (4 * Real.sqrt 2 * (K₀ : ℝ))
      have hη_pos : 0 < η := by positivity
      have hmono : probOddIcc Y (fun N =>
            (∃ r ≤ ⌊c' * L⌋₊, z * Real.sqrt L ≤ |2 * (r : ℝ) - ((syracuseVals r N).sum : ℝ)|) ∨
            (∃ r < ⌊c' * L⌋₊, z * Real.sqrt L ≤ (syracuseVal (syracuseIter r N) : ℝ))) ≤
          probOddIcc Y (fun N =>
            ∃ i j : ℕ, i ≤ ⌊c' * L⌋₊ ∧ j ≤ ⌊c' * L⌋₊ ∧ Int.natAbs ((i : ℤ) - (j : ℤ)) ≤ h_step ∧
              η ≤ |(2 * (i : ℝ) - ((syracuseVals i N).sum : ℝ)) / Real.sqrt (2 * L) -
                   (2 * (j : ℝ) - ((syracuseVals j N).sum : ℝ)) / Real.sqrt (2 * L)|) := by
        refine probOddIcc_mono Y fun N _ hEv => ?_
        set W : ℕ → ℝ := fun t => (2 * (t : ℝ) - ((syracuseVals t N).sum : ℝ)) / Real.sqrt (2 * L)
        have hW0 : W 0 = 0 := by simp [W, syracuseVals]
        have hrt2 : Real.sqrt (2 * L) = Real.sqrt 2 * Real.sqrt L := Real.sqrt_mul (by norm_num) L
        rcases hEv with ⟨r, hrm, hdev⟩ | ⟨r, hrm, hjmp⟩
        · have hWr : 2 * (K₀ : ℝ) * η ≤ |W r| := by
            dsimp only [W]
            rw [abs_div, abs_of_pos hrt2L_pos, le_div_iff₀ hrt2L_pos, hrt2]
            have hrew : 2 * (K₀ : ℝ) * η * (Real.sqrt 2 * Real.sqrt L) = (z / 2) * Real.sqrt L := by
              dsimp only [η]; field_simp [hK₀_pos.ne', (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']; ring
            linarith only [hdev, hrew, mul_pos hz (Real.sqrt_pos.mpr hL_pos)]
          let u : ℕ → ℕ := fun s => min r (s * h_step)
          have hu0 : u 0 = 0 := by simp [u]
          have huEnd : u (2 * K₀) = r := min_eq_left (le_trans hrm hcover)
          have htele : W r = ∑ s ∈ Finset.range (2 * K₀), (W (u (s + 1)) - W (u s)) := by
            rw [Finset.sum_range_sub (fun s => W (u s)), huEnd, hu0, hW0, sub_zero]
          have hsum_abs : 2 * (K₀ : ℝ) * η ≤ ∑ s ∈ Finset.range (2 * K₀), |W (u (s + 1)) - W (u s)| :=
            le_trans hWr (by rw [htele]; exact Finset.abs_sum_le_sum_abs _ _)
          have hex_s : ∃ s ∈ Finset.range (2 * K₀), η ≤ |W (u (s + 1)) - W (u s)| := by
            by_contra hall; push Not at hall
            have hlt : ∑ s ∈ Finset.range (2 * K₀), |W (u (s + 1)) - W (u s)| < ∑ _s ∈ Finset.range (2 * K₀), η :=
              Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr (by omega)⟩ hall
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat] at hlt
            linarith only [hsum_abs, hlt]
          rcases hex_s with ⟨s, _, hs_dev⟩
          refine ⟨u (s + 1), u s, le_trans (min_le_left _ _) hrm, le_trans (min_le_left _ _) hrm, ?_, hs_dev⟩
          have hu_mono : u s ≤ u (s + 1) := min_le_min_left r (Nat.mul_le_mul_right h_step (by omega))
          have hu_diff : u (s + 1) - u s ≤ h_step := by
            dsimp only [u]
            by_cases h1 : r ≤ s * h_step
            · have h2 : r ≤ (s + 1) * h_step := le_trans h1 (Nat.mul_le_mul_right h_step (by omega))
              rw [min_eq_left h1, min_eq_left h2]; omega
            · rw [min_eq_right (by omega : s * h_step ≤ r)]
              have : min r ((s + 1) * h_step) ≤ (s + 1) * h_step := min_le_right _ _
              have hmul : (s + 1) * h_step = s * h_step + h_step := by ring
              omega
          have hZ : ((u (s + 1) : ℤ) - (u s : ℤ)).natAbs = u (s + 1) - u s := by omega
          omega
        · -- Step jump `syracuseVal (syracuseIter r N) ≥ z √L > 4`: take `i = r + 1, j = r` (`|i - j| = 1 ≤ h_step`)!
          refine ⟨r + 1, r, by omega, by omega, by simpa using hh_ge1, ?_⟩
          have hadd := syracuseVals_sum_add r 1 N
          have h1 : (syracuseVals 1 (syracuseIter r N)).sum = syracuseVal (syracuseIter r N) := by simp [syracuseVals]
          rw [h1] at hadd
          have hdiff : W (r + 1) - W r = (2 - (syracuseVal (syracuseIter r N) : ℝ)) / Real.sqrt (2 * L) := by
            dsimp only [W]; rw [hadd]; push_cast; ring
          rw [hdiff, abs_div, abs_of_pos hrt2L_pos, le_div_iff₀ hrt2L_pos, hrt2]
          have habs_val : (syracuseVal (syracuseIter r N) : ℝ) - 2 ≤ |2 - (syracuseVal (syracuseIter r N) : ℝ)| := by
            rw [abs_sub_comm]; exact le_abs_self _
          have hrew : η * (Real.sqrt 2 * Real.sqrt L) = z * Real.sqrt L / (4 * (K₀ : ℝ)) := by
            dsimp only [η]; field_simp [hK₀_pos.ne', (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
          have hK1 : (1 : ℝ) ≤ (K₀ : ℝ) := by exact_mod_cast (show 1 ≤ K₀ by omega)
          have hdiv_le : z * Real.sqrt L / (4 * (K₀ : ℝ)) ≤ z * Real.sqrt L / 4 :=
            div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith only [hK1])
          linarith only [hjmp, hz_sm, habs_val, hrew, hdiv_le]
      have htight := ht hY2 (le_rfl : K₀ ≤ K₀) hη_pos
      have hexp_cmp : Real.exp (-min (η ^ 2 * (K₀ : ℝ) / (972 * c')) (η * Real.sqrt L / 54)) ≤
          Real.exp (-c_w * min (z ^ 2) (z * Real.sqrt L)) := by
        refine Real.exp_le_exp.mpr ?_
        have h1 : c_w * min (z ^ 2) (z * Real.sqrt L) ≤ η ^ 2 * (K₀ : ℝ) / (972 * c') := by
          have hrew : η ^ 2 * (K₀ : ℝ) / (972 * c') = z ^ 2 / (31104 * (K₀ : ℝ) * c') := by
            dsimp only [η]
            have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
            field_simp [hK₀_pos.ne', hc0.ne', (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
            nlinarith only [hsq2]
          rw [hrew]
          have hcw1 : c_w ≤ 1 / (31104 * (K₀ : ℝ) * c') := min_le_left _ _
          have hml : min (z ^ 2) (z * Real.sqrt L) ≤ z ^ 2 := min_le_left _ _
          have hprod := mul_le_mul hcw1 hml (le_min (sq_nonneg z) (by positivity)) (by positivity)
          linarith only [hprod, show 1 / (31104 * (K₀ : ℝ) * c') * z ^ 2 = z ^ 2 / (31104 * (K₀ : ℝ) * c') by ring]
        have h2 : c_w * min (z ^ 2) (z * Real.sqrt L) ≤ η * Real.sqrt L / 54 := by
          have hrt2_le2 : Real.sqrt 2 ≤ 2 := by
            have := Real.sqrt_le_sqrt (by norm_num : (2 : ℝ) ≤ 4)
            rwa [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
          have hη_ge : z / (8 * (K₀ : ℝ)) ≤ η := by
            dsimp only [η]
            exact div_le_div_of_nonneg_left hz.le (by positivity) (by linarith only [mul_le_mul_of_nonneg_left hrt2_le2 (by positivity : (0 : ℝ) ≤ 4 * (K₀ : ℝ))])
          have hcw2 : c_w ≤ 1 / (432 * (K₀ : ℝ)) := min_le_right _ _
          have hmr : min (z ^ 2) (z * Real.sqrt L) ≤ z * Real.sqrt L := min_le_right _ _
          have hprod := mul_le_mul hcw2 hmr (le_min (sq_nonneg z) (by positivity)) (by positivity)
          have hlow : z / (8 * (K₀ : ℝ)) * Real.sqrt L / 54 ≤ η * Real.sqrt L / 54 :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hη_ge (Real.sqrt_nonneg L)) (by norm_num)
          linarith only [hprod, hlow, show 1 / (432 * (K₀ : ℝ)) * (z * Real.sqrt L) =
            z / (8 * (K₀ : ℝ)) * Real.sqrt L / 54 by ring]
        have hmin := le_min h1 h2
        linarith only [hmin]
      have hC1 : 12 * (K₀ : ℝ) ≤ C_w := le_trans (by linarith only [hK₀_pos]) (le_trans (le_max_left _ _) (le_max_right _ _))
      have hC2 : C_t * (K₀ : ℝ) ≤ C_w := le_trans (by nlinarith only [hCt_pos, hK₀_pos]) (le_trans (le_max_right _ _) (le_max_right _ _))
      have hcomb : 12 * (K₀ : ℝ) * Real.exp (-min (η ^ 2 * (K₀ : ℝ) / (972 * c')) (η * Real.sqrt L / 54)) +
            C_t * (K₀ : ℝ) * L ^ (-(3 : ℝ)) ≤
          C_w * (Real.exp (-c_w * min (z ^ 2) (z * Real.sqrt L)) + L ^ (-(3 : ℝ))) := by
        have ht1 := mul_le_mul hC1 hexp_cmp (Real.exp_pos _).le hCw_pos.le
        have ht2 := mul_le_mul_of_nonneg_right hC2 (Real.rpow_nonneg hL_pos.le (-(3 : ℝ)))
        linarith only [ht1, ht2]
      exact le_trans hmono (le_trans htight hcomb)
  · have hL_lt : L < L_thr := lt_of_not_ge hlarge
    have h1 : 1 ≤ L_thr ^ (3 : ℕ) * L ^ (-(3 : ℝ)) := by
      rw [Real.rpow_neg hL_pos.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        ← div_eq_mul_inv, one_le_div (pow_pos hL_pos 3)]
      exact pow_le_pow_left₀ hL_pos.le hL_lt.le 3
    have hCw_ge : L_thr ^ (3 : ℕ) ≤ C_w := le_max_left _ _
    have h2 : L_thr ^ (3 : ℕ) * L ^ (-(3 : ℝ)) ≤ C_w * (Real.exp (-c_w * min (z ^ 2) (z * Real.sqrt L)) + L ^ (-(3 : ℝ))) := by
      have hexp_nn : 0 ≤ Real.exp (-c_w * min (z ^ 2) (z * Real.sqrt L)) := (Real.exp_pos _).le
      have hrp_nn : 0 ≤ L ^ (-(3 : ℝ)) := Real.rpow_nonneg hL_pos.le _
      nlinarith only [hCw_ge, hCw_pos, hexp_nn, hrp_nn]
    exact le_trans (probOddIcc_le_one Y _) (le_trans h1 h2)

private theorem twoVal_two_pow_mul_fc {M : ℕ} (hodd : Odd M) : ∀ v : ℕ, twoVal (2 ^ v * M) = v := by
  intro v; induction v with
  | zero => simp [twoVal_odd (Nat.odd_iff.mp hodd)]
  | succ v ih =>
      have hMpos : 0 < M := Nat.pos_of_ne_zero (by rintro rfl; exact absurd hodd (by decide))
      have hne : 2 ^ (v + 1) * M ≠ 0 := by positivity
      have hev : (2 ^ (v + 1) * M) % 2 = 0 := by
        rw [pow_succ', mul_assoc]; exact Nat.mul_mod_right 2 _
      rw [twoVal_even hne hev, show 2 ^ (v + 1) * M / 2 = 2 ^ v * M by
        rw [pow_succ', mul_assoc, Nat.mul_div_cancel_left _ (by norm_num)], ih]

/-- Finite-`K` dyadic-shell upper bound: if every `v < K` shell has `probOddIcc ≤ B` (`0 ≤ B`),
then `probIcc X P ≤ B + 1 / 2 ^ K`. -/
private theorem probIcc_le_of_oddIcc_shells_fc (X K : ℕ) (hX : 1 ≤ X) (P : ℕ → Prop) {B : ℝ} (hB : 0 ≤ B)
    (hshell : ∀ v ∈ Finset.range K, probOddIcc (X / 2 ^ v) (fun M => P (2 ^ v * M)) ≤ B) :
    probIcc X P ≤ B + 1 / (2 : ℝ) ^ K := by
  have hXpos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX
  set S_hi : Finset ℕ := (Finset.Icc 1 X).filter (fun n => K ≤ twoVal n)
  set S_v : ℕ → Finset ℕ := fun v => (oddIcc (X / 2 ^ v)).image (fun M => 2 ^ v * M)
  have hinj : ∀ v : ℕ, Set.InjOn (fun M => 2 ^ v * M) (oddIcc (X / 2 ^ v) : Set ℕ) := fun v a _ b _ h =>
    Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos v) h
  have hS_v_mem : ∀ v n, n ∈ S_v v ↔ n ∈ Finset.Icc 1 X ∧ twoVal n = v := by
    intro v n; simp only [S_v, Finset.mem_image, oddIcc, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨M, ⟨⟨hM1, hMX⟩, hModd⟩, rfl⟩
      refine ⟨⟨Nat.mul_pos (Nat.two_pow_pos v) hM1, ?_⟩, twoVal_two_pow_mul_fc hModd v⟩
      have := (Nat.le_div_iff_mul_le (Nat.two_pow_pos v)).mp hMX; linarith [Nat.mul_comm M (2 ^ v)]
    · rintro ⟨⟨hn1, hnX⟩, htv⟩
      refine ⟨stripTwos n, ⟨⟨stripTwos_pos hn1, ?_⟩, Nat.odd_iff.mpr (stripTwos_mod_two hn1)⟩, ?_⟩
      · rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos v), Nat.mul_comm, ← htv, twoVal_mul_stripTwos n]; exact hnX
      · rw [← htv, twoVal_mul_stripTwos n]
  have hpart : Finset.Icc 1 X = S_hi ∪ (Finset.range K).biUnion S_v := by
    ext n; simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_range, S_hi, Finset.mem_filter]
    constructor
    · intro hn
      by_cases hK : K ≤ twoVal n
      · exact Or.inl ⟨hn, hK⟩
      · exact Or.inr ⟨twoVal n, not_le.mp hK, (hS_v_mem (twoVal n) n).mpr ⟨hn, rfl⟩⟩
    · rintro (⟨hn, _⟩ | ⟨v, _, hnv⟩)
      · exact hn
      · exact ((hS_v_mem v n).mp hnv).1
  have hdisj : Disjoint S_hi ((Finset.range K).biUnion S_v) := by
    rw [Finset.disjoint_left]; intro n h1 h2
    have hge := (Finset.mem_filter.mp h1).2
    rcases Finset.mem_biUnion.mp h2 with ⟨v, hv, hnv⟩
    have := Finset.mem_range.mp hv; have := ((hS_v_mem v n).mp hnv).2; omega
  have hpair : Set.PairwiseDisjoint (↑(Finset.range K) : Set ℕ) S_v := by
    intro v₁ _ v₂ _ hne; show Disjoint (S_v v₁) (S_v v₂)
    rw [Finset.disjoint_left]; intro n h1 h2
    exact hne (((hS_v_mem v₁ n).mp h1).2.symm.trans ((hS_v_mem v₂ n).mp h2).2)
  have hcard_Sv : ∀ v, (S_v v).card = (oddIcc (X / 2 ^ v)).card := fun v => Finset.card_image_of_injOn (hinj v)
  have hcard_Sv_P : ∀ v, (@Finset.filter ℕ P (Classical.decPred _) (S_v v)).card =
      (@Finset.filter ℕ (fun M => P (2 ^ v * M)) (Classical.decPred _) (oddIcc (X / 2 ^ v))).card := by
    intro v; classical
    have hfilt : @Finset.filter ℕ P (Classical.decPred _) (S_v v) =
        (@Finset.filter ℕ (fun M => P (2 ^ v * M)) (Classical.decPred _) (oddIcc (X / 2 ^ v))).image (fun M => 2 ^ v * M) := by
      ext n; simp only [Finset.mem_filter, Finset.mem_image, S_v]
      constructor
      · rintro ⟨⟨M, hM, rfl⟩, hp⟩; exact ⟨M, ⟨hM, hp⟩, rfl⟩
      · rintro ⟨M, ⟨hM, hp⟩, rfl⟩; exact ⟨⟨M, hM, rfl⟩, hp⟩
    rw [hfilt]; exact Finset.card_image_of_injOn ((hinj v).mono (fun M hM => (Finset.mem_filter.mp hM).1))
  have hcard_total : (X : ℝ) = (S_hi.card : ℝ) + ∑ v ∈ Finset.range K, ((oddIcc (X / 2 ^ v)).card : ℝ) := by
    have hnat : X = S_hi.card + ∑ v ∈ Finset.range K, (oddIcc (X / 2 ^ v)).card := by
      calc X = (Finset.Icc 1 X).card := by rw [Nat.card_Icc]; omega
        _ = S_hi.card + ∑ v ∈ Finset.range K, (S_v v).card := by
              rw [hpart, Finset.card_union_of_disjoint hdisj, Finset.card_biUnion hpair]
        _ = S_hi.card + ∑ v ∈ Finset.range K, (oddIcc (X / 2 ^ v)).card := by
              congr 1; exact Finset.sum_congr rfl fun v _ => hcard_Sv v
    exact_mod_cast hnat
  have hcard_P : ((@Finset.filter ℕ P (Classical.decPred _) (Finset.Icc 1 X)).card : ℝ) =
      ((@Finset.filter ℕ P (Classical.decPred _) S_hi).card : ℝ) +
        ∑ v ∈ Finset.range K, ((@Finset.filter ℕ (fun M => P (2 ^ v * M)) (Classical.decPred _) (oddIcc (X / 2 ^ v))).card : ℝ) := by
    have hpartP : @Finset.filter ℕ P (Classical.decPred _) (Finset.Icc 1 X) =
        (@Finset.filter ℕ P (Classical.decPred _) S_hi) ∪
          (Finset.range K).biUnion (fun v => @Finset.filter ℕ P (Classical.decPred _) (S_v v)) := by
      rw [hpart, Finset.filter_union, Finset.filter_biUnion]
    have hdisjP : Disjoint (@Finset.filter ℕ P (Classical.decPred _) S_hi)
        ((Finset.range K).biUnion (fun v => @Finset.filter ℕ P (Classical.decPred _) (S_v v))) := by
      classical
      rw [← Finset.filter_biUnion]; exact Finset.disjoint_filter_filter hdisj
    have hpairP : Set.PairwiseDisjoint (↑(Finset.range K) : Set ℕ) (fun v => @Finset.filter ℕ P (Classical.decPred _) (S_v v)) := by
      classical
      exact fun v₁ hv₁ v₂ hv₂ hne => Finset.disjoint_filter_filter (hpair hv₁ hv₂ hne)
    have hnat : (@Finset.filter ℕ P (Classical.decPred _) (Finset.Icc 1 X)).card =
        (@Finset.filter ℕ P (Classical.decPred _) S_hi).card +
          ∑ v ∈ Finset.range K, (@Finset.filter ℕ (fun M => P (2 ^ v * M)) (Classical.decPred _) (oddIcc (X / 2 ^ v))).card := by
      rw [hpartP, Finset.card_union_of_disjoint hdisjP, Finset.card_biUnion hpairP]
      congr 1; exact Finset.sum_congr rfl fun v _ => hcard_Sv_P v
    exact_mod_cast hnat
  have hShi_le : (S_hi.card : ℝ) ≤ (X : ℝ) / (2 : ℝ) ^ K := by
    have hsub : S_hi ⊆ (Finset.Icc 1 (X / 2 ^ K)).image (fun q => 2 ^ K * q) := by
      intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hnIcc, hKge⟩
      rcases Finset.mem_Icc.mp hnIcc with ⟨hn1, hnX⟩
      have hdvd : 2 ^ K ∣ n := by rw [← twoVal_mul_stripTwos n]; exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 hKge) _
      refine Finset.mem_image.mpr ⟨n / 2 ^ K, Finset.mem_Icc.mpr ⟨?_, Nat.div_le_div_right hnX⟩, Nat.mul_div_cancel' hdvd⟩
      rcases hdvd with ⟨q, hq⟩
      have hqpos : 1 ≤ q := by
        by_contra h0
        have hq0 : q = 0 := by omega
        rw [hq0, mul_zero] at hq; omega
      rw [hq, Nat.mul_div_cancel_left _ (Nat.two_pow_pos K)]; exact hqpos
    have hnat : S_hi.card ≤ X / 2 ^ K := by
      calc S_hi.card ≤ ((Finset.Icc 1 (X / 2 ^ K)).image (fun q => 2 ^ K * q)).card := Finset.card_le_card hsub
        _ ≤ (Finset.Icc 1 (X / 2 ^ K)).card := Finset.card_image_le
        _ = X / 2 ^ K := by rw [Nat.card_Icc, Nat.add_sub_cancel]
    rw [le_div_iff₀ (show (0 : ℝ) < (2 : ℝ) ^ K by positivity)]
    have hmul : S_hi.card * 2 ^ K ≤ X := le_trans (Nat.mul_le_mul_right (2 ^ K) hnat) (Nat.div_mul_le_self X (2 ^ K))
    exact_mod_cast hmul
  have hsum_le : ∑ v ∈ Finset.range K,
      ((@Finset.filter ℕ (fun M => P (2 ^ v * M)) (Classical.decPred _) (oddIcc (X / 2 ^ v))).card : ℝ) ≤
      B * (X : ℝ) := by
    have hterm : ∀ v ∈ Finset.range K,
        ((@Finset.filter ℕ (fun M => P (2 ^ v * M)) (Classical.decPred _) (oddIcc (X / 2 ^ v))).card : ℝ) ≤
        B * ((oddIcc (X / 2 ^ v)).card : ℝ) := by
      intro v hv
      by_cases h0 : (oddIcc (X / 2 ^ v)).card = 0
      · have hempty : oddIcc (X / 2 ^ v) = ∅ := Finset.card_eq_zero.mp h0
        rw [hempty, Finset.filter_empty, Finset.card_empty, Nat.cast_zero, mul_zero]
      · have hpos : (0 : ℝ) < ((oddIcc (X / 2 ^ v)).card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
        have hb := hshell v hv
        unfold probOddIcc at hb
        have hrew : @Finset.filter ℕ (fun M => P (2 ^ v * M)) (Classical.decPred _) (oddIcc (X / 2 ^ v)) =
            @Finset.filter ℕ (fun M => P (2 ^ v * M)) (fun a => Classical.propDecidable _) (oddIcc (X / 2 ^ v)) := by
          ext M; simp
        rw [hrew]; exact (div_le_iff₀ hpos).mp hb
    calc ∑ v ∈ Finset.range K,
          ((@Finset.filter ℕ (fun M => P (2 ^ v * M)) (Classical.decPred _) (oddIcc (X / 2 ^ v))).card : ℝ)
        ≤ ∑ v ∈ Finset.range K, B * ((oddIcc (X / 2 ^ v)).card : ℝ) := Finset.sum_le_sum hterm
      _ = B * ∑ v ∈ Finset.range K, ((oddIcc (X / 2 ^ v)).card : ℝ) := by rw [Finset.mul_sum]
      _ ≤ B * (X : ℝ) := mul_le_mul_of_nonneg_left (by linarith only [hcard_total, Nat.cast_nonneg (α := ℝ) S_hi.card]) hB
  have hShi_P_le : ((@Finset.filter ℕ P (Classical.decPred _) S_hi).card : ℝ) ≤ (X : ℝ) / (2 : ℝ) ^ K :=
    le_trans (by exact_mod_cast Finset.card_filter_le S_hi P) hShi_le
  unfold probIcc
  rw [show @Finset.filter ℕ P (fun a => Classical.propDecidable _) (Finset.Icc 1 X) =
      @Finset.filter ℕ P (Classical.decPred _) (Finset.Icc 1 X) by ext n; simp, hcard_P, div_le_iff₀ hXpos]
  have hrew : (B + 1 / (2 : ℝ) ^ K) * (X : ℝ) = B * (X : ℝ) + (X : ℝ) / (2 : ℝ) ^ K := by ring
  linarith only [hShi_P_le, hsum_le, hrew]

/-- Uniform `Icc 1 X` exponential-plus-cubic-log tail for `compMaxDev k n` across `0 < c < 2 / log(4 / 3)`. -/
private theorem compressed_max_dev_uniform_tail {c : ℝ} (hc0 : 0 < c)
    (hc1 : c < 2 / Real.log (4 / 3 : ℝ)) :
    ∃ (C_u c_u : ℝ) (X_u : ℕ), 0 < C_u ∧ 0 < c_u ∧ 16 ≤ X_u ∧
      ∀ {X : ℕ}, X_u ≤ X → ∀ {r : ℕ}, 1 ≤ r →
        let k := ⌊c * Real.log (X : ℝ)⌋₊
        probIcc X (fun n => (r : ℝ) * Real.sqrt ((k : ℝ) / 4) ≤ compMaxDev k n) ≤
          C_u * (Real.exp (-c_u * ((r : ℝ) ^ 2)) + (Real.log (X : ℝ)) ^ (-(3 : ℝ))) := by
  have hlog43_pos : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set c' : ℝ := (c / 2 + 1 / Real.log (4 / 3 : ℝ)) / 2
  have hc'0 : 0 < c' := by dsimp only [c']; positivity
  have hc'1 : c' < 1 / Real.log (4 / 3 : ℝ) := by
    dsimp only [c']; have hlt := (lt_div_iff₀ hlog43_pos).mp hc1
    rw [div_lt_div_iff₀ (by norm_num) hlog43_pos]
    have hrew : (c / 2 + 1 / Real.log (4 / 3 : ℝ)) * Real.log (4 / 3 : ℝ) =
        c * Real.log (4 / 3 : ℝ) / 2 + 1 := by field_simp [hlog43_pos.ne']
    linarith only [hlt, hrew]
  have hgap : 0 < 2 * c' - c := by
    dsimp only [c']; have hlt := (lt_div_iff₀ hlog43_pos).mp hc1
    have : c / 2 < 1 / Real.log (4 / 3 : ℝ) := by
      rw [div_lt_div_iff₀ (by norm_num) hlog43_pos]; linarith only [hlt]
    linarith only [this]
  obtain ⟨C_w, c_w, hCw_pos, hcw_pos, hw_tail⟩ := syr_walk_sup_and_jump_tail hc'0 hc'1
  set δ₀ : ℝ := min ((2 * c' - c) / 8) (Real.sqrt c / 8)
  have hδ₀_pos : 0 < δ₀ := lt_min (by positivity) (by positivity)
  set α_z : ℝ := Real.sqrt (c / 2) / 4
  have hαz_pos : 0 < α_z := by positivity
  set c_u : ℝ := min (c_w * α_z ^ 2) (c_w * α_z / Real.sqrt (2 * c))
  have hcu_pos : 0 < c_u := lt_min (by positivity) (by positivity)
  set μ_exp : ℝ := c_w * min (δ₀ ^ 2) (δ₀ / 2)
  have hμ_pos : 0 < μ_exp := by
    have : 0 < min (δ₀ ^ 2) (δ₀ / 2) := lt_min (sq_pos_of_pos hδ₀_pos) (by positivity)
    positivity
  set ε_v : ℝ := min ((2 * c' - c) / (4 * c')) (1 / 2)
  have hεv_pos : 0 < ε_v := lt_min (by positivity) (by norm_num)
  have hεv_le_half : ε_v ≤ 1 / 2 := min_le_right _ _
  have hεv_lt1 : ε_v < 1 := by linarith only [hεv_le_half]
  have h1m_ge_half : 1 / 2 ≤ 1 - ε_v := by linarith only [hεv_le_half]
  have h1m_pos : 0 < 1 - ε_v := by linarith only [hεv_lt1]
  have h2c'_gap : c + (2 * c' - c) / 2 ≤ 2 * c' * (1 - ε_v) := by
    have hle : ε_v ≤ (2 * c' - c) / (4 * c') := min_le_left _ _
    have hmul := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 2 * c')
    have hrew : 2 * c' * ((2 * c' - c) / (4 * c')) = (2 * c' - c) / 2 := by
      field_simp [hc'0.ne']; ring
    linarith only [hmul, hrew]
  set C_u : ℝ := 40 * C_w + 16
  have hCu_pos : 0 < C_u := by positivity
  set L_u : ℝ := max (max (max 64 (16 / c)) (max (16 / (2 * c' - c)) ((32 / (ε_v * Real.log 2) + 32 / ε_v) ^ 2)))
    (max (((12 / Real.log 2 + 8) / α_z) ^ 4) ((24 / μ_exp) ^ 4 + 64))
  refine ⟨C_u, c_u, ⌈Real.exp L_u⌉₊ + 16, hCu_pos, hcu_pos, by omega, fun {X} hX {r} hr1 => ?_⟩
  intro k
  have hX16 : 16 ≤ X := by omega
  have hX1 : 1 ≤ X := by omega
  have hXpos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
  set L : ℝ := Real.log (X : ℝ)
  have hL_ge : L_u ≤ L := by
    have h1 : Real.exp L_u ≤ (X : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast (show ⌈Real.exp L_u⌉₊ ≤ X by omega))
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at h2
  have hL64 : 64 ≤ L := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hL_ge
  have hL_pos : 0 < L := by linarith only [hL64]
  have hrtL_pos : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL_pos
  have hk_ge_half : (c / 2) * L ≤ (k : ℝ) := by
    have hcL16 : 16 ≤ c * L := by
      have h1 : 16 / c ≤ L := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hL_ge
      linarith only [(div_le_iff₀ hc0).mp h1]
    have hlt := Nat.lt_floor_add_one (c * L)
    dsimp only [k]; linarith only [hlt, hcL16]
  have hk_le : (k : ℝ) ≤ c * L := Nat.floor_le (by positivity)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith only [hk_ge_half, mul_pos (by positivity : (0 : ℝ) < c / 2) hL_pos]
  -- Shell cutoff `K₂ := ⌈3 * log L / log 2⌉₊ + 4` so `1 / 2^K₂ ≤ L^(-3)`!
  set K₂ : ℕ := ⌈3 * Real.log L / Real.log 2⌉₊ + 4
  have hlogL_le_rtL : Real.log L ≤ 2 * Real.sqrt L := by
    have h1 := Real.log_le_sub_one_of_pos hrtL_pos
    have h2 : Real.log L = 2 * Real.log (Real.sqrt L) := by
      rw [Real.log_sqrt hL_pos.le]; ring
    linarith only [h1, h2]
  have hK2_le_rtL : (K₂ : ℝ) ≤ (6 / Real.log 2 + 5) * Real.sqrt L := by
    have hlogL_nn : 0 ≤ Real.log L := Real.log_nonneg (by linarith only [hL64])
    have h1 : (K₂ : ℝ) ≤ 3 * Real.log L / Real.log 2 + 5 := by
      dsimp only [K₂]; push_cast
      linarith only [Nat.ceil_lt_add_one (div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hlogL_nn) hlog2_pos.le)]
    have h2 : 3 * Real.log L / Real.log 2 ≤ (6 / Real.log 2) * Real.sqrt L := by
      have := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlogL_le_rtL (by norm_num : (0 : ℝ) ≤ 3)) hlog2_pos.le
      linarith only [this, show 3 * (2 * Real.sqrt L) / Real.log 2 = (6 / Real.log 2) * Real.sqrt L by ring]
    have hrt1 : 1 ≤ Real.sqrt L := by
      have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ L by linarith only [hL64]); rwa [Real.sqrt_one] at this
    linarith only [h1, h2, hrt1]
  have h2K2_le : 1 / (2 : ℝ) ^ K₂ ≤ L ^ (-(3 : ℝ)) := by
    have h1 : 3 * Real.log L ≤ (K₂ : ℝ) * Real.log 2 := by
      have hceil : 3 * Real.log L / Real.log 2 ≤ (K₂ : ℝ) :=
        le_trans (Nat.le_ceil _) (by exact_mod_cast (show ⌈3 * Real.log L / Real.log 2⌉₊ ≤ K₂ by omega))
      linarith only [(div_le_iff₀ hlog2_pos).mp hceil]
    have h2 : L ^ (3 : ℕ) ≤ (2 : ℝ) ^ K₂ := by
      have hexp := Real.exp_le_exp.mpr h1
      rw [show (3 : ℝ) * Real.log L = ((3 : ℕ) : ℝ) * Real.log L by norm_num, ← Real.log_pow,
        ← Real.log_pow, Real.exp_log (pow_pos hL_pos 3), Real.exp_log (by positivity)] at hexp
      exact hexp
    rw [Real.rpow_neg hL_pos.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, one_div]
    exact inv_anti₀ (pow_pos hL_pos 3) h2
  have hK2_log_small : ((K₂ : ℝ) + 2) * Real.log 2 ≤ ε_v * L := by
    have hrt_big : 32 / (ε_v * Real.log 2) + 32 / ε_v ≤ Real.sqrt L := by
      have h1 : (32 / (ε_v * Real.log 2) + 32 / ε_v) ^ 2 ≤ L :=
        le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_trans (le_max_left _ _) hL_ge)
      have := Real.sqrt_le_sqrt h1; rwa [Real.sqrt_sq (by positivity)] at this
    have hlog2_lt1 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith only [this]
    have hrt1 : 1 ≤ Real.sqrt L := by
      have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ L by linarith only [hL64]); rwa [Real.sqrt_one] at this
    have hK2_mul : ((K₂ : ℝ) + 2) * Real.log 2 ≤ (6 + 7 * Real.log 2) * Real.sqrt L := by
      have h1 : (K₂ : ℝ) + 2 ≤ (6 / Real.log 2 + 7) * Real.sqrt L := by linarith only [hK2_le_rtL, hrt1]
      have h2 := mul_le_mul_of_nonneg_right h1 hlog2_pos.le
      have hrew : (6 / Real.log 2 + 7) * Real.sqrt L * Real.log 2 = (6 + 7 * Real.log 2) * Real.sqrt L := by
        field_simp [hlog2_pos.ne']
      linarith only [h2, hrew]
    have h13 : (6 + 7 * Real.log 2) ≤ ε_v * Real.sqrt L := by
      have h32 : 32 / ε_v ≤ Real.sqrt L := by linarith only [hrt_big, div_pos (by norm_num : (0 : ℝ) < 32) (mul_pos hεv_pos hlog2_pos)]
      have := (div_le_iff₀ hεv_pos).mp h32
      linarith only [this, hlog2_lt1]
    have hmul := mul_le_mul_of_nonneg_right h13 hrtL_pos.le
    have hsq := Real.mul_self_sqrt hL_pos.le
    rw [mul_assoc, hsq] at hmul
    linarith only [hK2_mul, hmul]
  -- If `r` exceeds the deterministic max `√k + 1`, the event is EMPTY!
  -- Actually `compMaxDev k n ≤ k / 2`, so for `(r : ℝ) * √(k / 4) > k / 2`, i.e., `(r : ℝ) > √k`, prob = 0!
  by_cases hr_big : Real.sqrt (k : ℝ) < (r : ℝ)
  · have hemp : (Finset.Icc 1 X).filter (fun n => (r : ℝ) * Real.sqrt ((k : ℝ) / 4) ≤ compMaxDev k n) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro n _ hge
      have hdev_le : compMaxDev k n ≤ (k : ℝ) / 2 := by
        unfold compMaxDev
        refine Finset.sup'_le _ _ fun j hj => ?_
        have hjk : j ≤ k := (Finset.mem_Icc.mp hj).2
        have ho_le : (compOddCount j n : ℝ) ≤ (j : ℝ) := by
          rw [← parityOddCount_compParityVec le_rfl]
          exact_mod_cast parityOddCount_le le_rfl (compParityVec j n)
        have hj_le : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast hjk
        rw [abs_le]; constructor <;> linarith only [ho_le, hj_le, Nat.cast_nonneg (α := ℝ) (compOddCount j n)]
      have hlt : (k : ℝ) / 2 < (r : ℝ) * Real.sqrt ((k : ℝ) / 4) := by
        have hrt4 : Real.sqrt ((k : ℝ) / 4) = Real.sqrt (k : ℝ) / 2 := by
          rw [Real.sqrt_div (Nat.cast_nonneg k), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [hrt4]
        have hsq := Real.mul_self_sqrt (Nat.cast_nonneg k)
        have hmul := mul_lt_mul_of_pos_right hr_big (Real.sqrt_pos.mpr hk_pos)
        linarith only [hsq, hmul]
      linarith only [hge, hdev_le, hlt]
    unfold probIcc
    rw [show @Finset.filter ℕ (fun n => (r : ℝ) * Real.sqrt ((k : ℝ) / 4) ≤ compMaxDev k n)
        (fun a => Classical.propDecidable _) (Finset.Icc 1 X) =
        (Finset.Icc 1 X).filter (fun n => (r : ℝ) * Real.sqrt ((k : ℝ) / 4) ≤ compMaxDev k n) by ext n; simp,
      hemp, Finset.card_empty, Nat.cast_zero, zero_div]
    exact mul_nonneg hCu_pos.le (add_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hL_pos.le _))
  · push Not at hr_big
    -- Now `1 ≤ r ≤ √k`! Choose `z := min (α_z * r) (δ₀ * √L)`!
    set z : ℝ := min (α_z * (r : ℝ)) (δ₀ * Real.sqrt L)
    have hz_pos : 0 < z := lt_min (mul_pos hαz_pos (Nat.cast_pos.mpr hr1)) (mul_pos hδ₀_pos hrtL_pos)
    let Bad : ℕ → Prop := fun n => (r : ℝ) * Real.sqrt ((k : ℝ) / 4) ≤ compMaxDev k n
    -- Shell-by-shell bound for every `v < K₂`:
    have hshell : ∀ v ∈ Finset.range K₂, probOddIcc (X / 2 ^ v) (fun N => Bad (2 ^ v * N)) ≤
        C_w * (Real.exp (-c_u * ((r : ℝ) ^ 2)) + 9 * L ^ (-(3 : ℝ))) := by
      intro v hv
      have hvlt : v < K₂ := Finset.mem_range.mp hv
      set Yv : ℕ := X / 2 ^ v
      have h2v_le : (2 : ℝ) ^ v * 8 ≤ (X : ℝ) := by
        have h1 : ((v : ℝ) + 3) * Real.log 2 ≤ L := by
          have hvle : (v : ℝ) + 3 ≤ (K₂ : ℝ) + 2 := by exact_mod_cast (show v + 3 ≤ K₂ + 2 by omega)
          have h2 := mul_le_mul_of_nonneg_right hvle hlog2_pos.le
          have h3 : ε_v * L ≤ L := mul_le_of_le_one_left hL_pos.le hεv_lt1.le
          linarith only [h2, hK2_log_small, h3]
        have hexp := Real.exp_le_exp.mpr h1
        rw [add_mul, Real.exp_add, ← Real.log_pow, Real.exp_log (by positivity),
          show (3 : ℝ) * Real.log 2 = Real.log 8 by rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num,
          Real.exp_log (by norm_num), Real.exp_log hXpos] at hexp
        exact hexp
      have hYv4 : 4 ≤ Yv := by
        have hnat : 2 ^ v * 8 ≤ X := by exact_mod_cast h2v_le
        have := (Nat.le_div_iff_mul_le (Nat.two_pow_pos v)).mpr (show 4 * 2 ^ v ≤ X by nlinarith only [hnat])
        exact this
      have hYv_ge : (X : ℝ) / (2 * (2 : ℝ) ^ v) ≤ (Yv : ℝ) := by
        have hnat : X ≤ 2 * Yv * 2 ^ v := by
          have hlt := Nat.lt_div_mul_add (a := X) (b := 2 ^ v) (Nat.two_pow_pos v)
          have h2 : X / 2 ^ v + 1 ≤ 2 * (X / 2 ^ v) := by omega
          have h3 := Nat.mul_le_mul_right (2 ^ v) h2
          rw [Nat.add_one_mul] at h3
          exact le_trans (le_of_lt hlt) h3
        rw [div_le_iff₀ (by positivity)]
        have hR : (X : ℝ) ≤ 2 * (Yv : ℝ) * (2 : ℝ) ^ v := by exact_mod_cast hnat
        linarith only [hR]
      set Lv : ℝ := Real.log (Yv : ℝ)
      have hLv_ge : (1 - ε_v) * L ≤ Lv := by
        have h1 := Real.log_le_log (by positivity) hYv_ge
        rw [Real.log_div hXpos.ne' (by positivity), Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h1
        have hv2 : ((v : ℝ) + 1) * Real.log 2 ≤ ε_v * L := by
          have hle : (v : ℝ) + 1 ≤ (K₂ : ℝ) + 2 := by exact_mod_cast (show v + 1 ≤ K₂ + 2 by omega)
          exact le_trans (mul_le_mul_of_nonneg_right hle hlog2_pos.le) hK2_log_small
        linarith only [h1, hv2]
      have hLv_ge_half : L / 2 ≤ Lv := by
        have := mul_le_mul_of_nonneg_right h1m_ge_half hL_pos.le
        linarith only [this, hLv_ge]
      have hLv_pos : 0 < Lv := mul_pos h1m_pos hL_pos |>.trans_le hLv_ge
      have hLv_le : Lv ≤ L := Real.log_le_log (by exact_mod_cast (show 0 < Yv by omega))
        (by exact_mod_cast Nat.div_le_self X (2 ^ v))
      set m : ℕ := ⌊c' * Lv⌋₊
      have hshell_v : probOddIcc Yv (fun N => Bad (2 ^ v * N)) ≤
          C_w * (Real.exp (-c_w * min (z ^ 2) (z * Real.sqrt Lv)) + Lv ^ (-(3 : ℝ))) := by
        refine le_trans (probOddIcc_mono Yv fun N hN hBad => ?_) (hw_tail (by omega : 2 ≤ Yv) hz_pos)
        have hoddN : N % 2 = 1 := Nat.odd_iff.mp (Finset.mem_filter.mp hN).2
        by_contra hnone; push Not at hnone
        rcases hnone with ⟨hw_ok, hjmp_ok⟩
        have hsum_ge : k ≤ v + (syracuseVals m N).sum := by
          have hm_ge : c' * Lv - 1 ≤ (m : ℝ) := by linarith only [Nat.lt_floor_add_one (c' * Lv)]
          have hwm := abs_le.mp (le_of_lt (hw_ok m le_rfl))
          have h2m_ge : 2 * c' * (1 - ε_v) * L - 2 ≤ 2 * (m : ℝ) := by
            have hmul := mul_le_mul_of_nonneg_left hLv_ge (by positivity : (0 : ℝ) ≤ 2 * c')
            linarith only [hm_ge, hmul]
          have hz_le_gap : z * Real.sqrt Lv ≤ (2 * c' - c) / 8 * L := by
            have hz1 : z ≤ δ₀ * Real.sqrt L := min_le_right _ _
            have hz2 : δ₀ ≤ (2 * c' - c) / 8 := min_le_left _ _
            have hrt_le : Real.sqrt Lv ≤ Real.sqrt L := Real.sqrt_le_sqrt hLv_le
            have h1 : z * Real.sqrt Lv ≤ δ₀ * Real.sqrt L * Real.sqrt L :=
              mul_le_mul hz1 hrt_le (Real.sqrt_nonneg Lv) (by positivity)
            have hsq := Real.mul_self_sqrt hL_pos.le
            have h2 : δ₀ * (Real.sqrt L * Real.sqrt L) ≤ (2 * c' - c) / 8 * L := by
              rw [hsq]; exact mul_le_mul_of_nonneg_right hz2 hL_pos.le
            linarith only [h1, h2]
          have hL_gap : 16 ≤ (2 * c' - c) * L := by
            have h1 : 16 / (2 * c' - c) ≤ L := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)) hL_ge
            linarith only [(div_le_iff₀ hgap).mp h1]
          have h2c'_gap_L : (c + (2 * c' - c) / 2) * L ≤ 2 * c' * (1 - ε_v) * L :=
            mul_le_mul_of_nonneg_right h2c'_gap hL_pos.le
          have hR : (k : ℝ) ≤ ((syracuseVals m N).sum : ℝ) := by
            linarith only [hk_le, h2m_ge, h2c'_gap_L, hwm.2, hz_le_gap, hL_gap]
          have hnat : k ≤ (syracuseVals m N).sum := by exact_mod_cast hR
          omega
        have hmax_lt : compMaxDev k (2 ^ v * N) < (r : ℝ) * Real.sqrt ((k : ℝ) / 4) := by
          unfold compMaxDev
          obtain ⟨j, hjIcc, hjeq⟩ := Finset.exists_mem_eq_sup' (s := Finset.Icc 0 k) ⟨0, by simp⟩
            (fun j => |(compOddCount j (2 ^ v * N) : ℝ) - (j : ℝ) / 2|)
          rw [hjeq]
          have hjk : j ≤ k := (Finset.mem_Icc.mp hjIcc).2
          have hdev := compOddCount_two_pow_mul_dev_le hoddN (B₁ := z * Real.sqrt Lv) (B₂ := z * Real.sqrt Lv)
            (by positivity) (by positivity)
            (fun s hs => le_of_lt (hw_ok s hs)) (fun s hs => le_of_lt (hjmp_ok s hs)) (le_trans hjk hsum_ge)
          have h2eq : |2 * (compOddCount j (2 ^ v * N) : ℝ) - (j : ℝ)| =
              2 * |(compOddCount j (2 ^ v * N) : ℝ) - (j : ℝ) / 2| := by
            rw [show 2 * (compOddCount j (2 ^ v * N) : ℝ) - (j : ℝ) =
              2 * ((compOddCount j (2 ^ v * N) : ℝ) - (j : ℝ) / 2) by ring, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          rw [h2eq] at hdev
          have hrt4 : Real.sqrt ((k : ℝ) / 4) = Real.sqrt (k : ℝ) / 2 := by
            rw [Real.sqrt_div (Nat.cast_nonneg k), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          rw [hrt4]
          have hv_lt : (v : ℝ) + 2 < (r : ℝ) * Real.sqrt (k : ℝ) / 4 := by
            have hvK : (v : ℝ) + 2 ≤ (K₂ : ℝ) + 2 := by exact_mod_cast (show v + 2 ≤ K₂ + 2 by omega)
            have hlogL_4 : Real.log L ≤ 4 * Real.sqrt (Real.sqrt L) := by
              have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hrtL_pos)
              have h2 : Real.log L = 4 * Real.log (Real.sqrt (Real.sqrt L)) := by
                rw [Real.log_sqrt hrtL_pos.le, Real.log_sqrt hL_pos.le]; ring
              linarith only [h1, h2]
            have hrk_ge : 4 * α_z * Real.sqrt L ≤ (r : ℝ) * Real.sqrt (k : ℝ) := by
              have hr1R : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
              have hrtk : Real.sqrt (c / 2) * Real.sqrt L ≤ Real.sqrt (k : ℝ) := by
                rw [← Real.sqrt_mul (by positivity)]; exact Real.sqrt_le_sqrt hk_ge_half
              have h1 := mul_le_mul hr1R hrtk (by positivity) (by positivity)
              dsimp only [α_z]; linarith only [h1]
            have hrt4_ge1 : 1 ≤ Real.sqrt (Real.sqrt L) := by
              have h1 : 1 ≤ Real.sqrt L := by
                have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ L by linarith only [hL64]); rwa [Real.sqrt_one] at this
              have := Real.sqrt_le_sqrt h1; rwa [Real.sqrt_one] at this
            have hK2_4 : (K₂ : ℝ) + 2 ≤ (12 / Real.log 2 + 7) * Real.sqrt (Real.sqrt L) := by
              have hlogL_nn : 0 ≤ Real.log L := Real.log_nonneg (by linarith only [hL64])
              have h1 : (K₂ : ℝ) + 2 ≤ 3 * Real.log L / Real.log 2 + 7 := by
                dsimp only [K₂]; push_cast
                linarith only [Nat.ceil_lt_add_one (div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hlogL_nn) hlog2_pos.le)]
              have h2 : 3 * Real.log L / Real.log 2 ≤ (12 / Real.log 2) * Real.sqrt (Real.sqrt L) := by
                have := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlogL_4 (by norm_num : (0 : ℝ) ≤ 3)) hlog2_pos.le
                linarith only [this, show 3 * (4 * Real.sqrt (Real.sqrt L)) / Real.log 2 = (12 / Real.log 2) * Real.sqrt (Real.sqrt L) by ring]
              linarith only [h1, h2, hrt4_ge1]
            have hrt4_big : (12 / Real.log 2 + 8) / α_z ≤ Real.sqrt (Real.sqrt L) := by
              have hpow4 : ((12 / Real.log 2 + 8) / α_z) ^ 4 ≤ L :=
                le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL_ge
              have hsq1 : ((12 / Real.log 2 + 8) / α_z) ^ 2 ≤ Real.sqrt L := by
                have := Real.sqrt_le_sqrt hpow4
                rw [show ((12 / Real.log 2 + 8) / α_z) ^ 4 = (((12 / Real.log 2 + 8) / α_z) ^ 2) ^ 2 by ring,
                  Real.sqrt_sq (by positivity)] at this
                exact this
              have hsq2 := Real.sqrt_le_sqrt hsq1
              rwa [Real.sqrt_sq (by positivity)] at hsq2
            have hlt_α : (12 / Real.log 2 + 7) * Real.sqrt (Real.sqrt L) < α_z * Real.sqrt L := by
              have hmul := (div_le_iff₀ hαz_pos).mp hrt4_big
              have h1 : (12 / Real.log 2 + 8) * Real.sqrt (Real.sqrt L) ≤
                  α_z * (Real.sqrt (Real.sqrt L) * Real.sqrt (Real.sqrt L)) := by
                have := mul_le_mul_of_nonneg_right hmul (Real.sqrt_nonneg (Real.sqrt L))
                linarith only [this, show α_z * (Real.sqrt (Real.sqrt L) * Real.sqrt (Real.sqrt L)) =
                  Real.sqrt (Real.sqrt L) * α_z * Real.sqrt (Real.sqrt L) by ring]
              have hsq := Real.mul_self_sqrt hrtL_pos.le
              rw [hsq] at h1
              have hrt4_pos : 0 < Real.sqrt (Real.sqrt L) := Real.sqrt_pos.mpr hrtL_pos
              linarith only [h1, hrt4_pos]
            linarith only [hvK, hK2_4, hlt_α, hrk_ge]
          have h2z_lt : 2 * z * Real.sqrt Lv ≤ (r : ℝ) * Real.sqrt (k : ℝ) / 2 := by
            have hz_le : z ≤ α_z * (r : ℝ) := min_le_left _ _
            have hrt_le : Real.sqrt Lv ≤ Real.sqrt L := Real.sqrt_le_sqrt hLv_le
            have h1 : 2 * z * Real.sqrt Lv ≤ 2 * (α_z * (r : ℝ)) * Real.sqrt L :=
              mul_le_mul (mul_le_mul_of_nonneg_left hz_le (by norm_num)) hrt_le (Real.sqrt_nonneg Lv) (by positivity)
            have hrtk : Real.sqrt (c / 2) * Real.sqrt L ≤ Real.sqrt (k : ℝ) := by
              rw [← Real.sqrt_mul (by positivity)]; exact Real.sqrt_le_sqrt hk_ge_half
            have h2 : 2 * (α_z * (r : ℝ)) * Real.sqrt L = (r : ℝ) * (Real.sqrt (c / 2) * Real.sqrt L) / 2 := by
              dsimp only [α_z]; ring
            have h3 := mul_le_mul_of_nonneg_left hrtk (Nat.cast_nonneg (α := ℝ) r)
            linarith only [h1, h2, h3]
          linarith only [hdev, hv_lt, h2z_lt]
        linarith only [hBad, hmax_lt]
      -- Uniform bound on `hshell_v`'s RHS independent of `v`:
      have hLv_pow : Lv ^ (-(3 : ℝ)) ≤ 8 * L ^ (-(3 : ℝ)) := by
        rw [Real.rpow_neg hLv_pos.le, Real.rpow_neg hL_pos.le,
          show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_natCast]
        have hcube : (L / 2) ^ 3 ≤ Lv ^ 3 := pow_le_pow_left₀ (by positivity) hLv_ge_half 3
        have hinv := inv_anti₀ (by positivity : (0 : ℝ) < (L / 2) ^ 3) hcube
        have hrew : ((L / 2) ^ 3)⁻¹ = 8 * (L ^ 3)⁻¹ := by
          rw [div_pow, show (2 : ℝ) ^ 3 = 8 by norm_num, inv_div]; ring
        linarith only [hinv, hrew]
      have hexp_unif : Real.exp (-c_w * min (z ^ 2) (z * Real.sqrt Lv)) ≤
          Real.exp (-c_u * ((r : ℝ) ^ 2)) + L ^ (-(3 : ℝ)) := by
        by_cases hcase : α_z * (r : ℝ) ≤ δ₀ * Real.sqrt L
        · have hz_eq : z = α_z * (r : ℝ) := min_eq_left hcase
          have hmin_ge : c_u * (r : ℝ) ^ 2 ≤ c_w * min (z ^ 2) (z * Real.sqrt Lv) := by
            rw [mul_min_of_nonneg _ _ hcw_pos.le]
            refine le_min ?_ ?_
            · rw [hz_eq, mul_pow]
              have hcu1 : c_u ≤ c_w * α_z ^ 2 := min_le_left _ _
              have h1 := mul_le_mul_of_nonneg_right hcu1 (sq_nonneg (r : ℝ))
              linarith only [h1, show c_w * α_z ^ 2 * (r : ℝ) ^ 2 = c_w * (α_z ^ 2 * (r : ℝ) ^ 2) by ring]
            · rw [hz_eq]
              have hcu2 : c_u ≤ c_w * α_z / Real.sqrt (2 * c) := min_le_right _ _
              have hr_le_rt : (r : ℝ) ≤ Real.sqrt (2 * c) * Real.sqrt (L / 2) := by
                have h1 : (r : ℝ) ≤ Real.sqrt (c * L) := le_trans hr_big (Real.sqrt_le_sqrt hk_le)
                have h2 : c * L = (2 * c) * (L / 2) := by ring
                rwa [h2, Real.sqrt_mul (by positivity)] at h1
              have hdiv : (r : ℝ) / Real.sqrt (2 * c) ≤ Real.sqrt Lv :=
                le_trans ((div_le_iff₀ (Real.sqrt_pos.mpr (by positivity))).mpr (by linarith only [hr_le_rt]))
                  (Real.sqrt_le_sqrt hLv_ge_half)
              have h1 := mul_le_mul_of_nonneg_right hcu2 (sq_nonneg (r : ℝ))
              have h2 : (c_w * α_z / Real.sqrt (2 * c)) * (r : ℝ) ^ 2 =
                  c_w * (α_z * (r : ℝ)) * ((r : ℝ) / Real.sqrt (2 * c)) := by ring
              have h3 := mul_le_mul_of_nonneg_left hdiv (by positivity : (0 : ℝ) ≤ c_w * (α_z * (r : ℝ)))
              linarith only [h1, h2, h3, show c_w * (α_z * (r : ℝ)) * Real.sqrt Lv =
                c_w * (α_z * (r : ℝ) * Real.sqrt Lv) by ring]
          have h1 : Real.exp (-c_w * min (z ^ 2) (z * Real.sqrt Lv)) ≤ Real.exp (-c_u * (r : ℝ) ^ 2) := by
            apply Real.exp_le_exp.mpr; linarith only [hmin_ge]
          linarith only [h1, Real.rpow_nonneg hL_pos.le (-(3 : ℝ))]
        · have hz_eq : z = δ₀ * Real.sqrt L := min_eq_right (le_of_not_ge hcase)
          have hmin_ge : μ_exp * L ≤ c_w * min (z ^ 2) (z * Real.sqrt Lv) := by
            rw [mul_min_of_nonneg _ _ hcw_pos.le]
            refine le_min ?_ ?_
            · rw [hz_eq, mul_pow, Real.sq_sqrt hL_pos.le]
              have h1 : μ_exp ≤ c_w * δ₀ ^ 2 := mul_le_mul_of_nonneg_left (min_le_left _ _) hcw_pos.le
              have h2 := mul_le_mul_of_nonneg_right h1 hL_pos.le
              linarith only [h2, show c_w * δ₀ ^ 2 * L = c_w * (δ₀ ^ 2 * L) by ring]
            · rw [hz_eq]
              have hrt_prod : L / 2 ≤ Real.sqrt L * Real.sqrt Lv := by
                have h1 : Real.sqrt (L / 2) ≤ Real.sqrt Lv := Real.sqrt_le_sqrt hLv_ge_half
                have h2 : Real.sqrt L * Real.sqrt (L / 2) ≤ Real.sqrt L * Real.sqrt Lv :=
                  mul_le_mul_of_nonneg_left h1 hrtL_pos.le
                have h3 : L / 2 ≤ Real.sqrt L * Real.sqrt (L / 2) := by
                  rw [← Real.sqrt_mul hL_pos.le]
                  have hsq : (L / 2) ^ 2 ≤ L * (L / 2) := by nlinarith only [hL_pos]
                  have h4 := Real.sqrt_le_sqrt hsq
                  rwa [Real.sqrt_sq (by positivity)] at h4
                exact le_trans h3 h2
              have h1 : μ_exp ≤ c_w * (δ₀ / 2) := mul_le_mul_of_nonneg_left (min_le_right _ _) hcw_pos.le
              have h2 := mul_le_mul_of_nonneg_right h1 hL_pos.le
              have h3 := mul_le_mul_of_nonneg_left hrt_prod (by positivity : (0 : ℝ) ≤ c_w * δ₀)
              linarith only [h2, h3, show c_w * (δ₀ / 2) * L = c_w * δ₀ * (L / 2) by ring,
                show c_w * δ₀ * (Real.sqrt L * Real.sqrt Lv) = c_w * (δ₀ * Real.sqrt L * Real.sqrt Lv) by ring]
          have hexp_L : Real.exp (-(μ_exp * L)) ≤ L ^ (-(3 : ℝ)) := by
            have hL_μ : (4 / μ_exp) ^ 4 ≤ L := by
              have h1 : (24 / μ_exp) ^ 4 ≤ L := by
                have := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL_ge; linarith only [this]
              have h2 : 4 / μ_exp ≤ 24 / μ_exp := div_le_div_of_nonneg_right (by norm_num) hμ_pos.le
              exact le_trans (pow_le_pow_left₀ (by positivity) h2 4) h1
            have hu_exp : (μ_exp * L / 4) ^ 4 ≤ Real.exp (μ_exp * L) := by
              have h1 : μ_exp * L / 4 ≤ Real.exp (μ_exp * L / 4) := by
                linarith only [Real.add_one_le_exp (μ_exp * L / 4)]
              have h2 := pow_le_pow_left₀ (by positivity) h1 4
              have hpow : (Real.exp (μ_exp * L / 4)) ^ 4 = Real.exp (μ_exp * L) := by
                rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
              rwa [hpow] at h2
            have hL3_le : L ^ 3 ≤ (μ_exp * L / 4) ^ 4 := by
              have h1 : 1 ≤ (μ_exp / 4) ^ 4 * L := by
                have h2 := mul_le_mul_of_nonneg_left hL_μ (by positivity : (0 : ℝ) ≤ (μ_exp / 4) ^ 4)
                have h3 : (μ_exp / 4) ^ 4 * (4 / μ_exp) ^ 4 = 1 := by
                  rw [← mul_pow]; field_simp [hμ_pos.ne']
                linarith only [h2, h3]
              have h2 := mul_le_mul_of_nonneg_right h1 (pow_nonneg hL_pos.le 3)
              linarith only [h2, show (μ_exp / 4) ^ 4 * L * L ^ 3 = (μ_exp * L / 4) ^ 4 by ring]
            rw [Real.exp_neg, Real.rpow_neg hL_pos.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
            exact inv_anti₀ (pow_pos hL_pos 3) (le_trans hL3_le hu_exp)
          have h1 : Real.exp (-c_w * min (z ^ 2) (z * Real.sqrt Lv)) ≤ Real.exp (-(μ_exp * L)) := by
            apply Real.exp_le_exp.mpr; linarith only [hmin_ge]
          linarith only [h1, hexp_L, (Real.exp_pos (-c_u * (r : ℝ) ^ 2)).le]
      exact le_trans hshell_v (mul_le_mul_of_nonneg_left (by linarith only [hexp_unif, hLv_pow]) hCw_pos.le)
    -- Lift from dyadic shells `v < K₂` to `probIcc X Bad`:
    have hB_nn : 0 ≤ C_w * (Real.exp (-c_u * ((r : ℝ) ^ 2)) + 9 * L ^ (-(3 : ℝ))) :=
      mul_nonneg hCw_pos.le (add_nonneg (Real.exp_pos _).le (mul_nonneg (by norm_num) (Real.rpow_nonneg hL_pos.le _)))
    have hlift := probIcc_le_of_oddIcc_shells_fc X K₂ hX1 Bad hB_nn hshell
    have hfin : C_w * (Real.exp (-c_u * ((r : ℝ) ^ 2)) + 9 * L ^ (-(3 : ℝ))) + 1 / (2 : ℝ) ^ K₂ ≤
        C_u * (Real.exp (-c_u * ((r : ℝ) ^ 2)) + L ^ (-(3 : ℝ))) := by
      have hexp_nn : 0 ≤ Real.exp (-c_u * ((r : ℝ) ^ 2)) := (Real.exp_pos _).le
      have hL3_nn : 0 ≤ L ^ (-(3 : ℝ)) := Real.rpow_nonneg hL_pos.le _
      dsimp only [C_u]
      nlinarith only [h2K2_le, hCw_pos, hexp_nn, hL3_nn]
    exact le_trans hlift hfin

/-- **Theorem 4.6 (`compressed_doob_L2_maximal_Icc`) — Unconditional `4.82×`-Past-Terras Collatz
Doob Maximal `L^2` Inequality (`0 < c < 2 / log(4 / 3)`)**:
for EVERY `0 < c < 2 / Real.log (4 / 3)` and EVERY `ε > 0`, eventually for all `X`
(with `k := ⌊c * Real.log (X : ℝ)⌋₊`):
`(∑ n ∈ Finset.Icc 1 X, (compMaxDev k n) ^ 2) / (X : ℝ) ≤ (4 + ε) * ((k : ℝ) / 4)`.
Combines `compressed_azuma_hoeffding_maximal_Icc` on a finite bulk grid `[0, R]` with
`compressed_max_dev_uniform_tail` on the unbounded tail `(R, √k]`. -/
theorem compressed_doob_L2_maximal_Icc {c : ℝ} (hc0 : 0 < c)
    (hc1 : c < 2 / Real.log (4 / 3 : ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ X₀ : ℕ, ∀ {X : ℕ}, X₀ ≤ X →
      let k := ⌊c * Real.log (X : ℝ)⌋₊
      (∑ n ∈ Finset.Icc 1 X, (compMaxDev k n) ^ 2) / (X : ℝ) ≤ (4 + ε) * ((k : ℝ) / 4) := by
  obtain ⟨C_u, c_u, X_u, hCu_pos, hcu_pos, hXu16, htail⟩ := compressed_max_dev_uniform_tail hc0 hc1
  -- Cutoff `R ≥ 2` so the Gaussian tail `C_u * 12 / (c_u^2 * (R - 1)) ≤ ε / 4`:
  set R : ℕ := max 2 (⌈48 * C_u / (c_u ^ 2 * ε)⌉₊ + 2)
  have hR2 : 2 ≤ R := le_max_left _ _
  have hRm1_pos : (0 : ℝ) < (R : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR2
    linarith only [this]
  have htail_R : C_u * (12 / (c_u ^ 2 * ((R : ℝ) - 1))) ≤ ε / 4 := by
    have hceil : 48 * C_u / (c_u ^ 2 * ε) ≤ (R : ℝ) - 1 := by
      have h1 : ⌈48 * C_u / (c_u ^ 2 * ε)⌉₊ + 1 ≤ R - 1 := by omega
      have h2 : (⌈48 * C_u / (c_u ^ 2 * ε)⌉₊ : ℝ) ≤ (R : ℝ) - 1 := by
        have hnat : (⌈48 * C_u / (c_u ^ 2 * ε)⌉₊ : ℝ) + 1 ≤ (R : ℝ) := by exact_mod_cast (show ⌈48 * C_u / (c_u ^ 2 * ε)⌉₊ + 1 ≤ R by omega)
        linarith only [hnat]
      exact le_trans (Nat.le_ceil _) h2
    have hmul := (div_le_iff₀ (by positivity : 0 < c_u ^ 2 * ε)).mp hceil
    rw [show C_u * (12 / (c_u ^ 2 * ((R : ℝ) - 1))) = (12 * C_u) / (c_u ^ 2 * ((R : ℝ) - 1)) by ring,
      div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [hmul, show ε * (c_u ^ 2 * ((R : ℝ) - 1)) = ((R : ℝ) - 1) * (c_u ^ 2 * ε) by ring]
  -- Bulk grid `M ≥ 2` (`h := R / M`) so `h^2 + 4 * exp(R * h + h^2 / 2) ≤ 4 + ε / 2`:
  set ε₁ : ℝ := min ε 1
  have hε₁_pos : 0 < ε₁ := lt_min hε one_pos
  have hε₁_le_ε : ε₁ ≤ ε := min_le_left _ _
  have hε₁_le_1 : ε₁ ≤ 1 := min_le_right _ _
  set M : ℕ := max 2 (⌈32 * ((R : ℝ) + 1) ^ 2 / ε₁⌉₊ + 1)
  have hM2 : 2 ≤ M := le_max_left _ _
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  set h : ℝ := (R : ℝ) / (M : ℝ)
  have hh_pos : 0 < h := div_pos (by exact_mod_cast (show 0 < R by omega)) hMpos
  have hbulk_const : h ^ 2 + 4 * Real.exp ((R : ℝ) * h + h ^ 2 / 2) ≤ 4 + ε / 2 := by
    have hM_ge : 32 * ((R : ℝ) + 1) ^ 2 / ε₁ ≤ (M : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast (show ⌈32 * ((R : ℝ) + 1) ^ 2 / ε₁⌉₊ ≤ M by omega))
    have hh_le : h ≤ ε₁ / (32 * ((R : ℝ) + 1)) := by
      have hR_le : (R : ℝ) ≤ (R : ℝ) + 1 := by linarith
      have hmul := (div_le_iff₀ hε₁_pos).mp hM_ge
      rw [show h = (R : ℝ) / (M : ℝ) from rfl, div_le_div_iff₀ hMpos (by positivity)]
      have h1 : (R : ℝ) * (32 * ((R : ℝ) + 1)) ≤ 32 * ((R : ℝ) + 1) ^ 2 := by nlinarith only [hR_le]
      linarith only [h1, hmul, mul_comm (M : ℝ) ε₁]
    have hR1_ge1 : (1 : ℝ) ≤ (R : ℝ) + 1 := by linarith only [Nat.cast_nonneg (α := ℝ) R]
    have hh_le32 : h ≤ ε₁ / 32 := by
      have h1 : ε₁ / (32 * ((R : ℝ) + 1)) ≤ ε₁ / 32 :=
        div_le_div_of_nonneg_left hε₁_pos.le (by norm_num) (by linarith only [hR1_ge1])
      exact le_trans hh_le h1
    have hRh_le : (R : ℝ) * h ≤ ε₁ / 32 := by
      have h1 : (R : ℝ) * h ≤ ((R : ℝ) + 1) * (ε₁ / (32 * ((R : ℝ) + 1))) :=
        mul_le_mul (by linarith) hh_le hh_pos.le (by positivity)
      have h2 : ((R : ℝ) + 1) * (ε₁ / (32 * ((R : ℝ) + 1))) = ε₁ / 32 := by
        field_simp [(by positivity : (0 : ℝ) < (R : ℝ) + 1).ne']
      linarith only [h1, h2]
    have hh2_le : h ^ 2 ≤ ε₁ / 32 := by
      have h1 : h ≤ 1 := by linarith only [hh_le32, hε₁_le_1]
      nlinarith only [hh_pos, h1, hh_le32]
    set u : ℝ := (R : ℝ) * h + h ^ 2 / 2
    have hu_nn : 0 ≤ u := by positivity
    have hu_le : u ≤ 3 * ε₁ / 64 := by dsimp only [u]; linarith only [hRh_le, hh2_le]
    have hu_half : u ≤ 1 / 2 := by linarith only [hu_le, hε₁_le_1]
    have hexp_u : Real.exp u ≤ 1 + 2 * u := by
      have h1 : 1 - u ≤ Real.exp (-u) := by linarith only [Real.add_one_le_exp (-u)]
      rw [Real.exp_neg] at h1
      have h1mu : 0 < 1 - u := by linarith only [hu_half]
      have h2 : Real.exp u ≤ (1 - u)⁻¹ := by
        have := inv_anti₀ h1mu h1; rwa [inv_inv] at this
      have h3 : (1 - u)⁻¹ ≤ 1 + 2 * u := by
        rw [inv_le_iff_one_le_mul₀ h1mu]; nlinarith only [hu_nn, hu_half]
      exact le_trans h2 h3
    change h ^ 2 + 4 * Real.exp u ≤ 4 + ε / 2
    linarith only [hh2_le, hexp_u, hu_le, hε₁_le_ε, hε₁_pos]
  -- Finitely many thresholds `z_i = i * h` (`1 ≤ i ≤ M - 1`) via `compressed_azuma_hoeffding_maximal_Icc`:
  have hgrid : ∀ i : ℕ, 1 ≤ i → ∃ X_i : ℕ, ∀ {X : ℕ}, X_i ≤ X →
      let k := ⌊c * Real.log (X : ℝ)⌋₊
      probIcc X (fun n => ((i : ℝ) * h / 2) * Real.sqrt (k : ℝ) ≤ compMaxDev k n) ≤
        2 * Real.exp (-(((i : ℝ) * h) ^ 2 / 2)) := fun i hi => by
    obtain ⟨Xi, hXi⟩ := compressed_azuma_hoeffding_maximal_Icc hc0 hc1
      (mul_pos (Nat.cast_pos.mpr hi) hh_pos)
    exact ⟨Xi, fun hX => (hXi hX).1⟩
  have hgrid' : ∀ i : ℕ, ∃ X_i : ℕ, ∀ {X : ℕ}, X_i ≤ X →
      let k := ⌊c * Real.log (X : ℝ)⌋₊
      probIcc X (fun n => (((i + 1 : ℕ) : ℝ) * h / 2) * Real.sqrt (k : ℝ) ≤ compMaxDev k n) ≤
        2 * Real.exp (-((((i + 1 : ℕ) : ℝ) * h) ^ 2 / 2)) := fun i =>
    hgrid (i + 1) (Nat.succ_pos i)
  choose Xg hXg using hgrid'
  set X_grid : ℕ := (Finset.range M).sup Xg
  set L_req : ℝ := max (max 16 (2 / c + 2)) (Real.sqrt (4 * C_u * (2 * c + 18) / ε) + 2)
  set X₀ : ℕ := max (max X_u X_grid) (⌈Real.exp L_req⌉₊ + 16)
  refine ⟨X₀, fun {X} hX => ?_⟩
  intro k
  have hX_Xu : X_u ≤ X := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hX)
  have hX_Xg : X_grid ≤ X := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hX)
  have hX16 : 16 ≤ X := by omega
  have hX1 : 1 ≤ X := by omega
  have hXpos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
  set L : ℝ := Real.log (X : ℝ)
  have hL_ge : L_req ≤ L := by
    have h1 : Real.exp L_req ≤ (X : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast (show ⌈Real.exp L_req⌉₊ ≤ X by
        have := le_trans (le_max_right _ _) hX; omega))
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at h2
  have hL16 : 16 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL_ge
  have hL_pos : 0 < L := by linarith only [hL16]
  have hk_ge1 : 1 ≤ k := by
    have h1 : 2 / c ≤ L := by
      have := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL_ge; linarith only [this]
    have h2 : 2 ≤ c * L := by linarith only [(div_le_iff₀ hc0).mp h1]
    exact Nat.le_floor (by norm_num; linarith only [h2])
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_ge1
  have hrtk_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
  have hk_le : (k : ℝ) ≤ c * L := Nat.floor_le (by positivity)
  set U : ℕ := ⌈Real.sqrt (k : ℝ)⌉₊ + 1
  -- Normalized maximal deviation `Z n := 2 * compMaxDev k n / √k ∈ [0, √k]`:
  let Z : ℕ → ℝ := fun n => 2 * compMaxDev k n / Real.sqrt (k : ℝ)
  have hZ_nn : ∀ n, 0 ≤ Z n := fun n => by
    have hdev_nn : 0 ≤ compMaxDev k n := by
      unfold compMaxDev
      have h0 : 0 ∈ Finset.Icc 0 k := by simp
      exact le_trans (abs_nonneg _) (Finset.le_sup' (fun j => |(compOddCount j n : ℝ) - (j : ℝ) / 2|) h0)
    exact div_nonneg (mul_nonneg (by norm_num) hdev_nn) hrtk_pos.le
  have hZ_le_rtk : ∀ n, Z n ≤ Real.sqrt (k : ℝ) := fun n => by
    have hdev_le : compMaxDev k n ≤ (k : ℝ) / 2 := by
      unfold compMaxDev
      refine Finset.sup'_le _ _ fun j hj => ?_
      have hjk : j ≤ k := (Finset.mem_Icc.mp hj).2
      have ho_le : (compOddCount j n : ℝ) ≤ (j : ℝ) := by
        rw [← parityOddCount_compParityVec le_rfl]
        exact_mod_cast parityOddCount_le le_rfl (compParityVec j n)
      have hj_le : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast hjk
      rw [abs_le]; constructor <;> linarith only [ho_le, hj_le, Nat.cast_nonneg (α := ℝ) (compOddCount j n)]
    dsimp only [Z]
    rw [div_le_iff₀ hrtk_pos, Real.mul_self_sqrt hk_pos.le]
    linarith only [hdev_le]
  have hZ_sq : ∀ n, (compMaxDev k n) ^ 2 = ((k : ℝ) / 4) * (Z n) ^ 2 := fun n => by
    dsimp only [Z]
    rw [div_pow, mul_pow, Real.sq_sqrt hk_pos.le]
    field_simp [hk_pos.ne']; ring
  -- Pointwise layer-cake inequality for EVERY `n : ℕ`:
  have hpw : ∀ n : ℕ, (Z n) ^ 2 ≤
      h ^ 2 +
        ∑ i ∈ Finset.Icc 1 (M - 1),
          ((((i + 1 : ℕ) : ℝ) * h) ^ 2 - ((i : ℝ) * h) ^ 2) * (if (i : ℝ) * h ≤ Z n then (1 : ℝ) else 0) +
        ∑ r ∈ Finset.Icc R U, (2 * (r : ℝ) + 1) * (if (r : ℝ) ≤ Z n then (1 : ℝ) else 0) := by
    intro n
    set y : ℝ := min (Z n) (R : ℝ)
    have hy_nn : 0 ≤ y := le_min (hZ_nn n) (Nat.cast_nonneg R)
    have hy_le_R : y ≤ (R : ℝ) := min_le_right _ _
    have hy_le_Z : y ≤ Z n := min_le_left _ _
    -- Step A: Bulk bound `y ^ 2 ≤ h ^ 2 + ∑_{i=1}^{M-1} ...`
    have hbulk_pw : y ^ 2 ≤ h ^ 2 +
        ∑ i ∈ Finset.Icc 1 (M - 1),
          ((((i + 1 : ℕ) : ℝ) * h) ^ 2 - ((i : ℝ) * h) ^ 2) * (if (i : ℝ) * h ≤ Z n then (1 : ℝ) else 0) := by
      set m : ℕ := min (M - 1) ⌊y / h⌋₊
      have hm_le : m ≤ M - 1 := min_le_left _ _
      have hy_le_m1 : y ≤ ((m + 1 : ℕ) : ℝ) * h := by
        by_cases hfl : ⌊y / h⌋₊ ≤ M - 1
        · have hmeq : m = ⌊y / h⌋₊ := min_eq_right hfl
          rw [hmeq]
          have hlt := Nat.lt_floor_add_one (y / h)
          have hmul := (div_lt_iff₀ hh_pos).mp hlt
          push_cast; linarith only [hmul]
        · have hmeq : m = M - 1 := min_eq_left (le_of_not_ge hfl)
          rw [hmeq, show M - 1 + 1 = M by omega]
          have hMh : (M : ℝ) * h = (R : ℝ) := by dsimp only [h]; field_simp [hMpos.ne']
          linarith only [hy_le_R, hMh]
      have hterm_nn : ∀ i ∈ Finset.Icc 1 (M - 1),
          0 ≤ ((((i + 1 : ℕ) : ℝ) * h) ^ 2 - ((i : ℝ) * h) ^ 2) * (if (i : ℝ) * h ≤ Z n then (1 : ℝ) else 0) := by
        intro i _
        have hdiff : 0 ≤ (((i + 1 : ℕ) : ℝ) * h) ^ 2 - ((i : ℝ) * h) ^ 2 := by
          have h1 : (i : ℝ) * h ≤ ((i + 1 : ℕ) : ℝ) * h := by push_cast; nlinarith only [hh_pos]
          nlinarith only [h1, mul_nonneg (Nat.cast_nonneg (α := ℝ) i) hh_pos.le]
        split_ifs <;> positivity
      have hsub_Icc : Finset.Icc 1 m ⊆ Finset.Icc 1 (M - 1) := fun i hi =>
        Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1, le_trans (Finset.mem_Icc.mp hi).2 hm_le⟩
      have hsum_ge : ∑ i ∈ Finset.Icc 1 m, ((((i + 1 : ℕ) : ℝ) * h) ^ 2 - ((i : ℝ) * h) ^ 2) ≤
          ∑ i ∈ Finset.Icc 1 (M - 1),
            ((((i + 1 : ℕ) : ℝ) * h) ^ 2 - ((i : ℝ) * h) ^ 2) * (if (i : ℝ) * h ≤ Z n then (1 : ℝ) else 0) := by
        calc ∑ i ∈ Finset.Icc 1 m, ((((i + 1 : ℕ) : ℝ) * h) ^ 2 - ((i : ℝ) * h) ^ 2)
            = ∑ i ∈ Finset.Icc 1 m,
                ((((i + 1 : ℕ) : ℝ) * h) ^ 2 - ((i : ℝ) * h) ^ 2) * (if (i : ℝ) * h ≤ Z n then (1 : ℝ) else 0) := by
                refine Finset.sum_congr rfl fun i hi => ?_
                have him : i ≤ ⌊y / h⌋₊ := le_trans (Finset.mem_Icc.mp hi).2 (min_le_right _ _)
                have hih : (i : ℝ) * h ≤ Z n := by
                  have h1 : (i : ℝ) ≤ y / h := le_trans (by exact_mod_cast him) (Nat.floor_le (by positivity))
                  exact le_trans ((le_div_iff₀ hh_pos).mp h1) hy_le_Z
                simp [hih]
          _ ≤ ∑ i ∈ Finset.Icc 1 (M - 1),
                ((((i + 1 : ℕ) : ℝ) * h) ^ 2 - ((i : ℝ) * h) ^ 2) * (if (i : ℝ) * h ≤ Z n then (1 : ℝ) else 0) :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub_Icc fun i hi _ => hterm_nn i hi
      have htele : h ^ 2 + ∑ i ∈ Finset.Icc 1 m, ((((i + 1 : ℕ) : ℝ) * h) ^ 2 - ((i : ℝ) * h) ^ 2) =
          (((m + 1 : ℕ) : ℝ) * h) ^ 2 := by
        induction m with
        | zero => simp
        | succ m' ih =>
            have hIcc : Finset.Icc 1 (m' + 1) = insert (m' + 1) (Finset.Icc 1 m') := by
              ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hIcc, Finset.sum_insert (by simp)]
            linarith only [ih]
      have hsq : y ^ 2 ≤ (((m + 1 : ℕ) : ℝ) * h) ^ 2 := pow_le_pow_left₀ hy_nn hy_le_m1 2
      linarith only [hsq, htele, hsum_ge]
    -- Step B: Tail bound `(Z n) ^ 2 - y ^ 2 ≤ ∑_{r=R}^U (2 r + 1) * 1_{r ≤ Z n}`
    have htail_pw : (Z n) ^ 2 - y ^ 2 ≤
        ∑ r ∈ Finset.Icc R U, (2 * (r : ℝ) + 1) * (if (r : ℝ) ≤ Z n then (1 : ℝ) else 0) := by
      have htail_nn : ∀ r ∈ Finset.Icc R U, 0 ≤ (2 * (r : ℝ) + 1) * (if (r : ℝ) ≤ Z n then (1 : ℝ) else 0) := by
        intro r _; split_ifs <;> positivity
      by_cases hZR : Z n ≤ (R : ℝ)
      · have hyeq : y = Z n := min_eq_left hZR
        rw [hyeq, sub_self]
        exact Finset.sum_nonneg htail_nn
      · push Not at hZR
        have hyeq : y = (R : ℝ) := min_eq_right hZR.le
        rw [hyeq]
        set q : ℕ := ⌊Z n⌋₊
        have hRq : R ≤ q := Nat.le_floor hZR.le
        have hqU : q ≤ U := by
          have h1 : q ≤ ⌈Real.sqrt (k : ℝ)⌉₊ := by
            have h2 : (q : ℝ) ≤ (⌈Real.sqrt (k : ℝ)⌉₊ : ℝ) :=
              le_trans (Nat.floor_le (hZ_nn n)) (le_trans (hZ_le_rtk n) (Nat.le_ceil _))
            exact_mod_cast h2
          dsimp only [U]; omega
        have hZ_lt_q1 : Z n ≤ ((q + 1 : ℕ) : ℝ) := by push_cast; linarith only [Nat.lt_floor_add_one (Z n)]
        have htele_q : (R : ℝ) ^ 2 + ∑ r ∈ Finset.Icc R q, (2 * (r : ℝ) + 1) = ((q + 1 : ℕ) : ℝ) ^ 2 := by
          have hgo : ∀ t : ℕ, (R : ℝ) ^ 2 + ∑ r ∈ Finset.Icc R (R + t), (2 * (r : ℝ) + 1) =
              (((R + t + 1 : ℕ) : ℝ)) ^ 2 := by
            intro t; induction t with
            | zero =>
                rw [Nat.add_zero, Finset.Icc_self, Finset.sum_singleton]; push_cast; ring
            | succ t ih =>
                have hIcc : Finset.Icc R (R + (t + 1)) = insert (R + (t + 1)) (Finset.Icc R (R + t)) := by
                  ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
                rw [hIcc, Finset.sum_insert (by simp)]
                have hrew : ((R + (t + 1) + 1 : ℕ) : ℝ) ^ 2 = ((R + t + 1 : ℕ) : ℝ) ^ 2 + (2 * ((R + (t + 1) : ℕ) : ℝ) + 1) := by
                  push_cast; ring
                linarith only [ih, hrew]
          have := hgo (q - R)
          rwa [Nat.add_sub_of_le hRq] at this
        have hsub_q : Finset.Icc R q ⊆ Finset.Icc R U := fun r hr =>
          Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hr).1, le_trans (Finset.mem_Icc.mp hr).2 hqU⟩
        have hsum_q : ∑ r ∈ Finset.Icc R q, (2 * (r : ℝ) + 1) ≤
            ∑ r ∈ Finset.Icc R U, (2 * (r : ℝ) + 1) * (if (r : ℝ) ≤ Z n then (1 : ℝ) else 0) := by
          calc ∑ r ∈ Finset.Icc R q, (2 * (r : ℝ) + 1)
              = ∑ r ∈ Finset.Icc R q, (2 * (r : ℝ) + 1) * (if (r : ℝ) ≤ Z n then (1 : ℝ) else 0) := by
                  refine Finset.sum_congr rfl fun r hr => ?_
                  have hrZ : (r : ℝ) ≤ Z n := le_trans (by exact_mod_cast (Finset.mem_Icc.mp hr).2) (Nat.floor_le (hZ_nn n))
                  simp [hrZ]
            _ ≤ ∑ r ∈ Finset.Icc R U, (2 * (r : ℝ) + 1) * (if (r : ℝ) ≤ Z n then (1 : ℝ) else 0) :=
                  Finset.sum_le_sum_of_subset_of_nonneg hsub_q fun r hr _ => htail_nn r hr
        have hsq : (Z n) ^ 2 ≤ ((q + 1 : ℕ) : ℝ) ^ 2 := pow_le_pow_left₀ (hZ_nn n) hZ_lt_q1 2
        linarith only [hsq, htele_q, hsum_q]
    linarith only [hbulk_pw, htail_pw]
  -- Helper: average of indicator `1_{t ≤ Z n}` over `Icc 1 X` equals `probIcc X ((t / 2) * √k ≤ compMaxDev k ·)`:
  have hind_avg : ∀ t : ℝ,
      (∑ n ∈ Finset.Icc 1 X, (if t ≤ Z n then (1 : ℝ) else 0)) / (X : ℝ) =
        probIcc X (fun n => (t / 2) * Real.sqrt (k : ℝ) ≤ compMaxDev k n) := by
    intro t
    have hsum_card : ∑ n ∈ Finset.Icc 1 X, (if t ≤ Z n then (1 : ℝ) else 0) =
        (((Finset.Icc 1 X).filter (fun n => t ≤ Z n)).card : ℝ) := by
      rw [Finset.sum_boole]
    have hfilt_eq : (Finset.Icc 1 X).filter (fun n => t ≤ Z n) =
        @Finset.filter ℕ (fun n => (t / 2) * Real.sqrt (k : ℝ) ≤ compMaxDev k n)
          (fun a => Classical.propDecidable _) (Finset.Icc 1 X) := by
      ext n; simp only [Finset.mem_filter, Z]
      constructor <;> rintro ⟨hn, hle⟩ <;> refine ⟨hn, ?_⟩
      · have h1 := (le_div_iff₀ hrtk_pos).mp hle; linarith only [h1]
      · exact (le_div_iff₀ hrtk_pos).mpr (by linarith only [hle])
    unfold probIcc
    rw [hsum_card, hfilt_eq]
  -- Average `hpw` over `Icc 1 X`:
  have havg_split : (∑ n ∈ Finset.Icc 1 X, (Z n) ^ 2) / (X : ℝ) ≤
      h ^ 2 +
        ∑ i ∈ Finset.Icc 1 (M - 1),
          ((((i + 1 : ℕ) : ℝ) * h) ^ 2 - ((i : ℝ) * h) ^ 2) *
            probIcc X (fun n => ((i : ℝ) * h / 2) * Real.sqrt (k : ℝ) ≤ compMaxDev k n) +
        ∑ r ∈ Finset.Icc R U, (2 * (r : ℝ) + 1) *
          probIcc X (fun n => ((r : ℝ) / 2) * Real.sqrt (k : ℝ) ≤ compMaxDev k n) := by
    have hsum := Finset.sum_le_sum fun n (_ : n ∈ Finset.Icc 1 X) => hpw n
    have hcardX : ((Finset.Icc 1 X).card : ℝ) = (X : ℝ) := by
      rw [Nat.card_Icc]; exact_mod_cast (show X + 1 - 1 = X by omega)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcardX,
      Finset.sum_comm (s := Finset.Icc 1 X) (t := Finset.Icc 1 (M - 1)),
      Finset.sum_comm (s := Finset.Icc 1 X) (t := Finset.Icc R U)] at hsum
    have hdiv := div_le_div_of_nonneg_right hsum hXpos.le
    conv_rhs at hdiv => rw [add_div, add_div, mul_div_cancel_left₀ _ hXpos.ne', Finset.sum_div, Finset.sum_div]
    have hrew1 : ∑ i ∈ Finset.Icc 1 (M - 1),
        (∑ n ∈ Finset.Icc 1 X, ((((i + 1 : ℕ) : ℝ) * h) ^ 2 - ((i : ℝ) * h) ^ 2) * (if (i : ℝ) * h ≤ Z n then (1 : ℝ) else 0)) / (X : ℝ) =
        ∑ i ∈ Finset.Icc 1 (M - 1),
          ((((i + 1 : ℕ) : ℝ) * h) ^ 2 - ((i : ℝ) * h) ^ 2) *
            probIcc X (fun n => ((i : ℝ) * h / 2) * Real.sqrt (k : ℝ) ≤ compMaxDev k n) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.mul_sum, mul_div_assoc, hind_avg ((i : ℝ) * h)]
    have hrew2 : ∑ r ∈ Finset.Icc R U,
        (∑ n ∈ Finset.Icc 1 X, (2 * (r : ℝ) + 1) * (if (r : ℝ) ≤ Z n then (1 : ℝ) else 0)) / (X : ℝ) =
        ∑ r ∈ Finset.Icc R U, (2 * (r : ℝ) + 1) *
          probIcc X (fun n => ((r : ℝ) / 2) * Real.sqrt (k : ℝ) ≤ compMaxDev k n) := by
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← Finset.mul_sum, mul_div_assoc, hind_avg (r : ℝ)]
    linarith only [hdiv, hrew1, hrew2]
  -- Bound the bulk average `≤ 4 + ε / 2` via telescoping:
  have hbulk_avg : h ^ 2 +
      ∑ i ∈ Finset.Icc 1 (M - 1),
        ((((i + 1 : ℕ) : ℝ) * h) ^ 2 - ((i : ℝ) * h) ^ 2) *
          probIcc X (fun n => ((i : ℝ) * h / 2) * Real.sqrt (k : ℝ) ≤ compMaxDev k n) ≤ 4 + ε / 2 := by
    have hterm_le : ∀ i ∈ Finset.Icc 1 (M - 1),
        ((((i + 1 : ℕ) : ℝ) * h) ^ 2 - ((i : ℝ) * h) ^ 2) *
          probIcc X (fun n => ((i : ℝ) * h / 2) * Real.sqrt (k : ℝ) ≤ compMaxDev k n) ≤
        4 * Real.exp ((R : ℝ) * h + h ^ 2 / 2) *
          (Real.exp (-(((i : ℝ) * h) ^ 2 / 2)) - Real.exp (-((((i + 1 : ℕ) : ℝ) * h) ^ 2 / 2))) := by
      intro i hi
      rcases Finset.mem_Icc.mp hi with ⟨hi1, hiM⟩
      have hdiff_nn : 0 ≤ (((i + 1 : ℕ) : ℝ) * h) ^ 2 - ((i : ℝ) * h) ^ 2 := by
        have h1 : (i : ℝ) * h ≤ ((i + 1 : ℕ) : ℝ) * h := by push_cast; nlinarith only [hh_pos]
        nlinarith only [h1, mul_nonneg (Nat.cast_nonneg (α := ℝ) i) hh_pos.le]
      have hprob_le : probIcc X (fun n => ((i : ℝ) * h / 2) * Real.sqrt (k : ℝ) ≤ compMaxDev k n) ≤
          2 * Real.exp (-(((i : ℝ) * h) ^ 2 / 2)) := by
        have him1 : i - 1 ∈ Finset.range M := Finset.mem_range.mpr (by omega)
        have hX_i : Xg (i - 1) ≤ X := le_trans (Finset.le_sup (f := Xg) him1) hX_Xg
        have hgot := hXg (i - 1) hX_i
        rwa [show i - 1 + 1 = i by omega] at hgot
      set Δ : ℝ := ((((i + 1 : ℕ) : ℝ) * h) ^ 2 - ((i : ℝ) * h) ^ 2) / 2
      have hΔ_nn : 0 ≤ Δ := by dsimp only [Δ]; linarith only [hdiff_nn]
      have hΔ_le : Δ ≤ (R : ℝ) * h + h ^ 2 / 2 := by
        have hi_le : (i : ℝ) * h ≤ (R : ℝ) := by
          have h1 : (i : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show i ≤ M by omega)
          have h2 := mul_le_mul_of_nonneg_right h1 hh_pos.le
          have hMh : (M : ℝ) * h = (R : ℝ) := by dsimp only [h]; field_simp [hMpos.ne']
          linarith only [h2, hMh]
        have hΔ_eq : Δ = (i : ℝ) * h * h + h ^ 2 / 2 := by dsimp only [Δ]; push_cast; ring
        have hmul := mul_le_mul_of_nonneg_right hi_le hh_pos.le
        linarith only [hΔ_eq, hmul]
      have hexp_Δ : Δ * Real.exp (-(((i : ℝ) * h) ^ 2 / 2)) ≤
          Real.exp ((R : ℝ) * h + h ^ 2 / 2) *
            (Real.exp (-(((i : ℝ) * h) ^ 2 / 2)) - Real.exp (-((((i + 1 : ℕ) : ℝ) * h) ^ 2 / 2))) := by
        have h1 : Δ ≤ Real.exp Δ - 1 := by linarith only [Real.add_one_le_exp Δ]
        have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-(((i : ℝ) * h) ^ 2 / 2))).le
        have hident : (Real.exp Δ - 1) * Real.exp (-(((i : ℝ) * h) ^ 2 / 2)) =
            Real.exp Δ * (Real.exp (-(((i : ℝ) * h) ^ 2 / 2)) - Real.exp (-((((i + 1 : ℕ) : ℝ) * h) ^ 2 / 2))) := by
          have hprod : Real.exp Δ * Real.exp (-((((i + 1 : ℕ) : ℝ) * h) ^ 2 / 2)) =
              Real.exp (-(((i : ℝ) * h) ^ 2 / 2)) := by
            rw [← Real.exp_add]; congr 1; dsimp only [Δ]; ring
          linarith only [hprod, show (Real.exp Δ - 1) * Real.exp (-(((i : ℝ) * h) ^ 2 / 2)) =
              Real.exp Δ * Real.exp (-(((i : ℝ) * h) ^ 2 / 2)) - Real.exp (-(((i : ℝ) * h) ^ 2 / 2)) by ring,
            show Real.exp Δ * (Real.exp (-(((i : ℝ) * h) ^ 2 / 2)) - Real.exp (-((((i + 1 : ℕ) : ℝ) * h) ^ 2 / 2))) =
              Real.exp Δ * Real.exp (-(((i : ℝ) * h) ^ 2 / 2)) - Real.exp Δ * Real.exp (-((((i + 1 : ℕ) : ℝ) * h) ^ 2 / 2)) by ring]
        have hdiff_exp_nn : 0 ≤ Real.exp (-(((i : ℝ) * h) ^ 2 / 2)) - Real.exp (-((((i + 1 : ℕ) : ℝ) * h) ^ 2 / 2)) := by
          have := Real.exp_le_exp.mpr (show -((((i + 1 : ℕ) : ℝ) * h) ^ 2 / 2) ≤ -(((i : ℝ) * h) ^ 2 / 2) by linarith only [hdiff_nn])
          linarith only [this]
        have h3 := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hΔ_le) hdiff_exp_nn
        linarith only [h2, hident, h3]
      have hmul1 := mul_le_mul_of_nonneg_left hprob_le hdiff_nn
      have hrew : ((((i + 1 : ℕ) : ℝ) * h) ^ 2 - ((i : ℝ) * h) ^ 2) * (2 * Real.exp (-(((i : ℝ) * h) ^ 2 / 2))) =
          4 * (Δ * Real.exp (-(((i : ℝ) * h) ^ 2 / 2))) := by dsimp only [Δ]; ring
      linarith only [hmul1, hrew, hexp_Δ]
    have htele_exp : ∑ i ∈ Finset.Icc 1 (M - 1),
        (Real.exp (-(((i : ℝ) * h) ^ 2 / 2)) - Real.exp (-((((i + 1 : ℕ) : ℝ) * h) ^ 2 / 2))) ≤ 1 := by
      have hgo : ∀ m : ℕ, ∑ i ∈ Finset.Icc 1 m,
          (Real.exp (-(((i : ℝ) * h) ^ 2 / 2)) - Real.exp (-((((i + 1 : ℕ) : ℝ) * h) ^ 2 / 2))) =
          Real.exp (-(((1 : ℝ) * h) ^ 2 / 2)) - Real.exp (-((((m + 1 : ℕ) : ℝ) * h) ^ 2 / 2)) := by
        intro m; induction m with
        | zero => simp
        | succ m' ih =>
            have hIcc : Finset.Icc 1 (m' + 1) = insert (m' + 1) (Finset.Icc 1 m') := by
              ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hIcc, Finset.sum_insert (by simp)]
            linarith only [ih]
      rw [hgo (M - 1)]
      have h1 : Real.exp (-(((1 : ℝ) * h) ^ 2 / 2)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by linarith only [sq_nonneg ((1 : ℝ) * h)])
      have h2 : 0 ≤ Real.exp (-((((M - 1 + 1 : ℕ) : ℝ) * h) ^ 2 / 2)) := (Real.exp_pos _).le
      linarith only [h1, h2]
    have hsum_le := Finset.sum_le_sum hterm_le
    rw [← Finset.mul_sum] at hsum_le
    have h4le := mul_le_mul_of_nonneg_left htele_exp (by positivity : (0 : ℝ) ≤ 4 * Real.exp ((R : ℝ) * h + h ^ 2 / 2))
    linarith only [hsum_le, h4le, hbulk_const]
  -- Bound the tail average `≤ ε / 2` via `compressed_max_dev_uniform_tail`:
  have htail_avg : ∑ r ∈ Finset.Icc R U, (2 * (r : ℝ) + 1) *
      probIcc X (fun n => ((r : ℝ) / 2) * Real.sqrt (k : ℝ) ≤ compMaxDev k n) ≤ ε / 2 := by
    have hrt4 : Real.sqrt ((k : ℝ) / 4) = Real.sqrt (k : ℝ) / 2 := by
      rw [Real.sqrt_div (Nat.cast_nonneg k), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hterm_tail : ∀ r ∈ Finset.Icc R U,
        (2 * (r : ℝ) + 1) * probIcc X (fun n => ((r : ℝ) / 2) * Real.sqrt (k : ℝ) ≤ compMaxDev k n) ≤
        (2 * (r : ℝ) + 1) * (C_u * (Real.exp (-c_u * ((r : ℝ) ^ 2)) + L ^ (-(3 : ℝ)))) := by
      intro r hr
      have hr1 : 1 ≤ r := by have := (Finset.mem_Icc.mp hr).1; omega
      have ht := htail hX_Xu hr1
      have hcongr : probIcc X (fun n => ((r : ℝ) / 2) * Real.sqrt (k : ℝ) ≤ compMaxDev k n) =
          probIcc X (fun n => (r : ℝ) * Real.sqrt ((k : ℝ) / 4) ≤ compMaxDev k n) := by
        apply probIcc_congr; intro n _; rw [hrt4]; constructor <;> intro hle <;> linarith only [hle]
      rw [hcongr]
      exact mul_le_mul_of_nonneg_left ht (by positivity)
    have hsum1 : ∑ r ∈ Finset.Icc R U, (2 * (r : ℝ) + 1) *
        probIcc X (fun n => ((r : ℝ) / 2) * Real.sqrt (k : ℝ) ≤ compMaxDev k n) ≤
        C_u * (∑ r ∈ Finset.Icc R U, (2 * (r : ℝ) + 1) * Real.exp (-c_u * ((r : ℝ) ^ 2))) +
        C_u * ((∑ r ∈ Finset.Icc R U, (2 * (r : ℝ) + 1)) * L ^ (-(3 : ℝ))) := by
      have h1 := Finset.sum_le_sum hterm_tail
      have h2 : ∑ r ∈ Finset.Icc R U, (2 * (r : ℝ) + 1) * (C_u * (Real.exp (-c_u * ((r : ℝ) ^ 2)) + L ^ (-(3 : ℝ)))) =
          C_u * (∑ r ∈ Finset.Icc R U, (2 * (r : ℝ) + 1) * Real.exp (-c_u * ((r : ℝ) ^ 2))) +
          C_u * ((∑ r ∈ Finset.Icc R U, (2 * (r : ℝ) + 1)) * L ^ (-(3 : ℝ))) := by
        rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ => by ring
      linarith only [h1, h2]
    -- Part (i): Gaussian sum `≤ 12 / (c_u^2 * (R - 1))`, so `C_u * ... ≤ ε / 4`!
    have hgauss : ∑ r ∈ Finset.Icc R U, (2 * (r : ℝ) + 1) * Real.exp (-c_u * ((r : ℝ) ^ 2)) ≤
        12 / (c_u ^ 2 * ((R : ℝ) - 1)) := by
      have hterm_g : ∀ r ∈ Finset.Icc R U,
          (2 * (r : ℝ) + 1) * Real.exp (-c_u * ((r : ℝ) ^ 2)) ≤
          (12 / c_u ^ 2) * (1 / ((r : ℝ) - 1) - 1 / (r : ℝ)) := by
        intro r hr
        have hr2 : 2 ≤ r := le_trans hR2 (Finset.mem_Icc.mp hr).1
        have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
        have hrm1_pos : (0 : ℝ) < (r : ℝ) - 1 := by
          have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
          linarith only [this]
        have hr1R : (1 : ℝ) ≤ (r : ℝ) := by linarith only [hrm1_pos]
        -- `exp(-u) ≤ 4 / u^2` for `u > 0`:
        set u : ℝ := c_u * (r : ℝ) ^ 2
        have hu_pos : 0 < u := mul_pos hcu_pos (sq_pos_of_pos hr_pos)
        have hexp_inv : Real.exp (-u) ≤ 4 / u ^ 2 := by
          have h1 : u / 2 ≤ Real.exp (u / 2) := by linarith only [Real.add_one_le_exp (u / 2)]
          have h2 := pow_le_pow_left₀ (by positivity) h1 2
          have hpow : (Real.exp (u / 2)) ^ 2 = Real.exp u := by
            rw [sq, ← Real.exp_add]; congr 1; ring
          rw [hpow] at h2
          rw [Real.exp_neg]
          have h3 : u ^ 2 / 4 ≤ Real.exp u := by linarith only [h2, show (u / 2) ^ 2 = u ^ 2 / 4 by ring]
          have h4 := inv_anti₀ (by positivity : 0 < u ^ 2 / 4) h3
          rwa [inv_div] at h4
        have h2r1 : 2 * (r : ℝ) + 1 ≤ 3 * (r : ℝ) := by linarith only [hr1R]
        have h1 : (2 * (r : ℝ) + 1) * Real.exp (-c_u * (r : ℝ) ^ 2) ≤ (3 * (r : ℝ)) * (4 / u ^ 2) := by
          rw [show -c_u * (r : ℝ) ^ 2 = -u by dsimp only [u]; ring]
          exact mul_le_mul h2r1 hexp_inv (Real.exp_pos _).le (by positivity)
        have h2 : (3 * (r : ℝ)) * (4 / u ^ 2) = (12 / c_u ^ 2) / (r : ℝ) ^ 3 := by
          dsimp only [u]; field_simp [hcu_pos.ne', hr_pos.ne']; ring
        have h3 : 1 / (r : ℝ) ^ 3 ≤ 1 / ((r : ℝ) - 1) - 1 / (r : ℝ) := by
          have hsub : 1 / ((r : ℝ) - 1) - 1 / (r : ℝ) = 1 / (((r : ℝ) - 1) * (r : ℝ)) := by
            field_simp [hrm1_pos.ne', hr_pos.ne']; ring
          rw [hsub, one_div_le_one_div (pow_pos hr_pos 3) (mul_pos hrm1_pos hr_pos)]
          have hsq : ((r : ℝ) - 1) * (r : ℝ) ≤ (r : ℝ) ^ 2 := by nlinarith only [hr_pos]
          nlinarith only [hsq, hr1R, sq_nonneg (r : ℝ)]
        have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 12 / c_u ^ 2)
        linarith only [h1, h2, h4, show (12 / c_u ^ 2) * (1 / (r : ℝ) ^ 3) = (12 / c_u ^ 2) / (r : ℝ) ^ 3 by ring]
      have htele_r : ∑ r ∈ Finset.Icc R U, (1 / ((r : ℝ) - 1) - 1 / (r : ℝ)) ≤ 1 / ((R : ℝ) - 1) := by
        by_cases hRU : R ≤ U
        · have hgo : ∀ t : ℕ, ∑ r ∈ Finset.Icc R (R + t), (1 / ((r : ℝ) - 1) - 1 / (r : ℝ)) =
              1 / ((R : ℝ) - 1) - 1 / ((R + t : ℕ) : ℝ) := by
            intro t; induction t with
            | zero => rw [Nat.add_zero, Finset.Icc_self, Finset.sum_singleton]
            | succ t ih =>
                have hIcc : Finset.Icc R (R + (t + 1)) = insert (R + (t + 1)) (Finset.Icc R (R + t)) := by
                  ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
                rw [hIcc, Finset.sum_insert (by simp), ih]
                have hcast : ((R + (t + 1) : ℕ) : ℝ) - 1 = ((R + t : ℕ) : ℝ) := by push_cast; ring
                rw [hcast]; ring
          have heq := hgo (U - R)
          rw [Nat.add_sub_of_le hRU] at heq
          rw [heq]
          have hU_nn : (0 : ℝ) ≤ 1 / (U : ℝ) := by positivity
          linarith only [hU_nn]
        · have hemp : Finset.Icc R U = ∅ := Finset.Icc_eq_empty hRU
          rw [hemp, Finset.sum_empty]; positivity
      have hsum_g := Finset.sum_le_sum hterm_g
      rw [← Finset.mul_sum] at hsum_g
      have hmul := mul_le_mul_of_nonneg_left htele_r (by positivity : 0 ≤ 12 / c_u ^ 2)
      have hdiv_eq : (12 / c_u ^ 2) * (1 / ((R : ℝ) - 1)) = 12 / (c_u ^ 2 * ((R : ℝ) - 1)) := by
        field_simp [hcu_pos.ne', hRm1_pos.ne']
      linarith only [hsum_g, hmul, hdiv_eq]
    -- Part (ii): `L^(-3)` sum `≤ C_u * (2 c + 18) / L^2 ≤ ε / 4`!
    have hlog_tail : C_u * ((∑ r ∈ Finset.Icc R U, (2 * (r : ℝ) + 1)) * L ^ (-(3 : ℝ))) ≤ ε / 4 := by
      have hsum_U : ∑ r ∈ Finset.Icc R U, (2 * (r : ℝ) + 1) ≤ ((U + 1 : ℕ) : ℝ) ^ 2 := by
        have hsub : Finset.Icc R U ⊆ Finset.range (U + 1) := fun r hr =>
          Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hr).2)
        have h1 : ∑ r ∈ Finset.Icc R U, (2 * (r : ℝ) + 1) ≤ ∑ r ∈ Finset.range (U + 1), (2 * (r : ℝ) + 1) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun r _ _ => by positivity)
        have h2 : ∑ r ∈ Finset.range (U + 1), (2 * (r : ℝ) + 1) = ((U + 1 : ℕ) : ℝ) ^ 2 := by
          induction U + 1 with
          | zero => simp
          | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
        linarith only [h1, h2]
      have hU1_sq : ((U + 1 : ℕ) : ℝ) ^ 2 ≤ (2 * c + 18) * L := by
        have hU1_le : ((U + 1 : ℕ) : ℝ) ≤ Real.sqrt (c * L) + 3 := by
          have h1 : (⌈Real.sqrt (k : ℝ)⌉₊ : ℝ) ≤ Real.sqrt (k : ℝ) + 1 :=
            le_of_lt (Nat.ceil_lt_add_one (Real.sqrt_nonneg _))
          have h2 : Real.sqrt (k : ℝ) ≤ Real.sqrt (c * L) := Real.sqrt_le_sqrt hk_le
          dsimp only [U]; push_cast; linarith only [h1, h2]
        have hsq : ((U + 1 : ℕ) : ℝ) ^ 2 ≤ (Real.sqrt (c * L) + 3) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hU1_le 2
        have h2ab : (Real.sqrt (c * L) + 3) ^ 2 ≤ 2 * (c * L + 9) := by
          have hrt_sq := Real.sq_sqrt (by positivity : 0 ≤ c * L)
          nlinarith only [sq_nonneg (Real.sqrt (c * L) - 3), hrt_sq]
        have hL1 : (1 : ℝ) ≤ L := by linarith only [hL16]
        nlinarith only [hsq, h2ab, hL1]
      have hL2_ge : 4 * C_u * (2 * c + 18) / ε ≤ L ^ 2 := by
        have h1 : Real.sqrt (4 * C_u * (2 * c + 18) / ε) ≤ L := by
          have := le_trans (le_max_right _ _) hL_ge; linarith only [this]
        have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
        rwa [Real.sq_sqrt (by positivity)] at h2
      have hprod : C_u * ((∑ r ∈ Finset.Icc R U, (2 * (r : ℝ) + 1)) * L ^ (-(3 : ℝ))) ≤
          C_u * (2 * c + 18) / L ^ 2 := by
        have h1 := le_trans hsum_U hU1_sq
        have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hL_pos.le (-(3 : ℝ)))) hCu_pos.le
        have h3 : C_u * ((2 * c + 18) * L * L ^ (-(3 : ℝ))) = C_u * (2 * c + 18) / L ^ 2 := by
          rw [Real.rpow_neg hL_pos.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          field_simp [hL_pos.ne']
        linarith only [h2, h3]
      have h4 : C_u * (2 * c + 18) / L ^ 2 ≤ ε / 4 := by
        rw [div_le_div_iff₀ (sq_pos_of_pos hL_pos) (by norm_num)]
        have := (div_le_iff₀ hε).mp hL2_ge; linarith only [this]
      exact le_trans hprod h4
    have hgauss_C := mul_le_mul_of_nonneg_left hgauss hCu_pos.le
    linarith only [hsum1, hgauss_C, htail_R, hlog_tail]
  -- Combine bulk + tail on `(Z n)^2` and rescale by `(k : ℝ) / 4`:
  have hZ_avg : (∑ n ∈ Finset.Icc 1 X, (Z n) ^ 2) / (X : ℝ) ≤ 4 + ε := by
    linarith only [havg_split, hbulk_avg, htail_avg]
  have hrew : (∑ n ∈ Finset.Icc 1 X, (compMaxDev k n) ^ 2) / (X : ℝ) =
      ((k : ℝ) / 4) * ((∑ n ∈ Finset.Icc 1 X, (Z n) ^ 2) / (X : ℝ)) := by
    rw [Finset.sum_congr rfl fun n _ => hZ_sq n, ← Finset.mul_sum, mul_div_assoc]
  rw [hrew]
  have hmul := mul_le_mul_of_nonneg_left hZ_avg (by positivity : (0 : ℝ) ≤ (k : ℝ) / 4)
  linarith only [hmul]

end DoobMaximalAndAzumaHoeffding

/-! ## Part 5: Master Capstone (`fuss_catalan_stopping_time_and_wald_master`) -/

section FussCatalanWaldMaster

/-- **Master Capstone (`fuss_catalan_stopping_time_and_wald_master`)**:
unified theorem assembling all four pillars of Fuss–Catalan / Raney ballot stopping-time theory,
exact optional stopping & Wald's identities, exact `3x + 1` Mean–Overshoot, and exact Doob `L^2`
& Azuma–Hoeffding maximal concentration (both on `Fin (2 ^ N)` and unconditionally `4.82×` past
Terras on `[1, X]`):
1. **Exact Fuss–Catalan / Raney PMF & `d = 2` Catalan Terras Density-`1` with Diverging Mean**:
   `ballotStopDensity d (d * m + 1) = C(d m, m) / (((d - 1) m + 1) * 2^(d m + 1))` (`d ≥ 2`),
   exact Catalan tail `C(2 M + 1, M) / 2^(2 M + 1) ≤ 1 / √(2 M + 3)`, pure-combinatorial Terras
   density-`1` (`terrasCumDensity → 1`), and `∑ k * ballotStopDensity 2 k → +∞`.
2. **Exact Algebraic Root `p_d = (1/2)(1 + p_d^d)`, Golden Ratio `p_3 = φ⁻¹`, Monotonicity, & Mean**:
   for `d ≥ 3`, `p_d ∈ (1/2, 1)` satisfies `p_d = (1/2)(1 + p_d^d)` with `(d/2) p_d^(d-1) < 1`;
   `p_3 = (√5 - 1) / 2 > 0.618` (giving density `≥ φ⁻¹` for all `a x + 1` maps with `a ≤ 8`,
   including `5x + 1` and `7x + 1`); `p_{d+1} < p_d` (`d ≥ 2`) with `p_d → 1/2`; and exact
   expectation `ballotStopMean d = p_d / (1 - (d/2) p_d^(d-1))`, specializing at `d = 3` to
   `1 + 1 / √5` (unconditioned) and `1 + 3 / √5` (conditioned).
3. **Exact Finite-Horizon Wald's 1st & 2nd Identities & `3x + 1` Mean–Overshoot**:
   for every adapted `Fin (2 ^ N)` stopping time `τ`, `𝔼[o_τ] = (1/2) 𝔼[τ]`,
   `𝔼[(o_τ - τ/2)^2] = (1/4) 𝔼[τ]`, and `𝔼[τ] = (2 / log(4/3)) * 𝔼[log(2^τ / 3^{o_τ})]`,
   with `N → ∞` Terras limit `terrasMoment 1 = (2 / log(4/3)) * terrasMeanOvershoot`.
4. **Exact Doob `L^2` Maximal Inequality, Azuma–Hoeffding Concentration, & Empirical `[1, X]` Transport**:
   on `Fin (2 ^ N)`: `𝔼[(compMaxDev N)^2] ≤ 4 𝔼[(o_N - N/2)^2] = N` and
   `ℙ[compMaxDev N ≥ λ] ≤ 2 exp(-2 λ^2 / N)`;
   on `[1, X]` for any adapted `τ`: exact `O(M 2^M / X)` and `O(M^2 2^M / X)` Wald identities;
   unconditionally `4.82×` past Terras (`0 < c < 2 / log(4/3)`): exact maximal Azuma–Hoeffding
   concentration `≤ 2 exp(-z^2 / 2)` for BOTH `compMaxDev k n` and the detrended log orbit,
   and exact Doob maximal `L^2` bound `≤ (4 + ε) (k / 4)`. -/
theorem fuss_catalan_stopping_time_and_wald_master :
    -- (1) Exact Fuss–Catalan / Raney PMF, Catalan tail, Terras density-1, diverging d=2 mean
    ((∀ {d : ℕ}, 2 ≤ d → ∀ m : ℕ,
        ballotStopDensity d (d * m + 1) =
          (Nat.choose (d * m) m : ℝ) / ((((d - 1) * m + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (d * m + 1))) ∧
     (∀ M : ℕ,
        ballotStopTailDensity 2 (2 * M + 1) =
          (Nat.choose (2 * M + 1) M : ℝ) / (2 : ℝ) ^ (2 * M + 1) ∧
        ballotStopTailDensity 2 (2 * M + 1) ≤ 1 / Real.sqrt (2 * (M : ℝ) + 3)) ∧
     (Filter.Tendsto terrasTailDensity Filter.atTop (nhds 0) ∧
      Filter.Tendsto terrasCumDensity Filter.atTop (nhds 1)) ∧
     Filter.Tendsto (fun M : ℕ => ∑ k ∈ Finset.Icc 1 (2 * M + 1), (k : ℝ) * ballotStopDensity 2 k)
       Filter.atTop Filter.atTop) ∧
    -- (2) Exact Algebraic Root, Golden Ratio p_3 = φ⁻¹, 5x+1/7x+1 density, strict monotonicity, exact mean
    ((∀ {d : ℕ}, 3 ≤ d →
        (1 / 2 : ℝ) < ballotStopProb d ∧ ballotStopProb d < 1 ∧
        ballotStopProb d = (1 / 2 : ℝ) * (1 + (ballotStopProb d) ^ d) ∧
        ((d : ℝ) / 2) * (ballotStopProb d) ^ (d - 1) < 1 ∧
        ballotStopMean d = ballotStopProb d / (1 - ((d : ℝ) / 2) * (ballotStopProb d) ^ (d - 1))) ∧
     (ballotStopProb 3 = (Real.sqrt 5 - 1) / 2 ∧
      ballotStopMean 3 = 1 + 1 / Real.sqrt 5 ∧
      ballotStopMean 3 / ballotStopProb 3 = 1 + 3 / Real.sqrt 5) ∧
     (∀ {a : ℕ}, a ≤ 8 →
        (∀ ε : ℝ, 0 < ε → ∃ K₀ : ℕ, ∀ K ≥ K₀, (Real.sqrt 5 - 1) / 2 - ε ≤ genTerrasCumDensity a K) ∧
        (618 / 1000 : ℝ) < (Real.sqrt 5 - 1) / 2) ∧
     ((∀ d : ℕ, 2 ≤ d → ballotStopProb (d + 1) < ballotStopProb d) ∧
      Filter.Tendsto ballotStopProb Filter.atTop (nhds (1 / 2 : ℝ)))) ∧
    -- (3) Exact Wald's 1st & 2nd Identities & 3x+1 Mean-Overshoot Identity + Terras Limit
    ((∀ {N : ℕ} {τ : Fin (2 ^ N) → ℕ}, IsAdaptedStoppingTime N τ →
        resExp N (fun r => (compOddCount (τ r) r.1 : ℝ)) =
          (1 / 2 : ℝ) * resExp N (fun r => (τ r : ℝ)) ∧
        resExp N (fun r => ((compOddCount (τ r) r.1 : ℝ) - (1 / 2 : ℝ) * (τ r : ℝ)) ^ 2) =
          (1 / 4 : ℝ) * resExp N (fun r => (τ r : ℝ)) ∧
        resExp N (fun r => (τ r : ℝ)) =
          (2 / Real.log (4 / 3 : ℝ)) *
            resExp N (fun r => Real.log ((2 : ℝ) ^ (τ r) / (3 : ℝ) ^ (compOddCount (τ r) r.1)))) ∧
     (Filter.Tendsto terrasOvershootTrunc Filter.atTop (nhds terrasMeanOvershoot) ∧
      terrasMoment 1 = (2 / Real.log (4 / 3 : ℝ)) * terrasMeanOvershoot)) ∧
    -- (4) Doob L² Maximal, Azuma–Hoeffding, Empirical [1, X] Wald, & Unconditional 4.82×-Past-Terras Transport
    ((∀ N : ℕ,
        resExp N (fun r => (compMaxDev N r.1) ^ 2) ≤
          4 * resExp N (fun r => ((compOddCount N r.1 : ℝ) - (N : ℝ) / 2) ^ 2) ∧
        4 * resExp N (fun r => ((compOddCount N r.1 : ℝ) - (N : ℝ) / 2) ^ 2) = (N : ℝ)) ∧
     (∀ {N : ℕ}, 1 ≤ N → ∀ {lam : ℝ}, 0 < lam →
        resProb N (fun r => lam ≤ compMaxDev N r.1) ≤ 2 * Real.exp (-2 * lam ^ 2 / (N : ℝ))) ∧
     (∀ {M : ℕ} {τ : Fin (2 ^ M) → ℕ}, IsAdaptedStoppingTime M τ → ∀ {X : ℕ}, 1 ≤ X →
        |(∑ n ∈ Finset.Icc 1 X, (compOddCount (τ ⟨n % 2 ^ M, Nat.mod_lt n (Nat.two_pow_pos M)⟩) n : ℝ)) / (X : ℝ) -
          (1 / 2 : ℝ) * (∑ n ∈ Finset.Icc 1 X, (τ ⟨n % 2 ^ M, Nat.mod_lt n (Nat.two_pow_pos M)⟩ : ℝ)) / (X : ℝ)| ≤
          (M : ℝ) * (2 : ℝ) ^ M / (X : ℝ) ∧
        |(∑ n ∈ Finset.Icc 1 X, ((compOddCount (τ ⟨n % 2 ^ M, Nat.mod_lt n (Nat.two_pow_pos M)⟩) n : ℝ) -
            (1 / 2 : ℝ) * (τ ⟨n % 2 ^ M, Nat.mod_lt n (Nat.two_pow_pos M)⟩ : ℝ)) ^ 2) / (X : ℝ) -
          (1 / 4 : ℝ) * (∑ n ∈ Finset.Icc 1 X, (τ ⟨n % 2 ^ M, Nat.mod_lt n (Nat.two_pow_pos M)⟩ : ℝ)) / (X : ℝ)| ≤
          ((M : ℝ) ^ 2 / 2) * (2 : ℝ) ^ M / (X : ℝ)) ∧
     (∀ {c : ℝ}, 0 < c → c < 2 / Real.log (4 / 3 : ℝ) →
        (∀ {z : ℝ}, 0 < z → ∃ X₀ : ℕ, ∀ {X : ℕ}, X₀ ≤ X →
          let k := ⌊c * Real.log (X : ℝ)⌋₊
          probIcc X (fun n => (z / 2) * Real.sqrt (k : ℝ) ≤ compMaxDev k n) ≤ 2 * Real.exp (-(z ^ 2 / 2)) ∧
          probIcc X (fun n => ∃ j ≤ k, (z * Real.log 3 / 2) * Real.sqrt (k : ℝ) ≤
            |Real.log (compIter j n : ℝ) - Real.log (n : ℝ) + (j : ℝ) * (Real.log (4 / 3 : ℝ) / 2)|) ≤
            2 * Real.exp (-(z ^ 2 / 2))) ∧
        (∀ {ε : ℝ}, 0 < ε → ∃ X₀ : ℕ, ∀ {X : ℕ}, X₀ ≤ X →
          let k := ⌊c * Real.log (X : ℝ)⌋₊
          (∑ n ∈ Finset.Icc 1 X, (compMaxDev k n) ^ 2) / (X : ℝ) ≤ (4 + ε) * ((k : ℝ) / 4)))) :=
  ⟨⟨fun hd m => ballotStopDensity_exact hd m,
    fun M => ⟨ballotStopTailDensity_two_exact M, ballotStopTailDensity_two_le M⟩,
    ⟨terras_density_one_via_catalan.2.1, terras_density_one_via_catalan.2.2⟩,
    ballotStop_two_mean_tendsto_atTop⟩,
   ⟨fun hd =>
      let ⟨h1, h2, h3, h4⟩ := ballotStopProb_eq_root hd
      ⟨h1, h2, h3, h4, (tendsto_ballotStopMeanTrunc hd).2⟩,
    ⟨ballotStopProb_three, ballotStopMean_three.1, ballotStopMean_three.2⟩,
    fun ha => genTerrasCumDensity_le_eight_ge_inv_phi ha,
    ballotStopProb_strictAnti_and_tendsto_half⟩,
   ⟨fun hτ => ⟨wald_first_identity_fin hτ, wald_second_identity_fin hτ, mean_overshoot_identity_fin hτ⟩,
    terras_mean_overshoot_limit⟩,
   ⟨doob_L2_maximal_fin,
    fun {_} hN {_} hlam => azuma_hoeffding_maximal_fin hN hlam,
    fun {_ _} hτ {_} hX => compressed_wald_identities_Icc hτ hX,
    fun hc0 hc1 =>
      ⟨fun hz => compressed_azuma_hoeffding_maximal_Icc hc0 hc1 hz,
       fun hε => compressed_doob_L2_maximal_Icc hc0 hc1 hε⟩⟩⟩

end FussCatalanWaldMaster

end
