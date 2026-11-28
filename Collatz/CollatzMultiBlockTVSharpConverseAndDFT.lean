module

public import Collatz.Core
public import Collatz.Basic
public import Collatz.Terras
public import Collatz.LogDensity
public import Collatz.CollatzCLT
public import Collatz.CollatzDonskerReflection
public import Collatz.CollatzDonskerTightness
public import Collatz.CollatzMultiBlockTV
public import Collatz.CollatzParityRunsAndTransitionLaw
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Exact Sharp Converse `c_* = 1 / log(4/3)` for `CollatzMultiBlockTV` (`p_0 = 1/2048`),
# Three-Wall Separation & Sawtooth Aldous–Diaconis Cutoff of `Φ_k`, and Collatz Parity vs
# Syracuse DFT Periodogram White-Noise Sign-Reversal Law

This module proves unconditionally:
1. **Part 1**: The 5-line information-theoretic sharp converse `c_* = 1 / log(4/3)` for
   `CollatzMultiBlockTV` with exact pure-integer rational constants (`√2 > 41/29`, `√3 < 26/15`,
   `𝔼[√Z_t] ≤ 11`, `p_0 = 1/2048` exact!), paired with committed `CollatzMultiBlockTV` `TV → 0`
   for `c < 1 / log(4/3)`.
2. **Part 2**: Exact Three-Wall Separation (Wall 1: zero-error sawtooth `TV`, `χ^2`, `L^2`
   Aldous–Diaconis cutoff of `Φ_k` with AM–GM lobe peak `(√(q+1) - √q)^2`; Wall 2: pair
   `(S_t, Z_t)` at `c_* = 1 / log(4/3)`; Wall 3: universal deterministic bound
   `S_t(N) ≤ 2 t + Nat.log 2 X` giving unconditional scalar-`S_t` TV separation at
   `t ≥ (Nat.log 2 X + 1)^2`).
3. **Part 3**: Exact Collatz Parity-Word vs Syracuse `v_2`-Stream DFT Periodogram White-Noise
   Law (`𝔼[I_k(ω)] = 1`, `Var(I_k(ω_r)) = (1 + δ_{2r ≡ 0 mod k}) + κ_4 / k`,
   `Cov(I_k(ω_r), I_k(ω_s)) = κ_4 / k`, sign reversal `κ_4 = -2` vs `+13/2`, and Hoeffding
   sub-exponential tail `ℙ(I_k(ω_r) ≥ t) ≤ 4 exp(-t / 2)`).
4. **Part 4**: Zero-error `mod 2^k` Collatz realization and full `4.82×`-past-Terras
   (`0 ≤ c < 2 / log(4/3)`) transport of the DFT Periodogram White-Noise Law via committed
   `CollatzParityRunsAndTransitionLaw.compParityVec_shifted_tv_past_terras`.
5. **Part 5**: Master Capstone (`collatz_multiblock_tv_sharp_converse_and_dft_master`).
-/

@[expose] public section

namespace CollatzMultiBlockTVSharpConverseAndDFT

open scoped BigOperators

/-! ## Part 1: Exact Sharp Converse `c_* = 1 / log(4/3)` for `CollatzMultiBlockTV` (`p_0 = 1/2048`) -/

section SharpConverseOneDivLogFourThirds

/-- The exact Syracuse affine drift functional `Z(u)` on a valuation list `u = [u_0, …, u_{t-1}]`:
`syracuseIter t N = (3^t / 2^(u.sum)) * N + syrDrift u`. -/
noncomputable def syrDrift : List ℕ → ℝ
  | [] => 0
  | u :: rest => (3 : ℝ) ^ rest.length / (2 : ℝ) ^ (u + rest.sum) + syrDrift rest

theorem syrDrift_nil : syrDrift [] = 0 := rfl

theorem syrDrift_nonneg (u : List ℕ) : 0 ≤ syrDrift u := by
  induction u with
  | nil => simp [syrDrift]
  | cons a rest ih => unfold syrDrift; positivity

/-- Right-append recurrence `syrDrift (xs ++ [v]) = (3 * syrDrift xs + 1) / 2^v`. -/
theorem syrDrift_append_singleton (xs : List ℕ) (v : ℕ) :
    syrDrift (xs ++ [v]) = (3 * syrDrift xs + 1) / (2 : ℝ) ^ v := by
  induction xs with
  | nil =>
    simp [syrDrift]
  | cons a rest ih =>
    simp only [List.cons_append, syrDrift, ih, List.length_append, List.length_singleton,
      List.sum_append, List.sum_singleton]
    have h2v : (2 : ℝ) ^ v ≠ 0 := by positivity
    have h2r : (2 : ℝ) ^ (a + rest.sum) ≠ 0 := by positivity
    rw [pow_succ (3 : ℝ) rest.length, show a + (rest.sum + v) = (a + rest.sum) + v by omega,
      pow_add (2 : ℝ) (a + rest.sum) v]
    field_simp [h2v, h2r]; ring

/-- Exact one-step Syracuse affine identity for odd `N`:
`(syracuseStep N : ℝ) = (3 * (N : ℝ) + 1) / 2^(syracuseVal N)`. -/
theorem syracuseStep_cast_eq {N : ℕ} :
    (syracuseStep N : ℝ) = (3 * (N : ℝ) + 1) / (2 : ℝ) ^ syracuseVal N := by
  have hmul : 2 ^ syracuseVal N * syracuseStep N = 3 * N + 1 := twoVal_mul_stripTwos (3 * N + 1)
  have hR : (2 : ℝ) ^ syracuseVal N * (syracuseStep N : ℝ) = 3 * (N : ℝ) + 1 := by exact_mod_cast hmul
  rw [eq_div_iff (by positivity : (2 : ℝ) ^ syracuseVal N ≠ 0), mul_comm]
  exact hR

/-- **Theorem 1.1 (`syracuseIter_eq_affine`) — Exact Syracuse Affine Representation**:
for EVERY `t : ℕ` and EVERY `N : ℕ`:
`(syracuseIter t N : ℝ) = ((3 : ℝ) ^ t / (2 : ℝ) ^ (syracuseVals t N).sum) * (N : ℝ) + syrDrift (syracuseVals t N)`! -/
theorem syracuseIter_eq_affine (t N : ℕ) :
    (syracuseIter t N : ℝ) =
      ((3 : ℝ) ^ t / (2 : ℝ) ^ (syracuseVals t N).sum) * (N : ℝ) + syrDrift (syracuseVals t N) := by
  induction t generalizing N with
  | zero =>
    simp [syracuseIter, syracuseVals, syrDrift]
  | succ t ih =>
    have hstep : syracuseIter (t + 1) N = syracuseIter t (syracuseStep N) := by
      unfold syracuseIter; exact Function.iterate_succ_apply syracuseStep t N
    have hlen : (syracuseVals t (syracuseStep N)).length = t := by
      clear ih hstep
      induction t generalizing N with
      | zero => simp [syracuseVals]
      | succ k ihk =>
        simp only [syracuseVals, List.length_cons]
        exact congrArg (· + 1) (ihk (N := syracuseStep N))
    rw [hstep, ih (syracuseStep N), syracuseStep_cast_eq]
    simp only [syracuseVals, List.sum_cons, syrDrift, hlen]
    have h2a : (2 : ℝ) ^ syracuseVal N ≠ 0 := by positivity
    have h2b : (2 : ℝ) ^ (syracuseVals t (syracuseStep N)).sum ≠ 0 := by positivity
    rw [pow_succ (3 : ℝ) t, pow_add (2 : ℝ) (syracuseVal N) _]
    field_simp [h2a, h2b]; ring

/-- Pure-integer rational bounds for the `s = 1/2` Syracuse contraction:
`41/29 < √2`, `√3 < 26/15`, `1 / (2√2 - 1) < 29/53 < 11/20`, and `√3 / (2√2 - 1) < 754/795 < 19/20`. -/
theorem syr_half_contraction_rational_bounds :
    (41 / 29 : ℝ) < Real.sqrt 2 ∧
    Real.sqrt 3 < (26 / 15 : ℝ) ∧
    (1 : ℝ) / (2 * Real.sqrt 2 - 1) < (29 / 53 : ℝ) ∧
    (29 / 53 : ℝ) < (11 / 20 : ℝ) ∧
    Real.sqrt 3 / (2 * Real.sqrt 2 - 1) < (19 / 20 : ℝ) := by
  have hrt2 : (41 / 29 : ℝ) < Real.sqrt 2 := by
    calc (41 / 29 : ℝ) = Real.sqrt ((41 / 29 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ < Real.sqrt 2 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hrt3 : Real.sqrt 3 < (26 / 15 : ℝ) := by
    calc Real.sqrt 3 < Real.sqrt ((26 / 15 : ℝ) ^ 2) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      _ = (26 / 15 : ℝ) := Real.sqrt_sq (by norm_num)
  have hden_gt : (53 / 29 : ℝ) < 2 * Real.sqrt 2 - 1 := by linarith only [hrt2]
  have hden_pos : 0 < 2 * Real.sqrt 2 - 1 := by linarith only [hden_gt]
  have he : (1 : ℝ) / (2 * Real.sqrt 2 - 1) < (29 / 53 : ℝ) := by
    rw [div_lt_iff₀ hden_pos]; linarith only [hden_gt]
  have he2 : (29 / 53 : ℝ) < (11 / 20 : ℝ) := by norm_num
  have hr : Real.sqrt 3 / (2 * Real.sqrt 2 - 1) < (19 / 20 : ℝ) := by
    rw [div_lt_iff₀ hden_pos]
    have hmul : (19 / 20 : ℝ) * (53 / 29 : ℝ) < (19 / 20 : ℝ) * (2 * Real.sqrt 2 - 1) :=
      mul_lt_mul_of_pos_left hden_gt (by norm_num)
    linarith only [hrt3, hmul]
  exact ⟨hrt2, hrt3, he, he2, hr⟩

/-- Finite product-box weight for `u : Fin t → Fin M` (representing `u_i + 1 ∈ {1, …, M}`)
under i.i.d. `Geom(1/2)^t`. -/
noncomputable def geomBoxWeight {t M : ℕ} (u : Fin t → Fin M) : ℝ :=
  ∏ i : Fin t, (1 / 2 : ℝ) ^ ((u i).val + 1)

/-- Finite product-box expectation under i.i.d. `Geom(1/2)^t` truncated coordinatewise to `1 ≤ v_i ≤ M`. -/
noncomputable def geomBoxExp (t M : ℕ) (f : List ℕ → ℝ) : ℝ :=
  ∑ u : Fin t → Fin M, geomBoxWeight u * f (List.ofFn (fun i => (u i).val + 1))

/-- Finite product-box probability under i.i.d. `Geom(1/2)^t` truncated coordinatewise to `1 ≤ v_i ≤ M`. -/
noncomputable def geomBoxProb (t M : ℕ) (P : List ℕ → Prop) : ℝ :=
  open Classical in
  ∑ u : Fin t → Fin M, if P (List.ofFn (fun i => (u i).val + 1)) then geomBoxWeight u else 0

theorem geomBoxWeight_nonneg {t M : ℕ} (u : Fin t → Fin M) : 0 ≤ geomBoxWeight u := by
  unfold geomBoxWeight; exact Finset.prod_nonneg fun _ _ => by positivity

/-- Exact total mass of the finite product box `geomBoxProb t M (fun _ => True) = (1 - (1/2)^M)^t`. -/
theorem geomBoxProb_univ (t M : ℕ) :
    geomBoxProb t M (fun _ => True) = (1 - (1 / 2 : ℝ) ^ M) ^ t := by
  have h1d : ∑ v : Fin M, (1 / 2 : ℝ) ^ (v.val + 1) = 1 - (1 / 2 : ℝ) ^ M := by
    rw [Fin.sum_univ_eq_sum_range (fun k => (1 / 2 : ℝ) ^ (k + 1)) M]
    have hgeom : ∀ n : ℕ, ∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ (k + 1) = 1 - (1 / 2 : ℝ) ^ n := by
      intro n; induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
    exact hgeom M
  unfold geomBoxProb
  simp only [↓reduceIte]
  induction t with
  | zero => simp [geomBoxWeight]
  | succ t ih =>
    let eqv : (Fin (t + 1) → Fin M) ≃ (Fin t → Fin M) × Fin M :=
      { toFun := fun u => (fun i => u i.castSucc, u (Fin.last t))
        invFun := fun p => Fin.snoc p.1 p.2
        left_inv := fun u => by
          funext i; refine Fin.lastCases ?_ ?_ i
          · simp
          · intro j; simp
        right_inv := fun ⟨u, v⟩ => by
          ext i
          · simp
          · simp }
    have hwt : ∀ u : Fin (t + 1) → Fin M,
        geomBoxWeight u = geomBoxWeight (eqv u).1 * (1 / 2 : ℝ) ^ ((eqv u).2.val + 1) := fun u => by
      unfold geomBoxWeight; exact Fin.prod_univ_castSucc (fun i => (1 / 2 : ℝ) ^ ((u i).val + 1))
    calc ∑ u : Fin (t + 1) → Fin M, geomBoxWeight u
        = ∑ p : (Fin t → Fin M) × Fin M, geomBoxWeight p.1 * (1 / 2 : ℝ) ^ (p.2.val + 1) := by
          refine Finset.sum_bij (fun u _ => eqv u) (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ hEq => eqv.injective hEq)
            (fun p _ => ⟨eqv.symm p, Finset.mem_univ _, eqv.apply_symm_apply p⟩)
            (fun u _ => hwt u)
      _ = (∑ u : Fin t → Fin M, geomBoxWeight u) * ∑ v : Fin M, (1 / 2 : ℝ) ^ (v.val + 1) := by
          rw [Fintype.sum_prod_type (γ := ℝ), Finset.sum_mul]
          refine Finset.sum_congr rfl fun u _ => by dsimp only; rw [← Finset.mul_sum]
      _ = (1 - (1 / 2 : ℝ) ^ M) ^ t * (1 - (1 / 2 : ℝ) ^ M) := by rw [ih, h1d]
      _ = (1 - (1 / 2 : ℝ) ^ M) ^ (t + 1) := (pow_succ _ t).symm

/-- Every product-box probability is bounded above by the exact `Geom(1/2)^t` law `syrTupleLaw t P`. -/
theorem geomBoxProb_le_syrTupleLaw (t M : ℕ) (P : List ℕ → Prop) :
    geomBoxProb t M P ≤ syrTupleLaw t P := by
  classical
  have hbdd : BddAbove (Set.range (syrTupleLawTrunc t P)) := by
    refine ⟨1, ?_⟩; rintro _ ⟨L, rfl⟩
    have hle := syrTupleLaw_le_one t P
    have hmem : syrTupleLawTrunc t P L ≤ syrTupleLaw t P := by
      unfold syrTupleLaw
      -- Use monotonicity + universal bound `1` directly:
      have hbd1 : BddAbove (Set.range (syrTupleLawTrunc t P)) := by
        refine ⟨1, ?_⟩; rintro _ ⟨L', rfl⟩
        unfold syrTupleLawTrunc
        by_cases ht0 : t = 0
        · simp only [ht0, ↓reduceIte]; split_ifs <;> norm_num
        · simp only [ht0, ↓reduceIte]
          have h1 : ∀ S ∈ Finset.range L',
              ∑ _u ∈ (Finset.univ : Finset (Fin t → Fin S)).filter
                (fun u => (∑ i : Fin t, ((u i).val + 1)) = S ∧ P (List.ofFn (fun i : Fin t => (u i).val + 1))),
                (1 / 2 : ℝ) ^ S ≤ syrSumProb t S := by
            intro S _
            rw [syrSumProb_eq_trunc (Nat.pos_of_ne_zero ht0) le_rfl]
            have hwt : ∀ u ∈ (Finset.univ : Finset (Fin t → Fin S)).filter
                (fun u => (∑ i : Fin t, ((u i).val + 1)) = S ∧ P (List.ofFn (fun i : Fin t => (u i).val + 1))),
                (1 / 2 : ℝ) ^ S = geomTupleWeight u := fun u hu => by
              unfold geomTupleWeight; rw [(Finset.mem_filter.mp hu).2.1]
            rw [Finset.sum_congr rfl hwt]
            exact Finset.sum_le_sum_of_subset_of_nonneg
              (fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2.1⟩)
              (fun u _ _ => by unfold geomTupleWeight; positivity)
          exact le_trans (Finset.sum_le_sum h1) (sum_syrSumProb_le_one t L')
      exact le_csSup hbd1 ⟨L, rfl⟩
    exact le_trans hmem hle
  refine le_trans ?_ (le_csSup hbdd ⟨t * M + 1, rfl⟩)
  unfold geomBoxProb syrTupleLawTrunc
  by_cases ht0 : t = 0
  · subst ht0
    simp only [Nat.zero_mul, zero_add, Nat.zero_lt_one, true_and, ↓reduceIte]
    have huniq : (Finset.univ : Finset (Fin 0 → Fin M)) = {Fin.elim0} := by
      ext u; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; funext i; exact Fin.elim0 i
    rw [huniq, Finset.sum_singleton]
    have hof : List.ofFn (fun i : Fin 0 => ((Fin.elim0 i : Fin M).val + 1)) = [] := rfl
    have hwt : geomBoxWeight (Fin.elim0 : Fin 0 → Fin M) = 1 := by unfold geomBoxWeight; simp
    rw [hof, hwt]
  · simp only [ht0, ↓reduceIte]
    -- Partition `u : Fin t → Fin M` by total sum `S = ∑ i, ((u i).val + 1) < t * M + 1`:
    have hsum_lt : ∀ u : Fin t → Fin M, ∑ i : Fin t, ((u i).val + 1) < t * M + 1 := fun u => by
      have hle : ∑ i : Fin t, ((u i).val + 1) ≤ ∑ _i : Fin t, M :=
        Finset.sum_le_sum fun i _ => (u i).isLt
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
      omega
    have hpart : (∑ u : Fin t → Fin M,
          @ite ℝ (P (List.ofFn (fun i => (u i).val + 1))) (Classical.propDecidable _) (geomBoxWeight u) 0) =
        ∑ S ∈ Finset.range (t * M + 1),
          ∑ u ∈ (Finset.univ : Finset (Fin t → Fin M)).filter
            (fun u => (∑ i : Fin t, ((u i).val + 1)) = S ∧ P (List.ofFn (fun i => (u i).val + 1))),
            (1 / 2 : ℝ) ^ S := by
      have h1 : ∀ S ∈ Finset.range (t * M + 1),
          ∑ u ∈ (Finset.univ : Finset (Fin t → Fin M)).filter
            (fun u => (∑ i : Fin t, ((u i).val + 1)) = S ∧ P (List.ofFn (fun i => (u i).val + 1))),
            (1 / 2 : ℝ) ^ S =
          ∑ u : Fin t → Fin M,
            if (∑ i : Fin t, ((u i).val + 1)) = S ∧ P (List.ofFn (fun i => (u i).val + 1))
            then geomBoxWeight u else 0 := by
        intro S _
        rw [← Finset.sum_filter]
        refine Finset.sum_congr rfl fun u hu => ?_
        unfold geomBoxWeight
        rw [Finset.prod_pow_eq_pow_sum, (Finset.mem_filter.mp hu).2.1]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_eq_single (∑ i : Fin t, ((u i).val + 1))]
      · split_ifs <;> tauto
      · intro S _ hne
        split_ifs with h
        · exact absurd h.1.symm hne
        · rfl
      · intro hnot; exact absurd (Finset.mem_range.mpr (hsum_lt u)) hnot
    rw [hpart]
    refine Finset.sum_le_sum fun S _ => ?_
    -- Embed `u : Fin t → Fin M` with sum `S` injectively into `Fin t → Fin S`:
    let F_M := (Finset.univ : Finset (Fin t → Fin M)).filter
      (fun u => (∑ i : Fin t, ((u i).val + 1)) = S ∧ P (List.ofFn (fun i => (u i).val + 1)))
    let F_S := (Finset.univ : Finset (Fin t → Fin S)).filter
      (fun u => (∑ i : Fin t, ((u i).val + 1)) = S ∧ P (List.ofFn (fun i => (u i).val + 1)))
    rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    suffices hcard : F_M.card ≤ F_S.card by exact_mod_cast hcard
    have hle_S : ∀ u ∈ F_M, ∀ i : Fin t, (u i).val < S := by
      intro u hu i
      have hsum : (∑ j : Fin t, ((u j).val + 1)) = S := (Finset.mem_filter.mp hu).2.1
      have hsingle : (u i).val + 1 ≤ ∑ j : Fin t, ((u j).val + 1) :=
        Finset.single_le_sum (f := fun j : Fin t => (u j).val + 1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
    by_cases hS0 : S = 0
    · have hempty : F_M = ∅ := by
        ext u; simp only [Finset.notMem_empty, iff_false]
        intro hu
        have hlt := hle_S u hu ⟨0, Nat.pos_of_ne_zero ht0⟩
        omega
      rw [hempty, Finset.card_empty]; exact Nat.zero_le _
    · have hSpos : 0 < S := Nat.pos_of_ne_zero hS0
      refine Finset.card_le_card_of_injOn
        (fun u i => if h : (u i).val < S then (⟨(u i).val, h⟩ : Fin S) else ⟨0, hSpos⟩) ?_ ?_
      · intro u hu
        have hlt := hle_S u hu
        have hEq_fn : (fun i : Fin t =>
            ((if h : (u i).val < S then (⟨(u i).val, h⟩ : Fin S) else ⟨0, hSpos⟩).val + 1)) =
            fun i : Fin t => (u i).val + 1 := by
          funext i; simp only [hlt i, ↓reduceDIte]
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
        · simp only [hlt, ↓reduceDIte]; exact (Finset.mem_filter.mp hu).2.1
        · rw [hEq_fn]; exact (Finset.mem_filter.mp hu).2.2
      · intro u₁ h1 u₂ h2 hEq
        funext i
        have hlt1 := hle_S u₁ h1 i; have hlt2 := hle_S u₂ h2 i
        have hi := congrFun hEq i
        simp only [hlt1, hlt2, ↓reduceDIte] at hi
        exact Fin.ext (congrArg (fun x : Fin S => x.val) hi)

/-- **Theorem 1.2 (`geomBoxExp_sqrt_syrDrift_le_eleven`) — Uniform Exact Integer `s = 1/2` Bound**:
for ALL `t : ℕ` and ALL finite truncations `M : ℕ`:
`geomBoxExp t M (fun u => Real.sqrt (syrDrift u)) ≤ 11`! -/
theorem geomBoxExp_sqrt_syrDrift_le_eleven (t M : ℕ) :
    geomBoxExp t M (fun u => Real.sqrt (syrDrift u)) ≤ 11 := by
  obtain ⟨hrt2, hrt3, he_lt, he_1120, hr_1920⟩ := syr_half_contraction_rational_bounds
  -- 1D geometric sum bound `∑_{v=1}^M (1/2)^v * (1 / √(2^v)) < 1 / (2√2 - 1) < 29/53`:
  have hsum1d : ∑ v : Fin M, (1 / 2 : ℝ) ^ (v.val + 1) / Real.sqrt ((2 : ℝ) ^ (v.val + 1)) ≤
      (1 : ℝ) / (2 * Real.sqrt 2 - 1) := by
    have hq_pos : 0 < (1 : ℝ) / (2 * Real.sqrt 2) := by positivity
    have hq_lt1 : (1 : ℝ) / (2 * Real.sqrt 2) < 1 := by
      rw [div_lt_one (by positivity)]; linarith only [hrt2]
    have hrt_pow : ∀ n : ℕ, Real.sqrt ((2 : ℝ) ^ n) = (Real.sqrt 2) ^ n := fun n => by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ, Real.sqrt_mul (by positivity), ih, pow_succ]
    have hterm : ∀ k : ℕ, (1 / 2 : ℝ) ^ (k + 1) / Real.sqrt ((2 : ℝ) ^ (k + 1)) =
        ((1 : ℝ) / (2 * Real.sqrt 2)) ^ (k + 1) := fun k => by
      rw [hrt_pow, div_pow, one_pow, div_pow, one_pow, mul_pow, div_div]
    have hrange : ∑ v : Fin M, (1 / 2 : ℝ) ^ (v.val + 1) / Real.sqrt ((2 : ℝ) ^ (v.val + 1)) =
        ∑ k ∈ Finset.range M, ((1 : ℝ) / (2 * Real.sqrt 2)) ^ (k + 1) := by
      rw [Fin.sum_univ_eq_sum_range (fun k => (1 / 2 : ℝ) ^ (k + 1) / Real.sqrt ((2 : ℝ) ^ (k + 1))) M]
      exact Finset.sum_congr rfl fun k _ => hterm k
    rw [hrange]
    set q : ℝ := 1 / (2 * Real.sqrt 2)
    have hgeom : ∀ n : ℕ, ∑ k ∈ Finset.range n, q ^ (k + 1) = (q / (1 - q)) * (1 - q ^ n) := by
      have h1mq : 1 - q ≠ 0 := by linarith only [hq_lt1]
      intro n; induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, ih, pow_succ q n]
        field_simp [h1mq]; ring
    have hq_div : q / (1 - q) = 1 / (2 * Real.sqrt 2 - 1) := by
      dsimp only [q]
      have hrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      have hden : 2 * Real.sqrt 2 - 1 ≠ 0 := by linarith only [hrt2]
      field_simp [hrt2_pos.ne', hden]
    rw [hgeom M, hq_div]
    have hnn : 0 ≤ q ^ M := pow_nonneg hq_pos.le M
    have hpos : 0 ≤ (1 : ℝ) / (2 * Real.sqrt 2 - 1) := by linarith only [hrt2, div_nonneg zero_le_one (show 0 ≤ 2 * Real.sqrt 2 - 1 by linarith only [hrt2])]
    nlinarith only [hnn, hpos]
  induction t with
  | zero =>
    unfold geomBoxExp
    have huniq : (Finset.univ : Finset (Fin 0 → Fin M)) = {Fin.elim0} := by
      ext u; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; funext i; exact Fin.elim0 i
    rw [huniq, Finset.sum_singleton]
    have hof : List.ofFn (fun i : Fin 0 => ((Fin.elim0 i : Fin M).val + 1)) = [] := rfl
    dsimp only; rw [hof, syrDrift_nil, Real.sqrt_zero, mul_zero]; norm_num
  | succ t ih =>
    let eqv : (Fin (t + 1) → Fin M) ≃ (Fin t → Fin M) × Fin M :=
      { toFun := fun u => (fun i => u i.castSucc, u (Fin.last t))
        invFun := fun p => Fin.snoc p.1 p.2
        left_inv := fun u => by
          funext i; refine Fin.lastCases ?_ ?_ i <;> [simp; (intro j; simp)]
        right_inv := fun ⟨u, v⟩ => by ext i <;> simp }
    have hlist : ∀ u : Fin (t + 1) → Fin M,
        List.ofFn (fun i => (u i).val + 1) =
          List.ofFn (fun i : Fin t => ((eqv u).1 i).val + 1) ++ [(eqv u).2.val + 1] := fun u => by
      dsimp only [eqv]; rw [List.ofFn_succ', List.concat_eq_append]
      rfl
    have hwt : ∀ u : Fin (t + 1) → Fin M,
        geomBoxWeight u = geomBoxWeight (eqv u).1 * (1 / 2 : ℝ) ^ ((eqv u).2.val + 1) := fun u => by
      unfold geomBoxWeight; exact Fin.prod_univ_castSucc (fun i => (1 / 2 : ℝ) ^ ((u i).val + 1))
    -- Elementary `√((3 z + 1) / 2^v) ≤ (1 + √3 * √z) / √(2^v)` for `z ≥ 0`:
    have hsqrt_step : ∀ (z : ℝ) (v : ℕ), 0 ≤ z →
        Real.sqrt ((3 * z + 1) / (2 : ℝ) ^ v) ≤ (1 + Real.sqrt 3 * Real.sqrt z) / Real.sqrt ((2 : ℝ) ^ v) := by
      intro z v hz
      rw [Real.sqrt_div (by positivity)]
      apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
      have hsq : 3 * z + 1 ≤ (1 + Real.sqrt 3 * Real.sqrt z) ^ 2 := by
        have h1 : (1 + Real.sqrt 3 * Real.sqrt z) ^ 2 =
            1 + 2 * Real.sqrt 3 * Real.sqrt z + (Real.sqrt 3 ^ 2) * (Real.sqrt z ^ 2) := by ring
        rw [h1, Real.sq_sqrt (by norm_num), Real.sq_sqrt hz]
        have hnn : 0 ≤ 2 * Real.sqrt 3 * Real.sqrt z := by positivity
        linarith only [hnn]
      calc Real.sqrt (3 * z + 1) ≤ Real.sqrt ((1 + Real.sqrt 3 * Real.sqrt z) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = 1 + Real.sqrt 3 * Real.sqrt z := Real.sqrt_sq (by positivity)
    have htot_le1 : ∑ u : Fin t → Fin M, geomBoxWeight u ≤ 1 := by
      have h1 := geomBoxProb_univ t M
      unfold geomBoxProb at h1; simp only [↓reduceIte] at h1
      rw [h1]
      have hle1 : (1 / 2 : ℝ) ^ M ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hnn0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ M := by positivity
      exact pow_le_one₀ (by linarith only [hle1]) (by linarith only [hnn0])
    have hstep_exp : geomBoxExp (t + 1) M (fun u => Real.sqrt (syrDrift u)) ≤
        (∑ v : Fin M, (1 / 2 : ℝ) ^ (v.val + 1) / Real.sqrt ((2 : ℝ) ^ (v.val + 1))) *
        (1 + Real.sqrt 3 * geomBoxExp t M (fun u => Real.sqrt (syrDrift u))) := by
      unfold geomBoxExp
      have hbij : ∑ u : Fin (t + 1) → Fin M, geomBoxWeight u * Real.sqrt (syrDrift (List.ofFn (fun i => (u i).val + 1))) =
          ∑ p : (Fin t → Fin M) × Fin M,
            geomBoxWeight p.1 * (1 / 2 : ℝ) ^ (p.2.val + 1) *
              Real.sqrt ((3 * syrDrift (List.ofFn (fun i => (p.1 i).val + 1)) + 1) / (2 : ℝ) ^ (p.2.val + 1)) := by
        refine Finset.sum_bij (fun u _ => eqv u) (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ hEq => eqv.injective hEq)
          (fun p _ => ⟨eqv.symm p, Finset.mem_univ _, eqv.apply_symm_apply p⟩) ?_
        intro u _; rw [hlist u, syrDrift_append_singleton, hwt u]
      rw [hbij, Fintype.sum_prod_type (γ := ℝ)]
      calc ∑ u : Fin t → Fin M, ∑ v : Fin M,
              geomBoxWeight u * (1 / 2 : ℝ) ^ (v.val + 1) *
                Real.sqrt ((3 * syrDrift (List.ofFn (fun i => (u i).val + 1)) + 1) / (2 : ℝ) ^ (v.val + 1))
          ≤ ∑ u : Fin t → Fin M, ∑ v : Fin M,
              geomBoxWeight u * (1 / 2 : ℝ) ^ (v.val + 1) *
                ((1 + Real.sqrt 3 * Real.sqrt (syrDrift (List.ofFn (fun i => (u i).val + 1)))) /
                  Real.sqrt ((2 : ℝ) ^ (v.val + 1))) := by
            refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ =>
              mul_le_mul_of_nonneg_left (hsqrt_step _ _ (syrDrift_nonneg _))
                (mul_nonneg (geomBoxWeight_nonneg u) (by positivity))
        _ = (∑ v : Fin M, (1 / 2 : ℝ) ^ (v.val + 1) / Real.sqrt ((2 : ℝ) ^ (v.val + 1))) *
              ((∑ u : Fin t → Fin M, geomBoxWeight u) +
                Real.sqrt 3 * ∑ u : Fin t → Fin M,
                  geomBoxWeight u * Real.sqrt (syrDrift (List.ofFn (fun i => (u i).val + 1)))) := by
            rw [Finset.sum_comm, Finset.sum_mul]
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [_root_.mul_add, Finset.mul_sum, ← mul_assoc, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun u _ => by ring
        _ ≤ (∑ v : Fin M, (1 / 2 : ℝ) ^ (v.val + 1) / Real.sqrt ((2 : ℝ) ^ (v.val + 1))) *
              (1 + Real.sqrt 3 * ∑ u : Fin t → Fin M,
                geomBoxWeight u * Real.sqrt (syrDrift (List.ofFn (fun i => (u i).val + 1)))) := by
            refine mul_le_mul_of_nonneg_left (by linarith only [htot_le1])
              (Finset.sum_nonneg fun _ _ => by positivity)
    have hnn_exp : 0 ≤ geomBoxExp t M (fun u => Real.sqrt (syrDrift u)) :=
      Finset.sum_nonneg fun u _ => mul_nonneg (geomBoxWeight_nonneg u) (Real.sqrt_nonneg _)
    have hprod_le : (∑ v : Fin M, (1 / 2 : ℝ) ^ (v.val + 1) / Real.sqrt ((2 : ℝ) ^ (v.val + 1))) *
        (1 + Real.sqrt 3 * geomBoxExp t M (fun u => Real.sqrt (syrDrift u))) ≤
        (1 : ℝ) / (2 * Real.sqrt 2 - 1) * (1 + Real.sqrt 3 * 11) := by
      refine mul_le_mul hsum1d ?_ (by positivity) (by
        have hpos : 0 < 2 * Real.sqrt 2 - 1 := by linarith only [hrt2]
        exact div_nonneg zero_le_one hpos.le)
      have := mul_le_mul_of_nonneg_left ih (Real.sqrt_nonneg 3)
      linarith only [this]
    have h11 : (1 : ℝ) / (2 * Real.sqrt 2 - 1) * (1 + Real.sqrt 3 * 11) ≤ 11 := by
      have hexp : (1 : ℝ) / (2 * Real.sqrt 2 - 1) * (1 + Real.sqrt 3 * 11) =
          (1 : ℝ) / (2 * Real.sqrt 2 - 1) + 11 * (Real.sqrt 3 / (2 * Real.sqrt 2 - 1)) := by ring
      linarith only [hexp, he_lt, he_1120, hr_1920]
    linarith only [hstep_exp, hprod_le, h11]

/-- **Theorem 1.3 (`syrTupleLaw_syrDrift_lt_three_fourths`) — Exact `p_0 = 1/2048` Drift-Tail Lower Bound**:
for EVERY `t ≥ 1`, under exact i.i.d. `Geom(1/2)^t`:
`1 / 2048 ≤ syrTupleLaw t (fun u => syrDrift u < 3 / 4)`! -/
theorem syrTupleLaw_syrDrift_lt_three_fourths {t : ℕ} (ht : 1 ≤ t) :
    (1 / 2048 : ℝ) ≤ syrTupleLaw t (fun u => syrDrift u < 3 / 4) := by
  obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
  -- For EVERY `M ≥ 12`, `geomBoxProb (t' + 1) M (syrDrift < 3/4) ≥ (1/1024 - (1/2)^M) * (1/2 - t' * (1/2)^M)`:
  have hbox_lb : ∀ M : ℕ, 12 ≤ M →
      ((1 / 1024 : ℝ) - (1 / 2 : ℝ) ^ M) * ((1 / 2 : ℝ) - (t' : ℝ) * (1 / 2 : ℝ) ^ M) ≤
        syrTupleLaw (t' + 1) (fun u => syrDrift u < 3 / 4) := by
    intro M hM12
    -- 1. Last coordinate `v ≥ 11` (`v.val ≥ 10`) has box weight `1/1024 - (1/2)^M`:
    have hv_tail : ∑ v ∈ (Finset.univ : Finset (Fin M)).filter (fun v => 10 ≤ v.val),
        (1 / 2 : ℝ) ^ (v.val + 1) = (1 / 1024 : ℝ) - (1 / 2 : ℝ) ^ M := by
      have htot : ∑ v : Fin M, (1 / 2 : ℝ) ^ (v.val + 1) = 1 - (1 / 2 : ℝ) ^ M := by
        have h := geomBoxProb_univ 1 M
        unfold geomBoxProb geomBoxWeight at h
        simp only [↓reduceIte, pow_one] at h
        rw [← h]
        refine Finset.sum_bij (fun (v : Fin M) _ => (fun _ : Fin 1 => v)) (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ hEq => congrFun hEq 0) (fun u _ => ⟨u 0, Finset.mem_univ _, by funext i; fin_cases i; rfl⟩)
          (fun v _ => by simp)
      have hlo : ∑ v ∈ (Finset.univ : Finset (Fin M)).filter (fun v => v.val < 10),
          (1 / 2 : ℝ) ^ (v.val + 1) = 1 - (1 / 1024 : ℝ) := by
        have hbij : ∑ v ∈ (Finset.univ : Finset (Fin M)).filter (fun v => v.val < 10), (1 / 2 : ℝ) ^ (v.val + 1) =
            ∑ k ∈ Finset.range 10, (1 / 2 : ℝ) ^ (k + 1) := by
          refine Finset.sum_bij (fun v _ => v.val)
            (fun v hv => Finset.mem_range.mpr (Finset.mem_filter.mp hv).2)
            (fun _ _ _ _ hEq => Fin.ext hEq)
            (fun k hk => ⟨⟨k, by have := Finset.mem_range.mp hk; omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩)
            (fun _ _ => rfl)
        rw [hbij]; norm_num [Finset.sum_range_succ]
      have hpart : (Finset.univ : Finset (Fin M)) =
          (Finset.univ : Finset (Fin M)).filter (fun v => v.val < 10) ∪
          (Finset.univ : Finset (Fin M)).filter (fun v => 10 ≤ v.val) := by
        ext v; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]; omega
      have hdisj : Disjoint ((Finset.univ : Finset (Fin M)).filter (fun v => v.val < 10))
          ((Finset.univ : Finset (Fin M)).filter (fun v => 10 ≤ v.val)) :=
        Finset.disjoint_left.mpr fun v h1 h2 => by simp only [Finset.mem_filter] at h1 h2; omega
      have hsum := congrArg (fun s => ∑ v ∈ s, (1 / 2 : ℝ) ^ (v.val + 1)) hpart
      rw [Finset.sum_union hdisj, htot, hlo] at hsum
      linarith only [hsum]
    -- 2. Markov on `geomBoxExp t' M (√syrDrift) ≤ 11` gives `geomBoxProb t' M (√Z < 22) ≥ (1 - 2^{-M})^t' - 1/2`:
    have hmarkov : (1 / 2 : ℝ) - (t' : ℝ) * (1 / 2 : ℝ) ^ M ≤
        geomBoxProb t' M (fun u => Real.sqrt (syrDrift u) < 22) := by
      classical
      have hexp := geomBoxExp_sqrt_syrDrift_le_eleven t' M
      have hbad : 22 * geomBoxProb t' M (fun u => 22 ≤ Real.sqrt (syrDrift u)) ≤ 11 := by
        unfold geomBoxProb
        unfold geomBoxExp at hexp
        rw [Finset.mul_sum]
        refine le_trans ?_ hexp
        refine Finset.sum_le_sum fun u _ => ?_
        dsimp only
        split_ifs with hge
        · have h1 := mul_le_mul_of_nonneg_left hge (geomBoxWeight_nonneg u)
          linarith only [h1]
        · rw [mul_zero]; exact mul_nonneg (geomBoxWeight_nonneg u) (Real.sqrt_nonneg _)
      have hcompl : geomBoxProb t' M (fun u => Real.sqrt (syrDrift u) < 22) +
          geomBoxProb t' M (fun u => 22 ≤ Real.sqrt (syrDrift u)) = (1 - (1 / 2 : ℝ) ^ M) ^ t' := by
        rw [← geomBoxProb_univ t' M]
        unfold geomBoxProb
        simp only [↓reduceIte]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u _ => ?_
        by_cases h : Real.sqrt (syrDrift (List.ofFn (fun i => (u i).val + 1))) < 22
        · have hnot : ¬ (22 ≤ Real.sqrt (syrDrift (List.ofFn (fun i => (u i).val + 1)))) := not_le.mpr h
          simp only [h, hnot, ↓reduceIte, add_zero]
        · have hge : 22 ≤ Real.sqrt (syrDrift (List.ofFn (fun i => (u i).val + 1))) := not_lt.mp h
          simp only [h, hge, ↓reduceIte, zero_add]
      -- Bernoulli inequality `1 - t' * (1/2)^M ≤ (1 - (1/2)^M)^t'`:
      have hbern : 1 - (t' : ℝ) * (1 / 2 : ℝ) ^ M ≤ (1 - (1 / 2 : ℝ) ^ M) ^ t' := by
        have hq0 : 0 ≤ (1 / 2 : ℝ) ^ M := by positivity
        have hq1 : (1 / 2 : ℝ) ^ M ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        have hgen : ∀ n : ℕ, 1 - (n : ℝ) * (1 / 2 : ℝ) ^ M ≤ (1 - (1 / 2 : ℝ) ^ M) ^ n := by
          intro n; induction n with
          | zero => simp
          | succ k ihk =>
            rw [pow_succ, Nat.cast_succ]
            have hnn : 0 ≤ (k : ℝ) * ((1 / 2 : ℝ) ^ M) ^ 2 := by positivity
            nlinarith only [ihk, hq0, hq1, hnn]
        exact hgen t'
      linarith only [hbad, hcompl, hbern]
    -- 3. Combine independent product `v ≥ 11 ∧ √Z_{t'} < 22 ⇒ syrDrift < 3/4`:
    refine le_trans ?_ (geomBoxProb_le_syrTupleLaw (t' + 1) M (fun u => syrDrift u < 3 / 4))
    let eqv : (Fin (t' + 1) → Fin M) ≃ (Fin t' → Fin M) × Fin M :=
      { toFun := fun u => (fun i => u i.castSucc, u (Fin.last t'))
        invFun := fun p => Fin.snoc p.1 p.2
        left_inv := fun u => by funext i; refine Fin.lastCases ?_ ?_ i <;> [simp; (intro j; simp)]
        right_inv := fun ⟨u, v⟩ => by ext i <;> simp }
    have hlist : ∀ u : Fin (t' + 1) → Fin M,
        List.ofFn (fun i => (u i).val + 1) =
          List.ofFn (fun i : Fin t' => ((eqv u).1 i).val + 1) ++ [(eqv u).2.val + 1] := fun u => by
      dsimp only [eqv]; rw [List.ofFn_succ', List.concat_eq_append]
      rfl
    have hwt : ∀ u : Fin (t' + 1) → Fin M,
        geomBoxWeight u = geomBoxWeight (eqv u).1 * (1 / 2 : ℝ) ^ ((eqv u).2.val + 1) := fun u => by
      unfold geomBoxWeight; exact Fin.prod_univ_castSucc (fun i => (1 / 2 : ℝ) ^ ((u i).val + 1))
    have himp : ∀ (z : ℝ) (v : ℕ), 0 ≤ z → Real.sqrt z < 22 → 10 ≤ v →
        (3 * z + 1) / (2 : ℝ) ^ (v + 1) < 3 / 4 := by
      intro z v hz hlt hv10
      have hz_lt : z < 484 := by
        have hsq : Real.sqrt z ^ 2 < 22 ^ 2 := sq_lt_sq' (by linarith [Real.sqrt_nonneg z]) hlt
        rw [Real.sq_sqrt hz] at hsq; linarith only [hsq]
      have h2v_ge : (2048 : ℝ) ≤ (2 : ℝ) ^ (v + 1) := by
        calc (2048 : ℝ) = (2 : ℝ) ^ 11 := by norm_num
          _ ≤ (2 : ℝ) ^ (v + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      rw [div_lt_iff₀ (by positivity)]
      linarith only [hz_lt, h2v_ge]
    have hprod_le : (∑ v ∈ (Finset.univ : Finset (Fin M)).filter (fun v => 10 ≤ v.val), (1 / 2 : ℝ) ^ (v.val + 1)) *
        geomBoxProb t' M (fun u => Real.sqrt (syrDrift u) < 22) ≤
        geomBoxProb (t' + 1) M (fun u => syrDrift u < 3 / 4) := by
      classical
      unfold geomBoxProb
      have hlhs_eq : (∑ v ∈ (Finset.univ : Finset (Fin M)).filter (fun v => 10 ≤ v.val), (1 / 2 : ℝ) ^ (v.val + 1)) *
            (∑ u : Fin t' → Fin M,
              @ite ℝ (Real.sqrt (syrDrift (List.ofFn (fun i => (u i).val + 1))) < 22)
                (Classical.propDecidable _) (geomBoxWeight u) 0) =
          ∑ p : (Fin t' → Fin M) × Fin M,
            if Real.sqrt (syrDrift (List.ofFn (fun i => (p.1 i).val + 1))) < 22 ∧ 10 ≤ p.2.val
            then geomBoxWeight p.1 * (1 / 2 : ℝ) ^ (p.2.val + 1) else 0 := by
        rw [Fintype.sum_prod_type (γ := ℝ), Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun v _ => ?_
        dsimp only
        by_cases h1 : Real.sqrt (syrDrift (List.ofFn (fun i => (u i).val + 1))) < 22
        · by_cases h2 : 10 ≤ v.val
          · simp only [h1, h2, and_self, ↓reduceIte]; ring
          · simp only [h1, h2, and_false, ↓reduceIte, zero_mul]
        · by_cases h2 : 10 ≤ v.val
          · simp only [h1, h2, false_and, ↓reduceIte, mul_zero]
          · simp only [h1, h2, and_self, ↓reduceIte, mul_zero]
      have hrhs_eq : (∑ u : Fin (t' + 1) → Fin M,
            @ite ℝ (syrDrift (List.ofFn (fun i => (u i).val + 1)) < 3 / 4)
              (Classical.propDecidable _) (geomBoxWeight u) 0) =
          ∑ p : (Fin t' → Fin M) × Fin M,
            @ite ℝ ((3 * syrDrift (List.ofFn (fun i => (p.1 i).val + 1)) + 1) / (2 : ℝ) ^ (p.2.val + 1) < 3 / 4)
              (Classical.propDecidable _) (geomBoxWeight p.1 * (1 / 2 : ℝ) ^ (p.2.val + 1)) 0 := by
        refine Finset.sum_bij (fun u _ => eqv u) (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ hEq => eqv.injective hEq)
          (fun p _ => ⟨eqv.symm p, Finset.mem_univ _, eqv.apply_symm_apply p⟩) ?_
        intro u _; rw [hlist u, syrDrift_append_singleton, hwt u]
      rw [hlhs_eq, hrhs_eq]
      refine Finset.sum_le_sum fun p _ => ?_
      split_ifs with h1 h2 h2
      · exact le_rfl
      · exact absurd (himp _ _ (syrDrift_nonneg _) h1.1 h1.2) h2
      · exact mul_nonneg (geomBoxWeight_nonneg p.1) (by positivity)
      · exact le_rfl
    have hv_nn : 0 ≤ (1 / 1024 : ℝ) - (1 / 2 : ℝ) ^ M := by
      have hle : (1 / 2 : ℝ) ^ M ≤ (1 / 2 : ℝ) ^ 12 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hM12
      linarith only [hle, show (1 / 2 : ℝ) ^ 12 = 1 / 4096 by norm_num]
    rw [← hv_tail] at hv_nn ⊢
    exact le_trans (mul_le_mul_of_nonneg_left hmarkov hv_nn) hprod_le
  -- Let `M → ∞`: for every `ε > 0`, choosing `M` large gives `1 / 2048 - ε ≤ syrTupleLaw`:
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set M : ℕ := max 12 (⌈((t' : ℝ) + 1) / ε⌉₊ + 1)
  have hM12 : 12 ≤ M := le_max_left _ _
  have h2M_gt : ((t' : ℝ) + 1) / ε < (2 : ℝ) ^ M := by
    have h1 : (M : ℝ) < (2 : ℝ) ^ M := by
      have hnat : M < 2 ^ M := Nat.lt_two_pow_self
      exact_mod_cast hnat
    have h2 : ((t' : ℝ) + 1) / ε < (M : ℝ) := by
      have ha := Nat.le_ceil (((t' : ℝ) + 1) / ε)
      have hM_ge : ⌈((t' : ℝ) + 1) / ε⌉₊ + 1 ≤ M := le_max_right 12 _
      have hb : (⌈((t' : ℝ) + 1) / ε⌉₊ : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast hM_ge
      linarith only [ha, hb]
    linarith only [h1, h2]
  have hinv_lt : ((t' : ℝ) + 1) * (1 / 2 : ℝ) ^ M < ε := by
    rw [one_div, inv_pow, ← div_eq_mul_inv, div_lt_iff₀ (by positivity)]
    have := (div_lt_iff₀ hε).mp h2M_gt; linarith only [this]
  have hlb := hbox_lb M hM12
  have hdiff : (1 / 2048 : ℝ) - ((1 / 1024 : ℝ) - (1 / 2 : ℝ) ^ M) * ((1 / 2 : ℝ) - (t' : ℝ) * (1 / 2 : ℝ) ^ M) ≤
      ((t' : ℝ) + 1) * (1 / 2 : ℝ) ^ M := by
    have hnn1 : 0 ≤ (t' : ℝ) * ((1 / 2 : ℝ) ^ M) ^ 2 := by positivity
    have hnn2 : 0 ≤ (1 / 2 : ℝ) ^ M := by positivity
    have hnn3 : 0 ≤ (t' : ℝ) * (1 / 2 : ℝ) ^ M := by positivity
    nlinarith only [hnn1, hnn2, hnn3]
  linarith only [hlb, hdiff, hinv_lt]

/-- Complement-intersection inequality for `syrTupleLaw`:
`syrTupleLaw t A - syrTupleLaw t (fun u => ¬ B u) ≤ syrTupleLaw t (fun u => A u ∧ B u)`. -/
private theorem syrTupleLaw_inter_ge (t : ℕ) (A B : List ℕ → Prop) :
    syrTupleLaw t A - syrTupleLaw t (fun u => ¬ B u) ≤ syrTupleLaw t (fun u => A u ∧ B u) := by
  classical
  have htrunc : ∀ L : ℕ,
      syrTupleLawTrunc t A L ≤
        syrTupleLawTrunc t (fun u => A u ∧ B u) L + syrTupleLawTrunc t (fun u => ¬ B u) L := by
    intro L; unfold syrTupleLawTrunc
    by_cases ht0 : t = 0
    · simp only [ht0, ↓reduceIte]
      by_cases hL : 0 < L <;> by_cases hA : A [] <;> by_cases hB : B [] <;> simp [hL, hA, hB]
    · simp only [ht0, ↓reduceIte]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun S _ => ?_
      rw [Finset.sum_const, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul, ← add_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      suffices hcard :
          ((Finset.univ : Finset (Fin t → Fin S)).filter
            (fun u => (∑ i : Fin t, ((u i).val + 1)) = S ∧ A (List.ofFn (fun i => (u i).val + 1)))).card ≤
          ((Finset.univ : Finset (Fin t → Fin S)).filter
            (fun u => (∑ i : Fin t, ((u i).val + 1)) = S ∧ A (List.ofFn (fun i => (u i).val + 1)) ∧ B (List.ofFn (fun i => (u i).val + 1)))).card +
          ((Finset.univ : Finset (Fin t → Fin S)).filter
            (fun u => (∑ i : Fin t, ((u i).val + 1)) = S ∧ ¬ B (List.ofFn (fun i => (u i).val + 1)))).card by
        exact_mod_cast hcard
      refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
      intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hu ⊢
      by_cases hB : B (List.ofFn (fun i => (u i).val + 1))
      · exact Or.inl ⟨hu.1, hu.2, hB⟩
      · exact Or.inr ⟨hu.1, hB⟩
  have hbdd : ∀ P : List ℕ → Prop, BddAbove (Set.range (syrTupleLawTrunc t P)) := fun P => by
    refine ⟨1, ?_⟩; rintro _ ⟨L, rfl⟩
    unfold syrTupleLawTrunc
    by_cases ht0 : t = 0
    · simp only [ht0, ↓reduceIte]; split_ifs <;> norm_num
    · simp only [ht0, ↓reduceIte]
      have h1 : ∀ S ∈ Finset.range L,
          ∑ _u ∈ (Finset.univ : Finset (Fin t → Fin S)).filter
            (fun u => (∑ i : Fin t, ((u i).val + 1)) = S ∧ P (List.ofFn (fun i : Fin t => (u i).val + 1))),
            (1 / 2 : ℝ) ^ S ≤ syrSumProb t S := by
        intro S _
        rw [syrSumProb_eq_trunc (Nat.pos_of_ne_zero ht0) le_rfl]
        have hwt : ∀ u ∈ (Finset.univ : Finset (Fin t → Fin S)).filter
            (fun u => (∑ i : Fin t, ((u i).val + 1)) = S ∧ P (List.ofFn (fun i : Fin t => (u i).val + 1))),
            (1 / 2 : ℝ) ^ S = geomTupleWeight u := fun u hu => by
          unfold geomTupleWeight; rw [(Finset.mem_filter.mp hu).2.1]
        rw [Finset.sum_congr rfl hwt]
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2.1⟩)
          (fun u _ _ => by unfold geomTupleWeight; positivity)
      exact le_trans (Finset.sum_le_sum h1) (sum_syrSumProb_le_one t L)
  have hle : syrTupleLaw t A ≤ syrTupleLaw t (fun u => A u ∧ B u) + syrTupleLaw t (fun u => ¬ B u) := by
    unfold syrTupleLaw
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨L, rfl⟩
    exact le_trans (htrunc L) (add_le_add (le_csSup (hbdd _) ⟨L, rfl⟩) (le_csSup (hbdd _) ⟨L, rfl⟩))
  linarith only [hle]

/-- Any sum-only event on `syrTupleLaw t` is bounded above by `syrSumLaw t`. -/
private theorem syrTupleLaw_sum_le_syrSumLaw (t : ℕ) (E : ℕ → Prop) :
    syrTupleLaw t (fun u => E u.sum) ≤ syrSumLaw t E := by
  classical
  unfold syrTupleLaw
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨L, rfl⟩
  refine le_trans ?_ (le_csSup (syrSumLawTrunc_bddAbove t E) ⟨L, rfl⟩)
  unfold syrTupleLawTrunc syrSumLawTrunc
  by_cases ht0 : t = 0
  · subst ht0; simp only [List.sum_nil, ↓reduceIte]
    by_cases h : 0 < L ∧ E 0
    · simp only [h]
      have h0 : 0 ∈ (Finset.range L).filter E := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h.1, h.2⟩
      calc (1 : ℝ) = syrSumProb 0 0 := by simp [syrSumProb]
        _ ≤ ∑ S ∈ (Finset.range L).filter E, syrSumProb 0 S :=
            Finset.single_le_sum (fun S _ => syrSumProb_nonneg 0 S) h0
    · simp only [h]
      exact Finset.sum_nonneg fun S _ => syrSumProb_nonneg 0 S
  · simp only [ht0, ↓reduceIte]
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun S _ => ?_
    have hlist_sum : ∀ u : Fin t → Fin S, (List.ofFn (fun i => (u i).val + 1)).sum = ∑ i : Fin t, ((u i).val + 1) := by
      intro u
      have : ∀ {m : ℕ} (f : Fin m → ℕ), (List.ofFn f).sum = ∑ i : Fin m, f i := by
        intro m; induction m with
        | zero => intro _; simp
        | succ m ihm => intro f; rw [List.ofFn_succ, List.sum_cons, Fin.sum_univ_succ, ihm]
      exact this _
    by_cases hES : E S
    · simp only [hES, ↓reduceIte]
      rw [syrSumProb_eq_trunc (Nat.pos_of_ne_zero ht0) le_rfl]
      have hwt : ∀ u ∈ (Finset.univ : Finset (Fin t → Fin S)).filter
          (fun u => (∑ i : Fin t, ((u i).val + 1)) = S ∧ E (List.ofFn (fun i : Fin t => (u i).val + 1)).sum),
          (1 / 2 : ℝ) ^ S = geomTupleWeight u := fun u hu => by
        unfold geomTupleWeight; rw [(Finset.mem_filter.mp hu).2.1]
      rw [Finset.sum_congr rfl hwt]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2.1⟩)
        (fun u _ _ => by unfold geomTupleWeight; positivity)
    · simp only [hES, ↓reduceIte]
      have hempty : (Finset.univ : Finset (Fin t → Fin S)).filter
          (fun u => (∑ i : Fin t, ((u i).val + 1)) = S ∧ E (List.ofFn (fun i : Fin t => (u i).val + 1)).sum) = ∅ := by
        ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨hsum, hE⟩; rw [hlist_sum, hsum] at hE; exact hES hE
      rw [hempty, Finset.sum_empty]

/-- The deterministic witness event for the `c_* = 1 / log(4/3)` converse:
`converseEvent X t u := 4 * 3^t * X < 2^(u.sum) ∧ syrDrift u < 3/4`. -/
def converseEvent (X t : ℕ) (u : List ℕ) : Prop :=
  4 * 3 ^ t * X < 2 ^ u.sum ∧ syrDrift u < 3 / 4

/-- **Theorem 1.4 (`probOddIcc_converseEvent_eq_zero`) — Exact Zero-Collatz Deterministic Obstruction**:
for EVERY `X : ℕ` and EVERY `t : ℕ`, EVERY odd `N ∈ oddIcc X` satisfies `syracuseIter t N ≥ 1`,
forcing `probOddIcc X (fun N => converseEvent X t (syracuseVals t N)) = 0` IDENTICALLY! -/
theorem probOddIcc_converseEvent_eq_zero (X t : ℕ) :
    probOddIcc X (fun N => converseEvent X t (syracuseVals t N)) = 0 := by
  classical
  have hnone : ∀ N ∈ oddIcc X, ¬ converseEvent X t (syracuseVals t N) := by
    intro N hN ⟨hpow, hdrift⟩
    have hNIcc := (Finset.mem_filter.mp hN).1
    have hNodd : Odd N := (Finset.mem_filter.mp hN).2
    have hN_le : N ≤ X := (Finset.mem_Icc.mp hNIcc).2
    have hpos : 1 ≤ syracuseIter t N := syracuseIter_pos_of_odd hNodd
    have hposR : (1 : ℝ) ≤ (syracuseIter t N : ℝ) := by exact_mod_cast hpos
    rw [syracuseIter_eq_affine t N] at hposR
    have hpowR : (4 : ℝ) * (3 : ℝ) ^ t * (X : ℝ) < (2 : ℝ) ^ (syracuseVals t N).sum := by exact_mod_cast hpow
    have hN_leR : (N : ℝ) ≤ (X : ℝ) := by exact_mod_cast hN_le
    have hfrac : ((3 : ℝ) ^ t / (2 : ℝ) ^ (syracuseVals t N).sum) * (N : ℝ) < 1 / 4 := by
      have h1 : (3 : ℝ) ^ t * (N : ℝ) ≤ (3 : ℝ) ^ t * (X : ℝ) := mul_le_mul_of_nonneg_left hN_leR (by positivity)
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      linarith only [h1, hpowR]
    linarith only [hposR, hfrac, hdrift]
  rw [probOddIcc_congr X (Q := fun _ => False) fun N hN => by simp [hnone N hN]]
  unfold probOddIcc; simp

/-- Helper: two-sided Chernoff tail bound for `syrSumLaw t (fun S => ¬ (|S - 2t| ≤ r))` with opaque parameters. -/
private theorem syrSumLaw_two_sided_chernoff_tail {t : ℕ} (ht1 : 1 ≤ t) {r : ℝ} (hr : 0 ≤ r) :
    syrSumLaw t (fun S => ¬ (|(S : ℝ) - 2 * (t : ℝ)| ≤ r)) ≤
      2 * (Real.exp (-(r ^ 2 / (12 * (t : ℝ)))) + Real.exp (-(r / 6))) := by
  let M_cut : ℕ := ⌊2 * (t : ℝ) + r⌋₊ + 1
  have hM_gt : 2 * (t : ℝ) + r < (M_cut : ℝ) := by
    dsimp only [M_cut]; push_cast; exact Nat.lt_floor_add_one _
  have hch := syrSumProb_two_sided_chernoff (M := M_cut) ht1 hr hM_gt
  have hgood : ∑ S ∈ (Finset.range M_cut).filter (fun S : ℕ => |(S : ℝ) - 2 * (t : ℝ)| ≤ r), syrSumProb t S ≤
      syrSumLaw t (fun S => |(S : ℝ) - 2 * (t : ℝ)| ≤ r) := by
    have htr := le_csSup (syrSumLawTrunc_bddAbove t (fun S => |(S : ℝ) - 2 * (t : ℝ)| ≤ r)) ⟨M_cut, rfl⟩
    have heq : ∑ S ∈ (Finset.range M_cut).filter (fun S : ℕ => |(S : ℝ) - 2 * (t : ℝ)| ≤ r), syrSumProb t S =
        syrSumLawTrunc t (fun S => |(S : ℝ) - 2 * (t : ℝ)| ≤ r) M_cut := by
      unfold syrSumLawTrunc
      exact Finset.sum_congr (Finset.filter_congr_decidable _ _ _) fun _ _ => rfl
    rw [heq]; exact htr
  have hcompl := syrSumLaw_add_compl t (fun S => |(S : ℝ) - 2 * (t : ℝ)| ≤ r)
  linarith only [hch, hgood, hcompl]

/-- **Theorem 1.5 (`multiblock_tv_sharp_converse_one_div_log_four_thirds`) — Exact Information-Theoretic
Sharp Converse `c_* = 1 / log(4/3)` with `p_0 = 1/2048`**:
for EVERY `c > 1 / log(4/3)` (`t(X) := ⌊c * log X⌋₊`):
1. `probOddIcc X (fun N => converseEvent X (t(X)) (syracuseVals (t(X)) N)) = 0` for ALL `X`;
2. `∃ α > 0, ∀ᶠ X in Filter.atTop, (1 / 2048 : ℝ) - 4 * (X : ℝ)^(-α) ≤ |probOddIcc X (fun N => converseEvent X (t(X)) (syracuseVals (t(X)) N)) - syrTupleLaw (t(X)) (converseEvent X (t(X)))|`;
3. In particular, `∀ ε > 0, ∀ᶠ X in Filter.atTop, (1 / 2048 : ℝ) - ε ≤ |probOddIcc X ... - syrTupleLaw ...|`! -/
theorem multiblock_tv_sharp_converse_one_div_log_four_thirds {c : ℝ}
    (hc : 1 / Real.log (4 / 3 : ℝ) < c) :
    (∀ X : ℕ, probOddIcc X (fun N => converseEvent X ⌊c * Real.log (X : ℝ)⌋₊ (syracuseVals ⌊c * Real.log (X : ℝ)⌋₊ N)) = 0) ∧
    (∃ α : ℝ, 0 < α ∧
      ∀ᶠ X : ℕ in Filter.atTop,
        let t := ⌊c * Real.log (X : ℝ)⌋₊
        (1 / 2048 : ℝ) - 4 * (X : ℝ) ^ (-α) ≤
          |probOddIcc X (fun N => converseEvent X t (syracuseVals t N)) -
            syrTupleLaw t (converseEvent X t)|) ∧
    (∀ ε : ℝ, 0 < ε →
      ∀ᶠ X : ℕ in Filter.atTop,
        let t := ⌊c * Real.log (X : ℝ)⌋₊
        (1 / 2048 : ℝ) - ε ≤
          |probOddIcc X (fun N => converseEvent X t (syracuseVals t N)) -
            syrTupleLaw t (converseEvent X t)|) := by
  have hlog43_pos : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog43_eq : Real.log (4 / 3 : ℝ) = 2 * Real.log 2 - Real.log 3 := by
    rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
  have hc_pos : 0 < c := lt_trans (div_pos zero_lt_one hlog43_pos) hc
  obtain ⟨η, hη_def⟩ : ∃ η : ℝ, η = c * Real.log (4 / 3 : ℝ) - 1 := ⟨_, rfl⟩
  have hη_pos : 0 < η := by
    have := (div_lt_iff₀ hlog43_pos).mp hc; linarith only [this, hη_def]
  obtain ⟨δ, hδ_def⟩ : ∃ δ : ℝ, δ = η / (2 * Real.log 2) := ⟨_, rfl⟩
  have hδ_pos : 0 < δ := by rw [hδ_def]; positivity
  obtain ⟨α, hα_def⟩ : ∃ α : ℝ, α = min (δ ^ 2 / (12 * c)) (δ / 6) := ⟨_, rfl⟩
  have hα_pos : 0 < α := by rw [hα_def]; exact lt_min (by positivity) (by positivity)
  have hmain : ∀ᶠ X : ℕ in Filter.atTop,
      let t := ⌊c * Real.log (X : ℝ)⌋₊
      (1 / 2048 : ℝ) - 4 * (X : ℝ) ^ (-α) ≤
        |probOddIcc X (fun N => converseEvent X t (syracuseVals t N)) -
          syrTupleLaw t (converseEvent X t)| := by
    obtain ⟨U₀, hU₀_def⟩ : ∃ U₀ : ℝ, U₀ = max (2 / c) ((4 * Real.log 2 + 2 * Real.log (4 / 3 : ℝ)) / η + 2) := ⟨_, rfl⟩
    refine Filter.eventually_atTop.mpr ⟨⌈Real.exp U₀⌉₊ + 2, fun X hX => ?_⟩
    have hX1 : 1 ≤ X := by omega
    have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX1
    obtain ⟨u, hu_def⟩ : ∃ u : ℝ, u = Real.log (X : ℝ) := ⟨_, rfl⟩
    have hu_ge : U₀ ≤ u := by
      have h1 : Real.exp U₀ ≤ (X : ℝ) := by
        have ha := Nat.le_ceil (Real.exp U₀)
        have hb : (⌈Real.exp U₀⌉₊ : ℝ) + 2 ≤ (X : ℝ) := by exact_mod_cast hX
        linarith only [ha, hb]
      rw [hu_def]; simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos U₀) h1
    have hu_pos : 0 < u := by
      have h1 : 2 / c ≤ U₀ := by rw [hU₀_def]; exact le_max_left _ _
      have h2 : 0 < 2 / c := by positivity
      linarith only [hu_ge, h1, h2]
    obtain ⟨t, ht_def⟩ : ∃ t : ℕ, t = ⌊c * Real.log (X : ℝ)⌋₊ := ⟨_, rfl⟩
    dsimp only
    rw [← ht_def, probOddIcc_converseEvent_eq_zero X t, zero_sub,
      abs_neg, abs_of_nonneg (syrTupleLaw_nonneg t _)]
    have ht_eq_u : t = ⌊c * u⌋₊ := by rw [ht_def, hu_def]
    have ht1 : 1 ≤ t := by
      have h1 : 2 / c ≤ u := le_trans (by rw [hU₀_def]; exact le_max_left _ _) hu_ge
      have h2 : 2 ≤ c * u := by have := (div_le_iff₀ hc_pos).mp h1; linarith only [this]
      have h3 := Nat.lt_floor_add_one (c * u)
      have h4 : (1 : ℝ) ≤ (t : ℝ) := by rw [ht_eq_u]; linarith only [h2, h3]
      exact_mod_cast h4
    have ht_le : (t : ℝ) ≤ c * u := by rw [ht_eq_u]; exact Nat.floor_le (by positivity)
    have ht_gt : c * u - 1 < (t : ℝ) := by rw [ht_eq_u]; exact Nat.sub_one_lt_floor (c * u)
    have hinter : syrTupleLaw t (fun u => syrDrift u < 3 / 4) -
        syrTupleLaw t (fun u => ¬ (4 * 3 ^ t * X < 2 ^ u.sum)) ≤
        syrTupleLaw t (converseEvent X t) := by
      have h := syrTupleLaw_inter_ge t (fun u => syrDrift u < 3 / 4) (fun u => 4 * 3 ^ t * X < 2 ^ u.sum)
      refine le_trans h (syrTupleLaw_mono t fun u hu => ⟨hu.2, hu.1⟩)
    have himp_dev : ∀ S : ℕ, ¬ (4 * 3 ^ t * X < 2 ^ S) → ¬ (|(S : ℝ) - 2 * (t : ℝ)| ≤ δ * u) := by
      intro S hnot habs
      have hle_nat : 2 ^ S ≤ 4 * 3 ^ t * X := not_lt.mp hnot
      have hle_R : (2 : ℝ) ^ S ≤ 4 * (3 : ℝ) ^ t * (X : ℝ) := by exact_mod_cast hle_nat
      have hlog := Real.log_le_log (by positivity) hle_R
      rw [Real.log_pow, Real.log_mul (by positivity) hX_pos.ne', Real.log_mul (by norm_num) (by positivity),
        Real.log_pow, ← hu_def,
        show Real.log 4 = 2 * Real.log 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring] at hlog
      have hS_ge : 2 * (t : ℝ) - δ * u ≤ (S : ℝ) := by linarith only [(abs_le.mp habs).1]
      have hS_log : (2 * (t : ℝ) - δ * u) * Real.log 2 ≤ (S : ℝ) * Real.log 2 :=
        mul_le_mul_of_nonneg_right hS_ge hlog2_pos.le
      have hδu : δ * u * Real.log 2 = (η / 2) * u := by rw [hδ_def]; field_simp [hlog2_pos.ne']
      have ht_log43 : (c * u - 1) * Real.log (4 / 3 : ℝ) < (t : ℝ) * Real.log (4 / 3 : ℝ) :=
        mul_lt_mul_of_pos_right ht_gt hlog43_pos
      have hU2 : (4 * Real.log 2 + 2 * Real.log (4 / 3 : ℝ)) / η < u := by
        have h : (4 * Real.log 2 + 2 * Real.log (4 / 3 : ℝ)) / η + 2 ≤ U₀ := by
          rw [hU₀_def]; exact le_max_right _ _
        linarith only [h, hu_ge]
      have hηu : 4 * Real.log 2 + 2 * Real.log (4 / 3 : ℝ) < η * u := by
        have := (div_lt_iff₀ hη_pos).mp hU2; linarith only [this]
      have hrew : (t : ℝ) * Real.log (4 / 3 : ℝ) = 2 * (t : ℝ) * Real.log 2 - (t : ℝ) * Real.log 3 := by
        rw [hlog43_eq]; ring
      have hc_eq : c * u * Real.log (4 / 3 : ℝ) - u = η * u := by rw [hη_def]; ring
      linarith only [hlog, hS_log, hδu, ht_log43, hηu, hrew, hc_eq]
    have htail : syrTupleLaw t (fun xs => ¬ (4 * 3 ^ t * X < 2 ^ xs.sum)) ≤ 4 * (X : ℝ) ^ (-α) := by
      have h1 : syrTupleLaw t (fun xs => ¬ (4 * 3 ^ t * X < 2 ^ xs.sum)) ≤
          syrSumLaw t (fun S => ¬ (|(S : ℝ) - 2 * (t : ℝ)| ≤ δ * u)) :=
        le_trans
          (syrTupleLaw_mono t (P := fun xs => ¬ (4 * 3 ^ t * X < 2 ^ xs.sum))
            (Q := fun xs => ¬ (|(xs.sum : ℝ) - 2 * (t : ℝ)| ≤ δ * u))
            (fun xs hxs => himp_dev xs.sum hxs))
          (syrTupleLaw_sum_le_syrSumLaw t (fun S => ¬ (|(S : ℝ) - 2 * (t : ℝ)| ≤ δ * u)))
      have h2exp := syrSumLaw_two_sided_chernoff_tail ht1 (by positivity : 0 ≤ δ * u)
      have hα1 : α * u ≤ (δ * u) ^ 2 / (12 * (t : ℝ)) := by
        have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht1
        have hmin1 : α ≤ δ ^ 2 / (12 * c) := by rw [hα_def]; exact min_le_left _ _
        have hs1 := mul_le_mul_of_nonneg_right hmin1 hu_pos.le
        have hs2 : (δ ^ 2 / (12 * c)) * u = (δ * u) ^ 2 / (12 * (c * u)) := by field_simp [hc_pos.ne', hu_pos.ne']
        have hs3 : (δ * u) ^ 2 / (12 * (c * u)) ≤ (δ * u) ^ 2 / (12 * (t : ℝ)) :=
          div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith only [ht_le])
        linarith only [hs1, hs2, hs3]
      have hα2 : α * u ≤ (δ * u) / 6 := by
        have hmin2 : α ≤ δ / 6 := by rw [hα_def]; exact min_le_right _ _
        have h := mul_le_mul_of_nonneg_right hmin2 hu_pos.le
        linarith only [h]
      have he1 := Real.exp_le_exp.mpr (show -((δ * u) ^ 2 / (12 * (t : ℝ))) ≤ -(α * u) by linarith only [hα1])
      have he2 := Real.exp_le_exp.mpr (show -((δ * u) / 6) ≤ -(α * u) by linarith only [hα2])
      have hrpow : Real.exp (-(α * u)) = (X : ℝ) ^ (-α) := by
        rw [Real.rpow_def_of_pos hX_pos, hu_def]; congr 1; ring
      linarith only [h1, h2exp, he1, he2, hrpow]
    have hdrift := syrTupleLaw_syrDrift_lt_three_fourths ht1
    linarith only [hinter, htail, hdrift]
  refine ⟨fun X => probOddIcc_converseEvent_eq_zero X _, ⟨α, hα_pos, hmain⟩, fun ε hε => ?_⟩
  filter_upwards [hmain, Filter.eventually_ge_atTop (⌈Real.exp (Real.log (4 / ε + 1) / α)⌉₊ + 2)] with X hX_main hX_big
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have h4X : 4 * (X : ℝ) ^ (-α) ≤ ε := by
    have h1 : Real.exp (Real.log (4 / ε + 1) / α) ≤ (X : ℝ) := by
      have ha := Nat.le_ceil (Real.exp (Real.log (4 / ε + 1) / α))
      have hb : (⌈Real.exp (Real.log (4 / ε + 1) / α)⌉₊ : ℝ) + 2 ≤ (X : ℝ) := by exact_mod_cast hX_big
      linarith only [ha, hb]
    have hlog := Real.log_le_log (Real.exp_pos _) h1
    rw [Real.log_exp] at hlog
    have hmul := (div_le_iff₀ hα_pos).mp hlog
    have hexp := Real.exp_le_exp.mpr hmul
    rw [Real.exp_log (by positivity), mul_comm (Real.log (X : ℝ)) α] at hexp
    have hrpow : (X : ℝ) ^ α = Real.exp (α * Real.log (X : ℝ)) := by
      rw [Real.rpow_def_of_pos hX_pos]; congr 1; ring
    rw [← hrpow] at hexp
    rw [Real.rpow_neg hX_pos.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hX_pos α)]
    have h4 : 4 / ε ≤ (X : ℝ) ^ α := by linarith only [hexp]
    have := (div_le_iff₀ hε).mp h4; linarith only [this]
  linarith only [hX_main, h4X]

/-- **Theorem 1.6 (`multiblock_tv_exact_phase_transition`) — Exact `c_* = 1 / log(4/3)` Phase Transition**:
combines committed `CollatzMultiBlockTV.tv_fixed_horizon_odd_Icc` (`TV → 0` for EVERY `0 < c < 1 / log(4/3)`)
with `multiblock_tv_sharp_converse_one_div_log_four_thirds` (`TV ≥ 1/2048 - ε` for EVERY `c > 1 / log(4/3)`),
establishing `c_* = 1 / log(4/3)` as the exact sharp information-theoretic TV phase transition! -/
theorem multiblock_tv_exact_phase_transition :
    (∀ {c : ℝ}, 0 < c → c < 1 / Real.log (4 / 3 : ℝ) →
      ∀ A : ℕ, 1 ≤ A → ∃ K : ℝ, 0 < K ∧
        ∀ {X m : ℕ}, 2 ≤ X → m ≤ ⌊c * Real.log (X : ℝ)⌋₊ →
          ∀ E : ℕ → Prop,
            |probOddIcc X (fun N => E (syracuseVals m N).sum) - syrSumLaw m E| ≤
              K * (Real.log (X : ℝ)) ^ (-(A : ℝ))) ∧
    (∀ {c : ℝ}, 1 / Real.log (4 / 3 : ℝ) < c →
      ∀ ε : ℝ, 0 < ε →
        ∀ᶠ X : ℕ in Filter.atTop,
          let t := ⌊c * Real.log (X : ℝ)⌋₊
          (1 / 2048 : ℝ) - ε ≤
            |probOddIcc X (fun N => converseEvent X t (syracuseVals t N)) -
              syrTupleLaw t (converseEvent X t)|) :=
  ⟨fun hc0 hclt A hA => tv_fixed_horizon_odd_Icc A hA hc0 hclt,
   fun hc ε hε => (multiblock_tv_sharp_converse_one_div_log_four_thirds hc).2.2 ε hε⟩

end SharpConverseOneDivLogFourThirds

/-!
## Part 2: Exact Three-Wall Separation & Zero-Error Sawtooth Aldous–Diaconis Cutoff of `Φ_k`

We establish the complete exact three-wall separation across all three canonical observables:
- **Wall 1 (`Φ_k` Sawtooth Cutoff)**: for EVERY `X ≥ 1` and `k ≥ 0` (`q := X / 2^k`, `r := X % 2^k`),
  exact closed-form `TV`, `χ^2`, and `L^2` laws:
  * `phiTV X k = r * (2^k - r) / (2^k * X)` (specializing to `1 - X / 2^k` when `X < 2^k`,
    vanishing iff `2^k ∣ X`, bounded on the `q`-th lobe by `(√(q + 1) - √q)^2`, and exhibiting
    an exact `0 → 1` Aldous–Diaconis cutoff around `k = log_2 X`),
  * `phiChiSq X k = r * (2^k - r) / X^2` (specializing to `2^k / X - 1` when `X < 2^k`),
  * `phiL2Sq X k = phiChiSq X k / 2^k`.
- **Wall 2 (Pair `(S_t, Z_t)`)**: Part 1's exact sharp wall `c_* = 1 / log(4/3)` with
  `1 / (2 log 2) < 1 / log 2 < 1 / log(4/3) < 2 / log(4/3)`.
- **Wall 3 (Scalar `S_t` Alone)**: universal deterministic bound `2^(syracuseVals t N).sum ≤ 4^t * N`
  (`(syracuseVals t N).sum ≤ 2 t + Nat.log 2 N`), proving unconditional scalar-`S_t` TV separation
  `≥ 1/6` whenever `t(X) ≥ (Nat.log 2 X + 1)^2` via committed `CollatzCLT.syrSumLaw_berry_esseen`.
-/

section ThreeWallSeparationAndSawtoothCutoff

/-- Empirical probability of exact `k`-bit compressed Collatz parity word `w` on `[1, X]`. -/
noncomputable def empWordProb (X k : ℕ) (w : Fin k → Bool) : ℝ :=
  probIcc X (fun n => compParityVec k n = w)

/-- Exact total variation distance between the empirical `k`-bit parity word law on `[1, X]`
and uniform `Bern(1/2)^k`. -/
noncomputable def phiTV (X k : ℕ) : ℝ :=
  (1 / 2 : ℝ) * ∑ w : Fin k → Bool, |empWordProb X k w - (1 : ℝ) / (2 : ℝ) ^ k|

/-- Exact chi-squared divergence between the empirical `k`-bit parity word law on `[1, X]`
and uniform `Bern(1/2)^k`. -/
noncomputable def phiChiSq (X k : ℕ) : ℝ :=
  (2 : ℝ) ^ k * ∑ w : Fin k → Bool, (empWordProb X k w - (1 : ℝ) / (2 : ℝ) ^ k) ^ 2

/-- Exact squared `L^2` distance between the empirical `k`-bit parity word law on `[1, X]`
and uniform `Bern(1/2)^k`. -/
noncomputable def phiL2Sq (X k : ℕ) : ℝ :=
  ∑ w : Fin k → Bool, (empWordProb X k w - (1 : ℝ) / (2 : ℝ) ^ k) ^ 2

/-- Exact residue-class multiplicity on `Finset.Icc 1 X` modulo `m ≥ 1`:
residue `a < m` occurs `X / m + 1` times if `1 ≤ a ≤ X % m`, and `X / m` times otherwise. -/
private theorem card_Icc_mod_eq {X m a : ℕ} (ha : a < m) :
    ((Finset.Icc 1 X).filter (fun n => n % m = a)).card =
      if 1 ≤ a ∧ a ≤ X % m then X / m + 1 else X / m := by
  have hm_pos : 0 < m := by omega
  have hdiv : X = m * (X / m) + X % m := (Nat.div_add_mod X m).symm
  have hmod_lt : X % m < m := Nat.mod_lt X hm_pos
  by_cases hhi : 1 ≤ a ∧ a ≤ X % m
  · simp only [hhi.1, hhi.2, and_self, ↓reduceIte]
    have hbij : ((Finset.Icc 1 X).filter (fun n => n % m = a)).card = (Finset.range (X / m + 1)).card := by
      refine Finset.card_bij (fun n _ => n / m) ?_ ?_ ?_
      · intro n hn
        have hnIcc := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
        have hnmod : n % m = a := (Finset.mem_filter.mp hn).2
        have hndiv : n = m * (n / m) + a := by rw [← hnmod]; exact (Nat.div_add_mod n m).symm
        refine Finset.mem_range.mpr ?_
        by_contra hge; push Not at hge
        have h1 : m * (X / m + 1) ≤ m * (n / m) := Nat.mul_le_mul_left m hge
        nlinarith only [h1, hndiv, hdiv, hnIcc.2, hmod_lt, hhi.1]
      · intro n₁ h1 n₂ h2 hEq
        have hm1 : n₁ % m = a := (Finset.mem_filter.mp h1).2
        have hm2 : n₂ % m = a := (Finset.mem_filter.mp h2).2
        have d1 := Nat.div_add_mod n₁ m
        have d2 := Nat.div_add_mod n₂ m
        rw [← d1, ← d2, hEq, hm1, hm2]
      · intro j hj
        have hjlt : j < X / m + 1 := Finset.mem_range.mp hj
        refine ⟨m * j + a, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩
        · omega
        · have hjle : j ≤ X / m := by omega
          have h1 : m * j ≤ m * (X / m) := Nat.mul_le_mul_left m hjle
          omega
        · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt ha]
        · rw [Nat.mul_add_div hm_pos, Nat.div_eq_of_lt ha, add_zero]
    rw [hbij, Finset.card_range]
  · simp only [hhi, ↓reduceIte]
    by_cases ha0 : a = 0
    · subst ha0
      have hbij : ((Finset.Icc 1 X).filter (fun n => n % m = 0)).card = (Finset.range (X / m)).card := by
        refine Finset.card_bij (fun n _ => n / m - 1) ?_ ?_ ?_
        · intro n hn
          have hnIcc := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
          have hnmod : n % m = 0 := (Finset.mem_filter.mp hn).2
          have hndiv : n = m * (n / m) := by
            have := Nat.div_add_mod n m; rw [hnmod, add_zero] at this; exact this.symm
          have hpos : 1 ≤ n / m := by
            by_contra h0; push Not at h0
            have hzero : n / m = 0 := Nat.lt_one_iff.mp h0
            rw [hzero, mul_zero] at hndiv; omega
          have hle : n / m ≤ X / m := by
            by_contra hgt; push Not at hgt
            have h1 : m * (X / m + 1) ≤ m * (n / m) := Nat.mul_le_mul_left m (by omega)
            nlinarith only [h1, hndiv, hdiv, hnIcc.2, hmod_lt]
          exact Finset.mem_range.mpr (by omega)
        · intro n₁ h1 n₂ h2 hEq
          have hn1 := Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1
          have hn2 := Finset.mem_Icc.mp (Finset.mem_filter.mp h2).1
          have hm1 : n₁ % m = 0 := (Finset.mem_filter.mp h1).2
          have hm2 : n₂ % m = 0 := (Finset.mem_filter.mp h2).2
          have d1 : n₁ = m * (n₁ / m) := by
            have := Nat.div_add_mod n₁ m; rw [hm1, add_zero] at this; exact this.symm
          have d2 : n₂ = m * (n₂ / m) := by
            have := Nat.div_add_mod n₂ m; rw [hm2, add_zero] at this; exact this.symm
          have hp1 : 1 ≤ n₁ / m := by
            by_contra h0; push Not at h0
            have hzero : n₁ / m = 0 := Nat.lt_one_iff.mp h0
            rw [hzero, mul_zero] at d1; omega
          have hp2 : 1 ≤ n₂ / m := by
            by_contra h0; push Not at h0
            have hzero : n₂ / m = 0 := Nat.lt_one_iff.mp h0
            rw [hzero, mul_zero] at d2; omega
          have hdiv_eq : n₁ / m = n₂ / m := by omega
          rw [d1, d2, hdiv_eq]
        · intro j hj
          have hjlt : j < X / m := Finset.mem_range.mp hj
          refine ⟨m * (j + 1), Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩
          · nlinarith only [hm_pos]
          · have h1 : m * (j + 1) ≤ m * (X / m) := Nat.mul_le_mul_left m (by omega)
            omega
          · exact Nat.mul_mod_right m (j + 1)
          · rw [Nat.mul_div_right (j + 1) hm_pos]; omega
      rw [hbij, Finset.card_range]
    · have ha1 : 1 ≤ a := by omega
      have hagt : X % m < a := by omega
      have hbij : ((Finset.Icc 1 X).filter (fun n => n % m = a)).card = (Finset.range (X / m)).card := by
        refine Finset.card_bij (fun n _ => n / m) ?_ ?_ ?_
        · intro n hn
          have hnIcc := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
          have hnmod : n % m = a := (Finset.mem_filter.mp hn).2
          have hndiv : n = m * (n / m) + a := by rw [← hnmod]; exact (Nat.div_add_mod n m).symm
          refine Finset.mem_range.mpr ?_
          by_contra hge; push Not at hge
          have h1 : m * (X / m) ≤ m * (n / m) := Nat.mul_le_mul_left m hge
          omega
        · intro n₁ h1 n₂ h2 hEq
          have hm1 : n₁ % m = a := (Finset.mem_filter.mp h1).2
          have hm2 : n₂ % m = a := (Finset.mem_filter.mp h2).2
          have d1 := Nat.div_add_mod n₁ m
          have d2 := Nat.div_add_mod n₂ m
          rw [← d1, ← d2, hEq, hm1, hm2]
        · intro j hj
          have hjlt : j < X / m := Finset.mem_range.mp hj
          refine ⟨m * j + a, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩
          · omega
          · have h1 : m * (j + 1) ≤ m * (X / m) := Nat.mul_le_mul_left m (by omega)
            have h2 : m * j + m = m * (j + 1) := by ring
            omega
          · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt ha]
          · rw [Nat.mul_add_div hm_pos, Nat.div_eq_of_lt ha, add_zero]
      rw [hbij, Finset.card_range]

/-- Exact multiplicity of `compParityVec k r.val` among `n ∈ Finset.Icc 1 X`:
for `r : Fin (2 ^ k)`, `empWordProb X k (compParityVec k r.val)` equals
`(X / 2^k + 1) / X` if `1 ≤ r.val ≤ X % 2^k`, and `(X / 2^k) / X` otherwise. -/
theorem empWordProb_compParityVec (X k : ℕ) (r : Fin (2 ^ k)) :
    empWordProb X k (compParityVec k r.val) =
      (if 1 ≤ r.val ∧ r.val ≤ X % 2 ^ k then ((X / 2 ^ k + 1 : ℕ) : ℝ) else ((X / 2 ^ k : ℕ) : ℝ)) / (X : ℝ) := by
  unfold empWordProb probIcc
  congr 1
  have hbij := compParityVec_bijective k
  have hcard : (@Finset.filter ℕ (fun n => compParityVec k n = compParityVec k r.val)
      (Classical.decPred _) (Finset.Icc 1 X)).card =
      ((Finset.Icc 1 X).filter (fun n => n % 2 ^ k = r.val)).card := by
    congr 1; ext n; simp only [Finset.mem_filter, and_congr_right_iff]; intro _
    constructor
    · intro hEq
      rw [← compParityVec_mod k n] at hEq
      have hlt : n % 2 ^ k < 2 ^ k := Nat.mod_lt n (by positivity)
      exact congrArg Fin.val (hbij.1 (a₁ := ⟨n % 2 ^ k, hlt⟩) (a₂ := r) hEq)
    · intro hmod
      rw [← compParityVec_mod k n, hmod]
  rw [hcard, card_Icc_mod_eq r.isLt]
  split_ifs <;> rfl

/-- Exact cardinality of the high-multiplicity residue set `{r : Fin (2^k) | 1 ≤ r.val ≤ X % 2^k}`. -/
private theorem card_hi_residues (X k : ℕ) :
    ((Finset.univ : Finset (Fin (2 ^ k))).filter (fun r => 1 ≤ r.val ∧ r.val ≤ X % 2 ^ k)).card = X % 2 ^ k := by
  have hmod_lt : X % 2 ^ k < 2 ^ k := Nat.mod_lt X (by positivity)
  have hbij : ((Finset.univ : Finset (Fin (2 ^ k))).filter (fun r => 1 ≤ r.val ∧ r.val ≤ X % 2 ^ k)).card =
      (Finset.range (X % 2 ^ k)).card := by
    refine Finset.card_bij (fun r _ => r.val - 1) ?_ ?_ ?_
    · intro r hr
      have h := (Finset.mem_filter.mp hr).2
      exact Finset.mem_range.mpr (by omega)
    · intro r₁ h1 r₂ h2 hEq
      have hr1 := (Finset.mem_filter.mp h1).2
      have hr2 := (Finset.mem_filter.mp h2).2
      exact Fin.ext (by omega)
    · intro j hj
      have hjlt : j < X % 2 ^ k := Finset.mem_range.mp hj
      refine ⟨⟨j + 1, lt_of_le_of_lt (Nat.succ_le_of_lt hjlt) hmod_lt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨Nat.succ_pos j, Nat.succ_le_of_lt hjlt⟩⟩, by simp⟩
  rw [hbij, Finset.card_range]

/-- **Theorem 2.1 (`phiTV_eq_closed_form`, `phiChiSq_eq_closed_form`, `phiL2Sq_eq_closed_form`) —
Exact Zero-Error Sawtooth Laws of `Φ_k` for ALL `X ≥ 1, k ≥ 0`**:
Writing `r := X % 2^k`:
1. `phiTV X k = r * (2^k - r) / (2^k * X)`,
2. `phiChiSq X k = r * (2^k - r) / X^2`,
3. `phiL2Sq X k = r * (2^k - r) / (2^k * X^2) = phiChiSq X k / 2^k`! -/
theorem phiTV_eq_closed_form {X : ℕ} (hX : 1 ≤ X) (k : ℕ) :
    phiTV X k = ((X % 2 ^ k : ℕ) : ℝ) * ((2 : ℝ) ^ k - ((X % 2 ^ k : ℕ) : ℝ)) / ((2 : ℝ) ^ k * (X : ℝ)) := by
  have hXpos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hdiv : (X : ℝ) = (2 : ℝ) ^ k * ((X / 2 ^ k : ℕ) : ℝ) + ((X % 2 ^ k : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod X (2 ^ k)).symm
  have hr_le : ((X % 2 ^ k : ℕ) : ℝ) ≤ (2 : ℝ) ^ k := by
    exact_mod_cast le_of_lt (Nat.mod_lt X (by positivity : 0 < 2 ^ k))
  have hbij := compParityVec_bijective k
  unfold phiTV
  have hsum_eq : ∑ w : Fin k → Bool, |empWordProb X k w - (1 : ℝ) / (2 : ℝ) ^ k| =
      ∑ r : Fin (2 ^ k), |empWordProb X k (compParityVec k r.val) - (1 : ℝ) / (2 : ℝ) ^ k| := by
    refine (Finset.sum_bij (fun r _ => compParityVec k r.val) (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ hEq => hbij.1 hEq) (fun w _ => by obtain ⟨r, hr⟩ := hbij.2 w; exact ⟨r, Finset.mem_univ _, hr⟩)
      (fun _ _ => rfl)).symm
  rw [hsum_eq]
  let S_hi := (Finset.univ : Finset (Fin (2 ^ k))).filter (fun r => 1 ≤ r.val ∧ r.val ≤ X % 2 ^ k)
  let S_lo := (Finset.univ : Finset (Fin (2 ^ k))).filter (fun r => ¬ (1 ≤ r.val ∧ r.val ≤ X % 2 ^ k))
  have hpart : (Finset.univ : Finset (Fin (2 ^ k))) = S_hi ∪ S_lo := by
    ext r; simp only [S_hi, S_lo, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    exact em _
  have hdisj : Disjoint S_hi S_lo :=
    Finset.disjoint_left.mpr fun r h1 h2 => (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hcard_hi : S_hi.card = X % 2 ^ k := card_hi_residues X k
  have hcard_lo : S_lo.card = 2 ^ k - X % 2 ^ k := by
    have htot := congrArg Finset.card hpart
    rw [Finset.card_univ, Fintype.card_fin, Finset.card_union_of_disjoint hdisj, hcard_hi] at htot
    omega
  have hval_hi : ∀ r ∈ S_hi,
      |empWordProb X k (compParityVec k r.val) - (1 : ℝ) / (2 : ℝ) ^ k| =
        ((2 : ℝ) ^ k - ((X % 2 ^ k : ℕ) : ℝ)) / ((2 : ℝ) ^ k * (X : ℝ)) := by
    intro r hr
    rw [empWordProb_compParityVec X k r]
    have hcond : 1 ≤ r.val ∧ r.val ≤ X % 2 ^ k := (Finset.mem_filter.mp hr).2
    simp only [hcond.1, hcond.2, and_self, ↓reduceIte, Nat.cast_add, Nat.cast_one]
    have hdiff : (((X / 2 ^ k : ℕ) : ℝ) + 1) / (X : ℝ) - 1 / (2 : ℝ) ^ k =
        ((2 : ℝ) ^ k - ((X % 2 ^ k : ℕ) : ℝ)) / ((2 : ℝ) ^ k * (X : ℝ)) := by
      field_simp [hXpos.ne', h2pos.ne']; linarith only [hdiv]
    rw [hdiff, abs_of_nonneg (div_nonneg (by linarith only [hr_le]) (by positivity))]
  have hval_lo : ∀ r ∈ S_lo,
      |empWordProb X k (compParityVec k r.val) - (1 : ℝ) / (2 : ℝ) ^ k| =
        ((X % 2 ^ k : ℕ) : ℝ) / ((2 : ℝ) ^ k * (X : ℝ)) := by
    intro r hr
    rw [empWordProb_compParityVec X k r]
    have hcond : ¬ (1 ≤ r.val ∧ r.val ≤ X % 2 ^ k) := (Finset.mem_filter.mp hr).2
    simp only [hcond, ↓reduceIte]
    have hdiff : ((X / 2 ^ k : ℕ) : ℝ) / (X : ℝ) - 1 / (2 : ℝ) ^ k =
        -(((X % 2 ^ k : ℕ) : ℝ) / ((2 : ℝ) ^ k * (X : ℝ))) := by
      field_simp [hXpos.ne', h2pos.ne']; linarith only [hdiv]
    rw [hdiff, abs_neg, abs_of_nonneg (by positivity)]
  rw [hpart, Finset.sum_union hdisj, Finset.sum_congr rfl hval_hi, Finset.sum_congr rfl hval_lo,
    Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, hcard_hi, hcard_lo]
  have hsub_cast : ((2 ^ k - X % 2 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ k - ((X % 2 ^ k : ℕ) : ℝ) := by
    rw [Nat.cast_sub (le_of_lt (Nat.mod_lt X (by positivity : 0 < 2 ^ k)))]; push_cast; rfl
  rw [hsub_cast]; ring

theorem phiChiSq_eq_closed_form {X : ℕ} (hX : 1 ≤ X) (k : ℕ) :
    phiChiSq X k = ((X % 2 ^ k : ℕ) : ℝ) * ((2 : ℝ) ^ k - ((X % 2 ^ k : ℕ) : ℝ)) / (X : ℝ) ^ 2 := by
  have hXpos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hdiv : (X : ℝ) = (2 : ℝ) ^ k * ((X / 2 ^ k : ℕ) : ℝ) + ((X % 2 ^ k : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod X (2 ^ k)).symm
  have hbij := compParityVec_bijective k
  unfold phiChiSq
  have hsum_eq : ∑ w : Fin k → Bool, (empWordProb X k w - (1 : ℝ) / (2 : ℝ) ^ k) ^ 2 =
      ∑ r : Fin (2 ^ k), (empWordProb X k (compParityVec k r.val) - (1 : ℝ) / (2 : ℝ) ^ k) ^ 2 := by
    refine (Finset.sum_bij (fun r _ => compParityVec k r.val) (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ hEq => hbij.1 hEq) (fun w _ => by obtain ⟨r, hr⟩ := hbij.2 w; exact ⟨r, Finset.mem_univ _, hr⟩)
      (fun _ _ => rfl)).symm
  rw [hsum_eq]
  let S_hi := (Finset.univ : Finset (Fin (2 ^ k))).filter (fun r => 1 ≤ r.val ∧ r.val ≤ X % 2 ^ k)
  let S_lo := (Finset.univ : Finset (Fin (2 ^ k))).filter (fun r => ¬ (1 ≤ r.val ∧ r.val ≤ X % 2 ^ k))
  have hpart : (Finset.univ : Finset (Fin (2 ^ k))) = S_hi ∪ S_lo := by
    ext r; simp only [S_hi, S_lo, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    exact em _
  have hdisj : Disjoint S_hi S_lo :=
    Finset.disjoint_left.mpr fun r h1 h2 => (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hcard_hi : S_hi.card = X % 2 ^ k := card_hi_residues X k
  have hcard_lo : S_lo.card = 2 ^ k - X % 2 ^ k := by
    have htot := congrArg Finset.card hpart
    rw [Finset.card_univ, Fintype.card_fin, Finset.card_union_of_disjoint hdisj, hcard_hi] at htot
    omega
  have hval_hi : ∀ r ∈ S_hi,
      (empWordProb X k (compParityVec k r.val) - (1 : ℝ) / (2 : ℝ) ^ k) ^ 2 =
        (((2 : ℝ) ^ k - ((X % 2 ^ k : ℕ) : ℝ)) / ((2 : ℝ) ^ k * (X : ℝ))) ^ 2 := by
    intro r hr
    rw [empWordProb_compParityVec X k r]
    have hcond : 1 ≤ r.val ∧ r.val ≤ X % 2 ^ k := (Finset.mem_filter.mp hr).2
    simp only [hcond.1, hcond.2, and_self, ↓reduceIte, Nat.cast_add, Nat.cast_one]
    congr 1; field_simp [hXpos.ne', h2pos.ne']; linarith only [hdiv]
  have hval_lo : ∀ r ∈ S_lo,
      (empWordProb X k (compParityVec k r.val) - (1 : ℝ) / (2 : ℝ) ^ k) ^ 2 =
        (((X % 2 ^ k : ℕ) : ℝ) / ((2 : ℝ) ^ k * (X : ℝ))) ^ 2 := by
    intro r hr
    rw [empWordProb_compParityVec X k r]
    have hcond : ¬ (1 ≤ r.val ∧ r.val ≤ X % 2 ^ k) := (Finset.mem_filter.mp hr).2
    simp only [hcond, ↓reduceIte]
    have hdiff : ((X / 2 ^ k : ℕ) : ℝ) / (X : ℝ) - 1 / (2 : ℝ) ^ k =
        -(((X % 2 ^ k : ℕ) : ℝ) / ((2 : ℝ) ^ k * (X : ℝ))) := by
      field_simp [hXpos.ne', h2pos.ne']; linarith only [hdiv]
    rw [hdiff, neg_sq]
  rw [hpart, Finset.sum_union hdisj, Finset.sum_congr rfl hval_hi, Finset.sum_congr rfl hval_lo,
    Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, hcard_hi, hcard_lo]
  have hsub_cast : ((2 ^ k - X % 2 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ k - ((X % 2 ^ k : ℕ) : ℝ) := by
    rw [Nat.cast_sub (le_of_lt (Nat.mod_lt X (by positivity : 0 < 2 ^ k)))]; push_cast; rfl
  rw [hsub_cast]; field_simp [hXpos.ne', h2pos.ne']; ring

theorem phiL2Sq_eq_phiChiSq_div (X k : ℕ) :
    phiL2Sq X k = phiChiSq X k / (2 : ℝ) ^ k := by
  unfold phiL2Sq phiChiSq
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  rw [mul_div_cancel_left₀ _ h2pos.ne']

theorem phiL2Sq_eq_closed_form {X : ℕ} (hX : 1 ≤ X) (k : ℕ) :
    phiL2Sq X k = ((X % 2 ^ k : ℕ) : ℝ) * ((2 : ℝ) ^ k - ((X % 2 ^ k : ℕ) : ℝ)) / ((2 : ℝ) ^ k * (X : ℝ) ^ 2) := by
  rw [phiL2Sq_eq_phiChiSq_div, phiChiSq_eq_closed_form hX k, div_div, mul_comm ((X : ℝ) ^ 2)]

/-- Exact sparse-regime (`X < 2^k`) closed forms: `phiTV = 1 - X / 2^k`, `phiChiSq = 2^k / X - 1`. -/
theorem phiTV_eq_one_sub_of_lt {X k : ℕ} (hX : 1 ≤ X) (hlt : X < 2 ^ k) :
    phiTV X k = 1 - (X : ℝ) / (2 : ℝ) ^ k := by
  rw [phiTV_eq_closed_form hX k, Nat.mod_eq_of_lt hlt]
  have hXpos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  field_simp [hXpos.ne', h2pos.ne']

theorem phiChiSq_eq_div_sub_one_of_lt {X k : ℕ} (hX : 1 ≤ X) (hlt : X < 2 ^ k) :
    phiChiSq X k = (2 : ℝ) ^ k / (X : ℝ) - 1 := by
  rw [phiChiSq_eq_closed_form hX k, Nat.mod_eq_of_lt hlt]
  have hXpos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX
  field_simp [hXpos.ne']

/-- Exact vanishing characterization: `phiTV X k = 0 ↔ 2^k ∣ X` (and same for `phiChiSq`). -/
theorem phiTV_eq_zero_iff_dvd {X : ℕ} (hX : 1 ≤ X) (k : ℕ) :
    phiTV X k = 0 ↔ 2 ^ k ∣ X := by
  rw [phiTV_eq_closed_form hX k]
  have hXpos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hmod_lt : ((X % 2 ^ k : ℕ) : ℝ) < (2 : ℝ) ^ k := by
    exact_mod_cast Nat.mod_lt X (by positivity : 0 < 2 ^ k)
  rw [div_eq_zero_iff]
  constructor
  · intro h
    rcases h with hmul | hden
    · rcases mul_eq_zero.mp hmul with hr0 | hsub0
      · exact Nat.dvd_of_mod_eq_zero (by exact_mod_cast hr0)
      · linarith only [hmod_lt, hsub0]
    · linarith only [mul_pos h2pos hXpos, hden]
  · intro hdvd
    left; rw [mul_eq_zero]; left
    exact_mod_cast Nat.mod_eq_zero_of_dvd hdvd

/-- Exact equivalence between `phiTV X k` and the supremum event distance
`sup_Q |probIcc X (fun n => Q (compParityVec k n)) - ssrwProb k Q|` (upper bound + exact achiever). -/
theorem probIcc_compParityVec_sub_ssrwProb_le_phiTV {X : ℕ} (hX : 1 ≤ X) (k : ℕ)
    (Q : (Fin k → Bool) → Prop) :
    |probIcc X (fun n => Q (compParityVec k n)) - ssrwProb k Q| ≤ phiTV X k := by
  classical
  have hXpos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hprob_sum : probIcc X (fun n => Q (compParityVec k n)) =
      ∑ w ∈ (Finset.univ : Finset (Fin k → Bool)).filter Q, empWordProb X k w := by
    simp only [empWordProb, probIcc]
    rw [← Finset.sum_div]
    congr 1
    have hcard_eq : (@Finset.filter ℕ (fun n => Q (compParityVec k n)) (Classical.decPred _) (Finset.Icc 1 X)).card =
        ∑ w ∈ (Finset.univ : Finset (Fin k → Bool)).filter Q,
          (@Finset.filter ℕ (fun n => compParityVec k n = w) (Classical.decPred _) (Finset.Icc 1 X)).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext n; simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
        constructor
        · intro ⟨hn, hQ⟩; exact ⟨compParityVec k n, hQ, hn, rfl⟩
        · rintro ⟨w, hQ, hn, rfl⟩; exact ⟨hn, hQ⟩
      · intro w₁ _ w₂ _ hne
        exact Finset.disjoint_left.mpr fun n h1 h2 => by
          simp only [Finset.mem_filter] at h1 h2
          exact hne (h1.2.symm.trans h2.2)
    exact_mod_cast hcard_eq
  have hssrw_sum : ssrwProb k Q =
      ∑ _w ∈ (Finset.univ : Finset (Fin k → Bool)).filter Q, (1 : ℝ) / (2 : ℝ) ^ k := by
    unfold ssrwProb
    rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
  have htot_p : ∑ w : Fin k → Bool, empWordProb X k w = 1 := by
    have htrue : probIcc X (fun _ => True) = ∑ w : Fin k → Bool, empWordProb X k w := by
      simp only [empWordProb, probIcc]
      rw [← Finset.sum_div]
      congr 1
      have hcard_eq : (@Finset.filter ℕ (fun _ => True) (Classical.decPred _) (Finset.Icc 1 X)).card =
          ∑ w : Fin k → Bool,
            (@Finset.filter ℕ (fun n => compParityVec k n = w) (Classical.decPred _) (Finset.Icc 1 X)).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext n; simp
        · intro w₁ _ w₂ _ hne
          exact Finset.disjoint_left.mpr fun n h1 h2 => by
            simp only [Finset.mem_filter] at h1 h2
            exact hne (h1.2.symm.trans h2.2)
      exact_mod_cast hcard_eq
    rw [← htrue]; unfold probIcc; simp [hXpos.ne']
  have htot_u : ∑ _w : Fin k → Bool, (1 : ℝ) / (2 : ℝ) ^ k = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
    push_cast; field_simp [h2pos.ne']
  have hsum_zero : ∑ w : Fin k → Bool, (empWordProb X k w - (1 : ℝ) / (2 : ℝ) ^ k) = 0 := by
    rw [Finset.sum_sub_distrib, htot_p, htot_u, sub_self]
  let A := (Finset.univ : Finset (Fin k → Bool)).filter Q
  let Ac := (Finset.univ : Finset (Fin k → Bool)).filter (fun w => ¬ Q w)
  have hpart : (Finset.univ : Finset (Fin k → Bool)) = A ∪ Ac := by
    ext w; simp only [A, Ac, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]; exact em _
  have hdisj : Disjoint A Ac :=
    Finset.disjoint_left.mpr fun w h1 h2 => (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hdiff_A : probIcc X (fun n => Q (compParityVec k n)) - ssrwProb k Q =
      ∑ w ∈ A, (empWordProb X k w - (1 : ℝ) / (2 : ℝ) ^ k) := by
    rw [hprob_sum, hssrw_sum, ← Finset.sum_sub_distrib]
  have hdiff_Ac : -(probIcc X (fun n => Q (compParityVec k n)) - ssrwProb k Q) =
      ∑ w ∈ Ac, (empWordProb X k w - (1 : ℝ) / (2 : ℝ) ^ k) := by
    rw [hdiff_A]
    have h := hsum_zero
    rw [hpart, Finset.sum_union hdisj] at h
    linarith only [h]
  have h1 : |probIcc X (fun n => Q (compParityVec k n)) - ssrwProb k Q| ≤
      ∑ w ∈ A, |empWordProb X k w - (1 : ℝ) / (2 : ℝ) ^ k| := by
    rw [hdiff_A]; exact Finset.abs_sum_le_sum_abs _ _
  have h2 : |probIcc X (fun n => Q (compParityVec k n)) - ssrwProb k Q| ≤
      ∑ w ∈ Ac, |empWordProb X k w - (1 : ℝ) / (2 : ℝ) ^ k| := by
    rw [← abs_neg, hdiff_Ac]; exact Finset.abs_sum_le_sum_abs _ _
  unfold phiTV
  rw [hpart, Finset.sum_union hdisj]
  linarith only [h1, h2]

/-- **Theorem 2.2 (`phiTV_lobe_peak_le`, `phiTV_le_two_pow_div_four_X`, `phiTV_aldous_diaconis_cutoff`) —
Exact AM–GM Sawtooth Lobe-Peak Bound & `0 → 1` Aldous–Diaconis Cutoff of `Φ_k`**:
1. On every lobe `q := X / 2^k` (`X ≥ 1, k ≥ 0`), `phiTV X k ≤ (√(q + 1) - √q)^2`
   (specializing at `q = 1` to `phiTV X k ≤ 3 - 2 √2`);
2. Globally `phiTV X k ≤ 2^k / (4 X)` for ALL `X ≥ 1, k ≥ 0`;
3. Exact `0 → 1` Aldous–Diaconis cutoff around `k = log_2 X`:
   - Below cutoff (`2^k * 2^M ≤ X`): `phiTV X k ≤ 1 / (4 * 2^M)`,
   - Above cutoff (`1 ≤ M`, `X * 2^M ≤ 2^k`): `1 - 1 / 2^M ≤ phiTV X k ≤ 1`! -/
theorem phiTV_lobe_peak_le {X : ℕ} (hX : 1 ≤ X) (k : ℕ) :
    phiTV X k ≤ (Real.sqrt (((X / 2 ^ k : ℕ) : ℝ) + 1) - Real.sqrt ((X / 2 ^ k : ℕ) : ℝ)) ^ 2 := by
  rw [phiTV_eq_closed_form hX k]
  have hXpos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  set q : ℝ := ((X / 2 ^ k : ℕ) : ℝ)
  set f : ℝ := ((X % 2 ^ k : ℕ) : ℝ) / (2 : ℝ) ^ k
  set u : ℝ := (X : ℝ) / (2 : ℝ) ^ k
  have hq0 : 0 ≤ q := Nat.cast_nonneg _
  have hu_pos : 0 < u := div_pos hXpos h2pos
  have hu_eq : u = q + f := by
    dsimp only [u, q, f]
    have hdiv : (X : ℝ) = (2 : ℝ) ^ k * ((X / 2 ^ k : ℕ) : ℝ) + ((X % 2 ^ k : ℕ) : ℝ) := by
      exact_mod_cast (Nat.div_add_mod X (2 ^ k)).symm
    field_simp [h2pos.ne']; linarith only [hdiv]
  have hrewrite : ((X % 2 ^ k : ℕ) : ℝ) * ((2 : ℝ) ^ k - ((X % 2 ^ k : ℕ) : ℝ)) / ((2 : ℝ) ^ k * (X : ℝ)) =
      (2 * q + 1) - (u + q * (q + 1) / u) := by
    have hf_eq : f = u - q := by linarith only [hu_eq]
    have hlhs : ((X % 2 ^ k : ℕ) : ℝ) * ((2 : ℝ) ^ k - ((X % 2 ^ k : ℕ) : ℝ)) / ((2 : ℝ) ^ k * (X : ℝ)) =
        f * (1 - f) / u := by
      dsimp only [f, u]; field_simp [h2pos.ne', hXpos.ne']
    rw [hlhs, hf_eq]
    field_simp [hu_pos.ne']; ring
  have hamgm : 2 * Real.sqrt (q * (q + 1)) ≤ u + q * (q + 1) / u := by
    have hsq : 0 ≤ (u - Real.sqrt (q * (q + 1))) ^ 2 := sq_nonneg _
    have h1 : (u - Real.sqrt (q * (q + 1))) ^ 2 =
        u ^ 2 - 2 * u * Real.sqrt (q * (q + 1)) + Real.sqrt (q * (q + 1)) ^ 2 := by ring
    rw [h1, Real.sq_sqrt (by positivity)] at hsq
    have hmul : 2 * u * Real.sqrt (q * (q + 1)) ≤ u ^ 2 + q * (q + 1) := by linarith only [hsq]
    have hdiv_le := div_le_div_of_nonneg_right hmul hu_pos.le
    have hL : 2 * u * Real.sqrt (q * (q + 1)) / u = 2 * Real.sqrt (q * (q + 1)) := by field_simp [hu_pos.ne']
    have hR : (u ^ 2 + q * (q + 1)) / u = u + q * (q + 1) / u := by field_simp [hu_pos.ne']
    linarith only [hdiv_le, hL, hR]
  have hrhs_eq : (Real.sqrt (q + 1) - Real.sqrt q) ^ 2 = 2 * q + 1 - 2 * Real.sqrt (q * (q + 1)) := by
    have h1 : (Real.sqrt (q + 1) - Real.sqrt q) ^ 2 =
        Real.sqrt (q + 1) ^ 2 + Real.sqrt q ^ 2 - 2 * (Real.sqrt q * Real.sqrt (q + 1)) := by ring
    rw [h1, Real.sq_sqrt (by linarith only [hq0]), Real.sq_sqrt hq0, ← Real.sqrt_mul hq0]
    ring
  linarith only [hrewrite, hamgm, hrhs_eq]

theorem phiTV_first_lobe_le {X k : ℕ} (hlo : 2 ^ k ≤ X) (hhi : X < 2 * 2 ^ k) :
    phiTV X k ≤ 3 - 2 * Real.sqrt 2 := by
  have hX : 1 ≤ X := le_trans (Nat.one_le_two_pow) hlo
  have hq : X / 2 ^ k = 1 := by
    have h1 : 1 ≤ X / 2 ^ k := (Nat.le_div_iff_mul_le (by positivity)).mpr (by omega)
    have h2 : X / 2 ^ k < 2 := (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by omega)
    omega
  have h := phiTV_lobe_peak_le hX k
  rw [hq] at h
  have hsq : (Real.sqrt ((1 : ℝ) + 1) - Real.sqrt (1 : ℝ)) ^ 2 = 3 - 2 * Real.sqrt 2 := by
    rw [show (1 : ℝ) + 1 = 2 by norm_num, Real.sqrt_one]
    have h1 : (Real.sqrt 2 - 1) ^ 2 = Real.sqrt 2 ^ 2 - 2 * Real.sqrt 2 + 1 := by ring
    rw [h1, Real.sq_sqrt (by norm_num)]; ring
  simpa only [Nat.cast_one, hsq] using h

theorem phiTV_le_two_pow_div_four_X {X : ℕ} (hX : 1 ≤ X) (k : ℕ) :
    phiTV X k ≤ (2 : ℝ) ^ k / (4 * (X : ℝ)) := by
  rw [phiTV_eq_closed_form hX k]
  have hXpos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hquad : ((X % 2 ^ k : ℕ) : ℝ) * ((2 : ℝ) ^ k - ((X % 2 ^ k : ℕ) : ℝ)) ≤ ((2 : ℝ) ^ k) ^ 2 / 4 := by
    have hsq : 0 ≤ (((X % 2 ^ k : ℕ) : ℝ) - (2 : ℝ) ^ k / 2) ^ 2 := sq_nonneg _
    linarith only [hsq]
  calc ((X % 2 ^ k : ℕ) : ℝ) * ((2 : ℝ) ^ k - ((X % 2 ^ k : ℕ) : ℝ)) / ((2 : ℝ) ^ k * (X : ℝ))
      ≤ (((2 : ℝ) ^ k) ^ 2 / 4) / ((2 : ℝ) ^ k * (X : ℝ)) :=
        div_le_div_of_nonneg_right hquad (by positivity)
    _ = (2 : ℝ) ^ k / (4 * (X : ℝ)) := by field_simp [h2pos.ne', hXpos.ne']

theorem phiTV_aldous_diaconis_cutoff :
    (∀ {X k M : ℕ}, 1 ≤ X → 2 ^ k * 2 ^ M ≤ X →
      phiTV X k ≤ 1 / (4 * (2 : ℝ) ^ M)) ∧
    (∀ {X k M : ℕ}, 1 ≤ X → 1 ≤ M → X * 2 ^ M ≤ 2 ^ k →
      1 - 1 / (2 : ℝ) ^ M ≤ phiTV X k ∧ phiTV X k ≤ 1) := by
  constructor
  · intro X k M hX hle
    have hleR : (2 : ℝ) ^ k * (2 : ℝ) ^ M ≤ (X : ℝ) := by exact_mod_cast hle
    have hXpos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX
    have h2M : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
    calc phiTV X k ≤ (2 : ℝ) ^ k / (4 * (X : ℝ)) := phiTV_le_two_pow_div_four_X hX k
      _ ≤ (2 : ℝ) ^ k / (4 * ((2 : ℝ) ^ k * (2 : ℝ) ^ M)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith only [hleR])
      _ = 1 / (4 * (2 : ℝ) ^ M) := by field_simp [h2M.ne']
  · intro X k M hX hM hle
    have h2M_gt1 : 2 ≤ 2 ^ M := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ M := Nat.pow_le_pow_right (by norm_num) hM
    have hlt : X < 2 ^ k := by nlinarith only [hX, h2M_gt1, hle]
    rw [phiTV_eq_one_sub_of_lt hX hlt]
    have hleR : (X : ℝ) * (2 : ℝ) ^ M ≤ (2 : ℝ) ^ k := by exact_mod_cast hle
    have hdiv : (X : ℝ) / (2 : ℝ) ^ k ≤ 1 / (2 : ℝ) ^ M := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [hleR]
    have hnn : (0 : ℝ) ≤ (X : ℝ) / (2 : ℝ) ^ k := by positivity
    exact ⟨by linarith only [hdiv], by linarith only [hnn]⟩

/-- **Theorem 2.3 (`three_wall_threshold_ordering`) — Exact Separation of the Four Critical Scales**:
`1 / (2 log 2) < 1 / log 2 < 1 / log(4/3) < 2 / log(4/3)`! -/
theorem three_wall_threshold_ordering :
    1 / (2 * Real.log 2) < 1 / Real.log 2 ∧
    1 / Real.log 2 < 1 / Real.log (4 / 3 : ℝ) ∧
    1 / Real.log (4 / 3 : ℝ) < 2 / Real.log (4 / 3 : ℝ) := by
  have hlog43_pos : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_lt : Real.log (4 / 3 : ℝ) < Real.log 2 := Real.log_lt_log (by norm_num) (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · rw [div_lt_div_iff₀ (by positivity) hlog2_pos]; linarith only [hlog2_pos]
  · rw [div_lt_div_iff₀ hlog2_pos hlog43_pos]; linarith only [hlog_lt]
  · rw [div_lt_div_iff₀ hlog43_pos hlog43_pos]; linarith only [hlog43_pos]

/-- **Theorem 2.4 (`two_pow_syracuseVals_sum_le`, `syracuseVals_sum_le_two_mul_add_log2`) —
Wall 3 Universal Deterministic Upper Bound on Scalar `S_t(N)`**:
for EVERY `t : ℕ` and EVERY `N ≥ 1`:
`2 ^ (syracuseVals t N).sum ≤ 4 ^ t * N` and `(syracuseVals t N).sum ≤ 2 * t + Nat.log 2 N`! -/
theorem two_pow_syracuseVals_sum_le :
    ∀ (t N : ℕ), 1 ≤ N → 2 ^ (syracuseVals t N).sum ≤ 4 ^ t * N := by
  intro t
  induction t with
  | zero => intro N hN; simp [syracuseVals]; exact hN
  | succ t ih =>
    intro N hN
    have hcons : syracuseVals (t + 1) N = syracuseVal N :: syracuseVals t (syracuseStep N) := rfl
    rw [hcons, List.sum_cons, pow_add]
    have hstep_pos : 1 ≤ syracuseStep N := syracuseStep_pos N
    have h1 := ih (syracuseStep N) hstep_pos
    have h2 : 2 ^ syracuseVal N * 2 ^ (syracuseVals t (syracuseStep N)).sum ≤
        2 ^ syracuseVal N * (4 ^ t * syracuseStep N) := Nat.mul_le_mul_left _ h1
    have h3 : 2 ^ syracuseVal N * (4 ^ t * syracuseStep N) = 4 ^ t * (3 * N + 1) := by
      have hmul := syracuseVal_mul_syracuseStep N
      calc 2 ^ syracuseVal N * (4 ^ t * syracuseStep N)
          = 4 ^ t * (2 ^ syracuseVal N * syracuseStep N) := by ring
        _ = 4 ^ t * (3 * N + 1) := by rw [hmul]
    have h4 : 4 ^ t * (3 * N + 1) ≤ 4 ^ (t + 1) * N := by
      rw [pow_succ]; nlinarith only [hN, show 0 ≤ 4 ^ t from Nat.zero_le _]
    omega

theorem syracuseVals_sum_le_two_mul_add_log2 {t N : ℕ} (hN : 1 ≤ N) :
    (syracuseVals t N).sum ≤ 2 * t + Nat.log 2 N := by
  by_contra hgt; push Not at hgt
  have h1 : 2 ^ (2 * t + Nat.log 2 N + 1) ≤ 2 ^ (syracuseVals t N).sum :=
    Nat.pow_le_pow_right (by norm_num) hgt
  have h2 := two_pow_syracuseVals_sum_le t N hN
  have h3 : 4 ^ t * N = 2 ^ (2 * t) * N := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
  have h4 : 2 ^ (2 * t + Nat.log 2 N + 1) = 2 ^ (2 * t) * 2 ^ (Nat.log 2 N + 1) := by
    rw [show 2 * t + Nat.log 2 N + 1 = 2 * t + (Nat.log 2 N + 1) by omega, pow_add]
  have hle : 2 ^ (2 * t) * 2 ^ (Nat.log 2 N + 1) ≤ 2 ^ (2 * t) * N := by omega
  have hlog : 2 ^ (Nat.log 2 N + 1) ≤ N := Nat.le_of_mul_le_mul_left hle (by positivity)
  have hlt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) N
  omega

/-- Deterministic zero probability of `2 t + Nat.log 2 X < S_t(N)` on `oddIcc X` for ALL `X, t`. -/
theorem probOddIcc_syracuseVals_sum_gt_eq_zero (X t : ℕ) :
    probOddIcc X (fun N => 2 * t + Nat.log 2 X < (syracuseVals t N).sum) = 0 := by
  have hnone : ∀ N ∈ oddIcc X, ¬ (2 * t + Nat.log 2 X < (syracuseVals t N).sum) := by
    intro N hN
    have hIcc := Finset.mem_Icc.mp (Finset.mem_filter.mp hN).1
    have hsum := syracuseVals_sum_le_two_mul_add_log2 (t := t) hIcc.1
    have hlog := Nat.log_mono_right (b := 2) hIcc.2
    omega
  rw [probOddIcc_congr X (Q := fun _ => False) fun N hN => by simp [hnone N hN]]
  unfold probOddIcc; simp

/-- **Theorem 2.5 (`scalar_syracuseSum_tv_converse`) — Wall 3 Unconditional Scalar-`S_t` TV Separation
at `t(X) ≥ (Nat.log 2 X + 1)^2`**:
for EVERY horizon sequence `t : ℕ → ℕ` with `∀ᶠ X, (Nat.log 2 X + 1)^2 ≤ t X`:
1. `probOddIcc X (fun N => 2 * t X + Nat.log 2 X < (syracuseVals (t X) N).sum) = 0` for ALL `X`;
2. `∀ᶠ X in Filter.atTop, (1 / 6 : ℝ) ≤ |probOddIcc X (fun N => 2 * t X + Nat.log 2 X < (syracuseVals (t X) N).sum) - syrSumLaw (t X) (fun S => 2 * t X + Nat.log 2 X < S)|`! -/
theorem scalar_syracuseSum_tv_converse {t : ℕ → ℕ}
    (ht : ∀ᶠ X : ℕ in Filter.atTop, (Nat.log 2 X + 1) ^ 2 ≤ t X) :
    (∀ X : ℕ, probOddIcc X (fun N => 2 * t X + Nat.log 2 X < (syracuseVals (t X) N).sum) = 0) ∧
    (∀ᶠ X : ℕ in Filter.atTop,
      (1 / 6 : ℝ) ≤
        |probOddIcc X (fun N => 2 * t X + Nat.log 2 X < (syracuseVals (t X) N).sum) -
          syrSumLaw (t X) (fun S => 2 * t X + Nat.log 2 X < S)|) := by
  refine ⟨fun X => probOddIcc_syracuseVals_sum_gt_eq_zero X (t X), ?_⟩
  obtain ⟨C_BE, hCBE_pos, hBE⟩ := syrSumLaw_berry_esseen
  -- Choose `X₀ = 2 ^ (⌈26 * C_BE⌉₊ + 1)` so `Nat.log 2 X + 1 ≥ 26 * C_BE` and `C_BE / √(t X) ≤ 1/26`:
  let K₀ : ℕ := ⌈26 * C_BE⌉₊ + 1
  filter_upwards [ht, Filter.eventually_ge_atTop (2 ^ K₀)] with X hX_t hX_big
  rw [probOddIcc_syracuseVals_sum_gt_eq_zero X (t X), zero_sub, abs_neg,
    abs_of_nonneg (syrSumLaw_nonneg (t X) _)]
  obtain ⟨L, hL_def⟩ : ∃ L : ℕ, L = Nat.log 2 X := ⟨_, rfl⟩
  obtain ⟨m, hm_def⟩ : ∃ m : ℕ, m = t X := ⟨_, rfl⟩
  rw [← hL_def, ← hm_def]
  have hm_ge : (L + 1) ^ 2 ≤ m := by rw [hL_def, hm_def]; exact hX_t
  have hm1 : 1 ≤ m := le_trans (Nat.one_le_pow 2 (L + 1) (Nat.succ_pos L)) hm_ge
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hL_ge : K₀ ≤ L := by
    rw [hL_def]
    calc K₀ = Nat.log 2 (2 ^ K₀) := (Nat.log_pow (by norm_num) K₀).symm
      _ ≤ Nat.log 2 X := Nat.log_mono_right hX_big
  have hrtm_ge : (L : ℝ) + 1 ≤ Real.sqrt (m : ℝ) := by
    have hsq : ((L : ℝ) + 1) ^ 2 ≤ (m : ℝ) := by exact_mod_cast hm_ge
    calc (L : ℝ) + 1 = Real.sqrt (((L : ℝ) + 1) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt (m : ℝ) := Real.sqrt_le_sqrt hsq
  have hrtm_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  have hCBE_div : C_BE / Real.sqrt (m : ℝ) ≤ 1 / 26 := by
    have hK : 26 * C_BE ≤ (L : ℝ) + 1 := by
      have ha := Nat.le_ceil (26 * C_BE)
      have hb : (⌈26 * C_BE⌉₊ : ℝ) + 1 ≤ (L : ℝ) := by exact_mod_cast hL_ge
      linarith only [ha, hb]
    rw [div_le_div_iff₀ hrtm_pos (by norm_num : (0 : ℝ) < 26)]
    linarith only [hK, hrtm_ge]
  obtain ⟨z, hz_def⟩ : ∃ z : ℝ, z = (L : ℝ) / Real.sqrt (2 * (m : ℝ)) := ⟨_, rfl⟩
  have hz_nonneg : 0 ≤ z := by rw [hz_def]; positivity
  have hz_le : z ≤ 1 / Real.sqrt 2 := by
    rw [hz_def, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hL_le : (L : ℝ) ≤ Real.sqrt (m : ℝ) := by linarith only [hrtm_ge]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 := mul_le_mul_of_nonneg_right hL_le (Real.sqrt_nonneg 2)
    linarith only [h1]
  have hev_eq : (fun S : ℕ => 2 * m + L < S) =
      (fun S : ℕ => ¬ ((S : ℝ) ≤ 2 * (m : ℝ) + z * Real.sqrt (2 * (m : ℝ)))) := by
    funext S; simp only [not_le]
    have hzmul : z * Real.sqrt (2 * (m : ℝ)) = (L : ℝ) := by
      rw [hz_def]; field_simp [(Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 2 * (m : ℝ))).ne']
    rw [hzmul]
    exact propext (by exact_mod_cast Iff.rfl)
  rw [hev_eq]
  have hcompl := syrSumLaw_add_compl m (fun S : ℕ => (S : ℝ) ≤ 2 * (m : ℝ) + z * Real.sqrt (2 * (m : ℝ)))
  have hbe := (abs_le.mp (hBE hm1 z)).2
  have hlip := (abs_le.mp (gaussianCDF_lipschitz z 0)).2
  rw [gaussianCDF_zero, sub_zero, abs_of_nonneg hz_nonneg] at hlip
  -- `1 / (√(2π) * √2) = 1 / (2 √π) < 5/17` since `π > 3 > (17/10)^2`:
  have hrtpi : (17 / 10 : ℝ) < Real.sqrt Real.pi := by
    have hsq : (17 / 10 : ℝ) ^ 2 < Real.pi := by linarith only [Real.pi_gt_three]
    calc (17 / 10 : ℝ) = Real.sqrt ((17 / 10 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ < Real.sqrt Real.pi := Real.sqrt_lt_sqrt (by norm_num) hsq
  have hinv_le : (1 / Real.sqrt (2 * Real.pi)) * z ≤ 5 / 17 := by
    have h1 : (1 / Real.sqrt (2 * Real.pi)) * z ≤ (1 / Real.sqrt (2 * Real.pi)) * (1 / Real.sqrt 2) :=
      mul_le_mul_of_nonneg_left hz_le (by positivity)
    have hprod : Real.sqrt (2 * Real.pi) * Real.sqrt 2 = 2 * Real.sqrt Real.pi := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have h2 : Real.sqrt 2 * Real.sqrt Real.pi * Real.sqrt 2 = (Real.sqrt 2 ^ 2) * Real.sqrt Real.pi := by ring
      rw [h2, Real.sq_sqrt (by norm_num)]
    have h2 : (1 / Real.sqrt (2 * Real.pi)) * (1 / Real.sqrt 2) = 1 / (2 * Real.sqrt Real.pi) := by
      rw [one_div_mul_one_div, hprod]
    have h3 : 1 / (2 * Real.sqrt Real.pi) ≤ 5 / 17 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 17)]
      linarith only [hrtpi]
    linarith only [h1, h2, h3]
  linarith only [hcompl, hbe, hlip, hinv_le, hCBE_div]

/-- Exact attainment of `phiTV X k`: the high-multiplicity residue event achieves
`|probIcc X (Q₀ ∘ compParityVec k) - ssrwProb k Q₀| = phiTV X k` with ZERO error. -/
theorem phiTV_achieved_by_high_residues {X : ℕ} (hX : 1 ≤ X) (k : ℕ) :
    ∃ Q₀ : (Fin k → Bool) → Prop,
      |probIcc X (fun n => Q₀ (compParityVec k n)) - ssrwProb k Q₀| = phiTV X k := by
  classical
  have hXpos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hdiv : (X : ℝ) = (2 : ℝ) ^ k * ((X / 2 ^ k : ℕ) : ℝ) + ((X % 2 ^ k : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod X (2 ^ k)).symm
  have hr_le : ((X % 2 ^ k : ℕ) : ℝ) ≤ (2 : ℝ) ^ k := by
    exact_mod_cast le_of_lt (Nat.mod_lt X (by positivity : 0 < 2 ^ k))
  let Q₀ : (Fin k → Bool) → Prop := fun w => ∃ r : Fin (2 ^ k), 1 ≤ r.val ∧ r.val ≤ X % 2 ^ k ∧ compParityVec k r.val = w
  refine ⟨Q₀, ?_⟩
  have hbij := compParityVec_bijective k
  have hprob : probIcc X (fun n => Q₀ (compParityVec k n)) =
      ((X % 2 ^ k : ℕ) : ℝ) * (((X / 2 ^ k : ℕ) : ℝ) + 1) / (X : ℝ) := by
    unfold probIcc
    have hcard : (@Finset.filter ℕ (fun n => Q₀ (compParityVec k n)) (Classical.decPred _) (Finset.Icc 1 X)).card =
        (X % 2 ^ k) * (X / 2 ^ k + 1) := by
      have hiff : ∀ n ∈ Finset.Icc 1 X, Q₀ (compParityVec k n) ↔ (1 ≤ n % 2 ^ k ∧ n % 2 ^ k ≤ X % 2 ^ k) := by
        intro n _
        constructor
        · rintro ⟨r, h1, h2, hEq⟩
          rw [← compParityVec_mod k n] at hEq
          have hlt : n % 2 ^ k < 2 ^ k := Nat.mod_lt n (by positivity)
          have hval : r.val = n % 2 ^ k := congrArg Fin.val (hbij.1 (a₁ := r) (a₂ := ⟨n % 2 ^ k, hlt⟩) hEq)
          omega
        · rintro ⟨h1, h2⟩
          have hlt : n % 2 ^ k < 2 ^ k := Nat.mod_lt n (by positivity)
          exact ⟨⟨n % 2 ^ k, hlt⟩, h1, h2, compParityVec_mod k n⟩
      have hfilt : @Finset.filter ℕ (fun n => Q₀ (compParityVec k n)) (Classical.decPred _) (Finset.Icc 1 X) =
          (Finset.Icc 1 X).filter (fun n => 1 ≤ n % 2 ^ k ∧ n % 2 ^ k ≤ X % 2 ^ k) := by
        ext n; simp only [Finset.mem_filter]; exact and_congr_right (hiff n)
      rw [hfilt]
      let S_hi := (Finset.univ : Finset (Fin (2 ^ k))).filter (fun r => 1 ≤ r.val ∧ r.val ≤ X % 2 ^ k)
      have hunion : (Finset.Icc 1 X).filter (fun n => 1 ≤ n % 2 ^ k ∧ n % 2 ^ k ≤ X % 2 ^ k) =
          S_hi.biUnion (fun r => (Finset.Icc 1 X).filter (fun n => n % 2 ^ k = r.val)) := by
        ext n; simp only [S_hi, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hn, h1, h2⟩
          exact ⟨⟨n % 2 ^ k, Nat.mod_lt n (by positivity)⟩, ⟨h1, h2⟩, hn, rfl⟩
        · rintro ⟨r, ⟨h1, h2⟩, hn, hEq⟩
          exact ⟨hn, by omega, by omega⟩
      rw [hunion, Finset.card_biUnion]
      · have hconst : ∀ r ∈ S_hi, ((Finset.Icc 1 X).filter (fun n => n % 2 ^ k = r.val)).card = X / 2 ^ k + 1 := by
          intro r hr
          rw [card_Icc_mod_eq r.isLt]
          have hcond := (Finset.mem_filter.mp hr).2
          simp only [hcond.1, hcond.2, and_self, ↓reduceIte]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, card_hi_residues]
      · intro r₁ _ r₂ _ hne
        exact Finset.disjoint_left.mpr fun n h1 h2 => by
          simp only [Finset.mem_filter] at h1 h2
          exact hne (Fin.ext (h1.2.symm.trans h2.2))
    rw [hcard]; push_cast; ring
  have hssrw : ssrwProb k Q₀ = ((X % 2 ^ k : ℕ) : ℝ) / (2 : ℝ) ^ k := by
    unfold ssrwProb
    congr 1
    let S_hi := (Finset.univ : Finset (Fin (2 ^ k))).filter (fun r => 1 ≤ r.val ∧ r.val ≤ X % 2 ^ k)
    have hcard : (@Finset.filter (Fin k → Bool) Q₀ (Classical.decPred _) Finset.univ).card = S_hi.card := by
      refine (Finset.card_bij (fun r _ => compParityVec k r.val) ?_ ?_ ?_).symm
      · intro r hr
        have h := (Finset.mem_filter.mp hr).2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨r, h.1, h.2, rfl⟩
      · intro r₁ _ r₂ _ hEq; exact hbij.1 hEq
      · intro w hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
        obtain ⟨r, h1, h2, hEq⟩ := hw
        exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩, hEq⟩
    exact_mod_cast hcard.trans (card_hi_residues X k)
  rw [hprob, hssrw, phiTV_eq_closed_form hX k]
  have hdiff : ((X % 2 ^ k : ℕ) : ℝ) * (((X / 2 ^ k : ℕ) : ℝ) + 1) / (X : ℝ) -
      ((X % 2 ^ k : ℕ) : ℝ) / (2 : ℝ) ^ k =
      ((X % 2 ^ k : ℕ) : ℝ) * ((2 : ℝ) ^ k - ((X % 2 ^ k : ℕ) : ℝ)) / ((2 : ℝ) ^ k * (X : ℝ)) := by
    field_simp [hXpos.ne', h2pos.ne']; nlinarith only [hdiv]
  rw [hdiff, abs_of_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith only [hr_le])) (by positivity))]

end ThreeWallSeparationAndSawtoothCutoff

/-!
## Part 3: Exact Collatz Parity-Word vs Syracuse `v_2`-Stream DFT Periodogram White-Noise Law & Sign Reversal

We formulate the normalized real DFT periodogram
`I_k(ω; x) := ((∑_j x_j cos(ω j))^2 + (∑_j x_j sin(ω j))^2) / (k σ^2)`
purely over `ℝ` (purely finite sums, no measure-theoretic or infinite-series API) and establish:
1. **General Finite-Support I.I.D. White-Noise Theorem**: for ANY zero-mean finite-support
   i.i.d. distribution with variance `σ^2 > 0`, 4th moment `μ_4`, and excess kurtosis
   `κ_4 := μ_4 / σ^4 - 3`:
   - `𝔼[I_k(ω)] = 1` for EVERY `ω ∈ ℝ` (flat white-noise spectrum),
   - `Cov(I_k(ω_r), I_k(ω_s)) = 1_{k ∣ (r+s)} + 1_{k ∣ (r-s)} + κ_4 / k` at Fourier frequencies `ω_r = 2π r / k`,
   - `Var(I_k(ω_r)) = (if 2 r % k = 0 then 2 else 1) + κ_4 / k` (exact `2×` DC/Nyquist variance split!),
   - `Cov(I_k(ω_r), I_k(ω_s)) = κ_4 / k` for distinct non-conjugate `r, s`,
   - Parseval row-sum `∑_{s : Fin k} Cov(I_k(ω_r), I_k(ω_s)) = 2 + κ_4`.
2. **Collatz Parity-Word Specialization (`X_j = (-1)^{w_j}`, `σ^2 = 1, μ_4 = 1, κ_4 = -2`)**:
   - Flat spectrum `𝔼[I_k(ω)] = 1`, exact variance `2 - 2/k` (DC/Nyquist) vs `1 - 2/k` (bulk),
   - Strictly negative cross-frequency covariance `Cov = -2/k < 0`,
   - Exact deterministic Parseval sum `∑_{s : Fin k} I_k(ω_s; w) = k` & row-sum `0`,
   - Rademacher Hoeffding sub-exponential tail: `ssrwProb k (I_k(ω_r) ≥ t) ≤ 4 exp(-t / 2)` for ALL bulk `2 r % k ≠ 0` and ALL `t ≥ 0`!
3. **Syracuse `v_2`-Stream Specialization (`Y_j = v_2 - 2 ~ Geom(1/2) - 2`, `σ^2 = 2, μ_4 = 38, κ_4 = +13/2`)**:
   - Exact finite-truncation `M`-sum closed forms for `p = 0, 1, 2, 3, 4` (`→ 1, 0, 2, 6, 38`),
   - Exact `M → ∞` limits on `geomBoxExp k M`: flat spectrum `→ 1`, variance `→ (1 + δ_{2r ≡ 0 mod k}) + 13/(2k)`,
   - **STRICT SIGN REVERSAL**: cross-frequency covariance `→ +13/(2k) > 0` (OPPOSITE sign to Collatz parity `-2/k < 0`!) and Parseval row-sum `→ +17/2 > 0` (vs `0`)!
-/

section DFTPeriodogramWhiteNoiseAndSignReversal

/-- Normalized real DFT periodogram of `x : Fin k → ℝ` at angular frequency `ω : ℝ`,
normalized by `k * σsq`. -/
noncomputable def dftPeriodogram {k : ℕ} (σsq ω : ℝ) (x : Fin k → ℝ) : ℝ :=
  ((∑ j : Fin k, x j * Real.cos (ω * (j.val : ℝ))) ^ 2 +
   (∑ j : Fin k, x j * Real.sin (ω * (j.val : ℝ))) ^ 2) / ((k : ℝ) * σsq)

/-- Canonical `r`-th Fourier angular frequency `ω_r = 2π r / k`. -/
noncomputable def fourierFreq (k r : ℕ) : ℝ :=
  2 * Real.pi * (r : ℝ) / (k : ℝ)

/-- Centered `±1` spin associated to a parity bit (`true ↦ -1`, `false ↦ +1`). -/
def paritySpin (b : Bool) : ℝ :=
  if b then -1 else 1

/-- Normalized DFT periodogram of a `k`-bit parity word `w : Fin k → Bool` (`σ^2 = 1`). -/
noncomputable def parityPeriodogram {k : ℕ} (ω : ℝ) (w : Fin k → Bool) : ℝ :=
  dftPeriodogram 1 ω (fun j => paritySpin (w j))

/-- Normalized DFT periodogram of a Syracuse `v_2`-stream `u : List ℕ` (`Y_j = v_2 - 2`, `σ^2 = 2`). -/
noncomputable def syrValPeriodogram (k : ℕ) (ω : ℝ) (u : List ℕ) : ℝ :=
  dftPeriodogram 2 ω (fun j : Fin k => ((u.getD j.val 0 : ℕ) : ℝ) - 2)

/-- Product-measure expectation on `Fin k → α` induced by a 1D weight function `w : α → ℝ`. -/
noncomputable def prodExp {α : Type*} [Fintype α] {k : ℕ} (w : α → ℝ) (F : (Fin k → α) → ℝ) : ℝ :=
  ∑ u : Fin k → α, (∏ i : Fin k, w (u i)) * F u

/-- Basic nonnegativity of `dftPeriodogram` whenever `0 ≤ σsq`. -/
theorem dftPeriodogram_nonneg {k : ℕ} {σsq : ℝ} (hσ : 0 ≤ σsq) (ω : ℝ) (x : Fin k → ℝ) :
    0 ≤ dftPeriodogram σsq ω x := by
  unfold dftPeriodogram; positivity

/-- Uniform upper bound `parityPeriodogram ω w ≤ k` for ALL `ω : ℝ`, `w : Fin k → Bool`. -/
theorem parityPeriodogram_le_k {k : ℕ} (ω : ℝ) (w : Fin k → Bool) :
    parityPeriodogram ω w ≤ (k : ℝ) := by
  unfold parityPeriodogram dftPeriodogram
  by_cases hk0 : k = 0
  · subst hk0; simp
  · have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
    rw [mul_one, div_le_iff₀ hkpos]
    have hcos_abs : |∑ j : Fin k, paritySpin (w j) * Real.cos (ω * (j.val : ℝ))| ≤
        ∑ j : Fin k, |Real.cos (ω * (j.val : ℝ))| := by
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j _ => ?_)
      rw [abs_mul]
      have hsp : |paritySpin (w j)| = 1 := by unfold paritySpin; cases w j <;> norm_num
      rw [hsp, one_mul]
    have hsin_abs : |∑ j : Fin k, paritySpin (w j) * Real.sin (ω * (j.val : ℝ))| ≤
        ∑ j : Fin k, |Real.sin (ω * (j.val : ℝ))| := by
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j _ => ?_)
      rw [abs_mul]
      have hsp : |paritySpin (w j)| = 1 := by unfold paritySpin; cases w j <;> norm_num
      rw [hsp, one_mul]
    -- Cauchy–Schwarz on `(∑ |cos|)^2 + (∑ |sin|)^2 ≤ k * ∑ (cos^2 + sin^2) = k^2`:
    have hcs : ∀ f : Fin k → ℝ, (∑ j : Fin k, f j) ^ 2 ≤ (k : ℝ) * ∑ j : Fin k, (f j) ^ 2 := fun f => by
      have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin k)) (fun _ => (1 : ℝ)) f
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h
      exact h
    have hc2 : (∑ j : Fin k, paritySpin (w j) * Real.cos (ω * (j.val : ℝ))) ^ 2 ≤
        (k : ℝ) * ∑ j : Fin k, (Real.cos (ω * (j.val : ℝ))) ^ 2 := by
      calc (∑ j : Fin k, paritySpin (w j) * Real.cos (ω * (j.val : ℝ))) ^ 2
          = |∑ j : Fin k, paritySpin (w j) * Real.cos (ω * (j.val : ℝ))| ^ 2 := (sq_abs _).symm
        _ ≤ (∑ j : Fin k, |Real.cos (ω * (j.val : ℝ))|) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) hcos_abs 2
        _ ≤ (k : ℝ) * ∑ j : Fin k, |Real.cos (ω * (j.val : ℝ))| ^ 2 := hcs _
        _ = (k : ℝ) * ∑ j : Fin k, (Real.cos (ω * (j.val : ℝ))) ^ 2 := by
            congr 1; exact Finset.sum_congr rfl fun j _ => sq_abs _
    have hs2 : (∑ j : Fin k, paritySpin (w j) * Real.sin (ω * (j.val : ℝ))) ^ 2 ≤
        (k : ℝ) * ∑ j : Fin k, (Real.sin (ω * (j.val : ℝ))) ^ 2 := by
      calc (∑ j : Fin k, paritySpin (w j) * Real.sin (ω * (j.val : ℝ))) ^ 2
          = |∑ j : Fin k, paritySpin (w j) * Real.sin (ω * (j.val : ℝ))| ^ 2 := (sq_abs _).symm
        _ ≤ (∑ j : Fin k, |Real.sin (ω * (j.val : ℝ))|) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) hsin_abs 2
        _ ≤ (k : ℝ) * ∑ j : Fin k, |Real.sin (ω * (j.val : ℝ))| ^ 2 := hcs _
        _ = (k : ℝ) * ∑ j : Fin k, (Real.sin (ω * (j.val : ℝ))) ^ 2 := by
            congr 1; exact Finset.sum_congr rfl fun j _ => sq_abs _
    have hpyth : ∑ j : Fin k, ((Real.cos (ω * (j.val : ℝ))) ^ 2 + (Real.sin (ω * (j.val : ℝ))) ^ 2) = (k : ℝ) := by
      have h1 : ∀ j : Fin k, (Real.cos (ω * (j.val : ℝ))) ^ 2 + (Real.sin (ω * (j.val : ℝ))) ^ 2 = 1 :=
        fun j => Real.cos_sq_add_sin_sq _
      simp [h1]
    rw [Finset.sum_add_distrib] at hpyth
    nlinarith only [hc2, hs2, hpyth]

/-- Exact double-sum cosine expansion of `dftPeriodogram`:
`dftPeriodogram σsq ω x = (∑ j, ∑ l, x j * x l * cos(ω (j - l))) / (k * σsq)`. -/
theorem dftPeriodogram_eq_double_sum {k : ℕ} (σsq ω : ℝ) (x : Fin k → ℝ) :
    dftPeriodogram σsq ω x =
      (∑ j : Fin k, ∑ l : Fin k, x j * x l * Real.cos (ω * ((j.val : ℝ) - (l.val : ℝ)))) /
        ((k : ℝ) * σsq) := by
  unfold dftPeriodogram
  congr 1
  have hsq : ∀ f : Fin k → ℝ, (∑ j : Fin k, f j) ^ 2 = ∑ j : Fin k, ∑ l : Fin k, f j * f l := fun f => by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => Finset.mul_sum _ _ _
  rw [hsq, hsq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hcos : Real.cos (ω * ((j.val : ℝ) - (l.val : ℝ))) =
      Real.cos (ω * (j.val : ℝ)) * Real.cos (ω * (l.val : ℝ)) +
      Real.sin (ω * (j.val : ℝ)) * Real.sin (ω * (l.val : ℝ)) := by
    rw [mul_sub, Real.cos_sub]
  rw [hcos]; ring

/-- Exact Dirichlet cosine sum at integer Fourier multiple `2π m / k`:
`∑_{j : Fin k} cos(2π m j / k) = if (k : ℤ) ∣ m then k else 0`. -/
theorem sum_cos_int_fourierFreq {k : ℕ} (hk : 1 ≤ k) (m : ℤ) :
    ∑ j : Fin k, Real.cos (2 * Real.pi * (m : ℝ) * (j.val : ℝ) / (k : ℝ)) =
      if (k : ℤ) ∣ m then (k : ℝ) else 0 := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  by_cases hdvd : (k : ℤ) ∣ m
  · simp only [hdvd, ↓reduceIte]
    obtain ⟨q, rfl⟩ := hdvd
    have h1 : ∀ j : Fin k, Real.cos (2 * Real.pi * (((k : ℤ) * q : ℤ) : ℝ) * (j.val : ℝ) / (k : ℝ)) = 1 := by
      intro j
      have harg : 2 * Real.pi * (((k : ℤ) * q : ℤ) : ℝ) * (j.val : ℝ) / (k : ℝ) =
          0 + ((q * (j.val : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by
        push_cast; field_simp [hkpos.ne']; ring
      rw [harg, Real.cos_add_int_mul_two_pi, Real.cos_zero]
    rw [Finset.sum_congr rfl fun j _ => h1 j]; simp
  · simp only [hdvd, ↓reduceIte]
    set θ : ℝ := 2 * Real.pi * (m : ℝ) / (k : ℝ)
    have hsin_ne : Real.sin (θ / 2) ≠ 0 := by
      intro hzero
      obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp hzero
      have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
      have harg : θ / 2 = ((m : ℝ) / (k : ℝ)) * Real.pi := by dsimp only [θ]; ring
      rw [harg] at hn
      have hdiv_eq : (m : ℝ) / (k : ℝ) = (n : ℝ) := mul_right_cancel₀ hpi_ne hn.symm
      have hm_eq : (m : ℝ) = ((k : ℤ) * n : ℤ) := by
        push_cast; rw [div_eq_iff hkpos.ne'] at hdiv_eq; linarith only [hdiv_eq]
      have hm_int : m = (k : ℤ) * n := by exact_mod_cast hm_eq
      exact hdvd ⟨n, hm_int⟩
    have h2sin_ne : 2 * Real.sin (θ / 2) ≠ 0 := mul_ne_zero (by norm_num) hsin_ne
    have htel : ∀ n : ℕ,
        2 * Real.sin (θ / 2) * ∑ j ∈ Finset.range n, Real.cos (θ * (j : ℝ)) =
          Real.sin (θ * ((n : ℝ) - 1 / 2)) - Real.sin (-(θ / 2)) := by
      intro n; induction n with
      | zero =>
        simp only [Finset.range_zero, Finset.sum_empty, mul_zero, Nat.cast_zero]
        have harg : θ * ((0 : ℝ) - 1 / 2) = -(θ / 2) := by ring
        rw [harg, sub_self]
      | succ n ih =>
        rw [Finset.sum_range_succ, mul_add, ih]
        have htrig : 2 * Real.sin (θ / 2) * Real.cos (θ * (n : ℝ)) =
            Real.sin (θ * (((n + 1 : ℕ) : ℝ) - 1 / 2)) - Real.sin (θ * ((n : ℝ) - 1 / 2)) := by
          have ha : θ * (((n + 1 : ℕ) : ℝ) - 1 / 2) = θ * (n : ℝ) + θ / 2 := by push_cast; ring
          have hb : θ * ((n : ℝ) - 1 / 2) = θ * (n : ℝ) - θ / 2 := by ring
          rw [ha, hb, Real.sin_add, Real.sin_sub]; ring
        linarith only [htrig]
    have hsum_eq : ∑ j : Fin k, Real.cos (2 * Real.pi * (m : ℝ) * (j.val : ℝ) / (k : ℝ)) =
        ∑ j ∈ Finset.range k, Real.cos (θ * (j : ℝ)) := by
      rw [Fin.sum_univ_eq_sum_range (fun j => Real.cos (2 * Real.pi * (m : ℝ) * (j : ℝ) / (k : ℝ))) k]
      refine Finset.sum_congr rfl fun j _ => by congr 1; dsimp only [θ]; ring
    rw [hsum_eq]
    have hmul0 := htel k
    have hperiod : θ * ((k : ℝ) - 1 / 2) = -(θ / 2) + (m : ℝ) * (2 * Real.pi) := by
      dsimp only [θ]; field_simp [hkpos.ne']; ring
    rw [hperiod, Real.sin_add_int_mul_two_pi, sub_self] at hmul0
    exact (mul_eq_zero.mp hmul0).resolve_left h2sin_ne

/-- Exact Dirichlet sine sum at integer Fourier multiple `2π m / k`:
`∑_{j : Fin k} sin(2π m j / k) = 0`. -/
theorem sum_sin_int_fourierFreq {k : ℕ} (hk : 1 ≤ k) (m : ℤ) :
    ∑ j : Fin k, Real.sin (2 * Real.pi * (m : ℝ) * (j.val : ℝ) / (k : ℝ)) = 0 := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  by_cases hdvd : (k : ℤ) ∣ m
  · obtain ⟨q, rfl⟩ := hdvd
    have h0 : ∀ j : Fin k, Real.sin (2 * Real.pi * (((k : ℤ) * q : ℤ) : ℝ) * (j.val : ℝ) / (k : ℝ)) = 0 := by
      intro j
      have harg : 2 * Real.pi * (((k : ℤ) * q : ℤ) : ℝ) * (j.val : ℝ) / (k : ℝ) =
          0 + ((q * (j.val : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by
        push_cast; field_simp [hkpos.ne']; ring
      rw [harg, Real.sin_add_int_mul_two_pi, Real.sin_zero]
    rw [Finset.sum_congr rfl fun j _ => h0 j]; simp
  · set θ : ℝ := 2 * Real.pi * (m : ℝ) / (k : ℝ)
    have hsin_ne : Real.sin (θ / 2) ≠ 0 := by
      intro hzero
      obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp hzero
      have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
      have harg : θ / 2 = ((m : ℝ) / (k : ℝ)) * Real.pi := by dsimp only [θ]; ring
      rw [harg] at hn
      have hdiv_eq : (m : ℝ) / (k : ℝ) = (n : ℝ) := mul_right_cancel₀ hpi_ne hn.symm
      have hm_eq : (m : ℝ) = ((k : ℤ) * n : ℤ) := by
        push_cast; rw [div_eq_iff hkpos.ne'] at hdiv_eq; linarith only [hdiv_eq]
      have hm_int : m = (k : ℤ) * n := by exact_mod_cast hm_eq
      exact hdvd ⟨n, hm_int⟩
    have h2sin_ne : 2 * Real.sin (θ / 2) ≠ 0 := mul_ne_zero (by norm_num) hsin_ne
    have htel : ∀ n : ℕ,
        2 * Real.sin (θ / 2) * ∑ j ∈ Finset.range n, Real.sin (θ * (j : ℝ)) =
          Real.cos (-(θ / 2)) - Real.cos (θ * ((n : ℝ) - 1 / 2)) := by
      intro n; induction n with
      | zero =>
        simp only [Finset.range_zero, Finset.sum_empty, mul_zero, Nat.cast_zero]
        have harg : θ * ((0 : ℝ) - 1 / 2) = -(θ / 2) := by ring
        rw [harg, sub_self]
      | succ n ih =>
        rw [Finset.sum_range_succ, mul_add, ih]
        have htrig : 2 * Real.sin (θ / 2) * Real.sin (θ * (n : ℝ)) =
            Real.cos (θ * ((n : ℝ) - 1 / 2)) - Real.cos (θ * (((n + 1 : ℕ) : ℝ) - 1 / 2)) := by
          have ha : θ * (((n + 1 : ℕ) : ℝ) - 1 / 2) = θ * (n : ℝ) + θ / 2 := by push_cast; ring
          have hb : θ * ((n : ℝ) - 1 / 2) = θ * (n : ℝ) - θ / 2 := by ring
          rw [ha, hb, Real.cos_add, Real.cos_sub]; ring
        linarith only [htrig]
    have hsum_eq : ∑ j : Fin k, Real.sin (2 * Real.pi * (m : ℝ) * (j.val : ℝ) / (k : ℝ)) =
        ∑ j ∈ Finset.range k, Real.sin (θ * (j : ℝ)) := by
      rw [Fin.sum_univ_eq_sum_range (fun j => Real.sin (2 * Real.pi * (m : ℝ) * (j : ℝ) / (k : ℝ))) k]
      refine Finset.sum_congr rfl fun j _ => by congr 1; dsimp only [θ]; ring
    rw [hsum_eq]
    have hmul0 := htel k
    have hperiod : θ * ((k : ℝ) - 1 / 2) = -(θ / 2) + (m : ℝ) * (2 * Real.pi) := by
      dsimp only [θ]; field_simp [hkpos.ne']; ring
    rw [hperiod, Real.cos_add_int_mul_two_pi, sub_self] at hmul0
    exact (mul_eq_zero.mp hmul0).resolve_left h2sin_ne

/-- Exact `∑ cos^2` and `∑ sin^2` at Fourier frequency `ω_r = 2π r / k`:
`∑ cos^2 = if 2*r % k = 0 then k else k/2`, `∑ sin^2 = if 2*r % k = 0 then 0 else k/2`. -/
theorem sum_cos_sq_fourierFreq {k : ℕ} (hk : 1 ≤ k) (r : ℕ) :
    ∑ j : Fin k, (Real.cos (fourierFreq k r * (j.val : ℝ))) ^ 2 =
      if 2 * r % k = 0 then (k : ℝ) else (k : ℝ) / 2 := by
  have hrew : ∀ j : Fin k, (Real.cos (fourierFreq k r * (j.val : ℝ))) ^ 2 =
      (1 + Real.cos (2 * Real.pi * (((2 * r : ℕ) : ℤ) : ℝ) * (j.val : ℝ) / (k : ℝ))) / 2 := fun j => by
    have harg : 2 * Real.pi * (((2 * r : ℕ) : ℤ) : ℝ) * (j.val : ℝ) / (k : ℝ) =
        2 * (fourierFreq k r * (j.val : ℝ)) := by
      unfold fourierFreq; push_cast; ring
    rw [harg, Real.cos_two_mul]; ring
  rw [Finset.sum_congr rfl fun j _ => hrew j, ← Finset.sum_div, Finset.sum_add_distrib,
    sum_cos_int_fourierFreq hk ((2 * r : ℕ) : ℤ)]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hdvd_iff : (k : ℤ) ∣ ((2 * r : ℕ) : ℤ) ↔ 2 * r % k = 0 := by
    rw [Int.natCast_dvd_natCast, Nat.dvd_iff_mod_eq_zero]
  by_cases h : 2 * r % k = 0
  · have h' : (k : ℤ) ∣ ((2 * r : ℕ) : ℤ) := hdvd_iff.mpr h
    simp only [h, h', ↓reduceIte]; ring
  · have h' : ¬ ((k : ℤ) ∣ ((2 * r : ℕ) : ℤ)) := fun hc => h (hdvd_iff.mp hc)
    simp only [h, h', ↓reduceIte, add_zero]

theorem sum_sin_sq_fourierFreq {k : ℕ} (hk : 1 ≤ k) (r : ℕ) :
    ∑ j : Fin k, (Real.sin (fourierFreq k r * (j.val : ℝ))) ^ 2 =
      if 2 * r % k = 0 then 0 else (k : ℝ) / 2 := by
  have hpyth : ∑ j : Fin k, ((Real.cos (fourierFreq k r * (j.val : ℝ))) ^ 2 +
      (Real.sin (fourierFreq k r * (j.val : ℝ))) ^ 2) = (k : ℝ) := by
    have h1 : ∀ j : Fin k, (Real.cos (fourierFreq k r * (j.val : ℝ))) ^ 2 +
        (Real.sin (fourierFreq k r * (j.val : ℝ))) ^ 2 = 1 := fun j => Real.cos_sq_add_sin_sq _
    simp [h1]
  rw [Finset.sum_add_distrib, sum_cos_sq_fourierFreq hk r] at hpyth
  split_ifs at hpyth ⊢ <;> linarith only [hpyth]

/-- Exact 2-frequency Dirichlet squared-kernel identity:
`∑_{j, l : Fin k} cos(ω_r (j - l)) * cos(ω_s (j - l)) = ((if k ∣ (r+s) then k^2 else 0) + (if k ∣ (r-s) then k^2 else 0)) / 2`. -/
theorem sum_cos_sub_mul_cos_sub_fourierFreq {k : ℕ} (hk : 1 ≤ k) (r s : ℕ) :
    ∑ j : Fin k, ∑ l : Fin k,
        Real.cos (fourierFreq k r * ((j.val : ℝ) - (l.val : ℝ))) *
        Real.cos (fourierFreq k s * ((j.val : ℝ) - (l.val : ℝ))) =
      ((if (k : ℤ) ∣ ((r : ℤ) + (s : ℤ)) then (k : ℝ) ^ 2 else 0) +
       (if (k : ℤ) ∣ ((r : ℤ) - (s : ℤ)) then (k : ℝ) ^ 2 else 0)) / 2 := by
  have hsingle : ∀ m : ℤ,
      ∑ j : Fin k, ∑ l : Fin k, Real.cos (2 * Real.pi * (m : ℝ) * ((j.val : ℝ) - (l.val : ℝ)) / (k : ℝ)) =
        if (k : ℤ) ∣ m then (k : ℝ) ^ 2 else 0 := by
    intro m
    have hexp : ∀ j l : Fin k,
        Real.cos (2 * Real.pi * (m : ℝ) * ((j.val : ℝ) - (l.val : ℝ)) / (k : ℝ)) =
          Real.cos (2 * Real.pi * (m : ℝ) * (j.val : ℝ) / (k : ℝ)) *
            Real.cos (2 * Real.pi * (m : ℝ) * (l.val : ℝ) / (k : ℝ)) +
          Real.sin (2 * Real.pi * (m : ℝ) * (j.val : ℝ) / (k : ℝ)) *
            Real.sin (2 * Real.pi * (m : ℝ) * (l.val : ℝ) / (k : ℝ)) := fun j l => by
      have harg : 2 * Real.pi * (m : ℝ) * ((j.val : ℝ) - (l.val : ℝ)) / (k : ℝ) =
          2 * Real.pi * (m : ℝ) * (j.val : ℝ) / (k : ℝ) -
          2 * Real.pi * (m : ℝ) * (l.val : ℝ) / (k : ℝ) := by ring
      rw [harg, Real.cos_sub]
    have hsum : ∑ j : Fin k, ∑ l : Fin k,
          Real.cos (2 * Real.pi * (m : ℝ) * ((j.val : ℝ) - (l.val : ℝ)) / (k : ℝ)) =
        (∑ j : Fin k, Real.cos (2 * Real.pi * (m : ℝ) * (j.val : ℝ) / (k : ℝ))) ^ 2 +
        (∑ j : Fin k, Real.sin (2 * Real.pi * (m : ℝ) * (j.val : ℝ) / (k : ℝ))) ^ 2 := by
      have hsq : ∀ f : Fin k → ℝ, (∑ j : Fin k, f j) ^ 2 = ∑ j : Fin k, ∑ l : Fin k, f j * f l := fun f => by
        rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => Finset.mul_sum _ _ _
      rw [hsq, hsq, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun l _ => hexp j l
    rw [hsum, sum_cos_int_fourierFreq hk m, sum_sin_int_fourierFreq hk m]
    split_ifs <;> ring
  have hprod : ∀ j l : Fin k,
      Real.cos (fourierFreq k r * ((j.val : ℝ) - (l.val : ℝ))) *
        Real.cos (fourierFreq k s * ((j.val : ℝ) - (l.val : ℝ))) =
      (Real.cos (2 * Real.pi * (((r : ℤ) + (s : ℤ) : ℤ) : ℝ) * ((j.val : ℝ) - (l.val : ℝ)) / (k : ℝ)) +
       Real.cos (2 * Real.pi * (((r : ℤ) - (s : ℤ) : ℤ) : ℝ) * ((j.val : ℝ) - (l.val : ℝ)) / (k : ℝ))) / 2 := fun j l => by
    have ha : 2 * Real.pi * (((r : ℤ) + (s : ℤ) : ℤ) : ℝ) * ((j.val : ℝ) - (l.val : ℝ)) / (k : ℝ) =
        fourierFreq k r * ((j.val : ℝ) - (l.val : ℝ)) + fourierFreq k s * ((j.val : ℝ) - (l.val : ℝ)) := by
      unfold fourierFreq; push_cast; ring
    have hb : 2 * Real.pi * (((r : ℤ) - (s : ℤ) : ℤ) : ℝ) * ((j.val : ℝ) - (l.val : ℝ)) / (k : ℝ) =
        fourierFreq k r * ((j.val : ℝ) - (l.val : ℝ)) - fourierFreq k s * ((j.val : ℝ) - (l.val : ℝ)) := by
      unfold fourierFreq; push_cast; ring
    rw [ha, hb, Real.cos_add, Real.cos_sub]; ring
  calc ∑ j : Fin k, ∑ l : Fin k,
          Real.cos (fourierFreq k r * ((j.val : ℝ) - (l.val : ℝ))) *
          Real.cos (fourierFreq k s * ((j.val : ℝ) - (l.val : ℝ)))
      = (∑ j : Fin k, ∑ l : Fin k,
          (Real.cos (2 * Real.pi * (((r : ℤ) + (s : ℤ) : ℤ) : ℝ) * ((j.val : ℝ) - (l.val : ℝ)) / (k : ℝ)) +
           Real.cos (2 * Real.pi * (((r : ℤ) - (s : ℤ) : ℤ) : ℝ) * ((j.val : ℝ) - (l.val : ℝ)) / (k : ℝ)))) / 2 := by
        rw [Finset.sum_div]; refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun l _ => hprod j l
    _ = ((∑ j : Fin k, ∑ l : Fin k,
            Real.cos (2 * Real.pi * (((r : ℤ) + (s : ℤ) : ℤ) : ℝ) * ((j.val : ℝ) - (l.val : ℝ)) / (k : ℝ))) +
         (∑ j : Fin k, ∑ l : Fin k,
            Real.cos (2 * Real.pi * (((r : ℤ) - (s : ℤ) : ℤ) : ℝ) * ((j.val : ℝ) - (l.val : ℝ)) / (k : ℝ)))) / 2 := by
        congr 1
        simp_rw [Finset.sum_add_distrib]
    _ = ((if (k : ℤ) ∣ ((r : ℤ) + (s : ℤ)) then (k : ℝ) ^ 2 else 0) +
         (if (k : ℤ) ∣ ((r : ℤ) - (s : ℤ)) then (k : ℝ) ^ 2 else 0)) / 2 := by
        rw [hsingle ((r : ℤ) + (s : ℤ)), hsingle ((r : ℤ) - (s : ℤ))]

/-- Universal product factorization for `prodExp`:
`prodExp w (fun u => ∏ i, f i (u i)) = ∏ i, ∑ a, w a * f i a`. -/
theorem prodExp_prod {α : Type*} [Fintype α] {k : ℕ} (w : α → ℝ) (f : Fin k → α → ℝ) :
    prodExp w (fun u => ∏ i : Fin k, f i (u i)) = ∏ i : Fin k, ∑ a : α, w a * f i a := by
  unfold prodExp
  have h1 : ∀ u : Fin k → α, (∏ i : Fin k, w (u i)) * (∏ i : Fin k, f i (u i)) =
      ∏ i : Fin k, (w (u i) * f i (u i)) := fun u => (Finset.prod_mul_distrib).symm
  simp_rw [h1]
  exact (Fintype.prod_sum (fun i a => w a * f i a)).symm

/-- Multiplicity of index `i` in a pair `(j, l)` of `Fin k` indices. -/
private def pairMult {k : ℕ} (j l i : Fin k) : ℕ :=
  (if i = j then 1 else 0) + (if i = l then 1 else 0)

/-- Multiplicity of index `i` in a 4-tuple `(j₁, l₁, j₂, l₂)` of `Fin k` indices. -/
private def quadMult {k : ℕ} (j₁ l₁ j₂ l₂ i : Fin k) : ℕ :=
  (if i = j₁ then 1 else 0) + (if i = l₁ then 1 else 0) +
  (if i = j₂ then 1 else 0) + (if i = l₂ then 1 else 0)

/-- Exact 2-index factorization for ANY finite product measure (without assuming `m_0 = 1` or `m_1 = 0`). -/
private theorem prodExp_pair_eq_prod {α : Type*} [Fintype α] {k : ℕ} (w g : α → ℝ) (j l : Fin k) :
    prodExp w (fun u => g (u j) * g (u l)) =
      ∏ i : Fin k, ∑ a : α, w a * (g a) ^ (pairMult j l i) := by
  rw [← prodExp_prod]
  unfold prodExp
  refine Finset.sum_congr rfl fun u _ => ?_
  congr 1
  have h1 : ∀ i : Fin k, (g (u i)) ^ (pairMult j l i) =
      (if i = j then g (u i) else 1) * (if i = l then g (u i) else 1) := fun i => by
    unfold pairMult; rw [pow_add]; split_ifs <;> simp
  simp_rw [h1, Finset.prod_mul_distrib]
  simp only [Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Exact 4-index factorization for ANY finite product measure (without assuming `m_0 = 1` or `m_1 = 0`). -/
private theorem prodExp_quad_eq_prod {α : Type*} [Fintype α] {k : ℕ} (w g : α → ℝ) (j₁ l₁ j₂ l₂ : Fin k) :
    prodExp w (fun u => g (u j₁) * g (u l₁) * g (u j₂) * g (u l₂)) =
      ∏ i : Fin k, ∑ a : α, w a * (g a) ^ (quadMult j₁ l₁ j₂ l₂ i) := by
  rw [← prodExp_prod]
  unfold prodExp
  refine Finset.sum_congr rfl fun u _ => ?_
  congr 1
  have h1 : ∀ i : Fin k, (g (u i)) ^ (quadMult j₁ l₁ j₂ l₂ i) =
      (if i = j₁ then g (u i) else 1) * (if i = l₁ then g (u i) else 1) *
      (if i = j₂ then g (u i) else 1) * (if i = l₂ then g (u i) else 1) := fun i => by
    unfold quadMult; simp only [pow_add]; split_ifs <;> simp
  simp_rw [h1, Finset.prod_mul_distrib]
  simp only [Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Universal 2-index identity for any normalized zero-mean moment sequence (`m 0 = 1, m 1 = 0`). -/
private theorem prod_pairMult_zero_mean {k : ℕ} (m : ℕ → ℝ) (hm0 : m 0 = 1) (hm1 : m 1 = 0)
    (j l : Fin k) :
    ∏ i : Fin k, m (pairMult j l i) = if j = l then m 2 else 0 := by
  by_cases hjl : j = l
  · subst hjl; simp only [↓reduceIte]
    rw [Finset.prod_eq_single j]
    · unfold pairMult; simp
    · intro i _ hne; unfold pairMult; simp [hne, hm0]
    · intro hnot; exact absurd (Finset.mem_univ j) hnot
  · simp only [hjl, ↓reduceIte]
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    unfold pairMult; simp [hjl, hm1]

/-- Universal 4-index moment identity for any normalized zero-mean moment sequence (`m 0 = 1, m 1 = 0`):
`∏ i, m (quadMult j₁ l₁ j₂ l₂ i) = (m 4 - 3 * (m 2)^2) * 1_{j₁=l₁=j₂=l₂} + (m 2)^2 * (1_{j₁=l₁, j₂=l₂} + 1_{j₁=j₂, l₁=l₂} + 1_{j₁=l₂, l₁=j₂})`. -/
private theorem prod_quadMult_zero_mean {k : ℕ} (m : ℕ → ℝ) (hm0 : m 0 = 1) (hm1 : m 1 = 0)
    (j₁ l₁ j₂ l₂ : Fin k) :
    ∏ i : Fin k, m (quadMult j₁ l₁ j₂ l₂ i) =
      (m 4 - 3 * (m 2) ^ 2) * (if j₁ = l₁ ∧ j₁ = j₂ ∧ j₁ = l₂ then 1 else 0) +
      (m 2) ^ 2 * ((if j₁ = l₁ ∧ j₂ = l₂ then 1 else 0) +
                   (if j₁ = j₂ ∧ l₁ = l₂ then 1 else 0) +
                   (if j₁ = l₂ ∧ l₁ = j₂ then 1 else 0)) := by
  by_cases h1 : j₁ = l₁
  · subst h1
    by_cases h2 : j₁ = j₂
    · subst h2
      by_cases h3 : j₁ = l₂
      · subst h3
        simp only [true_and, ↓reduceIte]
        rw [Finset.prod_eq_single j₁]
        · unfold quadMult; simp; ring
        · intro i _ hne; unfold quadMult; simp [hne, hm0]
        · intro hnot; exact absurd (Finset.mem_univ j₁) hnot
      · -- `j₁ = l₁ = j₂ ≠ l₂`: `quadMult l₂ = 1`, product is `0`:
        have hzero : ∏ i : Fin k, m (quadMult j₁ j₁ j₁ l₂ i) = 0 := by
          refine Finset.prod_eq_zero (Finset.mem_univ l₂) ?_
          unfold quadMult; simp [Ne.symm h3, hm1]
        rw [hzero]; simp [h3]
    · by_cases h3 : j₂ = l₂
      · subst h3
        -- `j₁ = l₁ ≠ j₂ = l₂`: two distinct indices with multiplicity `2`, product is `(m 2)^2`:
        have hpair : ∏ i : Fin k, m (quadMult j₁ j₁ j₂ j₂ i) = (m 2) ^ 2 := by
          have hsub : ∀ i ∈ (Finset.univ : Finset (Fin k)), i ∉ ({j₁, j₂} : Finset (Fin k)) →
              m (quadMult j₁ j₁ j₂ j₂ i) = 1 := by
            intro i _ hnot
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
            unfold quadMult; simp [hnot.1, hnot.2, hm0]
          rw [← Finset.prod_subset (Finset.subset_univ ({j₁, j₂} : Finset (Fin k))) hsub,
            Finset.prod_pair h2]
          unfold quadMult; simp [h2, Ne.symm h2, sq]
        rw [hpair]; simp [h2]
      · -- `j₁ = l₁`, `j₁ ≠ j₂`, `j₂ ≠ l₂`: `quadMult j₂ = 1`, product is `0`:
        have hzero : ∏ i : Fin k, m (quadMult j₁ j₁ j₂ l₂ i) = 0 := by
          refine Finset.prod_eq_zero (Finset.mem_univ j₂) ?_
          unfold quadMult; simp [Ne.symm h2, h3, hm1]
        rw [hzero]; simp [h2, h3]
  · -- `j₁ ≠ l₁`:
    by_cases h2 : j₁ = j₂
    · subst h2
      by_cases h3 : l₁ = l₂
      · subst h3
        -- `j₁ = j₂ ≠ l₁ = l₂`:
        have hpair : ∏ i : Fin k, m (quadMult j₁ l₁ j₁ l₁ i) = (m 2) ^ 2 := by
          have hsub : ∀ i ∈ (Finset.univ : Finset (Fin k)), i ∉ ({j₁, l₁} : Finset (Fin k)) →
              m (quadMult j₁ l₁ j₁ l₁ i) = 1 := by
            intro i _ hnot
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
            unfold quadMult; simp [hnot.1, hnot.2, hm0]
          rw [← Finset.prod_subset (Finset.subset_univ ({j₁, l₁} : Finset (Fin k))) hsub,
            Finset.prod_pair h1]
          unfold quadMult; simp [h1, Ne.symm h1, sq]
        rw [hpair]; simp [h1]
      · -- `j₁ = j₂`, `j₁ ≠ l₁`, `l₁ ≠ l₂`: `quadMult l₁ = 1`, product is `0`:
        have hzero : ∏ i : Fin k, m (quadMult j₁ l₁ j₁ l₂ i) = 0 := by
          refine Finset.prod_eq_zero (Finset.mem_univ l₁) ?_
          unfold quadMult; simp [Ne.symm h1, h3, hm1]
        rw [hzero]; simp [h1, Ne.symm h1, h3]
    · by_cases h3 : j₁ = l₂
      · subst h3
        by_cases h4 : l₁ = j₂
        · subst h4
          -- `j₁ = l₂ ≠ l₁ = j₂`:
          have hpair : ∏ i : Fin k, m (quadMult j₁ l₁ l₁ j₁ i) = (m 2) ^ 2 := by
            have hsub : ∀ i ∈ (Finset.univ : Finset (Fin k)), i ∉ ({j₁, l₁} : Finset (Fin k)) →
                m (quadMult j₁ l₁ l₁ j₁ i) = 1 := by
              intro i _ hnot
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
              unfold quadMult; simp [hnot.1, hnot.2, hm0]
            rw [← Finset.prod_subset (Finset.subset_univ ({j₁, l₁} : Finset (Fin k))) hsub,
              Finset.prod_pair h1]
            unfold quadMult; simp [h1, Ne.symm h1, sq]
          rw [hpair]; simp [h1]
        · -- `j₁ = l₂`, `j₁ ≠ l₁`, `l₁ ≠ j₂`: `quadMult l₁ = 1`:
          have hzero : ∏ i : Fin k, m (quadMult j₁ l₁ j₂ j₁ i) = 0 := by
            refine Finset.prod_eq_zero (Finset.mem_univ l₁) ?_
            unfold quadMult; simp [Ne.symm h1, h4, hm1]
          rw [hzero]; simp [h1, h2, h4]
      · -- `j₁ ≠ l₁`, `j₁ ≠ j₂`, `j₁ ≠ l₂`: `quadMult j₁ = 1`:
        have hzero : ∏ i : Fin k, m (quadMult j₁ l₁ j₂ l₂ i) = 0 := by
          refine Finset.prod_eq_zero (Finset.mem_univ j₁) ?_
          unfold quadMult; simp [h1, h2, h3, hm1]
        rw [hzero]; simp [h1, h2, h3]

/-- Master Fourier-frequency covariance evaluation from abstract moment sequence `(m 0 = 1, m 1 = 0, m 2 = σsq > 0, m 4 = μ4)`. -/
private theorem dft_cov_from_moments {k : ℕ} (hk : 1 ≤ k) (r s : ℕ) (m : ℕ → ℝ)
    (hm0 : m 0 = 1) (hm1 : m 1 = 0) (hm2_pos : 0 < m 2) :
    (∑ j₁ : Fin k, ∑ l₁ : Fin k, ∑ j₂ : Fin k, ∑ l₂ : Fin k,
        (∏ i : Fin k, m (quadMult j₁ l₁ j₂ l₂ i)) *
        Real.cos (fourierFreq k r * ((j₁.val : ℝ) - (l₁.val : ℝ))) *
        Real.cos (fourierFreq k s * ((j₂.val : ℝ) - (l₂.val : ℝ)))) /
      (((k : ℝ) * m 2) ^ 2) - 1 =
      (if (k : ℤ) ∣ ((r : ℤ) + (s : ℤ)) then 1 else 0) +
      (if (k : ℤ) ∣ ((r : ℤ) - (s : ℤ)) then 1 else 0) +
      (m 4 / (m 2) ^ 2 - 3) / (k : ℝ) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hterm : ∀ j₁ l₁ j₂ l₂ : Fin k,
      (∏ i : Fin k, m (quadMult j₁ l₁ j₂ l₂ i)) *
        Real.cos (fourierFreq k r * ((j₁.val : ℝ) - (l₁.val : ℝ))) *
        Real.cos (fourierFreq k s * ((j₂.val : ℝ) - (l₂.val : ℝ))) =
      (m 4 - 3 * (m 2) ^ 2) *
        (if j₁ = l₁ ∧ j₁ = j₂ ∧ j₁ = l₂ then
          Real.cos (fourierFreq k r * ((j₁.val : ℝ) - (l₁.val : ℝ))) *
          Real.cos (fourierFreq k s * ((j₂.val : ℝ) - (l₂.val : ℝ))) else 0) +
      (m 2) ^ 2 *
        (if j₁ = l₁ ∧ j₂ = l₂ then
          Real.cos (fourierFreq k r * ((j₁.val : ℝ) - (l₁.val : ℝ))) *
          Real.cos (fourierFreq k s * ((j₂.val : ℝ) - (l₂.val : ℝ))) else 0) +
      (m 2) ^ 2 *
        (if j₁ = j₂ ∧ l₁ = l₂ then
          Real.cos (fourierFreq k r * ((j₁.val : ℝ) - (l₁.val : ℝ))) *
          Real.cos (fourierFreq k s * ((j₂.val : ℝ) - (l₂.val : ℝ))) else 0) +
      (m 2) ^ 2 *
        (if j₁ = l₂ ∧ l₁ = j₂ then
          Real.cos (fourierFreq k r * ((j₁.val : ℝ) - (l₁.val : ℝ))) *
          Real.cos (fourierFreq k s * ((j₂.val : ℝ) - (l₂.val : ℝ))) else 0) := fun j₁ l₁ j₂ l₂ => by
    rw [prod_quadMult_zero_mean m hm0 hm1]
    split_ifs <;> ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  -- Evaluate the 4 quadruple sums cleanly:
  have hS1 : ∑ j₁ : Fin k, ∑ l₁ : Fin k, ∑ j₂ : Fin k, ∑ l₂ : Fin k,
      (if j₁ = l₁ ∧ j₁ = j₂ ∧ j₁ = l₂ then
        Real.cos (fourierFreq k r * ((j₁.val : ℝ) - (l₁.val : ℝ))) *
        Real.cos (fourierFreq k s * ((j₂.val : ℝ) - (l₂.val : ℝ))) else 0) = (k : ℝ) := by
    have hinner : ∀ j₁ : Fin k, ∑ l₁ : Fin k, ∑ j₂ : Fin k, ∑ l₂ : Fin k,
        (if j₁ = l₁ ∧ j₁ = j₂ ∧ j₁ = l₂ then
          Real.cos (fourierFreq k r * ((j₁.val : ℝ) - (l₁.val : ℝ))) *
          Real.cos (fourierFreq k s * ((j₂.val : ℝ) - (l₂.val : ℝ))) else 0) = 1 := fun j₁ => by
      rw [Finset.sum_eq_single j₁]
      · rw [Finset.sum_eq_single j₁]
        · rw [Finset.sum_eq_single j₁]
          · simp
          · intro l₂ _ hne; simp [Ne.symm hne]
          · intro h; exact absurd (Finset.mem_univ j₁) h
        · intro j₂ _ hne
          refine Finset.sum_eq_zero fun l₂ _ => by simp [Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ j₁) h
      · intro l₁ _ hne
        refine Finset.sum_eq_zero fun j₂ _ => Finset.sum_eq_zero fun l₂ _ => by simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ j₁) h
    simp [hinner]
  have hS2 : ∑ j₁ : Fin k, ∑ l₁ : Fin k, ∑ j₂ : Fin k, ∑ l₂ : Fin k,
      (if j₁ = l₁ ∧ j₂ = l₂ then
        Real.cos (fourierFreq k r * ((j₁.val : ℝ) - (l₁.val : ℝ))) *
        Real.cos (fourierFreq k s * ((j₂.val : ℝ) - (l₂.val : ℝ))) else 0) = (k : ℝ) ^ 2 := by
    have hinner : ∀ j₁ : Fin k, ∑ l₁ : Fin k, ∑ j₂ : Fin k, ∑ l₂ : Fin k,
        (if j₁ = l₁ ∧ j₂ = l₂ then
          Real.cos (fourierFreq k r * ((j₁.val : ℝ) - (l₁.val : ℝ))) *
          Real.cos (fourierFreq k s * ((j₂.val : ℝ) - (l₂.val : ℝ))) else 0) = (k : ℝ) := fun j₁ => by
      rw [Finset.sum_eq_single j₁]
      · have h2 : ∀ j₂ : Fin k, ∑ l₂ : Fin k,
            (if j₁ = j₁ ∧ j₂ = l₂ then
              Real.cos (fourierFreq k r * ((j₁.val : ℝ) - (j₁.val : ℝ))) *
              Real.cos (fourierFreq k s * ((j₂.val : ℝ) - (l₂.val : ℝ))) else 0) = 1 := fun j₂ => by
          rw [Finset.sum_eq_single j₂]
          · simp
          · intro l₂ _ hne; simp [Ne.symm hne]
          · intro h; exact absurd (Finset.mem_univ j₂) h
        rw [Finset.sum_congr rfl fun j₂ _ => h2 j₂]; simp
      · intro l₁ _ hne
        refine Finset.sum_eq_zero fun j₂ _ => Finset.sum_eq_zero fun l₂ _ => by simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ j₁) h
    simp [hinner, sq]
  have hS3 : ∑ j₁ : Fin k, ∑ l₁ : Fin k, ∑ j₂ : Fin k, ∑ l₂ : Fin k,
      (if j₁ = j₂ ∧ l₁ = l₂ then
        Real.cos (fourierFreq k r * ((j₁.val : ℝ) - (l₁.val : ℝ))) *
        Real.cos (fourierFreq k s * ((j₂.val : ℝ) - (l₂.val : ℝ))) else 0) =
      ∑ j₁ : Fin k, ∑ l₁ : Fin k,
        Real.cos (fourierFreq k r * ((j₁.val : ℝ) - (l₁.val : ℝ))) *
        Real.cos (fourierFreq k s * ((j₁.val : ℝ) - (l₁.val : ℝ))) := by
    refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun l₁ _ => ?_
    rw [Finset.sum_eq_single j₁]
    · rw [Finset.sum_eq_single l₁]
      · simp
      · intro l₂ _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ l₁) h
    · intro j₂ _ hne
      refine Finset.sum_eq_zero fun l₂ _ => by simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ j₁) h
  have hS4 : ∑ j₁ : Fin k, ∑ l₁ : Fin k, ∑ j₂ : Fin k, ∑ l₂ : Fin k,
      (if j₁ = l₂ ∧ l₁ = j₂ then
        Real.cos (fourierFreq k r * ((j₁.val : ℝ) - (l₁.val : ℝ))) *
        Real.cos (fourierFreq k s * ((j₂.val : ℝ) - (l₂.val : ℝ))) else 0) =
      ∑ j₁ : Fin k, ∑ l₁ : Fin k,
        Real.cos (fourierFreq k r * ((j₁.val : ℝ) - (l₁.val : ℝ))) *
        Real.cos (fourierFreq k s * ((j₁.val : ℝ) - (l₁.val : ℝ))) := by
    refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun l₁ _ => ?_
    rw [Finset.sum_eq_single l₁]
    · rw [Finset.sum_eq_single j₁]
      · simp only [true_and, ↓reduceIte]
        have hneg : fourierFreq k s * ((l₁.val : ℝ) - (j₁.val : ℝ)) =
            -(fourierFreq k s * ((j₁.val : ℝ) - (l₁.val : ℝ))) := by ring
        rw [hneg, Real.cos_neg]
      · intro l₂ _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ j₁) h
    · intro j₂ _ hne
      refine Finset.sum_eq_zero fun l₂ _ => by simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ l₁) h
  rw [hS1, hS2, hS3, hS4, sum_cos_sub_mul_cos_sub_fourierFreq hk r s]
  split_ifs <;> field_simp [hkpos.ne', hm2_pos.ne'] <;> ring

/-- **Theorem 3.1 (`iid_dftPeriodogram_mean`, `iid_dftPeriodogram_cov_fourierFreq`,
`iid_dftPeriodogram_var_fourierFreq`, `iid_dftPeriodogram_parseval_row_sum`) —
General Finite-Support I.I.D. DFT Periodogram White-Noise Law**:
for ANY finite-support zero-mean i.i.d. distribution `(w, g)` with total mass `1`, mean `0`,
variance `σsq > 0`, and fourth moment `μ4` (`κ4 := μ4 / σsq^2 - 3`):
1. `𝔼[I_k(ω)] = 1` for EVERY `ω ∈ ℝ`;
2. `Cov(I_k(ω_r), I_k(ω_s)) = 1_{k ∣ (r+s)} + 1_{k ∣ (r-s)} + κ4 / k`;
3. `Var(I_k(ω_r)) = (if 2*r % k = 0 then 2 else 1) + κ4 / k`;
4. `Cov(I_k(ω_r), I_k(ω_s)) = κ4 / k` for distinct non-conjugate `r, s`;
5. `∑_{s : Fin k} Cov(I_k(ω_r), I_k(ω_s)) = 2 + κ4`! -/
theorem iid_dftPeriodogram_mean {α : Type*} [Fintype α] {k : ℕ} (hk : 1 ≤ k)
    (w g : α → ℝ) (σsq : ℝ)
    (hm0 : ∑ a : α, w a = 1) (hm1 : ∑ a : α, w a * g a = 0)
    (hm2 : ∑ a : α, w a * (g a) ^ 2 = σsq) (hσ : 0 < σsq) (ω : ℝ) :
    prodExp w (fun u : Fin k → α => dftPeriodogram σsq ω (fun j => g (u j))) = 1 := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  simp_rw [dftPeriodogram_eq_double_sum]
  unfold prodExp
  have hswap : ∑ u : Fin k → α, (∏ i : Fin k, w (u i)) *
        (∑ j : Fin k, ∑ l : Fin k, g (u j) * g (u l) * Real.cos (ω * ((j.val : ℝ) - (l.val : ℝ)))) =
      ∑ j : Fin k, ∑ l : Fin k,
        prodExp w (fun u => g (u j) * g (u l)) * Real.cos (ω * ((j.val : ℝ) - (l.val : ℝ))) := by
    have h1 : ∀ u : Fin k → α, (∏ i : Fin k, w (u i)) *
          (∑ j : Fin k, ∑ l : Fin k, g (u j) * g (u l) * Real.cos (ω * ((j.val : ℝ) - (l.val : ℝ)))) =
        ∑ j : Fin k, ∑ l : Fin k,
          (∏ i : Fin k, w (u i)) * (g (u j) * g (u l)) * Real.cos (ω * ((j.val : ℝ) - (l.val : ℝ))) := fun u => by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => by ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    unfold prodExp; rw [Finset.sum_mul]
  have hgoal_eq : ∑ u : Fin k → α, (∏ i : Fin k, w (u i)) *
        ((∑ j : Fin k, ∑ l : Fin k, g (u j) * g (u l) * Real.cos (ω * ((j.val : ℝ) - (l.val : ℝ)))) /
          ((k : ℝ) * σsq)) =
      (∑ j : Fin k, ∑ l : Fin k,
        prodExp w (fun u => g (u j) * g (u l)) * Real.cos (ω * ((j.val : ℝ) - (l.val : ℝ)))) /
        ((k : ℝ) * σsq) := by
    rw [← hswap, Finset.sum_div]
    refine Finset.sum_congr rfl fun u _ => by ring
  rw [hgoal_eq]
  let m : ℕ → ℝ := fun p => ∑ a : α, w a * (g a) ^ p
  have hm0' : m 0 = 1 := by simp [m, hm0]
  have hm1' : m 1 = 0 := by simp [m, hm1]
  have hm2' : m 2 = σsq := hm2
  have hpair_eval : ∀ j l : Fin k, prodExp w (fun u => g (u j) * g (u l)) = if j = l then σsq else 0 := fun j l => by
    rw [prodExp_pair_eq_prod]
    simpa only [m, hm2'] using prod_pairMult_zero_mean m hm0' hm1' j l
  simp_rw [hpair_eval]
  have hdiag : ∑ j : Fin k, ∑ l : Fin k, (if j = l then σsq else 0) * Real.cos (ω * ((j.val : ℝ) - (l.val : ℝ))) =
      (k : ℝ) * σsq := by
    have hinner : ∀ j : Fin k, ∑ l : Fin k, (if j = l then σsq else 0) * Real.cos (ω * ((j.val : ℝ) - (l.val : ℝ))) = σsq := fun j => by
      rw [Finset.sum_eq_single j]
      · simp
      · intro l _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ j) h
    rw [Finset.sum_congr rfl fun j _ => hinner j]; simp
  rw [hdiag, div_self (mul_pos hkpos hσ).ne']

theorem iid_dftPeriodogram_cov_fourierFreq {α : Type*} [Fintype α] {k : ℕ} (hk : 1 ≤ k)
    (w g : α → ℝ) (σsq μ4 : ℝ)
    (hm0 : ∑ a : α, w a = 1) (hm1 : ∑ a : α, w a * g a = 0)
    (hm2 : ∑ a : α, w a * (g a) ^ 2 = σsq) (hm4 : ∑ a : α, w a * (g a) ^ 4 = μ4)
    (hσ : 0 < σsq) (r s : ℕ) :
    prodExp w (fun u : Fin k → α =>
        (dftPeriodogram σsq (fourierFreq k r) (fun j => g (u j)) - 1) *
        (dftPeriodogram σsq (fourierFreq k s) (fun j => g (u j)) - 1)) =
      (if (k : ℤ) ∣ ((r : ℤ) + (s : ℤ)) then 1 else 0) +
      (if (k : ℤ) ∣ ((r : ℤ) - (s : ℤ)) then 1 else 0) +
      (μ4 / σsq ^ 2 - 3) / (k : ℝ) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have htot : prodExp w (fun _ : Fin k → α => (1 : ℝ)) = 1 := by
    have h := prodExp_prod (k := k) w (fun _ _ => (1 : ℝ))
    simp only [Finset.prod_const_one, mul_one, hm0] at h
    exact h
  have hmean_r := iid_dftPeriodogram_mean hk w g σsq hm0 hm1 hm2 hσ (fourierFreq k r)
  have hmean_s := iid_dftPeriodogram_mean hk w g σsq hm0 hm1 hm2 hσ (fourierFreq k s)
  have hcov_expand : prodExp w (fun u : Fin k → α =>
        (dftPeriodogram σsq (fourierFreq k r) (fun j => g (u j)) - 1) *
        (dftPeriodogram σsq (fourierFreq k s) (fun j => g (u j)) - 1)) =
      prodExp w (fun u : Fin k → α => dftPeriodogram σsq (fourierFreq k r) (fun j => g (u j)) *
        dftPeriodogram σsq (fourierFreq k s) (fun j => g (u j))) - 1 := by
    unfold prodExp at htot hmean_r hmean_s ⊢
    have h1 : ∀ u : Fin k → α,
        (∏ i : Fin k, w (u i)) *
          ((dftPeriodogram σsq (fourierFreq k r) (fun j => g (u j)) - 1) *
           (dftPeriodogram σsq (fourierFreq k s) (fun j => g (u j)) - 1)) =
        (∏ i : Fin k, w (u i)) * (dftPeriodogram σsq (fourierFreq k r) (fun j => g (u j)) *
          dftPeriodogram σsq (fourierFreq k s) (fun j => g (u j))) -
        (∏ i : Fin k, w (u i)) * dftPeriodogram σsq (fourierFreq k r) (fun j => g (u j)) -
        (∏ i : Fin k, w (u i)) * dftPeriodogram σsq (fourierFreq k s) (fun j => g (u j)) +
        (∏ i : Fin k, w (u i)) * 1 := fun u => by ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    linarith only [htot, hmean_r, hmean_s]
  rw [hcov_expand]
  let m : ℕ → ℝ := fun p => ∑ a : α, w a * (g a) ^ p
  have hm0' : m 0 = 1 := by simp [m, hm0]
  have hm1' : m 1 = 0 := by simp [m, hm1]
  have hm2' : m 2 = σsq := hm2
  have hm4' : m 4 = μ4 := hm4
  have hprod_eq : prodExp w (fun u : Fin k → α => dftPeriodogram σsq (fourierFreq k r) (fun j => g (u j)) *
        dftPeriodogram σsq (fourierFreq k s) (fun j => g (u j))) =
      (∑ j₁ : Fin k, ∑ l₁ : Fin k, ∑ j₂ : Fin k, ∑ l₂ : Fin k,
          (∏ i : Fin k, m (quadMult j₁ l₁ j₂ l₂ i)) *
          Real.cos (fourierFreq k r * ((j₁.val : ℝ) - (l₁.val : ℝ))) *
          Real.cos (fourierFreq k s * ((j₂.val : ℝ) - (l₂.val : ℝ)))) /
        (((k : ℝ) * m 2) ^ 2) := by
    simp_rw [dftPeriodogram_eq_double_sum]
    rw [hm2']
    unfold prodExp
    have hstep : ∀ u : Fin k → α,
        (∏ i : Fin k, w (u i)) *
          (((∑ j₁ : Fin k, ∑ l₁ : Fin k, g (u j₁) * g (u l₁) * Real.cos (fourierFreq k r * ((j₁.val : ℝ) - (l₁.val : ℝ)))) / ((k : ℝ) * σsq)) *
           ((∑ j₂ : Fin k, ∑ l₂ : Fin k, g (u j₂) * g (u l₂) * Real.cos (fourierFreq k s * ((j₂.val : ℝ) - (l₂.val : ℝ)))) / ((k : ℝ) * σsq))) =
        (∑ j₁ : Fin k, ∑ l₁ : Fin k, ∑ j₂ : Fin k, ∑ l₂ : Fin k,
          ((∏ i : Fin k, w (u i)) * (g (u j₁) * g (u l₁) * g (u j₂) * g (u l₂))) *
          Real.cos (fourierFreq k r * ((j₁.val : ℝ) - (l₁.val : ℝ))) *
          Real.cos (fourierFreq k s * ((j₂.val : ℝ) - (l₂.val : ℝ)))) / (((k : ℝ) * σsq) ^ 2) := fun u => by
      rw [div_mul_div_comm, ← sq, ← mul_div_assoc]
      congr 1
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j₁ _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l₁ _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j₂ _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l₂ _ => by ring
    simp_rw [hstep, ← Finset.sum_div]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j₂ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l₂ _ => ?_
    rw [← Finset.sum_mul, ← Finset.sum_mul]
    congr 2
    exact prodExp_quad_eq_prod w g j₁ l₁ j₂ l₂
  rw [hprod_eq]
  simpa only [hm2', hm4'] using dft_cov_from_moments hk r s m hm0' hm1' (by rwa [hm2'])

theorem iid_dftPeriodogram_var_fourierFreq {α : Type*} [Fintype α] {k : ℕ} (hk : 1 ≤ k)
    (w g : α → ℝ) (σsq μ4 : ℝ)
    (hm0 : ∑ a : α, w a = 1) (hm1 : ∑ a : α, w a * g a = 0)
    (hm2 : ∑ a : α, w a * (g a) ^ 2 = σsq) (hm4 : ∑ a : α, w a * (g a) ^ 4 = μ4)
    (hσ : 0 < σsq) (r : ℕ) :
    prodExp w (fun u : Fin k → α => (dftPeriodogram σsq (fourierFreq k r) (fun j => g (u j)) - 1) ^ 2) =
      (if 2 * r % k = 0 then (2 : ℝ) else 1) + (μ4 / σsq ^ 2 - 3) / (k : ℝ) := by
  simp_rw [sq]
  rw [iid_dftPeriodogram_cov_fourierFreq hk w g σsq μ4 hm0 hm1 hm2 hm4 hσ r r]
  have hdvd_self : (k : ℤ) ∣ ((r : ℤ) - (r : ℤ)) := by simp
  have hdvd_2r : (k : ℤ) ∣ ((r : ℤ) + (r : ℤ)) ↔ 2 * r % k = 0 := by
    rw [show (r : ℤ) + (r : ℤ) = ((2 * r : ℕ) : ℤ) by push_cast; ring, Int.natCast_dvd_natCast, Nat.dvd_iff_mod_eq_zero]
  simp only [hdvd_self, ↓reduceIte]
  by_cases h : 2 * r % k = 0
  · have h' := hdvd_2r.mpr h; simp only [h, h', ↓reduceIte]; ring
  · have h' : ¬ ((k : ℤ) ∣ ((r : ℤ) + (r : ℤ))) := fun hc => h (hdvd_2r.mp hc)
    simp only [h, h', ↓reduceIte]; ring

theorem iid_dftPeriodogram_cov_distinct {α : Type*} [Fintype α] {k : ℕ} (hk : 1 ≤ k)
    (w g : α → ℝ) (σsq μ4 : ℝ)
    (hm0 : ∑ a : α, w a = 1) (hm1 : ∑ a : α, w a * g a = 0)
    (hm2 : ∑ a : α, w a * (g a) ^ 2 = σsq) (hm4 : ∑ a : α, w a * (g a) ^ 4 = μ4)
    (hσ : 0 < σsq) {r s : ℕ} (hneq : r % k ≠ s % k) (hnconj : (r + s) % k ≠ 0) :
    prodExp w (fun u : Fin k → α =>
        (dftPeriodogram σsq (fourierFreq k r) (fun j => g (u j)) - 1) *
        (dftPeriodogram σsq (fourierFreq k s) (fun j => g (u j)) - 1)) =
      (μ4 / σsq ^ 2 - 3) / (k : ℝ) := by
  rw [iid_dftPeriodogram_cov_fourierFreq hk w g σsq μ4 hm0 hm1 hm2 hm4 hσ r s]
  have hnd1 : ¬ ((k : ℤ) ∣ ((r : ℤ) + (s : ℤ))) := by
    rw [show (r : ℤ) + (s : ℤ) = ((r + s : ℕ) : ℤ) by push_cast; ring, Int.natCast_dvd_natCast, Nat.dvd_iff_mod_eq_zero]
    exact hnconj
  have hnd2 : ¬ ((k : ℤ) ∣ ((r : ℤ) - (s : ℤ))) := by
    intro hd
    have hmod := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hd)
    have hnat : r % k = s % k := by exact_mod_cast hmod
    exact hneq hnat
  simp only [hnd1, hnd2, ↓reduceIte, zero_add]

theorem iid_dftPeriodogram_parseval_row_sum {α : Type*} [Fintype α] {k : ℕ} (hk : 1 ≤ k)
    (w g : α → ℝ) (σsq μ4 : ℝ)
    (hm0 : ∑ a : α, w a = 1) (hm1 : ∑ a : α, w a * g a = 0)
    (hm2 : ∑ a : α, w a * (g a) ^ 2 = σsq) (hm4 : ∑ a : α, w a * (g a) ^ 4 = μ4)
    (hσ : 0 < σsq) (r : ℕ) :
    ∑ s : Fin k, prodExp w (fun u : Fin k → α =>
        (dftPeriodogram σsq (fourierFreq k r) (fun j => g (u j)) - 1) *
        (dftPeriodogram σsq (fourierFreq k s.val) (fun j => g (u j)) - 1)) =
      2 + (μ4 / σsq ^ 2 - 3) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  simp_rw [iid_dftPeriodogram_cov_fourierFreq hk w g σsq μ4 hm0 hm1 hm2 hm4 hσ r]
  simp_rw [Finset.sum_add_distrib]
  have hsum_plus : ∑ s : Fin k, (if (k : ℤ) ∣ ((r : ℤ) + (s.val : ℤ)) then (1 : ℝ) else 0) = 1 := by
    let s₀ : Fin k := ⟨(k - r % k) % k, Nat.mod_lt _ (by omega)⟩
    rw [Finset.sum_eq_single s₀]
    · have hd : (k : ℤ) ∣ ((r : ℤ) + (s₀.val : ℤ)) := by
        rw [show (r : ℤ) + (s₀.val : ℤ) = ((r + s₀.val : ℕ) : ℤ) by push_cast; ring,
          Int.natCast_dvd_natCast, Nat.dvd_iff_mod_eq_zero]
        dsimp only [s₀]
        have hlt : r % k < k := Nat.mod_lt r (by omega)
        rw [Nat.add_mod, Nat.mod_mod, Nat.add_mod_mod, show r % k + (k - r % k) = k by omega, Nat.mod_self]
      simp only [hd, ↓reduceIte]
    · intro s _ hne
      have hnd : ¬ ((k : ℤ) ∣ ((r : ℤ) + (s.val : ℤ))) := by
        intro hd
        rw [show (r : ℤ) + (s.val : ℤ) = ((r + s.val : ℕ) : ℤ) by push_cast; ring,
          Int.natCast_dvd_natCast, Nat.dvd_iff_mod_eq_zero] at hd
        have hlt : r % k < k := Nat.mod_lt r (by omega)
        have hs_lt : s.val < k := s.isLt
        have hmod : (r % k + s.val) % k = 0 := by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; exact hd
        have hs_eq : s.val = (k - r % k) % k := by
          by_cases hr0 : r % k = 0
          · rw [hr0, Nat.sub_zero, Nat.mod_self]; rw [hr0, zero_add, Nat.mod_eq_of_lt hs_lt] at hmod; exact hmod
          · have hsum_pos : 0 < r % k + s.val := by omega
            have hsum_lt : r % k + s.val < 2 * k := by omega
            have hsum_eq : r % k + s.val = k := by
              obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hmod
              have hq1 : 1 ≤ q := by
                by_contra h0; push Not at h0
                have hq0 : q = 0 := Nat.lt_one_iff.mp h0
                rw [hq0, mul_zero] at hq; omega
              have hqle : q ≤ 1 := by
                by_contra h2; push Not at h2
                have hge : 2 * k ≤ k * q := by
                  have := Nat.mul_le_mul_left k h2; linarith only [this]
                omega
              have hq_eq : q = 1 := by omega
              rw [hq_eq, mul_one] at hq; exact hq
            rw [Nat.mod_eq_of_lt (by omega)]; omega
        exact hne (Fin.ext hs_eq)
      simp only [hnd, ↓reduceIte]
    · intro h; exact absurd (Finset.mem_univ s₀) h
  have hsum_minus : ∑ s : Fin k, (if (k : ℤ) ∣ ((r : ℤ) - (s.val : ℤ)) then (1 : ℝ) else 0) = 1 := by
    let s₀ : Fin k := ⟨r % k, Nat.mod_lt r (by omega)⟩
    rw [Finset.sum_eq_single s₀]
    · have hd : (k : ℤ) ∣ ((r : ℤ) - (s₀.val : ℤ)) := by
        dsimp only [s₀]
        refine Int.dvd_of_emod_eq_zero ?_
        rw [← Int.emod_eq_emod_iff_emod_sub_eq_zero]
        exact_mod_cast (Nat.mod_mod r k).symm
      simp only [hd, ↓reduceIte]
    · intro s _ hne
      have hnd : ¬ ((k : ℤ) ∣ ((r : ℤ) - (s.val : ℤ))) := by
        intro hd
        have hmod := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hd)
        have hnat : r % k = s.val % k := by exact_mod_cast hmod
        rw [Nat.mod_eq_of_lt s.isLt] at hnat
        exact hne (Fin.ext hnat.symm)
      simp only [hnd, ↓reduceIte]
    · intro h; exact absurd (Finset.mem_univ s₀) h
  have hsum_const : ∑ _s : Fin k, (μ4 / σsq ^ 2 - 3) / (k : ℝ) = μ4 / σsq ^ 2 - 3 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hkpos.ne']
  rw [hsum_plus, hsum_minus, hsum_const]; ring

/-- Bridge between `ssrwExp k` and `prodExp (fun _ : Bool => (1/2 : ℝ))`. -/
private theorem ssrwExp_eq_prodExp {k : ℕ} (F : (Fin k → Bool) → ℝ) :
    ssrwExp k F = prodExp (fun _ : Bool => (1 / 2 : ℝ)) F := by
  unfold ssrwExp prodExp
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, one_div, inv_pow, ← div_eq_inv_mul]

/-- **Theorem 3.2 (`ssrwExp_parityPeriodogram_eq_one`, `ssrwExp_parityPeriodogram_var`,
`ssrwExp_parityPeriodogram_cov`, `parityPeriodogram_parseval_sum_eq_k`) —
Exact Collatz Parity-Word DFT Periodogram White-Noise Law (`σ^2 = 1, μ_4 = 1, κ_4 = -2`)**:
1. Flat white-noise spectrum: `ssrwExp k (parityPeriodogram ω) = 1` for EVERY `ω ∈ ℝ`;
2. Exact variance split: `Var(I_k(ω_r)) = (if 2*r % k = 0 then 2 else 1) - 2 / k`;
3. Strictly negative cross-frequency covariance: `Cov(I_k(ω_r), I_k(ω_s)) = -2 / k < 0`;
4. Exact DETERMINISTIC Parseval identity: `∑_{s : Fin k} parityPeriodogram (fourierFreq k s.val) w = k`
   for EVERY word `w : Fin k → Bool` (forcing row-sum `= 0`!). -/
theorem ssrwExp_parityPeriodogram_eq_one {k : ℕ} (hk : 1 ≤ k) (ω : ℝ) :
    ssrwExp k (parityPeriodogram ω) = 1 := by
  rw [ssrwExp_eq_prodExp]
  exact iid_dftPeriodogram_mean hk (fun _ : Bool => (1 / 2 : ℝ)) paritySpin 1
    (by simp) (by simp [paritySpin]) (by simp [paritySpin]) (by norm_num) ω

theorem ssrwExp_parityPeriodogram_var {k : ℕ} (hk : 1 ≤ k) (r : ℕ) :
    ssrwExp k (fun w => (parityPeriodogram (fourierFreq k r) w - 1) ^ 2) =
      (if 2 * r % k = 0 then (2 : ℝ) else 1) - 2 / (k : ℝ) := by
  rw [ssrwExp_eq_prodExp]
  have h := iid_dftPeriodogram_var_fourierFreq hk (fun _ : Bool => (1 / 2 : ℝ)) paritySpin 1 1
    (by simp) (by simp [paritySpin]) (by simp [paritySpin]) (by simp [paritySpin]; norm_num) (by norm_num) r
  have hnum : ((1 : ℝ) / 1 ^ 2 - 3) / (k : ℝ) = -(2 / (k : ℝ)) := by ring
  unfold parityPeriodogram
  linarith only [h, hnum]

theorem ssrwExp_parityPeriodogram_cov {k : ℕ} (hk : 1 ≤ k) {r s : ℕ}
    (hneq : r % k ≠ s % k) (hnconj : (r + s) % k ≠ 0) :
    ssrwExp k (fun w =>
        (parityPeriodogram (fourierFreq k r) w - 1) *
        (parityPeriodogram (fourierFreq k s) w - 1)) = -(2 / (k : ℝ)) := by
  rw [ssrwExp_eq_prodExp]
  have h := iid_dftPeriodogram_cov_distinct hk (fun _ : Bool => (1 / 2 : ℝ)) paritySpin 1 1
    (by simp) (by simp [paritySpin]) (by simp [paritySpin]) (by simp [paritySpin]; norm_num) (by norm_num) hneq hnconj
  have hnum : ((1 : ℝ) / 1 ^ 2 - 3) / (k : ℝ) = -(2 / (k : ℝ)) := by ring
  unfold parityPeriodogram
  linarith only [h, hnum]

theorem ssrwExp_parityPeriodogram_parseval_row_sum_eq_zero {k : ℕ} (hk : 1 ≤ k) (r : ℕ) :
    ∑ s : Fin k, ssrwExp k (fun w =>
        (parityPeriodogram (fourierFreq k r) w - 1) *
        (parityPeriodogram (fourierFreq k s.val) w - 1)) = 0 := by
  simp_rw [ssrwExp_eq_prodExp]
  have h := iid_dftPeriodogram_parseval_row_sum hk (fun _ : Bool => (1 / 2 : ℝ)) paritySpin 1 1
    (by simp) (by simp [paritySpin]) (by simp [paritySpin]) (by simp [paritySpin]; norm_num) (by norm_num) r
  unfold parityPeriodogram
  linarith only [h]

theorem parityPeriodogram_parseval_sum_eq_k {k : ℕ} (hk : 1 ≤ k) (w : Fin k → Bool) :
    ∑ s : Fin k, parityPeriodogram (fourierFreq k s.val) w = (k : ℝ) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  simp_rw [parityPeriodogram, dftPeriodogram_eq_double_sum, mul_one]
  rw [← Finset.sum_div, Finset.sum_comm]
  have hinner : ∀ j : Fin k, ∑ s : Fin k, ∑ l : Fin k,
        paritySpin (w j) * paritySpin (w l) * Real.cos (fourierFreq k s.val * ((j.val : ℝ) - (l.val : ℝ))) = (k : ℝ) := fun j => by
    rw [Finset.sum_comm]
    have hdiag : ∀ l : Fin k, ∑ s : Fin k,
          paritySpin (w j) * paritySpin (w l) * Real.cos (fourierFreq k s.val * ((j.val : ℝ) - (l.val : ℝ))) =
        if j = l then (k : ℝ) else 0 := fun l => by
      rw [← Finset.mul_sum]
      have harg : ∀ s : Fin k, fourierFreq k s.val * ((j.val : ℝ) - (l.val : ℝ)) =
          2 * Real.pi * (((j.val : ℤ) - (l.val : ℤ) : ℤ) : ℝ) * (s.val : ℝ) / (k : ℝ) := fun s => by
        unfold fourierFreq; push_cast; ring
      simp_rw [harg]
      rw [sum_cos_int_fourierFreq hk ((j.val : ℤ) - (l.val : ℤ))]
      have hdvd_iff : (k : ℤ) ∣ ((j.val : ℤ) - (l.val : ℤ)) ↔ j = l := by
        constructor
        · intro hd
          have hmod := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hd)
          have hnat : j.val % k = l.val % k := by exact_mod_cast hmod
          rw [Nat.mod_eq_of_lt j.isLt, Nat.mod_eq_of_lt l.isLt] at hnat
          exact Fin.ext hnat
        · rintro rfl; simp
      by_cases hjl : j = l
      · subst hjl
        have hd : (k : ℤ) ∣ ((j.val : ℤ) - (j.val : ℤ)) := by simp
        simp only [hd, ↓reduceIte]
        have hsp2 : paritySpin (w j) * paritySpin (w j) = 1 := by unfold paritySpin; cases w j <;> norm_num
        rw [hsp2, one_mul]
      · have hnd : ¬ ((k : ℤ) ∣ ((j.val : ℤ) - (l.val : ℤ))) := fun hc => hjl (hdvd_iff.mp hc)
        simp only [hjl, hnd, ↓reduceIte, mul_zero]
    simp_rw [hdiag]
    rw [Finset.sum_eq_single j]
    · simp
    · intro l _ hne; simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ j) h
  simp_rw [hinner]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_cancel_right₀ _ hkpos.ne']

/-- Elementary calculus inequality `cosh t ≤ exp(t^2 / 2)` for ALL `t : ℝ`. -/
private theorem cosh_le_exp_sq_half_dft (t : ℝ) :
    (Real.exp t + Real.exp (-t)) / 2 ≤ Real.exp (t ^ 2 / 2) := by
  wlog ht : 0 ≤ t generalizing t
  · have h := this (-t) (by linarith)
    simpa [neg_sq, add_comm] using h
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
      · exact (continuous_iff_continuousAt.mpr fun x => (hdg x).continuousAt).continuousOn
      · intro x _; exact (hdg x).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        rw [(hdg x).deriv]
        have hx0 : 0 ≤ x := le_of_lt hx.1
        have he : Real.exp (-x) ≤ Real.exp x := Real.exp_le_exp.mpr (by linarith)
        nlinarith
    have hge := hmono ⟨le_rfl, hu⟩ ⟨hu, le_rfl⟩ hu
    have hg0 : g 0 = 0 := by simp [g]
    dsimp only [g] at hge hg0; linarith
  let h : ℝ → ℝ := fun x => Real.exp (-(x ^ 2 / 2)) * ((Real.exp x + Real.exp (-x)) / 2)
  have hdh : ∀ x : ℝ, HasDerivAt h
      (Real.exp (-(x ^ 2 / 2)) * ((Real.exp x - Real.exp (-x)) / 2 - x * ((Real.exp x + Real.exp (-x)) / 2))) x := by
    intro x
    have hexp_sq : HasDerivAt (fun y : ℝ => Real.exp (-(y ^ 2 / 2))) (-x * Real.exp (-(x ^ 2 / 2))) x := by
      have h1 : HasDerivAt (fun y : ℝ => -(y ^ 2 / 2)) (-x) x := by
        have hp : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
        have hd := (hp.div_const 2).neg
        have hrew : -(2 * x / 2) = -x := by ring
        rwa [hrew] at hd
      have h2 := h1.exp
      have hrew : Real.exp (-(x ^ 2 / 2)) * -x = -x * Real.exp (-(x ^ 2 / 2)) := by ring
      rwa [hrew] at h2
    have hexp_neg : HasDerivAt (fun y : ℝ => Real.exp (-y)) (-Real.exp (-x)) x := by
      simpa [mul_neg_one] using (hasDerivAt_neg x).exp
    have hc : HasDerivAt (fun y : ℝ => (Real.exp y + Real.exp (-y)) / 2) ((Real.exp x - Real.exp (-x)) / 2) x := by
      have h1 := ((Real.hasDerivAt_exp x).add hexp_neg).div_const 2
      have hrew : (Real.exp x + -Real.exp (-x)) / 2 = (Real.exp x - Real.exp (-x)) / 2 := by ring
      rwa [hrew] at h1
    have hmul := hexp_sq.mul hc
    have hrew : -x * Real.exp (-(x ^ 2 / 2)) * ((Real.exp x + Real.exp (-x)) / 2) +
        Real.exp (-(x ^ 2 / 2)) * ((Real.exp x - Real.exp (-x)) / 2) =
        Real.exp (-(x ^ 2 / 2)) * ((Real.exp x - Real.exp (-x)) / 2 - x * ((Real.exp x + Real.exp (-x)) / 2)) := by ring
    rwa [hrew] at hmul
  have hanti : AntitoneOn h (Set.Icc 0 t) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 t)
    · exact (continuous_iff_continuousAt.mpr fun x => (hdh x).continuousAt).continuousOn
    · intro x _; exact (hdh x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hdh x).deriv]
      have hgu := hg x (le_of_lt hx.1)
      exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt (Real.exp_pos _)) (by linarith)
  have hle := hanti ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  have hh0 : h 0 = 1 := by simp [h]
  rw [hh0] at hle
  have hmul := mul_le_mul_of_nonneg_left hle (le_of_lt (Real.exp_pos (t ^ 2 / 2)))
  dsimp only [h] at hmul
  rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul, mul_one] at hmul
  exact hmul

/-- Weighted Rademacher Hoeffding tail: for ANY `a : Fin k → ℝ` with `V = ∑ (a j)^2 > 0` and ANY `u ≥ 0`:
`ssrwProb k (fun w => u ≤ ∑ j, paritySpin (w j) * a j) ≤ exp(-u^2 / (2 V))`. -/
theorem ssrwProb_rademacher_linear_tail_le {k : ℕ} (a : Fin k → ℝ)
    (hV : 0 < ∑ j : Fin k, (a j) ^ 2) {u : ℝ} (hu : 0 ≤ u) :
    ssrwProb k (fun w => u ≤ ∑ j : Fin k, paritySpin (w j) * a j) ≤
      Real.exp (-(u ^ 2 / (2 * ∑ j : Fin k, (a j) ^ 2))) := by
  set V : ℝ := ∑ j : Fin k, (a j) ^ 2
  set θ : ℝ := u / V
  have hθ : 0 ≤ θ := by positivity
  have hmarkov : Real.exp (θ * u) * ssrwProb k (fun w => u ≤ ∑ j : Fin k, paritySpin (w j) * a j) ≤
      ssrwExp k (fun w => Real.exp (θ * ∑ j : Fin k, paritySpin (w j) * a j)) := by
    classical
    unfold ssrwProb ssrwExp
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [← Finset.sum_boole, Finset.mul_sum]
    refine Finset.sum_le_sum fun w _ => ?_
    split_ifs with h
    · rw [mul_one]; exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h hθ)
    · rw [mul_zero]; exact (Real.exp_pos _).le
  have hmgf : ssrwExp k (fun w => Real.exp (θ * ∑ j : Fin k, paritySpin (w j) * a j)) ≤
      Real.exp (θ ^ 2 * V / 2) := by
    rw [ssrwExp_eq_prodExp]
    have hexp_prod : ∀ w : Fin k → Bool,
        Real.exp (θ * ∑ j : Fin k, paritySpin (w j) * a j) =
          ∏ j : Fin k, Real.exp (θ * paritySpin (w j) * a j) := fun w => by
      rw [Finset.mul_sum, Real.exp_sum]
      refine Finset.prod_congr rfl fun j _ => by congr 1; ring
    simp_rw [hexp_prod]
    rw [prodExp_prod (f := fun j b => Real.exp (θ * paritySpin b * a j))]
    have h1d : ∀ j : Fin k,
        (∑ b : Bool, (1 / 2 : ℝ) * Real.exp (θ * paritySpin b * a j)) ≤
          Real.exp ((θ * a j) ^ 2 / 2) := fun j => by
      have hsum : (∑ b : Bool, (1 / 2 : ℝ) * Real.exp (θ * paritySpin b * a j)) =
          (Real.exp (θ * a j) + Real.exp (-(θ * a j))) / 2 := by
        simp only [Fintype.sum_bool, paritySpin]; norm_num; ring
      rw [hsum]
      exact cosh_le_exp_sq_half_dft (θ * a j)
    have hprod_mono : ∀ (s : Finset (Fin k)) (f g : Fin k → ℝ),
        (∀ j ∈ s, 0 ≤ f j) → (∀ j ∈ s, f j ≤ g j) → ∏ j ∈ s, f j ≤ ∏ j ∈ s, g j := by
      intro s f g hf0 hfg
      induction s using Finset.induction_on with
      | empty => simp
      | @insert x s hx ih =>
        rw [Finset.prod_insert hx, Finset.prod_insert hx]
        refine mul_le_mul (hfg x (Finset.mem_insert_self x s))
          (ih (fun j hj => hf0 j (Finset.mem_insert_of_mem hj)) (fun j hj => hfg j (Finset.mem_insert_of_mem hj)))
          (Finset.prod_nonneg fun j hj => hf0 j (Finset.mem_insert_of_mem hj))
          (le_trans (hf0 x (Finset.mem_insert_self x s)) (hfg x (Finset.mem_insert_self x s)))
    calc ∏ j : Fin k, (∑ b : Bool, (1 / 2 : ℝ) * Real.exp (θ * paritySpin b * a j))
        ≤ ∏ j : Fin k, Real.exp ((θ * a j) ^ 2 / 2) :=
          hprod_mono Finset.univ _ _ (fun j _ => Finset.sum_nonneg fun _ _ => by positivity) (fun j _ => h1d j)
      _ = Real.exp (∑ j : Fin k, (θ * a j) ^ 2 / 2) := (Real.exp_sum _ _).symm
      _ = Real.exp (θ ^ 2 * V / 2) := by
          congr 1; dsimp only [V]
          rw [← Finset.sum_div, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun j _ => by ring
  have hle : Real.exp (θ * u) * ssrwProb k (fun w => u ≤ ∑ j : Fin k, paritySpin (w j) * a j) ≤
      Real.exp (θ ^ 2 * V / 2) := le_trans hmarkov hmgf
  have hmul := mul_le_mul_of_nonneg_left hle (Real.exp_pos (-(θ * u))).le
  rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul, ← Real.exp_add] at hmul
  refine le_trans hmul (le_of_eq ?_)
  congr 1; dsimp only [θ]; field_simp [hV.ne']; ring

/-- **Theorem 3.3 (`ssrwProb_parityPeriodogram_tail_le`) — Sub-Exponential Periodogram Tail**:
for EVERY `k ≥ 1`, EVERY bulk Fourier frequency (`2 * r % k ≠ 0`), and EVERY `t ≥ 0`:
`ssrwProb k (fun w => t ≤ parityPeriodogram (fourierFreq k r) w) ≤ 4 * Real.exp (-t / 2)`! -/
theorem ssrwProb_parityPeriodogram_tail_le {k r : ℕ} (hk : 1 ≤ k) (hbulk : 2 * r % k ≠ 0)
    {t : ℝ} (ht : 0 ≤ t) :
    ssrwProb k (fun w => t ≤ parityPeriodogram (fourierFreq k r) w) ≤ 4 * Real.exp (-t / 2) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  let c : Fin k → ℝ := fun j => Real.cos (fourierFreq k r * (j.val : ℝ))
  let s : Fin k → ℝ := fun j => Real.sin (fourierFreq k r * (j.val : ℝ))
  have hVc : ∑ j : Fin k, (c j) ^ 2 = (k : ℝ) / 2 := by
    have h := sum_cos_sq_fourierFreq hk r; simp only [hbulk, ↓reduceIte] at h; exact h
  have hVs : ∑ j : Fin k, (s j) ^ 2 = (k : ℝ) / 2 := by
    have h := sum_sin_sq_fourierFreq hk r; simp only [hbulk, ↓reduceIte] at h; exact h
  have hVc_neg : ∑ j : Fin k, (-c j) ^ 2 = (k : ℝ) / 2 := by simp_rw [neg_sq]; exact hVc
  have hVs_neg : ∑ j : Fin k, (-s j) ^ 2 = (k : ℝ) / 2 := by simp_rw [neg_sq]; exact hVs
  set u : ℝ := Real.sqrt ((k : ℝ) * t / 2)
  have hu : 0 ≤ u := Real.sqrt_nonneg _
  have hu_sq : u ^ 2 = (k : ℝ) * t / 2 := Real.sq_sqrt (by positivity)
  have hsub : ∀ w : Fin k → Bool,
      t ≤ parityPeriodogram (fourierFreq k r) w →
        (u ≤ ∑ j : Fin k, paritySpin (w j) * c j) ∨
        (u ≤ ∑ j : Fin k, paritySpin (w j) * (-c j)) ∨
        (u ≤ ∑ j : Fin k, paritySpin (w j) * s j) ∨
        (u ≤ ∑ j : Fin k, paritySpin (w j) * (-s j)) := by
    intro w hge
    unfold parityPeriodogram dftPeriodogram at hge
    rw [mul_one, le_div_iff₀ hkpos] at hge
    set C : ℝ := ∑ j : Fin k, paritySpin (w j) * c j
    set S : ℝ := ∑ j : Fin k, paritySpin (w j) * s j
    have hCneg : ∑ j : Fin k, paritySpin (w j) * (-c j) = -C := by
      dsimp only [C]; rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ => by ring
    have hSneg : ∑ j : Fin k, paritySpin (w j) * (-s j) = -S := by
      dsimp only [S]; rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ => by ring
    rw [hCneg, hSneg]
    by_contra hnot; push Not at hnot
    obtain ⟨h1, h2, h3, h4⟩ := hnot
    have hC2 : C ^ 2 < u ^ 2 := by nlinarith only [h1, h2]
    have hS2 : S ^ 2 < u ^ 2 := by nlinarith only [h3, h4]
    linarith only [hge, hC2, hS2, hu_sq]
  have hunion : ssrwProb k (fun w => t ≤ parityPeriodogram (fourierFreq k r) w) ≤
      ssrwProb k (fun w => u ≤ ∑ j : Fin k, paritySpin (w j) * c j) +
      ssrwProb k (fun w => u ≤ ∑ j : Fin k, paritySpin (w j) * (-c j)) +
      ssrwProb k (fun w => u ≤ ∑ j : Fin k, paritySpin (w j) * s j) +
      ssrwProb k (fun w => u ≤ ∑ j : Fin k, paritySpin (w j) * (-s j)) := by
    classical
    unfold ssrwProb
    simp only [← add_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    suffices hcard : ((Finset.univ : Finset (Fin k → Bool)).filter (fun w => t ≤ parityPeriodogram (fourierFreq k r) w)).card ≤
        ((Finset.univ : Finset (Fin k → Bool)).filter (fun w => u ≤ ∑ j : Fin k, paritySpin (w j) * c j)).card +
        ((Finset.univ : Finset (Fin k → Bool)).filter (fun w => u ≤ ∑ j : Fin k, paritySpin (w j) * (-c j))).card +
        ((Finset.univ : Finset (Fin k → Bool)).filter (fun w => u ≤ ∑ j : Fin k, paritySpin (w j) * s j)).card +
        ((Finset.univ : Finset (Fin k → Bool)).filter (fun w => u ≤ ∑ j : Fin k, paritySpin (w j) * (-s j))).card by
      exact_mod_cast hcard
    refine le_trans (Finset.card_le_card (t :=
        ((Finset.univ.filter (fun w => u ≤ ∑ j : Fin k, paritySpin (w j) * c j) ∪
          Finset.univ.filter (fun w => u ≤ ∑ j : Fin k, paritySpin (w j) * (-c j))) ∪
          Finset.univ.filter (fun w => u ≤ ∑ j : Fin k, paritySpin (w j) * s j)) ∪
          Finset.univ.filter (fun w => u ≤ ∑ j : Fin k, paritySpin (w j) * (-s j))) ?_) ?_
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hw ⊢
      rcases hsub w hw with h | h | h | h
      · exact Or.inl (Or.inl (Or.inl h))
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    · exact le_trans (Finset.card_union_le _ _)
        (Nat.add_le_add_right (le_trans (Finset.card_union_le _ _)
          (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _)
  have h1 := ssrwProb_rademacher_linear_tail_le c (by rw [hVc]; positivity) hu
  have h2 := ssrwProb_rademacher_linear_tail_le (fun j => -c j) (by rw [hVc_neg]; positivity) hu
  have h3 := ssrwProb_rademacher_linear_tail_le s (by rw [hVs]; positivity) hu
  have h4 := ssrwProb_rademacher_linear_tail_le (fun j => -s j) (by rw [hVs_neg]; positivity) hu
  have hexp_eq : -(u ^ 2 / (2 * ((k : ℝ) / 2))) = -t / 2 := by
    rw [hu_sq]; field_simp [hkpos.ne']
  rw [hVc, hexp_eq] at h1
  rw [hVc_neg, hexp_eq] at h2
  rw [hVs, hexp_eq] at h3
  rw [hVs_neg, hexp_eq] at h4
  linarith only [hunion, h1, h2, h3, h4]

/-- Exact finite-truncation `p`-th moment of centered `Geom(1/2) - 2` on `1 ≤ v ≤ M`. -/
noncomputable def syrGeomMoment (M p : ℕ) : ℝ :=
  ∑ v : Fin M, (1 / 2 : ℝ) ^ (v.val + 1) * (((v.val + 1 : ℕ) : ℝ) - 2) ^ p

/-- Exact limiting `p`-th moment of centered `Geom(1/2) - 2` (`p = 0..4`: `1, 0, 2, 6, 38`). -/
def syrGeomMomentLim : ℕ → ℝ
  | 0 => 1
  | 1 => 0
  | 2 => 2
  | 3 => 6
  | 4 => 38
  | _ => 0

/-- **Theorem 3.4 (`syrGeomMoment_closed_forms`, `tendsto_syrGeomMoment`) —
Exact Finite-Truncation Closed Forms & `M → ∞` Limits for `Geom(1/2) - 2` (`p = 0, 1, 2, 3, 4`)**:
for EVERY `M : ℕ`:
- `p = 0`: `1 - (1/2)^M`,
- `p = 1`: `-M * (1/2)^M`,
- `p = 2`: `2 - (M^2 + 2) * (1/2)^M`,
- `p = 3`: `6 - (M^3 + 6 M + 6) * (1/2)^M`,
- `p = 4`: `38 - (M^4 + 12 M^2 + 24 M + 38) * (1/2)^M`,
converging as `M → ∞` to `(1, 0, 2, 6, 38)` (so `σ^2 = 2`, `μ_4 = 38`, `κ_4 = +13/2`!) via finite sums only! -/
theorem syrGeomMoment_closed_forms (M : ℕ) :
    syrGeomMoment M 0 = 1 - (1 / 2 : ℝ) ^ M ∧
    syrGeomMoment M 1 = -((M : ℝ) * (1 / 2 : ℝ) ^ M) ∧
    syrGeomMoment M 2 = 2 - ((M : ℝ) ^ 2 + 2) * (1 / 2 : ℝ) ^ M ∧
    syrGeomMoment M 3 = 6 - ((M : ℝ) ^ 3 + 6 * (M : ℝ) + 6) * (1 / 2 : ℝ) ^ M ∧
    syrGeomMoment M 4 = 38 - ((M : ℝ) ^ 4 + 12 * (M : ℝ) ^ 2 + 24 * (M : ℝ) + 38) * (1 / 2 : ℝ) ^ M := by
  have hrange : ∀ n p : ℕ, syrGeomMoment n p =
      ∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ (k + 1) * ((k : ℝ) - 1) ^ p := fun n p => by
    unfold syrGeomMoment
    rw [Fin.sum_univ_eq_sum_range (fun k => (1 / 2 : ℝ) ^ (k + 1) * (((k + 1 : ℕ) : ℝ) - 2) ^ p) n]
    refine Finset.sum_congr rfl fun k _ => by push_cast; ring
  simp_rw [hrange]
  have hgen : ∀ n : ℕ,
      (∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ (k + 1) * ((k : ℝ) - 1) ^ 0 = 1 - (1 / 2 : ℝ) ^ n) ∧
      (∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ (k + 1) * ((k : ℝ) - 1) ^ 1 = -((n : ℝ) * (1 / 2 : ℝ) ^ n)) ∧
      (∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ (k + 1) * ((k : ℝ) - 1) ^ 2 = 2 - ((n : ℝ) ^ 2 + 2) * (1 / 2 : ℝ) ^ n) ∧
      (∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ (k + 1) * ((k : ℝ) - 1) ^ 3 = 6 - ((n : ℝ) ^ 3 + 6 * (n : ℝ) + 6) * (1 / 2 : ℝ) ^ n) ∧
      (∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ (k + 1) * ((k : ℝ) - 1) ^ 4 =
        38 - ((n : ℝ) ^ 4 + 12 * (n : ℝ) ^ 2 + 24 * (n : ℝ) + 38) * (1 / 2 : ℝ) ^ n) := by
    intro n; induction n with
    | zero => norm_num
    | succ n ih =>
      obtain ⟨h0, h1, h2, h3, h4⟩ := ih
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [Finset.sum_range_succ, h0, pow_succ]; ring
      · rw [Finset.sum_range_succ, h1, pow_succ, Nat.cast_succ]; ring
      · rw [Finset.sum_range_succ, h2, pow_succ, Nat.cast_succ]; ring
      · rw [Finset.sum_range_succ, h3, pow_succ, Nat.cast_succ]; ring
      · rw [Finset.sum_range_succ, h4, pow_succ, Nat.cast_succ]; ring
  exact hgen M

/-- Elementary polynomial-times-exponential decay `(M : ℝ)^d * (1/2)^M → 0` for `d ≤ 4`. -/
private theorem tendsto_pow_mul_half_pow_zero {d : ℕ} (hd : d ≤ 4) :
    Filter.Tendsto (fun M : ℕ => (M : ℝ) ^ d * (1 / 2 : ℝ) ^ M) Filter.atTop (nhds 0) := by
  have h24 : ∀ M : ℕ, 24 ≤ M → M ^ 5 ≤ 2 ^ M := by
    intro M hM
    induction M with
    | zero => omega
    | succ M ih =>
      by_cases h24' : 24 ≤ M
      · have h1 := ih h24'
        have hstep : (M + 1) ^ 5 ≤ 2 * M ^ 5 := by
          have hM7 : 7 ≤ M := by omega
          have h45 : 7 * M ^ 4 ≤ M ^ 5 := by
            have := Nat.mul_le_mul_right (M ^ 4) hM7
            rwa [show M * M ^ 4 = M ^ 5 by ring] at this
          have h34 : 7 * M ^ 3 ≤ M ^ 4 := by
            have := Nat.mul_le_mul_right (M ^ 3) hM7
            rwa [show M * M ^ 3 = M ^ 4 by ring] at this
          have h23 : 7 * M ^ 2 ≤ M ^ 3 := by
            have := Nat.mul_le_mul_right (M ^ 2) hM7
            rwa [show M * M ^ 2 = M ^ 3 by ring] at this
          have h12 : 7 * M ≤ M ^ 2 := by
            have := Nat.mul_le_mul_right M hM7
            rwa [show M * M = M ^ 2 by ring] at this
          have hexp : (M + 1) ^ 5 = M ^ 5 + 5 * M ^ 4 + 10 * M ^ 3 + 10 * M ^ 2 + 5 * M + 1 := by ring
          omega
        rw [pow_succ 2 M]; omega
      · have hEq : M + 1 = 24 := by omega
        rw [hEq]; norm_num
  rw [Metric.tendsto_atTop]
  intro ε hε
  refine ⟨max 24 (⌈1 / ε⌉₊ + 1), fun M hM => ?_⟩
  have hM24 : 24 ≤ M := le_trans (le_max_left _ _) hM
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnn : 0 ≤ (M : ℝ) ^ d * (1 / 2 : ℝ) ^ M := by positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  have hpow5 : (M : ℝ) ^ 5 ≤ (2 : ℝ) ^ M := by exact_mod_cast h24 M hM24
  have hMd : (M : ℝ) ^ d ≤ (M : ℝ) ^ 4 := by
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show 1 ≤ M by omega)
    exact pow_le_pow_right₀ hM1 hd
  have hbound : (M : ℝ) ^ d * (1 / 2 : ℝ) ^ M ≤ 1 / (M : ℝ) := by
    rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) hMpos]
    have h1 : (M : ℝ) ^ d * (M : ℝ) ≤ (M : ℝ) ^ 4 * (M : ℝ) := mul_le_mul_of_nonneg_right hMd hMpos.le
    linarith only [h1, hpow5, show (M : ℝ) ^ 4 * (M : ℝ) = (M : ℝ) ^ 5 by ring]
  have hlt : 1 / (M : ℝ) < ε := by
    rw [div_lt_iff₀ hMpos]
    have ha := Nat.le_ceil (1 / ε)
    have hM_ge : ⌈1 / ε⌉₊ + 1 ≤ M := le_trans (le_max_right _ _) hM
    have hb : (⌈1 / ε⌉₊ : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast hM_ge
    have hlt1 : 1 / ε < (M : ℝ) := by linarith only [ha, hb]
    have := (div_lt_iff₀ hε).mp hlt1; linarith only [this]
  linarith only [hbound, hlt]

theorem tendsto_syrGeomMoment {p : ℕ} (hp : p ≤ 4) :
    Filter.Tendsto (fun M : ℕ => syrGeomMoment M p) Filter.atTop (nhds (syrGeomMomentLim p)) := by
  have h0 := tendsto_pow_mul_half_pow_zero (d := 0) (by omega)
  have h1 := tendsto_pow_mul_half_pow_zero (d := 1) (by omega)
  have h2 := tendsto_pow_mul_half_pow_zero (d := 2) (by omega)
  have h3 := tendsto_pow_mul_half_pow_zero (d := 3) (by omega)
  have h4 := tendsto_pow_mul_half_pow_zero (d := 4) (by omega)
  simp only [pow_zero, one_mul] at h0
  simp only [pow_one] at h1
  interval_cases p
  · simp only [syrGeomMomentLim]
    have hfun : (fun M : ℕ => syrGeomMoment M 0) = fun M : ℕ => 1 - (1 / 2 : ℝ) ^ M :=
      funext fun M => (syrGeomMoment_closed_forms M).1
    rw [hfun]; simpa using tendsto_const_nhds.sub h0
  · simp only [syrGeomMomentLim]
    have hfun : (fun M : ℕ => syrGeomMoment M 1) = fun M : ℕ => -((M : ℝ) * (1 / 2 : ℝ) ^ M) :=
      funext fun M => (syrGeomMoment_closed_forms M).2.1
    rw [hfun]; simpa using h1.neg
  · simp only [syrGeomMomentLim]
    have hfun : (fun M : ℕ => syrGeomMoment M 2) = fun M : ℕ => 2 - ((M : ℝ) ^ 2 * (1 / 2 : ℝ) ^ M + 2 * (1 / 2 : ℝ) ^ M) :=
      funext fun M => by rw [(syrGeomMoment_closed_forms M).2.2.1]; ring
    rw [hfun]; simpa using tendsto_const_nhds.sub (h2.add (tendsto_const_nhds.mul h0))
  · simp only [syrGeomMomentLim]
    have hfun : (fun M : ℕ => syrGeomMoment M 3) = fun M : ℕ =>
        6 - ((M : ℝ) ^ 3 * (1 / 2 : ℝ) ^ M + 6 * ((M : ℝ) * (1 / 2 : ℝ) ^ M) + 6 * (1 / 2 : ℝ) ^ M) :=
      funext fun M => by rw [(syrGeomMoment_closed_forms M).2.2.2.1]; ring
    rw [hfun]; simpa using tendsto_const_nhds.sub ((h3.add (tendsto_const_nhds.mul h1)).add (tendsto_const_nhds.mul h0))
  · simp only [syrGeomMomentLim]
    have hfun : (fun M : ℕ => syrGeomMoment M 4) = fun M : ℕ =>
        38 - ((M : ℝ) ^ 4 * (1 / 2 : ℝ) ^ M + 12 * ((M : ℝ) ^ 2 * (1 / 2 : ℝ) ^ M) +
              24 * ((M : ℝ) * (1 / 2 : ℝ) ^ M) + 38 * (1 / 2 : ℝ) ^ M) :=
      funext fun M => by rw [(syrGeomMoment_closed_forms M).2.2.2.2]; ring
    rw [hfun]
    simpa using tendsto_const_nhds.sub
      (((h4.add (tendsto_const_nhds.mul h2)).add (tendsto_const_nhds.mul h1)).add (tendsto_const_nhds.mul h0))

/-- Elementary finite-sum and finite-product limit preservation on `ℝ`. -/
private theorem tendsto_finset_sum_dft {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ) (a : ι → ℝ)
    (h : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds (a i))) :
    Filter.Tendsto (fun n => ∑ i ∈ s, f i n) Filter.atTop (nhds (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    have h1 := h x (Finset.mem_insert_self x s)
    have h2 := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    simpa only [Finset.sum_insert hx] using h1.add h2

private theorem tendsto_finset_prod_dft {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ) (a : ι → ℝ)
    (h : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds (a i))) :
    Filter.Tendsto (fun n => ∏ i ∈ s, f i n) Filter.atTop (nhds (∏ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    have h1 := h x (Finset.mem_insert_self x s)
    have h2 := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    simpa only [Finset.prod_insert hx] using h1.mul h2

/-- Bridge between `geomBoxExp k M` of `syrValPeriodogram` and `prodExp` on `Fin M`. -/
private theorem syrValPeriodogram_ofFn {k M : ℕ} (ω : ℝ) (u : Fin k → Fin M) :
    syrValPeriodogram k ω (List.ofFn (fun i : Fin k => (u i).val + 1)) =
      dftPeriodogram 2 ω (fun j : Fin k => (((u j).val + 1 : ℕ) : ℝ) - 2) := by
  unfold syrValPeriodogram
  congr 1; funext j
  have hget : (List.ofFn (fun i : Fin k => (u i).val + 1)).getD j.val 0 = (u j).val + 1 := by
    simp [List.getD_eq_getElem?_getD, j.isLt]
  rw [hget]

/-- **Theorem 3.5 (`tendsto_geomBoxExp_syrValPeriodogram_mean`, `tendsto_geomBoxExp_syrValPeriodogram_cov`,
`tendsto_geomBoxExp_syrValPeriodogram_var`, `collatz_vs_syracuse_dft_sign_reversal`) —
Exact Syracuse `v_2`-Stream DFT Periodogram White-Noise Law (`κ_4 = +13/2`) & Strict Sign Reversal**:
as `M → ∞` on the exact product box `geomBoxExp k M`:
1. Flat white-noise spectrum: `𝔼_M[I_k(ω)] → 1` for EVERY `ω ∈ ℝ`;
2. Exact Fourier-frequency covariance: `𝔼_M[(I_k(ω_r) - 1)(I_k(ω_s) - 1)] → 1_{k∣(r+s)} + 1_{k∣(r-s)} + 13 / (2k)`;
3. Exact `2×` variance split: `𝔼_M[(I_k(ω_r) - 1)^2] → (if 2*r % k = 0 then 2 else 1) + 13 / (2k)`;
4. Strictly POSITIVE cross-frequency covariance: `→ +13 / (2k) > 0` (OPPOSITE sign to Collatz parity `-2/k < 0`!);
5. Parseval row-sum `→ +17 / 2 > 0` (OPPOSITE to Collatz parity `0`!)! -/
theorem tendsto_geomBoxExp_syrValPeriodogram_mean {k : ℕ} (hk : 1 ≤ k) (ω : ℝ) :
    Filter.Tendsto (fun M : ℕ => geomBoxExp k M (syrValPeriodogram k ω)) Filter.atTop (nhds 1) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hrew : ∀ M : ℕ, geomBoxExp k M (syrValPeriodogram k ω) =
      (∑ j : Fin k, ∑ l : Fin k,
        (∏ i : Fin k, syrGeomMoment M (pairMult j l i)) * Real.cos (ω * ((j.val : ℝ) - (l.val : ℝ)))) /
        ((k : ℝ) * 2) := fun M => by
    unfold geomBoxExp geomBoxWeight
    simp_rw [syrValPeriodogram_ofFn, dftPeriodogram_eq_double_sum]
    rw [Finset.sum_div]
    have h1 : ∀ u : Fin k → Fin M,
        (∏ i : Fin k, (1 / 2 : ℝ) ^ ((u i).val + 1)) *
          ((∑ j : Fin k, ∑ l : Fin k, ((((u j).val + 1 : ℕ) : ℝ) - 2) * ((((u l).val + 1 : ℕ) : ℝ) - 2) *
            Real.cos (ω * ((j.val : ℝ) - (l.val : ℝ)))) / ((k : ℝ) * 2)) =
        (∑ j : Fin k, ∑ l : Fin k,
          ((∏ i : Fin k, (1 / 2 : ℝ) ^ ((u i).val + 1)) *
            (((((u j).val + 1 : ℕ) : ℝ) - 2) * ((((u l).val + 1 : ℕ) : ℝ) - 2))) *
            Real.cos (ω * ((j.val : ℝ) - (l.val : ℝ)))) / ((k : ℝ) * 2) := fun u => by
      rw [← mul_div_assoc]; congr 1
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => by ring
    simp_rw [h1, ← Finset.sum_div]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Finset.sum_mul]
    congr 1
    exact prodExp_pair_eq_prod (fun v : Fin M => (1 / 2 : ℝ) ^ (v.val + 1))
      (fun v : Fin M => ((v.val + 1 : ℕ) : ℝ) - 2) j l
  simp_rw [hrew]
  have hlim : Filter.Tendsto (fun M : ℕ =>
      (∑ j : Fin k, ∑ l : Fin k,
        (∏ i : Fin k, syrGeomMoment M (pairMult j l i)) * Real.cos (ω * ((j.val : ℝ) - (l.val : ℝ)))) /
        ((k : ℝ) * 2)) Filter.atTop
      (nhds ((∑ j : Fin k, ∑ l : Fin k,
        (∏ i : Fin k, syrGeomMomentLim (pairMult j l i)) * Real.cos (ω * ((j.val : ℝ) - (l.val : ℝ)))) /
        ((k : ℝ) * 2))) := by
    refine (tendsto_finset_sum_dft _ _ _ fun j _ => tendsto_finset_sum_dft _ _ _ fun l _ => ?_).div_const _
    refine (tendsto_finset_prod_dft _ _ _ fun i _ => ?_).mul_const _
    exact tendsto_syrGeomMoment (by unfold pairMult; split_ifs <;> omega)
  have hval : (∑ j : Fin k, ∑ l : Fin k,
      (∏ i : Fin k, syrGeomMomentLim (pairMult j l i)) * Real.cos (ω * ((j.val : ℝ) - (l.val : ℝ)))) /
      ((k : ℝ) * 2) = 1 := by
    have hp : ∀ j l : Fin k, ∏ i : Fin k, syrGeomMomentLim (pairMult j l i) = if j = l then 2 else 0 :=
      fun j l => prod_pairMult_zero_mean syrGeomMomentLim rfl rfl j l
    simp_rw [hp]
    have hdiag : ∑ j : Fin k, ∑ l : Fin k, (if j = l then (2 : ℝ) else 0) * Real.cos (ω * ((j.val : ℝ) - (l.val : ℝ))) =
        (k : ℝ) * 2 := by
      have hinner : ∀ j : Fin k, ∑ l : Fin k, (if j = l then (2 : ℝ) else 0) * Real.cos (ω * ((j.val : ℝ) - (l.val : ℝ))) = 2 := fun j => by
        rw [Finset.sum_eq_single j]
        · simp
        · intro l _ hne; simp [Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ j) h
      rw [Finset.sum_congr rfl fun j _ => hinner j]; simp
    rw [hdiag, div_self (by positivity)]
  rwa [hval] at hlim

theorem tendsto_geomBoxExp_syrValPeriodogram_cov_fourierFreq {k : ℕ} (hk : 1 ≤ k) (r s : ℕ) :
    Filter.Tendsto (fun M : ℕ =>
      geomBoxExp k M (fun u =>
        (syrValPeriodogram k (fourierFreq k r) u - 1) *
        (syrValPeriodogram k (fourierFreq k s) u - 1))) Filter.atTop
      (nhds ((if (k : ℤ) ∣ ((r : ℤ) + (s : ℤ)) then (1 : ℝ) else 0) +
             (if (k : ℤ) ∣ ((r : ℤ) - (s : ℤ)) then (1 : ℝ) else 0) +
             13 / (2 * (k : ℝ)))) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hexp_split : ∀ M : ℕ,
      geomBoxExp k M (fun u =>
        (syrValPeriodogram k (fourierFreq k r) u - 1) *
        (syrValPeriodogram k (fourierFreq k s) u - 1)) =
      geomBoxExp k M (fun u => syrValPeriodogram k (fourierFreq k r) u * syrValPeriodogram k (fourierFreq k s) u) -
      geomBoxExp k M (syrValPeriodogram k (fourierFreq k r)) -
      geomBoxExp k M (syrValPeriodogram k (fourierFreq k s)) +
      (1 - (1 / 2 : ℝ) ^ M) ^ k := fun M => by
    have huniv : geomBoxExp k M (fun _ => 1) = (1 - (1 / 2 : ℝ) ^ M) ^ k := by
      have h := geomBoxProb_univ k M
      unfold geomBoxProb at h; simp only [↓reduceIte] at h
      unfold geomBoxExp; simp only [mul_one]; exact h
    rw [← huniv]
    unfold geomBoxExp
    simp_rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => by ring
  have hprod_rew : ∀ M : ℕ,
      geomBoxExp k M (fun u => syrValPeriodogram k (fourierFreq k r) u * syrValPeriodogram k (fourierFreq k s) u) =
      (∑ j₁ : Fin k, ∑ l₁ : Fin k, ∑ j₂ : Fin k, ∑ l₂ : Fin k,
          (∏ i : Fin k, syrGeomMoment M (quadMult j₁ l₁ j₂ l₂ i)) *
          Real.cos (fourierFreq k r * ((j₁.val : ℝ) - (l₁.val : ℝ))) *
          Real.cos (fourierFreq k s * ((j₂.val : ℝ) - (l₂.val : ℝ)))) /
        (((k : ℝ) * 2) ^ 2) := fun M => by
    unfold geomBoxExp geomBoxWeight
    simp_rw [syrValPeriodogram_ofFn, dftPeriodogram_eq_double_sum]
    have hstep : ∀ u : Fin k → Fin M,
        (∏ i : Fin k, (1 / 2 : ℝ) ^ ((u i).val + 1)) *
          (((∑ j₁ : Fin k, ∑ l₁ : Fin k, ((((u j₁).val + 1 : ℕ) : ℝ) - 2) * ((((u l₁).val + 1 : ℕ) : ℝ) - 2) *
              Real.cos (fourierFreq k r * ((j₁.val : ℝ) - (l₁.val : ℝ)))) / ((k : ℝ) * 2)) *
           ((∑ j₂ : Fin k, ∑ l₂ : Fin k, ((((u j₂).val + 1 : ℕ) : ℝ) - 2) * ((((u l₂).val + 1 : ℕ) : ℝ) - 2) *
              Real.cos (fourierFreq k s * ((j₂.val : ℝ) - (l₂.val : ℝ)))) / ((k : ℝ) * 2))) =
        (∑ j₁ : Fin k, ∑ l₁ : Fin k, ∑ j₂ : Fin k, ∑ l₂ : Fin k,
          ((∏ i : Fin k, (1 / 2 : ℝ) ^ ((u i).val + 1)) *
            (((((u j₁).val + 1 : ℕ) : ℝ) - 2) * ((((u l₁).val + 1 : ℕ) : ℝ) - 2) *
             ((((u j₂).val + 1 : ℕ) : ℝ) - 2) * ((((u l₂).val + 1 : ℕ) : ℝ) - 2))) *
          Real.cos (fourierFreq k r * ((j₁.val : ℝ) - (l₁.val : ℝ))) *
          Real.cos (fourierFreq k s * ((j₂.val : ℝ) - (l₂.val : ℝ)))) / (((k : ℝ) * 2) ^ 2) := fun u => by
      rw [div_mul_div_comm, ← sq, ← mul_div_assoc]; congr 1
      rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun j₁ _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun l₁ _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun j₂ _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun l₂ _ => by ring
    simp_rw [hstep, ← Finset.sum_div]
    congr 1
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j₁ _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l₁ _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j₂ _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l₂ _ => ?_
    rw [← Finset.sum_mul, ← Finset.sum_mul]; congr 2
    exact prodExp_quad_eq_prod (fun v : Fin M => (1 / 2 : ℝ) ^ (v.val + 1))
      (fun v : Fin M => ((v.val + 1 : ℕ) : ℝ) - 2) j₁ l₁ j₂ l₂
  have hprod_lim : Filter.Tendsto (fun M : ℕ =>
      geomBoxExp k M (fun u => syrValPeriodogram k (fourierFreq k r) u * syrValPeriodogram k (fourierFreq k s) u))
      Filter.atTop
      (nhds ((∑ j₁ : Fin k, ∑ l₁ : Fin k, ∑ j₂ : Fin k, ∑ l₂ : Fin k,
          (∏ i : Fin k, syrGeomMomentLim (quadMult j₁ l₁ j₂ l₂ i)) *
          Real.cos (fourierFreq k r * ((j₁.val : ℝ) - (l₁.val : ℝ))) *
          Real.cos (fourierFreq k s * ((j₂.val : ℝ) - (l₂.val : ℝ)))) /
        (((k : ℝ) * 2) ^ 2))) := by
    simp_rw [hprod_rew]
    refine (tendsto_finset_sum_dft _ _ _ fun j₁ _ => tendsto_finset_sum_dft _ _ _ fun l₁ _ =>
      tendsto_finset_sum_dft _ _ _ fun j₂ _ => tendsto_finset_sum_dft _ _ _ fun l₂ _ => ?_).div_const _
    refine ((tendsto_finset_prod_dft _ _ _ fun i _ => ?_).mul_const _).mul_const _
    exact tendsto_syrGeomMoment (by unfold quadMult; split_ifs <;> omega)
  have hpow_lim : Filter.Tendsto (fun M : ℕ => (1 - (1 / 2 : ℝ) ^ M) ^ k) Filter.atTop (nhds 1) := by
    have h0 := tendsto_pow_mul_half_pow_zero (d := 0) (by omega)
    simp only [pow_zero, one_mul] at h0
    have hsub : Filter.Tendsto (fun M : ℕ => (1 : ℝ) - (1 / 2 : ℝ) ^ M) Filter.atTop (nhds ((1 : ℝ) - 0)) :=
      (tendsto_const_nhds (x := (1 : ℝ))).sub h0
    simpa using hsub.pow k
  have hcomb := ((hprod_lim.sub (tendsto_geomBoxExp_syrValPeriodogram_mean hk (fourierFreq k r))).sub
    (tendsto_geomBoxExp_syrValPeriodogram_mean hk (fourierFreq k s))).add hpow_lim
  simp_rw [hexp_split]
  have hlim_eq :
      ((∑ j₁ : Fin k, ∑ l₁ : Fin k, ∑ j₂ : Fin k, ∑ l₂ : Fin k,
          (∏ i : Fin k, syrGeomMomentLim (quadMult j₁ l₁ j₂ l₂ i)) *
          Real.cos (fourierFreq k r * ((j₁.val : ℝ) - (l₁.val : ℝ))) *
          Real.cos (fourierFreq k s * ((j₂.val : ℝ) - (l₂.val : ℝ)))) /
        (((k : ℝ) * 2) ^ 2) - 1 - 1 + 1) =
      (if (k : ℤ) ∣ ((r : ℤ) + (s : ℤ)) then (1 : ℝ) else 0) +
      (if (k : ℤ) ∣ ((r : ℤ) - (s : ℤ)) then (1 : ℝ) else 0) +
      13 / (2 * (k : ℝ)) := by
    have h := dft_cov_from_moments hk r s syrGeomMomentLim rfl rfl (by norm_num [syrGeomMomentLim])
    have hm2_eq : syrGeomMomentLim 2 = 2 := rfl
    have hm4_eq : syrGeomMomentLim 4 = 38 := rfl
    rw [hm2_eq, hm4_eq] at h
    have hnum : ((38 : ℝ) / 2 ^ 2 - 3) / (k : ℝ) = 13 / (2 * (k : ℝ)) := by field_simp [hkpos.ne']; ring
    linarith only [h, hnum]
  rwa [hlim_eq] at hcomb

theorem tendsto_geomBoxExp_syrValPeriodogram_var {k : ℕ} (hk : 1 ≤ k) (r : ℕ) :
    Filter.Tendsto (fun M : ℕ =>
      geomBoxExp k M (fun u => (syrValPeriodogram k (fourierFreq k r) u - 1) ^ 2)) Filter.atTop
      (nhds ((if 2 * r % k = 0 then (2 : ℝ) else 1) + 13 / (2 * (k : ℝ)))) := by
  have h := tendsto_geomBoxExp_syrValPeriodogram_cov_fourierFreq hk r r
  simp_rw [sq]
  have heq : ((if (k : ℤ) ∣ ((r : ℤ) + (r : ℤ)) then (1 : ℝ) else 0) +
      (if (k : ℤ) ∣ ((r : ℤ) - (r : ℤ)) then (1 : ℝ) else 0) + 13 / (2 * (k : ℝ))) =
      (if 2 * r % k = 0 then (2 : ℝ) else 1) + 13 / (2 * (k : ℝ)) := by
    have hdvd_self : (k : ℤ) ∣ ((r : ℤ) - (r : ℤ)) := by simp
    have hdvd_2r : (k : ℤ) ∣ ((r : ℤ) + (r : ℤ)) ↔ 2 * r % k = 0 := by
      rw [show (r : ℤ) + (r : ℤ) = ((2 * r : ℕ) : ℤ) by push_cast; ring, Int.natCast_dvd_natCast, Nat.dvd_iff_mod_eq_zero]
    simp only [hdvd_self, ↓reduceIte]
    by_cases h2 : 2 * r % k = 0
    · have h' := hdvd_2r.mpr h2; simp only [h2, h', ↓reduceIte]; ring
    · have h' : ¬ ((k : ℤ) ∣ ((r : ℤ) + (r : ℤ))) := fun hc => h2 (hdvd_2r.mp hc)
      simp only [h2, h', ↓reduceIte]; ring
  rwa [heq] at h

theorem tendsto_geomBoxExp_syrValPeriodogram_cov {k : ℕ} (hk : 1 ≤ k) {r s : ℕ}
    (hneq : r % k ≠ s % k) (hnconj : (r + s) % k ≠ 0) :
    Filter.Tendsto (fun M : ℕ =>
      geomBoxExp k M (fun u =>
        (syrValPeriodogram k (fourierFreq k r) u - 1) *
        (syrValPeriodogram k (fourierFreq k s) u - 1))) Filter.atTop
      (nhds (13 / (2 * (k : ℝ)))) := by
  have h := tendsto_geomBoxExp_syrValPeriodogram_cov_fourierFreq hk r s
  have hnd1 : ¬ ((k : ℤ) ∣ ((r : ℤ) + (s : ℤ))) := by
    rw [show (r : ℤ) + (s : ℤ) = ((r + s : ℕ) : ℤ) by push_cast; ring, Int.natCast_dvd_natCast, Nat.dvd_iff_mod_eq_zero]
    exact hnconj
  have hnd2 : ¬ ((k : ℤ) ∣ ((r : ℤ) - (s : ℤ))) := by
    intro hd
    have hmod := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hd)
    have hnat : r % k = s % k := by exact_mod_cast hmod
    exact hneq hnat
  simpa only [hnd1, hnd2, ↓reduceIte, zero_add] using h

theorem tendsto_geomBoxExp_syrValPeriodogram_parseval_row_sum {k : ℕ} (hk : 1 ≤ k) (r : ℕ) :
    Filter.Tendsto (fun M : ℕ =>
      ∑ s : Fin k, geomBoxExp k M (fun u =>
        (syrValPeriodogram k (fourierFreq k r) u - 1) *
        (syrValPeriodogram k (fourierFreq k s.val) u - 1))) Filter.atTop
      (nhds (17 / 2 : ℝ)) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hsum := tendsto_finset_sum_dft (Finset.univ : Finset (Fin k)) _ _ fun s _ =>
    tendsto_geomBoxExp_syrValPeriodogram_cov_fourierFreq hk r s.val
  have heval : ∑ s : Fin k,
      ((if (k : ℤ) ∣ ((r : ℤ) + (s.val : ℤ)) then (1 : ℝ) else 0) +
       (if (k : ℤ) ∣ ((r : ℤ) - (s.val : ℤ)) then (1 : ℝ) else 0) +
       13 / (2 * (k : ℝ))) = (17 / 2 : ℝ) := by
    have hpar := iid_dftPeriodogram_parseval_row_sum hk (fun _ : Bool => (1 / 2 : ℝ)) paritySpin 1 1
      (by simp) (by simp [paritySpin]) (by simp [paritySpin]) (by simp [paritySpin]; norm_num) (by norm_num) r
    have hcov_fn : ∀ s : Fin k, prodExp (fun _ : Bool => (1 / 2 : ℝ))
        (fun u : Fin k → Bool =>
          (dftPeriodogram 1 (fourierFreq k r) (fun j => paritySpin (u j)) - 1) *
          (dftPeriodogram 1 (fourierFreq k s.val) (fun j => paritySpin (u j)) - 1)) =
        (if (k : ℤ) ∣ ((r : ℤ) + (s.val : ℤ)) then 1 else 0) +
        (if (k : ℤ) ∣ ((r : ℤ) - (s.val : ℤ)) then 1 else 0) +
        ((1 : ℝ) / 1 ^ 2 - 3) / (k : ℝ) := fun s =>
      iid_dftPeriodogram_cov_fourierFreq hk (fun _ : Bool => (1 / 2 : ℝ)) paritySpin 1 1
        (by simp) (by simp [paritySpin]) (by simp [paritySpin]) (by simp [paritySpin]; norm_num) (by norm_num) r s.val
    rw [Finset.sum_congr rfl fun s _ => hcov_fn s] at hpar
    simp_rw [Finset.sum_add_distrib] at hpar ⊢
    have hconst1 : ∑ _s : Fin k, ((1 : ℝ) / 1 ^ 2 - 3) / (k : ℝ) = -2 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hkpos.ne']; ring
    have hconst2 : ∑ _s : Fin k, (13 : ℝ) / (2 * (k : ℝ)) = 13 / 2 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hkpos.ne']
    linarith only [hpar, hconst1, hconst2]
  rwa [heval] at hsum

/-- **Theorem 3.6 (`collatz_vs_syracuse_dft_sign_reversal`) — Strict Kurtosis Sign Reversal
Between Collatz Parity (`κ_4 = -2 < 0`) and Syracuse `v_2`-Stream (`κ_4 = +13/2 > 0`)**:
for EVERY `k ≥ 1` and distinct non-conjugate Fourier frequencies `r, s`:
- Collatz parity cross-frequency covariance is STRICTLY NEGATIVE (`-2 / k < 0`) with Parseval row-sum `0`;
- Syracuse `v_2`-stream cross-frequency covariance converges to STRICTLY POSITIVE `+13 / (2k) > 0`
  with Parseval row-sum `+17 / 2 > 0`! -/
theorem collatz_vs_syracuse_dft_sign_reversal {k : ℕ} (hk : 1 ≤ k) {r s : ℕ}
    (hneq : r % k ≠ s % k) (hnconj : (r + s) % k ≠ 0) :
    (ssrwExp k (fun w =>
        (parityPeriodogram (fourierFreq k r) w - 1) *
        (parityPeriodogram (fourierFreq k s) w - 1)) = -(2 / (k : ℝ)) ∧ -(2 / (k : ℝ)) < 0) ∧
    (Filter.Tendsto (fun M : ℕ =>
      geomBoxExp k M (fun u =>
        (syrValPeriodogram k (fourierFreq k r) u - 1) *
        (syrValPeriodogram k (fourierFreq k s) u - 1))) Filter.atTop
      (nhds (13 / (2 * (k : ℝ)))) ∧ (0 : ℝ) < 13 / (2 * (k : ℝ))) ∧
    (∑ t : Fin k, ssrwExp k (fun w =>
        (parityPeriodogram (fourierFreq k r) w - 1) *
        (parityPeriodogram (fourierFreq k t.val) w - 1)) = 0 ∧
     Filter.Tendsto (fun M : ℕ =>
      ∑ t : Fin k, geomBoxExp k M (fun u =>
        (syrValPeriodogram k (fourierFreq k r) u - 1) *
        (syrValPeriodogram k (fourierFreq k t.val) u - 1))) Filter.atTop
      (nhds (17 / 2 : ℝ))) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  exact ⟨⟨ssrwExp_parityPeriodogram_cov hk hneq hnconj, neg_lt_zero.mpr (by positivity)⟩,
    ⟨tendsto_geomBoxExp_syrValPeriodogram_cov hk hneq hnconj, by positivity⟩,
    ⟨ssrwExp_parityPeriodogram_parseval_row_sum_eq_zero hk r,
     tendsto_geomBoxExp_syrValPeriodogram_parseval_row_sum hk r⟩⟩

end DFTPeriodogramWhiteNoiseAndSignReversal

/-!
## Part 4: Zero-Error `mod 2^k` Realization & Full `4.82×`-Past-Terras Transport of the Collatz DFT White-Noise Law

We transport every result of Part 3 unconditionally onto compressed Collatz orbits:
1. **Zero-Error `mod 2^k` Realization** (`resAvg_collatz_parityPeriodogram_exact_law`):
   via committed `resAvg_compParityVec_eq_ssrwExp` and `resProb_compParityVec_eq_ssrwProb`,
   exact flat spectrum `= 1`, exact variance split `2 - 2/k` vs `1 - 2/k`, exact negative
   cross-frequency covariance `-2/k`, deterministic Parseval sum `k` / row-sum `0`, and
   Rademacher Hoeffding tail `≤ 4 exp(-t / 2)` hold with ZERO error on `r ∈ Finset.range (2^k)`.
2. **Bounded-Observable TV Expectation Transfer** (`avgIcc_sub_ssrwExp_le_of_tv`):
   for ANY map `φ : ℕ → (Fin k → Bool)` within total-variation distance `ε` of `ssrwProb k` and
   ANY bounded observable `a ≤ f w ≤ b`, `|avgIcc X (f ∘ φ) - ssrwExp k f| ≤ (b - a) * ε`.
3. **Sharp Unshifted `[1, X]` Transport** (`collatz_parityPeriodogram_unshifted_sharp_Icc`):
   exact `phiTV X k` error bounds (`0` whenever `2^k ∣ X`!).
4. **Full `4.82×`-Past-Terras Shifted `[1, X]` Transport**
   (`collatz_parityPeriodogram_shifted_past_terras`, `collatz_parityPeriodogram_shifted_past_terras_tendsto`):
   for EVERY `0 < c < 2 / log(4/3)` and EVERY `A ≥ 1`, directly via committed
   `CollatzParityRunsAndTransitionLaw.compParityVec_shifted_tv_past_terras`, transporting
   flat white-noise spectrum (`→ 1`), `2×` variance split (`→ 2 - 2/k` vs `1 - 2/k`),
   negative cross-frequency covariance (`→ -2/k`), and sub-exponential periodogram tail
   (`≤ 4 exp(-u / 2) + K (log X)^(-A)`) all the way through `c < 2 / log(4/3)`!
-/

section CollatzDFTTransport

open CollatzParityRunsAndTransitionLaw

/-- **Theorem 4.1 (`resAvg_collatz_parityPeriodogram_exact_law`) — Zero-Error `mod 2^k` Realization**:
over `r ∈ Finset.range (2 ^ k)`, the compressed Collatz parity word `compParityVec k r` obeys
the ENTIRE DFT Periodogram White-Noise Law with ZERO error! -/
theorem resAvg_collatz_parityPeriodogram_exact_law {k : ℕ} (hk : 1 ≤ k) :
    (∀ ω : ℝ, resAvg k (fun n => parityPeriodogram ω (compParityVec k n)) = 1) ∧
    (∀ r : ℕ, resAvg k (fun n => (parityPeriodogram (fourierFreq k r) (compParityVec k n) - 1) ^ 2) =
        (if 2 * r % k = 0 then (2 : ℝ) else 1) - 2 / (k : ℝ)) ∧
    (∀ {r s : ℕ}, r % k ≠ s % k → (r + s) % k ≠ 0 →
      resAvg k (fun n =>
        (parityPeriodogram (fourierFreq k r) (compParityVec k n) - 1) *
        (parityPeriodogram (fourierFreq k s) (compParityVec k n) - 1)) = -(2 / (k : ℝ))) ∧
    (∀ r : ℕ, ∑ s : Fin k, resAvg k (fun n =>
        (parityPeriodogram (fourierFreq k r) (compParityVec k n) - 1) *
        (parityPeriodogram (fourierFreq k s.val) (compParityVec k n) - 1)) = 0) ∧
    (∀ n : ℕ, ∑ s : Fin k, parityPeriodogram (fourierFreq k s.val) (compParityVec k n) = (k : ℝ)) ∧
    (∀ r : ℕ, 2 * r % k ≠ 0 → ∀ t : ℝ, 0 ≤ t →
      resProb k (fun n => t ≤ parityPeriodogram (fourierFreq k r) (compParityVec k n)) ≤
        4 * Real.exp (-t / 2)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ω
    rw [resAvg_compParityVec_eq_ssrwExp k (parityPeriodogram ω)]
    exact ssrwExp_parityPeriodogram_eq_one hk ω
  · intro r
    rw [resAvg_compParityVec_eq_ssrwExp k (fun w => (parityPeriodogram (fourierFreq k r) w - 1) ^ 2)]
    exact ssrwExp_parityPeriodogram_var hk r
  · intro r s hneq hnconj
    rw [resAvg_compParityVec_eq_ssrwExp k (fun w =>
      (parityPeriodogram (fourierFreq k r) w - 1) * (parityPeriodogram (fourierFreq k s) w - 1))]
    exact ssrwExp_parityPeriodogram_cov hk hneq hnconj
  · intro r
    have h1 : ∀ s : Fin k, resAvg k (fun n =>
        (parityPeriodogram (fourierFreq k r) (compParityVec k n) - 1) *
        (parityPeriodogram (fourierFreq k s.val) (compParityVec k n) - 1)) =
      ssrwExp k (fun w =>
        (parityPeriodogram (fourierFreq k r) w - 1) *
        (parityPeriodogram (fourierFreq k s.val) w - 1)) := fun s =>
      resAvg_compParityVec_eq_ssrwExp k (fun w =>
        (parityPeriodogram (fourierFreq k r) w - 1) * (parityPeriodogram (fourierFreq k s.val) w - 1))
    rw [Finset.sum_congr rfl fun s _ => h1 s]
    exact ssrwExp_parityPeriodogram_parseval_row_sum_eq_zero hk r
  · intro n
    exact parityPeriodogram_parseval_sum_eq_k hk (compParityVec k n)
  · intro r hbulk t ht
    rw [resProb_compParityVec_eq_ssrwProb k (fun w => t ≤ parityPeriodogram (fourierFreq k r) w)]
    exact ssrwProb_parityPeriodogram_tail_le hk hbulk ht

/-- **Theorem 4.2 (`avgIcc_sub_ssrwExp_le_of_tv`) — General Bounded-Observable TV Expectation Transfer**:
for ANY `X ≥ 1`, ANY map `φ : ℕ → (Fin k → Bool)` with uniform event TV distance `≤ ε`,
and ANY observable `f : (Fin k → Bool) → ℝ` with `∀ w, a ≤ f w ∧ f w ≤ b`:
`|avgIcc X (fun n => f (φ n)) - ssrwExp k f| ≤ (b - a) * ε`! -/
theorem avgIcc_sub_ssrwExp_le_of_tv {X k : ℕ} (hX : 1 ≤ X) (φ : ℕ → (Fin k → Bool))
    (f : (Fin k → Bool) → ℝ) {a b ε : ℝ}
    (hf : ∀ w : Fin k → Bool, a ≤ f w ∧ f w ≤ b)
    (htv : ∀ Q : (Fin k → Bool) → Prop, |probIcc X (fun n => Q (φ n)) - ssrwProb k Q| ≤ ε) :
    |avgIcc X (fun n => f (φ n)) - ssrwExp k f| ≤ (b - a) * ε := by
  classical
  have hXpos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  let p : (Fin k → Bool) → ℝ := fun w => probIcc X (fun n => φ n = w)
  let q : (Fin k → Bool) → ℝ := fun _ => (1 : ℝ) / (2 : ℝ) ^ k
  have hprob_sum : ∀ Q : (Fin k → Bool) → Prop,
      probIcc X (fun n => Q (φ n)) = ∑ w ∈ (Finset.univ : Finset (Fin k → Bool)).filter Q, p w := by
    intro Q
    simp only [p, probIcc]
    rw [← Finset.sum_div]
    congr 1
    have hcard : (@Finset.filter ℕ (fun n => Q (φ n)) (Classical.decPred _) (Finset.Icc 1 X)).card =
        ∑ w ∈ (Finset.univ : Finset (Fin k → Bool)).filter Q,
          (@Finset.filter ℕ (fun n => φ n = w) (Classical.decPred _) (Finset.Icc 1 X)).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext n; simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
        constructor
        · intro ⟨hn, hQ⟩; exact ⟨φ n, hQ, hn, rfl⟩
        · rintro ⟨w, hQ, hn, rfl⟩; exact ⟨hn, hQ⟩
      · intro w₁ _ w₂ _ hne
        exact Finset.disjoint_left.mpr fun n h1 h2 => by
          simp only [Finset.mem_filter] at h1 h2
          exact hne (h1.2.symm.trans h2.2)
    exact_mod_cast hcard
  have hssrw_sum : ∀ Q : (Fin k → Bool) → Prop,
      ssrwProb k Q = ∑ w ∈ (Finset.univ : Finset (Fin k → Bool)).filter Q, q w := by
    intro Q
    unfold ssrwProb
    simp only [q, Finset.sum_const, nsmul_eq_mul, mul_one_div]
  have havg_eq : avgIcc X (fun n => f (φ n)) = ∑ w : Fin k → Bool, p w * f w := by
    unfold avgIcc
    simp only [p, probIcc]
    have hpart : ∑ n ∈ Finset.Icc 1 X, f (φ n) =
        ∑ w : Fin k → Bool, ((@Finset.filter ℕ (fun n => φ n = w) (Classical.decPred _) (Finset.Icc 1 X)).card : ℝ) * f w := by
      have hbi : (Finset.Icc 1 X) = (Finset.univ : Finset (Fin k → Bool)).biUnion
          (fun w => @Finset.filter ℕ (fun n => φ n = w) (Classical.decPred _) (Finset.Icc 1 X)) := by
        ext n; simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
        exact ⟨fun hn => ⟨φ n, hn, rfl⟩, fun ⟨_, hn, _⟩ => hn⟩
      conv_lhs => rw [hbi]
      rw [Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun w _ => ?_
        have hcongr : ∑ n ∈ @Finset.filter ℕ (fun n => φ n = w) (Classical.decPred _) (Finset.Icc 1 X), f (φ n) =
            ∑ _n ∈ @Finset.filter ℕ (fun n => φ n = w) (Classical.decPred _) (Finset.Icc 1 X), f w :=
          Finset.sum_congr rfl fun n hn => by simp only [Finset.mem_filter] at hn; rw [hn.2]
        rw [hcongr, Finset.sum_const, nsmul_eq_mul]
      · intro w₁ _ w₂ _ hne
        exact Finset.disjoint_left.mpr fun n h1 h2 => by
          simp only [Finset.mem_filter] at h1 h2
          exact hne (h1.2.symm.trans h2.2)
    rw [hpart, Finset.sum_div]
    refine Finset.sum_congr rfl fun w _ => by ring
  have hssrw_exp : ssrwExp k f = ∑ w : Fin k → Bool, q w * f w := by
    unfold ssrwExp
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun w _ => by dsimp only [q]; ring
  have htot_p : ∑ w : Fin k → Bool, p w = 1 := by
    have h1 := hprob_sum (fun _ => True)
    simp only [Finset.filter_true] at h1
    rw [← h1]; unfold probIcc; simp [hXpos.ne']
  have htot_q : ∑ w : Fin k → Bool, q w = 1 := by
    have h1 := hssrw_sum (fun _ => True)
    simp only [Finset.filter_true] at h1
    rw [← h1]; unfold ssrwProb
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    push_cast; exact div_self h2pos.ne'
  have hdiff_zero : ∑ w : Fin k → Bool, (p w - q w) = 0 := by
    rw [Finset.sum_sub_distrib, htot_p, htot_q, sub_self]
  set mid : ℝ := (a + b) / 2
  have hba_nn : 0 ≤ b - a := by
    obtain ⟨h1, h2⟩ := hf (fun _ => false); linarith only [h1, h2]
  have hcenter : avgIcc X (fun n => f (φ n)) - ssrwExp k f =
      ∑ w : Fin k → Bool, (p w - q w) * (f w - mid) := by
    rw [havg_eq, hssrw_exp, ← Finset.sum_sub_distrib]
    have h1 : ∑ w : Fin k → Bool, (p w * f w - q w * f w) =
        ∑ w : Fin k → Bool, (p w - q w) * (f w - mid) + mid * ∑ w : Fin k → Bool, (p w - q w) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w _ => by ring
    rw [h1, hdiff_zero, mul_zero, add_zero]
  -- Bound `∑ w, |p w - q w| ≤ 2 * ε` using `Q_+ := fun w => q w ≤ p w`:
  have hl1 : ∑ w : Fin k → Bool, |p w - q w| ≤ 2 * ε := by
    let Qpos : (Fin k → Bool) → Prop := fun w => q w ≤ p w
    let A := (Finset.univ : Finset (Fin k → Bool)).filter Qpos
    let Ac := (Finset.univ : Finset (Fin k → Bool)).filter (fun w => ¬ Qpos w)
    have hpart : (Finset.univ : Finset (Fin k → Bool)) = A ∪ Ac := by
      ext w; simp only [A, Ac, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]; exact em _
    have hdisj : Disjoint A Ac :=
      Finset.disjoint_left.mpr fun w h1 h2 => (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hA : ∑ w ∈ A, |p w - q w| = probIcc X (fun n => Qpos (φ n)) - ssrwProb k Qpos := by
      rw [hprob_sum Qpos, hssrw_sum Qpos, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun w hw => ?_
      have hge : q w ≤ p w := (Finset.mem_filter.mp hw).2
      exact abs_of_nonneg (by linarith only [hge])
    have hAc : ∑ w ∈ Ac, |p w - q w| = probIcc X (fun n => Qpos (φ n)) - ssrwProb k Qpos := by
      have hneg : ∑ w ∈ Ac, |p w - q w| = -(∑ w ∈ Ac, (p w - q w)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun w hw => ?_
        have hlt : p w < q w := not_le.mp (Finset.mem_filter.mp hw).2
        rw [abs_of_neg (by linarith only [hlt])]
      have hsplit := hdiff_zero
      rw [hpart, Finset.sum_union hdisj] at hsplit
      rw [hprob_sum Qpos, hssrw_sum Qpos, ← Finset.sum_sub_distrib]
      linarith only [hneg, hsplit]
    have hle_eps : probIcc X (fun n => Qpos (φ n)) - ssrwProb k Qpos ≤ ε := (abs_le.mp (htv Qpos)).2
    rw [hpart, Finset.sum_union hdisj, hA, hAc]
    linarith only [hle_eps]
  rw [hcenter]
  calc |∑ w : Fin k → Bool, (p w - q w) * (f w - mid)|
      ≤ ∑ w : Fin k → Bool, |(p w - q w) * (f w - mid)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ w : Fin k → Bool, |p w - q w| * ((b - a) / 2) := by
        refine Finset.sum_le_sum fun w _ => ?_
        rw [abs_mul]
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        obtain ⟨h1, h2⟩ := hf w
        rw [abs_le]; dsimp only [mid]; constructor <;> linarith only [h1, h2]
    _ = ((b - a) / 2) * ∑ w : Fin k → Bool, |p w - q w| := by
        rw [← Finset.sum_mul, mul_comm]
    _ ≤ ((b - a) / 2) * (2 * ε) := mul_le_mul_of_nonneg_left hl1 (by positivity)
    _ = (b - a) * ε := by ring

/-- Range bounds for centered periodogram observables (`0 ≤ I_k ≤ k`, `0 ≤ (I_k - 1)^2 ≤ k^2`,
`-(k^2) ≤ (I_k(ω_r) - 1)(I_k(ω_s) - 1) ≤ k^2`). -/
private theorem parityPeriodogram_centered_bounds {k : ℕ} (hk : 1 ≤ k) (ω₁ ω₂ : ℝ) (w : Fin k → Bool) :
    (0 ≤ parityPeriodogram ω₁ w ∧ parityPeriodogram ω₁ w ≤ (k : ℝ)) ∧
    (0 ≤ (parityPeriodogram ω₁ w - 1) ^ 2 ∧ (parityPeriodogram ω₁ w - 1) ^ 2 ≤ (k : ℝ) ^ 2) ∧
    (-((k : ℝ) ^ 2) ≤ (parityPeriodogram ω₁ w - 1) * (parityPeriodogram ω₂ w - 1) ∧
      (parityPeriodogram ω₁ w - 1) * (parityPeriodogram ω₂ w - 1) ≤ (k : ℝ) ^ 2) := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have h1_lo : 0 ≤ parityPeriodogram ω₁ w := dftPeriodogram_nonneg (by norm_num) ω₁ _
  have h1_hi : parityPeriodogram ω₁ w ≤ (k : ℝ) := parityPeriodogram_le_k ω₁ w
  have h2_lo : 0 ≤ parityPeriodogram ω₂ w := dftPeriodogram_nonneg (by norm_num) ω₂ _
  have h2_hi : parityPeriodogram ω₂ w ≤ (k : ℝ) := parityPeriodogram_le_k ω₂ w
  have habs1 : |parityPeriodogram ω₁ w - 1| ≤ (k : ℝ) := by
    rw [abs_le]; constructor <;> linarith only [h1_lo, h1_hi, hk1]
  have habs2 : |parityPeriodogram ω₂ w - 1| ≤ (k : ℝ) := by
    rw [abs_le]; constructor <;> linarith only [h2_lo, h2_hi, hk1]
  have hsq1 : (parityPeriodogram ω₁ w - 1) ^ 2 ≤ (k : ℝ) ^ 2 := by
    calc (parityPeriodogram ω₁ w - 1) ^ 2 = |parityPeriodogram ω₁ w - 1| ^ 2 := (sq_abs _).symm
      _ ≤ (k : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs1 2
  have hprod_abs : |(parityPeriodogram ω₁ w - 1) * (parityPeriodogram ω₂ w - 1)| ≤ (k : ℝ) ^ 2 := by
    rw [abs_mul, sq]
    exact mul_le_mul habs1 habs2 (abs_nonneg _) (by linarith only [hk1])
  exact ⟨⟨h1_lo, h1_hi⟩, ⟨sq_nonneg _, hsq1⟩, abs_le.mp hprod_abs⟩

/-- **Theorem 4.3 (`collatz_parityPeriodogram_unshifted_sharp_Icc`) — Sharp Unshifted `[1, X]` Transport**:
for EVERY `X ≥ 1` and EVERY `k ≥ 1`, ALL FOUR DFT Periodogram White-Noise laws hold on `[1, X]`
with EXACT `phiTV X k` error (ZERO error whenever `2^k ∣ X`!)! -/
theorem collatz_parityPeriodogram_unshifted_sharp_Icc {X k : ℕ} (hX : 1 ≤ X) (hk : 1 ≤ k) :
    (∀ ω : ℝ,
      |avgIcc X (fun n => parityPeriodogram ω (compParityVec k n)) - 1| ≤
        (k : ℝ) * phiTV X k) ∧
    (∀ r : ℕ,
      |avgIcc X (fun n => (parityPeriodogram (fourierFreq k r) (compParityVec k n) - 1) ^ 2) -
          ((if 2 * r % k = 0 then (2 : ℝ) else 1) - 2 / (k : ℝ))| ≤
        (k : ℝ) ^ 2 * phiTV X k) ∧
    (∀ {r s : ℕ}, r % k ≠ s % k → (r + s) % k ≠ 0 →
      |avgIcc X (fun n =>
          (parityPeriodogram (fourierFreq k r) (compParityVec k n) - 1) *
          (parityPeriodogram (fourierFreq k s) (compParityVec k n) - 1)) -
          (-(2 / (k : ℝ)))| ≤
        2 * (k : ℝ) ^ 2 * phiTV X k) ∧
    (∀ r : ℕ, 2 * r % k ≠ 0 → ∀ u : ℝ, 0 ≤ u →
      probIcc X (fun n => u ≤ parityPeriodogram (fourierFreq k r) (compParityVec k n)) ≤
        4 * Real.exp (-u / 2) + phiTV X k) := by
  have htv : ∀ Q : (Fin k → Bool) → Prop,
      |probIcc X (fun n => Q (compParityVec k n)) - ssrwProb k Q| ≤ phiTV X k :=
    probIcc_compParityVec_sub_ssrwProb_le_phiTV hX k
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ω
    rw [← ssrwExp_parityPeriodogram_eq_one hk ω]
    have h := avgIcc_sub_ssrwExp_le_of_tv hX (compParityVec k) (parityPeriodogram ω)
      (fun w => (parityPeriodogram_centered_bounds hk ω ω w).1) htv
    simpa only [sub_zero] using h
  · intro r
    rw [← ssrwExp_parityPeriodogram_var hk r]
    have h := avgIcc_sub_ssrwExp_le_of_tv hX (compParityVec k)
      (fun w => (parityPeriodogram (fourierFreq k r) w - 1) ^ 2)
      (fun w => (parityPeriodogram_centered_bounds hk (fourierFreq k r) (fourierFreq k r) w).2.1) htv
    simpa only [sub_zero] using h
  · intro r s hneq hnconj
    rw [← ssrwExp_parityPeriodogram_cov hk hneq hnconj]
    have h := avgIcc_sub_ssrwExp_le_of_tv hX (compParityVec k)
      (fun w => (parityPeriodogram (fourierFreq k r) w - 1) * (parityPeriodogram (fourierFreq k s) w - 1))
      (fun w => (parityPeriodogram_centered_bounds hk (fourierFreq k r) (fourierFreq k s) w).2.2) htv
    have hba : (k : ℝ) ^ 2 - -((k : ℝ) ^ 2) = 2 * (k : ℝ) ^ 2 := by ring
    rwa [hba] at h
  · intro r hbulk u hu
    have h1 := (abs_le.mp (htv (fun w => u ≤ parityPeriodogram (fourierFreq k r) w))).2
    have h2 := ssrwProb_parityPeriodogram_tail_le hk hbulk hu
    linarith only [h1, h2]

/-- **Theorem 4.4 (`collatz_parityPeriodogram_shifted_past_terras`) — Full `4.82×`-Past-Terras Transport
of the Collatz DFT Periodogram White-Noise Law**:
for EVERY `A ≥ 1` and EVERY `0 < c < 2 / log(4/3)` (`4.82×` past Terras!), directly via committed
`CollatzParityRunsAndTransitionLaw.compParityVec_shifted_tv_past_terras`, there exists `K > 0`
such that for ALL `X ≥ 2` and ALL `1 ≤ k ≤ ⌊((1 - (c/2) log(4/3)) / 200) log X / log 2⌋₊`
(with shift `t := ⌊c * log X⌋₊`):
1. Flat white-noise spectrum: `|avgIcc X (I_k(ω) ∘ Φ_k ∘ T^t) - 1| ≤ k * K * (log X)^(-A)`;
2. Exact `2×` variance split: `|avgIcc X ((I_k(ω_r) - 1)^2 ∘ Φ_k ∘ T^t) - ((if 2*r % k = 0 then 2 else 1) - 2/k)| ≤ k^2 * K * (log X)^(-A)`;
3. Strictly negative cross-frequency covariance: `|avgIcc X ((I_k(ω_r) - 1)(I_k(ω_s) - 1) ∘ Φ_k ∘ T^t) - (-2/k)| ≤ 2 k^2 * K * (log X)^(-A)`;
4. Sub-exponential tail: `probIcc X (I_k(ω_r) ∘ Φ_k ∘ T^t ≥ u) ≤ 4 exp(-u / 2) + K * (log X)^(-A)`! -/
theorem collatz_parityPeriodogram_shifted_past_terras (A : ℕ) (hA : 1 ≤ A)
    {c : ℝ} (hc0 : 0 < c) (hclt : c < 2 / Real.log (4 / 3 : ℝ)) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {X k : ℕ}, 2 ≤ X → 1 ≤ k →
        k ≤ ⌊((1 - (c / 2) * Real.log (4 / 3 : ℝ)) / 200) * Real.log (X : ℝ) / Real.log 2⌋₊ →
        let t := ⌊c * Real.log (X : ℝ)⌋₊
        (∀ ω : ℝ,
          |avgIcc X (fun n => parityPeriodogram ω (compParityVec k (compIter t n))) - 1| ≤
            (k : ℝ) * (K * (Real.log (X : ℝ)) ^ (-(A : ℝ)))) ∧
        (∀ r : ℕ,
          |avgIcc X (fun n => (parityPeriodogram (fourierFreq k r) (compParityVec k (compIter t n)) - 1) ^ 2) -
              ((if 2 * r % k = 0 then (2 : ℝ) else 1) - 2 / (k : ℝ))| ≤
            (k : ℝ) ^ 2 * (K * (Real.log (X : ℝ)) ^ (-(A : ℝ)))) ∧
        (∀ {r s : ℕ}, r % k ≠ s % k → (r + s) % k ≠ 0 →
          |avgIcc X (fun n =>
              (parityPeriodogram (fourierFreq k r) (compParityVec k (compIter t n)) - 1) *
              (parityPeriodogram (fourierFreq k s) (compParityVec k (compIter t n)) - 1)) -
              (-(2 / (k : ℝ)))| ≤
            2 * (k : ℝ) ^ 2 * (K * (Real.log (X : ℝ)) ^ (-(A : ℝ)))) ∧
        (∀ r : ℕ, 2 * r % k ≠ 0 → ∀ u : ℝ, 0 ≤ u →
          probIcc X (fun n => u ≤ parityPeriodogram (fourierFreq k r) (compParityVec k (compIter t n))) ≤
            4 * Real.exp (-u / 2) + K * (Real.log (X : ℝ)) ^ (-(A : ℝ))) := by
  obtain ⟨K, hKpos, htv_all⟩ := compParityVec_shifted_tv_past_terras A hA hc0 hclt
  refine ⟨K, hKpos, fun {X k} hX2 hk hk_le => ?_⟩
  dsimp only
  have hX1 : 1 ≤ X := by omega
  have htv : ∀ Q : (Fin k → Bool) → Prop,
      |probIcc X (fun n => Q (compParityVec k (compIter ⌊c * Real.log (X : ℝ)⌋₊ n))) - ssrwProb k Q| ≤
        K * (Real.log (X : ℝ)) ^ (-(A : ℝ)) :=
    htv_all hX2 hk_le
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ω
    rw [← ssrwExp_parityPeriodogram_eq_one hk ω]
    have h := avgIcc_sub_ssrwExp_le_of_tv hX1 (fun n => compParityVec k (compIter ⌊c * Real.log (X : ℝ)⌋₊ n))
      (parityPeriodogram ω) (fun w => (parityPeriodogram_centered_bounds hk ω ω w).1) htv
    simpa only [sub_zero] using h
  · intro r
    rw [← ssrwExp_parityPeriodogram_var hk r]
    have h := avgIcc_sub_ssrwExp_le_of_tv hX1 (fun n => compParityVec k (compIter ⌊c * Real.log (X : ℝ)⌋₊ n))
      (fun w => (parityPeriodogram (fourierFreq k r) w - 1) ^ 2)
      (fun w => (parityPeriodogram_centered_bounds hk (fourierFreq k r) (fourierFreq k r) w).2.1) htv
    simpa only [sub_zero] using h
  · intro r s hneq hnconj
    rw [← ssrwExp_parityPeriodogram_cov hk hneq hnconj]
    have h := avgIcc_sub_ssrwExp_le_of_tv hX1 (fun n => compParityVec k (compIter ⌊c * Real.log (X : ℝ)⌋₊ n))
      (fun w => (parityPeriodogram (fourierFreq k r) w - 1) * (parityPeriodogram (fourierFreq k s) w - 1))
      (fun w => (parityPeriodogram_centered_bounds hk (fourierFreq k r) (fourierFreq k s) w).2.2) htv
    have hba : (k : ℝ) ^ 2 - -((k : ℝ) ^ 2) = 2 * (k : ℝ) ^ 2 := by ring
    rwa [hba] at h
  · intro r hbulk u hu
    have h1 := (abs_le.mp (htv (fun w => u ≤ parityPeriodogram (fourierFreq k r) w))).2
    have h2 := ssrwProb_parityPeriodogram_tail_le hk hbulk hu
    linarith only [h1, h2]

/-- **Corollary 4.5 (`collatz_parityPeriodogram_shifted_past_terras_tendsto`) — Fixed-`k` Asymptotic
`X → ∞` Convergence Through Full `4.82×`-Past-Terras**:
for EVERY fixed `k ≥ 1` and EVERY `0 < c < 2 / log(4/3)`:
1. `avgIcc X (I_k(ω) ∘ Φ_k ∘ T^{⌊c log X⌋}) → 1` for EVERY `ω : ℝ`;
2. `avgIcc X ((I_k(ω_r) - 1)^2 ∘ Φ_k ∘ T^{⌊c log X⌋}) → (if 2*r % k = 0 then 2 else 1) - 2/k`;
3. `avgIcc X ((I_k(ω_r) - 1)(I_k(ω_s) - 1) ∘ Φ_k ∘ T^{⌊c log X⌋}) → -2/k` for distinct non-conjugate `r, s`! -/
theorem collatz_parityPeriodogram_shifted_past_terras_tendsto {k : ℕ} (hk : 1 ≤ k)
    {c : ℝ} (hc0 : 0 < c) (hclt : c < 2 / Real.log (4 / 3 : ℝ)) :
    (∀ ω : ℝ,
      Filter.Tendsto (fun X : ℕ =>
        avgIcc X (fun n => parityPeriodogram ω (compParityVec k (compIter ⌊c * Real.log (X : ℝ)⌋₊ n))))
        Filter.atTop (nhds 1)) ∧
    (∀ r : ℕ,
      Filter.Tendsto (fun X : ℕ =>
        avgIcc X (fun n => (parityPeriodogram (fourierFreq k r) (compParityVec k (compIter ⌊c * Real.log (X : ℝ)⌋₊ n)) - 1) ^ 2))
        Filter.atTop (nhds ((if 2 * r % k = 0 then (2 : ℝ) else 1) - 2 / (k : ℝ)))) ∧
    (∀ {r s : ℕ}, r % k ≠ s % k → (r + s) % k ≠ 0 →
      Filter.Tendsto (fun X : ℕ =>
        avgIcc X (fun n =>
          (parityPeriodogram (fourierFreq k r) (compParityVec k (compIter ⌊c * Real.log (X : ℝ)⌋₊ n)) - 1) *
          (parityPeriodogram (fourierFreq k s) (compParityVec k (compIter ⌊c * Real.log (X : ℝ)⌋₊ n)) - 1)))
        Filter.atTop (nhds (-(2 / (k : ℝ))))) := by
  obtain ⟨K, hKpos, hmain⟩ := collatz_parityPeriodogram_shifted_past_terras 1 le_rfl hc0 hclt
  have hlog43_pos : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hslope_pos : 0 < ((1 - (c / 2) * Real.log (4 / 3 : ℝ)) / 200) / Real.log 2 := by
    have h1 : (c / 2) * Real.log (4 / 3 : ℝ) < 1 := by
      have := (lt_div_iff₀ hlog43_pos).mp hclt; linarith only [this]
    have hnum : 0 < 1 - (c / 2) * Real.log (4 / 3 : ℝ) := by linarith only [h1]
    positivity
  set slope : ℝ := ((1 - (c / 2) * Real.log (4 / 3 : ℝ)) / 200) / Real.log 2
  have hHelper : ∀ (f : ℕ → ℝ) (L M : ℝ), 0 ≤ M →
      (∀ X : ℕ, 2 ≤ X → k ≤ ⌊slope * Real.log (X : ℝ)⌋₊ →
        |f X - L| ≤ M * (K * (Real.log (X : ℝ)) ^ (-(1 : ℝ)))) →
      Filter.Tendsto f Filter.atTop (nhds L) := by
    intro f L M hM hbd
    rw [Metric.tendsto_atTop]
    intro ε hε
    let U₀ : ℝ := max (((k : ℝ) + 1) / slope) ((M * K + 1) / ε + 1)
    refine ⟨max 2 (⌈Real.exp U₀⌉₊ + 2), fun X hX => ?_⟩
    have hX2 : 2 ≤ X := le_trans (le_max_left _ _) hX
    have hlogX_ge : U₀ ≤ Real.log (X : ℝ) := by
      have h1 : Real.exp U₀ ≤ (X : ℝ) := by
        have ha := Nat.le_ceil (Real.exp U₀)
        have hXbig : ⌈Real.exp U₀⌉₊ + 2 ≤ X := le_trans (le_max_right _ _) hX
        have hb : (⌈Real.exp U₀⌉₊ : ℝ) + 2 ≤ (X : ℝ) := by exact_mod_cast hXbig
        linarith only [ha, hb]
      simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos U₀) h1
    have hk_le : k ≤ ⌊slope * Real.log (X : ℝ)⌋₊ := by
      have h1 : ((k : ℝ) + 1) / slope ≤ Real.log (X : ℝ) := le_trans (le_max_left _ _) hlogX_ge
      have h2 : (k : ℝ) + 1 ≤ slope * Real.log (X : ℝ) := by
        have := (div_le_iff₀ hslope_pos).mp h1; linarith only [this]
      have h3 := Nat.lt_floor_add_one (slope * Real.log (X : ℝ))
      have h4 : (k : ℝ) ≤ (⌊slope * Real.log (X : ℝ)⌋₊ : ℝ) := by linarith only [h2, h3]
      exact_mod_cast h4
    have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
    have hdist : |f X - L| ≤ M * (K * (Real.log (X : ℝ)) ^ (-(1 : ℝ))) := hbd X hX2 hk_le
    rw [Real.dist_eq]
    have hrpow : (Real.log (X : ℝ)) ^ (-(1 : ℝ)) = 1 / Real.log (X : ℝ) := by
      rw [Real.rpow_neg hlogX_pos.le, Real.rpow_one, one_div]
    rw [hrpow] at hdist
    have hU2 : (M * K + 1) / ε < Real.log (X : ℝ) := by
      have h := le_trans (le_max_right _ _) hlogX_ge; linarith only [h]
    have hMK_lt : M * (K * (1 / Real.log (X : ℝ))) < ε := by
      have h1 : M * K + 1 < Real.log (X : ℝ) * ε := (div_lt_iff₀ hε).mp hU2
      have h2 : M * (K * (1 / Real.log (X : ℝ))) = (M * K) / Real.log (X : ℝ) := by ring
      rw [h2, div_lt_iff₀ hlogX_pos]
      linarith only [h1]
    linarith only [hdist, hMK_lt]
  have hslope_eq : ∀ X : ℕ,
      ((1 - (c / 2) * Real.log (4 / 3 : ℝ)) / 200) * Real.log (X : ℝ) / Real.log 2 =
      slope * Real.log (X : ℝ) := fun X => by dsimp only [slope]; ring
  refine ⟨?_, ?_, ?_⟩
  · intro ω
    refine hHelper _ 1 (k : ℝ) (Nat.cast_nonneg k) fun X hX2 hk_le => ?_
    have h := (hmain hX2 hk (by rwa [hslope_eq X])).1 ω
    simpa only [Nat.cast_one] using h
  · intro r
    refine hHelper _ _ ((k : ℝ) ^ 2) (by positivity) fun X hX2 hk_le => ?_
    have h := (hmain hX2 hk (by rwa [hslope_eq X])).2.1 r
    simpa only [Nat.cast_one] using h
  · intro r s hneq hnconj
    refine hHelper _ _ (2 * (k : ℝ) ^ 2) (by positivity) fun X hX2 hk_le => ?_
    have h := (hmain hX2 hk (by rwa [hslope_eq X])).2.2.1 hneq hnconj
    simpa only [Nat.cast_one] using h

end CollatzDFTTransport

/-!
## Part 5: Master Capstone Theorem (`collatz_multiblock_tv_sharp_converse_and_dft_master`)
-/

section MasterCapstone

open CollatzParityRunsAndTransitionLaw

/-- **Master Capstone (`collatz_multiblock_tv_sharp_converse_and_dft_master`)**:
Unifies all four unconditional pillars of this module into one single statement:
1. **Exact Sharp Phase Transition `c_* = 1 / log(4/3)` with `p_0 = 1/2048`**:
   `TV → 0` for all `0 < c < 1 / log(4/3)` (committed `CollatzMultiBlockTV`) paired with
   `𝔼[√Z_t] ≤ 11`, `ℙ(Z_t < 3/4) ≥ 1/2048`, and `TV ≥ 1/2048 - ε` for all `c > 1 / log(4/3)`;
2. **Exact Three-Wall Separation & Zero-Error Sawtooth Aldous–Diaconis Cutoff of `Φ_k`**:
   closed-form `phiTV = r(2^k - r)/(2^k X)`, `phiChiSq = r(2^k - r)/X^2`, lobe peak
   `(√(q + 1) - √q)^2`, sharp `0 → 1` Aldous–Diaconis cutoff around `k = log_2 X`, exact scale
   ordering `1/(2 log 2) < 1/log 2 < 1/log(4/3) < 2/log(4/3)`, and Wall 3 scalar-`S_t` TV
   separation `≥ 1/6` whenever `t(X) ≥ (Nat.log 2 X + 1)^2`;
3. **Collatz Parity vs Syracuse `v_2`-Stream DFT Periodogram White-Noise Law & Sign Reversal**:
   flat white-noise spectrum `1`, `2×` DC/Nyquist variance split, strict kurtosis sign reversal
   (`-2/k < 0` vs `+13/(2k) > 0`; Parseval row-sum `0` vs `+17/2 > 0`), and Rademacher Hoeffding
   sub-exponential tail `≤ 4 exp(-t / 2)`;
4. **Zero-Error `mod 2^k` Realization & Full `4.82×`-Past-Terras Collatz DFT Transport**:
   exact zero-error `mod 2^k` law AND superpolynomial `[1, X]` transport of the DFT white-noise
   law all the way through `0 < c < 2 / log(4/3)`! -/
theorem collatz_multiblock_tv_sharp_converse_and_dft_master :
    -- 1. Sharp `c_* = 1 / log(4/3)` phase transition + uniform `p_0 = 1/2048` drift-tail law:
    ((∀ t M : ℕ, geomBoxExp t M (fun u => Real.sqrt (syrDrift u)) ≤ 11) ∧
     (∀ {t : ℕ}, 1 ≤ t → (1 / 2048 : ℝ) ≤ syrTupleLaw t (fun u => syrDrift u < 3 / 4)) ∧
     (∀ {c : ℝ}, 0 < c → c < 1 / Real.log (4 / 3 : ℝ) →
        ∀ A : ℕ, 1 ≤ A → ∃ K : ℝ, 0 < K ∧
          ∀ {X m : ℕ}, 2 ≤ X → m ≤ ⌊c * Real.log (X : ℝ)⌋₊ →
            ∀ E : ℕ → Prop,
              |probOddIcc X (fun N => E (syracuseVals m N).sum) - syrSumLaw m E| ≤
                K * (Real.log (X : ℝ)) ^ (-(A : ℝ))) ∧
     (∀ {c : ℝ}, 1 / Real.log (4 / 3 : ℝ) < c →
        ∀ ε : ℝ, 0 < ε →
          ∀ᶠ X : ℕ in Filter.atTop,
            let t := ⌊c * Real.log (X : ℝ)⌋₊
            (1 / 2048 : ℝ) - ε ≤
              |probOddIcc X (fun N => converseEvent X t (syracuseVals t N)) -
                syrTupleLaw t (converseEvent X t)|)) ∧
    -- 2. Three-wall separation & exact sawtooth Aldous–Diaconis cutoff of `Φ_k` + Wall 3 converse:
    ((∀ {X : ℕ}, 1 ≤ X → ∀ k : ℕ,
        phiTV X k = ((X % 2 ^ k : ℕ) : ℝ) * ((2 : ℝ) ^ k - ((X % 2 ^ k : ℕ) : ℝ)) / ((2 : ℝ) ^ k * (X : ℝ)) ∧
        phiChiSq X k = ((X % 2 ^ k : ℕ) : ℝ) * ((2 : ℝ) ^ k - ((X % 2 ^ k : ℕ) : ℝ)) / (X : ℝ) ^ 2 ∧
        phiTV X k ≤ (Real.sqrt (((X / 2 ^ k : ℕ) : ℝ) + 1) - Real.sqrt ((X / 2 ^ k : ℕ) : ℝ)) ^ 2) ∧
     (1 / (2 * Real.log 2) < 1 / Real.log 2 ∧
      1 / Real.log 2 < 1 / Real.log (4 / 3 : ℝ) ∧
      1 / Real.log (4 / 3 : ℝ) < 2 / Real.log (4 / 3 : ℝ)) ∧
     (∀ {t : ℕ → ℕ}, (∀ᶠ X : ℕ in Filter.atTop, (Nat.log 2 X + 1) ^ 2 ≤ t X) →
        ∀ᶠ X : ℕ in Filter.atTop,
          (1 / 6 : ℝ) ≤
            |probOddIcc X (fun N => 2 * t X + Nat.log 2 X < (syracuseVals (t X) N).sum) -
              syrSumLaw (t X) (fun S => 2 * t X + Nat.log 2 X < S)|)) ∧
    -- 3. Collatz vs Syracuse DFT white-noise law, sign reversal (`-2/k` vs `+13/(2k)`), & Hoeffding tail:
    ((∀ {k : ℕ}, 1 ≤ k → ∀ ω : ℝ, ssrwExp k (parityPeriodogram ω) = 1) ∧
     (∀ {k : ℕ}, 1 ≤ k → ∀ {r s : ℕ}, r % k ≠ s % k → (r + s) % k ≠ 0 →
        ssrwExp k (fun w =>
          (parityPeriodogram (fourierFreq k r) w - 1) *
          (parityPeriodogram (fourierFreq k s) w - 1)) = -(2 / (k : ℝ)) ∧
        Filter.Tendsto (fun M : ℕ =>
          geomBoxExp k M (fun u =>
            (syrValPeriodogram k (fourierFreq k r) u - 1) *
            (syrValPeriodogram k (fourierFreq k s) u - 1))) Filter.atTop
          (nhds (13 / (2 * (k : ℝ))))) ∧
     (∀ {k r : ℕ}, 1 ≤ k → 2 * r % k ≠ 0 → ∀ u : ℝ, 0 ≤ u →
        ssrwProb k (fun w => u ≤ parityPeriodogram (fourierFreq k r) w) ≤ 4 * Real.exp (-u / 2))) ∧
    -- 4. Zero-error `mod 2^k` & full `4.82×`-past-Terras (`0 < c < 2 / log(4/3)`) Collatz DFT transport:
    ((∀ {k : ℕ}, 1 ≤ k → ∀ ω : ℝ, resAvg k (fun n => parityPeriodogram ω (compParityVec k n)) = 1) ∧
     (∀ {k : ℕ}, 1 ≤ k → ∀ {c : ℝ}, 0 < c → c < 2 / Real.log (4 / 3 : ℝ) →
        (∀ ω : ℝ,
          Filter.Tendsto (fun X : ℕ =>
            avgIcc X (fun n => parityPeriodogram ω (compParityVec k (compIter ⌊c * Real.log (X : ℝ)⌋₊ n))))
            Filter.atTop (nhds 1)) ∧
        (∀ r : ℕ,
          Filter.Tendsto (fun X : ℕ =>
            avgIcc X (fun n => (parityPeriodogram (fourierFreq k r) (compParityVec k (compIter ⌊c * Real.log (X : ℝ)⌋₊ n)) - 1) ^ 2))
            Filter.atTop (nhds ((if 2 * r % k = 0 then (2 : ℝ) else 1) - 2 / (k : ℝ)))) ∧
        (∀ {r s : ℕ}, r % k ≠ s % k → (r + s) % k ≠ 0 →
          Filter.Tendsto (fun X : ℕ =>
            avgIcc X (fun n =>
              (parityPeriodogram (fourierFreq k r) (compParityVec k (compIter ⌊c * Real.log (X : ℝ)⌋₊ n)) - 1) *
              (parityPeriodogram (fourierFreq k s) (compParityVec k (compIter ⌊c * Real.log (X : ℝ)⌋₊ n)) - 1)))
            Filter.atTop (nhds (-(2 / (k : ℝ))))))) :=
  ⟨⟨geomBoxExp_sqrt_syrDrift_le_eleven,
    fun {_} ht => syrTupleLaw_syrDrift_lt_three_fourths ht,
    multiblock_tv_exact_phase_transition.1,
    multiblock_tv_exact_phase_transition.2⟩,
   ⟨fun {_} hX k => ⟨phiTV_eq_closed_form hX k, phiChiSq_eq_closed_form hX k, phiTV_lobe_peak_le hX k⟩,
    three_wall_threshold_ordering,
    fun {_} ht => (scalar_syracuseSum_tv_converse ht).2⟩,
   ⟨fun {_} hk ω => ssrwExp_parityPeriodogram_eq_one hk ω,
    fun {_} hk {_ _} hneq hnconj => ⟨ssrwExp_parityPeriodogram_cov hk hneq hnconj,
      tendsto_geomBoxExp_syrValPeriodogram_cov hk hneq hnconj⟩,
    fun {_ _} hk hbulk _ hu => ssrwProb_parityPeriodogram_tail_le hk hbulk hu⟩,
   ⟨fun {_} hk ω => (resAvg_collatz_parityPeriodogram_exact_law hk).1 ω,
    fun {_} hk {_} hc0 hclt => collatz_parityPeriodogram_shifted_past_terras_tendsto hk hc0 hclt⟩⟩

end MasterCapstone

end CollatzMultiBlockTVSharpConverseAndDFT

end
