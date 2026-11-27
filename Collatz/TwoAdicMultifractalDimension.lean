module

public import Collatz.TwoAdic
public import Collatz.TwoAdicErgodicity
public import Collatz.CollatzLargeAndModerateDeviations
public import Mathlib.Topology.Compactness.Compact

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Nat.Pairing

/-!
# Exact `2`-Adic Multifractal Hausdorff Dimension Spectrum of Collatz Orbits & the `q x + 1` Terras Phase Transition

This standalone module establishes the exact `2`-adic Hausdorff and box-counting dimension theory of
Collatz parity trajectories on `ℤ_[2]` using purely finite cylinder covers, elementary real analysis,
and Tychonoff compactness on `ℕ → Bool` (zero measure-theoretic machinery):

1. **§1 (`TwoAdicHausdorffEngine`)**:
   - Ultrametric `2`-adic cylinder outer `s`-dimension (`HasBitHausdorffDim`, `HasTwoAdicHausdorffDim`)
     and box-counting dimension (`HasTwoAdicBoxDim`) using uniform finite-prefix-sum cylinder covers.
   - Exact bijection `bitsOfPadic : ℤ_[2] → (ℕ → Bool)` ↔ `padicOfBits`, exact `2`-adic isometry
     invariance (`twoAdicHausdorffDim_isometry`, `twoAdicBoxDim_isometry`), and direct transfer across
     the Bernstein–Lagarias conjugacy `Phi : ℤ_[2] ≃ ℤ_[2]`.
   - **Unified Compact Mass-Distribution Principle** (`bitHausdorffDim_ge_of_compact_mass`,
     `twoAdicHausdorffDim_ge_of_compact_mass`): any closed tree set `treeSet good = ⋂_L K_L` carrying
     a finitely additive cylinder mass `μ` with `inf_L ∑_{w ∈ K_L} μ(w) ≥ c > 0` and uniform Frostman
     bound `μ(w) ≤ C · 2^{-s |w|}` satisfies `dim_H ≥ s`.
2. **§2 (`BesicovitchEgglestonCollatzSpectrum`)**:
   - Exact Besicovitch–Eggleston Collatz multifractal spectrum: for every `α ∈ [0, 1]`,
     `HasTwoAdicHausdorffDim (collatzDriftSet α) (binEntropy2 α)`, with `dim_H(E_0) = dim_H(E_1) = 0`
     and `dim_H(E_{1/2}) = 1`.
3. **§3 (`TerrasThreeRegimePhaseTransition`)**:
   - Exact 3-regime `q x + 1` Terras infinite-stopping-time phase transition at `q = 4`:
     * Subcritical `q = 3`: `dim_H = dim_Box = binEntropy2 (Real.log 2 / Real.log 3)` with certified
       rational brackets `9499 / 10000 < binEntropy2 (Real.log 2 / Real.log 3) < 19 / 20 < 1` and
       `2`-adic Haar density `→ 0`.
     * Critical `q = 4`: exact Ballot identity `bitTerrasSurvCount 4 k = Nat.choose k (k / 2)` for all
       `k : ℕ`, `2`-adic Haar density `→ 0`, yet `dim_H = dim_Box = 1`.
     * Expansive `q ≥ 5`: strictly positive `2`-adic Haar density `≥ c_q > 0` and `dim_H = dim_Box = 1`.
4. **§4 (`MahlerParityLiftAndMasterHierarchy`)**:
   - Mahler `Z`-number parity lift `mahlerParitySet`: pinched Hausdorff dimension bounds
     `582 / 1000 ≤ dim_H(M_∞) ≤ 587 / 1000` (within `3 / 1000` of `log_2(3 / 2)`) via the 4-block
     prefix-free inner renewal code `C₃ = {0, 100, 101000000, 101000001000}` (`ρ = 1497/1000`) and
     the 8-state `F₅` outer forbidden-word automaton (`1502/1000`).
   - **Master Multifractal Hierarchy (`two_adic_multifractal_dimension_master`)**.
-/

@[expose] public section

open scoped BigOperators Classical

/-! ## §1. Zero-Measure-Theoretic Ultrametric `2`-Adic Hausdorff & Box Dimension Engine -/

section TwoAdicHausdorffEngine

/-- Length-`k` binary prefix list of an infinite bit sequence `b : ℕ → Bool`. -/
def prefixList (k : ℕ) (b : ℕ → Bool) : List Bool :=
  List.ofFn (fun i : Fin k => b i.val)

/-- Cylinder set of all infinite bit sequences beginning with `w : List Bool`. -/
def bitCyl (w : List Bool) : Set (ℕ → Bool) :=
  {b | ∀ (i : ℕ) (hi : i < w.length), b i = w[i]}

/-- Extend a finite binary word `w` by trailing `false` bits. -/
def extendZero (w : List Bool) : ℕ → Bool :=
  fun i => w.getD i false

/-- Finite set of all `2 ^ k` binary words of exact length `k`. -/
def levelWords (k : ℕ) : Finset (List Bool) :=
  (Finset.univ : Finset (Fin k → Bool)).image List.ofFn

/-- Closed tree subset of `ℕ → Bool` defined by a prefix predicate `good : List Bool → Prop`. -/
def treeSet (good : List Bool → Prop) : Set (ℕ → Bool) :=
  {b | ∀ k : ℕ, good (prefixList k b)}

/-- Infinite binary digit sequence of a `2`-adic integer `z : ℤ_[2]`. -/
noncomputable def bitsOfPadic (z : ℤ_[2]) : ℕ → Bool :=
  fun j => decide (((z.appr (j + 1)) / 2 ^ j) % 2 = 1)

/-- Cylinder set of `2`-adic integers whose binary digits start with `w : List Bool`. -/
def padicCyl (w : List Bool) : Set ℤ_[2] :=
  {z | ∀ (i : ℕ) (hi : i < w.length), bitsOfPadic z i = w[i]}

/-- Number of level-`k` `2`-adic cylinders intersecting `E : Set ℤ_[2]`. -/
noncomputable def padicCoverCount (E : Set ℤ_[2]) (k : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin (2 ^ k))).filter (fun r => ∃ z ∈ E, z.appr k = r.val)).card

/-- Single cylinder weight in a finite/countable `Option (List Bool)` cover at exponent `s`. -/
noncomputable def optCylWeight (s : ℝ) : Option (List Bool) → ℝ
  | none => 0
  | some w => (2 : ℝ) ^ (-s * (w.length : ℝ))

/-- Zero `s`-dimensional `2`-adic Hausdorff outer measure on `ℕ → Bool`, defined purely via uniform
bounds on finite prefix sums of at-most-countable cylinder covers of mesh `≤ 2^(-M)`. -/
def HasBitHausdorffZero (E : Set (ℕ → Bool)) (s : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ M : ℕ, ∃ c : ℕ → Option (List Bool),
    (∀ i w, c i = some w → M ≤ w.length) ∧
    (∀ b ∈ E, ∃ i w, c i = some w ∧ b ∈ bitCyl w) ∧
    (∀ N : ℕ, ∑ i ∈ Finset.range N, optCylWeight s (c i) ≤ ε)

/-- Upper Hausdorff dimension bound `dim_H(E) ≤ d` on `ℕ → Bool`. -/
def HasBitHausdorffDimUpper (E : Set (ℕ → Bool)) (d : ℝ) : Prop :=
  ∀ s : ℝ, d < s → HasBitHausdorffZero E s

/-- Lower Hausdorff dimension bound `dim_H(E) ≥ d` on `ℕ → Bool`. -/
def HasBitHausdorffDimLower (E : Set (ℕ → Bool)) (d : ℝ) : Prop :=
  ∀ s : ℝ, s < d → ¬ HasBitHausdorffZero E s

/-- Exact Hausdorff dimension `dim_H(E) = d` on `ℕ → Bool`. -/
def HasBitHausdorffDim (E : Set (ℕ → Bool)) (d : ℝ) : Prop :=
  HasBitHausdorffDimUpper E d ∧ HasBitHausdorffDimLower E d

/-- Zero `s`-dimensional `2`-adic Hausdorff outer measure on `ℤ_[2]`, defined purely via uniform
bounds on finite prefix sums of at-most-countable `2`-adic ball/cylinder covers of diameter `≤ 2^(-M)`. -/
def HasTwoAdicHausdorffZero (E : Set ℤ_[2]) (s : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ M : ℕ, ∃ c : ℕ → Option (List Bool),
    (∀ i w, c i = some w → M ≤ w.length) ∧
    (∀ z ∈ E, ∃ i w, c i = some w ∧ z ∈ padicCyl w) ∧
    (∀ N : ℕ, ∑ i ∈ Finset.range N, optCylWeight s (c i) ≤ ε)

/-- Upper `2`-adic Hausdorff dimension bound `dim_H(E) ≤ d` on `ℤ_[2]`. -/
def HasTwoAdicHausdorffDimUpper (E : Set ℤ_[2]) (d : ℝ) : Prop :=
  ∀ s : ℝ, d < s → HasTwoAdicHausdorffZero E s

/-- Lower `2`-adic Hausdorff dimension bound `dim_H(E) ≥ d` on `ℤ_[2]`. -/
def HasTwoAdicHausdorffDimLower (E : Set ℤ_[2]) (d : ℝ) : Prop :=
  ∀ s : ℝ, s < d → ¬ HasTwoAdicHausdorffZero E s

/-- Exact `2`-adic Hausdorff dimension `dim_H(E) = d` on `ℤ_[2]`. -/
def HasTwoAdicHausdorffDim (E : Set ℤ_[2]) (d : ℝ) : Prop :=
  HasTwoAdicHausdorffDimUpper E d ∧ HasTwoAdicHausdorffDimLower E d

/-- Exact `2`-adic box-counting (Minkowski) dimension `dim_Box(E) = d` on `ℤ_[2]`. -/
def HasTwoAdicBoxDim (E : Set ℤ_[2]) (d : ℝ) : Prop :=
  Filter.Tendsto (fun k : ℕ => Real.log (padicCoverCount E k : ℝ) / ((k : ℝ) * Real.log 2))
    Filter.atTop (nhds d)

/-! #### Basic Cylinder, Prefix, and `levelWords` Lemmas -/

private theorem optCylWeight_nonneg_md (s : ℝ) (o : Option (List Bool)) : 0 ≤ optCylWeight s o := by
  cases o with
  | none => simp [optCylWeight]
  | some w => exact Real.rpow_nonneg (by norm_num) _

private theorem prefixList_length_md (k : ℕ) (b : ℕ → Bool) : (prefixList k b).length = k := by
  simp [prefixList]

private theorem prefixList_getElem_md (k : ℕ) (b : ℕ → Bool) (i : ℕ) (hi : i < (prefixList k b).length) :
    (prefixList k b)[i] = b i := by
  simp [prefixList]

private theorem mem_bitCyl_iff_prefixList_md (w : List Bool) (b : ℕ → Bool) :
    b ∈ bitCyl w ↔ prefixList w.length b = w := by
  constructor
  · intro hb
    apply List.ext_getElem
    · exact prefixList_length_md w.length b
    · intro i h1 h2
      rw [prefixList_getElem_md]
      exact hb i h2
  · intro h i hi
    have hget := congrArg (fun l : List Bool => l[i]?) h
    have hi1 : i < (prefixList w.length b).length := by rw [prefixList_length_md]; exact hi
    rw [List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi, prefixList_getElem_md] at hget
    exact Option.some.inj hget

private theorem extendZero_mem_bitCyl_md (w : List Bool) : extendZero w ∈ bitCyl w := by
  intro i hi
  simp [extendZero, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

private theorem prefixList_succ_md (k : ℕ) (b : ℕ → Bool) :
    prefixList (k + 1) b = prefixList k b ++ [b k] := by
  apply List.ext_getElem
  · simp [prefixList]
  · intro i h1 h2
    rw [prefixList_getElem_md]
    have hi : i < k + 1 := by simpa [prefixList] using h1
    by_cases hlt : i < k
    · have hlen : i < (prefixList k b).length := by rw [prefixList_length_md]; exact hlt
      rw [List.getElem_append_left hlen, prefixList_getElem_md]
    · have heq : i = k := by omega
      subst heq
      have hlen : (prefixList i b).length ≤ i := by rw [prefixList_length_md]
      rw [List.getElem_append_right hlen]
      simp [prefixList]

private theorem prefixList_take_md {j k : ℕ} (hjk : j ≤ k) (b : ℕ → Bool) :
    (prefixList k b).take j = prefixList j b := by
  apply List.ext_getElem
  · simp [prefixList, Nat.min_eq_left hjk]
  · intro i h1 h2
    rw [List.getElem_take, prefixList_getElem_md, prefixList_getElem_md]

private theorem bitCyl_subset_of_prefix_md {u v : List Bool} (h : u <+: v) :
    bitCyl v ⊆ bitCyl u := by
  rcases h with ⟨t, rfl⟩
  intro b hb i hi
  have h1 : i < (u ++ t).length := by simp; omega
  have h2 := hb i h1
  rw [List.getElem_append_left hi] at h2
  exact h2

private theorem prefix_of_mem_bitCyl_of_le_md {u v : List Bool} {b : ℕ → Bool}
    (hu : b ∈ bitCyl u) (hv : b ∈ bitCyl v) (hlen : u.length ≤ v.length) : u <+: v := by
  refine ⟨v.drop u.length, ?_⟩
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    by_cases hi : i < u.length
    · rw [List.getElem_append_left hi, ← hu i hi, hv i h2]
    · rw [List.getElem_append_right (not_lt.mp hi), List.getElem_drop]
      congr 1; omega

private theorem isOpen_bitCyl_md (w : List Bool) : IsOpen (bitCyl w) := by
  have heq : bitCyl w = ⋂ (i : Fin w.length), (fun b : ℕ → Bool => b i.val) ⁻¹' {w[i.val]} := by
    ext b
    simp only [bitCyl, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro h i; exact h i.val i.isLt
    · intro h i hi; exact h ⟨i, hi⟩
  rw [heq]
  exact isOpen_iInter_of_finite fun i => isOpen_discrete _ |>.preimage (continuous_apply i.val)

private theorem isClosed_bitCyl_md (w : List Bool) : IsClosed (bitCyl w) := by
  have heq : bitCyl w = ⋂ (i : Fin w.length), (fun b : ℕ → Bool => b i.val) ⁻¹' {w[i.val]} := by
    ext b
    simp only [bitCyl, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro h i; exact h i.val i.isLt
    · intro h i hi; exact h ⟨i, hi⟩
  rw [heq]
  exact isClosed_iInter fun i => isClosed_discrete _ |>.preimage (continuous_apply i.val)

private theorem mem_levelWords_iff_md {k : ℕ} {w : List Bool} :
    w ∈ levelWords k ↔ w.length = k := by
  unfold levelWords
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨f, rfl⟩; simp
  · intro hlen
    refine ⟨fun i : Fin k => w[i.val]'(by omega), ?_⟩
    apply List.ext_getElem
    · simp [hlen]
    · intro i h1 h2; simp

private theorem levelWords_card_md (k : ℕ) : (levelWords k).card = 2 ^ k := by
  unfold levelWords
  rw [Finset.card_image_of_injective _ List.ofFn_injective]
  simp

private theorem levelWords_succ_eq_md (k : ℕ) :
    levelWords (k + 1) =
      (levelWords k).image (fun w => w ++ [false]) ∪ (levelWords k).image (fun w => w ++ [true]) := by
  ext w
  simp only [mem_levelWords_iff_md, Finset.mem_union, Finset.mem_image]
  constructor
  · intro hlen
    have hne : w ≠ [] := by intro h; simp [h] at hlen
    have hdl : w.dropLast.length = k := by rw [List.length_dropLast, hlen]; omega
    have hrec : w.dropLast ++ [w.getLast hne] = w := List.dropLast_append_getLast hne
    cases hl : w.getLast hne
    · left; refine ⟨w.dropLast, hdl, ?_⟩; rw [← hl, hrec]
    · right; refine ⟨w.dropLast, hdl, ?_⟩; rw [← hl, hrec]
  · rintro (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩) <;> simp [hv]

private theorem levelWords_succ_disjoint_md (k : ℕ) :
    Disjoint ((levelWords k).image (fun w => w ++ [false]))
      ((levelWords k).image (fun w => w ++ [true])) := by
  rw [Finset.disjoint_left]
  intro w h1 h2
  rcases Finset.mem_image.mp h1 with ⟨v₁, _, rfl⟩
  rcases Finset.mem_image.mp h2 with ⟨v₂, _, heq⟩
  have hlast := congrArg List.getLast? heq
  simp at hlast

private theorem sum_levelWords_succ_md (k : ℕ) (f : List Bool → ℝ) :
    ∑ w ∈ levelWords (k + 1), f w =
      ∑ w ∈ levelWords k, (f (w ++ [false]) + f (w ++ [true])) := by
  rw [levelWords_succ_eq_md, Finset.sum_union (levelWords_succ_disjoint_md k)]
  have hinj0 : Function.Injective (fun w : List Bool => w ++ [false]) := fun _ _ h => List.append_cancel_right h
  have hinj1 : Function.Injective (fun w : List Bool => w ++ [true]) := fun _ _ h => List.append_cancel_right h
  rw [Finset.sum_image (fun _ _ _ _ h => hinj0 h), Finset.sum_image (fun _ _ _ _ h => hinj1 h),
    ← Finset.sum_add_distrib]

private theorem sum_levelWords_filter_prefix_eq_md (μ : List Bool → ℝ)
    (hadd : ∀ w : List Bool, μ (w ++ [false]) + μ (w ++ [true]) = μ w)
    (u : List Bool) {L : ℕ} (hL : u.length ≤ L) :
    ∑ w ∈ (levelWords L).filter (fun w => u <+: w), μ w = μ u := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hL
  clear hL
  induction d with
  | zero =>
      rw [add_zero]
      have hfilt : (levelWords u.length).filter (fun w => u <+: w) = {u} := by
        ext w
        simp only [Finset.mem_filter, mem_levelWords_iff_md, Finset.mem_singleton]
        constructor
        · rintro ⟨hlen, ⟨t, ht⟩⟩
          have htlen : t.length = 0 := by
            have h1 := congrArg List.length ht
            simp only [List.length_append, hlen] at h1; omega
          have ht0 : t = [] := List.eq_nil_of_length_eq_zero htlen
          rw [ht0, List.append_nil] at ht; exact ht.symm
        · rintro rfl; exact ⟨rfl, List.prefix_refl _⟩
      rw [hfilt, Finset.sum_singleton]
  | succ d ih =>
      rw [← add_assoc]
      have hfilt : (levelWords (u.length + d + 1)).filter (fun w => u <+: w) =
          ((levelWords (u.length + d)).filter (fun v => u <+: v)).image (fun v => v ++ [false]) ∪
          ((levelWords (u.length + d)).filter (fun v => u <+: v)).image (fun v => v ++ [true]) := by
        ext w
        simp only [Finset.mem_filter, mem_levelWords_iff_md, Finset.mem_union, Finset.mem_image]
        constructor
        · rintro ⟨hlen, hpref⟩
          have hne : w ≠ [] := by intro h; simp [h] at hlen
          have hdl : w.dropLast.length = u.length + d := by rw [List.length_dropLast, hlen]; omega
          have hrec : w.dropLast ++ [w.getLast hne] = w := List.dropLast_append_getLast hne
          have hpref_dl : u <+: w.dropLast := by
            rcases hpref with ⟨t, ht⟩
            have htne : t ≠ [] := by
              intro ht0; rw [ht0, List.append_nil] at ht
              have := congrArg List.length ht; omega
            refine ⟨t.dropLast, ?_⟩
            have h1 : (u ++ t).dropLast = u ++ t.dropLast := List.dropLast_append_of_ne_nil htne
            rw [← ht, h1]
          cases hl : w.getLast hne
          · left; exact ⟨w.dropLast, ⟨hdl, hpref_dl⟩, by rw [← hl, hrec]⟩
          · right; exact ⟨w.dropLast, ⟨hdl, hpref_dl⟩, by rw [← hl, hrec]⟩
        · rintro (⟨v, ⟨hvlen, hvpref⟩, rfl⟩ | ⟨v, ⟨hvlen, hvpref⟩, rfl⟩)
          · exact ⟨by simp [hvlen], List.IsPrefix.trans hvpref (List.prefix_append v [false])⟩
          · exact ⟨by simp [hvlen], List.IsPrefix.trans hvpref (List.prefix_append v [true])⟩
      have hdisj : Disjoint
          (((levelWords (u.length + d)).filter (fun v => u <+: v)).image (fun v => v ++ [false]))
          (((levelWords (u.length + d)).filter (fun v => u <+: v)).image (fun v => v ++ [true])) := by
        rw [Finset.disjoint_left]
        intro w h1 h2
        rcases Finset.mem_image.mp h1 with ⟨v₁, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨v₂, _, heq⟩
        have hlast := congrArg List.getLast? heq; simp at hlast
      rw [hfilt, Finset.sum_union hdisj]
      have hinj0 : Function.Injective (fun w : List Bool => w ++ [false]) := fun _ _ h => List.append_cancel_right h
      have hinj1 : Function.Injective (fun w : List Bool => w ++ [true]) := fun _ _ h => List.append_cancel_right h
      rw [Finset.sum_image (fun _ _ _ _ h => hinj0 h), Finset.sum_image (fun _ _ _ _ h => hinj1 h),
        ← Finset.sum_add_distrib]
      simpa only [hadd] using ih

/-! #### Exact Bijection `bitsOfPadic` ↔ `padicOfBits` and `2`-Adic Ball Correspondence -/

private theorem bitsPrefixNat_lt_md (b : ℕ → Bool) (k : ℕ) : bitsPrefixNat b k < 2 ^ k := by
  induction k with
  | zero => simp [bitsPrefixNat]
  | succ k ih =>
      unfold bitsPrefixNat at ih ⊢
      rw [Finset.sum_range_succ, pow_succ]
      cases b k <;> simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, one_mul] <;> omega

private theorem appr_mod_pow_md (z : ℤ_[2]) {j k : ℕ} (hjk : j ≤ k) :
    z.appr k % 2 ^ j = z.appr j := by
  have hdvd1 : (2 : ℤ_[2]) ^ j ∣ (z - (z.appr j : ℤ_[2])) := two_dvd_sub_appr z j
  have hdvd2 : (2 : ℤ_[2]) ^ j ∣ (z - (z.appr k : ℤ_[2])) :=
    dvd_trans (pow_dvd_pow (2 : ℤ_[2]) hjk) (two_dvd_sub_appr z k)
  have hsub : (2 : ℤ_[2]) ^ j ∣ ((z.appr k : ℤ_[2]) - (z.appr j : ℤ_[2])) := by
    have : (z.appr k : ℤ_[2]) - (z.appr j : ℤ_[2]) = (z - (z.appr j : ℤ_[2])) - (z - (z.appr k : ℤ_[2])) := by ring
    rw [this]; exact dvd_sub hdvd1 hdvd2
  rw [two_pow_dvd_iff_toZModPow, map_natCast, map_natCast] at hsub
  have hm := (ZMod.natCast_eq_natCast_iff' (z.appr k) (z.appr j) (2 ^ j)).mp hsub
  rwa [Nat.mod_eq_of_lt (PadicInt.appr_lt z j)] at hm

theorem bitsOfPadic_padicOfBits (b : ℕ → Bool) : bitsOfPadic (padicOfBits b) = b := by
  funext j
  unfold bitsOfPadic
  rw [appr_padicOfBits, bitsPrefixNat, Finset.sum_range_succ]
  have hlt : bitsPrefixNat b j < 2 ^ j := bitsPrefixNat_lt_md b j
  have hdiv : (bitsPrefixNat b j + (if b j = true then 1 else 0) * 2 ^ j) / 2 ^ j =
      if b j = true then 1 else 0 := by
    rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos j), Nat.div_eq_of_lt hlt, zero_add]
  change decide (((bitsPrefixNat b j + (if b j = true then 1 else 0) * 2 ^ j) / 2 ^ j) % 2 = 1) = b j
  rw [hdiv]
  cases b j <;> simp

private theorem bitsPrefixNat_bitsOfPadic_md (z : ℤ_[2]) (k : ℕ) :
    bitsPrefixNat (bitsOfPadic z) k = z.appr k := by
  have hpack := packBits_unpack k (z.appr k) (PadicInt.appr_lt z k)
  unfold bitsPrefixNat
  rw [← Fin.sum_univ_eq_sum_range]
  rw [← hpack]
  unfold packBits
  apply Finset.sum_congr rfl
  intro i _
  have hbit : bitsOfPadic z i.val = decide ((z.appr k / 2 ^ i.val) % 2 = 1) := by
    unfold bitsOfPadic
    have hmod : z.appr k % 2 ^ (i.val + 1) = z.appr (i.val + 1) := appr_mod_pow_md z (Nat.succ_le_of_lt i.isLt)
    have hdiv : (z.appr k / 2 ^ i.val) % 2 = ((z.appr k % 2 ^ (i.val + 1)) / 2 ^ i.val) % 2 := by
      have hdm := (Nat.mod_add_div (z.appr k) (2 ^ (i.val + 1))).symm
      have heq : z.appr k = z.appr k % 2 ^ (i.val + 1) + 2 ^ i.val * (2 * (z.appr k / 2 ^ (i.val + 1))) := by
        calc z.appr k = z.appr k % 2 ^ (i.val + 1) + 2 ^ (i.val + 1) * (z.appr k / 2 ^ (i.val + 1)) := hdm
          _ = z.appr k % 2 ^ (i.val + 1) + 2 ^ i.val * (2 * (z.appr k / 2 ^ (i.val + 1))) := by rw [pow_succ]; ring
      conv_lhs => rw [heq, Nat.add_mul_div_left _ _ (Nat.two_pow_pos i.val)]
      omega
    rw [hdiv, hmod]
  rw [hbit]

theorem padicOfBits_bitsOfPadic (z : ℤ_[2]) : padicOfBits (bitsOfPadic z) = z := by
  by_contra hne
  have hpos : 0 < ‖padicOfBits (bitsOfPadic z) - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hle : ∀ k : ℕ, ‖padicOfBits (bitsOfPadic z) - z‖ ≤ (2 : ℝ) ^ (-(k : ℤ)) := by
    intro k
    rw [norm_sub_le_two_pow_iff, toZModPow_padicOfBits, toZModPow_appr, bitsPrefixNat_bitsOfPadic_md]
  have ⟨k, hk⟩ := exists_nat_gt (1 / ‖padicOfBits (bitsOfPadic z) - z‖)
  have h1 := hle k
  have h2 : (2 : ℝ) ^ (-(k : ℤ)) = 1 / (2 : ℝ) ^ k := by rw [zpow_neg, zpow_natCast, one_div]
  rw [h2] at h1
  have hpow : (k : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast Nat.lt_two_pow_self
  have hlt : 1 / (2 : ℝ) ^ k < ‖padicOfBits (bitsOfPadic z) - z‖ := by
    rw [div_lt_iff₀ (by positivity)]
    have h3 : 1 < (k : ℝ) * ‖padicOfBits (bitsOfPadic z) - z‖ := (div_lt_iff₀ hpos).mp hk
    nlinarith only [h3, hpow, hpos]
  linarith only [h1, hlt]

theorem bitsOfPadic_bijective : Function.Bijective bitsOfPadic :=
  Function.bijective_iff_has_inverse.mpr ⟨padicOfBits, padicOfBits_bitsOfPadic, bitsOfPadic_padicOfBits⟩

theorem padicOfBits_bijective : Function.Bijective padicOfBits :=
  Function.bijective_iff_has_inverse.mpr ⟨bitsOfPadic, bitsOfPadic_padicOfBits, padicOfBits_bitsOfPadic⟩

theorem mem_padicCyl_iff_bitsOfPadic (w : List Bool) (z : ℤ_[2]) :
    z ∈ padicCyl w ↔ bitsOfPadic z ∈ bitCyl w := Iff.rfl

private theorem bitsPrefixNat_eq_iff_prefixList_md (k : ℕ) (b₁ b₂ : ℕ → Bool) :
    bitsPrefixNat b₁ k = bitsPrefixNat b₂ k ↔ prefixList k b₁ = prefixList k b₂ := by
  have hpack : ∀ b : ℕ → Bool, bitsPrefixNat b k = packBits k (fun i : Fin k => b i.val) := by
    intro b; unfold bitsPrefixNat packBits; rw [← Fin.sum_univ_eq_sum_range]
  rw [hpack b₁, hpack b₂]
  constructor
  · intro heq
    have hf := packBits_injective k heq
    apply List.ext_getElem
    · simp [prefixList]
    · intro i h1 h2
      rw [prefixList_getElem_md, prefixList_getElem_md]
      exact congrFun hf ⟨i, by simpa [prefixList] using h1⟩
  · intro hlist
    congr 1; funext i
    have hget := congrArg (fun l : List Bool => l[i.val]?) hlist
    have hi1 : i.val < (prefixList k b₁).length := by rw [prefixList_length_md]; exact i.isLt
    have hi2 : i.val < (prefixList k b₂).length := by rw [prefixList_length_md]; exact i.isLt
    rw [List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2,
      prefixList_getElem_md, prefixList_getElem_md] at hget
    exact Option.some.inj hget

theorem mem_padicCyl_iff_norm (w : List Bool) (z : ℤ_[2]) :
    z ∈ padicCyl w ↔ ‖z - padicOfBits (extendZero w)‖ ≤ (2 : ℝ) ^ (-(w.length : ℤ)) := by
  rw [norm_sub_le_two_pow_iff, toZModPow_appr, toZModPow_padicOfBits]
  have hmod : (z.appr w.length : ZMod (2 ^ w.length)) = (bitsPrefixNat (extendZero w) w.length : ZMod (2 ^ w.length)) ↔
      z.appr w.length = bitsPrefixNat (extendZero w) w.length := by
    constructor
    · intro h
      have hm := (ZMod.natCast_eq_natCast_iff' _ _ _).mp h
      rwa [Nat.mod_eq_of_lt (PadicInt.appr_lt z w.length),
        Nat.mod_eq_of_lt (bitsPrefixNat_lt_md (extendZero w) w.length)] at hm
    · intro h; rw [h]
  rw [hmod, ← bitsPrefixNat_bitsOfPadic_md z w.length, bitsPrefixNat_eq_iff_prefixList_md]
  have hext : prefixList w.length (extendZero w) = w :=
    (mem_bitCyl_iff_prefixList_md w (extendZero w)).mp (extendZero_mem_bitCyl_md w)
  rw [hext, ← mem_bitCyl_iff_prefixList_md, mem_padicCyl_iff_bitsOfPadic]

theorem bitsOfPadic_Phi (x : ℤ_[2]) (j : ℕ) :
    bitsOfPadic (Phi x) j = decide (collatzBit2 x j = 1) := by
  have hPhi_eq : Phi x = padicOfBits (fun i => decide (collatzBit2 x i = 1)) := by
    by_contra hne
    have hpos : 0 < ‖Phi x - padicOfBits (fun i => decide (collatzBit2 x i = 1))‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have hle : ∀ k : ℕ, ‖Phi x - padicOfBits (fun i => decide (collatzBit2 x i = 1))‖ ≤ (2 : ℝ) ^ (-(k : ℤ)) := by
      intro k
      rw [norm_sub_le_two_pow_iff, toZModPow_Phi, toZModPow_padicOfBits]
      congr 1
      unfold phiNat bitsPrefixNat
      apply Finset.sum_congr rfl
      intro i _
      have hb := collatzBit2_le_one x i
      by_cases h1 : collatzBit2 x i = 1
      · simp [h1]
      · have h0 : collatzBit2 x i = 0 := by omega
        simp [h0]
    have ⟨k, hk⟩ := exists_nat_gt (1 / ‖Phi x - padicOfBits (fun i => decide (collatzBit2 x i = 1))‖)
    have h1 := hle k
    rw [zpow_neg, zpow_natCast, ← one_div] at h1
    have hpow : (k : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast Nat.lt_two_pow_self
    have hlt : 1 / (2 : ℝ) ^ k < ‖Phi x - padicOfBits (fun i => decide (collatzBit2 x i = 1))‖ := by
      rw [div_lt_iff₀ (by positivity)]
      have h3 := (div_lt_iff₀ hpos).mp hk
      nlinarith only [h3, hpow, hpos]
    linarith only [h1, hlt]
  rw [hPhi_eq, bitsOfPadic_padicOfBits]

/-! #### Basic Properties of `HasBitHausdorffZero`, `HasBitHausdorffDim`, and `HasTwoAdicHausdorffDim` -/

theorem hasBitHausdorffZero_mono_set {E₁ E₂ : Set (ℕ → Bool)} {s : ℝ}
    (hsub : E₁ ⊆ E₂) (h : HasBitHausdorffZero E₂ s) : HasBitHausdorffZero E₁ s := by
  intro ε hε M
  rcases h ε hε M with ⟨c, hM, hcov, hsum⟩
  exact ⟨c, hM, fun b hb => hcov b (hsub hb), hsum⟩

theorem hasBitHausdorffZero_mono_dim {E : Set (ℕ → Bool)} {s₁ s₂ : ℝ}
    (hle : s₁ ≤ s₂) (h : HasBitHausdorffZero E s₁) : HasBitHausdorffZero E s₂ := by
  intro ε hε M
  rcases h ε hε M with ⟨c, hM, hcov, hsum⟩
  refine ⟨c, hM, hcov, fun N => le_trans (Finset.sum_le_sum fun i _ => ?_) (hsum N)⟩
  cases hci : c i with
  | none => simp [optCylWeight]
  | some w =>
      simp only [optCylWeight]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      have hlen : (0 : ℝ) ≤ (w.length : ℝ) := Nat.cast_nonneg _
      nlinarith only [hle, hlen]

theorem hasBitHausdorffZero_iUnion {E : ℕ → Set (ℕ → Bool)} {s : ℝ}
    (h : ∀ m : ℕ, HasBitHausdorffZero (E m) s) : HasBitHausdorffZero (⋃ m, E m) s := by
  intro ε hε M
  have hex : ∀ m : ℕ, ∃ c : ℕ → Option (List Bool),
      (∀ i w, c i = some w → M ≤ w.length) ∧
      (∀ b ∈ E m, ∃ i w, c i = some w ∧ b ∈ bitCyl w) ∧
      (∀ N : ℕ, ∑ i ∈ Finset.range N, optCylWeight s (c i) ≤ ε / (2 : ℝ) ^ (m + 1)) :=
    fun m => h m (ε / (2 : ℝ) ^ (m + 1)) (by positivity) M
  choose c hcM hccov hcsum using hex
  refine ⟨fun k => c (Nat.unpair k).1 (Nat.unpair k).2,
    fun k w hw => hcM _ _ w hw, ?_, ?_⟩
  · intro b hb
    rcases Set.mem_iUnion.mp hb with ⟨m, hbm⟩
    rcases hccov m b hbm with ⟨i, w, hci, hbw⟩
    exact ⟨Nat.pair m i, w, by simpa only [Nat.unpair_pair] using hci, hbw⟩
  · intro N
    have hsub : Finset.range N ⊆
        ((Finset.range N ×ˢ Finset.range N).image (fun p : ℕ × ℕ => Nat.pair p.1 p.2)) := by
      intro k hk
      have hkN : k < N := Finset.mem_range.mp hk
      rw [Finset.mem_image]
      refine ⟨Nat.unpair k, Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_, Finset.mem_range.mpr ?_⟩,
        Nat.pair_unpair k⟩
      · exact lt_of_le_of_lt (Nat.unpair_left_le k) hkN
      · exact lt_of_le_of_lt (Nat.unpair_right_le k) hkN
    have hle1 : ∑ k ∈ Finset.range N, optCylWeight s (c (Nat.unpair k).1 (Nat.unpair k).2) ≤
        ∑ k ∈ (Finset.range N ×ˢ Finset.range N).image (fun p : ℕ × ℕ => Nat.pair p.1 p.2),
          optCylWeight s (c (Nat.unpair k).1 (Nat.unpair k).2) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => optCylWeight_nonneg_md s _)
    have hinj : Function.Injective (fun p : ℕ × ℕ => Nat.pair p.1 p.2) := by
      intro p₁ p₂ heq
      have h1 := congrArg Nat.unpair heq
      simpa only [Nat.unpair_pair] using h1
    rw [Finset.sum_image (fun _ _ _ _ h => hinj h), Finset.sum_product] at hle1
    have hle2 : ∑ m ∈ Finset.range N, ∑ i ∈ Finset.range N,
          optCylWeight s (c (Nat.unpair (Nat.pair m i)).1 (Nat.unpair (Nat.pair m i)).2) ≤
        ∑ m ∈ Finset.range N, ε / (2 : ℝ) ^ (m + 1) := by
      apply Finset.sum_le_sum; intro m _
      simpa only [Nat.unpair_pair] using hcsum m N
    have hgeom : ∑ m ∈ Finset.range N, (1 / 2 : ℝ) ^ (m + 1) ≤ 1 := by
      have hsum : ∀ M : ℕ, ∑ m ∈ Finset.range M, (1 / 2 : ℝ) ^ (m + 1) = 1 - (1 / 2 : ℝ) ^ M := by
        intro M
        induction M with
        | zero => simp
        | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
      linarith only [hsum N, pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) N]
    have hrew : ∑ m ∈ Finset.range N, ε / (2 : ℝ) ^ (m + 1) =
        ε * ∑ m ∈ Finset.range N, (1 / 2 : ℝ) ^ (m + 1) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro m _
      rw [one_div_pow, div_eq_mul_inv, one_div]
    exact le_trans hle1 (le_trans hle2 (by rw [hrew]; nlinarith only [hgeom, hε]))

theorem hasBitHausdorffDim_unique {E : Set (ℕ → Bool)} {d₁ d₂ : ℝ}
    (h1 : HasBitHausdorffDim E d₁) (h2 : HasBitHausdorffDim E d₂) : d₁ = d₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact h2.2 ((d₁ + d₂) / 2) (by linarith) (h1.1 ((d₁ + d₂) / 2) (by linarith))
  · exact h1.2 ((d₁ + d₂) / 2) (by linarith) (h2.1 ((d₁ + d₂) / 2) (by linarith))

theorem hasBitHausdorffDimLower_zero_of_nonempty {E : Set (ℕ → Bool)} (hne : E.Nonempty) :
    HasBitHausdorffDimLower E 0 := by
  intro s hs hzero
  rcases hne with ⟨b, hb⟩
  rcases hzero (1 / 2) (by norm_num) 0 with ⟨c, _, hcov, hsum⟩
  rcases hcov b hb with ⟨i, w, hci, _⟩
  have h1 := hsum (i + 1)
  have hterm : (1 : ℝ) ≤ optCylWeight s (c i) := by
    rw [hci]; simp only [optCylWeight]
    have hexp : (0 : ℝ) ≤ -s * (w.length : ℝ) := mul_nonneg (by linarith only [hs]) (Nat.cast_nonneg _)
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp
  have hle : optCylWeight s (c i) ≤ ∑ j ∈ Finset.range (i + 1), optCylWeight s (c j) :=
    Finset.single_le_sum (fun j _ => optCylWeight_nonneg_md s _) (Finset.mem_range.mpr (Nat.lt_succ_self i))
  linarith only [hterm, hle, h1]

private theorem hasBitHausdorffZero_of_finset_cover_md {E : Set (ℕ → Bool)} {s : ℝ}
    (hfin : ∀ ε : ℝ, 0 < ε → ∀ M : ℕ, ∃ S : Finset (List Bool),
      (∀ w ∈ S, M ≤ w.length) ∧
      (∀ b ∈ E, ∃ w ∈ S, b ∈ bitCyl w) ∧
      (∑ w ∈ S, (2 : ℝ) ^ (-s * (w.length : ℝ)) ≤ ε)) :
    HasBitHausdorffZero E s := by
  intro ε hε M
  rcases hfin ε hε M with ⟨S, hM, hcov, hsum⟩
  let L := S.toList
  refine ⟨fun i => L[i]?, ?_, ?_, ?_⟩
  · intro i w hci
    have hwL : w ∈ L := List.mem_of_getElem? hci
    exact hM w (Finset.mem_toList.mp hwL)
  · intro b hb
    rcases hcov b hb with ⟨w, hwS, hbw⟩
    rcases List.getElem_of_mem (Finset.mem_toList.mpr hwS) with ⟨i, hi, rfl⟩
    exact ⟨i, L[i], List.getElem?_eq_getElem hi, hbw⟩
  · intro N
    have hsplit : ∑ i ∈ Finset.range N, optCylWeight s (L[i]?) ≤
        ∑ i ∈ Finset.range L.length, optCylWeight s (L[i]?) := by
      by_cases hle : N ≤ L.length
      · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hle) (fun _ _ _ => optCylWeight_nonneg_md s _)
      · have hgt : L.length ≤ N := by omega
        have hsub : ∑ i ∈ Finset.range N, optCylWeight s (L[i]?) =
            ∑ i ∈ Finset.range L.length, optCylWeight s (L[i]?) := by
          symm
          apply Finset.sum_subset (Finset.range_mono hgt)
          intro i _ hi
          have hge : L.length ≤ i := by simpa [Finset.mem_range] using hi
          rw [List.getElem?_eq_none hge]; rfl
        rw [hsub]
    have heqL : ∑ i ∈ Finset.range L.length, optCylWeight s (L[i]?) =
        ∑ w ∈ S, (2 : ℝ) ^ (-s * (w.length : ℝ)) := by
      refine Finset.sum_bij (fun i hi => L[i]'(Finset.mem_range.mp hi)) ?_ ?_ ?_ ?_
      · intro i hi; exact Finset.mem_toList.mp (List.getElem_mem (Finset.mem_range.mp hi))
      · intro i₁ hi₁ i₂ hi₂ heq
        have hnd : L.Nodup := Finset.nodup_toList S
        exact (List.Nodup.getElem_inj_iff hnd).mp heq
      · intro w hw
        rcases List.getElem_of_mem (Finset.mem_toList.mpr hw) with ⟨i, hi, rfl⟩
        exact ⟨i, Finset.mem_range.mpr hi, rfl⟩
      · intro i hi
        rw [List.getElem?_eq_getElem (Finset.mem_range.mp hi)]; rfl
    exact le_trans hsplit (heqL.le.trans hsum)

theorem hasBitHausdorffDimUpper_of_levelCount {E : Set (ℕ → Bool)} {d : ℝ}
    (hcnt : ∃ C : ℝ, 0 < C ∧ ∃ K₀ : ℕ, ∀ k : ℕ, K₀ ≤ k →
      (((levelWords k).filter (fun w => (bitCyl w ∩ E).Nonempty)).card : ℝ) ≤
        C * ((k : ℝ) + 1) * (2 : ℝ) ^ ((k : ℝ) * d)) :
    HasBitHausdorffDimUpper E d := by
  rcases hcnt with ⟨C, hC, K₀, hK₀⟩
  intro s hs
  apply hasBitHausdorffZero_of_finset_cover_md
  intro ε hε M
  have hgap : 0 < s - d := by linarith only [hs]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set a : ℝ := (s - d) * Real.log 2
  have ha : 0 < a := mul_pos hgap hlog2
  set k : ℕ := max (max K₀ M) (max 1 (⌈4 * C / (a ^ 2 * ε)⌉₊ + 1))
  have hk_K₀ : K₀ ≤ k := le_trans (le_max_left _ _) (le_max_left _ _)
  have hk_M : M ≤ k := le_trans (le_max_right _ _) (le_max_left _ _)
  have hk_1 : 1 ≤ k := le_trans (le_max_left _ _) (le_max_right _ _)
  have hk_big : 4 * C / (a ^ 2 * ε) ≤ (k : ℝ) := by
    have h1 : ⌈4 * C / (a ^ 2 * ε)⌉₊ ≤ k :=
      le_trans (by omega : ⌈4 * C / (a ^ 2 * ε)⌉₊ ≤ ⌈4 * C / (a ^ 2 * ε)⌉₊ + 1)
        (le_trans (le_max_right _ _) (le_max_right _ _))
    exact le_trans (Nat.le_ceil _) (Nat.cast_le.mpr h1)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_1
  set S : Finset (List Bool) := (levelWords k).filter (fun w => (bitCyl w ∩ E).Nonempty)
  refine ⟨S, ?_, ?_, ?_⟩
  · intro w hw
    have hlen : w.length = k := mem_levelWords_iff_md.mp (Finset.mem_filter.mp hw).1
    omega
  · intro b hb
    refine ⟨prefixList k b, Finset.mem_filter.mpr ⟨mem_levelWords_iff_md.mpr (prefixList_length_md k b), ?_⟩, ?_⟩
    · exact ⟨b, (mem_bitCyl_iff_prefixList_md _ b).mpr (by rw [prefixList_length_md]), hb⟩
    · exact (mem_bitCyl_iff_prefixList_md _ b).mpr (by rw [prefixList_length_md])
  · have hsum_eq : ∑ w ∈ S, (2 : ℝ) ^ (-s * (w.length : ℝ)) = (S.card : ℝ) * (2 : ℝ) ^ (-s * (k : ℝ)) := by
      have hcongr : ∑ w ∈ S, (2 : ℝ) ^ (-s * (w.length : ℝ)) = ∑ _w ∈ S, (2 : ℝ) ^ (-s * (k : ℝ)) := by
        apply Finset.sum_congr rfl; intro w hw
        rw [mem_levelWords_iff_md.mp (Finset.mem_filter.mp hw).1]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    rw [hsum_eq]
    have h1 := hK₀ k hk_K₀
    have hmul := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-s * (k : ℝ)))
    have hpow_comb : (2 : ℝ) ^ ((k : ℝ) * d) * (2 : ℝ) ^ (-s * (k : ℝ)) = Real.exp (-(a * (k : ℝ))) := by
      rw [← Real.rpow_add two_pos, Real.rpow_def_of_pos two_pos]
      congr 1; dsimp only [a]; ring
    rw [mul_assoc, hpow_comb] at hmul
    have hexp_ge : (a * (k : ℝ)) ^ 2 / 2 ≤ Real.exp (a * (k : ℝ)) := by
      have h2 := Real.sum_le_exp_of_nonneg (show 0 ≤ a * (k : ℝ) by positivity) 3
      simp [Finset.sum_range_succ, Nat.factorial] at h2
      linarith only [h2, mul_nonneg (le_of_lt ha) (le_of_lt hk_pos)]
    have hexp_le : Real.exp (-(a * (k : ℝ))) ≤ 2 / (a ^ 2 * (k : ℝ) ^ 2) := by
      rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
      have hrew : (a * (k : ℝ)) ^ 2 ≤ 2 * Real.exp (a * (k : ℝ)) := by linarith only [hexp_ge]
      linarith only [hrew, show (a * (k : ℝ)) ^ 2 = a ^ 2 * (k : ℝ) ^ 2 by ring]
    have hstep1 : C * ((k : ℝ) + 1) * Real.exp (-(a * (k : ℝ))) ≤ 4 * C / (a ^ 2 * (k : ℝ)) := by
      have hmul2 := mul_le_mul_of_nonneg_left hexp_le (show 0 ≤ C * ((k : ℝ) + 1) by positivity)
      have hk1_le : (k : ℝ) + 1 ≤ 2 * (k : ℝ) := by linarith [show (1 : ℝ) ≤ (k : ℝ) from by exact_mod_cast hk_1]
      have hstep : C * ((k : ℝ) + 1) * (2 / (a ^ 2 * (k : ℝ) ^ 2)) ≤ C * (2 * (k : ℝ)) * (2 / (a ^ 2 * (k : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk1_le (le_of_lt hC)) (by positivity)
      have heq : C * (2 * (k : ℝ)) * (2 / (a ^ 2 * (k : ℝ) ^ 2)) = 4 * C / (a ^ 2 * (k : ℝ)) := by
        field_simp [ne_of_gt ha, ne_of_gt hk_pos]; ring
      linarith only [hmul2, hstep, heq]
    have hstep2 : 4 * C / (a ^ 2 * (k : ℝ)) ≤ ε := by
      rw [div_le_iff₀ (by positivity)]
      have h2 := (div_le_iff₀ (by positivity : 0 < a ^ 2 * ε)).mp hk_big
      linarith only [h2, show (k : ℝ) * (a ^ 2 * ε) = ε * (a ^ 2 * (k : ℝ)) by ring]
    linarith only [hmul, hstep1, hstep2]

theorem hasBitHausdorffDimUpper_one (E : Set (ℕ → Bool)) : HasBitHausdorffDimUpper E 1 := by
  apply hasBitHausdorffDimUpper_of_levelCount
  refine ⟨1, one_pos, 0, fun k _ => ?_⟩
  have hcard : ((levelWords k).filter (fun w => (bitCyl w ∩ E).Nonempty)).card ≤ 2 ^ k := by
    rw [← levelWords_card_md k]; exact Finset.card_filter_le _ _
  have h1 : (((levelWords k).filter (fun w => (bitCyl w ∩ E).Nonempty)).card : ℝ) ≤ (2 : ℝ) ^ k := by
    exact_mod_cast hcard
  rw [mul_one, Real.rpow_natCast]
  have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  nlinarith only [h1, hk1, pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) k]

/-! #### Exact Transfer Between `ℕ → Bool`, `ℤ_[2]`, and Arbitrary `2`-Adic Isometries (`Phi`) -/

theorem hasTwoAdicHausdorffZero_image_padicOfBits (E : Set (ℕ → Bool)) (s : ℝ) :
    HasTwoAdicHausdorffZero (padicOfBits '' E) s ↔ HasBitHausdorffZero E s := by
  constructor <;> intro h ε hε M <;> rcases h ε hε M with ⟨c, hM, hcov, hsum⟩ <;> refine ⟨c, hM, ?_, hsum⟩
  · intro b hb
    rcases hcov (padicOfBits b) ⟨b, hb, rfl⟩ with ⟨i, w, hci, hcyl⟩
    rw [mem_padicCyl_iff_bitsOfPadic, bitsOfPadic_padicOfBits] at hcyl
    exact ⟨i, w, hci, hcyl⟩
  · rintro z ⟨b, hb, rfl⟩
    rcases hcov b hb with ⟨i, w, hci, hcyl⟩
    exact ⟨i, w, hci, by rwa [mem_padicCyl_iff_bitsOfPadic, bitsOfPadic_padicOfBits]⟩

theorem hasTwoAdicHausdorffDimUpper_image_padicOfBits (E : Set (ℕ → Bool)) (d : ℝ) :
    HasTwoAdicHausdorffDimUpper (padicOfBits '' E) d ↔ HasBitHausdorffDimUpper E d := by
  simp only [HasTwoAdicHausdorffDimUpper, HasBitHausdorffDimUpper, hasTwoAdicHausdorffZero_image_padicOfBits]

theorem hasTwoAdicHausdorffDimLower_image_padicOfBits (E : Set (ℕ → Bool)) (d : ℝ) :
    HasTwoAdicHausdorffDimLower (padicOfBits '' E) d ↔ HasBitHausdorffDimLower E d := by
  simp only [HasTwoAdicHausdorffDimLower, HasBitHausdorffDimLower, hasTwoAdicHausdorffZero_image_padicOfBits]

theorem hasTwoAdicHausdorffDim_image_padicOfBits (E : Set (ℕ → Bool)) (d : ℝ) :
    HasTwoAdicHausdorffDim (padicOfBits '' E) d ↔ HasBitHausdorffDim E d := by
  simp only [HasTwoAdicHausdorffDim, HasBitHausdorffDim,
    hasTwoAdicHausdorffDimUpper_image_padicOfBits, hasTwoAdicHausdorffDimLower_image_padicOfBits]

theorem hasTwoAdicHausdorffDim_unique {E : Set ℤ_[2]} {d₁ d₂ : ℝ}
    (h1 : HasTwoAdicHausdorffDim E d₁) (h2 : HasTwoAdicHausdorffDim E d₂) : d₁ = d₂ := by
  have hE : E = padicOfBits '' (bitsOfPadic '' E) := by
    ext z; simp only [Set.mem_image]
    constructor
    · intro hz; exact ⟨bitsOfPadic z, ⟨z, hz, rfl⟩, padicOfBits_bitsOfPadic z⟩
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; rwa [padicOfBits_bitsOfPadic]
  rw [hE, hasTwoAdicHausdorffDim_image_padicOfBits] at h1 h2
  exact hasBitHausdorffDim_unique h1 h2

private theorem padicCyl_image_of_isometry_md {f : ℤ_[2] → ℤ_[2]} (hiso : Isometry f)
    (w : List Bool) (z : ℤ_[2]) :
    z ∈ padicCyl w ↔ f z ∈ padicCyl (prefixList w.length (bitsOfPadic (f (padicOfBits (extendZero w))))) := by
  set z₀ : ℤ_[2] := padicOfBits (extendZero w)
  set w' : List Bool := prefixList w.length (bitsOfPadic (f z₀))
  have hw'_len : w'.length = w.length := prefixList_length_md w.length _
  rw [mem_padicCyl_iff_norm w z, mem_padicCyl_iff_norm w' (f z), hw'_len]
  have hcenter : ‖f z - padicOfBits (extendZero w')‖ ≤ (2 : ℝ) ^ (-(w.length : ℤ)) ↔
      ‖f z - f z₀‖ ≤ (2 : ℝ) ^ (-(w.length : ℤ)) := by
    rw [norm_sub_le_two_pow_iff, norm_sub_le_two_pow_iff, toZModPow_padicOfBits, toZModPow_appr, toZModPow_appr]
    have hpref : bitsPrefixNat (extendZero w') w.length = (f z₀).appr w.length := by
      rw [← bitsPrefixNat_bitsOfPadic_md (f z₀) w.length, bitsPrefixNat_eq_iff_prefixList_md]
      have h1 : prefixList w'.length (extendZero w') = w' :=
        (mem_bitCyl_iff_prefixList_md w' (extendZero w')).mp (extendZero_mem_bitCyl_md w')
      rwa [hw'_len] at h1
    rw [hpref]
  rw [hcenter]
  have hdist : ‖f z - f z₀‖ = ‖z - z₀‖ := by
    simpa only [dist_eq_norm] using hiso.dist_eq z z₀
  rw [hdist]

/-- **Exact `2`-Adic Isometry Invariance of Hausdorff Zero-Measure**:
any bijective `2`-adic isometry `f : ℤ_[2] → ℤ_[2]` (in particular `Phi` and `Psi`) preserves
`HasTwoAdicHausdorffZero` verbatim. -/
theorem twoAdicHausdorffZero_isometry {f : ℤ_[2] → ℤ_[2]} (hiso : Isometry f)
    (hbij : Function.Bijective f) (E : Set ℤ_[2]) (s : ℝ) :
    HasTwoAdicHausdorffZero (f '' E) s ↔ HasTwoAdicHausdorffZero E s := by
  have hiso_inv : ∀ (g : ℤ_[2] → ℤ_[2]), Isometry g →
      ∀ (A : Set ℤ_[2]), HasTwoAdicHausdorffZero A s → HasTwoAdicHausdorffZero (g '' A) s := by
    intro g hg A hA ε hε M
    rcases hA ε hε M with ⟨c, hM, hcov, hsum⟩
    let mapOpt : Option (List Bool) → Option (List Bool)
      | none => none
      | some w => some (prefixList w.length (bitsOfPadic (g (padicOfBits (extendZero w)))))
    refine ⟨fun i => mapOpt (c i), ?_, ?_, ?_⟩
    · intro i w' hw'
      cases hci : c i with
      | none => simp [mapOpt, hci] at hw'
      | some w =>
          simp only [mapOpt, hci, Option.some.injEq] at hw'
          rw [← hw', prefixList_length_md]; exact hM i w hci
    · rintro y ⟨z, hz, rfl⟩
      rcases hcov z hz with ⟨i, w, hci, hcyl⟩
      refine ⟨i, prefixList w.length (bitsOfPadic (g (padicOfBits (extendZero w)))), ?_, ?_⟩
      · simp [mapOpt, hci]
      · exact (padicCyl_image_of_isometry_md hg w z).mp hcyl
    · intro N
      have hweq : ∀ i, optCylWeight s (mapOpt (c i)) = optCylWeight s (c i) := by
        intro i; cases hci : c i with
        | none => rfl
        | some w => simp [mapOpt, optCylWeight, prefixList_length_md]
      simpa only [hweq] using hsum N
  constructor
  · intro h
    let e := Equiv.ofBijective f hbij
    have he_inv : Isometry e.symm := by
      rw [isometry_iff_dist_eq]
      intro x y
      have h1 := hiso.dist_eq (e.symm x) (e.symm y)
      change dist (e (e.symm x)) (e (e.symm y)) = dist (e.symm x) (e.symm y) at h1
      simp only [Equiv.apply_symm_apply] at h1
      exact h1.symm
    have hEeq : E = e.symm '' (f '' E) := by
      ext z; simp only [Set.mem_image]
      constructor
      · intro hz; exact ⟨f z, ⟨z, hz, rfl⟩, e.symm_apply_apply z⟩
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; change e.symm (e y) ∈ E; rwa [e.symm_apply_apply]
    rw [hEeq]; exact hiso_inv e.symm he_inv (f '' E) h
  · exact hiso_inv f hiso E

/-- **Exact `2`-Adic Isometry Invariance of Hausdorff Dimension**:
any bijective `2`-adic isometry `f : ℤ_[2] → ℤ_[2]` preserves `HasTwoAdicHausdorffDim`. -/
theorem twoAdicHausdorffDim_isometry {f : ℤ_[2] → ℤ_[2]} (hiso : Isometry f)
    (hbij : Function.Bijective f) (E : Set ℤ_[2]) (d : ℝ) :
    HasTwoAdicHausdorffDim (f '' E) d ↔ HasTwoAdicHausdorffDim E d := by
  simp only [HasTwoAdicHausdorffDim, HasTwoAdicHausdorffDimUpper, HasTwoAdicHausdorffDimLower,
    twoAdicHausdorffZero_isometry hiso hbij]

theorem padicCoverCount_isometry {f : ℤ_[2] → ℤ_[2]} (hiso : Isometry f)
    (E : Set ℤ_[2]) (k : ℕ) :
    padicCoverCount (f '' E) k = padicCoverCount E k := by
  unfold padicCoverCount
  have hnorm_iff : ∀ x y : ℤ_[2], (f x).appr k = (f y).appr k ↔ x.appr k = y.appr k := by
    intro x y
    have h1 : x.appr k = y.appr k ↔ ‖x - y‖ ≤ (2 : ℝ) ^ (-(k : ℤ)) := by
      rw [norm_sub_le_two_pow_iff, toZModPow_appr, toZModPow_appr]
      constructor
      · intro h; rw [h]
      · intro h
        have hm := (ZMod.natCast_eq_natCast_iff' _ _ _).mp h
        rwa [Nat.mod_eq_of_lt (PadicInt.appr_lt x k), Nat.mod_eq_of_lt (PadicInt.appr_lt y k)] at hm
    have h2 : (f x).appr k = (f y).appr k ↔ ‖f x - f y‖ ≤ (2 : ℝ) ^ (-(k : ℤ)) := by
      rw [norm_sub_le_two_pow_iff, toZModPow_appr, toZModPow_appr]
      constructor
      · intro h; rw [h]
      · intro h
        have hm := (ZMod.natCast_eq_natCast_iff' _ _ _).mp h
        rwa [Nat.mod_eq_of_lt (PadicInt.appr_lt (f x) k), Nat.mod_eq_of_lt (PadicInt.appr_lt (f y) k)] at hm
    rw [h1, h2]
    have hd : ‖f x - f y‖ = ‖x - y‖ := by simpa only [dist_eq_norm] using hiso.dist_eq x y
    rw [hd]
  symm
  refine Finset.card_bij (fun (r : Fin (2 ^ k)) _ => ⟨(f (r.val : ℤ_[2])).appr k, PadicInt.appr_lt _ k⟩) ?_ ?_ ?_
  · intro r hr
    rcases (Finset.mem_filter.mp hr).2 with ⟨z, hz, hzr⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨f z, ⟨z, hz, rfl⟩, ?_⟩⟩
    have hrz : (r.val : ℤ_[2]).appr k = z.appr k := by
      rw [hzr]
      have h1 : ((r.val : ℤ_[2]).appr k : ZMod (2 ^ k)) = (r.val : ZMod (2 ^ k)) := by
        rw [← toZModPow_appr, map_natCast]
      have hm := (ZMod.natCast_eq_natCast_iff' _ _ _).mp h1
      rwa [Nat.mod_eq_of_lt (PadicInt.appr_lt _ k), Nat.mod_eq_of_lt r.isLt] at hm
    exact ((hnorm_iff z (r.val : ℤ_[2])).mpr hrz.symm)
  · intro r₁ _ r₂ _ heq
    have hval : (f (r₁.val : ℤ_[2])).appr k = (f (r₂.val : ℤ_[2])).appr k := congrArg Fin.val heq
    have h1 := (hnorm_iff (r₁.val : ℤ_[2]) (r₂.val : ℤ_[2])).mp hval
    have happr : ∀ r : Fin (2 ^ k), (r.val : ℤ_[2]).appr k = r.val := by
      intro r
      have h := (ZMod.natCast_eq_natCast_iff' _ _ _).mp (by rw [← toZModPow_appr, map_natCast] :
        ((r.val : ℤ_[2]).appr k : ZMod (2 ^ k)) = (r.val : ZMod (2 ^ k)))
      rwa [Nat.mod_eq_of_lt (PadicInt.appr_lt _ k), Nat.mod_eq_of_lt r.isLt] at h
    rw [happr r₁, happr r₂] at h1
    exact Fin.ext h1
  · intro r' hr'
    rcases (Finset.mem_filter.mp hr').2 with ⟨y, ⟨z, hz, rfl⟩, hyr'⟩
    refine ⟨⟨z.appr k, PadicInt.appr_lt z k⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨z, hz, rfl⟩⟩, Fin.ext ?_⟩
    have happr : ((z.appr k : ℕ) : ℤ_[2]).appr k = z.appr k := by
      have h := (ZMod.natCast_eq_natCast_iff' _ _ _).mp (by rw [← toZModPow_appr, map_natCast] :
        (((z.appr k : ℕ) : ℤ_[2]).appr k : ZMod (2 ^ k)) = (z.appr k : ZMod (2 ^ k)))
      rwa [Nat.mod_eq_of_lt (PadicInt.appr_lt _ k), Nat.mod_eq_of_lt (PadicInt.appr_lt z k)] at h
    have hfeq := (hnorm_iff ((z.appr k : ℕ) : ℤ_[2]) z).mpr happr
    exact hfeq.trans hyr'

/-- **Exact `2`-Adic Isometry Invariance of Box-Counting Dimension**. -/
theorem twoAdicBoxDim_isometry {f : ℤ_[2] → ℤ_[2]} (hiso : Isometry f)
    (E : Set ℤ_[2]) (d : ℝ) :
    HasTwoAdicBoxDim (f '' E) d ↔ HasTwoAdicBoxDim E d := by
  unfold HasTwoAdicBoxDim
  simp only [padicCoverCount_isometry hiso]

/-- Exact transfer of `2`-adic Hausdorff dimension across the Bernstein–Lagarias conjugacy `Phi`. -/
theorem twoAdicHausdorffDim_preimage_Phi (E : Set ℤ_[2]) (d : ℝ) :
    HasTwoAdicHausdorffDim (Phi ⁻¹' E) d ↔ HasTwoAdicHausdorffDim E d := by
  have hEq : Phi '' (Phi ⁻¹' E) = E := Set.image_preimage_eq E Phi_bijective.2
  conv_rhs => rw [← hEq]
  exact (twoAdicHausdorffDim_isometry isometry_Phi Phi_bijective (Phi ⁻¹' E) d).symm

/-- Exact transfer of `2`-adic box-counting dimension across the Bernstein–Lagarias conjugacy `Phi`. -/
theorem twoAdicBoxDim_preimage_Phi (E : Set ℤ_[2]) (d : ℝ) :
    HasTwoAdicBoxDim (Phi ⁻¹' E) d ↔ HasTwoAdicBoxDim E d := by
  have hEq : Phi '' (Phi ⁻¹' E) = E := Set.image_preimage_eq E Phi_bijective.2
  conv_rhs => rw [← hEq]
  exact (twoAdicBoxDim_isometry isometry_Phi (Phi ⁻¹' E) d).symm

theorem padicCoverCount_image_padicOfBits (E : Set (ℕ → Bool)) (k : ℕ) :
    padicCoverCount (padicOfBits '' E) k =
      ((levelWords k).filter (fun w => (bitCyl w ∩ E).Nonempty)).card := by
  unfold padicCoverCount
  symm
  refine Finset.card_bij
    (fun (w : List Bool) (hw : w ∈ (levelWords k).filter (fun w => (bitCyl w ∩ E).Nonempty)) =>
      ⟨bitsPrefixNat (extendZero w) k, bitsPrefixNat_lt_md (extendZero w) k⟩) ?_ ?_ ?_
  · intro w hw
    have hwlen : w.length = k := mem_levelWords_iff_md.mp (Finset.mem_filter.mp hw).1
    rcases (Finset.mem_filter.mp hw).2 with ⟨b, hbcyl, hbE⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨padicOfBits b, ⟨b, hbE, rfl⟩, ?_⟩⟩
    rw [appr_padicOfBits, bitsPrefixNat_eq_iff_prefixList_md]
    have h1 : prefixList k b = w := by rw [← hwlen]; exact (mem_bitCyl_iff_prefixList_md w b).mp hbcyl
    have h2 : prefixList k (extendZero w) = w := by
      rw [← hwlen]; exact (mem_bitCyl_iff_prefixList_md w (extendZero w)).mp (extendZero_mem_bitCyl_md w)
    rw [h1, h2]
  · intro w₁ hw₁ w₂ hw₂ heq
    have hlen1 : w₁.length = k := mem_levelWords_iff_md.mp (Finset.mem_filter.mp hw₁).1
    have hlen2 : w₂.length = k := mem_levelWords_iff_md.mp (Finset.mem_filter.mp hw₂).1
    have hval : bitsPrefixNat (extendZero w₁) k = bitsPrefixNat (extendZero w₂) k := congrArg Fin.val heq
    rw [bitsPrefixNat_eq_iff_prefixList_md] at hval
    have h1 : prefixList k (extendZero w₁) = w₁ := by
      rw [← hlen1]; exact (mem_bitCyl_iff_prefixList_md w₁ (extendZero w₁)).mp (extendZero_mem_bitCyl_md w₁)
    have h2 : prefixList k (extendZero w₂) = w₂ := by
      rw [← hlen2]; exact (mem_bitCyl_iff_prefixList_md w₂ (extendZero w₂)).mp (extendZero_mem_bitCyl_md w₂)
    rw [← h1, ← h2, hval]
  · intro r hr
    rcases (Finset.mem_filter.mp hr).2 with ⟨_, ⟨b, hbE, rfl⟩, hbr⟩
    refine ⟨prefixList k b, Finset.mem_filter.mpr ⟨mem_levelWords_iff_md.mpr (prefixList_length_md k b),
      ⟨b, (mem_bitCyl_iff_prefixList_md _ b).mpr (by rw [prefixList_length_md]), hbE⟩⟩, Fin.ext ?_⟩
    rw [appr_padicOfBits] at hbr
    rw [← hbr, bitsPrefixNat_eq_iff_prefixList_md]
    have h1 : prefixList (prefixList k b).length (extendZero (prefixList k b)) = prefixList k b :=
      (mem_bitCyl_iff_prefixList_md _ _).mp (extendZero_mem_bitCyl_md _)
    rwa [prefixList_length_md] at h1

/-! #### Unified Zero-Measure-Theoretic Compact Mass-Distribution Principle -/

theorem isClosed_treeSet (good : List Bool → Prop) : IsClosed (treeSet good) := by
  have heq : treeSet good = ⋂ k : ℕ, {b : ℕ → Bool | good (prefixList k b)} := by
    ext b; simp [treeSet]
  rw [heq]
  refine isClosed_iInter fun k => ?_
  have hfin : {b : ℕ → Bool | good (prefixList k b)} =
      ⋃ w ∈ (levelWords k).filter good, bitCyl w := by
    ext b
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, mem_levelWords_iff_md]
    constructor
    · intro hg
      refine ⟨prefixList k b, ⟨prefixList_length_md k b, hg⟩, ?_⟩
      exact (mem_bitCyl_iff_prefixList_md _ b).mpr (by rw [prefixList_length_md])
    · rintro ⟨w, ⟨hlen, hgw⟩, hbcyl⟩
      have hpw : prefixList k b = w := by rw [← hlen]; exact (mem_bitCyl_iff_prefixList_md w b).mp hbcyl
      rwa [hpw]
  rw [hfin]
  exact Set.Finite.isClosed_biUnion (Finset.finite_toSet _) fun w _ => isClosed_bitCyl_md w

theorem isCompact_treeSet (good : List Bool → Prop) : IsCompact (treeSet good) :=
  (isClosed_treeSet good).isCompact

/-- **Theorem 1.1 (`bitHausdorffDim_ge_of_compact_mass`) — Unified Compact Mass-Distribution Principle**:
Let `good : List Bool → Prop` be prefix-closed (`∀ w a, good (w ++ [a]) → good w`), and let
`μ : List Bool → ℝ` be a nonnegative finitely additive cylinder mass (`μ (w ++ [false]) + μ (w ++ [true]) = μ w`).
If:
1. the total mass on surviving level-`L` cylinders stays bounded below by `c > 0` for all `L`, and
2. `μ` satisfies the uniform Frostman bound `μ w ≤ C * 2 ^ (-s * |w|)` on every `good` cylinder `w`,
then `¬ HasBitHausdorffZero (treeSet good) s` (hence `dim_H(treeSet good) ≥ s`). -/
theorem bitHausdorffDim_ge_of_compact_mass
    (good : List Bool → Prop)
    (hpref_closed : ∀ w : List Bool, ∀ a : Bool, good (w ++ [a]) → good w)
    (μ : List Bool → ℝ)
    (hμ_nn : ∀ w : List Bool, 0 ≤ μ w)
    (hμ_add : ∀ w : List Bool, μ (w ++ [false]) + μ (w ++ [true]) = μ w)
    {c C s : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hmass : ∀ L : ℕ, c ≤ ∑ w ∈ (levelWords L).filter good, μ w)
    (hfrost : ∀ w : List Bool, good w → μ w ≤ C * (2 : ℝ) ^ (-s * (w.length : ℝ))) :
    ¬ HasBitHausdorffZero (treeSet good) s := by
  intro hzero
  rcases hzero (c / (2 * C)) (by positivity) 0 with ⟨u, _, hcov, hsum⟩
  let U : ℕ → Set (ℕ → Bool) := fun i =>
    match u i with
    | none => ∅
    | some w => bitCyl w
  have hU_open : ∀ i, IsOpen (U i) := by
    intro i; dsimp only [U]
    cases u i with
    | none => exact isOpen_empty
    | some w => exact isOpen_bitCyl_md w
  have hK_sub : treeSet good ⊆ ⋃ i, U i := by
    intro b hb
    rcases hcov b hb with ⟨i, w, hui, hbw⟩
    exact Set.mem_iUnion.mpr ⟨i, by simp [U, hui, hbw]⟩
  rcases (isCompact_treeSet good).elim_finite_subcover U hU_open hK_sub with ⟨F, hF_cov⟩
  -- Restrict `F` to indices whose cylinder is `some w` AND intersects `treeSet good` (hence `good w`!).
  set F' : Finset ℕ := F.filter (fun i => ∃ w, u i = some w ∧ (bitCyl w ∩ treeSet good).Nonempty)
  have hF'_cov : treeSet good ⊆ ⋃ i ∈ F', U i := by
    intro b hb
    rcases Set.mem_iUnion₂.mp (hF_cov hb) with ⟨i, hiF, hbi⟩
    cases hui : u i with
    | none => simp [U, hui] at hbi
    | some w =>
        have hbw : b ∈ bitCyl w := by simpa [U, hui] using hbi
        refine Set.mem_iUnion₂.mpr ⟨i, Finset.mem_filter.mpr ⟨hiF, ⟨w, hui, ⟨b, hbw, hb⟩⟩⟩, hbi⟩
  -- Define nested closed level sets `K_L := ⋃_{w ∈ levelWords L, good w} bitCyl w`; show `∃ L ≥ L_max, K_L ⊆ ⋃ i ∈ F', U i`!
  let KL : ℕ → Set (ℕ → Bool) := fun L => ⋃ w ∈ (levelWords L).filter good, bitCyl w
  have hKL_closed : ∀ L, IsClosed (KL L) := fun L =>
    Set.Finite.isClosed_biUnion (Finset.finite_toSet _) fun w _ => isClosed_bitCyl_md w
  have hKL_anti : Antitone KL := by
    intro L₁ L₂ h12 b hb
    rcases Set.mem_iUnion₂.mp hb with ⟨w₂, hw₂, hbw₂⟩
    have hlen2 : w₂.length = L₂ := mem_levelWords_iff_md.mp (Finset.mem_filter.mp hw₂).1
    have hgw₂ : good w₂ := (Finset.mem_filter.mp hw₂).2
    -- Prove `good (w₂.take L₁)` by descending induction on `L₂ - L₁`!
    have hgw₁ : good (w₂.take L₁) := by
      have htake_good : ∀ (d : ℕ) (v : List Bool), good v → good (v.take (v.length - d)) := by
        intro d
        induction d with
        | zero => intro v hv; simp [hv]
        | succ d ih =>
            intro v hv
            by_cases h0 : v.length ≤ d
            · have hsub1 : v.length - (d + 1) = 0 := by omega
              have hsub2 : v.length - d = 0 := by omega
              have h1 := ih v hv
              rw [hsub2] at h1
              rw [hsub1]; exact h1
            · have hne : v ≠ [] := by intro h; simp [h] at h0
              have hdl : v.dropLast ++ [v.getLast hne] = v := List.dropLast_append_getLast hne
              have hg_dl : good v.dropLast := hpref_closed v.dropLast (v.getLast hne) (by rwa [hdl])
              have hih := ih v.dropLast hg_dl
              have hlen_dl : v.dropLast.length = v.length - 1 := by simp
              have htake_eq : v.dropLast.take (v.dropLast.length - d) = v.take (v.length - (d + 1)) := by
                rw [hlen_dl, show v.length - 1 - d = v.length - (d + 1) by omega]
                apply List.ext_getElem
                · simp [hlen_dl]; omega
                · intro i h1 h2
                  rw [List.getElem_take, List.getElem_dropLast, List.getElem_take]
              rwa [htake_eq] at hih
      have h1 := htake_good (L₂ - L₁) w₂ hgw₂
      rwa [hlen2, show L₂ - (L₂ - L₁) = L₁ by omega] at h1
    refine Set.mem_iUnion₂.mpr ⟨w₂.take L₁, Finset.mem_filter.mpr ⟨mem_levelWords_iff_md.mpr (by simp [hlen2, h12]), hgw₁⟩, ?_⟩
    exact bitCyl_subset_of_prefix_md (List.take_prefix L₁ w₂) hbw₂
  have hKL_inter : ⋂ L, KL L = treeSet good := by
    ext b
    simp only [Set.mem_iInter, treeSet, Set.mem_ofPred_eq]
    constructor
    · intro h L
      rcases Set.mem_iUnion₂.mp (h L) with ⟨w, hw, hbw⟩
      have hlen : w.length = L := mem_levelWords_iff_md.mp (Finset.mem_filter.mp hw).1
      have hpw : prefixList L b = w := by rw [← hlen]; exact (mem_bitCyl_iff_prefixList_md w b).mp hbw
      rw [hpw]; exact (Finset.mem_filter.mp hw).2
    · intro h L
      refine Set.mem_iUnion₂.mpr ⟨prefixList L b,
        Finset.mem_filter.mpr ⟨mem_levelWords_iff_md.mpr (prefixList_length_md L b), h L⟩, ?_⟩
      exact (mem_bitCyl_iff_prefixList_md _ b).mpr (by rw [prefixList_length_md])
  set V : Set (ℕ → Bool) := ⋃ i ∈ F', U i
  have hV_open : IsOpen V := isOpen_biUnion fun i _ => hU_open i
  have hex_L : ∃ L₀ : ℕ, KL L₀ ⊆ V := by
    by_contra hno
    push Not at hno
    have hne : ∀ L, (KL L \ V).Nonempty := fun L => Set.not_subset.mp (hno L)
    have hcl : ∀ L, IsClosed (KL L \ V) := fun L => (hKL_closed L).sdiff hV_open
    have hcmp : ∀ L, IsCompact (KL L \ V) := fun L => (hcl L).isCompact
    have hanti : ∀ L, KL (L + 1) \ V ⊆ KL L \ V := fun L =>
      Set.sdiff_subset_sdiff_left (hKL_anti (Nat.le_succ L))
    have hinter_ne := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun L => KL L \ V) hanti hne (hcmp 0) hcl
    rcases hinter_ne with ⟨b, hb⟩
    have hb_KL : b ∈ ⋂ L, KL L := Set.mem_iInter.mpr fun L => (Set.mem_iInter.mp hb L).1
    have hb_nV : b ∉ V := (Set.mem_iInter.mp hb 0).2
    rw [hKL_inter] at hb_KL
    exact hb_nV (hF'_cov hb_KL)
  rcases hex_L with ⟨L₀, hL₀⟩
  set L_max : ℕ := F'.sup (fun i => match u i with | none => 0 | some w => w.length)
  set L : ℕ := max L₀ L_max
  have hKL_sub : KL L ⊆ V := Set.Subset.trans (hKL_anti (le_max_left L₀ L_max)) hL₀
  -- Every `w ∈ (levelWords L).filter good` has some `i ∈ F'` with `u i = some ui` and `ui <+: w`!
  have hword_sub : (levelWords L).filter good ⊆
      F'.biUnion (fun i =>
        match u i with
        | none => ∅
        | some ui => (levelWords L).filter (fun w => ui <+: w)) := by
    intro w hw
    have hlen : w.length = L := mem_levelWords_iff_md.mp (Finset.mem_filter.mp hw).1
    have hext_KL : extendZero w ∈ KL L :=
      Set.mem_iUnion₂.mpr ⟨w, hw, extendZero_mem_bitCyl_md w⟩
    rcases Set.mem_iUnion₂.mp (hKL_sub hext_KL) with ⟨i, hiF', hext_Ui⟩
    rw [Finset.mem_biUnion]
    refine ⟨i, hiF', ?_⟩
    cases hui : u i with
    | none => simp [U, hui] at hext_Ui
    | some ui =>
        have hlen_ui : ui.length ≤ L := by
          have hsup : ui.length ≤ L_max := by
            have := Finset.le_sup (f := fun j => match u j with | none => 0 | some x => x.length) hiF'
            simpa only [hui] using this
          exact le_trans hsup (le_max_right L₀ L_max)
        have hpref : ui <+: w :=
          prefix_of_mem_bitCyl_of_le_md (by simpa [U, hui] using hext_Ui) (extendZero_mem_bitCyl_md w) (by omega)
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).1, hpref⟩
  -- Chain mass inequalities: `c ≤ ∑_{good} μ w ≤ ∑_{i ∈ F'} μ(ui) ≤ C * ∑_{i ∈ F'} 2^(-s |ui|) ≤ C * (c / (2C)) = c / 2`!
  have hstep1 : c ≤ ∑ w ∈ F'.biUnion (fun i =>
        match u i with
        | none => ∅
        | some ui => (levelWords L).filter (fun w => ui <+: w)), μ w :=
    le_trans (hmass L) (Finset.sum_le_sum_of_subset_of_nonneg hword_sub (fun w _ _ => hμ_nn w))
  have hstep2 : ∑ w ∈ F'.biUnion (fun i =>
        match u i with
        | none => ∅
        | some ui => (levelWords L).filter (fun w => ui <+: w)), μ w ≤
      ∑ i ∈ F', ∑ w ∈ (match u i with | none => ∅ | some ui => (levelWords L).filter (fun w => ui <+: w)), μ w := by
    have hbiUnion_le : ∀ (A : Finset ℕ) (g : ℕ → Finset (List Bool)),
        ∑ w ∈ A.biUnion g, μ w ≤ ∑ i ∈ A, ∑ w ∈ g i, μ w := by
      intro A g
      induction A using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
          rw [Finset.biUnion_insert, Finset.sum_insert ha]
          have hunion : ∑ w ∈ g a ∪ s.biUnion g, μ w ≤ ∑ w ∈ g a, μ w + ∑ w ∈ s.biUnion g, μ w := by
            have h1 := Finset.sum_union_inter (s₁ := g a) (s₂ := s.biUnion g) (f := μ)
            have h2 : 0 ≤ ∑ w ∈ g a ∩ s.biUnion g, μ w := Finset.sum_nonneg fun w _ => hμ_nn w
            linarith only [h1, h2]
          linarith only [hunion, ih]
    exact hbiUnion_le F' _
  have hstep3 : ∑ i ∈ F', ∑ w ∈ (match u i with | none => ∅ | some ui => (levelWords L).filter (fun w => ui <+: w)), μ w ≤
      ∑ i ∈ F', C * optCylWeight s (u i) := by
    apply Finset.sum_le_sum
    intro i hiF'
    rcases (Finset.mem_filter.mp hiF').2 with ⟨ui, hui, ⟨b, hb_ui, hb_tree⟩⟩
    have hgui : good ui := by
      have hpw : prefixList ui.length b = ui := (mem_bitCyl_iff_prefixList_md ui b).mp hb_ui
      rw [← hpw]; exact hb_tree ui.length
    have hlen_ui : ui.length ≤ L := by
      have hsup : ui.length ≤ L_max := by
        have := Finset.le_sup (f := fun j => match u j with | none => 0 | some x => x.length) hiF'
        simpa only [hui] using this
      exact le_trans hsup (le_max_right L₀ L_max)
    simp only [hui, optCylWeight]
    rw [sum_levelWords_filter_prefix_eq_md μ hμ_add ui hlen_ui]
    exact hfrost ui hgui
  set N : ℕ := F'.sup id + 1
  have hF'_sub_N : F' ⊆ Finset.range N := by
    intro i hi; rw [Finset.mem_range]
    have := Finset.le_sup (f := id) hi
    dsimp only [N, id] at this ⊢; omega
  have hstep4 : ∑ i ∈ F', C * optCylWeight s (u i) ≤ C * (c / (2 * C)) := by
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (le_of_lt hC)
    exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hF'_sub_N (fun _ _ _ => optCylWeight_nonneg_md s _)) (hsum N)
  have hhalf : C * (c / (2 * C)) = c / 2 := by field_simp [ne_of_gt hC]
  linarith only [hstep1, hstep2, hstep3, hstep4, hhalf, hc]

/-- `ℤ_[2]`-level Unified Compact Mass-Distribution Principle (`twoAdicHausdorffDim_ge_of_compact_mass`). -/
theorem twoAdicHausdorffDim_ge_of_compact_mass
    (good : List Bool → Prop)
    (hpref_closed : ∀ w : List Bool, ∀ a : Bool, good (w ++ [a]) → good w)
    (μ : List Bool → ℝ)
    (hμ_nn : ∀ w : List Bool, 0 ≤ μ w)
    (hμ_add : ∀ w : List Bool, μ (w ++ [false]) + μ (w ++ [true]) = μ w)
    {c C s : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hmass : ∀ L : ℕ, c ≤ ∑ w ∈ (levelWords L).filter good, μ w)
    (hfrost : ∀ w : List Bool, good w → μ w ≤ C * (2 : ℝ) ^ (-s * (w.length : ℝ))) :
    ¬ HasTwoAdicHausdorffZero (padicOfBits '' treeSet good) s := by
  rw [hasTwoAdicHausdorffZero_image_padicOfBits]
  exact bitHausdorffDim_ge_of_compact_mass good hpref_closed μ hμ_nn hμ_add hc hC hmass hfrost

end TwoAdicHausdorffEngine

/-! ## §2. Exact Besicovitch–Eggleston Collatz Multifractal Spectrum (`dim_H(E_α) = H_2(α)`) -/

section BesicovitchEgglestonCollatzSpectrum

/-- Base-`2` binary Shannon entropy `H_2(α) = -(α log α + (1 - α) log (1 - α)) / log 2`
(extended continuously by `0` at `α = 0, 1` via `binRate`). -/
noncomputable def binEntropy2 (α : ℝ) : ℝ :=
  (Real.log 2 - binRate α) / Real.log 2

/-- Number of odd steps in the first `k` iterations of `compStep2` starting from `x : ℤ_[2]`. -/
noncomputable def collatzOddCount2 (k : ℕ) (x : ℤ_[2]) : ℕ :=
  ∑ j ∈ Finset.range k, collatzBit2 x j

/-- Besicovitch–Eggleston binary frequency level set on `ℕ → Bool`. -/
def bitDriftSet (α : ℝ) : Set (ℕ → Bool) :=
  {b : ℕ → Bool |
    Filter.Tendsto (fun k : ℕ => ((prefixList k b).count true : ℝ) / (k : ℝ)) Filter.atTop (nhds α)}

/-- Besicovitch–Eggleston Collatz odd-frequency level set on `ℤ_[2]`:
all `2`-adic trajectories whose asymptotic fraction of odd `3x + 1` steps equals `α`. -/
def collatzDriftSet (α : ℝ) : Set ℤ_[2] :=
  {x : ℤ_[2] |
    Filter.Tendsto (fun k : ℕ => (collatzOddCount2 k x : ℝ) / (k : ℝ)) Filter.atTop (nhds α)}

/-- Bernoulli(`p`) finitely additive cylinder mass `μ_p(w) = p^{#1(w)} (1 - p)^{#0(w)}`. -/
def berMass (p : ℝ) (w : List Bool) : ℝ :=
  p ^ (w.count true) * (1 - p) ^ (w.count false)

/-! #### Elementary Properties of `binEntropy2` and Exact `Phi` Compatibility -/

theorem binEntropy2_eq {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    binEntropy2 α = -(α * Real.log α + (1 - α) * Real.log (1 - α)) / Real.log 2 := by
  unfold binEntropy2
  rw [binRate_eq_log_two_sub_binEntropy h0 h1]
  unfold binEntropy
  ring

theorem binEntropy2_zero : binEntropy2 0 = 0 := by
  unfold binEntropy2; rw [binRate_zero, sub_self, zero_div]

theorem binEntropy2_one : binEntropy2 1 = 0 := by
  unfold binEntropy2; rw [binRate_one, sub_self, zero_div]

theorem binEntropy2_half : binEntropy2 (1 / 2 : ℝ) = 1 := by
  unfold binEntropy2; rw [binRate_half, sub_zero, div_self (ne_of_gt (Real.log_pos (by norm_num)))]

theorem binEntropy2_nonneg {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) : 0 ≤ binEntropy2 α := by
  unfold binEntropy2
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact div_nonneg (sub_nonneg.mpr (binRate_le_log_two h0 h1)) (le_of_lt hlog2)

theorem binEntropy2_le_one {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) : binEntropy2 α ≤ 1 := by
  unfold binEntropy2
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [div_le_one hlog2]
  linarith only [binRate_nonneg h0 h1]

theorem continuousOn_binEntropy2 : ContinuousOn binEntropy2 (Set.Icc 0 1) := by
  unfold binEntropy2
  exact (continuousOn_const.sub continuousOn_binRate).div_const (Real.log 2)

theorem binEntropy2_strictMonoOn : StrictMonoOn binEntropy2 (Set.Icc 0 (1 / 2 : ℝ)) := by
  intro x hx y hy hxy
  unfold binEntropy2
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact div_lt_div_of_pos_right (sub_lt_sub_left (binRate_strictAntiOn hx hy hxy) _) hlog2

theorem binEntropy2_strictAntiOn : StrictAntiOn binEntropy2 (Set.Icc (1 / 2 : ℝ) 1) := by
  intro x hx y hy hxy
  unfold binEntropy2
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact div_lt_div_of_pos_right (sub_lt_sub_left (binRate_strictMonoOn hx hy hxy) _) hlog2

private theorem collatzOddCount2_eq_prefixList_count_Phi_md (k : ℕ) (x : ℤ_[2]) :
    collatzOddCount2 k x = (prefixList k (bitsOfPadic (Phi x))).count true := by
  induction k with
  | zero => simp [collatzOddCount2, prefixList]
  | succ k ih =>
      unfold collatzOddCount2 at ih ⊢
      rw [Finset.sum_range_succ, prefixList_succ_md, List.count_append, ih, bitsOfPadic_Phi]
      have hb := collatzBit2_le_one x k
      by_cases h1 : collatzBit2 x k = 1
      · simp [h1]
      · have h0 : collatzBit2 x k = 0 := by omega
        simp [h0]

theorem collatzDriftSet_eq_preimage_Phi (α : ℝ) :
    collatzDriftSet α = Phi ⁻¹' (padicOfBits '' bitDriftSet α) := by
  ext x
  simp only [collatzDriftSet, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_image, bitDriftSet]
  constructor
  · intro hx
    refine ⟨bitsOfPadic (Phi x), ?_, padicOfBits_bitsOfPadic (Phi x)⟩
    exact hx.congr fun k => by rw [collatzOddCount2_eq_prefixList_count_Phi_md k x]
  · rintro ⟨b, hb, hbp⟩
    have hbeq : b = bitsOfPadic (Phi x) := by rw [← hbp, bitsOfPadic_padicOfBits]
    subst hbeq
    exact hb.congr fun k => by rw [← collatzOddCount2_eq_prefixList_count_Phi_md k x]

/-! #### Exact Binomial Entropy Upper Bound & Level-`k` Counting -/

/-- Exact finite-`k` binomial-entropy upper bound:
`(Nat.choose k m : ℝ) ≤ 2 ^ (k * binEntropy2 (m / k))` for ALL `k ≥ 1` and `m ≤ k`. -/
theorem choose_le_two_rpow_binEntropy2 {k m : ℕ} (hk : 1 ≤ k) (hmk : m ≤ k) :
    (Nat.choose k m : ℝ) ≤ (2 : ℝ) ^ ((k : ℝ) * binEntropy2 ((m : ℝ) / (k : ℝ))) := by
  by_cases hm0 : m = 0
  · subst hm0; simp [binEntropy2_zero]
  · by_cases hmk_eq : m = k
    · subst hmk_eq
      have hkne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp [div_self hkne, binEntropy2_one]
    · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      have hkm_pos : (0 : ℝ) < ((k - m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
      set q : ℝ := (m : ℝ) / (k : ℝ)
      have hq0 : 0 < q := div_pos hm_pos hk_pos
      have hq1 : q < 1 := (div_lt_one hk_pos).mpr (by exact_mod_cast (show m < k by omega))
      have h1mq : 1 - q = ((k - m : ℕ) : ℝ) / (k : ℝ) := by
        rw [Nat.cast_sub hmk]; dsimp only [q]; field_simp [ne_of_gt hk_pos]
      have hbinom : (Nat.choose k m : ℝ) * q ^ m * (1 - q) ^ (k - m) ≤ 1 := by
        have hsum : ∑ j ∈ Finset.range (k + 1), q ^ j * (1 - q) ^ (k - j) * (Nat.choose k j : ℝ) = 1 := by
          rw [← add_pow q (1 - q) k, add_sub_cancel, one_pow]
        have hterm := Finset.single_le_sum
          (f := fun j => q ^ j * (1 - q) ^ (k - j) * (Nat.choose k j : ℝ))
          (fun j _ => mul_nonneg (mul_nonneg (pow_nonneg (le_of_lt hq0) _)
            (pow_nonneg (by linarith only [hq1]) _)) (Nat.cast_nonneg _))
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hmk))
        linarith only [hterm, hsum,
          show (Nat.choose k m : ℝ) * q ^ m * (1 - q) ^ (k - m) =
            q ^ m * (1 - q) ^ (k - m) * (Nat.choose k m : ℝ) by ring]
      have hpow_eq : q ^ m * (1 - q) ^ (k - m) = (2 : ℝ) ^ (-((k : ℝ) * binEntropy2 q)) := by
        have h1 : q ^ m = Real.exp ((m : ℝ) * Real.log q) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos hq0]; ring_nf
        have h2 : (1 - q) ^ (k - m) = Real.exp (((k - m : ℕ) : ℝ) * Real.log (1 - q)) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by linarith only [hq1])]; ring_nf
        rw [h1, h2, ← Real.exp_add, Real.rpow_def_of_pos two_pos, binEntropy2_eq hq0 hq1]
        congr 1
        have hkm_eq : ((k - m : ℕ) : ℝ) = (k : ℝ) * (1 - q) := by
          rw [h1mq, mul_div_cancel₀ _ (ne_of_gt hk_pos)]
        have hm_eq : (m : ℝ) = (k : ℝ) * q := by
          dsimp only [q]; rw [mul_div_cancel₀ _ (ne_of_gt hk_pos)]
        rw [hm_eq, hkm_eq]
        have hlog2_ne : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
        field_simp [hlog2_ne]
      rw [mul_assoc, hpow_eq] at hbinom
      have hpos_rpow : 0 < (2 : ℝ) ^ ((k : ℝ) * binEntropy2 q) := Real.rpow_pos_of_pos two_pos _
      have hmul := mul_le_mul_of_nonneg_right hbinom (le_of_lt hpos_rpow)
      rw [one_mul, mul_assoc, ← Real.rpow_add two_pos, neg_add_cancel, Real.rpow_zero, mul_one] at hmul
      exact hmul

private theorem card_levelWords_count_eq_choose_md (k m : ℕ) :
    ((levelWords k).filter (fun w => w.count true = m)).card = Nat.choose k m := by
  have h1 : ((Finset.univ : Finset (Fin k → Bool)).filter (fun f => (List.ofFn f).count true = m)).card =
      ((levelWords k).filter (fun w => w.count true = m)).card := by
    refine Finset.card_bij (fun f _ => List.ofFn f) ?_ ?_ ?_
    · intro f hf
      exact Finset.mem_filter.mpr ⟨mem_levelWords_iff_md.mpr (by simp), (Finset.mem_filter.mp hf).2⟩
    · intro f₁ _ f₂ _ heq; exact List.ofFn_injective heq
    · intro w hw
      have hlen : w.length = k := mem_levelWords_iff_md.mp (Finset.mem_filter.mp hw).1
      refine ⟨fun i : Fin k => w[i.val]'(by omega), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · have heq : List.ofFn (fun i : Fin k => w[i.val]'(by omega)) = w := by
          apply List.ext_getElem <;> simp [hlen]
        rw [heq]; exact (Finset.mem_filter.mp hw).2
      · apply List.ext_getElem <;> simp [hlen]
  rw [← h1]
  have hcnt_eq : ∀ (n : ℕ) (f : Fin n → Bool),
      (List.ofFn f).count true = ((Finset.univ : Finset (Fin n)).filter (fun i => f i = true)).card := by
    intro n
    induction n with
    | zero => intro f; simp
    | succ n ih =>
        intro f
        rw [List.ofFn_succ, List.count_cons, Finset.card_filter, Fin.sum_univ_succ,
          ← Finset.card_filter, ← ih (fun i : Fin n => f i.succ)]
        cases f 0 <;> simp [add_comm]
  have h2 : ((Finset.univ : Finset (Fin k → Bool)).filter (fun f => (List.ofFn f).count true = m)).card =
      ((Finset.univ : Finset (Fin k)).powersetCard m).card := by
    refine Finset.card_bij (fun f _ => (Finset.univ : Finset (Fin k)).filter (fun i => f i = true)) ?_ ?_ ?_
    · intro f hf
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.filter_subset _ _, by rw [← hcnt_eq k f]; exact (Finset.mem_filter.mp hf).2⟩
    · intro f₁ _ f₂ _ heq
      funext i
      have hmem : i ∈ (Finset.univ : Finset (Fin k)).filter (fun j => f₁ j = true) ↔
          i ∈ (Finset.univ : Finset (Fin k)).filter (fun j => f₂ j = true) := by rw [heq]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      cases hf1 : f₁ i <;> cases hf2 : f₂ i <;> simp [hf1, hf2] at hmem ⊢
    · intro A hA
      rw [Finset.mem_powersetCard] at hA
      refine ⟨fun i => decide (i ∈ A), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [hcnt_eq k]
        have heqA : (Finset.univ : Finset (Fin k)).filter (fun i => decide (i ∈ A) = true) = A := by
          ext i; simp
        rw [heqA]; exact hA.2
      · ext i; simp
  rw [h2, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Upper Hausdorff dimension bound for `bitDriftSet α` across all `α ∈ [0, 1]`. -/
theorem bitDriftSet_hausdorffDimUpper {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    HasBitHausdorffDimUpper (bitDriftSet α) (binEntropy2 α) := by
  intro s hs
  set s' : ℝ := (binEntropy2 α + s) / 2
  have hs'_gt : binEntropy2 α < s' := by dsimp only [s']; linarith only [hs]
  have hs'_lt : s' < s := by dsimp only [s']; linarith only [hs]
  have hcont := Metric.continuousOn_iff.mp continuousOn_binEntropy2 α ⟨h0, h1⟩ (s' - binEntropy2 α) (by linarith only [hs'_gt])
  rcases hcont with ⟨δ, hδ, hδ_spec⟩
  let B : ℕ → Set (ℕ → Bool) := fun N₀ =>
    {b : ℕ → Bool | ∀ k : ℕ, N₀ ≤ k → |((prefixList k b).count true : ℝ) / (k : ℝ) - α| < δ}
  have hsub : bitDriftSet α ⊆ ⋃ N₀ : ℕ, B N₀ := by
    intro b hb
    have hlt := (Metric.tendsto_atTop.mp hb) δ hδ
    rcases hlt with ⟨N₀, hN₀⟩
    exact Set.mem_iUnion.mpr ⟨N₀, fun k hk => by simpa only [Real.dist_eq] using hN₀ k hk⟩
  apply hasBitHausdorffZero_mono_set hsub
  apply hasBitHausdorffZero_iUnion
  intro N₀
  have hupper : HasBitHausdorffDimUpper (B N₀) s' := by
    apply hasBitHausdorffDimUpper_of_levelCount
    refine ⟨1, one_pos, max N₀ 1, fun k hk => ?_⟩
    have hkN₀ : N₀ ≤ k := le_trans (le_max_left _ _) hk
    have hk1 : 1 ≤ k := le_trans (le_max_right _ _) hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
    set S : Finset (List Bool) := (levelWords k).filter (fun w => (bitCyl w ∩ B N₀).Nonempty)
    set M_good : Finset ℕ := (Finset.range (k + 1)).filter (fun m => |(m : ℝ) / (k : ℝ) - α| < δ)
    have hS_sub : S ⊆ M_good.biUnion (fun m => (levelWords k).filter (fun w => w.count true = m)) := by
      intro w hw
      have hlen : w.length = k := mem_levelWords_iff_md.mp (Finset.mem_filter.mp hw).1
      rcases (Finset.mem_filter.mp hw).2 with ⟨b, hbcyl, hbB⟩
      have hpw : prefixList k b = w := by rw [← hlen]; exact (mem_bitCyl_iff_prefixList_md w b).mp hbcyl
      have hcnt_le : w.count true ≤ k := by rw [← hlen]; exact List.count_le_length
      have hdist : |(w.count true : ℝ) / (k : ℝ) - α| < δ := by rw [← hpw]; exact hbB k hkN₀
      rw [Finset.mem_biUnion]
      refine ⟨w.count true, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hcnt_le), hdist⟩,
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).1, rfl⟩⟩
    have hcard_le : (S.card : ℝ) ≤ ∑ m ∈ M_good, (Nat.choose k m : ℝ) := by
      have hnat : S.card ≤ ∑ m ∈ M_good, ((levelWords k).filter (fun w => w.count true = m)).card :=
        le_trans (Finset.card_le_card hS_sub) Finset.card_biUnion_le
      have hR : (S.card : ℝ) ≤ ∑ m ∈ M_good, (((levelWords k).filter (fun w => w.count true = m)).card : ℝ) := by
        exact_mod_cast hnat
      simpa only [card_levelWords_count_eq_choose_md] using hR
    have hterm_le : ∀ m ∈ M_good, (Nat.choose k m : ℝ) ≤ (2 : ℝ) ^ ((k : ℝ) * s') := by
      intro m hm
      have hmk : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hm).1)
      have hdist : |(m : ℝ) / (k : ℝ) - α| < δ := (Finset.mem_filter.mp hm).2
      have hq0 : 0 ≤ (m : ℝ) / (k : ℝ) := div_nonneg (Nat.cast_nonneg _) (le_of_lt hk_pos)
      have hq1 : (m : ℝ) / (k : ℝ) ≤ 1 := (div_le_one hk_pos).mpr (Nat.cast_le.mpr hmk)
      have hent := hδ_spec ((m : ℝ) / (k : ℝ)) ⟨hq0, hq1⟩ (by simpa only [Real.dist_eq] using hdist)
      have hent_le : binEntropy2 ((m : ℝ) / (k : ℝ)) ≤ s' := by
        rw [Real.dist_eq, abs_lt] at hent; linarith only [hent.2]
      have hchoose := choose_le_two_rpow_binEntropy2 hk1 hmk
      exact le_trans hchoose (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        (mul_le_mul_of_nonneg_left hent_le (le_of_lt hk_pos)))
    have hsum_le : ∑ m ∈ M_good, (Nat.choose k m : ℝ) ≤ (M_good.card : ℝ) * (2 : ℝ) ^ ((k : ℝ) * s') := by
      calc ∑ m ∈ M_good, (Nat.choose k m : ℝ)
          ≤ ∑ _m ∈ M_good, (2 : ℝ) ^ ((k : ℝ) * s') := Finset.sum_le_sum hterm_le
        _ = (M_good.card : ℝ) * (2 : ℝ) ^ ((k : ℝ) * s') := by rw [Finset.sum_const, nsmul_eq_mul]
    have hM_le : (M_good.card : ℝ) ≤ (k : ℝ) + 1 := by
      have hnat : M_good.card ≤ k + 1 := by
        simpa only [Finset.card_range] using Finset.card_filter_le (Finset.range (k + 1)) _
      exact_mod_cast hnat
    have hmul := mul_le_mul_of_nonneg_right hM_le (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) ((k : ℝ) * s'))
    linarith only [hcard_le, hsum_le, hmul]
  exact hupper s hs'_lt

/-! #### Bernoulli(`p`) Cylinder Mass, Sub-Gaussian MGF Tail Bound, & Compact Typical Set -/

private theorem berMass_nonneg_md {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (w : List Bool) :
    0 ≤ berMass p w :=
  mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (by linarith only [hp1]) _)

private theorem berMass_append_md (p : ℝ) (u v : List Bool) :
    berMass p (u ++ v) = berMass p u * berMass p v := by
  unfold berMass
  rw [List.count_append, List.count_append, pow_add, pow_add]
  ring

private theorem berMass_add_md (p : ℝ) (w : List Bool) :
    berMass p (w ++ [false]) + berMass p (w ++ [true]) = berMass p w := by
  rw [berMass_append_md, berMass_append_md]
  have h0 : berMass p [false] = 1 - p := by simp [berMass]
  have h1 : berMass p [true] = p := by simp [berMass]
  rw [h0, h1]; ring

private theorem sum_levelWords_berMass_eq_one_md (p : ℝ) (k : ℕ) :
    ∑ w ∈ levelWords k, berMass p w = 1 := by
  induction k with
  | zero =>
      have h0 : levelWords 0 = {[]} := by
        ext w; simp only [mem_levelWords_iff_md, Finset.mem_singleton, List.length_eq_zero_iff]
      rw [h0, Finset.sum_singleton]; simp [berMass]
  | succ k ih =>
      rw [sum_levelWords_succ_md]
      simpa only [berMass_add_md] using ih

private theorem exp_le_one_add_add_three_halves_sq_md {x : ℝ} (hx : |x| ≤ 1) :
    Real.exp x ≤ 1 + x + (3 / 2 : ℝ) * x ^ 2 := by
  have hb := Real.exp_bound hx (n := 2) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, Nat.factorial,
    Nat.cast_one, div_one, zero_add, pow_one, Nat.succ_eq_add_one, Nat.reduceAdd,
    Nat.reduceMul, Nat.cast_ofNat] at hb
  have hle := (abs_le.mp hb).2
  rw [sq_abs] at hle
  nlinarith only [hle, sq_nonneg x]

private theorem bernoulli_mgf_step_md {p lam : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hlam : |lam| ≤ 1) :
    p * Real.exp (lam * (1 - p)) + (1 - p) * Real.exp (-lam * p) ≤ Real.exp (lam ^ 2 / 2) := by
  have hu : |lam * (1 - p)| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg (show 0 ≤ 1 - p by linarith only [hp1])]
    nlinarith only [hlam, hp0, hp1, abs_nonneg lam]
  have hv : |-lam * p| ≤ 1 := by
    rw [neg_mul, abs_neg, abs_mul, abs_of_nonneg hp0]
    nlinarith only [hlam, hp0, hp1, abs_nonneg lam]
  have he1 := exp_le_one_add_add_three_halves_sq_md hu
  have he2 := exp_le_one_add_add_three_halves_sq_md hv
  have hm1 := mul_le_mul_of_nonneg_left he1 hp0
  have hm2 := mul_le_mul_of_nonneg_left he2 (by linarith only [hp1] : 0 ≤ 1 - p)
  have halg : p * (1 + lam * (1 - p) + (3 / 2 : ℝ) * (lam * (1 - p)) ^ 2) +
      (1 - p) * (1 + (-lam * p) + (3 / 2 : ℝ) * (-lam * p) ^ 2) =
      1 + (3 / 2 : ℝ) * lam ^ 2 * (p * (1 - p)) := by ring
  have hpq : p * (1 - p) ≤ 1 / 4 := by nlinarith only [sq_nonneg (p - 1 / 2)]
  have h1 : 1 + (3 / 2 : ℝ) * lam ^ 2 * (p * (1 - p)) ≤ 1 + lam ^ 2 / 2 := by
    nlinarith only [hpq, sq_nonneg lam]
  have h2 : 1 + lam ^ 2 / 2 ≤ Real.exp (lam ^ 2 / 2) := by linarith [Real.add_one_le_exp (lam ^ 2 / 2)]
  linarith only [hm1, hm2, halg, h1, h2]

private theorem sum_berMass_exp_le_md {p lam : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hlam : |lam| ≤ 1)
    (k : ℕ) :
    ∑ w ∈ levelWords k, berMass p w * Real.exp (lam * ((w.count true : ℝ) - p * (k : ℝ))) ≤
      Real.exp ((k : ℝ) * (lam ^ 2 / 2)) := by
  induction k with
  | zero =>
      have h0 : levelWords 0 = {[]} := by
        ext w; simp only [mem_levelWords_iff_md, Finset.mem_singleton, List.length_eq_zero_iff]
      rw [h0, Finset.sum_singleton]; simp [berMass]
  | succ k ih =>
      rw [sum_levelWords_succ_md]
      have hstep : ∀ w ∈ levelWords k,
          berMass p (w ++ [false]) * Real.exp (lam * (((w ++ [false]).count true : ℝ) - p * ((k + 1 : ℕ) : ℝ))) +
          berMass p (w ++ [true]) * Real.exp (lam * (((w ++ [true]).count true : ℝ) - p * ((k + 1 : ℕ) : ℝ))) =
          (berMass p w * Real.exp (lam * ((w.count true : ℝ) - p * (k : ℝ)))) *
            (p * Real.exp (lam * (1 - p)) + (1 - p) * Real.exp (-lam * p)) := by
        intro w _
        rw [berMass_append_md, berMass_append_md]
        have hb0 : berMass p [false] = 1 - p := by simp [berMass]
        have hb1 : berMass p [true] = p := by simp [berMass]
        have hc0 : ((w ++ [false]).count true : ℝ) = (w.count true : ℝ) := by simp
        have hc1 : ((w ++ [true]).count true : ℝ) = (w.count true : ℝ) + 1 := by simp
        rw [hb0, hb1, hc0, hc1, Nat.cast_add, Nat.cast_one]
        have he0 : lam * ((w.count true : ℝ) - p * ((k : ℝ) + 1)) =
            lam * ((w.count true : ℝ) - p * (k : ℝ)) + (-lam * p) := by ring
        have he1 : lam * ((w.count true : ℝ) + 1 - p * ((k : ℝ) + 1)) =
            lam * ((w.count true : ℝ) - p * (k : ℝ)) + lam * (1 - p) := by ring
        rw [he0, he1, Real.exp_add, Real.exp_add]; ring
      rw [Finset.sum_congr rfl hstep, ← Finset.sum_mul]
      have hmgf := bernoulli_mgf_step_md hp0 hp1 hlam
      have hsum_nn : 0 ≤ ∑ w ∈ levelWords k, berMass p w * Real.exp (lam * ((w.count true : ℝ) - p * (k : ℝ))) :=
        Finset.sum_nonneg fun w _ => mul_nonneg (berMass_nonneg_md hp0 hp1 w) (le_of_lt (Real.exp_pos _))
      have hmul := mul_le_mul ih hmgf (by positivity) (le_of_lt (Real.exp_pos _))
      rw [← Real.exp_add] at hmul
      have hexp_eq : (k : ℝ) * (lam ^ 2 / 2) + lam ^ 2 / 2 = ((k + 1 : ℕ) : ℝ) * (lam ^ 2 / 2) := by
        push_cast; ring
      rwa [hexp_eq] at hmul

private theorem berMass_upper_tail_le_md {p t : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {k : ℕ}
    (hk : 1 ≤ k) (ht : 0 < t) :
    ∑ w ∈ (levelWords k).filter (fun w => t ≤ (w.count true : ℝ) - p * (k : ℝ)), berMass p w ≤
      Real.exp (-min (t ^ 2 / (2 * (k : ℝ))) (t / 2)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  set lam : ℝ := min 1 (t / (k : ℝ))
  have hlam_pos : 0 < lam := lt_min one_pos (div_pos ht hk_pos)
  have hlam_le1 : |lam| ≤ 1 := by rw [abs_of_pos hlam_pos]; exact min_le_left _ _
  have hmarkov : Real.exp (lam * t) *
      ∑ w ∈ (levelWords k).filter (fun w => t ≤ (w.count true : ℝ) - p * (k : ℝ)), berMass p w ≤
      Real.exp ((k : ℝ) * (lam ^ 2 / 2)) := by
    rw [Finset.mul_sum]
    refine le_trans (Finset.sum_le_sum fun w hw => ?_)
      (le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun w _ _ => mul_nonneg (berMass_nonneg_md hp0 hp1 w) (le_of_lt (Real.exp_pos _))))
        (sum_berMass_exp_le_md hp0 hp1 hlam_le1 k))
    have htw : t ≤ (w.count true : ℝ) - p * (k : ℝ) := (Finset.mem_filter.mp hw).2
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htw (le_of_lt hlam_pos)))
      (berMass_nonneg_md hp0 hp1 w)
  have hbound : ∑ w ∈ (levelWords k).filter (fun w => t ≤ (w.count true : ℝ) - p * (k : ℝ)), berMass p w ≤
      Real.exp ((k : ℝ) * (lam ^ 2 / 2) - lam * t) := by
    have hmul := mul_le_mul_of_nonneg_left hmarkov (le_of_lt (Real.exp_pos (-(lam * t))))
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul, ← Real.exp_add] at hmul
    rwa [show -(lam * t) + (k : ℝ) * (lam ^ 2 / 2) = (k : ℝ) * (lam ^ 2 / 2) - lam * t by ring] at hmul
  refine le_trans hbound (Real.exp_le_exp.mpr ?_)
  by_cases htk : t ≤ (k : ℝ)
  · have hlam_eq : lam = t / (k : ℝ) := min_eq_right ((div_le_one hk_pos).mpr htk)
    rw [hlam_eq]
    have heq : (k : ℝ) * ((t / (k : ℝ)) ^ 2 / 2) - t / (k : ℝ) * t = -(t ^ 2 / (2 * (k : ℝ))) := by
      field_simp [ne_of_gt hk_pos]; ring
    rw [heq]; linarith [min_le_left (t ^ 2 / (2 * (k : ℝ))) (t / 2)]
  · have hkt : (k : ℝ) < t := not_le.mp htk
    have hlam_eq : lam = 1 := min_eq_left (le_of_lt ((one_lt_div hk_pos).mpr hkt))
    rw [hlam_eq]
    have h1 : (k : ℝ) * (1 ^ 2 / 2) - 1 * t ≤ -(t / 2) := by linarith only [hkt]
    linarith [min_le_right (t ^ 2 / (2 * (k : ℝ))) (t / 2), h1]

private theorem berMass_lower_tail_le_md {p t : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {k : ℕ}
    (hk : 1 ≤ k) (ht : 0 < t) :
    ∑ w ∈ (levelWords k).filter (fun w => t ≤ p * (k : ℝ) - (w.count true : ℝ)), berMass p w ≤
      Real.exp (-min (t ^ 2 / (2 * (k : ℝ))) (t / 2)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  set lam : ℝ := min 1 (t / (k : ℝ))
  have hlam_pos : 0 < lam := lt_min one_pos (div_pos ht hk_pos)
  have hlam_le1 : |-lam| ≤ 1 := by rw [abs_neg, abs_of_pos hlam_pos]; exact min_le_left _ _
  have hmarkov : Real.exp (lam * t) *
      ∑ w ∈ (levelWords k).filter (fun w => t ≤ p * (k : ℝ) - (w.count true : ℝ)), berMass p w ≤
      Real.exp ((k : ℝ) * ((-lam) ^ 2 / 2)) := by
    rw [Finset.mul_sum]
    refine le_trans (Finset.sum_le_sum fun w hw => ?_)
      (le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun w _ _ => mul_nonneg (berMass_nonneg_md hp0 hp1 w) (le_of_lt (Real.exp_pos _))))
        (sum_berMass_exp_le_md hp0 hp1 hlam_le1 k))
    have htw : t ≤ p * (k : ℝ) - (w.count true : ℝ) := (Finset.mem_filter.mp hw).2
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (berMass_nonneg_md hp0 hp1 w)
    have h1 := mul_le_mul_of_nonneg_left htw (le_of_lt hlam_pos)
    linarith only [h1, show -lam * ((w.count true : ℝ) - p * (k : ℝ)) = lam * (p * (k : ℝ) - (w.count true : ℝ)) by ring]
  rw [neg_sq] at hmarkov
  have hbound : ∑ w ∈ (levelWords k).filter (fun w => t ≤ p * (k : ℝ) - (w.count true : ℝ)), berMass p w ≤
      Real.exp ((k : ℝ) * (lam ^ 2 / 2) - lam * t) := by
    have hmul := mul_le_mul_of_nonneg_left hmarkov (le_of_lt (Real.exp_pos (-(lam * t))))
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul, ← Real.exp_add] at hmul
    rwa [show -(lam * t) + (k : ℝ) * (lam ^ 2 / 2) = (k : ℝ) * (lam ^ 2 / 2) - lam * t by ring] at hmul
  refine le_trans hbound (Real.exp_le_exp.mpr ?_)
  by_cases htk : t ≤ (k : ℝ)
  · have hlam_eq : lam = t / (k : ℝ) := min_eq_right ((div_le_one hk_pos).mpr htk)
    rw [hlam_eq]
    have heq : (k : ℝ) * ((t / (k : ℝ)) ^ 2 / 2) - t / (k : ℝ) * t = -(t ^ 2 / (2 * (k : ℝ))) := by
      field_simp [ne_of_gt hk_pos]; ring
    rw [heq]; linarith [min_le_left (t ^ 2 / (2 * (k : ℝ))) (t / 2)]
  · have hkt : (k : ℝ) < t := not_le.mp htk
    have hlam_eq : lam = 1 := min_eq_left (le_of_lt ((one_lt_div hk_pos).mpr hkt))
    rw [hlam_eq]
    have h1 : (k : ℝ) * (1 ^ 2 / 2) - 1 * t ≤ -(t / 2) := by linarith only [hkt]
    linarith [min_le_right (t ^ 2 / (2 * (k : ℝ))) (t / 2), h1]

private theorem berMass_abs_dev_le_md {p t : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {k : ℕ}
    (hk : 1 ≤ k) (ht : 0 < t) :
    ∑ w ∈ (levelWords k).filter (fun w => t ≤ |((w.count true : ℝ) - p * (k : ℝ))|), berMass p w ≤
      2 * Real.exp (-min (t ^ 2 / (2 * (k : ℝ))) (t / 2)) := by
  have hsub : (levelWords k).filter (fun w => t ≤ |((w.count true : ℝ) - p * (k : ℝ))|) ⊆
      (levelWords k).filter (fun w => t ≤ (w.count true : ℝ) - p * (k : ℝ)) ∪
      (levelWords k).filter (fun w => t ≤ p * (k : ℝ) - (w.count true : ℝ)) := by
    intro w hw
    rw [Finset.mem_union]
    have h1 : w ∈ levelWords k := (Finset.mem_filter.mp hw).1
    have h2 : t ≤ |((w.count true : ℝ) - p * (k : ℝ))| := (Finset.mem_filter.mp hw).2
    by_cases hnn : 0 ≤ (w.count true : ℝ) - p * (k : ℝ)
    · left; rw [abs_of_nonneg hnn] at h2; exact Finset.mem_filter.mpr ⟨h1, h2⟩
    · right; rw [abs_of_neg (not_le.mp hnn)] at h2
      exact Finset.mem_filter.mpr ⟨h1, by linarith only [h2]⟩
  have hle1 := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun w _ _ => berMass_nonneg_md hp0 hp1 w)
  set s₁ := (levelWords k).filter (fun w => t ≤ (w.count true : ℝ) - p * (k : ℝ))
  set s₂ := (levelWords k).filter (fun w => t ≤ p * (k : ℝ) - (w.count true : ℝ))
  have hle2 : ∑ w ∈ s₁ ∪ s₂, berMass p w ≤ ∑ w ∈ s₁, berMass p w + ∑ w ∈ s₂, berMass p w := by
    have h1 := Finset.sum_union_inter (s₁ := s₁) (s₂ := s₂) (f := berMass p)
    have h2 : 0 ≤ ∑ w ∈ s₁ ∩ s₂, berMass p w := Finset.sum_nonneg fun w _ => berMass_nonneg_md hp0 hp1 w
    linarith only [h1, h2]
  have hu := berMass_upper_tail_le_md hp0 hp1 hk ht
  have hl := berMass_lower_tail_le_md hp0 hp1 hk ht
  linarith only [hle1, hle2, hu, hl]

/-- Cylinder projection for `berMass p`: lifting a level-`j` event to level `L ≥ j` preserves total `berMass p`. -/
private theorem sum_levelWords_take_berMass_eq_md (p : ℝ) {j L : ℕ} (hjL : j ≤ L)
    (P : List Bool → Prop) :
    ∑ w ∈ (levelWords L).filter (fun w => P (w.take j)), berMass p w =
      ∑ v ∈ (levelWords j).filter P, berMass p v := by
  have hbi : (levelWords L).filter (fun w => P (w.take j)) =
      ((levelWords j).filter P).biUnion (fun v => (levelWords L).filter (fun w => v <+: w)) := by
    ext w
    simp only [Finset.mem_filter, mem_levelWords_iff_md, Finset.mem_biUnion]
    constructor
    · rintro ⟨hlen, hP⟩
      refine ⟨w.take j, ⟨by simp [hlen, hjL], hP⟩, ⟨hlen, List.take_prefix j w⟩⟩
    · rintro ⟨v, ⟨hvlen, hvP⟩, ⟨hwlen, hvpref⟩⟩
      have htake : w.take j = v := by
        rcases hvpref with ⟨t, rfl⟩
        rw [← hvlen, List.take_left]
      exact ⟨hwlen, by rwa [htake]⟩
  have hdisj : Set.PairwiseDisjoint (↑((levelWords j).filter P))
      (fun v => (levelWords L).filter (fun w => v <+: w)) := by
    intro v₁ hv₁ v₂ hv₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro w hw₁ hw₂
    have hlen1 : v₁.length = j := mem_levelWords_iff_md.mp (Finset.mem_filter.mp hv₁).1
    have hlen2 : v₂.length = j := mem_levelWords_iff_md.mp (Finset.mem_filter.mp hv₂).1
    rcases (Finset.mem_filter.mp hw₁).2 with ⟨t₁, ht₁⟩
    rcases (Finset.mem_filter.mp hw₂).2 with ⟨t₂, ht₂⟩
    have h1 : w.take j = v₁ := by rw [← ht₁, ← hlen1, List.take_left]
    have h2 : w.take j = v₂ := by rw [← ht₂, ← hlen2, List.take_left]
    exact hne (h1.symm.trans h2)
  rw [hbi, Finset.sum_biUnion hdisj]
  apply Finset.sum_congr rfl
  intro v hv
  have hvlen : v.length = j := mem_levelWords_iff_md.mp (Finset.mem_filter.mp hv).1
  exact sum_levelWords_filter_prefix_eq_md (berMass p) (berMass_add_md p) v (by omega)

/-- Typical-frequency prefix predicate `typicalGood p w`: for all `j ≤ |w|`, `|S_j(w) - p j| ≤ 8 j^{3/4}`. -/
def typicalGood (p : ℝ) (w : List Bool) : Prop :=
  ∀ j ≤ w.length, |(((w.take j).count true : ℝ) - p * (j : ℝ))| ≤ 8 * (j : ℝ) ^ (3 / 4 : ℝ)

private theorem typicalGood_prefix_closed_md (p : ℝ) :
    ∀ w : List Bool, ∀ a : Bool, typicalGood p (w ++ [a]) → typicalGood p w := by
  intro w a h j hj
  have h1 := h j (by simp; omega)
  have htake : (w ++ [a]).take j = w.take j := List.take_append_of_le_length hj
  rwa [htake] at h1

private theorem sum_inv_sq_le_two_md (L : ℕ) :
    ∑ j ∈ Finset.Icc 1 L, (1 : ℝ) / ((j : ℝ) ^ 2) ≤ 2 := by
  induction L with
  | zero => simp
  | succ L ih =>
      by_cases hL0 : L = 0
      · subst hL0; simp
      · have hL1 : 1 ≤ L := by omega
        have hIcc : Finset.Icc 1 (L + 1) = insert (L + 1) (Finset.Icc 1 L) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp)]
        -- Prove sharper induction `∑_{j=1}^L 1/j^2 ≤ 2 - 1/L`!
        have hsharp : ∀ n : ℕ, 1 ≤ n → ∑ j ∈ Finset.Icc 1 n, (1 : ℝ) / ((j : ℝ) ^ 2) ≤ 2 - 1 / (n : ℝ) := by
          intro n hn
          induction n with
          | zero => omega
          | succ m ihm =>
              by_cases hm0 : m = 0
              · subst hm0; simp; norm_num
              · have hm1 : 1 ≤ m := by omega
                have hI : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
                  ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
                rw [hI, Finset.sum_insert (by simp)]
                have hprev := ihm hm1
                have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
                have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
                have hstep : 1 / ((m + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) := by
                  have hrhs : 1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) = 1 / ((m : ℝ) * ((m + 1 : ℕ) : ℝ)) := by
                    field_simp [ne_of_gt hm_pos, ne_of_gt hm1_pos]; push_cast; ring
                  rw [hrhs]
                  apply one_div_le_one_div_of_le (mul_pos hm_pos hm1_pos)
                  have hlt : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m
                  nlinarith only [hlt, hm1_pos]
                linarith only [hprev, hstep]
        have h1 := hsharp (L + 1) (by omega)
        rw [hIcc, Finset.sum_insert (by simp)] at h1
        have hpos : (0 : ℝ) < 1 / ((L + 1 : ℕ) : ℝ) := by positivity
        linarith only [h1, hpos]

private theorem berMass_typical_ge_half_md {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (L : ℕ) :
    (1 / 2 : ℝ) ≤ ∑ w ∈ (levelWords L).filter (typicalGood p), berMass p w := by
  have hcompl : ∑ w ∈ (levelWords L).filter (typicalGood p), berMass p w +
      ∑ w ∈ (levelWords L).filter (fun w => ¬ typicalGood p w), berMass p w = 1 := by
    rw [Finset.sum_filter_add_sum_filter_not, sum_levelWords_berMass_eq_one_md]
  have hbad_sub : (levelWords L).filter (fun w => ¬ typicalGood p w) ⊆
      (Finset.Icc 1 L).biUnion (fun j =>
        (levelWords L).filter (fun w => 8 * (j : ℝ) ^ (3 / 4 : ℝ) ≤ |(((w.take j).count true : ℝ) - p * (j : ℝ))|)) := by
    intro w hw
    have hlen : w.length = L := mem_levelWords_iff_md.mp (Finset.mem_filter.mp hw).1
    have hnot : ¬ typicalGood p w := (Finset.mem_filter.mp hw).2
    unfold typicalGood at hnot; push Not at hnot
    rcases hnot with ⟨j, hj, hgt⟩
    have hj1 : 1 ≤ j := by
      by_contra h0; have : j = 0 := by omega
      subst this; simp at hgt
    rw [Finset.mem_biUnion]
    exact ⟨j, Finset.mem_Icc.mpr ⟨hj1, by omega⟩,
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).1, le_of_lt hgt⟩⟩
  have hbiUnion_le : ∀ (A : Finset ℕ) (g : ℕ → Finset (List Bool)),
      ∑ w ∈ A.biUnion g, berMass p w ≤ ∑ j ∈ A, ∑ w ∈ g j, berMass p w := by
    intro A g
    induction A using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
        rw [Finset.biUnion_insert, Finset.sum_insert ha]
        have hunion : ∑ w ∈ g a ∪ s.biUnion g, berMass p w ≤
            ∑ w ∈ g a, berMass p w + ∑ w ∈ s.biUnion g, berMass p w := by
          have h1 := Finset.sum_union_inter (s₁ := g a) (s₂ := s.biUnion g) (f := berMass p)
          have h2 : 0 ≤ ∑ w ∈ g a ∩ s.biUnion g, berMass p w :=
            Finset.sum_nonneg fun w _ => berMass_nonneg_md hp0 hp1 w
          linarith only [h1, h2]
        linarith only [hunion, ih]
  have hterm : ∀ j ∈ Finset.Icc 1 L,
      ∑ w ∈ (levelWords L).filter (fun w => 8 * (j : ℝ) ^ (3 / 4 : ℝ) ≤ |(((w.take j).count true : ℝ) - p * (j : ℝ))|),
        berMass p w ≤ (3 / 16 : ℝ) / ((j : ℝ) ^ 2) := by
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hjL : j ≤ L := (Finset.mem_Icc.mp hj).2
    have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj1
    have hj_ge1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
    rw [sum_levelWords_take_berMass_eq_md p hjL
      (fun v => 8 * (j : ℝ) ^ (3 / 4 : ℝ) ≤ |((v.count true : ℝ) - p * (j : ℝ))|)]
    have ht_pos : 0 < 8 * (j : ℝ) ^ (3 / 4 : ℝ) := by positivity
    have htail := berMass_abs_dev_le_md hp0 hp1 hj1 ht_pos
    have hmin_ge : 4 * (j : ℝ) ^ (1 / 2 : ℝ) ≤
        min ((8 * (j : ℝ) ^ (3 / 4 : ℝ)) ^ 2 / (2 * (j : ℝ))) (8 * (j : ℝ) ^ (3 / 4 : ℝ) / 2) := by
      apply le_min
      · have hsq : (8 * (j : ℝ) ^ (3 / 4 : ℝ)) ^ 2 / (2 * (j : ℝ)) = 32 * (j : ℝ) ^ (1 / 2 : ℝ) := by
          have hpow : ((j : ℝ) ^ (3 / 4 : ℝ)) ^ 2 = (j : ℝ) ^ (3 / 2 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hj_pos)]; norm_num
          have hdiv : (j : ℝ) ^ (3 / 2 : ℝ) / (j : ℝ) = (j : ℝ) ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_sub_one (ne_of_gt hj_pos)]; norm_num
          rw [mul_pow, hpow]
          calc 8 ^ 2 * (j : ℝ) ^ (3 / 2 : ℝ) / (2 * (j : ℝ)) = 32 * ((j : ℝ) ^ (3 / 2 : ℝ) / (j : ℝ)) := by
                field_simp [ne_of_gt hj_pos]; ring
            _ = 32 * (j : ℝ) ^ (1 / 2 : ℝ) := by rw [hdiv]
        rw [hsq]
        have hrnn : 0 ≤ (j : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (le_of_lt hj_pos) _
        linarith only [hrnn]
      · have hle : (j : ℝ) ^ (1 / 2 : ℝ) ≤ (j : ℝ) ^ (3 / 4 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hj_ge1 (by norm_num)
        linarith only [hle]
    have hexp_le : Real.exp (-min ((8 * (j : ℝ) ^ (3 / 4 : ℝ)) ^ 2 / (2 * (j : ℝ))) (8 * (j : ℝ) ^ (3 / 4 : ℝ) / 2)) ≤
        Real.exp (-(4 * (j : ℝ) ^ (1 / 2 : ℝ))) := Real.exp_le_exp.mpr (by linarith only [hmin_ge])
    -- Use `e^u ≥ u^4 / 24` with `u = 4 j^{1/2}` (`u^4 / 24 = 256 j^2 / 24 = (32 / 3) j^2`)!
    have hexp4 : (32 / 3 : ℝ) * (j : ℝ) ^ 2 ≤ Real.exp (4 * (j : ℝ) ^ (1 / 2 : ℝ)) := by
      have hu_nn : 0 ≤ 4 * (j : ℝ) ^ (1 / 2 : ℝ) := by positivity
      have h4 := Real.sum_le_exp_of_nonneg hu_nn 5
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, Nat.factorial,
        zero_add, pow_one] at h4
      norm_num at h4
      have hterm4 : (4 * (j : ℝ) ^ (1 / 2 : ℝ)) ^ 4 / 24 = (32 / 3 : ℝ) * (j : ℝ) ^ 2 := by
        rw [mul_pow, ← Real.rpow_natCast ((j : ℝ) ^ (1 / 2 : ℝ)) 4, ← Real.rpow_mul (le_of_lt hj_pos)]
        norm_num; ring
      have hnn1 : 0 ≤ (4 * (j : ℝ) ^ (1 / 2 : ℝ)) ^ 2 / 2 := by positivity
      have hnn2 : 0 ≤ (4 * (j : ℝ) ^ (1 / 2 : ℝ)) ^ 3 / 6 := by positivity
      linarith only [h4, hterm4, hu_nn, hnn1, hnn2]
    have hexp_inv : 2 * Real.exp (-(4 * (j : ℝ) ^ (1 / 2 : ℝ))) ≤ (3 / 16 : ℝ) / ((j : ℝ) ^ 2) := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
      linarith only [hexp4]
    linarith only [htail, hexp_le, hexp_inv]
  have hbad_le : ∑ w ∈ (levelWords L).filter (fun w => ¬ typicalGood p w), berMass p w ≤ 3 / 8 := by
    calc _ ≤ ∑ w ∈ (Finset.Icc 1 L).biUnion (fun j =>
              (levelWords L).filter (fun w => 8 * (j : ℝ) ^ (3 / 4 : ℝ) ≤ |(((w.take j).count true : ℝ) - p * (j : ℝ))|)),
              berMass p w := Finset.sum_le_sum_of_subset_of_nonneg hbad_sub (fun w _ _ => berMass_nonneg_md hp0 hp1 w)
      _ ≤ ∑ j ∈ Finset.Icc 1 L,
            ∑ w ∈ (levelWords L).filter (fun w => 8 * (j : ℝ) ^ (3 / 4 : ℝ) ≤ |(((w.take j).count true : ℝ) - p * (j : ℝ))|),
              berMass p w := hbiUnion_le _ _
      _ ≤ ∑ j ∈ Finset.Icc 1 L, (3 / 16 : ℝ) / ((j : ℝ) ^ 2) := Finset.sum_le_sum hterm
      _ = (3 / 16 : ℝ) * ∑ j ∈ Finset.Icc 1 L, (1 : ℝ) / ((j : ℝ) ^ 2) := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
      _ ≤ (3 / 16 : ℝ) * 2 := mul_le_mul_of_nonneg_left (sum_inv_sq_le_two_md L) (by norm_num)
      _ = 3 / 8 := by norm_num
  linarith only [hcompl, hbad_le]

/-- Elementary sublinear absorption: for `a > 0` and `A ≥ 0`, there is a constant `B ≥ 0` such that
`A * k ^ (3 / 4) ≤ a * k + B` for ALL `k : ℕ`. -/
private theorem rpow_three_quarters_le_linear_add_md {a A : ℝ} (ha : 0 < a) (hA : 0 ≤ A) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ k : ℕ, A * (k : ℝ) ^ (3 / 4 : ℝ) ≤ a * (k : ℝ) + B := by
  set K₀ : ℝ := (A / a) ^ 4 + 1
  have hK₀ : 0 ≤ K₀ := by positivity
  refine ⟨A * K₀ ^ (3 / 4 : ℝ), by positivity, fun k => ?_⟩
  by_cases hk : (k : ℝ) ≤ K₀
  · have h1 : (k : ℝ) ^ (3 / 4 : ℝ) ≤ K₀ ^ (3 / 4 : ℝ) := Real.rpow_le_rpow (Nat.cast_nonneg k) hk (by norm_num)
    have h2 := mul_le_mul_of_nonneg_left h1 hA
    have h3 : 0 ≤ a * (k : ℝ) := mul_nonneg (le_of_lt ha) (Nat.cast_nonneg k)
    linarith only [h2, h3]
  · have hk_gt : K₀ < (k : ℝ) := not_le.mp hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := lt_of_le_of_lt hK₀ hk_gt
    have hge : (A / a) ^ 4 ≤ (k : ℝ) := by linarith only [hk_gt]
    have h14 : A / a ≤ (k : ℝ) ^ (1 / 4 : ℝ) := by
      have h1 := Real.rpow_le_rpow (by positivity) hge (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rw [← Real.rpow_natCast (A / a) 4, ← Real.rpow_mul (by positivity)] at h1
      norm_num at h1; exact h1
    have hA_le : A ≤ a * (k : ℝ) ^ (1 / 4 : ℝ) := by
      have h1 := (div_le_iff₀ ha).mp h14; linarith only [h1]
    have hmul := mul_le_mul_of_nonneg_right hA_le (Real.rpow_nonneg (le_of_lt hk_pos) (3 / 4 : ℝ))
    have hadd : (k : ℝ) ^ (1 / 4 : ℝ) * (k : ℝ) ^ (3 / 4 : ℝ) = (k : ℝ) := by
      rw [← Real.rpow_add hk_pos]; norm_num
    rw [mul_assoc, hadd] at hmul
    have hB_nn : 0 ≤ A * K₀ ^ (3 / 4 : ℝ) := by positivity
    linarith only [hmul, hB_nn]

/-- Exact Frostman upper bound for `berMass p` on any word `w` satisfying `|S_k - p k| ≤ 8 k^{3/4} + D`. -/
private theorem berMass_frostman_of_dev_md {p s D : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hs : s < binEntropy2 p) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : List Bool,
      |((w.count true : ℝ) - p * (w.length : ℝ))| ≤ 8 * (w.length : ℝ) ^ (3 / 4 : ℝ) + D →
      berMass p w ≤ C * (2 : ℝ) ^ (-s * (w.length : ℝ)) := by
  have h1mp : 0 < 1 - p := by linarith only [hp1]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set a : ℝ := (binEntropy2 p - s) * Real.log 2
  have ha : 0 < a := mul_pos (by linarith only [hs]) hlog2
  set Lr : ℝ := |Real.log (p / (1 - p))|
  rcases rpow_three_quarters_le_linear_add_md ha (show 0 ≤ 8 * Lr by positivity) with ⟨B, hB, hB_spec⟩
  refine ⟨Real.exp (B + D * Lr), Real.exp_pos _, fun w hw => ?_⟩
  -- Rewrite `berMass p w` as `exp(-|w| * binEntropy p + (S - p |w|) * log (p / (1 - p)))`!
  have hcnt_sum : w.count true + w.count false = w.length := by
    clear hw
    induction w with
    | nil => simp
    | cons b tl ih => cases b <;> simp <;> omega
  have hber_eq : berMass p w =
      Real.exp (-((w.length : ℝ) * binEntropy2 p * Real.log 2) +
        ((w.count true : ℝ) - p * (w.length : ℝ)) * Real.log (p / (1 - p))) := by
    unfold berMass
    have h1 : p ^ (w.count true) = Real.exp ((w.count true : ℝ) * Real.log p) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hp0]; ring_nf
    have h2 : (1 - p) ^ (w.count false) = Real.exp ((w.count false : ℝ) * Real.log (1 - p)) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos h1mp]; ring_nf
    rw [h1, h2, ← Real.exp_add, binEntropy2_eq hp0 hp1, Real.log_div (ne_of_gt hp0) (ne_of_gt h1mp)]
    congr 1
    have hf : (w.count false : ℝ) = (w.length : ℝ) - (w.count true : ℝ) := by
      have hR : (w.count true : ℝ) + (w.count false : ℝ) = (w.length : ℝ) := by exact_mod_cast hcnt_sum
      linarith only [hR]
    rw [hf]
    field_simp [ne_of_gt hlog2]; ring
  rw [hber_eq]
  have hrhs_eq : Real.exp (B + D * Lr) * (2 : ℝ) ^ (-s * (w.length : ℝ)) =
      Real.exp (B + D * Lr - s * (w.length : ℝ) * Real.log 2) := by
    rw [Real.rpow_def_of_pos two_pos, ← Real.exp_add]; congr 1; ring
  rw [hrhs_eq]
  apply Real.exp_le_exp.mpr
  have hdev : ((w.count true : ℝ) - p * (w.length : ℝ)) * Real.log (p / (1 - p)) ≤
      (8 * (w.length : ℝ) ^ (3 / 4 : ℝ) + D) * Lr := by
    have h1 := le_abs_self (((w.count true : ℝ) - p * (w.length : ℝ)) * Real.log (p / (1 - p)))
    rw [abs_mul] at h1
    have h2 := mul_le_mul_of_nonneg_right hw (abs_nonneg (Real.log (p / (1 - p))))
    exact le_trans h1 h2
  have hsublin := hB_spec w.length
  dsimp only [a] at hsublin
  linarith only [hdev, hsublin]

/-- Lower Hausdorff dimension bound for `bitDriftSet α` (`α ∈ (0, 1)`). -/
theorem bitDriftSet_hausdorffDimLower {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    HasBitHausdorffDimLower (bitDriftSet α) (binEntropy2 α) := by
  intro s hs hzero
  have hsub : treeSet (typicalGood α) ⊆ bitDriftSet α := by
    intro b hb
    rw [bitDriftSet, Set.mem_ofPred_eq, Metric.tendsto_atTop]
    intro ε hε
    refine ⟨⌈(8 / ε) ^ 4⌉₊ + 1, fun k hk => ?_⟩
    have hk1 : 1 ≤ k := by omega
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
    have hdev := hb k k (by rw [prefixList_length_md])
    rw [prefixList_take_md (le_refl k)] at hdev
    rw [Real.dist_eq]
    have hdiv : |((prefixList k b).count true : ℝ) / (k : ℝ) - α| =
        |((prefixList k b).count true : ℝ) - α * (k : ℝ)| / (k : ℝ) := by
      rw [show ((prefixList k b).count true : ℝ) / (k : ℝ) - α =
          (((prefixList k b).count true : ℝ) - α * (k : ℝ)) / (k : ℝ) by field_simp [ne_of_gt hk_pos],
        abs_div, abs_of_pos hk_pos]
    rw [hdiv, div_lt_iff₀ hk_pos]
    have hk_gt : (8 / ε) ^ 4 < (k : ℝ) := by
      have hle : (⌈(8 / ε) ^ 4⌉₊ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hk
      linarith [Nat.le_ceil ((8 / ε) ^ 4)]
    have h14 : 8 / ε < (k : ℝ) ^ (1 / 4 : ℝ) := by
      have hlt := Real.rpow_lt_rpow (by positivity) hk_gt (by norm_num : (0 : ℝ) < 1 / 4)
      rw [← Real.rpow_natCast (8 / ε) 4, ← Real.rpow_mul (by positivity)] at hlt
      norm_num at hlt; exact hlt
    have h8 : 8 < ε * (k : ℝ) ^ (1 / 4 : ℝ) := by
      have := (div_lt_iff₀ hε).mp h14; linarith only [this]
    have hmul := mul_lt_mul_of_pos_right h8 (Real.rpow_pos_of_pos hk_pos (3 / 4 : ℝ))
    have hadd : (k : ℝ) ^ (1 / 4 : ℝ) * (k : ℝ) ^ (3 / 4 : ℝ) = (k : ℝ) := by
      rw [← Real.rpow_add hk_pos]; norm_num
    rw [mul_assoc, hadd] at hmul
    linarith only [hdev, hmul]
  rcases berMass_frostman_of_dev_md (D := 0) h0 h1 hs with ⟨C, hC, hC_spec⟩
  have hfrost : ∀ w : List Bool, typicalGood α w → berMass α w ≤ C * (2 : ℝ) ^ (-s * (w.length : ℝ)) := by
    intro w hw
    have h1 := hw w.length (le_refl _)
    rw [List.take_length] at h1
    exact hC_spec w (by linarith only [h1])
  exact bitHausdorffDim_ge_of_compact_mass (typicalGood α) (typicalGood_prefix_closed_md α)
    (berMass α) (berMass_nonneg_md (le_of_lt h0) (le_of_lt h1)) (berMass_add_md α)
    (by norm_num : (0 : ℝ) < 1 / 2) hC (berMass_typical_ge_half_md (le_of_lt h0) (le_of_lt h1)) hfrost
    (hasBitHausdorffZero_mono_set hsub hzero)

/-- Exact Besicovitch–Eggleston Hausdorff dimension on `ℕ → Bool` for ALL `α ∈ [0, 1]`. -/
theorem bitDriftSet_hausdorffDim {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    HasBitHausdorffDim (bitDriftSet α) (binEntropy2 α) := by
  refine ⟨bitDriftSet_hausdorffDimUpper h0 h1, ?_⟩
  by_cases hα0 : α = 0
  · subst hα0; rw [binEntropy2_zero]
    apply hasBitHausdorffDimLower_zero_of_nonempty
    refine ⟨fun _ => false, ?_⟩
    have hzero : ∀ k : ℕ, ((prefixList k (fun _ => false)).count true : ℝ) / (k : ℝ) = 0 := by
      intro k
      have hcnt : (prefixList k (fun _ => false)).count true = 0 := by
        induction k with
        | zero => simp [prefixList]
        | succ k ih => rw [prefixList_succ_md, List.count_append, ih]; simp
      rw [hcnt, Nat.cast_zero, zero_div]
    exact tendsto_const_nhds.congr (fun k => (hzero k).symm)
  · by_cases hα1 : α = 1
    · subst hα1; rw [binEntropy2_one]
      apply hasBitHausdorffDimLower_zero_of_nonempty
      refine ⟨fun _ => true, ?_⟩
      have hone : ∀ k : ℕ, 1 ≤ k → ((prefixList k (fun _ => true)).count true : ℝ) / (k : ℝ) = 1 := by
        intro k hk
        have hcnt : (prefixList k (fun _ => true)).count true = k := by
          clear hk
          induction k with
          | zero => simp [prefixList]
          | succ k ih => rw [prefixList_succ_md, List.count_append, ih]; simp
        rw [hcnt, div_self (Nat.cast_ne_zero.mpr (by omega))]
      exact tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨1, fun k hk => (hone k hk).symm⟩)
    · exact bitDriftSet_hausdorffDimLower (lt_of_le_of_ne h0 (Ne.symm hα0)) (lt_of_le_of_ne h1 hα1)

/-- **Theorem 2.1 (`collatzDriftSet_hausdorffDim`) — Exact Besicovitch–Eggleston Collatz Multifractal Spectrum**:
For EVERY `α ∈ [0, 1]`, the set `collatzDriftSet α ⊆ ℤ_[2]` of `2`-adic Collatz orbits with asymptotic
odd-step density `α` has exact `2`-adic Hausdorff dimension `binEntropy2 α`. -/
theorem collatzDriftSet_hausdorffDim {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    HasTwoAdicHausdorffDim (collatzDriftSet α) (binEntropy2 α) := by
  rw [collatzDriftSet_eq_preimage_Phi, twoAdicHausdorffDim_preimage_Phi,
    hasTwoAdicHausdorffDim_image_padicOfBits]
  exact bitDriftSet_hausdorffDim h0 h1

/-- Extreme drift `α = 0` (`collatzDriftSet 0`) has `2`-adic Hausdorff dimension `0`. -/
theorem collatzDriftSet_zero_hausdorffDim : HasTwoAdicHausdorffDim (collatzDriftSet 0) 0 := by
  simpa only [binEntropy2_zero] using collatzDriftSet_hausdorffDim (le_refl 0) zero_le_one

/-- Extreme drift `α = 1` (`collatzDriftSet 1`) has `2`-adic Hausdorff dimension `0`. -/
theorem collatzDriftSet_one_hausdorffDim : HasTwoAdicHausdorffDim (collatzDriftSet 1) 0 := by
  simpa only [binEntropy2_one] using collatzDriftSet_hausdorffDim zero_le_one (le_refl 1)

/-- Typical Collatz drift `α = 1/2` (`collatzDriftSet (1/2)`) has full `2`-adic Hausdorff dimension `1`. -/
theorem collatzDriftSet_half_hausdorffDim : HasTwoAdicHausdorffDim (collatzDriftSet (1 / 2 : ℝ)) 1 := by
  simpa only [binEntropy2_half] using collatzDriftSet_hausdorffDim (α := (1 / 2 : ℝ)) (by norm_num) (by norm_num)

end BesicovitchEgglestonCollatzSpectrum

/-! ## §3. Exact 3-Regime `q x + 1` Terras Infinite-Stopping-Time Phase Transition at `q = 4` -/

section TerrasThreeRegimePhaseTransition

/-- Finite-horizon `q x + 1` Terras survival prefix predicate: `∀ j ≤ |w|, 2 ^ j ≤ q ^ (#1(w.take j))`. -/
def bitTerrasSurvPrefix (q : ℕ) (w : List Bool) : Prop :=
  ∀ j ≤ w.length, 2 ^ j ≤ q ^ ((w.take j).count true)

/-- Binary `q x + 1` Terras infinite-stopping-time survival set `S_∞^{(q)} ⊆ ℕ → Bool`. -/
def bitTerrasSurvSet (q : ℕ) : Set (ℕ → Bool) :=
  treeSet (bitTerrasSurvPrefix q)

/-- Exact count `z_k^{(q)}` of level-`k` binary words surviving the `q x + 1` Terras criterion through step `k`. -/
noncomputable def bitTerrasSurvCount (q k : ℕ) : ℕ :=
  ((levelWords k).filter (bitTerrasSurvPrefix q)).card

/-- Level-`k` `2`-adic Haar density `z_k^{(q)} / 2 ^ k` of the `q x + 1` Terras survival set. -/
noncomputable def terrasHaarDensity (q k : ℕ) : ℝ :=
  (bitTerrasSurvCount q k : ℝ) / (2 : ℝ) ^ k

/-- `2`-adic `q x + 1` Terras infinite-stopping-time survival set `S_∞^{(q)} ⊆ ℤ_[2]`. -/
noncomputable def terrasSurvSet (q : ℕ) : Set ℤ_[2] :=
  padicOfBits '' bitTerrasSurvSet q

/-- Direct Collatz (`3x + 1`) Terras infinite-stopping-time survival set on `ℤ_[2]`:
all `2`-adic integers `x` whose compressed Collatz orbit satisfies `3^{S_k(x)} ≥ 2^k` for all `k`. -/
def collatzTerrasSurvSet : Set ℤ_[2] :=
  {x : ℤ_[2] | ∀ k : ℕ, 2 ^ k ≤ 3 ^ (collatzOddCount2 k x)}

/-! #### Exact Bridges Between `collatzTerrasSurvSet`, `terrasSurvSet`, `bitTerrasSurvSet`, and `bitTerrasSurvCount` -/

private theorem bitTerrasSurvPrefix_prefix_closed_md (q : ℕ) :
    ∀ w : List Bool, ∀ a : Bool, bitTerrasSurvPrefix q (w ++ [a]) → bitTerrasSurvPrefix q w := by
  intro w a h j hj
  have h1 := h j (by simp; omega)
  rwa [List.take_append_of_le_length hj] at h1

theorem collatzTerrasSurvSet_eq_preimage_Phi :
    collatzTerrasSurvSet = Phi ⁻¹' (terrasSurvSet 3) := by
  ext x
  simp only [collatzTerrasSurvSet, Set.mem_ofPred_eq, Set.mem_preimage, terrasSurvSet,
    Set.mem_image, bitTerrasSurvSet, treeSet, bitTerrasSurvPrefix]
  constructor
  · intro hx
    refine ⟨bitsOfPadic (Phi x), fun k j hj => ?_, padicOfBits_bitsOfPadic (Phi x)⟩
    rw [prefixList_length_md] at hj
    rw [prefixList_take_md hj, ← collatzOddCount2_eq_prefixList_count_Phi_md j x]
    exact hx j
  · rintro ⟨b, hb, hbp⟩ k
    have hbeq : b = bitsOfPadic (Phi x) := by rw [← hbp, bitsOfPadic_padicOfBits]
    subst hbeq
    have h1 := hb k k (by rw [prefixList_length_md])
    rw [prefixList_take_md (le_refl k), ← collatzOddCount2_eq_prefixList_count_Phi_md k x] at h1
    exact h1

/-- Every surviving length-`k` prefix extends to an infinite surviving sequence by appending `true`s (`q ≥ 2`). -/
theorem padicCoverCount_terrasSurvSet_eq {q : ℕ} (hq : 2 ≤ q) (k : ℕ) :
    padicCoverCount (terrasSurvSet q) k = bitTerrasSurvCount q k := by
  unfold terrasSurvSet bitTerrasSurvCount
  rw [padicCoverCount_image_padicOfBits]
  congr 1
  ext w
  simp only [Finset.mem_filter, mem_levelWords_iff_md]
  constructor
  · rintro ⟨hlen, ⟨b, hbcyl, hbS⟩⟩
    refine ⟨hlen, ?_⟩
    have hpw : prefixList k b = w := by rw [← hlen]; exact (mem_bitCyl_iff_prefixList_md w b).mp hbcyl
    rw [← hpw]; exact hbS k
  · rintro ⟨hlen, hsurv⟩
    refine ⟨hlen, ⟨fun i => w.getD i true, ?_, ?_⟩⟩
    · intro i hi
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    · intro m j hj
      rw [prefixList_length_md] at hj
      rw [prefixList_take_md hj]
      by_cases hjk : j ≤ k
      · have htake : prefixList j (fun i => w.getD i true) = w.take j := by
          apply List.ext_getElem
          · simp [prefixList, hlen, hjk]
          · intro i h1 h2
            rw [prefixList_getElem_md, List.getElem_take]
            have hiw : i < w.length := by simp [prefixList] at h1; omega
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiw]
        rw [htake]; exact hsurv j (by omega)
      · have hkj : k ≤ j := by omega
        have hsplit : prefixList j (fun i => w.getD i true) = w ++ List.replicate (j - k) true := by
          apply List.ext_getElem
          · simp [prefixList, hlen]; omega
          · intro i h1 h2
            rw [prefixList_getElem_md]
            by_cases hik : i < w.length
            · rw [List.getElem_append_left hik]
              simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hik]
            · rw [List.getElem_append_right (not_lt.mp hik), List.getElem_replicate]
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.mp hik)]; rfl
        rw [hsplit, List.count_append, List.count_replicate_self, pow_add]
        have hbase : 2 ^ k ≤ q ^ (w.count true) := by
          have := hsurv k (by omega); rwa [← hlen, List.take_length, hlen] at this
        have htail : 2 ^ (j - k) ≤ q ^ (j - k) := Nat.pow_le_pow_left hq (j - k)
        calc 2 ^ j = 2 ^ k * 2 ^ (j - k) := by rw [← pow_add, Nat.add_sub_of_le hkj]
          _ ≤ q ^ (w.count true) * q ^ (j - k) := Nat.mul_le_mul hbase htail

theorem padicCoverCount_collatzTerrasSurvSet_eq (k : ℕ) :
    padicCoverCount collatzTerrasSurvSet k = bitTerrasSurvCount 3 k := by
  rw [collatzTerrasSurvSet_eq_preimage_Phi]
  have h1 : padicCoverCount (Phi ⁻¹' terrasSurvSet 3) k = padicCoverCount (terrasSurvSet 3) k := by
    have hEq : Phi '' (Phi ⁻¹' terrasSurvSet 3) = terrasSurvSet 3 := Set.image_preimage_eq _ Phi_bijective.2
    conv_rhs => rw [← hEq]
    exact (padicCoverCount_isometry isometry_Phi _ k).symm
  rw [h1, padicCoverCount_terrasSurvSet_eq (by omega)]

/-! #### Unified `1^{m₀}` + Compact Typical-Tail Lower Bound for ALL `q ≥ 3` and `p ∈ (log 2 / log q, 1)` -/

private def prefTypicalGood_md (m₀ : ℕ) (p : ℝ) (w : List Bool) : Prop :=
  (∀ i, i < min w.length m₀ → w.getD i false = true) ∧
  (∀ j, m₀ ≤ j → j ≤ w.length →
    |(((w.take j).count true : ℝ) - ((m₀ : ℝ) + p * ((j - m₀ : ℕ) : ℝ)))| ≤
      8 * ((j - m₀ : ℕ) : ℝ) ^ (3 / 4 : ℝ))

private theorem prefTypicalGood_prefix_closed_md (m₀ : ℕ) (p : ℝ) :
    ∀ w : List Bool, ∀ a : Bool, prefTypicalGood_md m₀ p (w ++ [a]) → prefTypicalGood_md m₀ p w := by
  intro w a ⟨h1, h2⟩
  refine ⟨fun i hi => ?_, fun j hjm hjw => ?_⟩
  · have hiw : i < w.length := lt_of_lt_of_le hi (Nat.min_le_left _ _)
    have hi' : i < min (w ++ [a]).length m₀ := by simp; omega
    have hget := h1 i hi'
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega : i < (w ++ [a]).length),
      List.getElem_append_left hiw] at hget
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiw] using hget
  · have h := h2 j hjm (by simp; omega)
    rwa [List.take_append_of_le_length hjw] at h

private theorem prefTypicalGood_mass_ge_md (m₀ : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (L : ℕ) :
    (1 / 2 : ℝ) * p ^ m₀ ≤ ∑ w ∈ (levelWords L).filter (prefTypicalGood_md m₀ p), berMass p w := by
  by_cases hLm : L ≤ m₀
  · set w0 : List Bool := List.replicate L true
    have hw0_mem : w0 ∈ (levelWords L).filter (prefTypicalGood_md m₀ p) := by
      refine Finset.mem_filter.mpr ⟨mem_levelWords_iff_md.mpr (by simp [w0]), ?_, ?_⟩
      · intro i hi
        have hiL : i < L := lt_of_lt_of_le hi (by simp [w0])
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [w0]; exact hiL)]
        simp [w0]
      · intro j hjm hjw
        have hjeq : j = m₀ := by simp [w0] at hjw; omega
        have hLeq : L = m₀ := by simp [w0] at hjw; omega
        subst hjeq; subst hLeq
        simp [w0]
    have hle := Finset.single_le_sum (f := berMass p) (fun w _ => berMass_nonneg_md hp0 hp1 w) hw0_mem
    have hw0_mass : berMass p w0 = p ^ L := by
      unfold berMass; simp [w0, List.count_replicate]
    have hp_pow : p ^ m₀ ≤ p ^ L := pow_le_pow_of_le_one hp0 hp1 hLm
    have hnn : 0 ≤ p ^ m₀ := pow_nonneg hp0 m₀
    linarith only [hle, hw0_mass, hp_pow, hnn]
  · have hmL : m₀ ≤ L := by omega
    set S_typ : Finset (List Bool) := (levelWords (L - m₀)).filter (typicalGood p)
    set f : List Bool → List Bool := fun v => List.replicate m₀ true ++ v
    have hsub : S_typ.image f ⊆ (levelWords L).filter (prefTypicalGood_md m₀ p) := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨v, hv, rfl⟩
      have hvlen : v.length = L - m₀ := mem_levelWords_iff_md.mp (Finset.mem_filter.mp hv).1
      have hvtyp : typicalGood p v := (Finset.mem_filter.mp hv).2
      refine Finset.mem_filter.mpr ⟨mem_levelWords_iff_md.mpr (by simp [f, hvlen]; omega), ?_, ?_⟩
      · intro i hi
        have him : i < m₀ := lt_of_lt_of_le hi (Nat.min_le_right _ _)
        have hlen_lt : i < (List.replicate m₀ true ++ v).length := by simp; omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen_lt,
          List.getElem_append_left (by simp; exact him)]
        simp
      · intro j hjm hjw
        have htake : (List.replicate m₀ true ++ v).take j = List.replicate m₀ true ++ v.take (j - m₀) := by
          rw [List.take_append]; simp [hjm]
        rw [htake, List.count_append, List.count_replicate_self, Nat.cast_add]
        have hrew : (m₀ : ℝ) + ((v.take (j - m₀)).count true : ℝ) - ((m₀ : ℝ) + p * ((j - m₀ : ℕ) : ℝ)) =
            ((v.take (j - m₀)).count true : ℝ) - p * ((j - m₀ : ℕ) : ℝ) := by ring
        rw [hrew]
        exact hvtyp (j - m₀) (by simp [f, hvlen] at hjw; omega)
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun w _ _ => berMass_nonneg_md hp0 hp1 w)
    have hinj : Function.Injective f := fun _ _ h => List.append_cancel_left h
    rw [Finset.sum_image (fun _ _ _ _ h => hinj h)] at hle
    have hmul : ∑ v ∈ S_typ, berMass p (f v) = p ^ m₀ * ∑ v ∈ S_typ, berMass p v := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro v _
      dsimp only [f]; rw [berMass_append_md]
      have hrep : berMass p (List.replicate m₀ true) = p ^ m₀ := by unfold berMass; simp [List.count_replicate]
      rw [hrep]
    rw [hmul] at hle
    have htyp := berMass_typical_ge_half_md hp0 hp1 (L - m₀)
    have hmul2 := mul_le_mul_of_nonneg_left htyp (pow_nonneg hp0 m₀)
    linarith only [hle, hmul2]

/-- Unified `q ≥ 3`, `p ∈ (log 2 / log q, 1)` compact lower-bound engine: yields both a positive-mass
compact subset inside `bitTerrasSurvSet q` AND quantitative Hausdorff + counting lower bounds for every `s < H_2(p)`. -/
private theorem terras_compact_lower_engine_md {q : ℕ} (hq : 3 ≤ q) {p : ℝ}
    (hp_gt : Real.log 2 / Real.log (q : ℝ) < p) (hp1 : p < 1) :
    ∃ m₀ : ℕ,
      (∀ w : List Bool, prefTypicalGood_md m₀ p w → bitTerrasSurvPrefix q w) ∧
      (∀ L : ℕ, (1 / 2 : ℝ) * p ^ m₀ ≤ ∑ w ∈ (levelWords L).filter (prefTypicalGood_md m₀ p), berMass p w) ∧
      (∀ s : ℝ, s < binEntropy2 p →
        ¬ HasBitHausdorffZero (bitTerrasSurvSet q) s ∧
        ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ L : ℕ, c₀ * (2 : ℝ) ^ (s * (L : ℝ)) ≤ (bitTerrasSurvCount q L : ℝ)) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq_gt2 : (2 : ℝ) < (q : ℝ) := by exact_mod_cast (show 2 < q by omega)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogq : 0 < Real.log (q : ℝ) := Real.log_pos (by linarith only [hq_gt2])
  set θ : ℝ := Real.log 2 / Real.log (q : ℝ)
  have hθ0 : 0 < θ := div_pos hlog2 hlogq
  have hθ1 : θ < 1 := (div_lt_one hlogq).mpr (Real.log_lt_log two_pos hq_gt2)
  have hp0 : 0 < p := lt_trans hθ0 hp_gt
  have hδ : 0 < p - θ := by linarith only [hp_gt]
  rcases rpow_three_quarters_le_linear_add_md hδ (by norm_num : (0 : ℝ) ≤ 8) with ⟨B, hB, hB_spec⟩
  set m₀ : ℕ := ⌈B / (1 - θ)⌉₊ + 1
  have hm₀_ge : B ≤ (1 - θ) * (m₀ : ℝ) := by
    have h1 : B / (1 - θ) ≤ (m₀ : ℝ) := le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (Nat.le_succ _))
    have h2 := (div_le_iff₀ (show 0 < 1 - θ by linarith only [hθ1])).mp h1
    linarith only [h2]
  have hsurv : ∀ w : List Bool, prefTypicalGood_md m₀ p w → bitTerrasSurvPrefix q w := by
    intro w ⟨hpref, htail⟩ j hj
    by_cases hjm : j ≤ m₀
    · have hcnt : (w.take j).count true = j := by
        have htake_eq : w.take j = List.replicate j true := by
          apply List.ext_getElem
          · simp [hj]
          · intro i h1 h2
            rw [List.getElem_take, List.getElem_replicate]
            have hi : i < min w.length m₀ := by simp [hj] at h1; omega
            have hget := hpref i hi
            have hiw : i < w.length := lt_of_lt_of_le hi (Nat.min_le_left _ _)
            simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiw] using hget
        rw [htake_eq, List.count_replicate_self]
      rw [hcnt]
      exact Nat.pow_le_pow_left (by omega : 2 ≤ q) j
    · have hm_le_j : m₀ ≤ j := by omega
      have hdev := (abs_le.mp (htail j hm_le_j hj)).1
      have hsub := hB_spec (j - m₀)
      have hj_eq : (j : ℝ) = (m₀ : ℝ) + ((j - m₀ : ℕ) : ℝ) := by exact_mod_cast (Nat.add_sub_of_le hm_le_j).symm
      have hS_ge : θ * (j : ℝ) ≤ ((w.take j).count true : ℝ) := by
        rw [hj_eq]; linarith only [hdev, hsub, hm₀_ge]
      have hlog_le : (j : ℝ) * Real.log 2 ≤ ((w.take j).count true : ℝ) * Real.log (q : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_right hS_ge (le_of_lt hlogq)
        have hθmul : θ * (j : ℝ) * Real.log (q : ℝ) = (j : ℝ) * Real.log 2 := by
          dsimp only [θ]; field_simp [ne_of_gt hlogq]
        linarith only [hmul, hθmul]
      have hexp := Real.exp_le_exp.mpr hlog_le
      have h2eq : Real.exp ((j : ℝ) * Real.log 2) = (2 : ℝ) ^ j := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos two_pos]; ring_nf
      have hqeq : Real.exp (((w.take j).count true : ℝ) * Real.log (q : ℝ)) = (q : ℝ) ^ ((w.take j).count true) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos hq_pos]; ring_nf
      rw [h2eq, hqeq] at hexp
      exact_mod_cast hexp
  have hmass : ∀ L : ℕ, (1 / 2 : ℝ) * p ^ m₀ ≤ ∑ w ∈ (levelWords L).filter (prefTypicalGood_md m₀ p), berMass p w :=
    fun L => prefTypicalGood_mass_ge_md m₀ (le_of_lt hp0) (le_of_lt hp1) L
  refine ⟨m₀, hsurv, hmass, fun s hs => ?_⟩
  rcases berMass_frostman_of_dev_md (D := (m₀ : ℝ)) hp0 hp1 hs with ⟨C, hC, hC_spec⟩
  have hfrost : ∀ w : List Bool, prefTypicalGood_md m₀ p w → berMass p w ≤ C * (2 : ℝ) ^ (-s * (w.length : ℝ)) := by
    intro w hw
    apply hC_spec w
    by_cases hwm : w.length ≤ m₀
    · have h1 : (0 : ℝ) ≤ (w.count true : ℝ) := Nat.cast_nonneg _
      have h2 : (w.count true : ℝ) ≤ (w.length : ℝ) := Nat.cast_le.mpr List.count_le_length
      have h3 : (w.length : ℝ) ≤ (m₀ : ℝ) := Nat.cast_le.mpr hwm
      have h4 : 0 ≤ 8 * (w.length : ℝ) ^ (3 / 4 : ℝ) := by positivity
      rw [abs_le]
      constructor <;> nlinarith only [h1, h2, h3, h4, hp0, hp1]
    · have hm_le_w : m₀ ≤ w.length := by omega
      have hdev := hw.2 w.length hm_le_w (le_refl _)
      rw [List.take_length] at hdev
      have htri : |((w.count true : ℝ) - p * (w.length : ℝ))| ≤
          |((w.count true : ℝ) - ((m₀ : ℝ) + p * ((w.length - m₀ : ℕ) : ℝ)))| + (1 - p) * (m₀ : ℝ) := by
        have hw_eq : (w.length : ℝ) = (m₀ : ℝ) + ((w.length - m₀ : ℕ) : ℝ) := by
          exact_mod_cast (Nat.add_sub_of_le hm_le_w).symm
        have heq : (w.count true : ℝ) - p * (w.length : ℝ) =
            ((w.count true : ℝ) - ((m₀ : ℝ) + p * ((w.length - m₀ : ℕ) : ℝ))) + (1 - p) * (m₀ : ℝ) := by
          rw [hw_eq]; ring
        rw [heq]
        have hnn : 0 ≤ (1 - p) * (m₀ : ℝ) := mul_nonneg (by linarith only [hp1]) (Nat.cast_nonneg m₀)
        exact le_trans (abs_add_le _ _) (by rw [abs_of_nonneg hnn])
      have hrpow_le : ((w.length - m₀ : ℕ) : ℝ) ^ (3 / 4 : ℝ) ≤ (w.length : ℝ) ^ (3 / 4 : ℝ) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (Nat.sub_le _ _)) (by norm_num)
      have hm_le : (1 - p) * (m₀ : ℝ) ≤ (m₀ : ℝ) := by nlinarith only [hp0, (Nat.cast_nonneg m₀ : (0 : ℝ) ≤ (m₀ : ℝ))]
      linarith only [htri, hdev, hrpow_le, hm_le]
  have hsub_tree : treeSet (prefTypicalGood_md m₀ p) ⊆ bitTerrasSurvSet q := fun b hb k => hsurv _ (hb k)
  constructor
  · intro hzero
    exact bitHausdorffDim_ge_of_compact_mass (prefTypicalGood_md m₀ p) (prefTypicalGood_prefix_closed_md m₀ p)
      (berMass p) (berMass_nonneg_md (le_of_lt hp0) (le_of_lt hp1)) (berMass_add_md p)
      (by positivity : (0 : ℝ) < (1 / 2) * p ^ m₀) hC hmass hfrost
      (hasBitHausdorffZero_mono_set hsub_tree hzero)
  · refine ⟨(1 / 2 : ℝ) * p ^ m₀ / C, by positivity, fun L => ?_⟩
    have hmassL := hmass L
    have hsum_le : ∑ w ∈ (levelWords L).filter (prefTypicalGood_md m₀ p), berMass p w ≤
        (((levelWords L).filter (prefTypicalGood_md m₀ p)).card : ℝ) * (C * (2 : ℝ) ^ (-s * (L : ℝ))) := by
      calc _ ≤ ∑ w ∈ (levelWords L).filter (prefTypicalGood_md m₀ p), (C * (2 : ℝ) ^ (-s * (L : ℝ))) := by
            apply Finset.sum_le_sum; intro w hw
            have hlen : w.length = L := mem_levelWords_iff_md.mp (Finset.mem_filter.mp hw).1
            simpa only [hlen] using hfrost w (Finset.mem_filter.mp hw).2
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have hcard_le : (((levelWords L).filter (prefTypicalGood_md m₀ p)).card : ℝ) ≤ (bitTerrasSurvCount q L : ℝ) := by
      unfold bitTerrasSurvCount
      have hsub_f : (levelWords L).filter (prefTypicalGood_md m₀ p) ⊆ (levelWords L).filter (bitTerrasSurvPrefix q) :=
        fun w hw => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).1, hsurv w (Finset.mem_filter.mp hw).2⟩
      exact_mod_cast Finset.card_le_card hsub_f
    have hle_tot : (1 / 2 : ℝ) * p ^ m₀ ≤ (bitTerrasSurvCount q L : ℝ) * (C * (2 : ℝ) ^ (-s * (L : ℝ))) :=
      le_trans hmassL (le_trans hsum_le (mul_le_mul_of_nonneg_right hcard_le (by positivity)))
    have hmul := mul_le_mul_of_nonneg_right hle_tot (show 0 ≤ (2 : ℝ) ^ (s * (L : ℝ)) / C by positivity)
    have hLHS : (1 / 2 : ℝ) * p ^ m₀ * ((2 : ℝ) ^ (s * (L : ℝ)) / C) =
        (1 / 2 : ℝ) * p ^ m₀ / C * (2 : ℝ) ^ (s * (L : ℝ)) := by ring
    have hRHS : (bitTerrasSurvCount q L : ℝ) * (C * (2 : ℝ) ^ (-s * (L : ℝ))) * ((2 : ℝ) ^ (s * (L : ℝ)) / C) =
        (bitTerrasSurvCount q L : ℝ) := by
      have hpow : (2 : ℝ) ^ (-s * (L : ℝ)) * (2 : ℝ) ^ (s * (L : ℝ)) = 1 := by
        rw [← Real.rpow_add two_pos]; simp
      calc _ = (bitTerrasSurvCount q L : ℝ) * (C / C) * ((2 : ℝ) ^ (-s * (L : ℝ)) * (2 : ℝ) ^ (s * (L : ℝ))) := by ring
        _ = (bitTerrasSurvCount q L : ℝ) := by rw [div_self (ne_of_gt hC), hpow, mul_one, mul_one]
    linarith only [hmul, hLHS, hRHS]

/-! #### Elementary 3-Term Rational-Log Bounds & Certified Brackets for `H_2(log 2 / log 3)` -/

private theorem log_one_add_div_one_sub_bounds_md {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    2 * (t + t ^ 3 / 3 + t ^ 5 / 5) ≤ Real.log ((1 + t) / (1 - t)) ∧
    Real.log ((1 + t) / (1 - t)) ≤ 2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / (7 * (1 - t ^ 2))) := by
  have h1mt2_pos : 0 < 1 - t ^ 2 := by nlinarith only [ht0, ht1]
  have hlog_eq : ∀ x ∈ Set.Icc (0 : ℝ) t, Real.log ((1 + x) / (1 - x)) = Real.log (1 + x) - Real.log (1 - x) := by
    intro x hx
    exact Real.log_div (by linarith only [hx.1]) (by linarith only [hx.2, ht1])
  have hderiv_log : ∀ x ∈ Set.Icc (0 : ℝ) t,
      HasDerivAt (fun y : ℝ => Real.log (1 + y) - Real.log (1 - y)) (2 / (1 - x ^ 2)) x := by
    intro x hx
    have h1 : HasDerivAt (fun y : ℝ => Real.log (1 + y)) (1 / (1 + x)) x :=
      ((hasDerivAt_id' x).const_add 1).log (by linarith only [hx.1])
    have h2 : HasDerivAt (fun y : ℝ => Real.log (1 - y)) (-1 / (1 - x)) x :=
      ((hasDerivAt_id' x).const_sub 1).log (by linarith only [hx.2, ht1])
    have hsub := h1.sub h2
    have heq : 1 / (1 + x) - -1 / (1 - x) = 2 / (1 - x ^ 2) := by
      have hne1 : 1 + x ≠ 0 := by linarith only [hx.1]
      have hne2 : 1 - x ≠ 0 := by linarith only [hx.2, ht1]
      have hne3 : 1 - x ^ 2 ≠ 0 := by nlinarith only [hx.1, hx.2, ht1]
      field_simp [hne1, hne2, hne3]; ring
    rwa [heq] at hsub
  have hderiv_poly : ∀ x : ℝ,
      HasDerivAt (fun y : ℝ => 2 * (y + y ^ 3 / 3 + y ^ 5 / 5)) (2 * (1 + x ^ 2 + x ^ 4)) x := by
    intro x
    have h1 : HasDerivAt (fun y : ℝ => y) 1 x := hasDerivAt_id' x
    have h3 : HasDerivAt (fun y : ℝ => y ^ 3 / 3) (x ^ 2) x := by
      have := (hasDerivAt_pow 3 x).div_const 3
      convert this using 1; norm_num
    have h5 : HasDerivAt (fun y : ℝ => y ^ 5 / 5) (x ^ 4) x := by
      have := (hasDerivAt_pow 5 x).div_const 5
      convert this using 1; norm_num
    exact ((h1.add h3).add h5).const_mul 2
  constructor
  · let f : ℝ → ℝ := fun y => (Real.log (1 + y) - Real.log (1 - y)) - 2 * (y + y ^ 3 / 3 + y ^ 5 / 5)
    have hderiv_f : ∀ x ∈ Set.Icc (0 : ℝ) t,
        HasDerivAt f (2 / (1 - x ^ 2) - 2 * (1 + x ^ 2 + x ^ 4)) x :=
      fun x hx => (hderiv_log x hx).sub (hderiv_poly x)
    have hmono : MonotoneOn f (Set.Icc 0 t) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
      · exact fun x hx => (hderiv_f x hx).continuousAt.continuousWithinAt
      · rw [interior_Icc]
        exact fun x hx => (hderiv_f x (Set.Ioo_subset_Icc_self hx)).differentiableAt.differentiableWithinAt
      · rw [interior_Icc]
        intro x hx
        have hx' := Set.Ioo_subset_Icc_self hx
        rw [(hderiv_f x hx').deriv]
        have h1mx2 : 0 < 1 - x ^ 2 := by nlinarith only [hx'.1, hx'.2, ht1]
        have heq : 2 / (1 - x ^ 2) - 2 * (1 + x ^ 2 + x ^ 4) = 2 * x ^ 6 / (1 - x ^ 2) := by
          field_simp [ne_of_gt h1mx2]; ring
        rw [heq]; positivity
    have h0le := hmono ⟨le_refl 0, ht0⟩ ⟨ht0, le_refl t⟩ ht0
    have hf0 : f 0 = 0 := by simp [f]
    rw [hf0] at h0le
    dsimp only [f] at h0le
    rw [hlog_eq t ⟨ht0, le_refl t⟩]
    linarith only [h0le]
  · let g : ℝ → ℝ := fun y =>
      2 * (y + y ^ 3 / 3 + y ^ 5 / 5 + y ^ 7 / (7 * (1 - t ^ 2))) - (Real.log (1 + y) - Real.log (1 - y))
    have hderiv_g : ∀ x ∈ Set.Icc (0 : ℝ) t,
        HasDerivAt g (2 * (1 + x ^ 2 + x ^ 4 + x ^ 6 / (1 - t ^ 2)) - 2 / (1 - x ^ 2)) x := by
      intro x hx
      have h7 : HasDerivAt (fun y : ℝ => y ^ 7 / (7 * (1 - t ^ 2))) (x ^ 6 / (1 - t ^ 2)) x := by
        have := (hasDerivAt_pow 7 x).div_const (7 * (1 - t ^ 2))
        convert this using 1; field_simp [ne_of_gt h1mt2_pos]; norm_num; ring
      have hp := hderiv_poly x
      have hsum : HasDerivAt (fun y : ℝ => 2 * (y + y ^ 3 / 3 + y ^ 5 / 5 + y ^ 7 / (7 * (1 - t ^ 2))))
          (2 * (1 + x ^ 2 + x ^ 4 + x ^ 6 / (1 - t ^ 2))) x := by
        have hrew : (fun y : ℝ => 2 * (y + y ^ 3 / 3 + y ^ 5 / 5 + y ^ 7 / (7 * (1 - t ^ 2)))) =
            (fun y : ℝ => 2 * (y + y ^ 3 / 3 + y ^ 5 / 5) + 2 * (y ^ 7 / (7 * (1 - t ^ 2)))) := by
          funext y; ring
        rw [hrew]
        convert hp.add (h7.const_mul 2) using 1; ring
      exact hsum.sub (hderiv_log x hx)
    have hmono : MonotoneOn g (Set.Icc 0 t) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
      · exact fun x hx => (hderiv_g x hx).continuousAt.continuousWithinAt
      · rw [interior_Icc]
        exact fun x hx => (hderiv_g x (Set.Ioo_subset_Icc_self hx)).differentiableAt.differentiableWithinAt
      · rw [interior_Icc]
        intro x hx
        have hx' := Set.Ioo_subset_Icc_self hx
        rw [(hderiv_g x hx').deriv]
        have h1mx2 : 0 < 1 - x ^ 2 := by nlinarith only [hx'.1, hx'.2, ht1]
        have heq : 2 * (1 + x ^ 2 + x ^ 4 + x ^ 6 / (1 - t ^ 2)) - 2 / (1 - x ^ 2) =
            2 * x ^ 6 * (t ^ 2 - x ^ 2) / ((1 - t ^ 2) * (1 - x ^ 2)) := by
          field_simp [ne_of_gt h1mt2_pos, ne_of_gt h1mx2]; ring
        rw [heq]
        have hnum : 0 ≤ 2 * x ^ 6 * (t ^ 2 - x ^ 2) :=
          mul_nonneg (by positivity) (by nlinarith only [hx'.1, hx'.2])
        exact div_nonneg hnum (mul_nonneg (le_of_lt h1mt2_pos) (le_of_lt h1mx2))
    have h0le := hmono ⟨le_refl 0, ht0⟩ ⟨ht0, le_refl t⟩ ht0
    have hg0 : g 0 = 0 := by simp [g]
    rw [hg0] at h0le
    dsimp only [g] at h0le
    rw [hlog_eq t ⟨ht0, le_refl t⟩]
    linarith only [h0le]

private theorem log_rat_bounds_md {r : ℝ} (hr : 1 ≤ r) :
    let t := (r - 1) / (r + 1)
    2 * (t + t ^ 3 / 3 + t ^ 5 / 5) ≤ Real.log r ∧
    Real.log r ≤ 2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / (7 * (1 - t ^ 2))) := by
  intro t
  have hrp : 0 < r + 1 := by linarith only [hr]
  have ht0 : 0 ≤ t := div_nonneg (by linarith only [hr]) (le_of_lt hrp)
  have ht1 : t < 1 := (div_lt_one hrp).mpr (by linarith only [hr])
  have heq : (1 + t) / (1 - t) = r := by
    dsimp only [t]; field_simp [ne_of_gt hrp]; ring
  simpa only [heq] using log_one_add_div_one_sub_bounds_md ht0 ht1

/-- **Certified Rational Brackets for `binEntropy2 (Real.log 2 / Real.log 3)`**:
`9499 / 10000 < binEntropy2 (Real.log 2 / Real.log 3) < 19 / 20 < 1`. -/
theorem binEntropy2_log2_div_log3_brackets :
    (9499 / 10000 : ℝ) < binEntropy2 (Real.log 2 / Real.log 3) ∧
    binEntropy2 (Real.log 2 / Real.log 3) < (19 / 20 : ℝ) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hl2_lo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hl2_hi : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  -- Fast `log 3 = log 2 + log (3 / 2)` bounds give `306 / 485 < log 2 / log 3 < 53 / 84` in O(1) time!
  have hlog32 := log_rat_bounds_md (r := (3 / 2 : ℝ)) (by norm_num)
  norm_num at hlog32
  have hlog3_eq : Real.log 3 = Real.log 2 + Real.log (3 / 2 : ℝ) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have hθ_lo : (306 / 485 : ℝ) < Real.log 2 / Real.log 3 := by
    rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 485) hlog3_pos, hlog3_eq]
    linarith only [hl2_lo, hl2_hi, hlog32.2]
  have hθ_hi : Real.log 2 / Real.log 3 < (53 / 84 : ℝ) := by
    rw [div_lt_div_iff₀ hlog3_pos (by norm_num : (0 : ℝ) < 84), hlog3_eq]
    linarith only [hl2_lo, hl2_hi, hlog32.1]
  -- Monotonicity of `binEntropy2` on `[1/2, 1]` reduces to `H_2(53/84)` and `H_2(306/485)`!
  have hmono_lo : binEntropy2 (53 / 84 : ℝ) < binEntropy2 (Real.log 2 / Real.log 3) :=
    binEntropy2_strictAntiOn ⟨by linarith only [hθ_lo], by linarith only [hθ_hi]⟩ ⟨by norm_num, by norm_num⟩ hθ_hi
  have hmono_hi : binEntropy2 (Real.log 2 / Real.log 3) < binEntropy2 (306 / 485 : ℝ) :=
    binEntropy2_strictAntiOn ⟨by norm_num, by norm_num⟩ ⟨by linarith only [hθ_lo], by linarith only [hθ_hi]⟩ hθ_lo
  constructor
  · -- Prove `9499 / 10000 < binEntropy2 (53 / 84)`!
    have h1 := (log_rat_bounds_md (r := (84 / 53 : ℝ)) (by norm_num)).1
    have h2 := (log_rat_bounds_md (r := (42 / 31 : ℝ)) (by norm_num)).1
    norm_num at h1 h2
    have h84_31 : Real.log (84 / 31 : ℝ) = Real.log 2 + Real.log (42 / 31 : ℝ) := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    have hH : binEntropy2 (53 / 84 : ℝ) =
        ((53 / 84 : ℝ) * Real.log (84 / 53 : ℝ) + (31 / 84 : ℝ) * Real.log (84 / 31 : ℝ)) / Real.log 2 := by
      rw [binEntropy2_eq (by norm_num) (by norm_num)]
      have hinv1 : Real.log (53 / 84 : ℝ) = -Real.log (84 / 53 : ℝ) := by
        rw [← Real.log_inv, inv_div]
      have hinv2 : Real.log (1 - (53 / 84 : ℝ)) = -Real.log (84 / 31 : ℝ) := by
        rw [show (1 : ℝ) - 53 / 84 = 31 / 84 by norm_num, ← Real.log_inv, inv_div]
      rw [hinv1, hinv2]; ring
    have hlt : (9499 / 10000 : ℝ) < binEntropy2 (53 / 84 : ℝ) := by
      rw [hH, lt_div_iff₀ hlog2_pos, h84_31]
      linarith only [h1, h2, hl2_lo, hl2_hi]
    exact lt_trans hlt hmono_lo
  · -- Prove `binEntropy2 (306 / 485) < 19 / 20`!
    have h1 := (log_rat_bounds_md (r := (485 / 306 : ℝ)) (by norm_num)).2
    have h2 := (log_rat_bounds_md (r := (485 / 358 : ℝ)) (by norm_num)).2
    norm_num at h1 h2
    have h485_179 : Real.log (485 / 179 : ℝ) = Real.log 2 + Real.log (485 / 358 : ℝ) := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    have hH : binEntropy2 (306 / 485 : ℝ) =
        ((306 / 485 : ℝ) * Real.log (485 / 306 : ℝ) + (179 / 485 : ℝ) * Real.log (485 / 179 : ℝ)) / Real.log 2 := by
      rw [binEntropy2_eq (by norm_num) (by norm_num)]
      have hinv1 : Real.log (306 / 485 : ℝ) = -Real.log (485 / 306 : ℝ) := by
        rw [← Real.log_inv, inv_div]
      have hinv2 : Real.log (1 - (306 / 485 : ℝ)) = -Real.log (485 / 179 : ℝ) := by
        rw [show (1 : ℝ) - 306 / 485 = 179 / 485 by norm_num, ← Real.log_inv, inv_div]
      rw [hinv1, hinv2]; ring
    have hlt : binEntropy2 (306 / 485 : ℝ) < (19 / 20 : ℝ) := by
      rw [hH, div_lt_iff₀ hlog2_pos, h485_179]
      linarith only [h1, h2, hl2_lo, hl2_hi]
    exact lt_trans hmono_hi hlt

/-! #### Regime 1: Subcritical Collatz (`q = 3`) — Exact Hausdorff & Box Dimension `H_2(log 2 / log 3)` & Haar Density `→ 0` -/

private theorem bitTerrasSurvCount_three_upper_md {k : ℕ} (hk : 1 ≤ k) :
    (bitTerrasSurvCount 3 k : ℝ) ≤ ((k : ℝ) + 1) * (2 : ℝ) ^ ((k : ℝ) * binEntropy2 (Real.log 2 / Real.log 3)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  set θ3 : ℝ := Real.log 2 / Real.log 3
  have hθ3_half : (1 / 2 : ℝ) < θ3 := by
    dsimp only [θ3]; rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 2) hlog3]
    have h := Real.log_lt_log (by norm_num : (0 : ℝ) < 3) (by norm_num : (3 : ℝ) < 4)
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at h; norm_num at h; linarith only [h]
  have hθ3_lt1 : θ3 < 1 := (div_lt_one hlog3).mpr (Real.log_lt_log (by norm_num) (by norm_num))
  set M_surv : Finset ℕ := (Finset.range (k + 1)).filter (fun m => θ3 ≤ (m : ℝ) / (k : ℝ))
  have hsub : (levelWords k).filter (bitTerrasSurvPrefix 3) ⊆
      M_surv.biUnion (fun m => (levelWords k).filter (fun w => w.count true = m)) := by
    intro w hw
    have hlen : w.length = k := mem_levelWords_iff_md.mp (Finset.mem_filter.mp hw).1
    have hsurv := (Finset.mem_filter.mp hw).2 k (by omega)
    rw [← hlen, List.take_length, hlen] at hsurv
    have hcnt_le : w.count true ≤ k := by rw [← hlen]; exact List.count_le_length
    have hpowR : (2 : ℝ) ^ k ≤ (3 : ℝ) ^ (w.count true) := by exact_mod_cast hsurv
    have hlog := Real.log_le_log (by positivity) hpowR
    rw [Real.log_pow, Real.log_pow] at hlog
    have hθ_le : θ3 ≤ (w.count true : ℝ) / (k : ℝ) := by
      dsimp only [θ3]; rw [div_le_div_iff₀ hlog3 hk_pos]; linarith only [hlog]
    rw [Finset.mem_biUnion]
    exact ⟨w.count true, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hcnt_le), hθ_le⟩,
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).1, rfl⟩⟩
  have hcard_le : (bitTerrasSurvCount 3 k : ℝ) ≤ ∑ m ∈ M_surv, (Nat.choose k m : ℝ) := by
    unfold bitTerrasSurvCount
    have hnat := le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
    have hR : (((levelWords k).filter (bitTerrasSurvPrefix 3)).card : ℝ) ≤
        ∑ m ∈ M_surv, (((levelWords k).filter (fun w => w.count true = m)).card : ℝ) := by exact_mod_cast hnat
    simpa only [card_levelWords_count_eq_choose_md] using hR
  have hterm : ∀ m ∈ M_surv, (Nat.choose k m : ℝ) ≤ (2 : ℝ) ^ ((k : ℝ) * binEntropy2 θ3) := by
    intro m hm
    have hmk : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hm).1)
    have hθm : θ3 ≤ (m : ℝ) / (k : ℝ) := (Finset.mem_filter.mp hm).2
    have hq1 : (m : ℝ) / (k : ℝ) ≤ 1 := (div_le_one hk_pos).mpr (Nat.cast_le.mpr hmk)
    have hent : binEntropy2 ((m : ℝ) / (k : ℝ)) ≤ binEntropy2 θ3 :=
      binEntropy2_strictAntiOn.antitoneOn ⟨le_of_lt hθ3_half, le_of_lt hθ3_lt1⟩
        ⟨le_trans (le_of_lt hθ3_half) hθm, hq1⟩ hθm
    exact le_trans (choose_le_two_rpow_binEntropy2 hk hmk)
      (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        (mul_le_mul_of_nonneg_left hent (le_of_lt hk_pos)))
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  have hM_le : (M_surv.card : ℝ) ≤ (k : ℝ) + 1 := by
    have hnat : M_surv.card ≤ k + 1 := by
      simpa only [Finset.card_range] using Finset.card_filter_le (Finset.range (k + 1)) _
    exact_mod_cast hnat
  have hmul := mul_le_mul_of_nonneg_right hM_le (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) ((k : ℝ) * binEntropy2 θ3))
  linarith only [hcard_le, hsum, hmul]

/-- **Theorem 3.1 (`terrasSurvSet_three_hausdorffDim`) — Subcritical Collatz (`q = 3`) Exact Hausdorff Dimension**:
`HasTwoAdicHausdorffDim (terrasSurvSet 3) (binEntropy2 (Real.log 2 / Real.log 3))`. -/
theorem terrasSurvSet_three_hausdorffDim :
    HasTwoAdicHausdorffDim (terrasSurvSet 3) (binEntropy2 (Real.log 2 / Real.log 3)) := by
  unfold terrasSurvSet
  rw [hasTwoAdicHausdorffDim_image_padicOfBits]
  constructor
  · apply hasBitHausdorffDimUpper_of_levelCount
    refine ⟨1, one_pos, 1, fun k hk => ?_⟩
    have hcov_eq : (((levelWords k).filter (fun w => (bitCyl w ∩ bitTerrasSurvSet 3).Nonempty)).card : ℝ) =
        (bitTerrasSurvCount 3 k : ℝ) := by
      have h1 := padicCoverCount_terrasSurvSet_eq (q := 3) (by omega) k
      unfold terrasSurvSet at h1
      rw [padicCoverCount_image_padicOfBits] at h1
      exact_mod_cast h1
    rw [hcov_eq, one_mul]
    exact bitTerrasSurvCount_three_upper_md hk
  · intro s hs
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
    set θ3 : ℝ := Real.log 2 / Real.log 3
    have hθ3_0 : 0 < θ3 := div_pos hlog2 hlog3
    have hθ3_1 : θ3 < 1 := (div_lt_one hlog3).mpr (Real.log_lt_log (by norm_num) (by norm_num))
    have hcont := Metric.continuousOn_iff.mp continuousOn_binEntropy2 θ3
      ⟨le_of_lt hθ3_0, le_of_lt hθ3_1⟩ (binEntropy2 θ3 - s) (by linarith only [hs])
    rcases hcont with ⟨δ, hδ, hδ_spec⟩
    set p : ℝ := θ3 + min (δ / 2) ((1 - θ3) / 2)
    have hp_gt : θ3 < p := by dsimp only [p]; linarith [lt_min (show 0 < δ / 2 by positivity) (show 0 < (1 - θ3) / 2 by linarith only [hθ3_1])]
    have hp_lt1 : p < 1 := by dsimp only [p]; linarith [min_le_right (δ / 2) ((1 - θ3) / 2), hθ3_1]
    have hp_dist : |p - θ3| < δ := by
      rw [abs_of_pos (by linarith only [hp_gt])]
      dsimp only [p]; linarith [min_le_left (δ / 2) ((1 - θ3) / 2), hδ]
    have hHp : s < binEntropy2 p := by
      have h1 := hδ_spec p ⟨by linarith only [hθ3_0, hp_gt], le_of_lt hp_lt1⟩ (by simpa only [Real.dist_eq] using hp_dist)
      rw [Real.dist_eq, abs_lt] at h1; linarith only [h1.1]
    rcases terras_compact_lower_engine_md (q := 3) (by omega)
      (by simpa only [Nat.cast_ofNat] using hp_gt) hp_lt1 with ⟨_, _, _, hdim⟩
    exact (hdim s hHp).1

/-- Exact `2`-adic Hausdorff dimension of the direct Collatz Terras survival set `collatzTerrasSurvSet`. -/
theorem collatzTerrasSurvSet_hausdorffDim :
    HasTwoAdicHausdorffDim collatzTerrasSurvSet (binEntropy2 (Real.log 2 / Real.log 3)) := by
  rw [collatzTerrasSurvSet_eq_preimage_Phi, twoAdicHausdorffDim_preimage_Phi]
  exact terrasSurvSet_three_hausdorffDim

/-- **Theorem 3.2 (`terrasSurvSet_three_boxDim`) — Exact Box-Counting Dimension of Subcritical Terras (`q = 3`)**:
`HasTwoAdicBoxDim (terrasSurvSet 3) (binEntropy2 (Real.log 2 / Real.log 3))`. -/
theorem terrasSurvSet_three_boxDim :
    HasTwoAdicBoxDim (terrasSurvSet 3) (binEntropy2 (Real.log 2 / Real.log 3)) := by
  unfold HasTwoAdicBoxDim
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  set θ3 : ℝ := Real.log 2 / Real.log 3
  have hθ3_0 : 0 < θ3 := div_pos hlog2 hlog3
  have hθ3_1 : θ3 < 1 := (div_lt_one hlog3).mpr (Real.log_lt_log (by norm_num) (by norm_num))
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Lower bound via `terras_compact_lower_engine_md` at `s := binEntropy2 θ3 - ε / 2`!
  set s : ℝ := binEntropy2 θ3 - ε / 2
  have hs_lt : s < binEntropy2 θ3 := by dsimp only [s]; linarith only [hε]
  have hcont := Metric.continuousOn_iff.mp continuousOn_binEntropy2 θ3
    ⟨le_of_lt hθ3_0, le_of_lt hθ3_1⟩ (binEntropy2 θ3 - s) (by linarith only [hs_lt])
  rcases hcont with ⟨δ, hδ, hδ_spec⟩
  set p : ℝ := θ3 + min (δ / 2) ((1 - θ3) / 2)
  have hp_gt : θ3 < p := by dsimp only [p]; linarith [lt_min (show 0 < δ / 2 by positivity) (show 0 < (1 - θ3) / 2 by linarith only [hθ3_1])]
  have hp_lt1 : p < 1 := by dsimp only [p]; linarith [min_le_right (δ / 2) ((1 - θ3) / 2), hθ3_1]
  have hp_dist : |p - θ3| < δ := by
    rw [abs_of_pos (by linarith only [hp_gt])]; dsimp only [p]; linarith [min_le_left (δ / 2) ((1 - θ3) / 2), hδ]
  have hHp : s < binEntropy2 p := by
    have h1 := hδ_spec p ⟨by linarith only [hθ3_0, hp_gt], le_of_lt hp_lt1⟩ (by simpa only [Real.dist_eq] using hp_dist)
    rw [Real.dist_eq, abs_lt] at h1; linarith only [h1.1]
  rcases terras_compact_lower_engine_md (q := 3) (by omega)
    (by simpa only [Nat.cast_ofNat] using hp_gt) hp_lt1 with ⟨_, _, _, hdim⟩
  rcases (hdim s hHp).2 with ⟨c₀, hc₀, hc₀_spec⟩
  -- Pick `K₀` large enough that `|log c₀| / (k log 2) < ε / 2` AND `log(k + 1) / (k log 2) < ε`!
  set K₀ : ℕ := max 2 (max (⌈2 * |Real.log c₀| / (ε * Real.log 2)⌉₊ + 1) (⌈4 / (ε * Real.log 2) ^ 2⌉₊ + 2))
  refine ⟨K₀, fun k hk => ?_⟩
  have hk2 : 2 ≤ k := le_trans (le_max_left _ _) hk
  have hk1 : 1 ≤ k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  rw [padicCoverCount_terrasSurvSet_eq (by omega)]
  have hsurv_pos : (0 : ℝ) < (bitTerrasSurvCount 3 k : ℝ) :=
    lt_of_lt_of_le (by positivity) (hc₀_spec k)
  -- Upper bound: `log(z_k) / (k log 2) ≤ H_2(θ3) + log(k + 1) / (k log 2) < H_2(θ3) + ε`!
  have hup : Real.log (bitTerrasSurvCount 3 k : ℝ) / ((k : ℝ) * Real.log 2) < binEntropy2 θ3 + ε := by
    have h1 := Real.log_le_log hsurv_pos (bitTerrasSurvCount_three_upper_md hk1)
    rw [Real.log_mul (by positivity) (ne_of_gt (Real.rpow_pos_of_pos two_pos _)), Real.log_rpow two_pos] at h1
    have hdiv := div_le_div_of_nonneg_right h1 (le_of_lt (mul_pos hk_pos hlog2))
    rw [add_div, show (k : ℝ) * binEntropy2 θ3 * Real.log 2 / ((k : ℝ) * Real.log 2) = binEntropy2 θ3 by
      field_simp [ne_of_gt hk_pos, ne_of_gt hlog2]] at hdiv
    -- Bound `log(k + 1) ≤ 2 √(k + 1) ≤ 2 √(2 k)` → wait, even simpler: `log(k + 1) = 2 log(√(k + 1)) ≤ 2 √(k + 1)`!
    have hlogk : Real.log ((k : ℝ) + 1) / ((k : ℝ) * Real.log 2) < ε := by
      have hrt_pos : 0 < Real.sqrt ((k : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
      have hlog_rt : Real.log ((k : ℝ) + 1) = 2 * Real.log (Real.sqrt ((k : ℝ) + 1)) := by
        calc Real.log ((k : ℝ) + 1) = Real.log (Real.sqrt ((k : ℝ) + 1) ^ 2) := by rw [Real.sq_sqrt (by positivity)]
          _ = 2 * Real.log (Real.sqrt ((k : ℝ) + 1)) := by rw [Real.log_pow]; norm_num
      have hlog_sub : Real.log ((k : ℝ) + 1) ≤ 2 * (Real.sqrt ((k : ℝ) + 1) - 1) := by
        linarith [Real.log_le_sub_one_of_pos hrt_pos, hlog_rt]
      have hk_big : 4 / (ε * Real.log 2) ^ 2 < (k : ℝ) := by
        have h1 : ⌈4 / (ε * Real.log 2) ^ 2⌉₊ + 2 ≤ k :=
          le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hk)
        have h2 : (⌈4 / (ε * Real.log 2) ^ 2⌉₊ : ℝ) + 2 ≤ (k : ℝ) := by exact_mod_cast h1
        linarith [Nat.le_ceil (4 / (ε * Real.log 2) ^ 2)]
      have hlt_4k : (2 * (Real.sqrt ((k : ℝ) + 1) - 1)) ^ 2 < (ε * (k : ℝ) * Real.log 2) ^ 2 := by
        have hmul : 4 < (k : ℝ) * (ε * Real.log 2) ^ 2 := (div_lt_iff₀ (by positivity)).mp hk_big
        have hk2R : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
        have h3 : (1 : ℝ) < Real.sqrt ((k : ℝ) + 1) := by rw [Real.lt_sqrt (by norm_num)]; linarith only [hk2R]
        have hsqk : Real.sqrt ((k : ℝ) + 1) ^ 2 = (k : ℝ) + 1 := Real.sq_sqrt (by positivity)
        have h1 : (2 * (Real.sqrt ((k : ℝ) + 1) - 1)) ^ 2 < 4 * (k : ℝ) := by nlinarith only [h3, hsqk]
        have hmul_k := mul_lt_mul_of_pos_left hmul hk_pos
        linarith only [h1, hmul_k, show (k : ℝ) * ((k : ℝ) * (ε * Real.log 2) ^ 2) = (ε * (k : ℝ) * Real.log 2) ^ 2 by ring]
      have hlt_lin : 2 * (Real.sqrt ((k : ℝ) + 1) - 1) < ε * (k : ℝ) * Real.log 2 := by
        have hrt1 : (1 : ℝ) ≤ Real.sqrt ((k : ℝ) + 1) := by
          rw [Real.le_sqrt (by norm_num) (by positivity)]; linarith only [hk_pos]
        have hεk : 0 < ε * (k : ℝ) * Real.log 2 := by positivity
        nlinarith only [hlt_4k, hrt1, hεk]
      rw [div_lt_iff₀ (mul_pos hk_pos hlog2)]
      linarith only [hlog_sub, hlt_lin, show ε * ((k : ℝ) * Real.log 2) = ε * (k : ℝ) * Real.log 2 by ring]
    linarith only [hdiv, hlogk]
  -- Lower bound: `binEntropy2 θ3 - ε < log(z_k) / (k log 2)`!
  have hlo : binEntropy2 θ3 - ε < Real.log (bitTerrasSurvCount 3 k : ℝ) / ((k : ℝ) * Real.log 2) := by
    have h1 := Real.log_le_log (by positivity) (hc₀_spec k)
    rw [Real.log_mul (ne_of_gt hc₀) (ne_of_gt (Real.rpow_pos_of_pos two_pos _)), Real.log_rpow two_pos] at h1
    have hdiv := div_le_div_of_nonneg_right h1 (le_of_lt (mul_pos hk_pos hlog2))
    rw [add_div, show s * (k : ℝ) * Real.log 2 / ((k : ℝ) * Real.log 2) = s by
      field_simp [ne_of_gt hk_pos, ne_of_gt hlog2]] at hdiv
    have hc_small : |Real.log c₀| / ((k : ℝ) * Real.log 2) < ε / 2 := by
      have hk_big : 2 * |Real.log c₀| / (ε * Real.log 2) < (k : ℝ) := by
        have h1 : ⌈2 * |Real.log c₀| / (ε * Real.log 2)⌉₊ + 1 ≤ k :=
          le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hk)
        have h2 : (⌈2 * |Real.log c₀| / (ε * Real.log 2)⌉₊ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast h1
        linarith [Nat.le_ceil (2 * |Real.log c₀| / (ε * Real.log 2))]
      rw [div_lt_iff₀ (mul_pos hk_pos hlog2)]
      have hmul := (div_lt_iff₀ (by positivity : 0 < ε * Real.log 2)).mp hk_big
      linarith only [hmul]
    have hneg : -|Real.log c₀| ≤ Real.log c₀ := neg_abs_le _
    have hneg_div : -(|Real.log c₀| / ((k : ℝ) * Real.log 2)) ≤ Real.log c₀ / ((k : ℝ) * Real.log 2) := by
      rw [← neg_div]; exact div_le_div_of_nonneg_right hneg (le_of_lt (mul_pos hk_pos hlog2))
    dsimp only [s] at hdiv
    linarith only [hdiv, hneg_div, hc_small]
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith only [hlo, hup]

theorem collatzTerrasSurvSet_boxDim :
    HasTwoAdicBoxDim collatzTerrasSurvSet (binEntropy2 (Real.log 2 / Real.log 3)) := by
  rw [collatzTerrasSurvSet_eq_preimage_Phi, twoAdicBoxDim_preimage_Phi]
  exact terrasSurvSet_three_boxDim

/-- Subcritical Collatz (`q = 3`) `2`-adic Terras Haar density decays exponentially to `0`. -/
theorem terrasHaarDensity_three_tendsto_zero :
    Filter.Tendsto (terrasHaarDensity 3) Filter.atTop (nhds 0) := by
  have hbr := binEntropy2_log2_div_log3_brackets.2
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set a : ℝ := (1 / 20 : ℝ) * Real.log 2
  have ha : 0 < a := by positivity
  rw [Metric.tendsto_atTop]
  intro ε hε
  refine ⟨max 1 (⌈4 / (a ^ 2 * ε)⌉₊ + 1), fun k hk => ?_⟩
  have hk1 : 1 ≤ k := le_trans (le_max_left _ _) hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hnn : 0 ≤ terrasHaarDensity 3 k := div_nonneg (Nat.cast_nonneg _) (by positivity)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  unfold terrasHaarDensity
  have hup := bitTerrasSurvCount_three_upper_md hk1
  have hpow_le : (2 : ℝ) ^ ((k : ℝ) * binEntropy2 (Real.log 2 / Real.log 3)) ≤ (2 : ℝ) ^ ((k : ℝ) * (19 / 20 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (mul_le_mul_of_nonneg_left (le_of_lt hbr) (le_of_lt hk_pos))
  have hdiv : (bitTerrasSurvCount 3 k : ℝ) / (2 : ℝ) ^ k ≤ ((k : ℝ) + 1) * Real.exp (-(a * (k : ℝ))) := by
    have h1 : (bitTerrasSurvCount 3 k : ℝ) ≤ ((k : ℝ) + 1) * (2 : ℝ) ^ ((k : ℝ) * (19 / 20 : ℝ)) :=
      le_trans hup (mul_le_mul_of_nonneg_left hpow_le (by positivity))
    have h2 := div_le_div_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ k)
    have hrew : ((k : ℝ) + 1) * (2 : ℝ) ^ ((k : ℝ) * (19 / 20 : ℝ)) / (2 : ℝ) ^ k =
        ((k : ℝ) + 1) * Real.exp (-(a * (k : ℝ))) := by
      rw [mul_div_assoc, ← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_sub two_pos, Real.rpow_def_of_pos two_pos]
      congr 2; dsimp only [a]; ring
    rwa [hrew] at h2
  have hexp_ge : (a * (k : ℝ)) ^ 2 / 2 ≤ Real.exp (a * (k : ℝ)) := by
    have h2 := Real.sum_le_exp_of_nonneg (show 0 ≤ a * (k : ℝ) by positivity) 3
    simp [Finset.sum_range_succ, Nat.factorial] at h2
    linarith only [h2, mul_nonneg (le_of_lt ha) (le_of_lt hk_pos)]
  have hexp_le : Real.exp (-(a * (k : ℝ))) ≤ 2 / (a ^ 2 * (k : ℝ) ^ 2) := by
    rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
    linarith only [hexp_ge, show (a * (k : ℝ)) ^ 2 = a ^ 2 * (k : ℝ) ^ 2 by ring]
  have hk_big : 4 / (a ^ 2 * ε) < (k : ℝ) := by
    have h1 : (⌈4 / (a ^ 2 * ε)⌉₊ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) hk
    linarith [Nat.le_ceil (4 / (a ^ 2 * ε))]
  have hstep1 : ((k : ℝ) + 1) * Real.exp (-(a * (k : ℝ))) ≤ 4 / (a ^ 2 * (k : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_left hexp_le (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)
    have hk1_le : (k : ℝ) + 1 ≤ 2 * (k : ℝ) := by linarith [show (1 : ℝ) ≤ (k : ℝ) from by exact_mod_cast hk1]
    have hstep := mul_le_mul_of_nonneg_right hk1_le (show 0 ≤ 2 / (a ^ 2 * (k : ℝ) ^ 2) by positivity)
    have heq : 2 * (k : ℝ) * (2 / (a ^ 2 * (k : ℝ) ^ 2)) = 4 / (a ^ 2 * (k : ℝ)) := by
      field_simp [ne_of_gt ha, ne_of_gt hk_pos]; ring
    linarith only [hmul, hstep, heq]
  have hstep2 : 4 / (a ^ 2 * (k : ℝ)) < ε := by
    rw [div_lt_iff₀ (by positivity)]
    have h2 := (div_lt_iff₀ (by positivity : 0 < a ^ 2 * ε)).mp hk_big
    linarith only [h2, show (k : ℝ) * (a ^ 2 * ε) = ε * (a ^ 2 * (k : ℝ)) by ring]
  linarith only [hdiv, hstep1, hstep2]

/-! #### Regime 2: Critical Terras (`q = 4`) — Exact Ballot Identity `z_k^{(4)} = C(k, k/2)`, Haar `→ 0`, yet `dim_H = dim_Box = 1` -/

private theorem bitTerrasSurvPrefix_four_iff_md (w : List Bool) :
    bitTerrasSurvPrefix 4 w ↔ ∀ j ≤ w.length, j ≤ 2 * (w.take j).count true := by
  unfold bitTerrasSurvPrefix
  constructor <;> intro h j hj
  · have h1 := h j hj
    rw [show 4 = 2 ^ 2 by norm_num, ← pow_mul] at h1
    exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp h1
  · have h1 := h j hj
    rw [show 4 = 2 ^ 2 by norm_num, ← pow_mul]
    exact Nat.pow_le_pow_right two_pos h1

private def flipPrefix_md (τ : ℕ) (w : List Bool) : List Bool :=
  (w.take τ).map Bool.not ++ w.drop τ

private theorem flipPrefix_length_md (τ : ℕ) (w : List Bool) : (flipPrefix_md τ w).length = w.length := by
  unfold flipPrefix_md; simp; omega

private theorem flipPrefix_invol_md (τ : ℕ) (w : List Bool) : flipPrefix_md τ (flipPrefix_md τ w) = w := by
  unfold flipPrefix_md
  have hlen : ((w.take τ).map Bool.not).length = min τ w.length := by simp
  by_cases hτ : τ ≤ w.length
  · have hlen' : ((w.take τ).map Bool.not).length = τ := by simp [hτ]
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
      List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega), List.nil_append,
      List.map_map]
    have hnot : Bool.not ∘ Bool.not = id := by funext b; cases b <;> rfl
    rw [hnot, List.map_id, List.take_append_drop]
  · have hge : w.length ≤ τ := by omega
    rw [List.take_of_length_le hge, List.drop_of_length_le hge, List.append_nil,
      List.take_of_length_le (by simp; omega), List.drop_of_length_le (by simp; omega), List.append_nil,
      List.map_map]
    have hnot : Bool.not ∘ Bool.not = id := by funext b; cases b <;> rfl
    rw [hnot, List.map_id]

private theorem count_true_map_not_md (l : List Bool) :
    (l.map Bool.not).count true = l.length - l.count true := by
  induction l with
  | nil => simp
  | cons a tl ih =>
      cases a <;> simp <;> have hle : tl.count true ≤ tl.length := List.count_le_length <;> omega

private theorem flipPrefix_take_count_md {τ j : ℕ} (w : List Bool) (hτ : τ ≤ w.length) (hj : j ≤ τ) :
    ((flipPrefix_md τ w).take j).count true = j - (w.take j).count true := by
  unfold flipPrefix_md
  have hlen : ((w.take τ).map Bool.not).length = τ := by simp [hτ]
  rw [List.take_append_of_le_length (by omega), ← List.map_take, List.take_take, Nat.min_eq_left hj,
    count_true_map_not_md]
  have hlenj : (w.take j).length = j := by simp; omega
  rw [hlenj]

private theorem flipPrefix_count_total_md {τ : ℕ} (w : List Bool) (hτ : τ ≤ w.length) :
    (flipPrefix_md τ w).count true + (w.take τ).count true = τ + w.count true - (w.take τ).count true := by
  unfold flipPrefix_md
  rw [List.count_append, count_true_map_not_md]
  have hlen : (w.take τ).length = τ := by simp [hτ]
  have htot : (w.take τ).count true + (w.drop τ).count true = w.count true := by
    rw [← List.count_append, List.take_append_drop]
  have hle : (w.take τ).count true ≤ (w.take τ).length := List.count_le_length
  omega

/-- André reflection bijection for critical `q = 4`: for `k ≤ 2 * m` and `m ≤ k`, the number of
length-`k` words with `m` ones that violate `j ≤ 2 * S_j` equals `Nat.choose k (m + 1)`. -/
private theorem card_bad_four_eq_choose_succ_md {k m : ℕ} (hkm : k ≤ 2 * m) :
    ((levelWords k).filter (fun w => w.count true = m ∧ ∃ j ≤ k, 2 * (w.take j).count true < j)).card =
      Nat.choose k (m + 1) := by
  rw [← card_levelWords_count_eq_choose_md k (m + 1)]
  set Bad := (levelWords k).filter (fun w => w.count true = m ∧ ∃ j ≤ k, 2 * (w.take j).count true < j)
  set Target := (levelWords k).filter (fun w => w.count true = m + 1)
  have hstep_cnt : ∀ (w : List Bool) (j : ℕ), (w.take (j + 1)).count true ≤ (w.take j).count true + 1 := by
    intro w j
    by_cases hj : j < w.length
    · rw [List.take_succ_eq_append_getElem hj, List.count_append]
      cases w[j] <;> simp
    · have h1 : w.take (j + 1) = w := List.take_of_length_le (by omega)
      have h2 : w.take j = w := List.take_of_length_le (by omega)
      rw [h1, h2]; omega
  -- Define hitting-time maps `τBad` (first `2 S_j < j`) and `τTgt` (first `j < 2 S_j`)!
  let τBad : List Bool → ℕ := fun w =>
    if h : ∃ j ≤ k, 2 * (w.take j).count true < j then Nat.find h else 0
  let τTgt : List Bool → ℕ := fun w =>
    if h : ∃ j ≤ k, j < 2 * (w.take j).count true then Nat.find h else 0
  have hτBad_spec : ∀ w ∈ Bad,
      τBad w ≤ k ∧ 2 * (w.take (τBad w)).count true + 1 = τBad w ∧
      ∀ j < τBad w, j ≤ 2 * (w.take j).count true := by
    intro w hw
    have hex : ∃ j ≤ k, 2 * (w.take j).count true < j := (Finset.mem_filter.mp hw).2.2
    have hτeq : τBad w = Nat.find hex := by dsimp only [τBad]; simp only [hex, ↓reduceDIte]
    rw [hτeq]
    have hspec := Nat.find_spec hex
    have hmin : ∀ j < Nat.find hex, j ≤ 2 * (w.take j).count true := by
      intro j hj
      by_contra hlt
      exact Nat.find_min hex hj ⟨by omega, not_le.mp hlt⟩
    have hpos : 1 ≤ Nat.find hex := by
      by_contra h0; have hzero : Nat.find hex = 0 := by omega
      have := hspec.2; rw [hzero] at this; omega
    have hprev := hmin (Nat.find hex - 1) (by omega)
    have hmono : (w.take (Nat.find hex - 1)).count true ≤ (w.take (Nat.find hex)).count true := by
      have h1 : (w.take (Nat.find hex)).take (Nat.find hex - 1) = w.take (Nat.find hex - 1) := by
        rw [List.take_take, Nat.min_eq_left (by omega)]
      have h2 : (w.take (Nat.find hex - 1)).count true + (w.take (Nat.find hex) |>.drop (Nat.find hex - 1)).count true =
          (w.take (Nat.find hex)).count true := by
        rw [← List.count_append, ← h1, List.take_append_drop]
      omega
    exact ⟨hspec.1, by omega, hmin⟩
  have hτTgt_spec : ∀ w ∈ Target,
      τTgt w ≤ k ∧ 2 * (w.take (τTgt w)).count true = τTgt w + 1 ∧
      ∀ j < τTgt w, 2 * (w.take j).count true ≤ j := by
    intro w hw
    have hlen : w.length = k := mem_levelWords_iff_md.mp (Finset.mem_filter.mp hw).1
    have hcnt : w.count true = m + 1 := (Finset.mem_filter.mp hw).2
    have hex : ∃ j ≤ k, j < 2 * (w.take j).count true :=
      ⟨k, le_refl k, by rw [← hlen, List.take_length, hcnt]; omega⟩
    have hτeq : τTgt w = Nat.find hex := by dsimp only [τTgt]; simp only [hex, ↓reduceDIte]
    rw [hτeq]
    have hspec := Nat.find_spec hex
    have hmin : ∀ j < Nat.find hex, 2 * (w.take j).count true ≤ j := by
      intro j hj
      by_contra hlt
      exact Nat.find_min hex hj ⟨by omega, not_le.mp hlt⟩
    have hpos : 1 ≤ Nat.find hex := by
      by_contra h0; have hzero : Nat.find hex = 0 := by omega
      have := hspec.2; rw [hzero] at this; simp at this
    have hprev := hmin (Nat.find hex - 1) (by omega)
    have hstep := hstep_cnt w (Nat.find hex - 1)
    rw [Nat.sub_add_cancel hpos] at hstep
    exact ⟨hspec.1, by omega, hmin⟩
  -- Prove exact `Finset.card_bij` between `Bad` and `Target` via `w ↦ flipPrefix_md (τBad w) w`!
  refine Finset.card_bij (fun w _ => flipPrefix_md (τBad w) w) ?_ ?_ ?_
  · intro w hw
    have hlen : w.length = k := mem_levelWords_iff_md.mp (Finset.mem_filter.mp hw).1
    have hcnt : w.count true = m := (Finset.mem_filter.mp hw).2.1
    rcases hτBad_spec w hw with ⟨hτk, hτeq, _⟩
    refine Finset.mem_filter.mpr ⟨mem_levelWords_iff_md.mpr (by rw [flipPrefix_length_md, hlen]), ?_⟩
    have htot := flipPrefix_count_total_md w (by omega : τBad w ≤ w.length)
    omega
  · intro w₁ hw₁ w₂ hw₂ heq
    have hlen1 : w₁.length = k := mem_levelWords_iff_md.mp (Finset.mem_filter.mp hw₁).1
    have hlen2 : w₂.length = k := mem_levelWords_iff_md.mp (Finset.mem_filter.mp hw₂).1
    have hτ_eq_tgt : ∀ w ∈ Bad, τTgt (flipPrefix_md (τBad w) w) = τBad w := by
      intro w hw
      have hlen : w.length = k := mem_levelWords_iff_md.mp (Finset.mem_filter.mp hw).1
      rcases hτBad_spec w hw with ⟨hτk, hτeq, hmin⟩
      set w' := flipPrefix_md (τBad w) w
      have hw'_mem : w' ∈ Target := by
        have hcnt : w.count true = m := (Finset.mem_filter.mp hw).2.1
        refine Finset.mem_filter.mpr ⟨mem_levelWords_iff_md.mpr (by rw [flipPrefix_length_md, hlen]), ?_⟩
        have htot := flipPrefix_count_total_md w (by omega : τBad w ≤ w.length)
        dsimp only [w']; omega
      rcases hτTgt_spec w' hw'_mem with ⟨hτ'k, hτ'eq, hmin'⟩
      have h1 : τTgt w' ≤ τBad w := by
        by_contra hgt
        have hlt := hmin' (τBad w) (not_le.mp hgt)
        have hc := flipPrefix_take_count_md w (by omega : τBad w ≤ w.length) (le_refl _)
        dsimp only [w'] at hlt; omega
      have h2 : τBad w ≤ τTgt w' := by
        by_contra hgt
        have hlt := hmin (τTgt w') (not_le.mp hgt)
        have hc := flipPrefix_take_count_md w (by omega : τBad w ≤ w.length) h1
        change (w'.take (τTgt w')).count true = _ at hc; omega
      omega
    have hτ12 : τBad w₁ = τBad w₂ := by
      rw [← hτ_eq_tgt w₁ hw₁, ← hτ_eq_tgt w₂ hw₂, heq]
    have hinvol := congrArg (flipPrefix_md (τBad w₁)) heq
    rw [flipPrefix_invol_md, hτ12, flipPrefix_invol_md] at hinvol
    exact hinvol
  · intro w' hw'
    have hlen' : w'.length = k := mem_levelWords_iff_md.mp (Finset.mem_filter.mp hw').1
    have hcnt' : w'.count true = m + 1 := (Finset.mem_filter.mp hw').2
    rcases hτTgt_spec w' hw' with ⟨hτ'k, hτ'eq, hmin'⟩
    set w := flipPrefix_md (τTgt w') w'
    have hw_bad : w ∈ Bad := by
      refine Finset.mem_filter.mpr ⟨mem_levelWords_iff_md.mpr (by rw [flipPrefix_length_md, hlen']), ?_, ?_⟩
      · have htot := flipPrefix_count_total_md w' (by omega : τTgt w' ≤ w'.length)
        dsimp only [w]; omega
      · refine ⟨τTgt w', hτ'k, ?_⟩
        have hc := flipPrefix_take_count_md w' (by omega : τTgt w' ≤ w'.length) (le_refl _)
        dsimp only [w]; omega
    have hτ_eq : τBad w = τTgt w' := by
      rcases hτBad_spec w hw_bad with ⟨_, hτeq, hmin⟩
      have h1 : τBad w ≤ τTgt w' := by
        by_contra hgt
        have hlt := hmin (τTgt w') (not_le.mp hgt)
        have hc := flipPrefix_take_count_md w' (by omega : τTgt w' ≤ w'.length) (le_refl _)
        dsimp only [w] at hlt; omega
      have h2 : τTgt w' ≤ τBad w := by
        by_contra hgt
        have hlt := hmin' (τBad w) (not_le.mp hgt)
        have hc := flipPrefix_take_count_md w' (by omega : τTgt w' ≤ w'.length) h1
        change (w.take (τBad w)).count true = _ at hc; omega
      omega
    exact ⟨w, hw_bad, by rw [hτ_eq]; exact flipPrefix_invol_md (τTgt w') w'⟩

private theorem succ_mul_choose_succ_eq_md (n k : ℕ) :
    (k + 1) * Nat.choose (n + 1) (k + 1) = (n + 1) * Nat.choose n k := by
  by_cases hkn : k ≤ n
  · have h1 := Nat.choose_mul_factorial_mul_factorial hkn
    have h2 := Nat.choose_mul_factorial_mul_factorial (Nat.succ_le_succ hkn)
    have hsub : n + 1 - (k + 1) = n - k := by omega
    rw [hsub, Nat.factorial_succ n, Nat.factorial_succ k] at h2
    have hpos : 0 < k.factorial * (n - k).factorial := mul_pos (Nat.factorial_pos k) (Nat.factorial_pos _)
    apply Nat.eq_of_mul_eq_mul_right hpos
    calc (k + 1) * Nat.choose (n + 1) (k + 1) * (k.factorial * (n - k).factorial)
        = Nat.choose (n + 1) (k + 1) * ((k + 1) * k.factorial) * (n - k).factorial := by ring
      _ = (n + 1) * n.factorial := h2
      _ = (n + 1) * (Nat.choose n k * k.factorial * (n - k).factorial) := by rw [h1]
      _ = (n + 1) * Nat.choose n k * (k.factorial * (n - k).factorial) := by ring
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega)]; ring

/-- **Theorem 3.3 (`bitTerrasSurvCount_four_eq_choose`) — Exact Ballot Identity for Critical `q = 4`**:
For ALL `k : ℕ`, `bitTerrasSurvCount 4 k = Nat.choose k (k / 2)`. -/
theorem bitTerrasSurvCount_four_eq_choose (k : ℕ) :
    bitTerrasSurvCount 4 k = Nat.choose k (k / 2) := by
  by_cases hk0 : k = 0
  · subst hk0
    unfold bitTerrasSurvCount
    have h0 : (levelWords 0).filter (bitTerrasSurvPrefix 4) = {[]} := by
      ext w; simp only [Finset.mem_filter, mem_levelWords_iff_md, Finset.mem_singleton, List.length_eq_zero_iff]
      constructor
      · intro h; exact h.1
      · rintro rfl; refine ⟨rfl, fun j hj => ?_⟩; have : j = 0 := by simp at hj; omega
        subst this; simp
    rw [h0]; simp
  have hk1 : 1 ≤ k := by omega
  unfold bitTerrasSurvCount
  set a : ℕ := (k + 1) / 2
  have ha1 : 1 ≤ a := by dsimp only [a]; omega
  -- Partition surviving words by `m = w.count true ∈ [a, k]`!
  have hpart : (levelWords k).filter (bitTerrasSurvPrefix 4) =
      (Finset.Icc a k).biUnion (fun m => (levelWords k).filter (fun w => bitTerrasSurvPrefix 4 w ∧ w.count true = m)) := by
    ext w
    simp only [Finset.mem_filter, mem_levelWords_iff_md, Finset.mem_biUnion, Finset.mem_Icc]
    constructor
    · rintro ⟨hlen, hsurv⟩
      have hcnt_le : w.count true ≤ k := by rw [← hlen]; exact List.count_le_length
      have hlast := (bitTerrasSurvPrefix_four_iff_md w).mp hsurv k (by omega)
      rw [← hlen, List.take_length] at hlast
      exact ⟨w.count true, ⟨by dsimp only [a]; omega, hcnt_le⟩, ⟨hlen, hsurv, rfl⟩⟩
    · rintro ⟨m, _, ⟨hlen, hsurv, _⟩⟩; exact ⟨hlen, hsurv⟩
  have hdisj : Set.PairwiseDisjoint (↑(Finset.Icc a k))
      (fun m => (levelWords k).filter (fun w => bitTerrasSurvPrefix 4 w ∧ w.count true = m)) := by
    intro m₁ _ m₂ _ hne
    dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro w h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.2.symm.trans (Finset.mem_filter.mp h2).2.2)
  rw [hpart, Finset.card_biUnion hdisj]
  -- Each fiber `m ∈ [a, k]` has exact size `Nat.choose k m - Nat.choose k (m + 1)`!
  have hfiber : ∀ m ∈ Finset.Icc a k,
      ((levelWords k).filter (fun w => bitTerrasSurvPrefix 4 w ∧ w.count true = m)).card =
        Nat.choose k m - Nat.choose k (m + 1) := by
    intro m hm
    have hkm : k ≤ 2 * m := by have := (Finset.mem_Icc.mp hm).1; dsimp only [a] at this; omega
    have hsplit : (levelWords k).filter (fun w => w.count true = m) =
        (levelWords k).filter (fun w => bitTerrasSurvPrefix 4 w ∧ w.count true = m) ∪
        (levelWords k).filter (fun w => w.count true = m ∧ ∃ j ≤ k, 2 * (w.take j).count true < j) := by
      ext w
      simp only [Finset.mem_filter, mem_levelWords_iff_md, Finset.mem_union]
      constructor
      · rintro ⟨hlen, hcnt⟩
        by_cases hs : bitTerrasSurvPrefix 4 w
        · left; exact ⟨hlen, hs, hcnt⟩
        · right
          rw [bitTerrasSurvPrefix_four_iff_md, hlen] at hs; push Not at hs
          exact ⟨hlen, hcnt, hs⟩
      · rintro (⟨hlen, _, hcnt⟩ | ⟨hlen, hcnt, _⟩) <;> exact ⟨hlen, hcnt⟩
    have hd : Disjoint
        ((levelWords k).filter (fun w => bitTerrasSurvPrefix 4 w ∧ w.count true = m))
        ((levelWords k).filter (fun w => w.count true = m ∧ ∃ j ≤ k, 2 * (w.take j).count true < j)) := by
      rw [Finset.disjoint_left]; intro w h1 h2
      have hlen : w.length = k := mem_levelWords_iff_md.mp (Finset.mem_filter.mp h1).1
      have hs := (bitTerrasSurvPrefix_four_iff_md w).mp (Finset.mem_filter.mp h1).2.1
      rcases (Finset.mem_filter.mp h2).2.2 with ⟨j, hjk, hlt⟩
      have := hs j (by omega); omega
    have htot := card_levelWords_count_eq_choose_md k m
    rw [hsplit, Finset.card_union_of_disjoint hd, card_bad_four_eq_choose_succ_md hkm] at htot
    omega
  rw [Finset.sum_congr rfl hfiber]
  -- Telescope `∑_{m=a}^k (C(k, m) - C(k, m + 1)) = C(k, a) - C(k, k + 1) = C(k, a) = C(k, k / 2)`!
  have htele : ∀ r : ℕ, a + r ≤ k + 1 →
      ∑ m ∈ Finset.Icc a (a + r - 1), (Nat.choose k m - Nat.choose k (m + 1)) =
        Nat.choose k a - Nat.choose k (a + r) := by
    intro r
    induction r with
    | zero =>
        intro _
        have hemp : Finset.Icc a (a + 0 - 1) = ∅ := by
          ext m; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
        rw [hemp, Finset.sum_empty, add_zero, Nat.sub_self]
    | succ r ih =>
        intro hr
        have hIcc : Finset.Icc a (a + (r + 1) - 1) = insert (a + r) (Finset.Icc a (a + r - 1)) := by
          ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnotmem : a + r ∉ Finset.Icc a (a + r - 1) := by
          simp only [Finset.mem_Icc]; omega
        rw [hIcc, Finset.sum_insert hnotmem, ih (by omega)]
        -- Note `Nat.choose k (a + r + 1) ≤ Nat.choose k (a + r) ≤ Nat.choose k a` since `a ≥ k / 2`!
        have hanti : ∀ m, a ≤ m → Nat.choose k (m + 1) ≤ Nat.choose k m := by
          intro m hm
          by_cases hmk : k ≤ m
          · rw [Nat.choose_eq_zero_of_lt (by omega)]; exact Nat.zero_le _
          · have hrel : (m + 1) * Nat.choose k (m + 1) = (k - m) * Nat.choose k m := by
              have h1 := Nat.choose_succ_right_eq k m; linarith only [h1]
            have hkm_le : k - m ≤ m + 1 := by dsimp only [a] at hm; omega
            have hle : (m + 1) * Nat.choose k (m + 1) ≤ (m + 1) * Nat.choose k m := by
              rw [hrel]; exact Nat.mul_le_mul_right _ hkm_le
            exact Nat.le_of_mul_le_mul_left hle (Nat.succ_pos m)
        have hstep : Nat.choose k (a + r + 1) ≤ Nat.choose k (a + r) := hanti (a + r) (by omega)
        have hchain : Nat.choose k (a + r) ≤ Nat.choose k a := by
          clear hr hIcc hnotmem ih hstep
          induction r with
          | zero => rw [add_zero]
          | succ r' ihr' => exact le_trans (hanti (a + r') (by omega)) ihr'
        rw [show a + (r + 1) = a + r + 1 by omega]
        omega
  have hr_eq := htele (k + 1 - a) (by omega)
  have h1 : a + (k + 1 - a) - 1 = k := by dsimp only [a]; omega
  have h2 : a + (k + 1 - a) = k + 1 := by dsimp only [a]; omega
  rw [h1, h2, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self k), Nat.sub_zero] at hr_eq
  rw [hr_eq]
  have hsymm := Nat.choose_symm (show k / 2 ≤ k by omega)
  rw [show k - k / 2 = a by dsimp only [a]; omega] at hsymm
  exact hsymm

/-- Critical `q = 4` `2`-adic Haar density tends to `0` (`C(k, k/2) / 2^k = O(1 / √k)`). -/
theorem terrasHaarDensity_four_tendsto_zero :
    Filter.Tendsto (terrasHaarDensity 4) Filter.atTop (nhds 0) := by
  -- Classic 5-line induction: `(C(2n, n) / 4^n)^2 ≤ 1 / (2n + 1)`!
  have hcentral : ∀ n : ℕ, ((Nat.choose (2 * n) n : ℝ) / (4 : ℝ) ^ n) ^ 2 ≤ 1 / (2 * (n : ℝ) + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        have hrec : (Nat.choose (2 * (n + 1)) (n + 1) : ℝ) / (4 : ℝ) ^ (n + 1) =
            ((2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 2)) * ((Nat.choose (2 * n) n : ℝ) / (4 : ℝ) ^ n) := by
          have hnat : (n + 1) * Nat.choose (2 * n + 2) (n + 1) = 2 * (2 * n + 1) * Nat.choose (2 * n) n := by
            have ha : (n + 1) * Nat.choose (2 * n + 2) (n + 1) = (2 * n + 2) * Nat.choose (2 * n + 1) n :=
              succ_mul_choose_succ_eq_md (2 * n + 1) n
            have hb : (n + 1) * Nat.choose (2 * n + 1) (n + 1) = (2 * n + 1) * Nat.choose (2 * n) n :=
              succ_mul_choose_succ_eq_md (2 * n) n
            have hsym : Nat.choose (2 * n + 1) (n + 1) = Nat.choose (2 * n + 1) n := by
              have := Nat.choose_symm (show n ≤ 2 * n + 1 by omega)
              rwa [show 2 * n + 1 - n = n + 1 by omega] at this
            rw [hsym] at hb
            have hc : (n + 1) * ((n + 1) * Nat.choose (2 * n + 2) (n + 1)) =
                (n + 1) * (2 * (2 * n + 1) * Nat.choose (2 * n) n) := by
              calc (n + 1) * ((n + 1) * Nat.choose (2 * n + 2) (n + 1))
                  = (n + 1) * ((2 * n + 2) * Nat.choose (2 * n + 1) n) := by rw [ha]
                _ = (2 * n + 2) * ((n + 1) * Nat.choose (2 * n + 1) n) := by ring
                _ = (2 * n + 2) * ((2 * n + 1) * Nat.choose (2 * n) n) := by rw [hb]
                _ = (n + 1) * (2 * (2 * n + 1) * Nat.choose (2 * n) n) := by ring
            exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos n) hc
          have hR : ((n : ℝ) + 1) * (Nat.choose (2 * (n + 1)) (n + 1) : ℝ) =
              2 * (2 * (n : ℝ) + 1) * (Nat.choose (2 * n) n : ℝ) := by
            have hnat' : (n + 1) * Nat.choose (2 * (n + 1)) (n + 1) = 2 * (2 * n + 1) * Nat.choose (2 * n) n := by
              simpa [Nat.mul_add] using hnat
            exact_mod_cast hnat'
          rw [pow_succ]
          have hne1 : (n : ℝ) + 1 ≠ 0 := by positivity
          have hne2 : (2 * (n : ℝ) + 2) ≠ 0 := by positivity
          have hne4 : (4 : ℝ) ^ n ≠ 0 := by positivity
          field_simp [hne2, hne4]
          linarith only [hR]
        rw [hrec, mul_pow]
        have hmul := mul_le_mul_of_nonneg_left ih (sq_nonneg ((2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 2)))
        have hstep : ((2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 2)) ^ 2 * (1 / (2 * (n : ℝ) + 1)) ≤
            1 / (2 * ((n + 1 : ℕ) : ℝ) + 1) := by
          push_cast
          have hpos1 : 0 < 2 * (n : ℝ) + 1 := by positivity
          have hpos2 : 0 < 2 * (n : ℝ) + 2 := by positivity
          have hpos3 : 0 < 2 * ((n : ℝ) + 1) + 1 := by positivity
          have hlhs : ((2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 2)) ^ 2 * (1 / (2 * (n : ℝ) + 1)) =
              (2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 2) ^ 2 := by
            field_simp [ne_of_gt hpos1, ne_of_gt hpos2]
          rw [hlhs, div_le_div_iff₀ (pow_pos hpos2 2) hpos3]
          nlinarith only [Nat.cast_nonneg (α := ℝ) n]
        exact le_trans hmul hstep
  rw [Metric.tendsto_atTop]
  intro ε hε
  refine ⟨2 * ⌈1 / ε ^ 2⌉₊ + 2, fun k hk => ?_⟩
  have hnn : 0 ≤ terrasHaarDensity 4 k := div_nonneg (Nat.cast_nonneg _) (by positivity)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  unfold terrasHaarDensity
  rw [bitTerrasSurvCount_four_eq_choose]
  set n : ℕ := k / 2
  have hle_even : (Nat.choose k n : ℝ) / (2 : ℝ) ^ k ≤ (Nat.choose (2 * n) n : ℝ) / (4 : ℝ) ^ n := by
    have h4 : (4 : ℝ) ^ n = (2 : ℝ) ^ (2 * n) := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
    rw [h4]
    rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
    · have hmn : n = m := by dsimp only [n]; omega
      rw [hmn, show k = 2 * m by omega]
    · have hmn : n = m := by dsimp only [n]; omega
      rw [hmn, hm]
      have hrel : Nat.choose (2 * m + 1) m ≤ 2 * Nat.choose (2 * m) m := by
        have h1 : (m + 1) * Nat.choose (2 * m + 1) m = (2 * m + 1) * Nat.choose (2 * m) m := by
          have ha := succ_mul_choose_succ_eq_md (2 * m) m
          have hsym : Nat.choose (2 * m + 1) (m + 1) = Nat.choose (2 * m + 1) m := by
            have := Nat.choose_symm (show m ≤ 2 * m + 1 by omega)
            rwa [show 2 * m + 1 - m = m + 1 by omega] at this
          rw [hsym] at ha; exact ha
        have h2 : (m + 1) * Nat.choose (2 * m + 1) m ≤ (m + 1) * (2 * Nat.choose (2 * m) m) := by
          rw [h1]; nlinarith
        exact Nat.le_of_mul_le_mul_left h2 (Nat.succ_pos m)
      have hR : (Nat.choose (2 * m + 1) m : ℝ) ≤ 2 * (Nat.choose (2 * m) m : ℝ) := by exact_mod_cast hrel
      rw [pow_succ, div_le_div_iff₀ (by positivity) (by positivity)]
      have hmul := mul_le_mul_of_nonneg_right hR (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (2 * m))
      linarith only [hmul, show 2 * (Nat.choose (2 * m) m : ℝ) * (2 : ℝ) ^ (2 * m) =
        (Nat.choose (2 * m) m : ℝ) * ((2 : ℝ) ^ (2 * m) * 2) by ring]
  have hsq : ((Nat.choose (2 * n) n : ℝ) / (4 : ℝ) ^ n) ^ 2 < ε ^ 2 := by
    have hn_ge : 1 / ε ^ 2 < 2 * (n : ℝ) + 1 := by
      have h1 : ⌈1 / ε ^ 2⌉₊ + 1 ≤ n := by dsimp only [n]; omega
      have h2 : (⌈1 / ε ^ 2⌉₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h1
      linarith [Nat.le_ceil (1 / ε ^ 2)]
    have hlt : 1 / (2 * (n : ℝ) + 1) < ε ^ 2 := by
      rw [div_lt_iff₀ (by positivity)]
      have h1 := (div_lt_iff₀ (by positivity : 0 < ε ^ 2)).mp hn_ge
      linarith only [h1]
    exact lt_of_le_of_lt (hcentral n) hlt
  have hlt_even : (Nat.choose (2 * n) n : ℝ) / (4 : ℝ) ^ n < ε := by
    have hnn' : 0 ≤ (Nat.choose (2 * n) n : ℝ) / (4 : ℝ) ^ n := by positivity
    nlinarith only [hsq, hnn', hε]
  exact lt_of_le_of_lt hle_even hlt_even

/-- **Theorem 3.4 (`terrasSurvSet_four_hausdorffDim`) — Critical `q = 4` Has Full Hausdorff Dimension `1`**
(despite `2`-adic Haar density `→ 0`!). -/
theorem terrasSurvSet_four_hausdorffDim :
    HasTwoAdicHausdorffDim (terrasSurvSet 4) 1 := by
  unfold terrasSurvSet
  rw [hasTwoAdicHausdorffDim_image_padicOfBits]
  refine ⟨hasBitHausdorffDimUpper_one _, fun s hs => ?_⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hθ4 : Real.log 2 / Real.log (4 : ℝ) = 1 / 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    field_simp [ne_of_gt hlog2]; norm_num
  have hcont := Metric.continuousOn_iff.mp continuousOn_binEntropy2 (1 / 2 : ℝ)
    ⟨by norm_num, by norm_num⟩ (1 - s) (by linarith only [hs])
  rcases hcont with ⟨δ, hδ, hδ_spec⟩
  set p : ℝ := 1 / 2 + min (δ / 2) (1 / 4)
  have hp_gt : Real.log 2 / Real.log ((4 : ℕ) : ℝ) < p := by
    rw [Nat.cast_ofNat, hθ4]; dsimp only [p]; linarith [lt_min (show 0 < δ / 2 by positivity) (by norm_num : (0 : ℝ) < 1 / 4)]
  have hp_lt1 : p < 1 := by dsimp only [p]; linarith [min_le_right (δ / 2) (1 / 4)]
  have hp_dist : |p - 1 / 2| < δ := by
    dsimp only [p]
    rw [add_sub_cancel_left, abs_of_pos (lt_min (by positivity) (by norm_num))]
    linarith [min_le_left (δ / 2) (1 / 4), hδ]
  have hHp : s < binEntropy2 p := by
    have h1 := hδ_spec p ⟨by dsimp only [p]; linarith [lt_min (show 0 < δ / 2 by positivity) (by norm_num : (0 : ℝ) < 1 / 4)],
      le_of_lt hp_lt1⟩ (by simpa only [Real.dist_eq] using hp_dist)
    rw [Real.dist_eq, binEntropy2_half, abs_lt] at h1; linarith only [h1.1]
  rcases terras_compact_lower_engine_md (q := 4) (by omega) hp_gt hp_lt1 with ⟨_, _, _, hdim⟩
  exact (hdim s hHp).1

/-- Critical `q = 4` has exact box-counting dimension `1`. -/
theorem terrasSurvSet_four_boxDim : HasTwoAdicBoxDim (terrasSurvSet 4) 1 := by
  unfold HasTwoAdicBoxDim
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [Metric.tendsto_atTop]
  intro ε hε
  refine ⟨max 2 (⌈4 / (ε * Real.log 2) ^ 2⌉₊ + 2), fun k hk => ?_⟩
  have hk2 : 2 ≤ k := le_trans (le_max_left _ _) hk
  have hk1 : 1 ≤ k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  rw [padicCoverCount_terrasSurvSet_eq (by omega), bitTerrasSurvCount_four_eq_choose]
  have hup : Real.log (Nat.choose k (k / 2) : ℝ) / ((k : ℝ) * Real.log 2) ≤ 1 := by
    have hle : (Nat.choose k (k / 2) : ℝ) ≤ (2 : ℝ) ^ k := by
      have hsum : ∑ m ∈ Finset.range (k + 1), Nat.choose k m = 2 ^ k := Nat.sum_range_choose k
      have h1 : Nat.choose k (k / 2) ≤ 2 ^ k := by
        rw [← hsum]; exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
      exact_mod_cast h1
    have hpos : (0 : ℝ) < (Nat.choose k (k / 2) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hlog := Real.log_le_log hpos hle
    rw [Real.log_pow] at hlog
    exact (div_le_one (mul_pos hk_pos hlog2)).mpr hlog
  have hlo : 1 - ε < Real.log (Nat.choose k (k / 2) : ℝ) / ((k : ℝ) * Real.log 2) := by
    have hmax : 2 ^ k ≤ (k + 1) * Nat.choose k (k / 2) := by
      rw [← Nat.sum_range_choose k]
      calc ∑ m ∈ Finset.range (k + 1), Nat.choose k m
          ≤ ∑ _m ∈ Finset.range (k + 1), Nat.choose k (k / 2) :=
            Finset.sum_le_sum fun m _ => Nat.choose_le_middle m k
        _ = (k + 1) * Nat.choose k (k / 2) := by simp
    have hR : (2 : ℝ) ^ k / ((k : ℝ) + 1) ≤ (Nat.choose k (k / 2) : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      have h1 : (2 : ℝ) ^ k ≤ ((k : ℝ) + 1) * (Nat.choose k (k / 2) : ℝ) := by exact_mod_cast hmax
      linarith only [h1]
    have hlog := Real.log_le_log (by positivity) hR
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow] at hlog
    have hdiv := div_le_div_of_nonneg_right hlog (le_of_lt (mul_pos hk_pos hlog2))
    rw [sub_div, div_self (ne_of_gt (mul_pos hk_pos hlog2))] at hdiv
    have hlogk : Real.log ((k : ℝ) + 1) / ((k : ℝ) * Real.log 2) < ε := by
      have hrt_pos : 0 < Real.sqrt ((k : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
      have hlog_rt : Real.log ((k : ℝ) + 1) = 2 * Real.log (Real.sqrt ((k : ℝ) + 1)) := by
        calc Real.log ((k : ℝ) + 1) = Real.log (Real.sqrt ((k : ℝ) + 1) ^ 2) := by rw [Real.sq_sqrt (by positivity)]
          _ = 2 * Real.log (Real.sqrt ((k : ℝ) + 1)) := by rw [Real.log_pow]; norm_num
      have hlog_sub : Real.log ((k : ℝ) + 1) ≤ 2 * (Real.sqrt ((k : ℝ) + 1) - 1) := by
        linarith [Real.log_le_sub_one_of_pos hrt_pos, hlog_rt]
      have hk_big : 4 / (ε * Real.log 2) ^ 2 < (k : ℝ) := by
        have h1 : (⌈4 / (ε * Real.log 2) ^ 2⌉₊ : ℝ) + 2 ≤ (k : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) hk
        linarith [Nat.le_ceil (4 / (ε * Real.log 2) ^ 2)]
      have hmul : 4 < (k : ℝ) * (ε * Real.log 2) ^ 2 := (div_lt_iff₀ (by positivity)).mp hk_big
      have hk2R : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
      have h3 : (1 : ℝ) < Real.sqrt ((k : ℝ) + 1) := by rw [Real.lt_sqrt (by norm_num)]; linarith only [hk2R]
      have hsqk : Real.sqrt ((k : ℝ) + 1) ^ 2 = (k : ℝ) + 1 := Real.sq_sqrt (by positivity)
      have h1 : (2 * (Real.sqrt ((k : ℝ) + 1) - 1)) ^ 2 < (ε * (k : ℝ) * Real.log 2) ^ 2 := by
        have ha : (2 * (Real.sqrt ((k : ℝ) + 1) - 1)) ^ 2 < 4 * (k : ℝ) := by nlinarith only [h3, hsqk]
        have hb := mul_lt_mul_of_pos_left hmul hk_pos
        linarith only [ha, hb, show (k : ℝ) * ((k : ℝ) * (ε * Real.log 2) ^ 2) = (ε * (k : ℝ) * Real.log 2) ^ 2 by ring]
      have hlin : 2 * (Real.sqrt ((k : ℝ) + 1) - 1) < ε * (k : ℝ) * Real.log 2 := by
        have hεk : 0 < ε * (k : ℝ) * Real.log 2 := by positivity
        nlinarith only [h1, h3, hεk]
      rw [div_lt_iff₀ (mul_pos hk_pos hlog2)]
      linarith only [hlog_sub, hlin, show ε * ((k : ℝ) * Real.log 2) = ε * (k : ℝ) * Real.log 2 by ring]
    linarith only [hdiv, hlogk]
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith only [hlo, hup, hε]

/-! #### Regime 3: Expansive Terras (`q ≥ 5`) — Strictly Positive `2`-Adic Haar Measure & `dim_H = dim_Box = 1` -/

/-- **Theorem 3.5 (`terrasHaarDensity_ge_five_pos`) — Expansive `q ≥ 5` Has Strictly Positive `2`-Adic Haar Measure**:
For every `q ≥ 5` (`5x + 1`, `7x + 1`, ...), there exists `c_q > 0` such that `c_q ≤ terrasHaarDensity q k`
for ALL `k : ℕ`. -/
theorem terrasHaarDensity_ge_five_pos {q : ℕ} (hq : 5 ≤ q) :
    ∃ c_q : ℝ, 0 < c_q ∧ ∀ k : ℕ, c_q ≤ terrasHaarDensity q k := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogq : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < q by omega))
  have hlt_half : Real.log 2 / Real.log (q : ℝ) < (1 / 2 : ℝ) := by
    rw [div_lt_div_iff₀ hlogq (by norm_num : (0 : ℝ) < 2)]
    have h4lt : (4 : ℝ) < (q : ℝ) := by exact_mod_cast (show 4 < q by omega)
    have h1 := Real.log_lt_log (by norm_num : (0 : ℝ) < 4) h4lt
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at h1
    norm_num at h1; linarith only [h1]
  rcases terras_compact_lower_engine_md (q := q) (by omega) hlt_half (by norm_num) with ⟨m₀, hsurv, hmass, _⟩
  refine ⟨(1 / 2 : ℝ) * (1 / 2 : ℝ) ^ m₀, by positivity, fun k => ?_⟩
  have h1 := hmass k
  have hsub : (levelWords k).filter (prefTypicalGood_md m₀ (1 / 2 : ℝ)) ⊆
      (levelWords k).filter (bitTerrasSurvPrefix q) :=
    fun w hw => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).1, hsurv w (Finset.mem_filter.mp hw).2⟩
  have h2 := Finset.sum_le_sum_of_subset_of_nonneg (f := berMass (1 / 2 : ℝ)) hsub
    (fun w _ _ => berMass_nonneg_md (by norm_num) (by norm_num) w)
  have hber_eq : ∀ w ∈ (levelWords k).filter (bitTerrasSurvPrefix q),
      berMass (1 / 2 : ℝ) w = 1 / (2 : ℝ) ^ k := by
    intro w hw
    have hlen : w.length = k := mem_levelWords_iff_md.mp (Finset.mem_filter.mp hw).1
    have hcnt : w.count true + w.count false = k := by
      rw [← hlen]
      clear hw hlen
      induction w with
      | nil => simp
      | cons b tl ih => cases b <;> simp <;> omega
    unfold berMass
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← pow_add, hcnt, one_div_pow]
  rw [Finset.sum_congr rfl hber_eq, Finset.sum_const, nsmul_eq_mul, mul_one_div] at h2
  exact le_trans h1 h2

/-- Expansive `q ≥ 5` (`5x + 1`, `7x + 1`, ...) has exact `2`-adic Hausdorff dimension `1`. -/
theorem terrasSurvSet_ge_five_hausdorffDim {q : ℕ} (hq : 5 ≤ q) :
    HasTwoAdicHausdorffDim (terrasSurvSet q) 1 := by
  unfold terrasSurvSet
  rw [hasTwoAdicHausdorffDim_image_padicOfBits]
  refine ⟨hasBitHausdorffDimUpper_one _, fun s hs => ?_⟩
  have hlogq : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < q by omega))
  have hlt_half : Real.log 2 / Real.log (q : ℝ) < (1 / 2 : ℝ) := by
    rw [div_lt_div_iff₀ hlogq (by norm_num : (0 : ℝ) < 2)]
    have h1 := Real.log_lt_log (by norm_num : (0 : ℝ) < 4) (show (4 : ℝ) < (q : ℝ) by exact_mod_cast (show 4 < q by omega))
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at h1
    norm_num at h1; linarith only [h1]
  rcases terras_compact_lower_engine_md (q := q) (by omega) hlt_half (by norm_num) with ⟨_, _, _, hdim⟩
  exact (hdim s (by rwa [binEntropy2_half])).1

/-- Expansive `q ≥ 5` has exact `2`-adic box-counting dimension `1`. -/
theorem terrasSurvSet_ge_five_boxDim {q : ℕ} (hq : 5 ≤ q) :
    HasTwoAdicBoxDim (terrasSurvSet q) 1 := by
  rcases terrasHaarDensity_ge_five_pos hq with ⟨c_q, hc_q, hc_spec⟩
  unfold HasTwoAdicBoxDim
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [Metric.tendsto_atTop]
  intro ε hε
  refine ⟨max 1 (⌈|Real.log c_q| / (ε * Real.log 2)⌉₊ + 1), fun k hk => ?_⟩
  have hk1 : 1 ≤ k := le_trans (le_max_left _ _) hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  rw [padicCoverCount_terrasSurvSet_eq (by omega)]
  have hge : c_q * (2 : ℝ) ^ k ≤ (bitTerrasSurvCount q k : ℝ) := by
    have h1 := hc_spec k
    unfold terrasHaarDensity at h1
    exact (le_div_iff₀ (by positivity)).mp h1
  have hle : (bitTerrasSurvCount q k : ℝ) ≤ (2 : ℝ) ^ k := by
    unfold bitTerrasSurvCount
    have hnat : ((levelWords k).filter (bitTerrasSurvPrefix q)).card ≤ 2 ^ k := by
      rw [← levelWords_card_md k]; exact Finset.card_filter_le _ _
    exact_mod_cast hnat
  have hup : Real.log (bitTerrasSurvCount q k : ℝ) / ((k : ℝ) * Real.log 2) ≤ 1 := by
    have hlog := Real.log_le_log (lt_of_lt_of_le (by positivity) hge) hle
    rw [Real.log_pow] at hlog
    exact (div_le_one (mul_pos hk_pos hlog2)).mpr hlog
  have hlo : 1 - ε < Real.log (bitTerrasSurvCount q k : ℝ) / ((k : ℝ) * Real.log 2) := by
    have hlog := Real.log_le_log (by positivity) hge
    rw [Real.log_mul (ne_of_gt hc_q) (by positivity), Real.log_pow] at hlog
    have hdiv := div_le_div_of_nonneg_right hlog (le_of_lt (mul_pos hk_pos hlog2))
    rw [add_div, div_self (ne_of_gt (mul_pos hk_pos hlog2))] at hdiv
    have hsmall : |Real.log c_q| / ((k : ℝ) * Real.log 2) < ε := by
      have hk_big : |Real.log c_q| / (ε * Real.log 2) < (k : ℝ) := by
        have h1 : (⌈|Real.log c_q| / (ε * Real.log 2)⌉₊ : ℝ) + 1 ≤ (k : ℝ) := by
          exact_mod_cast le_trans (le_max_right _ _) hk
        linarith [Nat.le_ceil (|Real.log c_q| / (ε * Real.log 2))]
      rw [div_lt_iff₀ (mul_pos hk_pos hlog2)]
      have hmul := (div_lt_iff₀ (by positivity : 0 < ε * Real.log 2)).mp hk_big
      linarith only [hmul]
    have hneg_div : -(|Real.log c_q| / ((k : ℝ) * Real.log 2)) ≤ Real.log c_q / ((k : ℝ) * Real.log 2) := by
      rw [← neg_div]; exact div_le_div_of_nonneg_right (neg_abs_le _) (le_of_lt (mul_pos hk_pos hlog2))
    linarith only [hdiv, hneg_div, hsmall]
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith only [hlo, hup, hε]

end TerrasThreeRegimePhaseTransition

/-! ## §4. Mahler `Z`-Number Parity Lift Dimension (`dim_H(M_∞) ≈ log_2(3 / 2)`) & Master Hierarchy -/

section MahlerParityLiftAndMasterHierarchy

/-- Exact integer numerator of the Mahler `(2/3)`-value of a binary word `w`:
`mahlerWordNum w = ∑_{j < |w|} b_j · 2^j · 3^{|w| - 1 - j}`, so `mahlerWordVal w = mahlerWordNum w / 3^{|w|}`. -/
def mahlerWordNum (w : List Bool) : ℕ :=
  ∑ j ∈ Finset.range w.length, if w.getD j false then 2 ^ j * 3 ^ (w.length - 1 - j) else 0

/-- Mahler `(2/3)`-value of a binary word `w`: `(1 / 3) ∑_{j < |w|} b_j (2 / 3)^j`. -/
noncomputable def mahlerWordVal (w : List Bool) : ℝ :=
  (mahlerWordNum w : ℝ) / (3 : ℝ) ^ w.length

/-- Prefix-closed Mahler `Z`-number parity subshift predicate: every subword has Mahler value `< 1 / 2`. -/
def bitMahlerPrefix (w : List Bool) : Prop :=
  ∀ i ≤ w.length, ∀ L ≤ w.length - i, 2 * mahlerWordNum ((w.drop i).take L) < 3 ^ L

/-- Binary Mahler `Z`-number parity lift `M_∞ ⊆ ℕ → Bool`. -/
def bitMahlerSet : Set (ℕ → Bool) :=
  treeSet bitMahlerPrefix

/-- `2`-adic Mahler `Z`-number parity lift `M_∞ ⊆ ℤ_[2]`. -/
noncomputable def mahlerParitySet : Set ℤ_[2] :=
  padicOfBits '' bitMahlerSet

/-! #### Exact Algebraic Identities for `mahlerWordVal` -/

private theorem mahlerWordVal_nil_md : mahlerWordVal [] = 0 := by
  simp [mahlerWordVal, mahlerWordNum]

private theorem mahlerWordVal_cons_md (b : Bool) (tl : List Bool) :
    mahlerWordVal (b :: tl) = (if b then (1 / 3 : ℝ) else 0) + (2 / 3 : ℝ) * mahlerWordVal tl := by
  unfold mahlerWordVal mahlerWordNum
  rw [List.length_cons, Finset.sum_range_succ']
  have h0 : (b :: tl).getD 0 false = b := rfl
  have hsucc : ∀ j : ℕ, (b :: tl).getD (j + 1) false = tl.getD j false := fun _ => rfl
  simp only [h0, hsucc, pow_zero, one_mul, Nat.add_sub_cancel, Nat.sub_zero]
  have hsum_eq : (∑ j ∈ Finset.range tl.length,
        if tl.getD j false = true then 2 ^ (j + 1) * 3 ^ (tl.length - (j + 1)) else 0) =
      2 * (∑ j ∈ Finset.range tl.length,
        if tl.getD j false = true then 2 ^ j * 3 ^ (tl.length - 1 - j) else 0) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _
    cases tl.getD j false
    · simp
    · simp only [↓reduceIte, pow_succ', show tl.length - (j + 1) = tl.length - 1 - j by omega]; ring
  rw [hsum_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, pow_succ]
  have h3pos : (3 : ℝ) ^ tl.length ≠ 0 := by positivity
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_zero, add_zero, zero_add]
  · field_simp [h3pos]
  · rw [Nat.cast_pow, Nat.cast_ofNat]; field_simp [h3pos]; ring

private theorem mahlerWordVal_lt_half_iff_md (w : List Bool) :
    mahlerWordVal w < 1 / 2 ↔ 2 * mahlerWordNum w < 3 ^ w.length := by
  unfold mahlerWordVal
  rw [div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
  have h : (mahlerWordNum w : ℝ) * 2 < 1 * (3 : ℝ) ^ w.length ↔
      ((2 * mahlerWordNum w : ℕ) : ℝ) < ((3 ^ w.length : ℕ) : ℝ) := by
    push_cast; constructor <;> intro h <;> linarith only [h]
  rw [h, Nat.cast_lt]

/-! #### Inner 4-Block Prefix-Free Renewal Code `C₃ = {0, 100, 101000000, 101000001000}` (`Fin 12` Automaton) -/

private def c3Next_md : Fin 12 → Bool → Option (Fin 12)
  | ⟨0, _⟩, false => some ⟨0, by omega⟩
  | ⟨0, _⟩, true => some ⟨1, by omega⟩
  | ⟨1, _⟩, false => some ⟨2, by omega⟩
  | ⟨1, _⟩, true => none
  | ⟨2, _⟩, false => some ⟨0, by omega⟩
  | ⟨2, _⟩, true => some ⟨3, by omega⟩
  | ⟨3, _⟩, false => some ⟨4, by omega⟩
  | ⟨3, _⟩, true => none
  | ⟨4, _⟩, false => some ⟨5, by omega⟩
  | ⟨4, _⟩, true => none
  | ⟨5, _⟩, false => some ⟨6, by omega⟩
  | ⟨5, _⟩, true => none
  | ⟨6, _⟩, false => some ⟨7, by omega⟩
  | ⟨6, _⟩, true => none
  | ⟨7, _⟩, false => some ⟨8, by omega⟩
  | ⟨7, _⟩, true => none
  | ⟨8, _⟩, false => some ⟨0, by omega⟩
  | ⟨8, _⟩, true => some ⟨9, by omega⟩
  | ⟨9, _⟩, false => some ⟨10, by omega⟩
  | ⟨9, _⟩, true => none
  | ⟨10, _⟩, false => some ⟨11, by omega⟩
  | ⟨10, _⟩, true => none
  | ⟨11, _⟩, false => some ⟨0, by omega⟩
  | ⟨11, _⟩, true => none

private def c3Run_md : Fin 12 → List Bool → Option (Fin 12)
  | st, [] => some st
  | st, b :: tl => match c3Next_md st b with
      | none => none
      | some st' => c3Run_md st' tl

private def c3Valid_md (w : List Bool) : Prop :=
  (c3Run_md 0 w).isSome = true

private theorem c3Run_append_md (st : Fin 12) (u v : List Bool) :
    c3Run_md st (u ++ v) = match c3Run_md st u with | none => none | some st' => c3Run_md st' v := by
  induction u generalizing st with
  | nil => rfl
  | cons b tl ih =>
      simp only [List.cons_append, c3Run_md]
      cases c3Next_md st b with
      | none => rfl
      | some st' => exact ih st'

private theorem c3Valid_prefix_closed_md :
    ∀ w : List Bool, ∀ a : Bool, c3Valid_md (w ++ [a]) → c3Valid_md w := by
  intro w a h
  unfold c3Valid_md at h ⊢
  rw [c3Run_append_md] at h
  cases hrun : c3Run_md 0 w with
  | none => simp [hrun] at h
  | some _ => rfl

/-- Exact 12-state Mahler potential certifying `mahlerWordVal u + (2/3)^|u| * M(end) ≤ M(start) ≤ 1/2`. -/
private noncomputable def c3MahlerPot_md : Fin 12 → ℝ
  | ⟨0, _⟩ => 1 / 2
  | ⟨1, _⟩ => 43846 / 177147
  | ⟨2, _⟩ => 21923 / 59049
  | ⟨3, _⟩ => 1120 / 19683
  | ⟨4, _⟩ => 560 / 6561
  | ⟨5, _⟩ => 280 / 2187
  | ⟨6, _⟩ => 140 / 729
  | ⟨7, _⟩ => 70 / 243
  | ⟨8, _⟩ => 35 / 81
  | ⟨9, _⟩ => 4 / 27
  | ⟨10, _⟩ => 2 / 9
  | ⟨11, _⟩ => 1 / 3

private theorem c3MahlerPot_bounds_md (st : Fin 12) :
    0 < c3MahlerPot_md st ∧ c3MahlerPot_md st ≤ 1 / 2 := by
  fin_cases st <;> constructor <;> norm_num [c3MahlerPot_md]

private theorem c3MahlerPot_step_md (st : Fin 12) (b : Bool) (st' : Fin 12)
    (h : c3Next_md st b = some st') :
    (if b then (1 / 3 : ℝ) else 0) + (2 / 3 : ℝ) * c3MahlerPot_md st' ≤ c3MahlerPot_md st := by
  fin_cases st <;> cases b <;> simp [c3Next_md] at h <;> subst h <;> norm_num [c3MahlerPot_md]

private theorem c3Run_mahlerVal_le_md (st : Fin 12) (u : List Bool) (st' : Fin 12)
    (hrun : c3Run_md st u = some st') :
    mahlerWordVal u + (2 / 3 : ℝ) ^ u.length * c3MahlerPot_md st' ≤ c3MahlerPot_md st := by
  induction u generalizing st with
  | nil =>
      simp [c3Run_md] at hrun; subst hrun
      simp [mahlerWordVal_nil_md]
  | cons b tl ih =>
      simp only [c3Run_md] at hrun
      cases hnext : c3Next_md st b with
      | none => simp [hnext] at hrun
      | some st1 =>
          simp only [hnext] at hrun
          have hih := ih st1 hrun
          have hstep := c3MahlerPot_step_md st b st1 hnext
          rw [mahlerWordVal_cons_md, List.length_cons, pow_succ']
          have hmul := mul_le_mul_of_nonneg_left hih (by norm_num : (0 : ℝ) ≤ 2 / 3)
          linarith only [hmul, hstep,
            show (2 / 3 : ℝ) * (mahlerWordVal tl + (2 / 3 : ℝ) ^ tl.length * c3MahlerPot_md st') =
              (2 / 3 : ℝ) * mahlerWordVal tl + (2 / 3 : ℝ) * (2 / 3 : ℝ) ^ tl.length * c3MahlerPot_md st' by ring]

/-- Every `C₃`-valid word satisfies `bitMahlerPrefix`! -/
private theorem c3Valid_imp_bitMahlerPrefix_md (w : List Bool) (h : c3Valid_md w) :
    bitMahlerPrefix w := by
  unfold c3Valid_md at h
  cases hrun : c3Run_md 0 w with
  | none => simp [hrun] at h
  | some st_end =>
      intro i hi L hL
      have hlenL : ((w.drop i).take L).length = L := by simp; omega
      suffices hlt : mahlerWordVal ((w.drop i).take L) < 1 / 2 by
        rw [mahlerWordVal_lt_half_iff_md, hlenL] at hlt
        exact hlt
      -- Split `w = w.take i ++ (w.drop i).take L ++ (w.drop i).drop L`!
      have hw_split : w = w.take i ++ ((w.drop i).take L ++ (w.drop i).drop L) := by
        rw [List.take_append_drop, List.take_append_drop]
      rw [hw_split, c3Run_append_md] at hrun
      cases h1 : c3Run_md 0 (w.take i) with
      | none => simp [h1] at hrun
      | some st_i =>
          simp only [h1] at hrun
          rw [c3Run_append_md] at hrun
          cases h2 : c3Run_md st_i ((w.drop i).take L) with
          | none => simp [h2] at hrun
          | some st_j =>
              have hval := c3Run_mahlerVal_le_md st_i ((w.drop i).take L) st_j h2
              have hpos : 0 < (2 / 3 : ℝ) ^ ((w.drop i).take L).length * c3MahlerPot_md st_j :=
                mul_pos (by positivity) (c3MahlerPot_bounds_md st_j).1
              have hhalf := (c3MahlerPot_bounds_md st_i).2
              linarith only [hval, hpos, hhalf]

/-- Exact Parry Markov transition weights for `C₃` at `r = 1000 / 1497` (`ρ = 1497 / 1000`). -/
private noncomputable def c3R_md : ℝ := 1000 / 1497
private noncomputable def c3S_md : ℝ := c3R_md + c3R_md ^ 3 + c3R_md ^ 9 + c3R_md ^ 12
private noncomputable def c3Q0_md : ℝ := c3R_md / c3S_md
private noncomputable def c3Q1_md : ℝ := c3R_md ^ 3 / c3S_md
private noncomputable def c3Q2_md : ℝ := c3R_md ^ 9 / c3S_md
private noncomputable def c3Q3_md : ℝ := c3R_md ^ 12 / c3S_md

private theorem c3S_gt_one_md : 1 < c3S_md := by
  unfold c3S_md c3R_md; norm_num

private noncomputable def c3Prob_md : Fin 12 → Bool → ℝ
  | ⟨0, _⟩, false => c3Q0_md
  | ⟨0, _⟩, true => c3Q1_md + c3Q2_md + c3Q3_md
  | ⟨1, _⟩, false => 1
  | ⟨1, _⟩, true => 0
  | ⟨2, _⟩, false => c3Q1_md / (c3Q1_md + c3Q2_md + c3Q3_md)
  | ⟨2, _⟩, true => (c3Q2_md + c3Q3_md) / (c3Q1_md + c3Q2_md + c3Q3_md)
  | ⟨3, _⟩, false => 1
  | ⟨3, _⟩, true => 0
  | ⟨4, _⟩, false => 1
  | ⟨4, _⟩, true => 0
  | ⟨5, _⟩, false => 1
  | ⟨5, _⟩, true => 0
  | ⟨6, _⟩, false => 1
  | ⟨6, _⟩, true => 0
  | ⟨7, _⟩, false => 1
  | ⟨7, _⟩, true => 0
  | ⟨8, _⟩, false => c3Q2_md / (c3Q2_md + c3Q3_md)
  | ⟨8, _⟩, true => c3Q3_md / (c3Q2_md + c3Q3_md)
  | ⟨9, _⟩, false => 1
  | ⟨9, _⟩, true => 0
  | ⟨10, _⟩, false => 1
  | ⟨10, _⟩, true => 0
  | ⟨11, _⟩, false => 1
  | ⟨11, _⟩, true => 0

private noncomputable def c3MassAux_md : Fin 12 → List Bool → ℝ
  | _, [] => 1
  | st, b :: tl => match c3Next_md st b with
      | none => 0
      | some st' => c3Prob_md st b * c3MassAux_md st' tl

private noncomputable def c3Mass_md (w : List Bool) : ℝ := c3MassAux_md 0 w

private theorem c3Prob_nonneg_md (st : Fin 12) (b : Bool) : 0 ≤ c3Prob_md st b := by
  have hr : 0 < c3R_md := by unfold c3R_md; norm_num
  have hS : 0 < c3S_md := lt_trans zero_lt_one c3S_gt_one_md
  have hq0 : 0 < c3Q0_md := div_pos hr hS
  have hq1 : 0 < c3Q1_md := div_pos (pow_pos hr 3) hS
  have hq2 : 0 < c3Q2_md := div_pos (pow_pos hr 9) hS
  have hq3 : 0 < c3Q3_md := div_pos (pow_pos hr 12) hS
  fin_cases st <;> cases b <;> dsimp only [c3Prob_md] <;> positivity

private theorem c3Prob_sum_one_md (st : Fin 12) :
    (match c3Next_md st false with | none => 0 | some _ => c3Prob_md st false) +
    (match c3Next_md st true with | none => 0 | some _ => c3Prob_md st true) = 1 := by
  have hr : 0 < c3R_md := by unfold c3R_md; norm_num
  have hS : 0 < c3S_md := lt_trans zero_lt_one c3S_gt_one_md
  have hq1 : 0 < c3Q1_md := div_pos (pow_pos hr 3) hS
  have hq2 : 0 < c3Q2_md := div_pos (pow_pos hr 9) hS
  have hq3 : 0 < c3Q3_md := div_pos (pow_pos hr 12) hS
  fin_cases st <;> simp only [c3Next_md, c3Prob_md, add_zero]
  · unfold c3Q0_md c3Q1_md c3Q2_md c3Q3_md c3S_md
    field_simp [ne_of_gt hS]; ring
  · field_simp [show c3Q1_md + c3Q2_md + c3Q3_md ≠ 0 by positivity]; ring
  · field_simp [show c3Q2_md + c3Q3_md ≠ 0 by positivity]

private theorem c3MassAux_nonneg_md (st : Fin 12) (w : List Bool) : 0 ≤ c3MassAux_md st w := by
  induction w generalizing st with
  | nil => simp [c3MassAux_md]
  | cons b tl ih =>
      simp only [c3MassAux_md]
      cases c3Next_md st b with
      | none => exact le_refl 0
      | some st' => exact mul_nonneg (c3Prob_nonneg_md st b) (ih st')

private theorem c3MassAux_add_md (st : Fin 12) (w : List Bool) :
    c3MassAux_md st (w ++ [false]) + c3MassAux_md st (w ++ [true]) = c3MassAux_md st w := by
  induction w generalizing st with
  | nil =>
      simp only [List.nil_append, c3MassAux_md, mul_one]
      exact c3Prob_sum_one_md st
  | cons b tl ih =>
      simp only [List.cons_append, c3MassAux_md]
      cases c3Next_md st b with
      | none => simp
      | some st' => rw [← mul_add, ih st']

private theorem c3MassAux_eq_zero_of_none_md (st : Fin 12) (w : List Bool)
    (h : c3Run_md st w = none) : c3MassAux_md st w = 0 := by
  induction w generalizing st with
  | nil => simp [c3Run_md] at h
  | cons b tl ih =>
      simp only [c3Run_md] at h
      simp only [c3MassAux_md]
      cases hnext : c3Next_md st b with
      | none => rfl
      | some st' => simp only [hnext] at h ⊢; rw [ih st' h, mul_zero]

private theorem sum_levelWords_c3Mass_valid_eq_one_md (L : ℕ) :
    ∑ w ∈ (levelWords L).filter c3Valid_md, c3Mass_md w = 1 := by
  have htot : ∑ w ∈ levelWords L, c3Mass_md w = 1 := by
    induction L with
    | zero =>
        have h0 : levelWords 0 = {[]} := by
          ext w; simp only [mem_levelWords_iff_md, Finset.mem_singleton, List.length_eq_zero_iff]
        rw [h0, Finset.sum_singleton]; rfl
    | succ L ih =>
        rw [sum_levelWords_succ_md]
        simpa only [c3Mass_md, c3MassAux_add_md] using ih
  rw [← htot]
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro w hw hnot
  have hnone : c3Run_md 0 w = none := by
    cases hrun : c3Run_md 0 w with
    | none => rfl
    | some st => exact absurd (Finset.mem_filter.mpr ⟨hw, by simp [c3Valid_md, hrun]⟩) hnot
  exact c3MassAux_eq_zero_of_none_md 0 w hnone

/-- Remaining-mass-normalized potential `c3FrostPot_md st = W st / r^(dep st)` for exact Frostman bound! -/
private noncomputable def c3FrostPot_md : Fin 12 → ℝ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => (c3Q1_md + c3Q2_md + c3Q3_md) / c3R_md
  | ⟨2, _⟩ => (c3Q1_md + c3Q2_md + c3Q3_md) / c3R_md ^ 2
  | ⟨3, _⟩ => (c3Q2_md + c3Q3_md) / c3R_md ^ 3
  | ⟨4, _⟩ => (c3Q2_md + c3Q3_md) / c3R_md ^ 4
  | ⟨5, _⟩ => (c3Q2_md + c3Q3_md) / c3R_md ^ 5
  | ⟨6, _⟩ => (c3Q2_md + c3Q3_md) / c3R_md ^ 6
  | ⟨7, _⟩ => (c3Q2_md + c3Q3_md) / c3R_md ^ 7
  | ⟨8, _⟩ => (c3Q2_md + c3Q3_md) / c3R_md ^ 8
  | ⟨9, _⟩ => c3Q3_md / c3R_md ^ 9
  | ⟨10, _⟩ => c3Q3_md / c3R_md ^ 10
  | ⟨11, _⟩ => c3Q3_md / c3R_md ^ 11

private theorem c3FrostPot_step_md (st : Fin 12) (b : Bool) (st' : Fin 12)
    (h : c3Next_md st b = some st') :
    c3Prob_md st b * c3FrostPot_md st ≤ c3R_md * c3FrostPot_md st' := by
  have hr : 0 < c3R_md := by unfold c3R_md; norm_num
  have hS : 1 < c3S_md := c3S_gt_one_md
  have hS_pos : 0 < c3S_md := lt_trans zero_lt_one hS
  have hq1 : 0 < c3Q1_md := div_pos (pow_pos hr 3) hS_pos
  have hq2 : 0 < c3Q2_md := div_pos (pow_pos hr 9) hS_pos
  have hq3 : 0 < c3Q3_md := div_pos (pow_pos hr 12) hS_pos
  have hdiv_S : c3R_md / c3S_md ≤ c3R_md := div_le_self (le_of_lt hr) (le_of_lt hS)
  fin_cases st <;> cases b <;> simp [c3Next_md] at h <;> subst h <;> dsimp only [c3Prob_md, c3FrostPot_md]
  · rw [mul_one, mul_one]; exact hdiv_S
  · field_simp [ne_of_gt hr]; rfl
  · field_simp [ne_of_gt hr]; rfl
  · rw [mul_one]; unfold c3Q1_md
    have heq : c3R_md ^ 3 / c3S_md / (c3R_md ^ 3 / c3S_md + c3Q2_md + c3Q3_md) *
        ((c3R_md ^ 3 / c3S_md + c3Q2_md + c3Q3_md) / c3R_md ^ 2) = c3R_md / c3S_md := by
      have hne : c3R_md ^ 3 / c3S_md + c3Q2_md + c3Q3_md ≠ 0 := by
        change c3Q1_md + c3Q2_md + c3Q3_md ≠ 0; positivity
      field_simp [hne, ne_of_gt hr, ne_of_gt hS_pos]
    rw [heq]; exact hdiv_S
  · have hne : c3Q1_md + c3Q2_md + c3Q3_md ≠ 0 := by positivity
    field_simp [hne, ne_of_gt hr]; rfl
  · field_simp [ne_of_gt hr]; rfl
  · field_simp [ne_of_gt hr]; rfl
  · field_simp [ne_of_gt hr]; rfl
  · field_simp [ne_of_gt hr]; rfl
  · field_simp [ne_of_gt hr]; rfl
  · rw [mul_one]; unfold c3Q2_md
    have heq : c3R_md ^ 9 / c3S_md / (c3R_md ^ 9 / c3S_md + c3Q3_md) *
        ((c3R_md ^ 9 / c3S_md + c3Q3_md) / c3R_md ^ 8) = c3R_md / c3S_md := by
      have hne : c3R_md ^ 9 / c3S_md + c3Q3_md ≠ 0 := by change c3Q2_md + c3Q3_md ≠ 0; positivity
      field_simp [hne, ne_of_gt hr, ne_of_gt hS_pos]
    rw [heq]; exact hdiv_S
  · have hne : c3Q2_md + c3Q3_md ≠ 0 := by positivity
    field_simp [hne, ne_of_gt hr]; rfl
  · field_simp [ne_of_gt hr]; rfl
  · field_simp [ne_of_gt hr]; rfl
  · rw [one_mul, mul_one]; unfold c3Q3_md
    have heq : c3R_md ^ 12 / c3S_md / c3R_md ^ 11 = c3R_md / c3S_md := by
      field_simp [ne_of_gt hr, ne_of_gt hS_pos]
    rw [heq]; exact hdiv_S

private theorem c3FrostPot_le_bound_md (st : Fin 12) : c3FrostPot_md st ≤ 1 / c3R_md ^ 11 := by
  have hr : 0 < c3R_md := by unfold c3R_md; norm_num
  have hr1 : c3R_md ≤ 1 := by unfold c3R_md; norm_num
  have hS : 0 < c3S_md := lt_trans zero_lt_one c3S_gt_one_md
  have hq0 : 0 ≤ c3Q0_md := le_of_lt (div_pos hr hS)
  have hq1 : 0 ≤ c3Q1_md := le_of_lt (div_pos (pow_pos hr 3) hS)
  have hq2 : 0 ≤ c3Q2_md := le_of_lt (div_pos (pow_pos hr 9) hS)
  have hq3 : 0 ≤ c3Q3_md := le_of_lt (div_pos (pow_pos hr 12) hS)
  have hsum1 : c3Q0_md + c3Q1_md + c3Q2_md + c3Q3_md = 1 := by
    unfold c3Q0_md c3Q1_md c3Q2_md c3Q3_md c3S_md; field_simp [ne_of_gt hS]
  have hW1 : c3Q1_md + c3Q2_md + c3Q3_md ≤ 1 := by linarith only [hsum1, hq0]
  have hW2 : c3Q2_md + c3Q3_md ≤ 1 := by linarith only [hsum1, hq0, hq1]
  have hW3 : c3Q3_md ≤ 1 := by linarith only [hsum1, hq0, hq1, hq2]
  have hpow : ∀ d : ℕ, d ≤ 11 → (1 : ℝ) / c3R_md ^ d ≤ 1 / c3R_md ^ 11 := fun d hd =>
    one_div_le_one_div_of_le (pow_pos hr 11) (pow_le_pow_of_le_one (le_of_lt hr) hr1 hd)
  fin_cases st <;> dsimp only [c3FrostPot_md]
  · simpa using hpow 0 (by omega)
  · exact le_trans (div_le_div_of_nonneg_right hW1 (le_of_lt hr)) (by simpa using hpow 1 (by omega))
  · exact le_trans (div_le_div_of_nonneg_right hW1 (pow_nonneg (le_of_lt hr) 2)) (hpow 2 (by omega))
  · exact le_trans (div_le_div_of_nonneg_right hW2 (pow_nonneg (le_of_lt hr) 3)) (hpow 3 (by omega))
  · exact le_trans (div_le_div_of_nonneg_right hW2 (pow_nonneg (le_of_lt hr) 4)) (hpow 4 (by omega))
  · exact le_trans (div_le_div_of_nonneg_right hW2 (pow_nonneg (le_of_lt hr) 5)) (hpow 5 (by omega))
  · exact le_trans (div_le_div_of_nonneg_right hW2 (pow_nonneg (le_of_lt hr) 6)) (hpow 6 (by omega))
  · exact le_trans (div_le_div_of_nonneg_right hW2 (pow_nonneg (le_of_lt hr) 7)) (hpow 7 (by omega))
  · exact le_trans (div_le_div_of_nonneg_right hW2 (pow_nonneg (le_of_lt hr) 8)) (hpow 8 (by omega))
  · exact le_trans (div_le_div_of_nonneg_right hW3 (pow_nonneg (le_of_lt hr) 9)) (hpow 9 (by omega))
  · exact le_trans (div_le_div_of_nonneg_right hW3 (pow_nonneg (le_of_lt hr) 10)) (hpow 10 (by omega))
  · exact div_le_div_of_nonneg_right hW3 (pow_nonneg (le_of_lt hr) 11)

private theorem c3Mass_frostman_md (w : List Bool) :
    c3Mass_md w ≤ (1 / c3R_md ^ 11) * c3R_md ^ w.length := by
  have haux : ∀ (st : Fin 12) (u : List Bool),
      c3MassAux_md st u * c3FrostPot_md st ≤
        c3R_md ^ u.length * (1 / c3R_md ^ 11) := by
    intro st u
    induction u generalizing st with
    | nil =>
        simp only [c3MassAux_md, one_mul, List.length_nil, pow_zero]
        exact c3FrostPot_le_bound_md st
    | cons b tl ih =>
        simp only [c3MassAux_md, List.length_cons]
        rw [pow_succ' c3R_md tl.length]
        have hr : 0 < c3R_md := by unfold c3R_md; norm_num
        cases hnext : c3Next_md st b with
        | none => rw [zero_mul]; positivity
        | some st' =>
            have hstep := c3FrostPot_step_md st b st' hnext
            have hih := ih st'
            have hnn : 0 ≤ c3MassAux_md st' tl := c3MassAux_nonneg_md st' tl
            calc c3Prob_md st b * c3MassAux_md st' tl * c3FrostPot_md st
                = c3MassAux_md st' tl * (c3Prob_md st b * c3FrostPot_md st) := by ring
              _ ≤ c3MassAux_md st' tl * (c3R_md * c3FrostPot_md st') := mul_le_mul_of_nonneg_left hstep hnn
              _ = c3R_md * (c3MassAux_md st' tl * c3FrostPot_md st') := by ring
              _ ≤ c3R_md * (c3R_md ^ tl.length * (1 / c3R_md ^ 11)) := mul_le_mul_of_nonneg_left hih (le_of_lt hr)
              _ = c3R_md * c3R_md ^ tl.length * (1 / c3R_md ^ 11) := by ring
  have h0 := haux 0 w
  have hp0 : c3FrostPot_md 0 = 1 := rfl
  rw [hp0, mul_one] at h0
  unfold c3Mass_md
  linarith only [h0, show c3R_md ^ w.length * (1 / c3R_md ^ 11) = (1 / c3R_md ^ 11) * c3R_md ^ w.length by ring]

/-- **Theorem 4.1 (`mahlerParitySet_hausdorffDimLower`) — Inner Renewal Code Lower Bound**:
`HasTwoAdicHausdorffDimLower mahlerParitySet (Real.log (1497 / 1000) / Real.log 2)`. -/
theorem mahlerParitySet_hausdorffDimLower :
    HasTwoAdicHausdorffDimLower mahlerParitySet (Real.log (1497 / 1000 : ℝ) / Real.log 2) := by
  unfold mahlerParitySet
  rw [hasTwoAdicHausdorffDimLower_image_padicOfBits]
  intro s hs hzero
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsub : treeSet c3Valid_md ⊆ bitMahlerSet := fun b hb k => c3Valid_imp_bitMahlerPrefix_md _ (hb k)
  have hfrost : ∀ w : List Bool, c3Valid_md w →
      c3Mass_md w ≤ (1 / c3R_md ^ 11) * (2 : ℝ) ^ (-s * (w.length : ℝ)) := by
    intro w _
    have h1 := c3Mass_frostman_md w
    have hpow : c3R_md ^ w.length ≤ (2 : ℝ) ^ (-s * (w.length : ℝ)) := by
      have hr_pos : 0 < c3R_md := by unfold c3R_md; norm_num
      have hr_eq : c3R_md ^ w.length = (2 : ℝ) ^ (-(Real.log (1497 / 1000 : ℝ) / Real.log 2) * (w.length : ℝ)) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos hr_pos, Real.rpow_def_of_pos two_pos]
        congr 1
        have hlogr : Real.log c3R_md = -Real.log (1497 / 1000 : ℝ) := by
          unfold c3R_md; rw [← Real.log_inv, inv_div]
        rw [hlogr]; field_simp [ne_of_gt hlog2]
      rw [hr_eq]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      have hlen : (0 : ℝ) ≤ (w.length : ℝ) := Nat.cast_nonneg _
      nlinarith only [hs, hlen]
    exact le_trans h1 (mul_le_mul_of_nonneg_left hpow (by unfold c3R_md; positivity))
  exact bitHausdorffDim_ge_of_compact_mass c3Valid_md c3Valid_prefix_closed_md
    c3Mass_md (c3MassAux_nonneg_md 0) (c3MassAux_add_md 0) one_pos (by unfold c3R_md; positivity)
    (fun L => le_of_eq (sum_levelWords_c3Mass_valid_eq_one_md L).symm) hfrost
    (hasBitHausdorffZero_mono_set hsub hzero)

/-! #### Outer 8-State `F₅` Forbidden-Word Automaton (`1502 / 1000`, `u = [791, 397, 596, 104, 156, 234, 351, 527]`) -/

private def f5Next_md : Fin 8 → Bool → Option (Fin 8)
  | ⟨0, _⟩, false => some ⟨0, by omega⟩
  | ⟨0, _⟩, true => some ⟨1, by omega⟩
  | ⟨1, _⟩, false => some ⟨2, by omega⟩
  | ⟨1, _⟩, true => none
  | ⟨2, _⟩, false => some ⟨0, by omega⟩
  | ⟨2, _⟩, true => some ⟨3, by omega⟩
  | ⟨3, _⟩, false => some ⟨4, by omega⟩
  | ⟨3, _⟩, true => none
  | ⟨4, _⟩, false => some ⟨5, by omega⟩
  | ⟨4, _⟩, true => none
  | ⟨5, _⟩, false => some ⟨6, by omega⟩
  | ⟨5, _⟩, true => none
  | ⟨6, _⟩, false => some ⟨7, by omega⟩
  | ⟨6, _⟩, true => none
  | ⟨7, _⟩, false => some ⟨0, by omega⟩
  | ⟨7, _⟩, true => none

private def f5Run_md : Fin 8 → List Bool → Option (Fin 8)
  | st, [] => some st
  | st, b :: tl => match f5Next_md st b with
      | none => none
      | some st' => f5Run_md st' tl

private def f5Suffix_md : Fin 8 → List Bool
  | ⟨0, _⟩ => []
  | ⟨1, _⟩ => [true]
  | ⟨2, _⟩ => [true, false]
  | ⟨3, _⟩ => [true, false, true]
  | ⟨4, _⟩ => [true, false, true, false]
  | ⟨5, _⟩ => [true, false, true, false, false]
  | ⟨6, _⟩ => [true, false, true, false, false, false]
  | ⟨7, _⟩ => [true, false, true, false, false, false, false]

private theorem f5Run_append_md (st : Fin 8) (u v : List Bool) :
    f5Run_md st (u ++ v) = match f5Run_md st u with | none => none | some st' => f5Run_md st' v := by
  induction u generalizing st with
  | nil => rfl
  | cons b tl ih =>
      simp only [List.cons_append, f5Run_md]
      cases f5Next_md st b with
      | none => rfl
      | some st' => exact ih st'

private theorem f5Run_suffix_md (w : List Bool) (st : Fin 8) (h : f5Run_md 0 w = some st) :
    f5Suffix_md st <:+ w := by
  induction w using List.reverseRecOn generalizing st with
  | nil =>
      simp [f5Run_md] at h; subst h; exact List.nil_suffix
  | append_singleton u b ih =>
      rw [f5Run_append_md] at h
      cases hu : f5Run_md 0 u with
      | none => simp [hu] at h
      | some st0 =>
          simp only [hu, f5Run_md] at h
          have hsuf0 := ih st0 hu
          rcases hsuf0 with ⟨pref, hpref⟩
          fin_cases st0 <;> cases b <;> simp [f5Next_md] at h <;> subst h
          · exact List.nil_suffix
          · exact ⟨u, rfl⟩
          · refine ⟨pref, ?_⟩; rw [← hpref, List.append_assoc]; rfl
          · exact List.nil_suffix
          · refine ⟨pref, ?_⟩; rw [← hpref, List.append_assoc]; rfl
          · refine ⟨pref, ?_⟩; rw [← hpref, List.append_assoc]; rfl
          · refine ⟨pref, ?_⟩; rw [← hpref, List.append_assoc]; rfl
          · refine ⟨pref, ?_⟩; rw [← hpref, List.append_assoc]; rfl
          · refine ⟨pref, ?_⟩; rw [← hpref, List.append_assoc]; rfl
          · exact List.nil_suffix

private theorem bitMahlerPrefix_imp_f5Run_isSome_md (w : List Bool) (h : bitMahlerPrefix w) :
    (f5Run_md 0 w).isSome = true := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton u b ih =>
      have hu : bitMahlerPrefix u := by
        intro i hi L hL
        have h1 := h i (by simp; omega) L (by simp; omega)
        have hsub : ((u ++ [b]).drop i).take L = (u.drop i).take L := by
          rw [List.drop_append_of_le_length hi, List.take_append_of_le_length (by simp; omega)]
        rwa [hsub] at h1
      have hih := ih hu
      rw [f5Run_append_md]
      cases hru : f5Run_md 0 u with
      | none => simp [hru] at hih
      | some st0 =>
          simp only [f5Run_md]
          cases hnext : f5Next_md st0 b with
          | some st1 => rfl
          | none =>
              exfalso
              rcases f5Run_suffix_md u st0 hru with ⟨pref, hpref⟩
              have hbad_sub : 3 ^ (f5Suffix_md st0 ++ [b]).length ≤ 2 * mahlerWordNum (f5Suffix_md st0 ++ [b]) := by
                fin_cases st0 <;> cases b <;> simp [f5Next_md] at hnext
                · decide
                · decide
                · decide
                · decide
                · decide
                · decide
              have hdrop : ((u ++ [b]).drop pref.length).take (f5Suffix_md st0 ++ [b]).length =
                  f5Suffix_md st0 ++ [b] := by
                rw [← hpref, List.append_assoc, List.drop_left, List.take_length]
              have hlen_tot : pref.length + (f5Suffix_md st0 ++ [b]).length = (u ++ [b]).length := by
                have := congrArg List.length hpref
                simp at this ⊢; omega
              have hmah := h pref.length (by omega) (f5Suffix_md st0 ++ [b]).length (by omega)
              rw [hdrop] at hmah
              omega

private def f5Cert_md : Fin 8 → ℕ := ![791, 397, 596, 104, 156, 234, 351, 527]

private theorem f5Cert_ge_104_md (st : Fin 8) : 104 ≤ f5Cert_md st := by
  fin_cases st <;> norm_num [f5Cert_md]

private theorem f5Cert_step_md (st : Fin 8) :
    1000 * ((match f5Next_md st false with | none => 0 | some j => f5Cert_md j) +
      (match f5Next_md st true with | none => 0 | some j => f5Cert_md j)) ≤ 1502 * f5Cert_md st := by
  fin_cases st <;> norm_num [f5Next_md, f5Cert_md]

private theorem f5_levelWords_weighted_bound_md (k : ℕ) (st : Fin 8) :
    1000 ^ k * (∑ w ∈ levelWords k, match f5Run_md st w with | none => 0 | some st' => f5Cert_md st') ≤
      1502 ^ k * f5Cert_md st := by
  induction k generalizing st with
  | zero =>
      have h0 : levelWords 0 = {[]} := by
        ext w; simp only [mem_levelWords_iff_md, Finset.mem_singleton, List.length_eq_zero_iff]
      rw [h0, Finset.sum_singleton]; simp [f5Run_md]
  | succ k ih =>
      -- Split `levelWords (k + 1)` by FIRST bit (`false :: tl` and `true :: tl`)!
      have hsplit : levelWords (k + 1) =
          (levelWords k).image (fun tl => false :: tl) ∪ (levelWords k).image (fun tl => true :: tl) := by
        ext w
        simp only [mem_levelWords_iff_md, Finset.mem_union, Finset.mem_image]
        constructor
        · intro hlen
          cases w with
          | nil => simp at hlen
          | cons b tl =>
              cases b
              · left; exact ⟨tl, by simpa using hlen, rfl⟩
              · right; exact ⟨tl, by simpa using hlen, rfl⟩
        · rintro (⟨tl, htl, rfl⟩ | ⟨tl, htl, rfl⟩) <;> simp [htl]
      have hdisj : Disjoint ((levelWords k).image (fun tl => false :: tl))
          ((levelWords k).image (fun tl => true :: tl)) := by
        rw [Finset.disjoint_left]; intro w h1 h2
        rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨_, _, heq⟩
        simp at heq
      rw [hsplit, Finset.sum_union hdisj,
        Finset.sum_image (fun _ _ _ _ h => (List.cons.inj h).2),
        Finset.sum_image (fun _ _ _ _ h => (List.cons.inj h).2)]
      have hbr : ∀ b : Bool,
          1000 ^ k * (∑ tl ∈ levelWords k, match f5Run_md st (b :: tl) with | none => 0 | some st' => f5Cert_md st') ≤
            1502 ^ k * (match f5Next_md st b with | none => 0 | some j => f5Cert_md j) := by
        intro b
        cases hnext : f5Next_md st b with
        | none =>
            have hz : ∀ tl ∈ levelWords k, (match f5Run_md st (b :: tl) with | none => 0 | some st' => f5Cert_md st') = 0 := by
              intro tl _; simp [f5Run_md, hnext]
            rw [Finset.sum_eq_zero hz]; simp
        | some j =>
            have heq : ∀ tl ∈ levelWords k,
                (match f5Run_md st (b :: tl) with | none => 0 | some st' => f5Cert_md st') =
                  match f5Run_md j tl with | none => 0 | some st' => f5Cert_md st' := by
              intro tl _; simp [f5Run_md, hnext]
            rw [Finset.sum_congr rfl heq]; exact ih j
      have hsum_br := Nat.add_le_add (hbr false) (hbr true)
      have hstep := f5Cert_step_md st
      calc 1000 ^ (k + 1) * ((∑ tl ∈ levelWords k, match f5Run_md st (false :: tl) with | none => 0 | some st' => f5Cert_md st') +
              ∑ tl ∈ levelWords k, match f5Run_md st (true :: tl) with | none => 0 | some st' => f5Cert_md st')
          = 1000 * (1000 ^ k * (∑ tl ∈ levelWords k, match f5Run_md st (false :: tl) with | none => 0 | some st' => f5Cert_md st') +
              1000 ^ k * (∑ tl ∈ levelWords k, match f5Run_md st (true :: tl) with | none => 0 | some st' => f5Cert_md st')) := by
                rw [pow_succ']; ring
        _ ≤ 1000 * (1502 ^ k * (match f5Next_md st false with | none => 0 | some j => f5Cert_md j) +
              1502 ^ k * (match f5Next_md st true with | none => 0 | some j => f5Cert_md j)) :=
                Nat.mul_le_mul_left 1000 hsum_br
        _ = 1502 ^ k * (1000 * ((match f5Next_md st false with | none => 0 | some j => f5Cert_md j) +
              (match f5Next_md st true with | none => 0 | some j => f5Cert_md j))) := by ring
        _ ≤ 1502 ^ k * (1502 * f5Cert_md st) := Nat.mul_le_mul_left (1502 ^ k) hstep
        _ = 1502 ^ (k + 1) * f5Cert_md st := by rw [pow_succ']; ring

/-- **Theorem 4.2 (`mahlerParitySet_hausdorffDimUpper`) — Outer 8-State `F₅` Upper Bound**:
`HasTwoAdicHausdorffDimUpper mahlerParitySet (Real.log (1502 / 1000) / Real.log 2)`. -/
theorem mahlerParitySet_hausdorffDimUpper :
    HasTwoAdicHausdorffDimUpper mahlerParitySet (Real.log (1502 / 1000 : ℝ) / Real.log 2) := by
  unfold mahlerParitySet
  rw [hasTwoAdicHausdorffDimUpper_image_padicOfBits]
  apply hasBitHausdorffDimUpper_of_levelCount
  refine ⟨791 / 104, by norm_num, 0, fun k _ => ?_⟩
  have hsub : (levelWords k).filter (fun w => (bitCyl w ∩ bitMahlerSet).Nonempty) ⊆
      (levelWords k).filter (fun w => (f5Run_md 0 w).isSome = true) := by
    intro w hw
    have hlen : w.length = k := mem_levelWords_iff_md.mp (Finset.mem_filter.mp hw).1
    rcases (Finset.mem_filter.mp hw).2 with ⟨b, hbcyl, hbM⟩
    have hpw : prefixList k b = w := by rw [← hlen]; exact (mem_bitCyl_iff_prefixList_md w b).mp hbcyl
    have hmah : bitMahlerPrefix w := by rw [← hpw]; exact hbM k
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).1, bitMahlerPrefix_imp_f5Run_isSome_md w hmah⟩
  have hcard_le : 104 * ((levelWords k).filter (fun w => (f5Run_md 0 w).isSome = true)).card ≤
      ∑ w ∈ levelWords k, match f5Run_md 0 w with | none => 0 | some st' => f5Cert_md st' := by
    have h1 : 104 * ((levelWords k).filter (fun w => (f5Run_md 0 w).isSome = true)).card =
        ∑ _w ∈ (levelWords k).filter (fun w => (f5Run_md 0 w).isSome = true), 104 := by
      rw [Finset.sum_const, smul_eq_mul, mul_comm]
    rw [h1]
    refine le_trans (Finset.sum_le_sum fun w hw => ?_)
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Nat.zero_le _))
    have hsome : (f5Run_md 0 w).isSome = true := (Finset.mem_filter.mp hw).2
    cases hrun : f5Run_md 0 w with
    | none => simp [hrun] at hsome
    | some st' => exact f5Cert_ge_104_md st'
  have hwt := f5_levelWords_weighted_bound_md k 0
  have hnat : 1000 ^ k * (104 * ((levelWords k).filter (fun w => (bitCyl w ∩ bitMahlerSet).Nonempty)).card) ≤
      1502 ^ k * 791 := by
    have hc1 := Nat.mul_le_mul_left 104 (Finset.card_le_card hsub)
    have hc2 := Nat.mul_le_mul_left (1000 ^ k) (le_trans hc1 hcard_le)
    exact le_trans hc2 (by simpa [f5Cert_md] using hwt)
  have hR : (((levelWords k).filter (fun w => (bitCyl w ∩ bitMahlerSet).Nonempty)).card : ℝ) ≤
      (791 / 104 : ℝ) * (1502 / 1000 : ℝ) ^ k := by
    have hnatR : (1000 : ℝ) ^ k * (104 * (((levelWords k).filter (fun w => (bitCyl w ∩ bitMahlerSet).Nonempty)).card : ℝ)) ≤
        (1502 : ℝ) ^ k * 791 := by exact_mod_cast hnat
    rw [div_pow, show (791 / 104 : ℝ) * ((1502 : ℝ) ^ k / (1000 : ℝ) ^ k) =
        ((1502 : ℝ) ^ k * 791) / ((1000 : ℝ) ^ k * 104) by ring,
      le_div_iff₀ (by positivity)]
    linarith only [hnatR]
  have hpow_eq : (1502 / 1000 : ℝ) ^ k = (2 : ℝ) ^ ((k : ℝ) * (Real.log (1502 / 1000 : ℝ) / Real.log 2)) := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num), Real.rpow_def_of_pos two_pos]
    congr 1; field_simp [ne_of_gt hlog2]
  rw [hpow_eq] at hR
  have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hnn : 0 ≤ (2 : ℝ) ^ ((k : ℝ) * (Real.log (1502 / 1000 : ℝ) / Real.log 2)) :=
    Real.rpow_nonneg (by norm_num) _
  nlinarith only [hR, hk1, hnn]

/-! #### Certified Rational Pinch Around `log_2(3 / 2)` & Master Multifractal Hierarchy Theorem -/

/-- Certified rational brackets pinching `dim_H(M_∞)` within `0.003` of `log_2(3 / 2) ≈ 0.584963`:
`582 / 1000 < log_2(1497 / 1000) < log_2(3 / 2) < log_2(1502 / 1000) < 587 / 1000 < 3 / 5`. -/
theorem mahler_log2_brackets :
    (582 / 1000 : ℝ) < Real.log (1497 / 1000 : ℝ) / Real.log 2 ∧
    Real.log (1497 / 1000 : ℝ) / Real.log 2 < Real.log (3 / 2 : ℝ) / Real.log 2 ∧
    Real.log (3 / 2 : ℝ) / Real.log 2 < Real.log (1502 / 1000 : ℝ) / Real.log 2 ∧
    Real.log (1502 / 1000 : ℝ) / Real.log 2 < (587 / 1000 : ℝ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl2_lo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hl2_hi : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  have h1 := (log_rat_bounds_md (r := (1497 / 1000 : ℝ)) (by norm_num)).1
  have h2 := (log_rat_bounds_md (r := (1502 / 1000 : ℝ)) (by norm_num)).2
  norm_num at h1 h2
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [lt_div_iff₀ hlog2]; linarith only [h1, hl2_hi]
  · exact div_lt_div_of_pos_right (Real.log_lt_log (by norm_num) (by norm_num)) hlog2
  · exact div_lt_div_of_pos_right (Real.log_lt_log (by norm_num) (by norm_num)) hlog2
  · rw [div_lt_iff₀ hlog2]; linarith only [h2, hl2_lo]

/-- **Theorem 4.3 (`mahlerParitySet_hausdorffDim_pinched`)**:
The Mahler `Z`-number parity lift `mahlerParitySet ⊆ ℤ_[2]` has `2`-adic Hausdorff dimension
strictly pinched inside `[582 / 1000, 587 / 1000]` (within `3 / 1000` of `log_2(3 / 2)`). -/
theorem mahlerParitySet_hausdorffDim_pinched :
    HasTwoAdicHausdorffDimLower mahlerParitySet (582 / 1000 : ℝ) ∧
    HasTwoAdicHausdorffDimUpper mahlerParitySet (587 / 1000 : ℝ) := by
  rcases mahler_log2_brackets with ⟨hlo, _, _, hhi⟩
  constructor
  · intro s hs; exact mahlerParitySet_hausdorffDimLower s (lt_trans hs hlo)
  · intro s hs; exact mahlerParitySet_hausdorffDimUpper s (lt_trans hhi hs)

/-- **Theorem 4.4 (`two_adic_multifractal_dimension_master`) — Master `2`-Adic Multifractal Dimension
Hierarchy for Collatz, Generalized `q x + 1` Terras Sets, & the Mahler `Z`-Number Parity Lift**:
Unites all four pillars of `Collatz/TwoAdicMultifractalDimension.lean`:
1. **Besicovitch–Eggleston Spectrum**: `∀ α ∈ [0, 1], HasTwoAdicHausdorffDim (collatzDriftSet α) (binEntropy2 α)`
   (`dim_H(E_0) = dim_H(E_1) = 0`, `dim_H(E_{1/2}) = 1`);
2. **Subcritical Collatz Terras (`q = 3`)**: exact Hausdorff & box dimension `binEntropy2 (log 2 / log 3)`,
   exponentially decaying `2`-adic Haar density (`→ 0`), and certified bracket
   `9499 / 10000 < binEntropy2 (log 2 / log 3) < 19 / 20 < 1`;
3. **Critical Terras (`q = 4`)**: exact Ballot identity `∀ k, bitTerrasSurvCount 4 k = Nat.choose k (k / 2)`,
   vanishing `2`-adic Haar density (`→ 0`), YET full Hausdorff & box dimension `1`;
4. **Expansive Terras (`q ≥ 5`)**: strictly positive `2`-adic Haar density (`∃ c_q > 0`) and Hausdorff & box dimension `1`;
5. **Mahler `Z`-Number Parity Lift `M_∞`**: Hausdorff dimension strictly pinched in `[582 / 1000, 587 / 1000]`
   (strictly below `3 / 5 < 9499 / 10000 < dim_H(S_∞^{(3)}) < 19 / 20 < 1`). -/
theorem two_adic_multifractal_dimension_master :
    (∀ {α : ℝ}, 0 ≤ α → α ≤ 1 → HasTwoAdicHausdorffDim (collatzDriftSet α) (binEntropy2 α)) ∧
    HasTwoAdicHausdorffDim (collatzDriftSet 0) 0 ∧
    HasTwoAdicHausdorffDim (collatzDriftSet 1) 0 ∧
    HasTwoAdicHausdorffDim (collatzDriftSet (1 / 2 : ℝ)) 1 ∧
    HasTwoAdicHausdorffDim collatzTerrasSurvSet (binEntropy2 (Real.log 2 / Real.log 3)) ∧
    HasTwoAdicBoxDim collatzTerrasSurvSet (binEntropy2 (Real.log 2 / Real.log 3)) ∧
    Filter.Tendsto (terrasHaarDensity 3) Filter.atTop (nhds 0) ∧
    ((9499 / 10000 : ℝ) < binEntropy2 (Real.log 2 / Real.log 3) ∧
      binEntropy2 (Real.log 2 / Real.log 3) < (19 / 20 : ℝ)) ∧
    (∀ k : ℕ, bitTerrasSurvCount 4 k = Nat.choose k (k / 2)) ∧
    Filter.Tendsto (terrasHaarDensity 4) Filter.atTop (nhds 0) ∧
    HasTwoAdicHausdorffDim (terrasSurvSet 4) 1 ∧
    HasTwoAdicBoxDim (terrasSurvSet 4) 1 ∧
    (∀ {q : ℕ}, 5 ≤ q →
      (∃ c_q : ℝ, 0 < c_q ∧ ∀ k : ℕ, c_q ≤ terrasHaarDensity q k) ∧
      HasTwoAdicHausdorffDim (terrasSurvSet q) 1 ∧
      HasTwoAdicBoxDim (terrasSurvSet q) 1) ∧
    (HasTwoAdicHausdorffDimLower mahlerParitySet (582 / 1000 : ℝ) ∧
      HasTwoAdicHausdorffDimUpper mahlerParitySet (587 / 1000 : ℝ)) ∧
    ((0 : ℝ) < 582 / 1000 ∧ (587 / 1000 : ℝ) < 3 / 5 ∧ (3 / 5 : ℝ) < 9499 / 10000 ∧
      (9499 / 10000 : ℝ) < binEntropy2 (Real.log 2 / Real.log 3) ∧
      binEntropy2 (Real.log 2 / Real.log 3) < 19 / 20 ∧ (19 / 20 : ℝ) < 1) := by
  refine ⟨fun h0 h1 => collatzDriftSet_hausdorffDim h0 h1,
    collatzDriftSet_zero_hausdorffDim,
    collatzDriftSet_one_hausdorffDim,
    collatzDriftSet_half_hausdorffDim,
    collatzTerrasSurvSet_hausdorffDim,
    collatzTerrasSurvSet_boxDim,
    terrasHaarDensity_three_tendsto_zero,
    binEntropy2_log2_div_log3_brackets,
    bitTerrasSurvCount_four_eq_choose,
    terrasHaarDensity_four_tendsto_zero,
    terrasSurvSet_four_hausdorffDim,
    terrasSurvSet_four_boxDim,
    fun hq => ⟨terrasHaarDensity_ge_five_pos hq, terrasSurvSet_ge_five_hausdorffDim hq, terrasSurvSet_ge_five_boxDim hq⟩,
    mahlerParitySet_hausdorffDim_pinched,
    ⟨by norm_num, by norm_num, by norm_num,
      binEntropy2_log2_div_log3_brackets.1, binEntropy2_log2_div_log3_brackets.2, by norm_num⟩⟩

end MahlerParityLiftAndMasterHierarchy
