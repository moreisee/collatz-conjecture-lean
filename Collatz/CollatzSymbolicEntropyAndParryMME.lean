module

public import Collatz.Basic
public import Collatz.TwoAdic
public import Collatz.TwoAdicErgodicity
public import Collatz.PadicMatthewsWattsErgodicity
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Symbolic & Metric Entropy, Smooth `C`-Invariant Measure `μ_C`, Golden-Mean Parry MME,
# Finite-Truncation Syracuse Kac/Abramov Formulas, & Universal `4.82×` Time-Change Invariant

Using purely finite sums, `2`-adic/`p`-adic cylinder algebra, and elementary real analysis
(purely finite partitions and finite sums, with zero abstract measure-library or infinite-series
machinery), this module proves:

1. **§1 (`GoldenMeanSubshiftAndMuC`)**:
   - Standard `2`-adic Collatz map `collatzStep2 : ℤ_[2] → ℤ_[2]` compatible with `collatzIter`.
   - Exact `11`-free Golden-Mean subshift language `noAdjOnesFinset k` of cardinality `Nat.fib (k + 2)`
     and topological entropy `h_top(C) = Real.log Real.goldenRatio`.
   - Exact `2`-adic cylinder structure of every `11`-free word (`collatzCylinder_eq_singleton_cylinderSet`),
     proving `2`-adic Haar is NOT `C`-invariant (`3/4 ≠ 1/2` on `[0]`).
   - Smooth `C`-invariant Markov measure `muC` (`π = (2/3, 1/3)`, `P(0→0) = P(0→1) = 1/2, P(1→0) = 1`),
     its exact piecewise-constant Radon–Nikodym density `d μ_C / d μ_Haar = (4/3)·1_{2ℤ_2} + (2/3)·1_{2ℤ_2+1}`
     on every `11`-free cylinder (`muC_eq_rn_mul_haar`), and exact `C`-invariance (`muC_collatz_invariant`).
2. **§2 (`MetricEntropiesAndParryMME`)**:
   - Exact finite-partition Shannon cylinder entropies for Compressed `T` (`h_Haar(T) = h_top(T) = log 2`),
     Standard `C` under `μ_C` (`H_k(μ_C) = (2/3)(k - 1) log 2 + binEnt (1/3) ⇒ h_{μ_C}(C) = (2/3) log 2`),
     and Standard `C` under the Golden-Mean **Parry MME `μ_Parry`**
     (`H_k(μ_Parry) = (k - 1) log φ + binEnt (1 / (φ^2 + 1)) ⇒ h_{μ_Parry}(C) = log φ = h_top(C)`).
   - Pure-algebraic **Golden-Mean Variational Principle (`goldenMean_variational_principle`)**:
     `binEnt p / (1 + p) ≤ log φ` for all `p ∈ (0, 1)`, with equality iff `p = 1 / φ^2`.
   - Certified numerical separation `46209/100000 < (2/3) log 2 < 46210/100000 < 48121/100000 < log φ < 48122/100000`
     AND the **Parry Faster-Drift Theorem**: `|λ_{μ_Parry}(C)| / |λ_{μ_C}(C)| > 206 / 100`.
3. **§3 (`SyracuseKacAbramovAndPadicMWEntropy`)**:
   - Exact finite-truncation Kac return-time (`E[τ_M] = 2 - 2^{-(M - 1)} → 2`) and Abramov entropy
     (`H(Geom_M) = (2 - 2^{-(M - 2)}) log 2 → 2 log 2`) formulas for Syracuse `S` (finite sums only),
     bridged directly to `syracuseVal` on odd residues, plus unbounded topological branch count.
   - Universal `p`-adic Matthews–Watts entropy `h_top(M) = h_Haar(M) = Real.log p` for every prime `p`
     and coprime `p`-branch map `M`.
4. **§4 (`AbramovKacProportionalityAndMaster`)**:
   - Exact `1 : 2/3 : 2` Abramov–Kac proportionality for both entropy and Lyapunov drift across
     `(T, C, S)`, the universal time-change invariant `h / |λ| = 2 log 2 / log(4/3) ∈ (48188/10000, 48189/10000)`
     (`4.82×` past Terras), and the capstone theorem `collatz_symbolic_entropy_parry_master`.
-/

@[expose] public section

open scoped BigOperators Classical

/-! ## §1. Golden-Mean Subshift (`Fib(k + 2)`), `2`-Adic `collatzStep2`, Haar Non-Invariance, & `μ_C` -/

section GoldenMeanSubshiftAndMuC

/-- Standard Collatz map extended to `ℤ_[2]`: `x / 2` if `2 ∣ x`, else `3 * x + 1`. -/
noncomputable def collatzStep2 (x : ℤ_[2]) : ℤ_[2] :=
  if (2 : ℤ_[2]) ∣ x then divTwo2 x else 3 * x + 1

theorem collatzStep2_even {x : ℤ_[2]} (h : (2 : ℤ_[2]) ∣ x) :
    collatzStep2 x = divTwo2 x := by
  unfold collatzStep2; simp only [h, ↓reduceIte]

theorem collatzStep2_odd {x : ℤ_[2]} (h : ¬ (2 : ℤ_[2]) ∣ x) :
    collatzStep2 x = 3 * x + 1 := by
  unfold collatzStep2; simp only [h, ↓reduceIte]

theorem collatzStep2_compStep2_of_odd {x : ℤ_[2]} (h : ¬ (2 : ℤ_[2]) ∣ x) :
    collatzStep2 (collatzStep2 x) = compStep2 x := by
  rw [collatzStep2_odd h]
  have hev : (2 : ℤ_[2]) ∣ (3 * x + 1) := two_dvd_three_mul_add_one_of_not_dvd h
  rw [collatzStep2_even hev]
  unfold compStep2; simp only [h, ↓reduceIte]

theorem collatzStep2_even_of_odd {x : ℤ_[2]} (h : ¬ (2 : ℤ_[2]) ∣ x) :
    (2 : ℤ_[2]) ∣ collatzStep2 x := by
  rw [collatzStep2_odd h]
  exact two_dvd_three_mul_add_one_of_not_dvd h

/-- Compatibility of `collatzStep2` with `collatzStep` under `ℕ ↪ ℤ_[2]`. -/
theorem collatzStep2_natCast (n : ℕ) : collatzStep2 (n : ℤ_[2]) = (collatzStep n : ℤ_[2]) := by
  by_cases h : n % 2 = 0
  · have h2 : (2 : ℤ_[2]) ∣ (n : ℤ_[2]) := (two_dvd_natCast_iff n).mpr h
    rw [collatzStep2_even h2, collatzStep_even h]
    apply mul_left_cancel₀ two_ne_zero_padic
    rw [two_mul_divTwo2 h2]
    have hnat : 2 * (n / 2) = n := by omega
    exact_mod_cast hnat.symm
  · have hodd : n % 2 = 1 := by omega
    have h2 : ¬ (2 : ℤ_[2]) ∣ (n : ℤ_[2]) := by rw [two_dvd_natCast_iff]; omega
    rw [collatzStep2_odd h2, collatzStep_odd hodd]
    push_cast; ring

/-- Compatibility of iterates of `collatzStep2` with `collatzIter` under `ℕ ↪ ℤ_[2]`. -/
theorem collatzStep2_iter_natCast (k n : ℕ) :
    (collatzStep2^[k]) (n : ℤ_[2]) = (collatzIter k n : ℤ_[2]) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, collatzStep2_natCast, ih, collatzIter_succ]

/-- Length-`k` standard Collatz parity word of `x : ℤ_[2]` (`true` = odd, `false` = even). -/
noncomputable def collatzParityWord (k : ℕ) (x : ℤ_[2]) : Fin k → Bool :=
  fun i => decide (¬ (2 : ℤ_[2]) ∣ (collatzStep2^[i.1]) x)

/-- Golden-Mean (`11`-free) admissibility predicate on length-`k` binary words: no two adjacent `true`s. -/
def IsNoAdjOnes {k : ℕ} (w : Fin k → Bool) : Prop :=
  ∀ i : Fin k, ∀ hi : i.1 + 1 < k, w i = true → w ⟨i.1 + 1, hi⟩ = false

/-- The `Finset` of all length-`k` `11`-free (Golden-Mean) binary words. -/
noncomputable def noAdjOnesFinset (k : ℕ) : Finset (Fin k → Bool) :=
  Finset.univ.filter IsNoAdjOnes

/-- Every standard Collatz parity word on `ℤ_[2]` is `11`-free (`IsNoAdjOnes`). -/
theorem collatzParityWord_isNoAdjOnes (k : ℕ) (x : ℤ_[2]) :
    IsNoAdjOnes (collatzParityWord k x) := by
  intro i hi htrue
  unfold collatzParityWord at htrue ⊢
  simp only [decide_eq_true_eq, decide_eq_false_iff_not, not_not] at htrue ⊢
  rw [Function.iterate_succ_apply']
  exact collatzStep2_even_of_odd htrue

/-- Exact `2`-adic cylinder depth of a length-`k` word `w`: `#(0s in w) + (1 if last bit is 1 else 0)`. -/
def collatzWordDepth : ∀ {k : ℕ}, (Fin k → Bool) → ℕ
  | 0, _ => 0
  | k + 1, w =>
      (Finset.univ.filter fun i : Fin (k + 1) => w i = false).card +
        if w (Fin.last k) = true then 1 else 0

/-- Exact `2`-adic Haar cylinder weight `2 ^ (-collatzWordDepth w)` of a length-`k` standard Collatz cylinder. -/
noncomputable def collatzCylinderHaar {k : ℕ} (w : Fin k → Bool) : ℝ :=
  (1 / 2 : ℝ) ^ collatzWordDepth w

/-- General `11`-free Golden-Mean Markov transition probability `P_p(a → b)` with `P(0 → 1) = p`. -/
def gmTransProb (p : ℝ) (a b : Bool) : ℝ :=
  match a, b with
  | false, false => 1 - p
  | false, true  => p
  | true,  false => 1
  | true,  true  => 0

/-- Stationary initial distribution `π_p(0) = 1 / (1 + p)`, `π_p(1) = p / (1 + p)` of the Golden-Mean Markov chain. -/
noncomputable def gmInitProb (p : ℝ) (a : Bool) : ℝ :=
  if a = false then 1 / (1 + p) else p / (1 + p)

/-- Cylinder probability `μ_p([w]) = π_p(w_0) * ∏_{i < k - 1} P_p(w_i → w_{i+1})` on length-`k` words. -/
noncomputable def gmMarkovProb (p : ℝ) : ∀ {k : ℕ}, (Fin k → Bool) → ℝ
  | 0, _ => 1
  | k + 1, w => gmInitProb p (w 0) * ∏ i : Fin k, gmTransProb p (w i.castSucc) (w i.succ)

/-- The unique smooth `C`-invariant Markov cylinder measure `μ_C` (`p = 1/2`, `π = (2/3, 1/3)`). -/
noncomputable def muC {k : ℕ} (w : Fin k → Bool) : ℝ :=
  gmMarkovProb (1 / 2 : ℝ) w

/-- The Golden-Mean **Parry Measure of Maximal Entropy** `μ_Parry` (`p = 1 / φ^2`). -/
noncomputable def muParry {k : ℕ} (w : Fin k → Bool) : ℝ :=
  gmMarkovProb (1 / Real.goldenRatio ^ 2) w

private theorem isNoAdjOnes_snoc_false_iff {k : ℕ} {w : Fin k → Bool} :
    IsNoAdjOnes (Fin.snoc (α := fun _ => Bool) w false) ↔ IsNoAdjOnes w := by
  constructor
  · intro h i hi htrue
    have h1 := h i.castSucc (by dsimp only [Fin.val_castSucc]; omega)
    have hcast2 : (⟨i.1 + 1, by omega⟩ : Fin (k + 1)) = (⟨i.1 + 1, hi⟩ : Fin k).castSucc := rfl
    rw [Fin.snoc_castSucc] at h1
    rw [show (⟨i.castSucc.1 + 1, _⟩ : Fin (k + 1)) = (⟨i.1 + 1, hi⟩ : Fin k).castSucc from rfl, Fin.snoc_castSucc] at h1
    exact h1 htrue
  · intro h i hi htrue
    by_cases hlast : i.1 + 1 = k
    · have hcast : (⟨i.1 + 1, hi⟩ : Fin (k + 1)) = Fin.last k := Fin.ext hlast
      rw [hcast, Fin.snoc_last]
    · have hik : i.1 + 1 < k := by omega
      have hi_lt : i.1 < k := by omega
      have hcast1 : i = (⟨i.1, hi_lt⟩ : Fin k).castSucc := Fin.ext rfl
      have hcast2 : (⟨i.1 + 1, hi⟩ : Fin (k + 1)) = (⟨i.1 + 1, hik⟩ : Fin k).castSucc := rfl
      rw [hcast1, Fin.snoc_castSucc] at htrue
      rw [hcast2, Fin.snoc_castSucc]
      exact h ⟨i.1, hi_lt⟩ hik htrue

private theorem isNoAdjOnes_snoc_true_iff {k : ℕ} {w : Fin (k + 1) → Bool} :
    IsNoAdjOnes (Fin.snoc (α := fun _ => Bool) w true) ↔ IsNoAdjOnes w ∧ w (Fin.last k) = false := by
  constructor
  · intro h
    refine ⟨fun i hi htrue => ?_, ?_⟩
    · have h1 := h i.castSucc (by dsimp only [Fin.val_castSucc]; omega)
      rw [Fin.snoc_castSucc] at h1
      rw [show (⟨i.castSucc.1 + 1, _⟩ : Fin (k + 2)) = (⟨i.1 + 1, hi⟩ : Fin (k + 1)).castSucc from rfl, Fin.snoc_castSucc] at h1
      exact h1 htrue
    · by_contra hne
      have htrue : w (Fin.last k) = true := by cases h' : w (Fin.last k) <;> simp_all
      have h1 := h (Fin.last k).castSucc (by dsimp only [Fin.val_castSucc, Fin.val_last]; omega)
      rw [Fin.snoc_castSucc] at h1
      rw [show (⟨(Fin.last k).castSucc.1 + 1, _⟩ : Fin (k + 2)) = Fin.last (k + 1) from Fin.ext rfl, Fin.snoc_last] at h1
      have hcontra := h1 htrue
      cases hcontra
  · rintro ⟨hw, hlast0⟩ i hi htrue
    by_cases hlast : i.1 + 1 = k + 1
    · have hik : i.1 = k := by omega
      have hcast1 : i = (Fin.last k).castSucc := Fin.ext hik
      rw [hcast1, Fin.snoc_castSucc, hlast0] at htrue
      cases htrue
    · have hik : i.1 + 1 < k + 1 := by omega
      have hi_lt : i.1 < k + 1 := by omega
      have hcast1 : i = (⟨i.1, hi_lt⟩ : Fin (k + 1)).castSucc := Fin.ext rfl
      have hcast2 : (⟨i.1 + 1, hi⟩ : Fin (k + 2)) = (⟨i.1 + 1, hik⟩ : Fin (k + 1)).castSucc := rfl
      rw [hcast1, Fin.snoc_castSucc] at htrue
      rw [hcast2, Fin.snoc_castSucc]
      exact hw ⟨i.1, hi_lt⟩ hik htrue

private theorem isNoAdjOnes_init {k : ℕ} {w : Fin (k + 1) → Bool} (h : IsNoAdjOnes w) :
    IsNoAdjOnes (Fin.init w) := by
  intro i hi htrue
  have h1 := h i.castSucc (by dsimp only [Fin.val_castSucc]; omega)
  exact h1 htrue

private theorem isNoAdjOnes_tail {k : ℕ} {w : Fin (k + 1) → Bool} (h : IsNoAdjOnes w) :
    IsNoAdjOnes (Fin.tail w) := by
  intro i hi htrue
  have h1 := h i.succ (by dsimp only [Fin.val_succ]; omega)
  exact h1 htrue

/-- Decomposition of `noAdjOnesFinset (k + 2)` into end-`0` (`snoc _ false`) and end-`1` (`snoc _ true`) words. -/
private theorem noAdjOnesFinset_split_last (k : ℕ) :
    noAdjOnesFinset (k + 2) =
      (noAdjOnesFinset (k + 1)).image (fun w => Fin.snoc (α := fun _ => Bool) w false) ∪
      ((noAdjOnesFinset (k + 1)).filter (fun w => w (Fin.last k) = false)).image
        (fun w => Fin.snoc (α := fun _ => Bool) w true) := by
  ext v
  simp only [noAdjOnesFinset, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_union, Finset.mem_image]
  constructor
  · intro hv
    have hv_eq : v = Fin.snoc (α := fun _ => Bool) (Fin.init v) (v (Fin.last (k + 1))) := (Fin.snoc_init_self v).symm
    cases hlast : v (Fin.last (k + 1))
    · left
      refine ⟨Fin.init v, isNoAdjOnes_init hv, ?_⟩
      rw [← hlast]; exact hv_eq.symm
    · right
      have hsnoc : IsNoAdjOnes (Fin.snoc (α := fun _ => Bool) (Fin.init v) true) := by rw [← hlast, ← hv_eq]; exact hv
      have hp := isNoAdjOnes_snoc_true_iff.mp hsnoc
      refine ⟨Fin.init v, hp, ?_⟩
      rw [← hlast]; exact hv_eq.symm
  · rintro (⟨w, hw, rfl⟩ | ⟨w, ⟨hw, h0⟩, rfl⟩)
    · exact isNoAdjOnes_snoc_false_iff.mpr hw
    · exact isNoAdjOnes_snoc_true_iff.mpr ⟨hw, h0⟩

private theorem noAdjOnesFinset_split_disjoint (k : ℕ) :
    Disjoint
      ((noAdjOnesFinset (k + 1)).image (fun w => Fin.snoc (α := fun _ => Bool) w false))
      (((noAdjOnesFinset (k + 1)).filter (fun w => w (Fin.last k) = false)).image
        (fun w => Fin.snoc (α := fun _ => Bool) w true)) := by
  rw [Finset.disjoint_left]
  intro v h1 h2
  rcases Finset.mem_image.mp h1 with ⟨w1, _, rfl⟩
  rcases Finset.mem_image.mp h2 with ⟨w2, _, hEq⟩
  have hlast := congrFun hEq (Fin.last (k + 1))
  simp only [Fin.snoc_last] at hlast
  cases hlast

private theorem snoc_injective_st (k : ℕ) (b : Bool) :
    Function.Injective (fun w : Fin k → Bool => Fin.snoc (α := fun _ => Bool) w b) := by
  intro w₁ w₂ h
  funext i
  have hi := congrFun h i.castSucc
  simpa only [Fin.snoc_castSucc] using hi

/-- **Exact Golden-Mean Subshift Word Count**: `(noAdjOnesFinset k).card = Nat.fib (k + 2)`. -/
theorem noAdjOnesFinset_card (k : ℕ) : (noAdjOnesFinset k).card = Nat.fib (k + 2) := by
  have hboth : ∀ n : ℕ,
      (noAdjOnesFinset (n + 1)).card = Nat.fib (n + 3) ∧
      ((noAdjOnesFinset (n + 1)).filter (fun w => w (Fin.last n) = false)).card = Nat.fib (n + 2) := by
    intro n
    induction n with
    | zero =>
        constructor
        · have hset : noAdjOnesFinset 1 = Finset.univ := by
            ext w; simp only [noAdjOnesFinset, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
            intro i hi; omega
          rw [hset, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; rfl
        · have hset : (noAdjOnesFinset 1).filter (fun w => w (Fin.last 0) = false) = {fun _ => false} := by
            ext w
            simp only [noAdjOnesFinset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            constructor
            · rintro ⟨_, h0⟩; funext i; fin_cases i; exact h0
            · rintro rfl; exact ⟨fun i hi => by omega, rfl⟩
          rw [hset, Finset.card_singleton]; rfl
    | succ m ih =>
        have hcard_tot : (noAdjOnesFinset (m + 2)).card =
            (noAdjOnesFinset (m + 1)).card +
            ((noAdjOnesFinset (m + 1)).filter (fun w => w (Fin.last m) = false)).card := by
          rw [noAdjOnesFinset_split_last m, Finset.card_union_of_disjoint (noAdjOnesFinset_split_disjoint m),
            Finset.card_image_of_injective _ (snoc_injective_st (m + 1) false),
            Finset.card_image_of_injective _ (snoc_injective_st (m + 1) true)]
        have hfilt0 : (noAdjOnesFinset (m + 2)).filter (fun w => w (Fin.last (m + 1)) = false) =
            (noAdjOnesFinset (m + 1)).image (fun w => Fin.snoc (α := fun _ => Bool) w false) := by
          ext v
          rw [noAdjOnesFinset_split_last m]
          simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_image]
          constructor
          · rintro ⟨⟨w, hw, rfl⟩ | ⟨w, _, rfl⟩, hlast⟩
            · exact ⟨w, hw, rfl⟩
            · simp only [Fin.snoc_last] at hlast; cases hlast
          · rintro ⟨w, hw, rfl⟩
            exact ⟨Or.inl ⟨w, hw, rfl⟩, by simp only [Fin.snoc_last]⟩
        have hcard_end0 : ((noAdjOnesFinset (m + 2)).filter (fun w => w (Fin.last (m + 1)) = false)).card =
            (noAdjOnesFinset (m + 1)).card := by
          rw [hfilt0, Finset.card_image_of_injective _ (snoc_injective_st (m + 1) false)]
        constructor
        · have hfib : Nat.fib (m + 1 + 3) = Nat.fib (m + 2) + Nat.fib (m + 3) := by
            rw [show m + 1 + 3 = (m + 2) + 2 by omega, Nat.fib_add_two]
          rw [hcard_tot, ih.1, ih.2, hfib]; omega
        · rw [hcard_end0, ih.1]
  cases k with
  | zero =>
      have hset : noAdjOnesFinset 0 = Finset.univ := by
        ext w; simp only [noAdjOnesFinset, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        intro i hi; omega
      rw [hset, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, pow_zero]; rfl
  | succ m => exact (hboth m).1

/-- **Topological Entropy of Standard Collatz `C` = `Real.log Real.goldenRatio`**:
`log |noAdjOnesFinset k| / k → log φ` as `k → ∞`. -/
theorem topEntropy_collatz_eq_log_goldenRatio :
    Filter.Tendsto (fun k : ℕ => Real.log ((noAdjOnesFinset k).card : ℝ) / (k : ℝ))
      Filter.atTop (nhds (Real.log Real.goldenRatio)) := by
  have hφ_pos : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have hφ_gt1 : 1 < Real.goldenRatio := Real.one_lt_goldenRatio
  have hrt5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hψ_abs : |Real.goldenConj| < 1 := by
    rw [abs_lt]; constructor
    · linarith only [Real.neg_one_lt_goldenConj]
    · linarith only [Real.goldenConj_neg]
  have hbounds : ∀ k : ℕ, 1 ≤ k →
      (1 / (2 * Real.sqrt 5)) * Real.goldenRatio ^ (k + 2) ≤ ((noAdjOnesFinset k).card : ℝ) ∧
      ((noAdjOnesFinset k).card : ℝ) ≤ (2 / Real.sqrt 5) * Real.goldenRatio ^ (k + 2) := by
    intro k hk
    rw [noAdjOnesFinset_card k, Real.coe_fib_eq]
    have hψ_pow : |Real.goldenConj ^ (k + 2)| ≤ (1 / 2 : ℝ) * Real.goldenRatio ^ (k + 2) := by
      rw [abs_pow]
      have h1 : |Real.goldenConj| ^ (k + 2) ≤ 1 := pow_le_one₀ (abs_nonneg _) hψ_abs.le
      have h2 : (2 : ℝ) ≤ Real.goldenRatio ^ (k + 2) := by
        have hsq : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := Real.goldenRatio_sq
        have h2' : 2 ≤ Real.goldenRatio ^ 2 := by linarith only [hsq, hφ_gt1]
        have hpow : Real.goldenRatio ^ 2 ≤ Real.goldenRatio ^ (k + 2) :=
          pow_le_pow_right₀ hφ_gt1.le (by omega)
        linarith only [h2', hpow]
      linarith only [h1, h2]
    have hψ_le := (abs_le.mp hψ_pow).2
    have hψ_ge := (abs_le.mp hψ_pow).1
    constructor
    · rw [show (1 / (2 * Real.sqrt 5)) * Real.goldenRatio ^ (k + 2) =
        ((1 / 2 : ℝ) * Real.goldenRatio ^ (k + 2)) / Real.sqrt 5 by ring]
      exact div_le_div_of_nonneg_right (by linarith only [hψ_le]) hrt5_pos.le
    · rw [show (2 / Real.sqrt 5) * Real.goldenRatio ^ (k + 2) =
        (2 * Real.goldenRatio ^ (k + 2)) / Real.sqrt 5 by ring]
      exact div_le_div_of_nonneg_right (by linarith only [hψ_ge, pow_pos hφ_pos (k + 2)]) hrt5_pos.le
  have hlim_lo : Filter.Tendsto
      (fun k : ℕ => Real.log Real.goldenRatio + (2 * Real.log Real.goldenRatio + Real.log (1 / (2 * Real.sqrt 5))) / (k : ℝ))
      Filter.atTop (nhds (Real.log Real.goldenRatio)) := by
    simpa only [add_zero] using
      (tendsto_const_nhds (x := Real.log Real.goldenRatio)).add
        (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  have hlim_hi : Filter.Tendsto
      (fun k : ℕ => Real.log Real.goldenRatio + (2 * Real.log Real.goldenRatio + Real.log (2 / Real.sqrt 5)) / (k : ℝ))
      Filter.atTop (nhds (Real.log Real.goldenRatio)) := by
    simpa only [add_zero] using
      (tendsto_const_nhds (x := Real.log Real.goldenRatio)).add
        (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_lo hlim_hi ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlo := (hbounds k hk).1
    have hlog := Real.log_le_log (by positivity) hlo
    rw [Real.log_mul (by positivity) (pow_pos hφ_pos _).ne', Real.log_pow, Nat.cast_add, Nat.cast_ofNat] at hlog
    have hdiv := div_le_div_of_nonneg_right hlog hk_pos.le
    have hsimp : (Real.log (1 / (2 * Real.sqrt 5)) + ((k : ℝ) + 2) * Real.log Real.goldenRatio) / (k : ℝ) =
        Real.log Real.goldenRatio + (2 * Real.log Real.goldenRatio + Real.log (1 / (2 * Real.sqrt 5))) / (k : ℝ) := by
      field_simp [hk_pos.ne']; ring
    linarith only [hdiv, hsimp]
  · filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hcard_pos : (0 : ℝ) < ((noAdjOnesFinset k).card : ℝ) := lt_of_lt_of_le (by positivity) (hbounds k hk).1
    have hhi := (hbounds k hk).2
    have hlog := Real.log_le_log hcard_pos hhi
    rw [Real.log_mul (by positivity) (pow_pos hφ_pos _).ne', Real.log_pow, Nat.cast_add, Nat.cast_ofNat] at hlog
    have hdiv := div_le_div_of_nonneg_right hlog hk_pos.le
    have hsimp : (Real.log (2 / Real.sqrt 5) + ((k : ℝ) + 2) * Real.log Real.goldenRatio) / (k : ℝ) =
        Real.log Real.goldenRatio + (2 * Real.log Real.goldenRatio + Real.log (2 / Real.sqrt 5)) / (k : ℝ) := by
      field_simp [hk_pos.ne']; ring
    linarith only [hdiv, hsimp]

/-- Exact depth recurrence under `Fin.snoc` for `11`-free words. -/
private theorem collatzWordDepth_snoc {k : ℕ} (w : Fin (k + 1) → Bool) (b : Bool) :
    collatzWordDepth (Fin.snoc (α := fun _ => Bool) w b) =
      collatzWordDepth w + if w (Fin.last k) = false then 1 else 0 := by
  simp only [collatzWordDepth]
  have hzeros : (Finset.univ.filter fun i : Fin (k + 2) => Fin.snoc (α := fun _ => Bool) w b i = false).card =
      (Finset.univ.filter fun i : Fin (k + 1) => w i = false).card + if b = false then 1 else 0 := by
    rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
  rw [hzeros, Fin.snoc_last]
  cases w (Fin.last k) <;> cases b <;> simp

/-- Exact cylinder depth recurrence under `Fin.cons` for `11`-free words. -/
private theorem collatzWordDepth_cons_false {k : ℕ} (w : Fin (k + 1) → Bool) :
    collatzWordDepth (Fin.cons (α := fun _ => Bool) false w) = collatzWordDepth w + 1 := by
  simp only [collatzWordDepth]
  have hzeros : (Finset.univ.filter fun i : Fin (k + 2) => Fin.cons (α := fun _ => Bool) false w i = false).card =
      (Finset.univ.filter fun i : Fin (k + 1) => w i = false).card + 1 := by
    rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, ↓reduceIte, add_comm]
  have hlast : Fin.cons (α := fun _ => Bool) false w (Fin.last (k + 1)) = w (Fin.last k) := by
    rw [show Fin.last (k + 1) = (Fin.last k).succ by rfl, Fin.cons_succ]
  rw [hzeros, hlast]; omega

private theorem collatzWordDepth_cons_true_false {k : ℕ} (w : Fin k → Bool) :
    collatzWordDepth (Fin.cons (α := fun _ => Bool) true (Fin.cons (α := fun _ => Bool) false w)) =
      collatzWordDepth w + 1 := by
  cases k with
  | zero =>
      simp only [collatzWordDepth]
      have hzeros : (Finset.univ.filter fun i : Fin 2 =>
          Fin.cons (α := fun _ => Bool) true (Fin.cons (α := fun _ => Bool) false w) i = false).card = 1 := by
        rw [Finset.card_filter, Fin.sum_univ_two]; rfl
      have hlast : Fin.cons (α := fun _ => Bool) true (Fin.cons (α := fun _ => Bool) false w) (Fin.last 1) = false := rfl
      rw [hzeros, hlast]; simp
  | succ m =>
      simp only [collatzWordDepth]
      have hzeros : (Finset.univ.filter fun i : Fin (m + 3) =>
          Fin.cons (α := fun _ => Bool) true (Fin.cons (α := fun _ => Bool) false w) i = false).card =
          (Finset.univ.filter fun i : Fin (m + 1) => w i = false).card + 1 := by
        rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ, Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, Bool.true_eq_false, ↓reduceIte, zero_add, add_comm]
      have hlast : Fin.cons (α := fun _ => Bool) true (Fin.cons (α := fun _ => Bool) false w) (Fin.last (m + 2)) =
          w (Fin.last m) := by
        rw [show Fin.last (m + 2) = (Fin.last (m + 1)).succ by rfl, Fin.cons_succ,
          show Fin.last (m + 1) = (Fin.last m).succ by rfl, Fin.cons_succ]
      rw [hzeros, hlast]; omega

private theorem collatzParityWord_zero_false {k : ℕ} (x : ℤ_[2]) :
    collatzParityWord (k + 1) x 0 = false ↔ (2 : ℤ_[2]) ∣ x := by
  unfold collatzParityWord
  exact decide_eq_false_iff_not.trans not_not

private theorem collatzParityWord_zero_true {k : ℕ} (x : ℤ_[2]) :
    collatzParityWord (k + 1) x 0 = true ↔ ¬ (2 : ℤ_[2]) ∣ x := by
  unfold collatzParityWord
  exact decide_eq_true_iff

/-- **Exact `2`-Adic Clopen Cylinder Characterization of Every `11`-Free Standard Collatz Word**:
for EVERY `k` and EVERY `11`-free word `w : Fin k → Bool`, the cylinder
`{x : ℤ_[2] | collatzParityWord k x = w}` is a SINGLETON residue class mod `2 ^ (collatzWordDepth w)`
of exact `2`-adic Haar measure `(1 / 2) ^ (collatzWordDepth w)`! -/
theorem collatzCylinder_eq_singleton_cylinderSet :
    ∀ (k : ℕ) (w : Fin k → Bool), IsNoAdjOnes w →
      ∃ r : ZMod (2 ^ collatzWordDepth w),
        {x : ℤ_[2] | collatzParityWord k x = w} = cylinderSet (collatzWordDepth w) {r} ∧
        (haarClopen (collatzWordDepth w) {r} : ℝ) = collatzCylinderHaar w := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro w hw
    match k with
    | 0 =>
        have hdepth : collatzWordDepth w = 0 := rfl
        suffices h : ∃ r : ZMod (2 ^ 0),
            {x : ℤ_[2] | collatzParityWord 0 x = w} = cylinderSet 0 {r} ∧
            (haarClopen 0 {r} : ℝ) = (1 / 2 : ℝ) ^ 0 by
          unfold collatzCylinderHaar; rw [hdepth]; exact h
        refine ⟨0, ?_, ?_⟩
        · ext x
          simp only [Set.mem_ofPred_eq, cylinderSet, Finset.mem_singleton]
          exact ⟨fun _ => @Subsingleton.elim (ZMod 1) inferInstance
            (PadicInt.toZModPow 0 x) 0, fun _ => funext fun i => i.elim0⟩
        · unfold haarClopen; rw [Finset.card_singleton]; norm_num
    | 1 =>
        cases h0 : w 0
        · have hdepth : collatzWordDepth w = 1 := by
            simp only [collatzWordDepth]
            have hz : (Finset.univ.filter fun i : Fin 1 => w i = false).card = 1 := by
              rw [show (Finset.univ.filter fun i : Fin 1 => w i = false) = Finset.univ by
                ext i; fin_cases i; simp [h0]]; simp
            rw [hz, show Fin.last 0 = (0 : Fin 1) from rfl, h0]; simp
          suffices h : ∃ r : ZMod (2 ^ 1),
              {x : ℤ_[2] | collatzParityWord 1 x = w} = cylinderSet 1 {r} ∧
              (haarClopen 1 {r} : ℝ) = (1 / 2 : ℝ) ^ 1 by
            unfold collatzCylinderHaar; rw [hdepth]; exact h
          refine ⟨0, ?_, ?_⟩
          · ext x
            simp only [Set.mem_ofPred_eq, cylinderSet, Finset.mem_singleton]
            constructor
            · intro hx
              have h0x : (2 : ℤ_[2]) ∣ x := (collatzParityWord_zero_false x).mp (by rw [← h0]; exact congrFun hx 0)
              have hd := (two_pow_dvd_iff_toZModPow (k := 1) (x := x) (y := 0)).mp (by simpa only [pow_one, sub_zero] using h0x)
              simpa only [map_zero] using hd
            · intro hx
              have h2 : (2 : ℤ_[2]) ∣ x := by
                have hd := (two_pow_dvd_iff_toZModPow (k := 1) (x := x) (y := 0)).mpr (by simpa only [map_zero] using hx)
                simpa only [pow_one, sub_zero] using hd
              funext i; fin_cases i
              change collatzParityWord 1 x 0 = w 0
              rw [h0]
              exact (collatzParityWord_zero_false x).mpr h2
          · unfold haarClopen; norm_num
        · have hdepth : collatzWordDepth w = 1 := by
            simp only [collatzWordDepth]
            have hz : (Finset.univ.filter fun i : Fin 1 => w i = false).card = 0 := by
              rw [show (Finset.univ.filter fun i : Fin 1 => w i = false) = ∅ by
                ext i; fin_cases i; simp [h0]]; simp
            rw [hz, show Fin.last 0 = (0 : Fin 1) from rfl, h0]; simp
          suffices h : ∃ r : ZMod (2 ^ 1),
              {x : ℤ_[2] | collatzParityWord 1 x = w} = cylinderSet 1 {r} ∧
              (haarClopen 1 {r} : ℝ) = (1 / 2 : ℝ) ^ 1 by
            unfold collatzCylinderHaar; rw [hdepth]; exact h
          refine ⟨1, ?_, ?_⟩
          · ext x
            simp only [Set.mem_ofPred_eq, cylinderSet, Finset.mem_singleton]
            constructor
            · intro hx
              have h0x : ¬ (2 : ℤ_[2]) ∣ x := (collatzParityWord_zero_true x).mp (by rw [← h0]; exact congrFun hx 0)
              have hd := (two_pow_dvd_iff_toZModPow (k := 1) (x := x) (y := 1)).mp
                (by simpa only [pow_one] using two_dvd_sub_one_of_not_dvd h0x)
              simpa only [map_one] using hd
            · intro hx
              have hodd : ¬ (2 : ℤ_[2]) ∣ x := by
                intro h2
                have hd : PadicInt.toZModPow 1 x = 0 := by
                  have := (two_pow_dvd_iff_toZModPow (k := 1) (x := x) (y := 0)).mp (by simpa only [pow_one, sub_zero] using h2)
                  simpa only [map_zero] using this
                exact (by decide : (0 : ZMod (2 ^ 1)) ≠ 1) (hd.symm.trans hx)
              funext i; fin_cases i
              change collatzParityWord 1 x 0 = w 0
              rw [h0]
              exact (collatzParityWord_zero_true x).mpr hodd
          · unfold haarClopen; norm_num
    | k' + 2 =>
        cases h0 : w 0
        · -- `w 0 = false`: `w = Fin.cons false u`, `x = 2 * y` with `y` in `IH u`!
          set u : Fin (k' + 1) → Bool := Fin.tail w
          have hw_eq : w = Fin.cons false u := by rw [← h0]; exact (Fin.cons_self_tail w).symm
          have hu_adm : IsNoAdjOnes u := isNoAdjOnes_tail hw
          have hdepth : collatzWordDepth w = collatzWordDepth u + 1 := by
            rw [hw_eq]; exact collatzWordDepth_cons_false u
          obtain ⟨r, hr_set, _⟩ := ih (k' + 1) (by omega) u hu_adm
          suffices h : ∃ r' : ZMod (2 ^ (collatzWordDepth u + 1)),
              {x : ℤ_[2] | collatzParityWord (k' + 2) x = w} = cylinderSet (collatzWordDepth u + 1) {r'} ∧
              (haarClopen (collatzWordDepth u + 1) {r'} : ℝ) = (1 / 2 : ℝ) ^ (collatzWordDepth u + 1) by
            unfold collatzCylinderHaar; rw [hdepth]; exact h
          let m := collatzWordDepth u
          let r' : ZMod (2 ^ (m + 1)) := ((2 * r.val : ℕ) : ZMod (2 ^ (m + 1)))
          refine ⟨r', ?_, ?_⟩
          · ext x
            simp only [Set.mem_ofPred_eq, cylinderSet, Finset.mem_singleton]
            have hr_pad : ∀ y : ℤ_[2], collatzParityWord (k' + 1) y = u ↔ (2 : ℤ_[2]) ^ m ∣ (y - (r.val : ℤ_[2])) := by
              intro y
              have hmem : y ∈ {z : ℤ_[2] | collatzParityWord (k' + 1) z = u} ↔ y ∈ cylinderSet m {r} := by
                rw [hr_set]
              simp only [Set.mem_ofPred_eq, cylinderSet, Finset.mem_singleton] at hmem
              rw [hmem, two_pow_dvd_iff_toZModPow, map_natCast, ZMod.natCast_zmod_val]
            constructor
            · intro hx
              have h2x : (2 : ℤ_[2]) ∣ x := (collatzParityWord_zero_false x).mp (by rw [← h0]; exact congrFun hx 0)
              have htail : collatzParityWord (k' + 1) (divTwo2 x) = u := by
                funext i
                have hi := congrFun hx i.succ
                simp only [collatzParityWord, Fin.val_succ, Function.iterate_succ_apply,
                  collatzStep2_even h2x] at hi ⊢
                exact hi
              have hdvd := (hr_pad (divTwo2 x)).mp htail
              have hdvd2 : (2 : ℤ_[2]) ^ (m + 1) ∣ (x - ((2 * r.val : ℕ) : ℤ_[2])) := by
                rcases hdvd with ⟨q, hq⟩
                refine ⟨q, ?_⟩
                have h2mul := two_mul_divTwo2 h2x
                push_cast
                calc x - 2 * (r.val : ℤ_[2]) = 2 * (divTwo2 x - (r.val : ℤ_[2])) := by rw [mul_sub, h2mul]
                  _ = 2 * ((2 : ℤ_[2]) ^ m * q) := by rw [hq]
                  _ = (2 : ℤ_[2]) ^ (m + 1) * q := by rw [pow_succ']; ring
              have hto := (two_pow_dvd_iff_toZModPow (k := m + 1)).mp hdvd2
              simpa only [map_natCast, r'] using hto
            · intro hx
              have hdvd2 : (2 : ℤ_[2]) ^ (m + 1) ∣ (x - ((2 * r.val : ℕ) : ℤ_[2])) :=
                (two_pow_dvd_iff_toZModPow (k := m + 1)).mpr (by simpa only [map_natCast, r'] using hx)
              rcases hdvd2 with ⟨q, hq⟩
              have h2x : (2 : ℤ_[2]) ∣ x := by
                refine ⟨(r.val : ℤ_[2]) + (2 : ℤ_[2]) ^ m * q, ?_⟩
                have h1 : x = ((2 * r.val : ℕ) : ℤ_[2]) + (2 : ℤ_[2]) ^ (m + 1) * q := eq_add_of_sub_eq' hq
                rw [h1, Nat.cast_mul, Nat.cast_ofNat, pow_succ']; ring
              have hdiv_sub : divTwo2 x - (r.val : ℤ_[2]) = (2 : ℤ_[2]) ^ m * q := by
                apply mul_left_cancel₀ two_ne_zero_padic
                rw [mul_sub, two_mul_divTwo2 h2x]
                have hq' : x - 2 * (r.val : ℤ_[2]) = 2 * ((2 : ℤ_[2]) ^ m * q) := by
                  simpa only [Nat.cast_mul, Nat.cast_ofNat, pow_succ', mul_assoc] using hq
                exact hq'
              have htail : collatzParityWord (k' + 1) (divTwo2 x) = u :=
                (hr_pad (divTwo2 x)).mpr ⟨q, hdiv_sub⟩
              funext i
              refine Fin.cases ?_ (fun j => ?_) i
              · rw [h0]; exact (collatzParityWord_zero_false x).mpr h2x
              · have hj := congrFun htail j
                simp only [collatzParityWord, Fin.val_succ, Function.iterate_succ_apply,
                  collatzStep2_even h2x] at hj ⊢
                exact hj
          · unfold haarClopen; rw [Finset.card_singleton]; push_cast; rw [one_div_pow]
        · -- `w 0 = true`: since `w` is `11`-free, `w 1 = false` and `w = Fin.cons true (Fin.cons false u)`!
          have h1 : w 1 = false := hw 0 (Nat.succ_lt_succ (Nat.zero_lt_succ k')) h0
          set u : Fin k' → Bool := Fin.tail (Fin.tail w)
          have hw_eq : w = Fin.cons true (Fin.cons false u) := by
            have htail : Fin.tail w = Fin.cons false u := by
              have : (Fin.tail w) 0 = false := h1
              rw [← this]; exact (Fin.cons_self_tail (Fin.tail w)).symm
            rw [← h0, ← htail]; exact (Fin.cons_self_tail w).symm
          have hu_adm : IsNoAdjOnes u := isNoAdjOnes_tail (isNoAdjOnes_tail hw)
          have hdepth : collatzWordDepth w = collatzWordDepth u + 1 := by
            rw [hw_eq]; exact collatzWordDepth_cons_true_false u
          obtain ⟨r, hr_set, _⟩ := ih k' (by omega) u hu_adm
          suffices h : ∃ r' : ZMod (2 ^ (collatzWordDepth u + 1)),
              {x : ℤ_[2] | collatzParityWord (k' + 2) x = w} = cylinderSet (collatzWordDepth u + 1) {r'} ∧
              (haarClopen (collatzWordDepth u + 1) {r'} : ℝ) = (1 / 2 : ℝ) ^ (collatzWordDepth u + 1) by
            unfold collatzCylinderHaar; rw [hdepth]; exact h
          let m := collatzWordDepth u
          -- Unique odd residue `r' mod 2^(m+1)` satisfying `3 * r' + 1 = 2 * r` in `ZMod (2^(m+1))`!
          obtain ⟨u3, hu3⟩ : IsUnit (3 : ZMod (2 ^ (m + 1))) :=
            (ZMod.isUnit_iff_coprime 3 (2 ^ (m + 1))).mpr (Nat.Coprime.pow_right (m + 1) (by decide))
          let r' : ZMod (2 ^ (m + 1)) := u3.inv * (((2 * r.val : ℕ) : ZMod (2 ^ (m + 1))) - 1)
          have h3r' : (3 : ZMod (2 ^ (m + 1))) * r' + 1 = ((2 * r.val : ℕ) : ZMod (2 ^ (m + 1))) := by
            dsimp only [r']
            have hmul : (3 : ZMod (2 ^ (m + 1))) * u3.inv = 1 := by
              rw [← hu3]; exact u3.val_inv
            rw [← mul_assoc, hmul, one_mul, sub_add_cancel]
          refine ⟨r', ?_, ?_⟩
          · ext x
            simp only [Set.mem_ofPred_eq, cylinderSet, Finset.mem_singleton]
            have hr_pad : ∀ y : ℤ_[2], collatzParityWord k' y = u ↔ (2 : ℤ_[2]) ^ m ∣ (y - (r.val : ℤ_[2])) := by
              intro y
              have hmem : y ∈ {z : ℤ_[2] | collatzParityWord k' z = u} ↔ y ∈ cylinderSet m {r} := by
                rw [hr_set]
              simp only [Set.mem_ofPred_eq, cylinderSet, Finset.mem_singleton] at hmem
              rw [hmem, two_pow_dvd_iff_toZModPow, map_natCast, ZMod.natCast_zmod_val]
            constructor
            · intro hx
              have hodd : ¬ (2 : ℤ_[2]) ∣ x := (collatzParityWord_zero_true x).mp (by rw [← h0]; exact congrFun hx 0)
              have htail : collatzParityWord k' (compStep2 x) = u := by
                funext i
                have hi := congrFun hx i.succ.succ
                simp only [collatzParityWord, Fin.val_succ, Function.iterate_succ_apply,
                  collatzStep2_compStep2_of_odd hodd] at hi ⊢
                exact hi
              have hdvd := (hr_pad (compStep2 x)).mp htail
              have hdvd2 : (2 : ℤ_[2]) ^ (m + 1) ∣ ((3 * x + 1) - ((2 * r.val : ℕ) : ℤ_[2])) := by
                rcases hdvd with ⟨q, hq⟩
                refine ⟨q, ?_⟩
                have h2mul := two_mul_compStep2_odd hodd
                push_cast
                calc 3 * x + 1 - 2 * (r.val : ℤ_[2]) = 2 * (compStep2 x - (r.val : ℤ_[2])) := by rw [mul_sub, h2mul]
                  _ = 2 * ((2 : ℤ_[2]) ^ m * q) := by rw [hq]
                  _ = (2 : ℤ_[2]) ^ (m + 1) * q := by rw [pow_succ']; ring
              have hto := (two_pow_dvd_iff_toZModPow (k := m + 1)).mp hdvd2
              simp only [map_add, map_mul, map_ofNat, map_one, map_natCast] at hto
              have hmul_eq : (3 : ZMod (2 ^ (m + 1))) * PadicInt.toZModPow (m + 1) x =
                  (3 : ZMod (2 ^ (m + 1))) * r' := by
                have h1' : (3 : ZMod (2 ^ (m + 1))) * PadicInt.toZModPow (m + 1) x + 1 =
                    (3 : ZMod (2 ^ (m + 1))) * r' + 1 := by
                  rw [h3r']; simpa only [Nat.cast_mul, Nat.cast_ofNat] using hto
                exact add_right_cancel h1'
              have hcancel : u3.inv * ((3 : ZMod (2 ^ (m + 1))) * PadicInt.toZModPow (m + 1) x) =
                  u3.inv * ((3 : ZMod (2 ^ (m + 1))) * r') :=
                congrArg (fun z => u3.inv * z) hmul_eq
              have hinv3 : u3.inv * (3 : ZMod (2 ^ (m + 1))) = 1 := by
                rw [← hu3]; exact u3.inv_val
              rw [← mul_assoc, ← mul_assoc, hinv3, one_mul, one_mul] at hcancel
              exact hcancel
            · intro hx
              have hx' : PadicInt.toZModPow (m + 1) x = r' := hx
              have hto : PadicInt.toZModPow (m + 1) (3 * x + 1) = PadicInt.toZModPow (m + 1) ((2 * r.val : ℕ) : ℤ_[2]) := by
                simp only [map_add, map_mul, map_ofNat, map_one, map_natCast, hx']
                simpa only [Nat.cast_mul, Nat.cast_ofNat] using h3r'
              have hdvd2 : (2 : ℤ_[2]) ^ (m + 1) ∣ ((3 * x + 1) - ((2 * r.val : ℕ) : ℤ_[2])) :=
                (two_pow_dvd_iff_toZModPow (k := m + 1)).mpr hto
              rcases hdvd2 with ⟨q, hq⟩
              have hodd : ¬ (2 : ℤ_[2]) ∣ x := by
                intro h2x
                have h2_3x1 : (2 : ℤ_[2]) ∣ (3 * x + 1) := by
                  have h1' : 3 * x + 1 = ((2 * r.val : ℕ) : ℤ_[2]) + (2 : ℤ_[2]) ^ (m + 1) * q := eq_add_of_sub_eq' hq
                  rw [h1', Nat.cast_mul, Nat.cast_ofNat, pow_succ']
                  exact dvd_add (dvd_mul_right 2 _) (dvd_mul_of_dvd_left (dvd_mul_right 2 _) _)
                have h2_1 : (2 : ℤ_[2]) ∣ ((1 : ℕ) : ℤ_[2]) := by
                  have : ((1 : ℕ) : ℤ_[2]) = (3 * x + 1) - 3 * x := by push_cast; ring
                  rw [this]; exact dvd_sub h2_3x1 (dvd_mul_of_dvd_right h2x 3)
                have h1not : ¬ (2 : ℤ_[2]) ∣ ((1 : ℕ) : ℤ_[2]) := by rw [two_dvd_natCast_iff]; omega
                exact h1not h2_1
              have hcomp_sub : compStep2 x - (r.val : ℤ_[2]) = (2 : ℤ_[2]) ^ m * q := by
                apply mul_left_cancel₀ two_ne_zero_padic
                rw [mul_sub, two_mul_compStep2_odd hodd]
                simpa only [Nat.cast_mul, Nat.cast_ofNat, pow_succ', mul_assoc] using hq
              have htail : collatzParityWord k' (compStep2 x) = u :=
                (hr_pad (compStep2 x)).mpr ⟨q, hcomp_sub⟩
              funext i
              refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun l => ?_) j) i
              · rw [h0]; exact (collatzParityWord_zero_true x).mpr hodd
              · change collatzParityWord (k' + 2) x 1 = w 1
                simp only [collatzParityWord, Fin.val_one, Function.iterate_one, h1,
                  decide_eq_false_iff_not, not_not]
                exact collatzStep2_even_of_odd hodd
              · have hl := congrFun htail l
                simp only [collatzParityWord, Fin.val_succ, Function.iterate_succ_apply,
                  collatzStep2_compStep2_of_odd hodd] at hl ⊢
                exact hl
          · unfold haarClopen; rw [Finset.card_singleton]; push_cast; rw [one_div_pow]

/-- Every `11`-free word `w` of length `k` is dynamically realized by some `x : ℤ_[2]` under `collatzStep2`. -/
theorem exists_collatzParityWord_of_isNoAdjOnes {k : ℕ} {w : Fin k → Bool} (hw : IsNoAdjOnes w) :
    ∃ x : ℤ_[2], collatzParityWord k x = w := by
  obtain ⟨r, hr, _⟩ := collatzCylinder_eq_singleton_cylinderSet k w hw
  refine ⟨(r.val : ℤ_[2]), ?_⟩
  have hmem : (r.val : ℤ_[2]) ∈ cylinderSet (collatzWordDepth w) {r} := by
    simp only [cylinderSet, Set.mem_ofPred_eq, Finset.mem_singleton, map_natCast, ZMod.natCast_zmod_val]
  rw [← hr] at hmem; exact hmem

/-- **`2`-Adic Haar Is NOT `C`-Invariant**: on cylinder `[0] = 2ℤ_[2]`, `haarClopen 1 {0} = 1/2`,
whereas `collatzStep2 ⁻¹' (2ℤ_[2]) = cylinderSet 2 {0, 1, 3}` has `haarClopen 2 {0, 1, 3} = 3/4 ≠ 1/2`! -/
theorem haar_not_collatz_invariant :
    collatzStep2 ⁻¹' cylinderSet 1 {0} = cylinderSet 2 {0, 1, 3} ∧
    haarClopen 1 {0} = (1 / 2 : ℚ) ∧
    haarClopen 2 {0, 1, 3} = (3 / 4 : ℚ) ∧
    haarClopen 2 {0, 1, 3} ≠ haarClopen 1 {0} := by
  have hpre : collatzStep2 ⁻¹' cylinderSet 1 {0} = cylinderSet 2 {0, 1, 3} := by
    ext x
    simp only [Set.mem_preimage, cylinderSet, Set.mem_ofPred_eq, Finset.mem_singleton,
      Finset.mem_insert]
    have hmod2 : ∀ y : ℤ_[2], PadicInt.toZModPow 1 y = 0 ↔ (2 : ℤ_[2]) ∣ y := fun y => by
      have h := two_pow_dvd_iff_toZModPow (k := 1) (x := y) (y := 0)
      simpa only [pow_one, sub_zero, map_zero] using h.symm
    rw [hmod2]
    have h4 : ∀ y : ℤ_[2], PadicInt.toZModPow 2 y = 0 ∨ PadicInt.toZModPow 2 y = 1 ∨ PadicInt.toZModPow 2 y = 3 ↔
        PadicInt.toZModPow 2 y ≠ 2 := fun y => by
      generalize PadicInt.toZModPow 2 y = z
      have hz : z.val < 4 := ZMod.val_lt z
      have hcast : ∀ a : ℕ, a < 4 → (z = (a : ZMod (2 ^ 2)) ↔ z.val = a) := fun a ha => by
        constructor
        · intro h; rw [h, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
        · intro h; rw [← ZMod.natCast_zmod_val z, h]
      have h0 := hcast 0 (by omega)
      have h1 := hcast 1 (by omega)
      have h2 := hcast 2 (by omega)
      have h3 := hcast 3 (by omega)
      simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at h0 h1 h2 h3
      rw [h0, h1, h3, ne_eq, h2]
      omega
    rw [h4]
    by_cases hx2 : (2 : ℤ_[2]) ∣ x
    · rw [collatzStep2_even hx2]
      have hdiv2 : (2 : ℤ_[2]) ∣ divTwo2 x ↔ (2 : ℤ_[2]) ^ 2 ∣ x := by
        constructor
        · rintro ⟨q, hq⟩; refine ⟨q, ?_⟩
          calc x = 2 * divTwo2 x := (two_mul_divTwo2 hx2).symm
            _ = 2 * (2 * q) := by rw [hq]
            _ = (2 : ℤ_[2]) ^ 2 * q := by ring
        · rintro ⟨q, hq⟩; refine ⟨q, ?_⟩
          apply mul_left_cancel₀ two_ne_zero_padic
          rw [two_mul_divTwo2 hx2, hq]; ring
      rw [hdiv2]
      have hne2 : (2 : ℤ_[2]) ^ 2 ∣ x ↔ PadicInt.toZModPow 2 x ≠ 2 := by
        have hzero : (2 : ℤ_[2]) ^ 2 ∣ x ↔ PadicInt.toZModPow 2 x = 0 := by
          have := two_pow_dvd_iff_toZModPow (k := 2) (x := x) (y := 0)
          simpa only [sub_zero, map_zero] using this
        rw [hzero]
        have h0or2 : PadicInt.toZModPow 2 x = 0 ∨ PadicInt.toZModPow 2 x = 2 := by
          rcases hx2 with ⟨q, rfl⟩
          have hmap : PadicInt.toZModPow 2 (2 * q) = 2 * PadicInt.toZModPow 2 q := by
            rw [map_mul, map_ofNat]
          rw [hmap]
          generalize PadicInt.toZModPow 2 q = z
          fin_cases z <;> decide
        rcases h0or2 with h | h <;> rw [h] <;> decide
      exact hne2
    · rw [iff_true_intro (collatzStep2_even_of_odd hx2), true_iff]
      intro h2eq
      have hdvd4 : (2 : ℤ_[2]) ^ 2 ∣ (x - 2) :=
        (two_pow_dvd_iff_toZModPow (k := 2) (x := x) (y := 2)).mpr (by simpa only [map_ofNat] using h2eq)
      rcases hdvd4 with ⟨q, hq⟩
      apply hx2
      refine ⟨1 + 2 * q, ?_⟩
      have hx_eq : x = 2 + (2 : ℤ_[2]) ^ 2 * q := eq_add_of_sub_eq' hq
      rw [hx_eq]; ring
  have h1 : haarClopen 1 {0} = (1 / 2 : ℚ) := by unfold haarClopen; norm_num
  have h2 : haarClopen 2 {0, 1, 3} = (3 / 4 : ℚ) := by
    unfold haarClopen
    have hcard : ({0, 1, 3} : Finset (ZMod (2 ^ 2))).card = 3 := by decide
    rw [hcard]; norm_num
  exact ⟨hpre, h1, h2, by rw [h1, h2]; norm_num⟩

/-- Right-extension formula for `gmMarkovProb`: `μ_p(snoc w b) = μ_p(w) * P_p(last w → b)`. -/
theorem gmMarkovProb_snoc (p : ℝ) {k : ℕ} (w : Fin (k + 1) → Bool) (b : Bool) :
    gmMarkovProb p (Fin.snoc (α := fun _ => Bool) w b) = gmMarkovProb p w * gmTransProb p (w (Fin.last k)) b := by
  simp only [gmMarkovProb]
  rw [Fin.prod_univ_castSucc]
  have h0 : Fin.snoc (α := fun _ => Bool) w b 0 = w 0 := by
    rw [show (0 : Fin (k + 2)) = (0 : Fin (k + 1)).castSucc by rfl, Fin.snoc_castSucc]
  have hlast : Fin.snoc (α := fun _ => Bool) w b (Fin.last k).castSucc = w (Fin.last k) := Fin.snoc_castSucc _ _ _
  have hprod : ∏ i : Fin k, gmTransProb p (Fin.snoc (α := fun _ => Bool) w b i.castSucc.castSucc)
      (Fin.snoc (α := fun _ => Bool) w b i.castSucc.succ) =
      ∏ i : Fin k, gmTransProb p (w i.castSucc) (w i.succ) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    have h1 : i.castSucc.succ = i.succ.castSucc := rfl
    rw [h1, Fin.snoc_castSucc, Fin.snoc_castSucc]
  rw [h0, hprod, hlast, show (Fin.last k).succ = Fin.last (k + 1) from rfl, Fin.snoc_last]
  ring

/-- Left-extension formula for `gmMarkovProb`: `μ_p(cons b w) * π_p(w 0) = π_p(b) * P_p(b → w 0) * μ_p(w)`. -/
private theorem gmMarkovProb_cons_mul (p : ℝ) {k : ℕ} (b : Bool) (w : Fin (k + 1) → Bool) :
    gmMarkovProb p (Fin.cons (α := fun _ => Bool) b w) * gmInitProb p (w 0) =
      gmInitProb p b * gmTransProb p b (w 0) * gmMarkovProb p w := by
  simp only [gmMarkovProb]
  rw [Fin.prod_univ_succ]
  have hprod : ∏ x : Fin k, gmTransProb p (Fin.cons (α := fun _ => Bool) b w x.succ.castSucc)
      (Fin.cons (α := fun _ => Bool) b w x.succ.succ) =
      ∏ x : Fin k, gmTransProb p (w x.castSucc) (w x.succ) := by
    refine Finset.prod_congr rfl fun x _ => ?_
    have h1 : x.succ.castSucc = x.castSucc.succ := rfl
    rw [h1, Fin.cons_succ, Fin.cons_succ]
  rw [hprod]
  have h00 : Fin.cons (α := fun _ => Bool) b w (0 : Fin (k + 1)).castSucc = b := by
    rw [Fin.castSucc_zero, Fin.cons_zero]
  have h01 : Fin.cons (α := fun _ => Bool) b w (0 : Fin (k + 1)).succ = w 0 :=
    Fin.cons_succ (α := fun _ => Bool) b w 0
  rw [Fin.cons_zero, h00, h01]; ring

/-- **Exact `C`-Invariance of Every Golden-Mean Stationary Markov Measure `μ_p` (`p ∈ (0, 1)`)**:
for every `k ≥ 1` and every `w : Fin k → Bool`, the sum of `μ_p` over `C`-preimage cylinders
`[0 :: w]` and `[1 :: w]` equals `μ_p([w])` identically! -/
theorem gmMarkov_collatz_invariant {p : ℝ} (hp0 : 0 < p) {k : ℕ} (w : Fin (k + 1) → Bool) :
    gmMarkovProb p (Fin.cons (α := fun _ => Bool) false w) +
      gmMarkovProb p (Fin.cons (α := fun _ => Bool) true w) = gmMarkovProb p w := by
  have hden : 0 < 1 + p := by linarith only [hp0]
  have hinit_pos : 0 < gmInitProb p (w 0) := by
    unfold gmInitProb; cases w 0 <;> simp <;> positivity
  have h1 := gmMarkovProb_cons_mul p false w
  have h2 := gmMarkovProb_cons_mul p true w
  have hstat : gmInitProb p false * gmTransProb p false (w 0) +
      gmInitProb p true * gmTransProb p true (w 0) = gmInitProb p (w 0) := by
    unfold gmInitProb gmTransProb
    cases w 0
    · simp; field_simp [hden.ne']; ring
    · simp; field_simp [hden.ne']
  have hsum : (gmMarkovProb p (Fin.cons (α := fun _ => Bool) false w) +
      gmMarkovProb p (Fin.cons (α := fun _ => Bool) true w)) * gmInitProb p (w 0) =
      gmMarkovProb p w * gmInitProb p (w 0) := by
    calc (gmMarkovProb p (Fin.cons (α := fun _ => Bool) false w) +
          gmMarkovProb p (Fin.cons (α := fun _ => Bool) true w)) * gmInitProb p (w 0)
        = gmMarkovProb p (Fin.cons (α := fun _ => Bool) false w) * gmInitProb p (w 0) +
          gmMarkovProb p (Fin.cons (α := fun _ => Bool) true w) * gmInitProb p (w 0) := by ring
      _ = (gmInitProb p false * gmTransProb p false (w 0) +
          gmInitProb p true * gmTransProb p true (w 0)) * gmMarkovProb p w := by rw [h1, h2]; ring
      _ = gmMarkovProb p w * gmInitProb p (w 0) := by rw [hstat]; ring
  exact mul_right_cancel₀ hinit_pos.ne' hsum

/-- **Exact `C`-Invariance of `μ_C`**: for every `k ≥ 1` and `w : Fin k → Bool`,
`muC (0 :: w) + muC (1 :: w) = muC w` (with `muC (1 :: w) = 0` automatically when `w 0 = true`). -/
theorem muC_collatz_invariant {k : ℕ} (w : Fin (k + 1) → Bool) :
    muC (Fin.cons (α := fun _ => Bool) false w) + muC (Fin.cons (α := fun _ => Bool) true w) = muC w :=
  gmMarkov_collatz_invariant (by norm_num) w

/-- **Exact `C`-Invariance of Parry MME `μ_Parry`** on every cylinder. -/
theorem muParry_collatz_invariant {k : ℕ} (w : Fin (k + 1) → Bool) :
    muParry (Fin.cons (α := fun _ => Bool) false w) + muParry (Fin.cons (α := fun _ => Bool) true w) = muParry w :=
  gmMarkov_collatz_invariant (by have := Real.goldenRatio_pos; positivity) w

/-- Exact set-theoretic preimage of any `11`-free cylinder `[w]_C` under `collatzStep2` on `ℤ_[2]`. -/
theorem collatzStep2_preimage_cylinder {k : ℕ} (w : Fin (k + 1) → Bool) :
    collatzStep2 ⁻¹' {x : ℤ_[2] | collatzParityWord (k + 1) x = w} =
      {x : ℤ_[2] | collatzParityWord (k + 2) x = Fin.cons (α := fun _ => Bool) false w} ∪
      {x : ℤ_[2] | collatzParityWord (k + 2) x = Fin.cons (α := fun _ => Bool) true w} := by
  ext x
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_union]
  constructor
  · intro hx
    by_cases h2 : (2 : ℤ_[2]) ∣ x
    · left; funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [collatzParityWord, Fin.cons_zero, decide_eq_false_iff_not, not_not]
        exact h2
      · have hj := congrFun hx j
        simp only [collatzParityWord, Fin.cons_succ] at hj ⊢
        exact hj
    · right; funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [collatzParityWord, Fin.cons_zero, decide_eq_true_eq]
        exact h2
      · have hj := congrFun hx j
        simp only [collatzParityWord, Fin.cons_succ] at hj ⊢
        exact hj
  · rintro (h | h) <;> funext j <;>
    · have hj := congrFun h j.succ
      simp only [collatzParityWord, Fin.cons_succ] at hj ⊢
      exact hj

/-- **Exact Piecewise-Constant Radon–Nikodym Density of `μ_C` wrt `2`-Adic Haar**:
for EVERY `k ≥ 1` and EVERY `11`-free word `w : Fin k → Bool`,
`muC w = ((4 / 3) if w 0 = false else (2 / 3)) * collatzCylinderHaar w`! -/
theorem muC_eq_rn_mul_haar {k : ℕ} (w : Fin (k + 1) → Bool) (hw : IsNoAdjOnes w) :
    muC w = (if w 0 = false then (4 / 3 : ℝ) else (2 / 3 : ℝ)) * collatzCylinderHaar w := by
  induction k with
  | zero =>
      unfold muC gmMarkovProb gmInitProb collatzCylinderHaar
      have hdepth : collatzWordDepth w = 1 := by
        simp only [collatzWordDepth]
        cases h0 : w 0
        · have hz : (Finset.univ.filter fun i : Fin 1 => w i = false).card = 1 := by
            rw [show (Finset.univ.filter fun i : Fin 1 => w i = false) = Finset.univ by
              ext i; fin_cases i; simp [h0]]; simp
          rw [hz, show Fin.last 0 = (0 : Fin 1) from rfl, h0]; simp
        · have hz : (Finset.univ.filter fun i : Fin 1 => w i = false).card = 0 := by
            rw [show (Finset.univ.filter fun i : Fin 1 => w i = false) = ∅ by
              ext i; fin_cases i; simp [h0]]; simp
          rw [hz, show Fin.last 0 = (0 : Fin 1) from rfl, h0]; simp
      rw [hdepth]
      simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
      cases w 0 <;> norm_num
  | succ m ih =>
      have hw_eq : w = Fin.snoc (α := fun _ => Bool) (Fin.init w) (w (Fin.last (m + 1))) := (Fin.snoc_init_self w).symm
      set u := Fin.init w
      set b := w (Fin.last (m + 1))
      have hu : IsNoAdjOnes u := isNoAdjOnes_init hw
      have h0_eq : w 0 = u 0 := by
        rw [hw_eq, show (0 : Fin (m + 2)) = (0 : Fin (m + 1)).castSucc by rfl, Fin.snoc_castSucc]
      have hrec : muC w = muC u * gmTransProb (1 / 2 : ℝ) (u (Fin.last m)) b := by
        rw [hw_eq]; exact gmMarkovProb_snoc (1 / 2 : ℝ) u b
      have hdep : collatzWordDepth w = collatzWordDepth u + if u (Fin.last m) = false then 1 else 0 := by
        rw [hw_eq]; exact collatzWordDepth_snoc u b
      have hno11 : ¬ (u (Fin.last m) = true ∧ b = true) := by
        rintro ⟨hu1, hb1⟩
        have hsnoc : IsNoAdjOnes (Fin.snoc (α := fun _ => Bool) u true) := by rw [← hb1, ← hw_eq]; exact hw
        have h0' := (isNoAdjOnes_snoc_true_iff.mp hsnoc).2
        rw [hu1] at h0'; cases h0'
      rw [hrec, ih u hu, h0_eq]
      unfold collatzCylinderHaar
      rw [hdep]
      cases hu_last : u (Fin.last m) <;> cases hb : b
      · simp only [gmTransProb, ↓reduceIte, pow_add, pow_one]; ring
      · simp only [gmTransProb, ↓reduceIte, pow_add, pow_one]; ring
      · simp only [gmTransProb, Bool.true_eq_false, ↓reduceIte, add_zero, mul_one]
      · exact False.elim (hno11 ⟨hu_last, hb⟩)

end GoldenMeanSubshiftAndMuC

/-! ## §2. Metric Entropies (`log 2`, `(2/3) log 2`, `log φ`), Variational Principle, & `2.064×` Parry Drift -/

section MetricEntropiesAndParryMME

/-- Natural-log binary Shannon entropy `H_e(p) = -p log p - (1 - p) log (1 - p)`. -/
noncomputable def binEnt (p : ℝ) : ℝ :=
  -(p * Real.log p) - (1 - p) * Real.log (1 - p)

/-- Finite-partition natural-log Shannon entropy `H(S, μ) = ∑_{w ∈ S} -(μ w * log (μ w))`. -/
noncomputable def shannonEntropy {α : Type*} (S : Finset α) (μ : α → ℝ) : ℝ :=
  ∑ w ∈ S, -(μ w * Real.log (μ w))

/-- **Compressed Collatz (`T^k`) Exact Finite-Partition Haar Entropy**:
every length-`k` parity word has Haar weight `2^(-k)` (via `compParityVec_bijective`), giving
`H_k(μ_Haar) = k * log 2` and `h_Haar(T) = h_top(T) = Real.log 2`! -/
theorem compressed_shannonEntropy_eq (k : ℕ) :
    shannonEntropy (Finset.univ : Finset (Fin k → Bool)) (fun _ => (1 / 2 : ℝ) ^ k) =
      (k : ℝ) * Real.log 2 := by
  unfold shannonEntropy
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
  rw [Real.log_pow, one_div, Real.log_inv, inv_pow]
  have h2k : ((2 : ℝ) ^ k) ≠ 0 := by positivity
  push_cast
  field_simp [h2k]

theorem compressed_metricEntropy_tendsto :
    Filter.Tendsto (fun k : ℕ =>
      shannonEntropy (Finset.univ : Finset (Fin k → Bool)) (fun _ => (1 / 2 : ℝ) ^ k) / (k : ℝ))
      Filter.atTop (nhds (Real.log 2)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [compressed_shannonEntropy_eq k, mul_div_cancel_left₀ _ hk0]

theorem compressed_topEntropy_tendsto :
    Filter.Tendsto (fun k : ℕ =>
      Real.log ((Finset.univ : Finset (Fin k → Bool)).card : ℝ) / (k : ℝ))
      Filter.atTop (nhds (Real.log 2)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat,
    Real.log_pow, mul_div_cancel_left₀ _ hk0]

/-- Exact marginal totals of `gmMarkovProb p` on `noAdjOnesFinset (k + 1)` (end-`0` = `1/(1+p)`, end-`1` = `p/(1+p)`, total = `1`). -/
theorem gmMarkov_marginals {p : ℝ} (hp0 : 0 < p) (k : ℕ) :
    (∑ w ∈ (noAdjOnesFinset (k + 1)).filter (fun w => w (Fin.last k) = false), gmMarkovProb p w) = 1 / (1 + p) ∧
    (∑ w ∈ (noAdjOnesFinset (k + 1)).filter (fun w => w (Fin.last k) = true), gmMarkovProb p w) = p / (1 + p) ∧
    (∑ w ∈ noAdjOnesFinset (k + 1), gmMarkovProb p w) = 1 := by
  have hden : 0 < 1 + p := by linarith only [hp0]
  have hpart : ∀ n : ℕ,
      (∑ w ∈ (noAdjOnesFinset (n + 1)).filter (fun w => w (Fin.last n) = false), gmMarkovProb p w) +
      (∑ w ∈ (noAdjOnesFinset (n + 1)).filter (fun w => w (Fin.last n) = true), gmMarkovProb p w) =
      ∑ w ∈ noAdjOnesFinset (n + 1), gmMarkovProb p w := fun n => by
    have hdisj : Disjoint
        ((noAdjOnesFinset (n + 1)).filter (fun w => w (Fin.last n) = false))
        ((noAdjOnesFinset (n + 1)).filter (fun w => w (Fin.last n) = true)) :=
      Finset.disjoint_left.mpr fun w h1 h2 => by
        simp only [Finset.mem_filter] at h1 h2; rw [h1.2] at h2; cases h2.2
    have hunion : ((noAdjOnesFinset (n + 1)).filter (fun w => w (Fin.last n) = false)) ∪
        ((noAdjOnesFinset (n + 1)).filter (fun w => w (Fin.last n) = true)) = noAdjOnesFinset (n + 1) := by
      ext w; simp only [Finset.mem_union, Finset.mem_filter]
      cases h : w (Fin.last n) <;> simp
    rw [← Finset.sum_union hdisj, hunion]
  induction k with
  | zero =>
      have h0 : (noAdjOnesFinset 1).filter (fun w => w (Fin.last 0) = false) = {fun _ => false} := by
        ext w; simp only [noAdjOnesFinset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨_, h⟩; funext i; fin_cases i; exact h
        · rintro rfl; exact ⟨fun i hi => by omega, rfl⟩
      have h1 : (noAdjOnesFinset 1).filter (fun w => w (Fin.last 0) = true) = {fun _ => true} := by
        ext w; simp only [noAdjOnesFinset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨_, h⟩; funext i; fin_cases i; exact h
        · rintro rfl; exact ⟨fun i hi => by omega, rfl⟩
      have hs0 : (∑ w ∈ (noAdjOnesFinset 1).filter (fun w => w (Fin.last 0) = false), gmMarkovProb p w) = 1 / (1 + p) := by
        rw [h0, Finset.sum_singleton]; unfold gmMarkovProb gmInitProb; simp
      have hs1 : (∑ w ∈ (noAdjOnesFinset 1).filter (fun w => w (Fin.last 0) = true), gmMarkovProb p w) = p / (1 + p) := by
        rw [h1, Finset.sum_singleton]; unfold gmMarkovProb gmInitProb; simp
      refine ⟨hs0, hs1, ?_⟩
      rw [← hpart 0, hs0, hs1]; field_simp [hden.ne']
  | succ m ih =>
      have hf0 : (noAdjOnesFinset (m + 2)).filter (fun w => w (Fin.last (m + 1)) = false) =
          (noAdjOnesFinset (m + 1)).image (fun w => Fin.snoc (α := fun _ => Bool) w false) := by
        ext v; rw [noAdjOnesFinset_split_last m]; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_image]
        constructor
        · rintro ⟨⟨w, hw, rfl⟩ | ⟨w, _, rfl⟩, hl⟩
          · exact ⟨w, hw, rfl⟩
          · simp only [Fin.snoc_last] at hl; cases hl
        · rintro ⟨w, hw, rfl⟩; exact ⟨Or.inl ⟨w, hw, rfl⟩, by simp only [Fin.snoc_last]⟩
      have hf1 : (noAdjOnesFinset (m + 2)).filter (fun w => w (Fin.last (m + 1)) = true) =
          ((noAdjOnesFinset (m + 1)).filter (fun w => w (Fin.last m) = false)).image
            (fun w => Fin.snoc (α := fun _ => Bool) w true) := by
        ext v; rw [noAdjOnesFinset_split_last m]; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_image]
        constructor
        · rintro ⟨⟨w, _, rfl⟩ | ⟨w, hw, rfl⟩, hl⟩
          · simp only [Fin.snoc_last] at hl; cases hl
          · exact ⟨w, hw, rfl⟩
        · rintro ⟨w, hw, rfl⟩; exact ⟨Or.inr ⟨w, hw, rfl⟩, by simp only [Fin.snoc_last]⟩
      have hs1 : (∑ w ∈ (noAdjOnesFinset (m + 2)).filter (fun w => w (Fin.last (m + 1)) = true), gmMarkovProb p w) =
          p / (1 + p) := by
        rw [hf1, Finset.sum_image (fun a _ b _ h => snoc_injective_st (m + 1) true h)]
        have hcongr : ∑ x ∈ (noAdjOnesFinset (m + 1)).filter (fun w => w (Fin.last m) = false),
            gmMarkovProb p (Fin.snoc (α := fun _ => Bool) x true) =
            ∑ x ∈ (noAdjOnesFinset (m + 1)).filter (fun w => w (Fin.last m) = false),
            gmMarkovProb p x * p := by
          refine Finset.sum_congr rfl fun x hx => ?_
          rw [gmMarkovProb_snoc, (Finset.mem_filter.mp hx).2]; rfl
        rw [hcongr, ← Finset.sum_mul, ih.1]; ring
      have hs0 : (∑ w ∈ (noAdjOnesFinset (m + 2)).filter (fun w => w (Fin.last (m + 1)) = false), gmMarkovProb p w) =
          1 / (1 + p) := by
        rw [hf0, Finset.sum_image (fun a _ b _ h => snoc_injective_st (m + 1) false h)]
        have hdisj : Disjoint
            ((noAdjOnesFinset (m + 1)).filter (fun w => w (Fin.last m) = false))
            ((noAdjOnesFinset (m + 1)).filter (fun w => w (Fin.last m) = true)) :=
          Finset.disjoint_left.mpr fun w h1 h2 => by
            simp only [Finset.mem_filter] at h1 h2; rw [h1.2] at h2; cases h2.2
        have hunion : ((noAdjOnesFinset (m + 1)).filter (fun w => w (Fin.last m) = false)) ∪
            ((noAdjOnesFinset (m + 1)).filter (fun w => w (Fin.last m) = true)) = noAdjOnesFinset (m + 1) := by
          ext w; simp only [Finset.mem_union, Finset.mem_filter]; cases w (Fin.last m) <;> simp
        rw [← hunion, Finset.sum_union hdisj]
        have ha : ∑ x ∈ (noAdjOnesFinset (m + 1)).filter (fun w => w (Fin.last m) = false),
            gmMarkovProb p (Fin.snoc (α := fun _ => Bool) x false) = (1 - p) * (1 / (1 + p)) := by
          have hcongr : ∑ x ∈ (noAdjOnesFinset (m + 1)).filter (fun w => w (Fin.last m) = false),
              gmMarkovProb p (Fin.snoc (α := fun _ => Bool) x false) =
              ∑ x ∈ (noAdjOnesFinset (m + 1)).filter (fun w => w (Fin.last m) = false),
              gmMarkovProb p x * (1 - p) :=
            Finset.sum_congr rfl fun x hx => by rw [gmMarkovProb_snoc, (Finset.mem_filter.mp hx).2]; rfl
          rw [hcongr, ← Finset.sum_mul, ih.1]; ring
        have hb : ∑ x ∈ (noAdjOnesFinset (m + 1)).filter (fun w => w (Fin.last m) = true),
            gmMarkovProb p (Fin.snoc (α := fun _ => Bool) x false) = p / (1 + p) := by
          have hcongr : ∑ x ∈ (noAdjOnesFinset (m + 1)).filter (fun w => w (Fin.last m) = true),
              gmMarkovProb p (Fin.snoc (α := fun _ => Bool) x false) =
              ∑ x ∈ (noAdjOnesFinset (m + 1)).filter (fun w => w (Fin.last m) = true),
              gmMarkovProb p x :=
            Finset.sum_congr rfl fun x hx => by
              rw [gmMarkovProb_snoc, (Finset.mem_filter.mp hx).2]; simp [gmTransProb]
          rw [hcongr, ih.2.1]
        rw [ha, hb]; field_simp [hden.ne']; ring
      refine ⟨hs0, hs1, ?_⟩
      rw [← hpart (m + 1), hs0, hs1]; field_simp [hden.ne']

private theorem gmMarkovProb_pos_of_isNoAdjOnes {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∀ {k : ℕ} (w : Fin (k + 1) → Bool), IsNoAdjOnes w → 0 < gmMarkovProb p w := by
  intro k
  induction k with
  | zero =>
      intro w _
      unfold gmMarkovProb gmInitProb
      have hden : 0 < 1 + p := by linarith only [hp0]
      cases w 0 <;> simp <;> positivity
  | succ m ih =>
      intro w hw
      have hw_eq : w = Fin.snoc (Fin.init w) (w (Fin.last (m + 1))) := (Fin.snoc_init_self w).symm
      rw [hw_eq, gmMarkovProb_snoc]
      have hu_pos : 0 < gmMarkovProb p (Fin.init w) := ih (Fin.init w) (isNoAdjOnes_init hw)
      have htr_pos : 0 < gmTransProb p (Fin.init w (Fin.last m)) (w (Fin.last (m + 1))) := by
        cases h1 : Fin.init w (Fin.last m) <;> cases h2 : w (Fin.last (m + 1))
        · simp only [gmTransProb]; linarith only [hp1]
        · simp only [gmTransProb]; exact hp0
        · simp only [gmTransProb]; norm_num
        · exfalso
          have hsnoc : IsNoAdjOnes (Fin.snoc (Fin.init w) true) := by rw [← h2, ← hw_eq]; exact hw
          have h0 := (isNoAdjOnes_snoc_true_iff.mp hsnoc).2
          rw [h1] at h0; cases h0
      exact mul_pos hu_pos htr_pos

/-- **Exact Closed-Form `k`-Block Shannon Entropy for ALL Golden-Mean Markov Measures `μ_p` (`p ∈ (0, 1)`)**:
`H_{k+1}(μ_p) = k * (binEnt p / (1 + p)) + binEnt (p / (1 + p))`! -/
theorem gmMarkov_shannonEntropy_eq {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (k : ℕ) :
    shannonEntropy (noAdjOnesFinset (k + 1)) (gmMarkovProb p) =
      (k : ℝ) * (binEnt p / (1 + p)) + binEnt (p / (1 + p)) := by
  have hden : 0 < 1 + p := by linarith only [hp0]
  have h1p : 0 < 1 - p := by linarith only [hp1]
  induction k with
  | zero =>
      unfold shannonEntropy
      have hset : noAdjOnesFinset 1 = {fun _ => false, fun _ => true} := by
        ext w; simp only [noAdjOnesFinset, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro _; cases h : w 0
          · left; funext i; fin_cases i; exact h
          · right; funext i; fin_cases i; exact h
        · intro _ i hi; omega
      have hne : (fun _ : Fin 1 => false) ≠ (fun _ : Fin 1 => true) := by
        intro h; have := congrFun h 0; cases this
      rw [hset, Finset.sum_pair hne]
      unfold gmMarkovProb gmInitProb binEnt
      simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one, ↓reduceIte, Bool.true_eq_false]
      have hsub : 1 - p / (1 + p) = 1 / (1 + p) := by field_simp [hden.ne']; ring
      rw [hsub, Nat.cast_zero, zero_mul, zero_add]; ring
  | succ m ih =>
      unfold shannonEntropy
      rw [noAdjOnesFinset_split_last m, Finset.sum_union (noAdjOnesFinset_split_disjoint m),
        Finset.sum_image (fun a _ b _ h => snoc_injective_st (m + 1) false h),
        Finset.sum_image (fun a _ b _ h => snoc_injective_st (m + 1) true h)]
      -- Split the first sum into `w` ending in `0` vs `w` ending in `1`:
      have hdisj : Disjoint
          ((noAdjOnesFinset (m + 1)).filter (fun w => w (Fin.last m) = false))
          ((noAdjOnesFinset (m + 1)).filter (fun w => w (Fin.last m) = true)) :=
        Finset.disjoint_left.mpr fun w h1 h2 => by
          simp only [Finset.mem_filter] at h1 h2; rw [h1.2] at h2; cases h2.2
      have hunion : ((noAdjOnesFinset (m + 1)).filter (fun w => w (Fin.last m) = false)) ∪
          ((noAdjOnesFinset (m + 1)).filter (fun w => w (Fin.last m) = true)) = noAdjOnesFinset (m + 1) := by
        ext w; simp only [Finset.mem_union, Finset.mem_filter]; cases w (Fin.last m) <;> simp
      set S0 := (noAdjOnesFinset (m + 1)).filter (fun w => w (Fin.last m) = false)
      set S1 := (noAdjOnesFinset (m + 1)).filter (fun w => w (Fin.last m) = true)
      have hsplit1 : (∑ w ∈ noAdjOnesFinset (m + 1), -(gmMarkovProb p (Fin.snoc w false) * Real.log (gmMarkovProb p (Fin.snoc w false)))) =
          (∑ w ∈ S0, -(gmMarkovProb p (Fin.snoc w false) * Real.log (gmMarkovProb p (Fin.snoc w false)))) +
          (∑ w ∈ S1, -(gmMarkovProb p (Fin.snoc w false) * Real.log (gmMarkovProb p (Fin.snoc w false)))) := by
        rw [← hunion, Finset.sum_union hdisj]
      rw [hsplit1]
      -- On `S1`: `P(1 → 0) = 1`, so `snoc w false` has the EXACT same probability as `w`!
      have hS1 : (∑ w ∈ S1, -(gmMarkovProb p (Fin.snoc w false) * Real.log (gmMarkovProb p (Fin.snoc w false)))) =
          ∑ w ∈ S1, -(gmMarkovProb p w * Real.log (gmMarkovProb p w)) := by
        refine Finset.sum_congr rfl fun w hw => ?_
        rw [gmMarkovProb_snoc, (Finset.mem_filter.mp hw).2]; simp [gmTransProb]
      -- On `S0`: combining `snoc w false` (prob `(1-p) μ(w)`) and `snoc w true` (prob `p μ(w)`) adds `μ(w) * binEnt p`!
      have hS0 : (∑ w ∈ S0, -(gmMarkovProb p (Fin.snoc w false) * Real.log (gmMarkovProb p (Fin.snoc w false)))) +
          (∑ w ∈ S0, -(gmMarkovProb p (Fin.snoc w true) * Real.log (gmMarkovProb p (Fin.snoc w true)))) =
          (∑ w ∈ S0, -(gmMarkovProb p w * Real.log (gmMarkovProb p w))) +
          (∑ w ∈ S0, gmMarkovProb p w * binEnt p) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun w hw => ?_
        have hw_adm : IsNoAdjOnes w := (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).2
        have hw_pos : 0 < gmMarkovProb p w := gmMarkovProb_pos_of_isNoAdjOnes hp0 hp1 w hw_adm
        have hlast0 : w (Fin.last m) = false := (Finset.mem_filter.mp hw).2
        rw [gmMarkovProb_snoc, gmMarkovProb_snoc, hlast0]
        simp only [gmTransProb]
        rw [Real.log_mul hw_pos.ne' h1p.ne', Real.log_mul hw_pos.ne' hp0.ne']
        unfold binEnt; ring
      have hS0_ent : ∑ w ∈ S0, gmMarkovProb p w * binEnt p = binEnt p / (1 + p) := by
        rw [← Finset.sum_mul, (gmMarkov_marginals hp0 m).1]; ring
      have hprev : (∑ w ∈ S0, -(gmMarkovProb p w * Real.log (gmMarkovProb p w))) +
          (∑ w ∈ S1, -(gmMarkovProb p w * Real.log (gmMarkovProb p w))) =
          shannonEntropy (noAdjOnesFinset (m + 1)) (gmMarkovProb p) := by
        unfold shannonEntropy; rw [← Finset.sum_union hdisj, hunion]
      rw [hS1]
      have hrearr : (∑ w ∈ S0, -(gmMarkovProb p (Fin.snoc w false) * Real.log (gmMarkovProb p (Fin.snoc w false)))) +
            (∑ w ∈ S1, -(gmMarkovProb p w * Real.log (gmMarkovProb p w))) +
            (∑ w ∈ S0, -(gmMarkovProb p (Fin.snoc w true) * Real.log (gmMarkovProb p (Fin.snoc w true)))) =
          ((∑ w ∈ S0, -(gmMarkovProb p (Fin.snoc w false) * Real.log (gmMarkovProb p (Fin.snoc w false)))) +
            (∑ w ∈ S0, -(gmMarkovProb p (Fin.snoc w true) * Real.log (gmMarkovProb p (Fin.snoc w true))))) +
            (∑ w ∈ S1, -(gmMarkovProb p w * Real.log (gmMarkovProb p w))) := by ring
      rw [hrearr, hS0, add_right_comm, hprev, hS0_ent, ih, Nat.cast_add, Nat.cast_one]; ring

/-- Exact metric entropy rate `H_k(μ_p) / k → binEnt p / (1 + p)` for every Golden-Mean Markov measure `μ_p`. -/
theorem gmMarkov_metricEntropy_tendsto {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    Filter.Tendsto (fun k : ℕ => shannonEntropy (noAdjOnesFinset k) (gmMarkovProb p) / (k : ℝ))
      Filter.atTop (nhds (binEnt p / (1 + p))) := by
  have hlim : Filter.Tendsto
      (fun k : ℕ => binEnt p / (1 + p) + (binEnt (p / (1 + p)) - binEnt p / (1 + p)) / (k : ℝ))
      Filter.atTop (nhds (binEnt p / (1 + p))) := by
    simpa only [add_zero] using
      (tendsto_const_nhds (x := binEnt p / (1 + p))).add
        (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [gmMarkov_shannonEntropy_eq hp0 hp1 m]
  push_cast
  field_simp [hm_pos.ne']; ring

/-- **Standard Collatz `C` Metric Entropy under `μ_C`**:
`H_k(μ_C) = (2/3)(k - 1) log 2 + binEnt (1/3)` and `h_{μ_C}(C) = (2/3) * Real.log 2`! -/
theorem muC_shannonEntropy_eq (k : ℕ) :
    shannonEntropy (noAdjOnesFinset (k + 1)) muC =
      (2 / 3 : ℝ) * (k : ℝ) * Real.log 2 + binEnt (1 / 3 : ℝ) := by
  have h := gmMarkov_shannonEntropy_eq (p := 1 / 2) (by norm_num) (by norm_num) k
  have hbin : binEnt (1 / 2 : ℝ) = Real.log 2 := by
    unfold binEnt
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, one_div, Real.log_inv]; ring
  have h13 : (1 / 2 : ℝ) / (1 + 1 / 2) = 1 / 3 := by norm_num
  unfold muC; rw [h, hbin, h13]; ring

theorem muC_metricEntropy_tendsto :
    Filter.Tendsto (fun k : ℕ => shannonEntropy (noAdjOnesFinset k) muC / (k : ℝ))
      Filter.atTop (nhds ((2 / 3 : ℝ) * Real.log 2)) := by
  have h := gmMarkov_metricEntropy_tendsto (p := 1 / 2) (by norm_num) (by norm_num)
  have hbin : binEnt (1 / 2 : ℝ) / (1 + 1 / 2) = (2 / 3 : ℝ) * Real.log 2 := by
    unfold binEnt
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, one_div, Real.log_inv]; ring
  rw [hbin] at h; exact h

/-- Exact algebraic Golden-Mean identity `binEnt (1 / φ^2) / (1 + 1 / φ^2) = Real.log φ`. -/
theorem binEnt_parry_div_eq_log_goldenRatio :
    binEnt (1 / Real.goldenRatio ^ 2) / (1 + 1 / Real.goldenRatio ^ 2) = Real.log Real.goldenRatio := by
  have hφ_pos : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsub : 1 - 1 / Real.goldenRatio ^ 2 = 1 / Real.goldenRatio := by
    field_simp [hφ_pos.ne']; nlinarith only [hsq5]
  have hden : 0 < 1 + 1 / Real.goldenRatio ^ 2 := by positivity
  have hcoeff : (2 * (1 / Real.goldenRatio ^ 2) + 1 / Real.goldenRatio) / (1 + 1 / Real.goldenRatio ^ 2) = 1 := by
    field_simp [hφ_pos.ne', hden.ne']
    nlinarith only [hsq5]
  unfold binEnt
  rw [hsub, one_div, one_div, Real.log_inv, Real.log_inv, Real.log_pow]
  push_cast
  calc (-((Real.goldenRatio ^ 2)⁻¹ * -(2 * Real.log Real.goldenRatio)) -
        Real.goldenRatio⁻¹ * -Real.log Real.goldenRatio) / (1 + (Real.goldenRatio ^ 2)⁻¹)
      = ((2 * (1 / Real.goldenRatio ^ 2) + 1 / Real.goldenRatio) / (1 + 1 / Real.goldenRatio ^ 2)) *
          Real.log Real.goldenRatio := by ring
    _ = 1 * Real.log Real.goldenRatio := by rw [hcoeff]
    _ = Real.log Real.goldenRatio := one_mul _

/-- **Standard Collatz `C` Metric Entropy under Parry MME `μ_Parry`**:
`H_{k+1}(μ_Parry) = k * log φ + binEnt (1 / (φ^2 + 1))` and `h_{μ_Parry}(C) = Real.log φ = h_top(C)`! -/
theorem muParry_shannonEntropy_eq (k : ℕ) :
    shannonEntropy (noAdjOnesFinset (k + 1)) muParry =
      (k : ℝ) * Real.log Real.goldenRatio + binEnt (1 / (Real.goldenRatio ^ 2 + 1)) := by
  have hφ_pos : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have hφ_gt1 : 1 < Real.goldenRatio := Real.one_lt_goldenRatio
  have hp0 : 0 < 1 / Real.goldenRatio ^ 2 := by positivity
  have hp1 : 1 / Real.goldenRatio ^ 2 < 1 := by
    rw [div_lt_one (pow_pos hφ_pos 2)]; nlinarith only [hφ_gt1]
  have h := gmMarkov_shannonEntropy_eq hp0 hp1 k
  have hpi : (1 / Real.goldenRatio ^ 2) / (1 + 1 / Real.goldenRatio ^ 2) = 1 / (Real.goldenRatio ^ 2 + 1) := by
    field_simp [hφ_pos.ne', (show (0 : ℝ) < Real.goldenRatio ^ 2 + 1 by positivity).ne']
  unfold muParry
  rw [h, binEnt_parry_div_eq_log_goldenRatio, hpi]

theorem muParry_metricEntropy_tendsto :
    Filter.Tendsto (fun k : ℕ => shannonEntropy (noAdjOnesFinset k) muParry / (k : ℝ))
      Filter.atTop (nhds (Real.log Real.goldenRatio)) := by
  have hφ_pos : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have hφ_gt1 : 1 < Real.goldenRatio := Real.one_lt_goldenRatio
  have hp0 : 0 < 1 / Real.goldenRatio ^ 2 := by positivity
  have hp1 : 1 / Real.goldenRatio ^ 2 < 1 := by
    rw [div_lt_one (pow_pos hφ_pos 2)]; nlinarith only [hφ_gt1]
  have h := gmMarkov_metricEntropy_tendsto hp0 hp1
  rw [binEnt_parry_div_eq_log_goldenRatio] at h
  exact h

/-- **Pure-Algebraic Golden-Mean Variational Principle (`goldenMean_variational_principle`)**:
for EVERY `p ∈ (0, 1)`, `binEnt p / (1 + p) ≤ Real.log Real.goldenRatio`, with equality
**if and only if `p = 1 / Real.goldenRatio ^ 2`** (uniquely characterizing Parry MME `μ_Parry`)! -/
theorem goldenMean_variational_principle {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    binEnt p / (1 + p) ≤ Real.log Real.goldenRatio ∧
    (binEnt p / (1 + p) = Real.log Real.goldenRatio ↔ p = 1 / Real.goldenRatio ^ 2) := by
  have hφ_pos : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h1p : 0 < 1 - p := by linarith only [hp1]
  have hden : 0 < 1 + p := by linarith only [hp0]
  have hsum_inv : 1 / Real.goldenRatio ^ 2 + 1 / Real.goldenRatio = 1 := by
    field_simp [hφ_pos.ne']; nlinarith only [hsq5]
  set x : ℝ := 1 / (p * Real.goldenRatio ^ 2)
  set y : ℝ := 1 / ((1 - p) * Real.goldenRatio)
  have hx_pos : 0 < x := by positivity
  have hy_pos : 0 < y := by positivity
  have hkey : binEnt p - (1 + p) * Real.log Real.goldenRatio = p * Real.log x + (1 - p) * Real.log y := by
    unfold binEnt; dsimp only [x, y]
    rw [one_div, one_div, Real.log_inv, Real.log_inv,
      Real.log_mul hp0.ne' (pow_pos hφ_pos 2).ne', Real.log_pow,
      Real.log_mul h1p.ne' hφ_pos.ne']
    push_cast; ring
  have hgx : Real.log x ≤ x - 1 := Real.log_le_sub_one_of_pos hx_pos
  have hgy : Real.log y ≤ y - 1 := Real.log_le_sub_one_of_pos hy_pos
  have hpx : p * (x - 1) = 1 / Real.goldenRatio ^ 2 - p := by
    dsimp only [x]; field_simp [hp0.ne', hφ_pos.ne']
  have hqy : (1 - p) * (y - 1) = 1 / Real.goldenRatio - (1 - p) := by
    dsimp only [y]; field_simp [h1p.ne', hφ_pos.ne']
  have hle_diff : binEnt p - (1 + p) * Real.log Real.goldenRatio ≤ 0 := by
    rw [hkey]
    have h1 := mul_le_mul_of_nonneg_left hgx hp0.le
    have h2 := mul_le_mul_of_nonneg_left hgy h1p.le
    linarith only [h1, h2, hpx, hqy, hsum_inv]
  constructor
  · rw [div_le_iff₀ hden]; linarith only [hle_diff]
  · constructor
    · intro heq
      have hzero : binEnt p - (1 + p) * Real.log Real.goldenRatio = 0 := by
        have := (div_eq_iff hden.ne').mp heq; linarith only [this]
      rw [hkey] at hzero
      have h1 := mul_le_mul_of_nonneg_left hgx hp0.le
      have h2 := mul_le_mul_of_nonneg_left hgy h1p.le
      have hlogx_eq : Real.log x = x - 1 := by
        have hpx_eq : p * Real.log x = p * (x - 1) := by linarith only [hzero, h1, h2, hpx, hqy, hsum_inv]
        exact mul_left_cancel₀ hp0.ne' hpx_eq
      have hx1 : x = 1 := by
        by_contra hne
        have hlt := Real.log_lt_sub_one_of_pos hx_pos hne
        linarith only [hlt, hlogx_eq]
      dsimp only [x] at hx1
      have hmul := (div_eq_iff (mul_pos hp0 (pow_pos hφ_pos 2)).ne').mp hx1
      rw [eq_div_iff (pow_pos hφ_pos 2).ne']; linarith only [hmul]
    · rintro rfl; exact binEnt_parry_div_eq_log_goldenRatio

/-- Tight certified brackets for `√5` and `φ = (1 + √5) / 2`. -/
private theorem goldenRatio_bounds_em :
    (161803395 / 100000000 : ℝ) < Real.goldenRatio ∧ Real.goldenRatio < (161803400 / 100000000 : ℝ) := by
  have hrt5_lo : (22360679 / 10000000 : ℝ) < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hrt5_hi : Real.sqrt 5 < (22360680 / 10000000 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  unfold Real.goldenRatio
  constructor <;> linarith only [hrt5_lo, hrt5_hi]

/-- Tight certified brackets for `Real.log Real.goldenRatio`: `0.48121 < log φ < 0.48122`. -/
theorem log_goldenRatio_bounds :
    (48121 / 100000 : ℝ) < Real.log Real.goldenRatio ∧ Real.log Real.goldenRatio < (48122 / 100000 : ℝ) := by
  have hφ_b := goldenRatio_bounds_em
  have hlo_exp : Real.exp (48121 / 100000 : ℝ) < Real.goldenRatio := by
    have hbd := Real.exp_bound' (x := 48121 / 100000) (by norm_num) (by norm_num) (n := 8) (by decide)
    have hnum : (∑ m ∈ Finset.range 8, (48121 / 100000 : ℝ) ^ m / (m.factorial : ℝ)) +
        (48121 / 100000 : ℝ) ^ 8 * ((8 : ℕ) + 1) / ((Nat.factorial 8 : ℝ) * (8 : ℕ)) <
        161803395 / 100000000 := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    linarith only [hbd, hnum, hφ_b.1]
  have hhi_exp : Real.goldenRatio < Real.exp (48122 / 100000 : ℝ) := by
    have hsum := Real.sum_le_exp_of_nonneg (x := 48122 / 100000) (by norm_num) 8
    have hnum : (161803400 / 100000000 : ℝ) <
        ∑ m ∈ Finset.range 8, (48122 / 100000 : ℝ) ^ m / (m.factorial : ℝ) := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    linarith only [hsum, hnum, hφ_b.2]
  constructor
  · have h := Real.log_lt_log (Real.exp_pos _) hlo_exp; rwa [Real.log_exp] at h
  · have h := Real.log_lt_log Real.goldenRatio_pos hhi_exp; rwa [Real.log_exp] at h

/-- Tight certified brackets for `Real.log (4 / 3)`: `287680 / 1000000 < log(4/3) < 287684 / 1000000`. -/
theorem log_four_thirds_bounds :
    (287680 / 1000000 : ℝ) < Real.log (4 / 3 : ℝ) ∧ Real.log (4 / 3 : ℝ) < (287684 / 1000000 : ℝ) := by
  have hlo : Real.exp (287680 / 1000000 : ℝ) < (4 / 3 : ℝ) := by
    have hbd := Real.exp_bound' (x := 287680 / 1000000) (by norm_num) (by norm_num) (n := 7) (by decide)
    have hnum : (∑ m ∈ Finset.range 7, (287680 / 1000000 : ℝ) ^ m / (m.factorial : ℝ)) +
        (287680 / 1000000 : ℝ) ^ 7 * ((7 : ℕ) + 1) / ((Nat.factorial 7 : ℝ) * (7 : ℕ)) < 4 / 3 := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    linarith only [hbd, hnum]
  have hhi : (4 / 3 : ℝ) < Real.exp (287684 / 1000000 : ℝ) := by
    have hsum := Real.sum_le_exp_of_nonneg (x := 287684 / 1000000) (by norm_num) 7
    have hnum : (4 / 3 : ℝ) < ∑ m ∈ Finset.range 7, (287684 / 1000000 : ℝ) ^ m / (m.factorial : ℝ) := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    linarith only [hsum, hnum]
  constructor
  · have h := Real.log_lt_log (Real.exp_pos _) hlo; rwa [Real.log_exp] at h
  · have h := Real.log_lt_log (by norm_num) hhi; rwa [Real.log_exp] at h

/-- **Strict Certified Entropy Separation `h_{μ_C}(C) < h_top(C)`**:
`46209/100000 < (2/3) * Real.log 2 < 46210/100000 < 48121/100000 < Real.log Real.goldenRatio < 48122/100000`! -/
theorem muC_entropy_lt_topEntropy_certified :
    (46209 / 100000 : ℝ) < (2 / 3 : ℝ) * Real.log 2 ∧
    (2 / 3 : ℝ) * Real.log 2 < (46210 / 100000 : ℝ) ∧
    (48121 / 100000 : ℝ) < Real.log Real.goldenRatio ∧
    Real.log Real.goldenRatio < (48122 / 100000 : ℝ) ∧
    (2 / 3 : ℝ) * Real.log 2 < Real.log Real.goldenRatio := by
  have h2lo := Real.log_two_gt_d9
  have h2hi := Real.log_two_lt_d9
  have hφ := log_goldenRatio_bounds
  exact ⟨by linarith only [h2lo], by linarith only [h2hi], hφ.1, hφ.2, by linarith only [h2hi, hφ.1]⟩

/-- **Parry MME Faster-Drift Theorem (`parry_faster_drift_theorem`)**:
under the Golden-Mean Parry MME `μ_Parry`, the exact asymptotic logarithmic Lyapunov drift of
standard Collatz `C` is
`λ_{μ_Parry}(C) = π_Parry(1) * log 3 - π_Parry(0) * log 2 < (1/3) * log(3/4) = λ_{μ_C}(C) < 0`,
drifting downward MORE THAN `2.06×` FASTER (`|λ_{μ_Parry}(C)| / |λ_{μ_C}(C)| > 206 / 100`)! -/
theorem parry_faster_drift_theorem :
    let pi0 : ℝ := Real.goldenRatio ^ 2 / (Real.goldenRatio ^ 2 + 1)
    let pi1 : ℝ := 1 / (Real.goldenRatio ^ 2 + 1)
    let lamParry : ℝ := pi1 * Real.log 3 - pi0 * Real.log 2
    let lamMuC : ℝ := (1 / 3 : ℝ) * Real.log (3 / 4 : ℝ)
    lamParry < lamMuC ∧ lamMuC < 0 ∧
    (206 / 100 : ℝ) < |lamParry| / |lamMuC| := by
  intro pi0 pi1 lamParry lamMuC
  have hφ_b := goldenRatio_bounds_em
  have hφ_pos : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have h2lo := Real.log_two_gt_d9
  have h2hi := Real.log_two_lt_d9
  have h43 := log_four_thirds_bounds
  have hlog34 : Real.log (3 / 4 : ℝ) = -Real.log (4 / 3 : ℝ) := by
    rw [show (3 / 4 : ℝ) = (4 / 3 : ℝ)⁻¹ by norm_num, Real.log_inv]
  have hlog3_eq : Real.log 3 = 2 * Real.log 2 - Real.log (4 / 3 : ℝ) := by
    have h43' : Real.log (4 / 3 : ℝ) = 2 * Real.log 2 - Real.log 3 := by
      rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
      push_cast; ring
    linarith only [h43']
  have hlog3_lo : (1098610 / 1000000 : ℝ) < Real.log 3 := by linarith only [hlog3_eq, h2lo, h43.2]
  have hlog3_hi : Real.log 3 < (1098615 / 1000000 : ℝ) := by linarith only [hlog3_eq, h2hi, h43.1]
  have hφ2_lo : (2618033 / 1000000 : ℝ) < Real.goldenRatio ^ 2 := by
    have h := Real.goldenRatio_sq; linarith only [h, hφ_b.1]
  have hφ2_hi : Real.goldenRatio ^ 2 < (2618035 / 1000000 : ℝ) := by
    have h := Real.goldenRatio_sq; linarith only [h, hφ_b.2]
  have hden_pos : 0 < Real.goldenRatio ^ 2 + 1 := by positivity
  have hpi1_hi : pi1 < 2764 / 10000 := by
    dsimp only [pi1]; rw [div_lt_iff₀ hden_pos]; linarith only [hφ2_lo]
  have hpi0_lo : 7236 / 10000 < pi0 := by
    have hsum : pi0 + pi1 = 1 := by dsimp only [pi0, pi1]; field_simp [hden_pos.ne']
    linarith only [hsum, hpi1_hi]
  have hlamMuC_neg : lamMuC < 0 := by
    dsimp only [lamMuC]; rw [hlog34]; linarith only [h43.1]
  have hlamMuC_lo : -(959 / 10000 : ℝ) < lamMuC := by
    dsimp only [lamMuC]; rw [hlog34]; linarith only [h43.2]
  have hlamParry_hi : lamParry < -(1978 / 10000 : ℝ) := by
    dsimp only [lamParry]
    have ht1 : pi1 * Real.log 3 < (2764 / 10000 : ℝ) * (1098615 / 1000000 : ℝ) :=
      mul_lt_mul'' hpi1_hi hlog3_hi (by dsimp only [pi1]; positivity) (by linarith only [hlog3_lo])
    have ht2 : (7236 / 10000 : ℝ) * (693147 / 1000000 : ℝ) < pi0 * Real.log 2 :=
      mul_lt_mul'' hpi0_lo (by linarith only [h2lo]) (by norm_num) (by norm_num)
    linarith only [ht1, ht2]
  have hlamParry_neg : lamParry < 0 := by linarith only [hlamParry_hi]
  refine ⟨by linarith only [hlamParry_hi, hlamMuC_lo], hlamMuC_neg, ?_⟩
  rw [abs_of_neg hlamParry_neg, abs_of_neg hlamMuC_neg, lt_div_iff₀ (by linarith only [hlamMuC_neg])]
  linarith only [hlamParry_hi, hlamMuC_lo]

end MetricEntropiesAndParryMME

/-! ## §3. Finite-Truncation Syracuse Kac & Abramov Formulas + Universal `p`-Adic Matthews–Watts Entropy -/

section SyracuseKacAbramovAndPadicMWEntropy

/-- Exact `M`-truncated `Geom(1/2)` return-time distribution on `Finset.Icc 1 M` (`M ≥ 1`):
`p_a = 2^(-a)` for `1 ≤ a < M` and `p_M = 2^(-(M - 1))`. -/
noncomputable def syrGeomProb (M a : ℕ) : ℝ :=
  if a = 0 then 0
  else if a < M then (1 / 2 : ℝ) ^ a
  else if a = M then (1 / 2 : ℝ) ^ (M - 1)
  else 0

/-- Finite-truncation Syracuse Kac return-time expectation `E[τ_M] = ∑_{a=1}^M a * syrGeomProb M a`. -/
noncomputable def syrKacReturnTime (M : ℕ) : ℝ :=
  ∑ a ∈ Finset.Icc 1 M, (a : ℝ) * syrGeomProb M a

/-- Finite-truncation Syracuse Abramov entropy `H(Geom_M) = shannonEntropy (Icc 1 M) (syrGeomProb M)`. -/
noncomputable def syrAbramovEntropy (M : ℕ) : ℝ :=
  shannonEntropy (Finset.Icc 1 M) (syrGeomProb M)

/-- Odd residues mod `2^m`. -/
def oddResiduesFinset (m : ℕ) : Finset ℕ :=
  (Finset.range (2 ^ m)).filter (fun r => r % 2 = 1)

private theorem oddResiduesFinset_card (m : ℕ) (hm : 1 ≤ m) :
    (oddResiduesFinset m).card = 2 ^ (m - 1) := by
  unfold oddResiduesFinset
  have hbij : (Finset.range (2 ^ (m - 1))).image (fun j => 2 * j + 1) =
      (Finset.range (2 ^ m)).filter (fun r => r % 2 = 1) := by
    ext r
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_filter]
    have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
    constructor
    · rintro ⟨j, hj, rfl⟩; omega
    · rintro ⟨hr, hodd⟩; exact ⟨r / 2, by omega, by omega⟩
  rw [← hbij, Finset.card_image_of_injective _ (fun a b h => by omega), Finset.card_range]

/-- **Exact Bridge to `Collatz.Basic.syracuseVal` on Odd Residues**:
for every `a ≥ 1`, among the `2 ^ a` odd residues `r < 2 ^ (a + 1)`, there is a UNIQUE residue
with `syracuseVal r = a`, so its exact frequency equals `(1 / 2 : ℝ) ^ a`! -/
theorem odd_syracuseVal_eq_prob {a : ℕ} (ha : 1 ≤ a) :
    (((oddResiduesFinset (a + 1)).filter (fun r => syracuseVal r = a)).card : ℝ) /
      ((oddResiduesFinset (a + 1)).card : ℝ) = (1 / 2 : ℝ) ^ a := by
  have hval_iff : ∀ r ∈ oddResiduesFinset (a + 1),
      syracuseVal r = a ↔ (3 * r + 1) % 2 ^ (a + 1) = 2 ^ a := by
    intro r hr
    have hodd : r % 2 = 1 := (Finset.mem_filter.mp hr).2
    have hfac := syracuseVal_mul_syracuseStep r
    have hs_odd : syracuseStep r % 2 = 1 := syracuseStep_mod_two r
    constructor
    · intro heq
      rw [heq] at hfac
      rcases Nat.odd_iff.mpr hs_odd with ⟨q, hq⟩
      have h3r : 3 * r + 1 = 2 ^ a + 2 ^ (a + 1) * q := by
        rw [← hfac, hq, pow_succ']; ring
      rw [h3r, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))]
    · intro hmod
      have hdvd_a : 2 ^ a ∣ 3 * r + 1 := by
        have hdiv := Nat.div_add_mod (3 * r + 1) (2 ^ (a + 1))
        rw [hmod, pow_succ] at hdiv
        refine ⟨2 * ((3 * r + 1) / (2 ^ a * 2)) + 1, ?_⟩; linarith only [hdiv]
      have hndvd : ¬ (2 ^ (a + 1) ∣ 3 * r + 1) := by
        intro hd
        have hz : (3 * r + 1) % 2 ^ (a + 1) = 0 := Nat.mod_eq_zero_of_dvd hd
        rw [hmod] at hz
        have hpos : 0 < 2 ^ a := by positivity
        omega
      have hge : a ≤ syracuseVal r := by
        by_contra hlt; push Not at hlt
        have hpow_dvd : 2 ^ (syracuseVal r + 1) ∣ 3 * r + 1 :=
          dvd_trans (Nat.pow_dvd_pow 2 hlt) hdvd_a
        rw [← hfac, pow_succ] at hpow_dvd
        have h2s : 2 ∣ syracuseStep r := (Nat.mul_dvd_mul_iff_left (by positivity : 0 < 2 ^ syracuseVal r)).mp hpow_dvd
        omega
      have hle : syracuseVal r ≤ a := by
        by_contra hgt; push Not at hgt
        apply hndvd
        rw [← hfac]
        exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 hgt) _
      omega
  -- Unique solution `r0 < 2 ^ (a + 1)` to `3 * r0 + 1 ≡ 2 ^ a (mod 2 ^ (a + 1))`:
  obtain ⟨u3, hu3⟩ : IsUnit (3 : ZMod (2 ^ (a + 1))) :=
    (ZMod.isUnit_iff_coprime 3 (2 ^ (a + 1))).mpr (Nat.Coprime.pow_right (a + 1) (by decide))
  let z0 : ZMod (2 ^ (a + 1)) := u3.inv * (((2 ^ a : ℕ) : ZMod (2 ^ (a + 1))) - 1)
  have h3z0 : (3 : ZMod (2 ^ (a + 1))) * z0 + 1 = ((2 ^ a : ℕ) : ZMod (2 ^ (a + 1))) := by
    dsimp only [z0]
    have hmul : (3 : ZMod (2 ^ (a + 1))) * u3.inv = 1 := by
      rw [← hu3]; exact u3.val_inv
    rw [← mul_assoc, hmul, one_mul, sub_add_cancel]
  have : NeZero (2 ^ (a + 1)) := ⟨(Nat.two_pow_pos _).ne'⟩
  have hfilt : (oddResiduesFinset (a + 1)).filter (fun r => syracuseVal r = a) = {z0.val} := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hr, hva⟩
      have hmod := (hval_iff r hr).mp hva
      have hz_eq : ((3 * r + 1 : ℕ) : ZMod (2 ^ (a + 1))) = ((2 ^ a : ℕ) : ZMod (2 ^ (a + 1))) := by
        rw [ZMod.natCast_eq_natCast_iff', hmod, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))]
      have h3r : (3 : ZMod (2 ^ (a + 1))) * (r : ZMod (2 ^ (a + 1))) = (3 : ZMod (2 ^ (a + 1))) * z0 := by
        apply add_right_cancel (b := (1 : ZMod (2 ^ (a + 1))))
        rw [h3z0]; simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using hz_eq
      have hrcast : (r : ZMod (2 ^ (a + 1))) = z0 := by
        have hinv := congrArg (fun x => u3.inv * x) h3r
        have hmul : u3.inv * (3 : ZMod (2 ^ (a + 1))) = 1 := by
          rw [← hu3]; exact u3.inv_val
        rw [← mul_assoc, ← mul_assoc, hmul, one_mul, one_mul] at hinv; exact hinv
      have hrlt : r < 2 ^ (a + 1) := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
      have hval := congrArg ZMod.val hrcast
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hrlt] at hval; exact hval
    · rintro rfl
      have hzlt : z0.val < 2 ^ (a + 1) := ZMod.val_lt z0
      have hzmod : (3 * z0.val + 1) % 2 ^ (a + 1) = 2 ^ a := by
        have hcast : ((3 * z0.val + 1 : ℕ) : ZMod (2 ^ (a + 1))) = ((2 ^ a : ℕ) : ZMod (2 ^ (a + 1))) := by
          simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, ZMod.natCast_zmod_val, h3z0]
        have hm := (ZMod.natCast_eq_natCast_iff' _ _ (2 ^ (a + 1))).mp hcast
        rwa [Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))] at hm
      have hzodd : z0.val % 2 = 1 := by
        have h2dvd : 2 ∣ 3 * z0.val + 1 := by
          have hdiv := Nat.div_add_mod (3 * z0.val + 1) (2 ^ (a + 1))
          rw [hzmod] at hdiv
          rw [← hdiv]
          exact dvd_add (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _) (dvd_pow_self 2 (by omega))
        omega
      have hzmem : z0.val ∈ oddResiduesFinset (a + 1) :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hzlt, hzodd⟩
      exact ⟨hzmem, (hval_iff z0.val hzmem).mpr hzmod⟩
  rw [hfilt, Finset.card_singleton, oddResiduesFinset_card (a + 1) (by omega), Nat.add_sub_cancel]
  push_cast; rw [one_div_pow]

/-- Exact probability normalization `∑_{a=1}^M syrGeomProb M a = 1` for every `M ≥ 1`. -/
theorem syrGeomProb_sum_one {M : ℕ} (hM : 1 ≤ M) :
    ∑ a ∈ Finset.Icc 1 M, syrGeomProb M a = 1 := by
  induction M with
  | zero => omega
  | succ m ih =>
      cases m with
      | zero => simp [syrGeomProb]
      | succ n =>
          have hIcc : Finset.Icc 1 (n + 2) = insert (n + 2) (Finset.Icc 1 (n + 1)) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hnotmem : n + 2 ∉ Finset.Icc 1 (n + 1) := by simp
          rw [hIcc, Finset.sum_insert hnotmem]
          have hIcc' : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hnotmem' : n + 1 ∉ Finset.Icc 1 n := by simp
          have hprev := ih (by omega)
          rw [hIcc', Finset.sum_insert hnotmem'] at hprev ⊢
          have hcongr : ∑ a ∈ Finset.Icc 1 n, syrGeomProb (n + 2) a =
              ∑ a ∈ Finset.Icc 1 n, syrGeomProb (n + 1) a := by
            refine Finset.sum_congr rfl fun a ha => ?_
            have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
            have han : a ≤ n := (Finset.mem_Icc.mp ha).2
            unfold syrGeomProb
            have hne0 : a ≠ 0 := by omega
            have hlt1 : a < n + 1 := by omega
            have hlt2 : a < n + 2 := by omega
            simp only [hne0, hlt1, hlt2, ↓reduceIte]
          have ht1 : syrGeomProb (n + 2) (n + 2) = (1 / 2 : ℝ) ^ (n + 1) := by
            unfold syrGeomProb; simp
          have ht2 : syrGeomProb (n + 2) (n + 1) = (1 / 2 : ℝ) ^ (n + 1) := by
            unfold syrGeomProb; simp
          have ht3 : syrGeomProb (n + 1) (n + 1) = (1 / 2 : ℝ) ^ n := by
            unfold syrGeomProb; simp
          rw [hcongr, ht1, ht2]
          rw [ht3] at hprev
          rw [pow_succ] at *
          linarith only [hprev]

/-- **Exact Finite-Truncation Syracuse Kac Return-Time Identity**:
`syrKacReturnTime M = 2 - (1 / 2) ^ (M - 1)` for EVERY `M ≥ 1`! -/
theorem syrKacReturnTime_eq {M : ℕ} (hM : 1 ≤ M) :
    syrKacReturnTime M = 2 - (1 / 2 : ℝ) ^ (M - 1) := by
  induction M with
  | zero => omega
  | succ m ih =>
      cases m with
      | zero => unfold syrKacReturnTime syrGeomProb; norm_num
      | succ n =>
          unfold syrKacReturnTime at ih ⊢
          have hIcc : Finset.Icc 1 (n + 2) = insert (n + 2) (Finset.Icc 1 (n + 1)) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hnotmem : n + 2 ∉ Finset.Icc 1 (n + 1) := by simp
          rw [hIcc, Finset.sum_insert hnotmem]
          have hIcc' : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hnotmem' : n + 1 ∉ Finset.Icc 1 n := by simp
          have hprev := ih (by omega)
          rw [hIcc', Finset.sum_insert hnotmem'] at hprev ⊢
          have hcongr : ∑ a ∈ Finset.Icc 1 n, (a : ℝ) * syrGeomProb (n + 2) a =
              ∑ a ∈ Finset.Icc 1 n, (a : ℝ) * syrGeomProb (n + 1) a := by
            refine Finset.sum_congr rfl fun a ha => ?_
            have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
            have han : a ≤ n := (Finset.mem_Icc.mp ha).2
            unfold syrGeomProb
            have hne0 : a ≠ 0 := by omega
            have hlt1 : a < n + 1 := by omega
            have hlt2 : a < n + 2 := by omega
            simp only [hne0, hlt1, hlt2, ↓reduceIte]
          have ht1 : syrGeomProb (n + 2) (n + 2) = (1 / 2 : ℝ) ^ (n + 1) := by unfold syrGeomProb; simp
          have ht2 : syrGeomProb (n + 2) (n + 1) = (1 / 2 : ℝ) ^ (n + 1) := by unfold syrGeomProb; simp
          have ht3 : syrGeomProb (n + 1) (n + 1) = (1 / 2 : ℝ) ^ n := by unfold syrGeomProb; simp
          rw [hcongr, ht1, ht2]
          rw [ht3] at hprev
          simp only [Nat.add_sub_cancel] at hprev ⊢
          push_cast at hprev ⊢
          rw [pow_succ] at *
          linarith only [hprev]

/-- **Syracuse Kac Return-Time Theorem**: `E[τ_M] → 2 = 1 / μ_Haar(ℤ_2^×)` as `M → ∞`. -/
theorem syrKacReturnTime_tendsto :
    Filter.Tendsto syrKacReturnTime Filter.atTop (nhds 2) := by
  have hpow : Filter.Tendsto (fun M : ℕ => (1 / 2 : ℝ) ^ (M - 1)) Filter.atTop (nhds 0) := by
    have h1 := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    exact h1.comp (Filter.tendsto_sub_atTop_nat 1)
  have hlim : Filter.Tendsto (fun M : ℕ => (2 : ℝ) - (1 / 2 : ℝ) ^ (M - 1)) Filter.atTop (nhds 2) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (2 : ℝ))).sub hpow
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with M hM
  exact (syrKacReturnTime_eq hM).symm

/-- **Exact Finite-Truncation Syracuse Abramov Entropy Identity**:
`syrAbramovEntropy M = (2 - (1 / 2) ^ (M - 2)) * Real.log 2` for EVERY `M ≥ 2`! -/
theorem syrAbramovEntropy_eq {M : ℕ} (hM : 2 ≤ M) :
    syrAbramovEntropy M = (2 - (1 / 2 : ℝ) ^ (M - 2)) * Real.log 2 := by
  induction M with
  | zero => omega
  | succ m ih =>
      cases m with
      | zero => omega
      | succ n =>
          cases n with
          | zero =>
              unfold syrAbramovEntropy shannonEntropy
              have hIcc : Finset.Icc 1 2 = {1, 2} := by
                ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
              rw [hIcc, Finset.sum_pair (by norm_num)]
              have hp1 : syrGeomProb 2 1 = 1 / 2 := by unfold syrGeomProb; norm_num
              have hp2 : syrGeomProb 2 2 = 1 / 2 := by unfold syrGeomProb; norm_num
              rw [hp1, hp2, one_div, Real.log_inv]
              simp only [Nat.sub_self, pow_zero]
              ring
          | succ r =>
              unfold syrAbramovEntropy shannonEntropy at ih ⊢
              have hIcc : Finset.Icc 1 (r + 3) = insert (r + 3) (Finset.Icc 1 (r + 2)) := by
                ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
              have hnotmem : r + 3 ∉ Finset.Icc 1 (r + 2) := by simp
              rw [hIcc, Finset.sum_insert hnotmem]
              have hIcc' : Finset.Icc 1 (r + 2) = insert (r + 2) (Finset.Icc 1 (r + 1)) := by
                ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
              have hnotmem' : r + 2 ∉ Finset.Icc 1 (r + 1) := by simp
              have hprev := ih (by omega)
              rw [hIcc', Finset.sum_insert hnotmem'] at hprev ⊢
              have hcongr : ∑ a ∈ Finset.Icc 1 (r + 1), -(syrGeomProb (r + 3) a * Real.log (syrGeomProb (r + 3) a)) =
                  ∑ a ∈ Finset.Icc 1 (r + 1), -(syrGeomProb (r + 2) a * Real.log (syrGeomProb (r + 2) a)) := by
                refine Finset.sum_congr rfl fun a ha => ?_
                have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
                have har : a ≤ r + 1 := (Finset.mem_Icc.mp ha).2
                unfold syrGeomProb
                have hne0 : a ≠ 0 := by omega
                have hlt1 : a < r + 2 := by omega
                have hlt2 : a < r + 3 := by omega
                simp only [hne0, hlt1, hlt2, ↓reduceIte]
              have ht1 : syrGeomProb (r + 3) (r + 3) = (1 / 2 : ℝ) ^ (r + 2) := by unfold syrGeomProb; simp
              have ht2 : syrGeomProb (r + 3) (r + 2) = (1 / 2 : ℝ) ^ (r + 2) := by unfold syrGeomProb; simp
              have ht3 : syrGeomProb (r + 2) (r + 2) = (1 / 2 : ℝ) ^ (r + 1) := by unfold syrGeomProb; simp
              rw [hcongr, ht1, ht2]
              rw [ht3] at hprev
              have hlog_pow : ∀ k : ℕ, Real.log ((1 / 2 : ℝ) ^ k) = -(k : ℝ) * Real.log 2 := fun k => by
                rw [Real.log_pow, one_div, Real.log_inv]; ring
              rw [hlog_pow (r + 2)]
              rw [hlog_pow (r + 1)] at hprev
              have hsub1 : r + 3 - 2 = r + 1 := by omega
              have hsub2 : r + 2 - 2 = r := by omega
              rw [hsub1]; rw [hsub2] at hprev
              push_cast at hprev ⊢
              have hp2 : (1 / 2 : ℝ) ^ (r + 2) = (1 / 2 : ℝ) ^ (r + 1) / 2 := by rw [pow_succ]; ring
              have hp1 : (1 / 2 : ℝ) ^ (r + 1) = (1 / 2 : ℝ) ^ r / 2 := by rw [pow_succ]; ring
              rw [hp2]
              rw [hp1] at hprev ⊢
              linarith only [hprev]

/-- **Syracuse Abramov Entropy Theorem**:
`syrAbramovEntropy M → 2 * Real.log 2 = Real.log 2 / (1 / 2) = h_Haar(T) / μ_Haar(ℤ_2^×)` as `M → ∞`! -/
theorem syrAbramovEntropy_tendsto :
    Filter.Tendsto syrAbramovEntropy Filter.atTop (nhds (2 * Real.log 2)) := by
  have hpow : Filter.Tendsto (fun M : ℕ => (1 / 2 : ℝ) ^ (M - 2)) Filter.atTop (nhds 0) := by
    have h1 := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    exact h1.comp (Filter.tendsto_sub_atTop_nat 2)
  have hlim : Filter.Tendsto (fun M : ℕ => (2 - (1 / 2 : ℝ) ^ (M - 2)) * Real.log 2)
      Filter.atTop (nhds (2 * Real.log 2)) := by
    simpa only [sub_zero] using ((tendsto_const_nhds (x := (2 : ℝ))).sub hpow).mul_const (Real.log 2)
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with M hM
  exact (syrAbramovEntropy_eq hM).symm

/-- **Unbounded Topological Branch Entropy of Syracuse `S`**:
for every `B : ℝ`, there exists a finite set `S` of odd preimages of `1` under `syracuseStep`
with pairwise distinct `syracuseVal` such that `Real.log (S.card : ℝ) ≥ B`! -/
theorem syracuse_unbounded_branch_entropy (B : ℝ) :
    ∃ S : Finset ℕ,
      (∀ n ∈ S, n % 2 = 1 ∧ syracuseStep n = 1) ∧
      (∀ n₁ ∈ S, ∀ n₂ ∈ S, syracuseVal n₁ = syracuseVal n₂ → n₁ = n₂) ∧
      B ≤ Real.log (S.card : ℝ) := by
  set N : ℕ := ⌈Real.exp B⌉₊ + 1
  have h3dvd : ∀ a : ℕ, 1 ≤ a → 3 ∣ (4 ^ a - 1) := by
    intro a ha
    induction a with
    | zero => omega
    | succ k ih =>
        cases k with
        | zero => norm_num
        | succ r =>
            rcases ih (by omega) with ⟨q, hq⟩
            have hpow_ge : 1 ≤ 4 ^ (r + 1) := Nat.one_le_pow _ _ (by decide)
            refine ⟨4 * q + 1, ?_⟩
            have heq : 4 ^ (r + 2) - 1 = 4 * (4 ^ (r + 1) - 1) + 3 := by
              rw [pow_succ']; omega
            rw [heq, hq]; ring
  let f : ℕ → ℕ := fun a => (4 ^ a - 1) / 3
  have hf_spec : ∀ a : ℕ, 1 ≤ a → 3 * f a + 1 = 2 ^ (2 * a) ∧ f a % 2 = 1 ∧
      syracuseVal (f a) = 2 * a ∧ syracuseStep (f a) = 1 := by
    intro a ha
    have hmul : 3 * f a = 4 ^ a - 1 := Nat.mul_div_cancel' (h3dvd a ha)
    have h4ge : 1 ≤ 4 ^ a := Nat.one_le_pow _ _ (by decide)
    have h4eq : 4 ^ a = 2 ^ (2 * a) := by
      rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
    have h3f1 : 3 * f a + 1 = 2 ^ (2 * a) := by omega
    have hf_odd : f a % 2 = 1 := by
      have h2dvd : 2 ∣ 2 ^ (2 * a) := dvd_pow_self 2 (by omega)
      omega
    have hfac := syracuseVal_mul_syracuseStep (f a)
    rw [h3f1] at hfac
    have hs_odd : syracuseStep (f a) % 2 = 1 := syracuseStep_mod_two (f a)
    have hs_dvd : syracuseStep (f a) ∣ 2 ^ (2 * a) := ⟨2 ^ syracuseVal (f a), by rw [← hfac, mul_comm]⟩
    have hs1 : syracuseStep (f a) = 1 := by
      rcases (Nat.dvd_prime_pow Nat.prime_two).mp hs_dvd with ⟨j, _, hj⟩
      cases j with
      | zero => simpa only [pow_zero] using hj
      | succ r => rw [hj, pow_succ'] at hs_odd; omega
    have hv : syracuseVal (f a) = 2 * a := by
      rw [hs1, mul_one] at hfac
      exact Nat.pow_right_injective (by decide : 1 < 2) hfac
    exact ⟨h3f1, hf_odd, hv, hs1⟩
  have hf_inj : Set.InjOn f (Finset.Icc 1 N) := by
    intro a ha b hb hab
    have h1 := (hf_spec a (Finset.mem_Icc.mp ha).1).2.2.1
    have h2 := (hf_spec b (Finset.mem_Icc.mp hb).1).2.2.1
    rw [hab] at h1; omega
  refine ⟨(Finset.Icc 1 N).image f, ?_, ?_, ?_⟩
  · intro n hn
    rcases Finset.mem_image.mp hn with ⟨a, ha, rfl⟩
    have hs := hf_spec a (Finset.mem_Icc.mp ha).1
    exact ⟨hs.2.1, hs.2.2.2⟩
  · intro n₁ hn₁ n₂ hn₂ hveq
    rcases Finset.mem_image.mp hn₁ with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp hn₂ with ⟨b, hb, rfl⟩
    have h1 := (hf_spec a (Finset.mem_Icc.mp ha).1).2.2.1
    have h2 := (hf_spec b (Finset.mem_Icc.mp hb).1).2.2.1
    rw [h1, h2] at hveq
    have hab : a = b := by omega
    rw [hab]
  · rw [Finset.card_image_of_injOn hf_inj, Nat.card_Icc, Nat.add_sub_cancel]
    have hle : Real.exp B ≤ (N : ℝ) := by
      dsimp only [N]; push_cast; linarith only [Nat.le_ceil (Real.exp B)]
    have hlog := Real.log_le_log (Real.exp_pos B) hle
    rwa [Real.log_exp] at hlog

/-- Set of realized length-`k` branch words of a Matthews–Watts map `M` over residues `mod M.d ^ k`. -/
def mwRealizedWords (M : MatthewsWattsMap) (k : ℕ) : Finset (Fin k → Fin M.d) :=
  Finset.univ.image (fun a : Fin (M.d ^ k) => mwWord M k (a.val : ℤ))

/-- **Universal `p`-Adic Matthews–Watts Exact Word Count, Topological Entropy, & Haar Metric Entropy**:
for EVERY prime `p` and EVERY coprime `p`-branch Matthews–Watts map `M` (`M.d = p`, `M.IsCoprime`):
1. Every length-`k` word `w : Fin k → Fin M.d` is realized (`(mwRealizedWords M k).card = p ^ k`),
2. Topological entropy `log (mwRealizedWords M k).card / k → Real.log p`,
3. Finite-partition `p`-adic Haar entropy `shannonEntropy (mwRealizedWords M k) (fun _ => (1 / p)^k) = k * log p`,
   so `h_top(M) = h_Haar(M) = Real.log p`! -/
theorem mwPadic_entropy_eq_log_p (M : MatthewsWattsMap) {p : ℕ} [Fact (Nat.Prime p)]
    (hdp : M.d = p) (hcop : M.IsCoprime) :
    (∀ k : ℕ, (mwRealizedWords M k).card = p ^ k) ∧
    (∀ k : ℕ, shannonEntropy (mwRealizedWords M k) (fun _ => (1 / (p : ℝ)) ^ k) =
      (k : ℝ) * Real.log (p : ℝ)) ∧
    Filter.Tendsto (fun k : ℕ => Real.log ((mwRealizedWords M k).card : ℝ) / (k : ℝ))
      Filter.atTop (nhds (Real.log (p : ℝ))) ∧
    Filter.Tendsto (fun k : ℕ =>
      shannonEntropy (mwRealizedWords M k) (fun _ => (1 / (p : ℝ)) ^ k) / (k : ℝ))
      Filter.atTop (nhds (Real.log (p : ℝ))) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : Nat.Prime p).pos
  have hcard : ∀ k : ℕ, (mwRealizedWords M k).card = p ^ k := fun k => by
    unfold mwRealizedWords
    rw [Finset.card_image_of_injective _ (mwWord_bijective_mod_pow M hcop k).1,
      Finset.card_univ, Fintype.card_fin, hdp]
  have hent : ∀ k : ℕ, shannonEntropy (mwRealizedWords M k) (fun _ => (1 / (p : ℝ)) ^ k) =
      (k : ℝ) * Real.log (p : ℝ) := fun k => by
    unfold shannonEntropy
    rw [Finset.sum_const, hcard k, nsmul_eq_mul, Real.log_pow, one_div, Real.log_inv, inv_pow]
    have hpk : ((p : ℝ) ^ k) ≠ 0 := by positivity
    push_cast
    field_simp [hpk]
  refine ⟨hcard, hent, ?_, ?_⟩
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hcard k, Nat.cast_pow, Real.log_pow, mul_div_cancel_left₀ _ hk0]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hent k, mul_div_cancel_left₀ _ hk0]

end SyracuseKacAbramovAndPadicMWEntropy

/-! ## §4. Exact 3-Map Abramov–Kac Proportionality & Universal `4.81884` (`4.82×`) Time-Change Invariant Master -/

section AbramovKacProportionalityAndMaster

/-- Compressed Collatz (`T`) metric & topological entropy `h_Haar(T) = h_top(T) = log 2`. -/
noncomputable def hCompressed : ℝ := Real.log 2

/-- Standard Collatz (`C`) metric entropy under the smooth invariant measure `μ_C`: `(2/3) log 2`. -/
noncomputable def hStandardMuC : ℝ := (2 / 3 : ℝ) * Real.log 2

/-- Standard Collatz (`C`) topological & Parry MME entropy: `log φ`. -/
noncomputable def hStandardTop : ℝ := Real.log Real.goldenRatio

/-- Syracuse (`S`) metric entropy under Haar on `ℤ_2^×`: `2 log 2`. -/
noncomputable def hSyracuse : ℝ := 2 * Real.log 2

/-- Compressed Collatz (`T`) Haar Lyapunov drift `(1/2) log(3/4)`. -/
noncomputable def lyapCompressed : ℝ := (1 / 2 : ℝ) * Real.log (3 / 4 : ℝ)

/-- Standard Collatz (`C`) `μ_C`-Lyapunov drift `(1/3) log(3/4)`. -/
noncomputable def lyapStandardMuC : ℝ := (1 / 3 : ℝ) * Real.log (3 / 4 : ℝ)

/-- Standard Collatz (`C`) Parry MME Lyapunov drift `π_Parry(1) log 3 - π_Parry(0) log 2`. -/
noncomputable def lyapStandardParry : ℝ :=
  (1 / (Real.goldenRatio ^ 2 + 1)) * Real.log 3 -
    (Real.goldenRatio ^ 2 / (Real.goldenRatio ^ 2 + 1)) * Real.log 2

/-- Syracuse (`S`) Haar Lyapunov drift `log(3/4)`. -/
noncomputable def lyapSyracuse : ℝ := Real.log (3 / 4 : ℝ)

/-- **Universal Collatz Time-Change Invariant** `h / |λ| = 2 log 2 / log(4/3) = 4.81884168...`
(the exact `4.82×`-past-Terras horizon constant!). -/
noncomputable def universalTimeChangeInvariant : ℝ :=
  2 * Real.log 2 / Real.log (4 / 3 : ℝ)

/-- **Exact `1 : 2/3 : 2` Abramov–Kac Proportionality Across All Three Collatz Maps**:
both metric entropies `(h(T), h_{μ_C}(C), h(S))` AND Lyapunov drifts `(λ(T), λ_{μ_C}(C), λ(S))`
scale by the EXACT same time-change ratios `1 : 2/3 : 2`! -/
theorem abramov_kac_three_map_proportionality :
    hStandardMuC = (2 / 3 : ℝ) * hCompressed ∧
    hSyracuse = 2 * hCompressed ∧
    lyapStandardMuC = (2 / 3 : ℝ) * lyapCompressed ∧
    lyapSyracuse = 2 * lyapCompressed := by
  unfold hCompressed hStandardMuC hSyracuse lyapCompressed lyapStandardMuC lyapSyracuse
  refine ⟨rfl, rfl, by ring, by ring⟩

/-- **Exact Universal Time-Change Invariant Across `(T, C, S)`**:
`h(T) / |λ(T)| = h_{μ_C}(C) / |λ_{μ_C}(C)| = h(S) / |λ(S)| = 2 log 2 / log(4/3)`! -/
theorem universal_time_change_invariant_eq :
    hCompressed / |lyapCompressed| = universalTimeChangeInvariant ∧
    hStandardMuC / |lyapStandardMuC| = universalTimeChangeInvariant ∧
    hSyracuse / |lyapSyracuse| = universalTimeChangeInvariant := by
  have h43_pos : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
  have hlog34 : Real.log (3 / 4 : ℝ) = -Real.log (4 / 3 : ℝ) := by
    rw [show (3 / 4 : ℝ) = (4 / 3 : ℝ)⁻¹ by norm_num, Real.log_inv]
  unfold hCompressed hStandardMuC hSyracuse lyapCompressed lyapStandardMuC lyapSyracuse universalTimeChangeInvariant
  rw [hlog34]
  have habs1 : |(1 / 2 : ℝ) * -Real.log (4 / 3 : ℝ)| = (1 / 2 : ℝ) * Real.log (4 / 3 : ℝ) := by
    rw [mul_neg, abs_neg, abs_of_pos (by positivity)]
  have habs2 : |(1 / 3 : ℝ) * -Real.log (4 / 3 : ℝ)| = (1 / 3 : ℝ) * Real.log (4 / 3 : ℝ) := by
    rw [mul_neg, abs_neg, abs_of_pos (by positivity)]
  have habs3 : |-Real.log (4 / 3 : ℝ)| = Real.log (4 / 3 : ℝ) := by
    rw [abs_neg, abs_of_pos h43_pos]
  rw [habs1, habs2, habs3]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp [h43_pos.ne']

/-- **Certified `4.81884` (`4.82×`) Numerical Bracket** for `universalTimeChangeInvariant`:
`48188 / 10000 < 2 * Real.log 2 / Real.log (4 / 3) < 48189 / 10000`! -/
theorem universal_time_change_invariant_bounds :
    (48188 / 10000 : ℝ) < universalTimeChangeInvariant ∧
    universalTimeChangeInvariant < (48189 / 10000 : ℝ) := by
  unfold universalTimeChangeInvariant
  have h2lo := Real.log_two_gt_d9
  have h2hi := Real.log_two_lt_d9
  have h43 := log_four_thirds_bounds
  have h43_pos : 0 < Real.log (4 / 3 : ℝ) := by linarith only [h43.1]
  constructor
  · rw [lt_div_iff₀ h43_pos]; linarith only [h2lo, h43.2]
  · rw [div_lt_iff₀ h43_pos]; linarith only [h2hi, h43.1]

/-- **Master Capstone Theorem (`collatz_symbolic_entropy_parry_master`)**:
Unifies ALL FOUR sections — Golden-Mean subshift (`Fib(k + 2)` & `h_top(C) = log φ`), Haar non-invariance
(`3/4 ≠ 1/2`), smooth `C`-invariant `μ_C` with exact piecewise-constant Radon–Nikodym density
`(4/3)·1_{2ℤ_2} + (2/3)·1_{2ℤ_2+1}`, exact metric entropies (`log 2`, `(2/3) log 2`, `log φ`),
pure-algebraic Golden-Mean Variational Principle (`p* = 1/φ^2`), certified entropy separation & `2.06×`
faster Parry MME drift, finite-truncation Syracuse Kac/Abramov limits (`2`, `2 log 2`) & unbounded branch count,
universal `p`-adic Matthews–Watts entropy `log p`, exact `1 : 2/3 : 2` Abramov–Kac proportionality,
and the universal `4.81884` (`4.82×`) time-change invariant across `(T, C, S)`! -/
theorem collatz_symbolic_entropy_parry_master :
    -- 1. Golden-Mean subshift `Fib(k + 2)`, `h_top(C) = log φ`, Haar non-invariance, & exact `μ_C` Radon–Nikodym invariance:
    ((∀ k : ℕ, (noAdjOnesFinset k).card = Nat.fib (k + 2)) ∧
      Filter.Tendsto (fun k : ℕ => Real.log ((noAdjOnesFinset k).card : ℝ) / (k : ℝ))
        Filter.atTop (nhds (Real.log Real.goldenRatio)) ∧
      haarClopen 2 {0, 1, 3} ≠ haarClopen 1 {0} ∧
      (∀ (k : ℕ) (w : Fin (k + 1) → Bool), IsNoAdjOnes w →
        muC w = (if w 0 = false then (4 / 3 : ℝ) else (2 / 3 : ℝ)) * collatzCylinderHaar w) ∧
      (∀ (k : ℕ) (w : Fin (k + 1) → Bool),
        muC (Fin.cons (α := fun _ => Bool) false w) + muC (Fin.cons (α := fun _ => Bool) true w) = muC w)) ∧
    -- 2. Exact metric entropies (`log 2`, `(2/3) log 2`, `log φ`), Variational Principle, separation, & `2.06×` Parry drift:
    (Filter.Tendsto (fun k : ℕ =>
        shannonEntropy (Finset.univ : Finset (Fin k → Bool)) (fun _ => (1 / 2 : ℝ) ^ k) / (k : ℝ))
        Filter.atTop (nhds hCompressed) ∧
      Filter.Tendsto (fun k : ℕ => shannonEntropy (noAdjOnesFinset k) muC / (k : ℝ))
        Filter.atTop (nhds hStandardMuC) ∧
      Filter.Tendsto (fun k : ℕ => shannonEntropy (noAdjOnesFinset k) muParry / (k : ℝ))
        Filter.atTop (nhds hStandardTop) ∧
      (∀ {p : ℝ}, 0 < p → p < 1 →
        binEnt p / (1 + p) ≤ hStandardTop ∧
        (binEnt p / (1 + p) = hStandardTop ↔ p = 1 / Real.goldenRatio ^ 2)) ∧
      (46209 / 100000 : ℝ) < hStandardMuC ∧ hStandardMuC < (46210 / 100000 : ℝ) ∧
      (48121 / 100000 : ℝ) < hStandardTop ∧ hStandardTop < (48122 / 100000 : ℝ) ∧
      lyapStandardParry < lyapStandardMuC ∧ lyapStandardMuC < 0 ∧
      (206 / 100 : ℝ) < |lyapStandardParry| / |lyapStandardMuC|) ∧
    -- 3. Finite-truncation Syracuse Kac (`→ 2`), Abramov (`→ 2 log 2`), unbounded branches, & universal `p`-adic MW entropy (`log p`):
    (Filter.Tendsto syrKacReturnTime Filter.atTop (nhds 2) ∧
      Filter.Tendsto syrAbramovEntropy Filter.atTop (nhds hSyracuse) ∧
      (∀ B : ℝ, ∃ S : Finset ℕ, (∀ n ∈ S, n % 2 = 1 ∧ syracuseStep n = 1) ∧ B ≤ Real.log (S.card : ℝ)) ∧
      (∀ (M : MatthewsWattsMap) {p : ℕ} [Fact (Nat.Prime p)], M.d = p → M.IsCoprime →
        Filter.Tendsto (fun k : ℕ => Real.log ((mwRealizedWords M k).card : ℝ) / (k : ℝ))
          Filter.atTop (nhds (Real.log (p : ℝ))) ∧
        Filter.Tendsto (fun k : ℕ =>
          shannonEntropy (mwRealizedWords M k) (fun _ => (1 / (p : ℝ)) ^ k) / (k : ℝ))
          Filter.atTop (nhds (Real.log (p : ℝ))))) ∧
    -- 4. Exact `1 : 2/3 : 2` Abramov–Kac proportionality & universal `4.81884` (`4.82×`) time-change invariant:
    (hCompressed / |lyapCompressed| = universalTimeChangeInvariant ∧
      hStandardMuC / |lyapStandardMuC| = universalTimeChangeInvariant ∧
      hSyracuse / |lyapSyracuse| = universalTimeChangeInvariant ∧
      (48188 / 10000 : ℝ) < universalTimeChangeInvariant ∧
      universalTimeChangeInvariant < (48189 / 10000 : ℝ)) := by
  have hsep := muC_entropy_lt_topEntropy_certified
  have hparry := parry_faster_drift_theorem
  have hinv := universal_time_change_invariant_eq
  have hinv_b := universal_time_change_invariant_bounds
  refine ⟨⟨noAdjOnesFinset_card, topEntropy_collatz_eq_log_goldenRatio, haar_not_collatz_invariant.2.2.2,
      fun k w hw => muC_eq_rn_mul_haar w hw, fun k w => muC_collatz_invariant w⟩,
    ⟨compressed_metricEntropy_tendsto, muC_metricEntropy_tendsto, muParry_metricEntropy_tendsto,
      fun hp0 hp1 => goldenMean_variational_principle hp0 hp1,
      hsep.1, hsep.2.1, hsep.2.2.1, hsep.2.2.2.1,
      hparry.1, hparry.2.1, hparry.2.2⟩,
    ⟨syrKacReturnTime_tendsto, syrAbramovEntropy_tendsto,
      fun B => by
        obtain ⟨S, hS1, _, hS3⟩ := syracuse_unbounded_branch_entropy B
        exact ⟨S, hS1, hS3⟩,
      fun M p _ hdp hcop => ⟨(mwPadic_entropy_eq_log_p M hdp hcop).2.2.1,
        (mwPadic_entropy_eq_log_p M hdp hcop).2.2.2⟩⟩,
    ⟨hinv.1, hinv.2.1, hinv.2.2, hinv_b.1, hinv_b.2⟩⟩

end AbramovKacProportionalityAndMaster

