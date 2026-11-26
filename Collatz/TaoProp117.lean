module

public import Collatz.TaoFourier

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tao (2019), Proposition 1.17: Unconditional Super-Polynomial Fourier Decay

Building on `Collatz.TaoFourier`, this file proves Tao's (2019) Proposition 1.17
unconditionally: for every `A : ℕ`, there exists `C > 0` such that for all `m ≥ 1` and all
primitive frequencies `ξ : ZMod (3^m)` (`¬ (3 ∣ ξ)`),
`‖syrCharFun m ξ‖ ≤ C * (m : ℝ) ^ (-(A : ℝ))`.

## Proof Architecture (100% Elementary Finite Sums, Zero Measure Theory)

1. **Elementary Binomial Anti-Concentration & Tail Bounds**:
   - Exact `binomProb t k := choose (2 * t) k / 4 ^ t` with exact 1-step Pascal expectation
     identity `sum_binomProb_succ`, symmetry, unimodality, zero-Stirling central peak bound
     `(binomProb t t)^2 ≤ 1 / (3 * t + 1) ≤ 1 / (t + 1)`, spaced interval anti-concentration
     `∑_{r ∈ S} binomProb t r ≤ 2 * B / √(t + 1) + 2 * B / W`, exact identification with
     `TaoFourier.badProb`, and rational Chernoff bound `(badProb t g)^9 ≤ (93/100)^g` for
     `9 * t ≤ 8 * g`.
2. **Finite-Horizon 2-Step Walk & Exact Martingale Inequality**:
   - Coordinates `(t, k)` with projected shifted frequency `freqDrop m ξ₀ t k : ZMod (3^(m - k))`
     and damped value `valDrop m ξ₀ t k`.
   - Exact 1D binomial unrolling (`valDrop_le_binom_sum`) and exact `Fin P → Fin 3` walk unrolling
     (`valDrop_le_walk_sum`) directly from `TaoFourier.norm_syrCharFun_four_mul_le`.
   - Exact martingale identity `∑ s, pathWeight s * martingaleWeight t₀ k₀ s = 1` yielding
     `∑_{s ∈ Q} pathWeight s * pathCost ≤ gamma20^L + ∑_{s ∈ Q ∧ whiteCount < L} pathWeight s`.
3. **Exact Integer Geometry of Black Runs**:
   - Exact `4`-adic extraction `u₀ = 4^d * w₀` (`4 ∤ w₀`), triangle width bound `5 * d < 4 * m`,
     universal exit-white ceiling for `k ≤ d + 1`, deterministic consecutive-black rigidity
     `4^(W - 1) ∣ u`, same-witness thickness bound `k₂ - k₁ < 2 * (p + 1)` above the ceiling
     `k ≤ (5 * d) / 4`, distinct-witness vertical separation `k₂ - k₁ ≥ q + 1`, and interval
     cardinality bound `|E ∩ [a, a + q + 1)| ≤ 2 * (p + 1)`.
4. **Three-Case Weighted-Max Contraction & `tao_prop_117`**:
   - Define `syrWeightedMax A m := max_{1 ≤ r ≤ m} r^A * syrMaxPrim r` (floored at `1`).
   - Show for all `m ≥ m₀(A)` that `m^A * syrMaxPrim m < syrWeightedMax A m` via Tao's
     three-case analysis (Case 1: white root; Case 2: short black root via 1D symmetry +
     Bernoulli; Case 3: long black root via `L` disjoint constant-scale witness intervals +
     exact martingale + spaced anti-concentration).
   - Conclude `syrWeightedMax A m ≤ syrWeightedMax A m₀(A)` for all `m`, giving `tao_prop_117`.
-/

@[expose] public section

open scoped Classical

/-!
## 1. Elementary Binomial Anti-Concentration & Tail Bounds
-/

/-- Exact symmetric binomial probability mass `P(Bin(2*t, 1/2) = k) = choose (2*t) k / 4^t`. -/
noncomputable def binomProb (t k : ℕ) : ℝ :=
  (Nat.choose (2 * t) k : ℝ) / (4 : ℝ) ^ t

section BinomialToolkit

theorem binomProb_nonneg (t k : ℕ) : 0 ≤ binomProb t k := by
  unfold binomProb
  positivity

theorem binomProb_eq_zero_of_gt {t k : ℕ} (h : 2 * t < k) : binomProb t k = 0 := by
  unfold binomProb
  rw [Nat.choose_eq_zero_of_lt h, Nat.cast_zero, zero_div]

theorem binomProb_symm {t k : ℕ} (hk : k ≤ 2 * t) :
    binomProb t (2 * t - k) = binomProb t k := by
  unfold binomProb
  rw [Nat.choose_symm hk]

theorem sum_binomProb_eq_one (t : ℕ) :
    ∑ k ∈ Finset.range (2 * t + 1), binomProb t k = 1 := by
  unfold binomProb
  rw [← Finset.sum_div]
  have hsum : (∑ k ∈ Finset.range (2 * t + 1), (Nat.choose (2 * t) k : ℝ)) = (4 : ℝ) ^ t := by
    have hnat : ∑ k ∈ Finset.range (2 * t + 1), Nat.choose (2 * t) k = 2 ^ (2 * t) :=
      Nat.sum_range_choose (2 * t)
    have hcast : (∑ k ∈ Finset.range (2 * t + 1), (Nat.choose (2 * t) k : ℝ)) =
        ((2 ^ (2 * t) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    rw [hcast]
    push_cast
    rw [pow_mul]
    norm_num
  rw [hsum, div_self (by positivity)]

/-- Symmetry lower bound: `P(Bin(2*t, 1/2) ≤ t) ≥ 1/2`. -/
theorem binomProb_half_ge (t : ℕ) :
    (1 / 2 : ℝ) ≤ ∑ k ∈ Finset.range (t + 1), binomProb t k := by
  have hsplit : ∑ k ∈ Finset.range (2 * t + 1), binomProb t k =
      (∑ k ∈ Finset.range (t + 1), binomProb t k) +
        (∑ k ∈ Finset.Ico (t + 1) (2 * t + 1), binomProb t k) := by
    have h1 := Finset.sum_range_add_sum_Ico (fun k => binomProb t k) (by omega : t + 1 ≤ 2 * t + 1)
    exact h1.symm
  have hright : ∑ k ∈ Finset.Ico (t + 1) (2 * t + 1), binomProb t k =
      ∑ k ∈ Finset.range t, binomProb t k := by
    refine Finset.sum_nbij (fun k => 2 * t - k) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_Ico] at hk
      rw [Finset.mem_range]
      omega
    · intro a ha b hb hab
      rw [Finset.mem_coe, Finset.mem_Ico] at ha hb
      dsimp only at hab
      omega
    · intro j hj
      rw [Finset.mem_coe, Finset.mem_range] at hj
      refine ⟨2 * t - j, Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨by omega, by omega⟩), ?_⟩
      dsimp only
      omega
    · intro k hk
      rw [Finset.mem_Ico] at hk
      exact (binomProb_symm (by omega : k ≤ 2 * t)).symm
  have hle : ∑ k ∈ Finset.range t, binomProb t k ≤ ∑ k ∈ Finset.range (t + 1), binomProb t k := by
    rw [Finset.sum_range_succ]
    linarith [binomProb_nonneg t t]
  have h1 := sum_binomProb_eq_one t
  linarith

/-- Unimodality step on the right half: `binomProb t (k + 1) ≤ binomProb t k` for `t ≤ k`. -/
theorem binomProb_succ_le_of_ge {t k : ℕ} (hk : t ≤ k) :
    binomProb t (k + 1) ≤ binomProb t k := by
  unfold binomProb
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hnat : Nat.choose (2 * t) (k + 1) ≤ Nat.choose (2 * t) k := by
    have heq := Nat.choose_succ_right_eq (2 * t) k
    have hmul : Nat.choose (2 * t) (k + 1) * (k + 1) ≤ Nat.choose (2 * t) k * (k + 1) := by
      rw [heq]
      exact Nat.mul_le_mul_left _ (by omega)
    exact Nat.le_of_mul_le_mul_right hmul (Nat.succ_pos k)
  exact_mod_cast hnat

theorem binomProb_antitone_right {t k₁ k₂ : ℕ} (hk₁ : t ≤ k₁) (hle : k₁ ≤ k₂) :
    binomProb t k₂ ≤ binomProb t k₁ := by
  induction hle with
  | refl => exact le_rfl
  | @step m hm ih => exact le_trans (binomProb_succ_le_of_ge (le_trans hk₁ hm)) ih

theorem binomProb_le_central (t k : ℕ) : binomProb t k ≤ binomProb t t := by
  by_cases h : t ≤ k
  · exact binomProb_antitone_right le_rfl h
  · rw [← binomProb_symm (by omega : k ≤ 2 * t)]
    exact binomProb_antitone_right le_rfl (by omega)

/-- Exact central binomial step identity:
`binomProb (t + 1) (t + 1) = ((2*t + 1) / (2*t + 2)) * binomProb t t`. -/
theorem binomProb_central_step (t : ℕ) :
    binomProb (t + 1) (t + 1) = ((2 * (t : ℝ) + 1) / (2 * (t : ℝ) + 2)) * binomProb t t := by
  have hnat : Nat.choose (2 * (t + 1)) (t + 1) * (t + 1) = 2 * (2 * t + 1) * Nat.choose (2 * t) t := by
    have hsym : Nat.choose (2 * t + 1) t = Nat.choose (2 * t + 1) (t + 1) := by
      have hs := Nat.choose_symm (n := 2 * t + 1) (k := t) (by omega)
      have hsub : 2 * t + 1 - t = t + 1 := by omega
      rw [hsub] at hs
      exact hs.symm
    have htwo : Nat.choose (2 * t + 2) (t + 1) = 2 * Nat.choose (2 * t + 1) (t + 1) := by
      rw [Nat.choose_succ_succ (2 * t + 1) t, hsym]; ring
    have hright : Nat.choose (2 * t) (t + 1) * (t + 1) = Nat.choose (2 * t) t * t := by
      have hr := Nat.choose_succ_right_eq (2 * t) t
      have hsub : 2 * t - t = t := by omega
      rw [hsub] at hr
      exact hr
    have hmid : Nat.choose (2 * t + 1) (t + 1) * (t + 1) = (2 * t + 1) * Nat.choose (2 * t) t := by
      rw [Nat.choose_succ_succ (2 * t) t, add_mul, hright]
      ring
    have heq2 : 2 * (t + 1) = 2 * t + 2 := by ring
    rw [heq2, htwo, mul_assoc, hmid]
    ring
  have hcast : (Nat.choose (2 * (t + 1)) (t + 1) : ℝ) * ((t : ℝ) + 1) =
      2 * (2 * (t : ℝ) + 1) * (Nat.choose (2 * t) t : ℝ) := by
    exact_mod_cast hnat
  unfold binomProb
  rw [pow_succ]
  have ht1 : (t : ℝ) + 1 ≠ 0 := by positivity
  have h2t2 : 2 * (t : ℝ) + 2 ≠ 0 := by positivity
  have h4t : (4 : ℝ) ^ t ≠ 0 := by positivity
  field_simp
  nlinarith

/-- Zero-Stirling central binomial square bound:
`(binomProb t t)^2 ≤ 1 / (3*t + 1)` via `(2t+2)^2*(3t+1) - (2t+1)^2*(3t+4) = t ≥ 0`. -/
theorem binomProb_central_sq_le (t : ℕ) :
    (binomProb t t) ^ 2 ≤ 1 / (3 * (t : ℝ) + 1) := by
  induction t with
  | zero =>
    unfold binomProb
    norm_num
  | succ t ih =>
    rw [binomProb_central_step, mul_pow]
    have hstep :
        ((2 * (t : ℝ) + 1) / (2 * (t : ℝ) + 2)) ^ 2 * (1 / (3 * (t : ℝ) + 1)) ≤
          1 / (3 * ((t + 1 : ℕ) : ℝ) + 1) := by
      push_cast
      rw [div_pow, mul_one_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have ht : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
      nlinarith
    exact le_trans (mul_le_mul_of_nonneg_left ih (by positivity)) hstep

/-- Elementary binomial anti-concentration: `binomProb t t ≤ 1 / √(t + 1)`. -/
theorem binomProb_central_le_inv_sqrt (t : ℕ) :
    binomProb t t ≤ 1 / Real.sqrt ((t : ℝ) + 1) := by
  have hsq : (binomProb t t) ^ 2 ≤ (1 / Real.sqrt ((t : ℝ) + 1)) ^ 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
    refine le_trans (binomProb_central_sq_le t) ?_
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    linarith [Nat.cast_nonneg (α := ℝ) t]
  have hnn1 : 0 ≤ binomProb t t := binomProb_nonneg t t
  have hnn2 : 0 ≤ 1 / Real.sqrt ((t : ℝ) + 1) := by positivity
  nlinarith

/-- Right-half spaced anti-concentration for `binomProb t`:
if `S ⊆ [t, 2*t]` has at most `B` elements in every interval `[a, a + W)`, then
`∑ r ∈ S, binomProb t r ≤ B / √(t + 1) + B / W`. -/
theorem sum_binomProb_right_spaced {t W B : ℕ} (hW : 1 ≤ W) {S : Finset ℕ}
    (hS : ∀ r ∈ S, t ≤ r ∧ r ≤ 2 * t)
    (hcard : ∀ a : ℕ, (S.filter (fun r => a ≤ r ∧ r < a + W)).card ≤ B) :
    ∑ r ∈ S, binomProb t r ≤ (B : ℝ) / Real.sqrt ((t : ℝ) + 1) + (B : ℝ) / (W : ℝ) := by
  let J : ℕ := t / W + 2
  have hJW : 2 * t + 1 ≤ t + J * W := by
    have hdiv : t < (t / W + 1) * W := by
      have h1 := Nat.lt_div_mul_add (a := t) (b := W) (by omega)
      have hmul : (t / W + 1) * W = t / W * W + W := by ring
      omega
    dsimp only [J]
    nlinarith
  -- Partition `S` into blocks `I_j = [t + j*W, t + (j+1)*W)` for `j < J`
  have hpart : ∑ r ∈ S, binomProb t r =
      ∑ j ∈ Finset.range J,
        ∑ r ∈ S.filter (fun r => t + j * W ≤ r ∧ r < t + (j + 1) * W), binomProb t r := by
    have hdisj : (Finset.range J : Set ℕ).PairwiseDisjoint
        (fun j => S.filter (fun r => t + j * W ≤ r ∧ r < t + (j + 1) * W)) := by
      intro i _ j _ hij
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro r hri hrj
      rw [Finset.mem_filter] at hri hrj
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have : i + 1 ≤ j := hlt
        nlinarith
      · have : j + 1 ≤ i := hgt
        nlinarith
    rw [← Finset.sum_biUnion hdisj]
    congr 1
    ext r
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
    constructor
    · intro hr
      have hbounds := hS r hr
      refine ⟨(r - t) / W, ?_, hr, ?_, ?_⟩
      · have hle : (r - t) / W ≤ t / W := Nat.div_le_div_right (by omega)
        dsimp only [J]; omega
      · have h1 := Nat.div_mul_le_self (r - t) W
        omega
      · have h1 := Nat.lt_div_mul_add (a := r - t) (b := W) (by omega)
        have hmul : ((r - t) / W + 1) * W = (r - t) / W * W + W := by ring
        have hsub : r = t + (r - t) := by omega
        omega
    · rintro ⟨_, _, hr, _, _⟩
      exact hr
  rw [hpart]
  -- Split `j = 0` and `j = j' + 1`
  obtain ⟨J', hJ'⟩ : ∃ J', J = J' + 1 := ⟨t / W + 1, rfl⟩
  rw [hJ', Finset.sum_range_succ']
  -- Block `j = 0`: bounded by `B * binomProb t t ≤ B / √(t + 1)`
  have hblk0 :
      ∑ r ∈ S.filter (fun r => t + 0 * W ≤ r ∧ r < t + (0 + 1) * W), binomProb t r ≤
        (B : ℝ) / Real.sqrt ((t : ℝ) + 1) := by
    have hle1 :
        ∑ r ∈ S.filter (fun r => t + 0 * W ≤ r ∧ r < t + (0 + 1) * W), binomProb t r ≤
          ((S.filter (fun r => t + 0 * W ≤ r ∧ r < t + (0 + 1) * W)).card : ℝ) * binomProb t t := by
      calc
        ∑ r ∈ S.filter (fun r => t + 0 * W ≤ r ∧ r < t + (0 + 1) * W), binomProb t r
            ≤ ∑ _r ∈ S.filter (fun r => t + 0 * W ≤ r ∧ r < t + (0 + 1) * W), binomProb t t :=
              Finset.sum_le_sum (fun r _ => binomProb_le_central t r)
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have hcard0 : (S.filter (fun r => t + 0 * W ≤ r ∧ r < t + (0 + 1) * W)).card ≤ B := by
      simpa using hcard t
    have hcard0R : ((S.filter (fun r => t + 0 * W ≤ r ∧ r < t + (0 + 1) * W)).card : ℝ) ≤ (B : ℝ) := by
      exact_mod_cast hcard0
    calc
      ∑ r ∈ S.filter (fun r => t + 0 * W ≤ r ∧ r < t + (0 + 1) * W), binomProb t r
          ≤ (B : ℝ) * binomProb t t :=
            le_trans hle1 (mul_le_mul_of_nonneg_right hcard0R (binomProb_nonneg t t))
      _ ≤ (B : ℝ) * (1 / Real.sqrt ((t : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left (binomProb_central_le_inv_sqrt t) (Nat.cast_nonneg B)
      _ = (B : ℝ) / Real.sqrt ((t : ℝ) + 1) := by ring
  -- Blocks `j' + 1`: compare to previous block `I_{j'}` by right-half antitonicity
  have hblk_rest :
      ∑ j' ∈ Finset.range J',
        ∑ r ∈ S.filter (fun r => t + (j' + 1) * W ≤ r ∧ r < t + (j' + 1 + 1) * W), binomProb t r ≤
          (B : ℝ) / (W : ℝ) := by
    have hWpos : (0 : ℝ) < (W : ℝ) := Nat.cast_pos.mpr (by omega)
    have hper : ∀ j' ∈ Finset.range J',
        ∑ r ∈ S.filter (fun r => t + (j' + 1) * W ≤ r ∧ r < t + (j' + 1 + 1) * W), binomProb t r ≤
          ((B : ℝ) / (W : ℝ)) * ∑ x ∈ Finset.Ico (t + j' * W) (t + (j' + 1) * W), binomProb t x := by
      intro j' _
      have hpt : ∀ r ∈ S.filter (fun r => t + (j' + 1) * W ≤ r ∧ r < t + (j' + 1 + 1) * W),
          binomProb t r ≤
            (1 / (W : ℝ)) * ∑ x ∈ Finset.Ico (t + j' * W) (t + (j' + 1) * W), binomProb t x := by
        intro r hr
        rw [Finset.mem_filter] at hr
        have hWmul : (W : ℝ) * binomProb t r ≤
            ∑ x ∈ Finset.Ico (t + j' * W) (t + (j' + 1) * W), binomProb t x := by
          have hcardI : (Finset.Ico (t + j' * W) (t + (j' + 1) * W)).card = W := by
            have hadd : t + (j' + 1) * W = (t + j' * W) + W := by ring
            rw [Nat.card_Ico, hadd, Nat.add_sub_cancel_left]
          calc
            (W : ℝ) * binomProb t r
                = ∑ _x ∈ Finset.Ico (t + j' * W) (t + (j' + 1) * W), binomProb t r := by
                  rw [Finset.sum_const, hcardI, nsmul_eq_mul]
            _ ≤ ∑ x ∈ Finset.Ico (t + j' * W) (t + (j' + 1) * W), binomProb t x := by
                  apply Finset.sum_le_sum
                  intro x hx
                  rw [Finset.mem_Ico] at hx
                  exact binomProb_antitone_right (by omega) (by omega)
        rw [one_div, inv_mul_eq_div, le_div_iff₀' hWpos]
        exact hWmul
      have hcardj : (S.filter (fun r => t + (j' + 1) * W ≤ r ∧ r < t + (j' + 1 + 1) * W)).card ≤ B := by
        have hrew : S.filter (fun r => t + (j' + 1) * W ≤ r ∧ r < t + (j' + 1 + 1) * W) =
            S.filter (fun r => t + (j' + 1) * W ≤ r ∧ r < (t + (j' + 1) * W) + W) := by
          ext r; simp only [Finset.mem_filter]; constructor <;> intro h <;> exact ⟨h.1, h.2.1, by nlinarith⟩
        rw [hrew]
        exact hcard (t + (j' + 1) * W)
      have hcardjR :
          ((S.filter (fun r => t + (j' + 1) * W ≤ r ∧ r < t + (j' + 1 + 1) * W)).card : ℝ) ≤ (B : ℝ) := by
        exact_mod_cast hcardj
      have hsum_nn : 0 ≤ (1 / (W : ℝ)) * ∑ x ∈ Finset.Ico (t + j' * W) (t + (j' + 1) * W), binomProb t x :=
        mul_nonneg (by positivity) (Finset.sum_nonneg (fun x _ => binomProb_nonneg t x))
      calc
        ∑ r ∈ S.filter (fun r => t + (j' + 1) * W ≤ r ∧ r < t + (j' + 1 + 1) * W), binomProb t r
            ≤ ∑ _r ∈ S.filter (fun r => t + (j' + 1) * W ≤ r ∧ r < t + (j' + 1 + 1) * W),
                ((1 / (W : ℝ)) * ∑ x ∈ Finset.Ico (t + j' * W) (t + (j' + 1) * W), binomProb t x) :=
              Finset.sum_le_sum hpt
        _ = ((S.filter (fun r => t + (j' + 1) * W ≤ r ∧ r < t + (j' + 1 + 1) * W)).card : ℝ) *
              ((1 / (W : ℝ)) * ∑ x ∈ Finset.Ico (t + j' * W) (t + (j' + 1) * W), binomProb t x) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (B : ℝ) * ((1 / (W : ℝ)) * ∑ x ∈ Finset.Ico (t + j' * W) (t + (j' + 1) * W), binomProb t x) :=
              mul_le_mul_of_nonneg_right hcardjR hsum_nn
        _ = ((B : ℝ) / (W : ℝ)) * ∑ x ∈ Finset.Ico (t + j' * W) (t + (j' + 1) * W), binomProb t x := by
              ring
    calc
      ∑ j' ∈ Finset.range J',
          ∑ r ∈ S.filter (fun r => t + (j' + 1) * W ≤ r ∧ r < t + (j' + 1 + 1) * W), binomProb t r
          ≤ ∑ j' ∈ Finset.range J',
              ((B : ℝ) / (W : ℝ)) * ∑ x ∈ Finset.Ico (t + j' * W) (t + (j' + 1) * W), binomProb t x :=
            Finset.sum_le_sum hper
      _ = ((B : ℝ) / (W : ℝ)) *
            ∑ j' ∈ Finset.range J', ∑ x ∈ Finset.Ico (t + j' * W) (t + (j' + 1) * W), binomProb t x := by
            rw [← Finset.mul_sum]
      _ ≤ ((B : ℝ) / (W : ℝ)) * 1 := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            have hdisjI : (Finset.range J' : Set ℕ).PairwiseDisjoint
                (fun j' => Finset.Ico (t + j' * W) (t + (j' + 1) * W)) := by
              intro a _ b _ hab
              dsimp only [Function.onFun]
              rw [Finset.disjoint_left]
              intro x hxa hxb
              rw [Finset.mem_Ico] at hxa hxb
              rcases lt_or_gt_of_ne hab with hlt | hgt
              · have : a + 1 ≤ b := hlt; nlinarith
              · have : b + 1 ≤ a := hgt; nlinarith
            rw [← Finset.sum_biUnion hdisjI, ← sum_binomProb_eq_one t]
            let U := (Finset.range J').biUnion (fun j' => Finset.Ico (t + j' * W) (t + (j' + 1) * W))
            have hsub : ∑ x ∈ U, binomProb t x =
                ∑ x ∈ U.filter (· < 2 * t + 1), binomProb t x := by
              symm
              apply Finset.sum_subset (Finset.filter_subset _ _)
              intro x hx hnot
              rw [Finset.mem_filter] at hnot
              have hgt : 2 * t < x := by
                by_contra hle
                exact hnot ⟨hx, by omega⟩
              exact binomProb_eq_zero_of_gt hgt
            rw [hsub]
            exact Finset.sum_le_sum_of_subset_of_nonneg
              (fun x hx => Finset.mem_range.mpr (Finset.mem_filter.mp hx).2)
              (fun x _ _ => binomProb_nonneg t x)
      _ = (B : ℝ) / (W : ℝ) := mul_one _
  linarith

/-- Full spaced anti-concentration for `binomProb t`:
for any `S ⊆ range (2 * t + 1)` with at most `B` elements in every interval `[a, a + W)`,
`∑ r ∈ S, binomProb t r ≤ 2 * B / √(t + 1) + 2 * B / W`. -/
theorem sum_binomProb_spaced_le {t W B : ℕ} (hW : 1 ≤ W) {S : Finset ℕ}
    (hS : ∀ r ∈ S, r ≤ 2 * t)
    (hcard : ∀ a : ℕ, (S.filter (fun r => a ≤ r ∧ r < a + W)).card ≤ B) :
    ∑ r ∈ S, binomProb t r ≤ 2 * (B : ℝ) / Real.sqrt ((t : ℝ) + 1) + 2 * (B : ℝ) / (W : ℝ) := by
  have hsplit : ∑ r ∈ S, binomProb t r =
      (∑ r ∈ S.filter (t ≤ ·), binomProb t r) + (∑ r ∈ S.filter (· < t), binomProb t r) := by
    have h := Finset.sum_filter_add_sum_filter_not S (fun r => t ≤ r) (fun r => binomProb t r)
    have hnot : S.filter (fun r => ¬ t ≤ r) = S.filter (· < t) := by
      ext r; simp only [Finset.mem_filter, not_le]
    rw [hnot] at h
    exact h.symm
  rw [hsplit]
  have hR : ∑ r ∈ S.filter (t ≤ ·), binomProb t r ≤
      (B : ℝ) / Real.sqrt ((t : ℝ) + 1) + (B : ℝ) / (W : ℝ) := by
    apply sum_binomProb_right_spaced hW
    · intro r hr
      rw [Finset.mem_filter] at hr
      exact ⟨hr.2, hS r hr.1⟩
    · intro a
      refine le_trans (Finset.card_le_card ?_) (hcard a)
      intro r hr
      rw [Finset.mem_filter, Finset.mem_filter] at hr
      exact Finset.mem_filter.mpr ⟨hr.1.1, hr.2⟩
  -- Mirror `S.filter (· < t)` into `[t, 2*t]` via `r ↦ 2 * t - r`
  let SL := (S.filter (· < t)).image (fun r => 2 * t - r)
  have hLeq : ∑ r ∈ S.filter (· < t), binomProb t r = ∑ r ∈ SL, binomProb t r := by
    symm
    refine Finset.sum_nbij (fun r => 2 * t - r) ?_ ?_ ?_ ?_
    · intro r hr
      rw [Finset.mem_image] at hr
      rcases hr with ⟨x, hx, rfl⟩
      rw [Finset.mem_filter] at hx
      have hle := hS x hx.1
      have heq : 2 * t - (2 * t - x) = x := by omega
      rw [heq]
      exact Finset.mem_filter.mpr hx
    · intro a ha b hb hab
      rw [Finset.mem_coe, Finset.mem_image] at ha hb
      rcases ha with ⟨x, hx, rfl⟩
      rcases hb with ⟨y, hy, rfl⟩
      rw [Finset.mem_filter] at hx hy
      dsimp only at hab
      omega
    · intro x hx
      rw [Finset.mem_coe, Finset.mem_filter] at hx
      refine ⟨2 * t - x, Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr hx, rfl⟩), ?_⟩
      dsimp only
      omega
    · intro r hr
      rw [Finset.mem_image] at hr
      rcases hr with ⟨x, hx, rfl⟩
      rw [Finset.mem_filter] at hx
      exact (binomProb_symm (by omega : 2 * t - x ≤ 2 * t)).symm
  have hL : ∑ r ∈ SL, binomProb t r ≤
      (B : ℝ) / Real.sqrt ((t : ℝ) + 1) + (B : ℝ) / (W : ℝ) := by
    apply sum_binomProb_right_spaced hW
    · intro r hr
      rw [Finset.mem_image] at hr
      rcases hr with ⟨x, hx, rfl⟩
      rw [Finset.mem_filter] at hx
      omega
    · intro a
      let a' : ℕ := 2 * t + 1 - (a + W)
      have hinj : (SL.filter (fun r => a ≤ r ∧ r < a + W)).card ≤
          (S.filter (fun x => a' ≤ x ∧ x < a' + W)).card := by
        refine Finset.card_le_card_of_injOn (fun r => 2 * t - r) ?_ ?_
        · intro r hr
          rw [Finset.mem_coe, Finset.mem_filter] at hr ⊢
          rcases Finset.mem_image.mp hr.1 with ⟨x, hx, rfl⟩
          rw [Finset.mem_filter] at hx
          dsimp only
          have hle := hS x hx.1
          have hback : 2 * t - (2 * t - x) = x := by omega
          rw [hback]
          refine ⟨hx.1, ?_, ?_⟩ <;> dsimp only [a'] <;> omega
        · intro r₁ hr₁ r₂ hr₂ heq
          rw [Finset.mem_coe, Finset.mem_filter] at hr₁ hr₂
          rcases Finset.mem_image.mp hr₁.1 with ⟨x₁, hx₁, rfl⟩
          rcases Finset.mem_image.mp hr₂.1 with ⟨x₂, hx₂, rfl⟩
          rw [Finset.mem_filter] at hx₁ hx₂
          dsimp only at heq
          omega
      exact le_trans hinj (hcard a')
  have halg : 2 * (B : ℝ) / Real.sqrt ((t : ℝ) + 1) + 2 * (B : ℝ) / (W : ℝ) =
      ((B : ℝ) / Real.sqrt ((t : ℝ) + 1) + (B : ℝ) / (W : ℝ)) +
        ((B : ℝ) / Real.sqrt ((t : ℝ) + 1) + (B : ℝ) / (W : ℝ)) := by ring
  linarith

/-- Exact 1-step Pascal recurrence for `binomProb (t + 1) k`. -/
theorem binomProb_succ (t k : ℕ) :
    binomProb (t + 1) k =
      (1 / 4 : ℝ) * binomProb t k +
        (1 / 2 : ℝ) * (if 1 ≤ k then binomProb t (k - 1) else 0) +
        (1 / 4 : ℝ) * (if 2 ≤ k then binomProb t (k - 2) else 0) := by
  unfold binomProb
  rw [pow_succ]
  have h4t : (4 : ℝ) ^ t ≠ 0 := by positivity
  have h2t : 2 * (t + 1) = 2 * t + 2 := by ring
  rw [h2t]
  cases k with
  | zero =>
    simp
  | succ k =>
    cases k with
    | zero =>
      have hc : Nat.choose (2 * t + 2) 1 = Nat.choose (2 * t) 1 + 2 * Nat.choose (2 * t) 0 := by
        rw [Nat.choose_one_right, Nat.choose_one_right, Nat.choose_zero_right]
      have hcR : (Nat.choose (2 * t + 2) 1 : ℝ) =
          (Nat.choose (2 * t) 1 : ℝ) + 2 * (Nat.choose (2 * t) 0 : ℝ) := by exact_mod_cast hc
      have h1 : (1 : ℕ) ≤ 1 := le_rfl
      have h2 : ¬ (2 : ℕ) ≤ 1 := by omega
      simp only [h1, h2, ↓reduceIte, Nat.sub_self]
      rw [hcR]
      field_simp
      ring
    | succ k =>
      have hc : Nat.choose (2 * t + 2) (k + 2) =
          Nat.choose (2 * t) (k + 2) + 2 * Nat.choose (2 * t) (k + 1) + Nat.choose (2 * t) k := by
        rw [Nat.choose_succ_succ (2 * t + 1) (k + 1),
            Nat.choose_succ_succ (2 * t) (k + 1),
            Nat.choose_succ_succ (2 * t) k]
        ring
      have hcR : (Nat.choose (2 * t + 2) (k + 2) : ℝ) =
          (Nat.choose (2 * t) (k + 2) : ℝ) + 2 * (Nat.choose (2 * t) (k + 1) : ℝ) +
            (Nat.choose (2 * t) k : ℝ) := by exact_mod_cast hc
      have h1 : 1 ≤ k + 2 := by omega
      have h2 : 2 ≤ k + 2 := by omega
      have hs1 : k + 2 - 1 = k + 1 := by omega
      have hs2 : k + 2 - 2 = k := by omega
      simp only [h1, h2, hs1, hs2, ↓reduceIte]
      rw [hcR]
      field_simp
      ring

/-- Universal 1-step binomial expectation shift identity:
`E[f(Bin(2*(t+1), 1/2))] = E[(1/4) f(X) + (1/2) f(X+1) + (1/4) f(X+2)]` for `X ~ Bin(2*t, 1/2)`. -/
theorem sum_binomProb_succ (t : ℕ) (f : ℕ → ℝ) :
    ∑ k ∈ Finset.range (2 * (t + 1) + 1), binomProb (t + 1) k * f k =
      ∑ k ∈ Finset.range (2 * t + 1), binomProb t k *
        ((1 / 4 : ℝ) * f k + (1 / 2 : ℝ) * f (k + 1) + (1 / 4 : ℝ) * f (k + 2)) := by
  have hlhs :
      ∑ k ∈ Finset.range (2 * (t + 1) + 1), binomProb (t + 1) k * f k =
        (∑ k ∈ Finset.range (2 * t + 3), (1 / 4 : ℝ) * binomProb t k * f k) +
          (∑ k ∈ Finset.range (2 * t + 3),
            (1 / 2 : ℝ) * (if 1 ≤ k then binomProb t (k - 1) else 0) * f k) +
          (∑ k ∈ Finset.range (2 * t + 3),
            (1 / 4 : ℝ) * (if 2 ≤ k then binomProb t (k - 2) else 0) * f k) := by
    have h2 : 2 * (t + 1) + 1 = 2 * t + 3 := by ring
    rw [h2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [binomProb_succ]
    ring
  rw [hlhs]
  have hT1 :
      ∑ k ∈ Finset.range (2 * t + 3), (1 / 4 : ℝ) * binomProb t k * f k =
        ∑ k ∈ Finset.range (2 * t + 1), (1 / 4 : ℝ) * binomProb t k * f k := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    rw [binomProb_eq_zero_of_gt (by omega : 2 * t < 2 * t + 1),
        binomProb_eq_zero_of_gt (by omega : 2 * t < 2 * t + 2)]
    ring
  have hT2 :
      ∑ k ∈ Finset.range (2 * t + 3),
          (1 / 2 : ℝ) * (if 1 ≤ k then binomProb t (k - 1) else 0) * f k =
        ∑ k ∈ Finset.range (2 * t + 1), (1 / 2 : ℝ) * binomProb t k * f (k + 1) := by
    rw [Finset.sum_range_succ']
    simp only [show ¬ (1 : ℕ) ≤ 0 by omega, ↓reduceIte, mul_zero, zero_mul, add_zero]
    rw [Finset.sum_range_succ]
    have hzero : (if 1 ≤ 2 * t + 1 + 1 then binomProb t (2 * t + 1 + 1 - 1) else 0) = 0 := by
      simp only [show 1 ≤ 2 * t + 1 + 1 by omega, ↓reduceIte]
      exact binomProb_eq_zero_of_gt (by omega)
    rw [hzero, mul_zero, zero_mul, add_zero]
    apply Finset.sum_congr rfl
    intro k _
    have hge : 1 ≤ k + 1 := by omega
    have hsub : k + 1 - 1 = k := by omega
    simp only [hge, hsub, ↓reduceIte]
  have hT3 :
      ∑ k ∈ Finset.range (2 * t + 3),
          (1 / 4 : ℝ) * (if 2 ≤ k then binomProb t (k - 2) else 0) * f k =
        ∑ k ∈ Finset.range (2 * t + 1), (1 / 4 : ℝ) * binomProb t k * f (k + 2) := by
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [show ¬ 2 ≤ 0 by omega, show ¬ 2 ≤ 1 by omega, ↓reduceIte, mul_zero, zero_mul, add_zero]
    apply Finset.sum_congr rfl
    intro k _
    have hge : 2 ≤ k + 1 + 1 := by omega
    have hsub : k + 1 + 1 - 2 = k := by omega
    simp only [hge, hsub, ↓reduceIte]
  rw [hT1, hT2, hT3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- Exact Vandermonde convolution identity for `binomProb`. -/
theorem sum_binomProb_add (d₁ d₂ : ℕ) (f : ℕ → ℝ) :
    ∑ k₁ ∈ Finset.range (2 * d₁ + 1), binomProb d₁ k₁ *
      (∑ k₂ ∈ Finset.range (2 * d₂ + 1), binomProb d₂ k₂ * f (k₁ + k₂)) =
    ∑ r ∈ Finset.range (2 * (d₁ + d₂) + 1), binomProb (d₁ + d₂) r * f r := by
  induction d₂ generalizing f with
  | zero =>
    simp [binomProb]
  | succ d₂ ih =>
    have hstep :
        ∑ k₁ ∈ Finset.range (2 * d₁ + 1), binomProb d₁ k₁ *
          (∑ k₂ ∈ Finset.range (2 * (d₂ + 1) + 1), binomProb (d₂ + 1) k₂ * f (k₁ + k₂)) =
        ∑ k₁ ∈ Finset.range (2 * d₁ + 1), binomProb d₁ k₁ *
          (∑ k₂ ∈ Finset.range (2 * d₂ + 1), binomProb d₂ k₂ *
            ((1 / 4 : ℝ) * f (k₁ + k₂) + (1 / 2 : ℝ) * f (k₁ + k₂ + 1) +
              (1 / 4 : ℝ) * f (k₁ + k₂ + 2))) := by
      apply Finset.sum_congr rfl
      intro k₁ _
      congr 1
      simpa [Nat.add_assoc] using sum_binomProb_succ d₂ (fun k₂ => f (k₁ + k₂))
    rw [hstep, ih (fun r => (1 / 4 : ℝ) * f r + (1 / 2 : ℝ) * f (r + 1) + (1 / 4 : ℝ) * f (r + 2))]
    rw [← sum_binomProb_succ (d₁ + d₂) f]
    have heq : d₁ + (d₂ + 1) = d₁ + d₂ + 1 := by ring
    rw [heq]

/-- Exact identification of the upper tail of `binomProb t` with `TaoFourier.badProb t g`. -/
theorem sum_binomProb_tail_eq_badProb (t g : ℕ) :
    ∑ k ∈ (Finset.range (2 * t + 1)).filter (g ≤ ·), binomProb t k = badProb t g := by
  have hind : ∀ t g,
      ∑ k ∈ Finset.range (2 * t + 1), binomProb t k * (if g ≤ k then (1 : ℝ) else 0) = badProb t g := by
    intro t
    induction t with
    | zero =>
      intro g
      rw [Nat.mul_zero, zero_add, Finset.sum_range_one]
      simp only [binomProb, Nat.choose_self, pow_zero, Nat.cast_one, div_one, one_mul, badProb]
      by_cases hg : g = 0
      · subst hg; simp
      · have hnot : ¬ g ≤ 0 := by omega
        simp [hg, hnot]
    | succ t ih =>
      intro g
      rw [sum_binomProb_succ]
      have hrew :
          ∑ k ∈ Finset.range (2 * t + 1), binomProb t k *
              ((1 / 4 : ℝ) * (if g ≤ k then (1 : ℝ) else 0) +
                (1 / 2 : ℝ) * (if g ≤ k + 1 then (1 : ℝ) else 0) +
                (1 / 4 : ℝ) * (if g ≤ k + 2 then (1 : ℝ) else 0)) =
            (1 / 4 : ℝ) * (∑ k ∈ Finset.range (2 * t + 1), binomProb t k * (if g ≤ k then 1 else 0)) +
              (1 / 2 : ℝ) * (∑ k ∈ Finset.range (2 * t + 1), binomProb t k * (if g - 1 ≤ k then 1 else 0)) +
              (1 / 4 : ℝ) * (∑ k ∈ Finset.range (2 * t + 1), binomProb t k * (if g - 2 ≤ k then 1 else 0)) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
            ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro k _
        have h1 : (g ≤ k + 1) ↔ (g - 1 ≤ k) := by omega
        have h2 : (g ≤ k + 2) ↔ (g - 2 ≤ k) := by omega
        simp only [h1, h2]
        ring
      rw [hrew, ih g, ih (g - 1), ih (g - 2)]
      rfl
  rw [← hind t g, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro k _
  split_ifs <;> ring

/-- Pure-rational Chernoff bound in 9th-power form:
if `9 * t ≤ 8 * g`, then `(badProb t g)^9 ≤ (93 / 100)^g`. -/
theorem badProb_pow_nine_le {t g : ℕ} (h : 9 * t ≤ 8 * g) :
    (badProb t g) ^ 9 ≤ (93 / 100 : ℝ) ^ g := by
  have hnn : 0 ≤ badProb t g := by
    rw [← sum_binomProb_tail_eq_badProb]
    exact Finset.sum_nonneg (fun k _ => binomProb_nonneg t k)
  have h1 := badProb_le t g
  have h2 : (badProb t g) ^ 9 ≤ ((21 / 20 : ℝ) ^ (2 * t) * (10 / 11 : ℝ) ^ g) ^ 9 :=
    pow_le_pow_left₀ hnn h1 9
  have hbase : (21 / 20 : ℝ) ^ 16 * (10 / 11 : ℝ) ^ 9 ≤ 93 / 100 := by norm_num
  have h3 : ((21 / 20 : ℝ) ^ (2 * t) * (10 / 11 : ℝ) ^ g) ^ 9 ≤
      ((21 / 20 : ℝ) ^ 16 * (10 / 11 : ℝ) ^ 9) ^ g := by
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_pow, ← pow_mul, ← pow_mul, mul_comm g 9]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 21 / 20) (by omega))
      (pow_nonneg (by norm_num : (0 : ℝ) ≤ 10 / 11) (9 * g))
  exact le_trans (le_trans h2 h3) (pow_le_pow_left₀ (by positivity) hbase g)

/-- Elementary polynomial-times-exponential decay:
for any `B : ℕ`, `0 ≤ r < 1`, and `ε > 0`, `(m : ℝ)^B * r^m ≤ ε` for all sufficiently large `m`. -/
theorem exists_pow_mul_const_pow_le (B : ℕ) {r ε : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hε : 0 < ε) :
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m → (m : ℝ) ^ B * r ^ m ≤ ε := by
  have hlim : Filter.Tendsto (fun m : ℕ => (m : ℝ) ^ B * r ^ m) Filter.atTop (nhds 0) :=
    tendsto_pow_const_mul_const_pow_of_lt_one B hr0 hr1
  have hev := (Metric.tendsto_atTop.mp hlim) ε hε
  rcases hev with ⟨M, hM⟩
  refine ⟨M, fun m hm => ?_⟩
  have hd := hM m hm
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hd
  exact le_of_lt hd

end BinomialToolkit

/-!
## 2. Finite-Horizon 2-Step Walk & Exact Martingale Inequality
-/

/-- Projected shifted frequency at time step `t` and cumulative drop `k`:
`freqDrop m ξ₀ t k = castHom (inv2ModThreePow m ^ (2 * t) * ξ₀) ∈ ZMod (3^(m - k))`. -/
def freqDrop (m : ℕ) (ξ₀ : ZMod (3 ^ m)) (t k : ℕ) : ZMod (3 ^ (m - k)) :=
  ZMod.castHom (Nat.pow_dvd_pow 3 (Nat.sub_le m k)) (ZMod (3 ^ (m - k)))
    (inv2ModThreePow m ^ (2 * t) * ξ₀)

/-- Damped characteristic function norm at `(t, k)`: `1` on the boundary `m - k ≤ 1`,
and `‖syrCharFun (m - k) (freqDrop m ξ₀ t k)‖` for `m - k ≥ 2`. -/
noncomputable def valDrop (m : ℕ) (ξ₀ : ZMod (3 ^ m)) (t k : ℕ) : ℝ :=
  if m - k ≤ 1 then 1 else ‖syrCharFun (m - k) (freqDrop m ξ₀ t k)‖

/-- White-node predicate at `(t, k)`: height `m - k ≥ 2` and good angle at `(t + 1, k)`. -/
def isWhiteDrop (m : ℕ) (ξ₀ : ZMod (3 ^ m)) (t k : ℕ) : Prop :=
  2 ≤ m - k ∧ ¬ isSmallAngle (m - k) (freqDrop m ξ₀ (t + 1) k)

/-- Step probability weights `(1/4, 1/2, 1/4)` on `Fin 3`. -/
noncomputable def stepWeight (a : Fin 3) : ℝ :=
  if a.val = 1 then 1 / 2 else 1 / 4

/-- Product probability weight of a `P`-step path `s : Fin P → Fin 3`. -/
noncomputable def pathWeight {P : ℕ} (s : Fin P → Fin 3) : ℝ :=
  ∏ i : Fin P, stepWeight (s i)

/-- Cumulative drop after the first `j` steps of `s : Fin P → Fin 3`. -/
def prefixDrop {P : ℕ} (s : Fin P → Fin 3) (j : ℕ) : ℕ :=
  ∑ i : Fin P, if i.val < j then (s i).val else 0

/-- Multiplicative cosine damping factor accumulated along `s : Fin P → Fin 3` from `(t₀, k₀)`. -/
noncomputable def pathCost (m : ℕ) (ξ₀ : ZMod (3 ^ m)) (t₀ k₀ : ℕ) {P : ℕ}
    (s : Fin P → Fin 3) : ℝ :=
  ∏ i : Fin P,
    if isWhiteDrop m ξ₀ (t₀ + i.val) (k₀ + prefixDrop s i.val) ∧ (s i).val = 1 then
      Real.cos (Real.pi / 20)
    else 1

/-- Tilted martingale weight `gamma20^(-N_white) * pathCost` along `s : Fin P → Fin 3`. -/
noncomputable def martingaleWeight (m : ℕ) (ξ₀ : ZMod (3 ^ m)) (t₀ k₀ : ℕ) {P : ℕ}
    (s : Fin P → Fin 3) : ℝ :=
  ∏ i : Fin P,
    if isWhiteDrop m ξ₀ (t₀ + i.val) (k₀ + prefixDrop s i.val) then
      (if (s i).val = 1 then Real.cos (Real.pi / 20) else 1) / gamma20
    else 1

/-- Number of white nodes visited along `s : Fin P → Fin 3` starting from `(t₀, k₀)`. -/
noncomputable def whiteCount (m : ℕ) (ξ₀ : ZMod (3 ^ m)) (t₀ k₀ : ℕ) {P : ℕ}
    (s : Fin P → Fin 3) : ℕ :=
  (Finset.univ.filter (fun i : Fin P =>
    isWhiteDrop m ξ₀ (t₀ + i.val) (k₀ + prefixDrop s i.val))).card

section WalkAndMartingale

private theorem cos_pi_div_20_pos : 0 < Real.cos (Real.pi / 20) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

private theorem cos_pi_div_20_le_one : Real.cos (Real.pi / 20) ≤ 1 :=
  Real.cos_le_one _

private theorem castHom_three_comp {a b c : ℕ} (hcb : c ≤ b) (hba : b ≤ a) (x : ZMod (3 ^ a)) :
    ZMod.castHom (Nat.pow_dvd_pow 3 hcb) (ZMod (3 ^ c))
        (ZMod.castHom (Nat.pow_dvd_pow 3 hba) (ZMod (3 ^ b)) x) =
      ZMod.castHom (Nat.pow_dvd_pow 3 (le_trans hcb hba)) (ZMod (3 ^ c)) x := by
  change ((ZMod.castHom (Nat.pow_dvd_pow 3 hcb) (ZMod (3 ^ c))).comp
    (ZMod.castHom (Nat.pow_dvd_pow 3 hba) (ZMod (3 ^ b)))) x = _
  rw [ZMod.castHom_comp]

private theorem prod_le_one_of_mem_Icc {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) :
    ∏ i ∈ s, f i ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha0 : 0 ≤ f a := h0 a (Finset.mem_insert_self a s)
    have ha1 : f a ≤ 1 := h1 a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
    have hs1 : ∏ i ∈ s, f i ≤ 1 :=
      ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
         (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    nlinarith

theorem freqDrop_zero_zero (m : ℕ) (ξ₀ : ZMod (3 ^ m)) :
    freqDrop m ξ₀ 0 0 = ξ₀ := by
  unfold freqDrop
  simp

theorem freqDrop_four_mul (m : ℕ) (ξ₀ : ZMod (3 ^ m)) (t k : ℕ) :
    (4 : ZMod (3 ^ (m - k))) * freqDrop m ξ₀ (t + 1) k = freqDrop m ξ₀ t k := by
  unfold freqDrop
  have hcast4 : (4 : ZMod (3 ^ (m - k))) =
      ZMod.castHom (Nat.pow_dvd_pow 3 (Nat.sub_le m k)) (ZMod (3 ^ (m - k))) (4 : ZMod (3 ^ m)) :=
    (map_ofNat _ 4).symm
  rw [hcast4, ← map_mul]
  congr 1
  have h2 : 2 * (t + 1) = 2 + 2 * t := by ring
  rw [h2, pow_add]
  calc
    (4 : ZMod (3 ^ m)) * (inv2ModThreePow m ^ 2 * inv2ModThreePow m ^ (2 * t) * ξ₀)
        = (2 * inv2ModThreePow m) ^ 2 * (inv2ModThreePow m ^ (2 * t) * ξ₀) := by ring
    _ = inv2ModThreePow m ^ (2 * t) * ξ₀ := by rw [two_mul_inv2ModThreePow, one_pow, one_mul]

theorem projThree_freqDrop {m t k : ℕ} (ξ₀ : ZMod (3 ^ m)) (hk : k + 1 ≤ m) :
    projThree (m - (k + 1)) (ZMod.castHom
        (Nat.pow_dvd_pow 3 (by omega : m - (k + 1) + 1 ≤ m - k))
        (ZMod (3 ^ (m - (k + 1) + 1))) (freqDrop m ξ₀ t k)) =
      freqDrop m ξ₀ t (k + 1) := by
  unfold projThree freqDrop
  rw [castHom_three_comp (by omega) (by omega), castHom_three_comp (by omega) (Nat.sub_le m k)]

theorem freqDrop_castHom {m t k₁ k₂ : ℕ} (ξ₀ : ZMod (3 ^ m)) (hle : k₁ ≤ k₂) :
    ZMod.castHom (Nat.pow_dvd_pow 3 (by omega : m - k₂ ≤ m - k₁)) (ZMod (3 ^ (m - k₂)))
        (freqDrop m ξ₀ t k₁) =
      freqDrop m ξ₀ t k₂ := by
  unfold freqDrop
  exact castHom_three_comp (by omega) (Nat.sub_le m k₁) _

theorem not_three_dvd_freqDrop {m t k : ℕ} {ξ₀ : ZMod (3 ^ m)}
    (hξ : ¬ ((3 : ZMod (3 ^ m)) ∣ ξ₀)) (hk : k + 1 ≤ m) :
    ¬ ((3 : ZMod (3 ^ (m - k))) ∣ freqDrop m ξ₀ t k) := by
  have hpow : ∀ n : ℕ, ¬ ((3 : ZMod (3 ^ m)) ∣ inv2ModThreePow m ^ n * ξ₀) := by
    intro n
    induction n with
    | zero => simpa using hξ
    | succ n ih =>
      rw [pow_succ', mul_assoc]
      exact not_three_dvd_mul_inv2 (by omega) ih
  have htop := hpow (2 * t)
  have hdown : ∀ (d r : ℕ) (hrm : r + d = m), 1 ≤ r →
      ¬ ((3 : ZMod (3 ^ r)) ∣
          ZMod.castHom (Nat.pow_dvd_pow 3 (by omega : r ≤ m)) (ZMod (3 ^ r))
            (inv2ModThreePow m ^ (2 * t) * ξ₀)) := by
    intro d
    induction d with
    | zero =>
      intro r hrm _
      have hr : r = m := by omega
      subst hr
      simpa using htop
    | succ d ih =>
      intro r hrm hr
      have hprev := ih (r + 1) (by omega) (by omega)
      have hstep := not_three_dvd_projThree (m := r) hr hprev
      unfold projThree at hstep
      rw [castHom_three_comp (Nat.le_succ r) (by omega)] at hstep
      exact hstep
  exact hdown k (m - k) (by omega) (by omega)

theorem valDrop_nonneg (m : ℕ) (ξ₀ : ZMod (3 ^ m)) (t k : ℕ) :
    0 ≤ valDrop m ξ₀ t k := by
  unfold valDrop
  split_ifs
  · norm_num
  · exact norm_nonneg _

theorem valDrop_le_one (m : ℕ) (ξ₀ : ZMod (3 ^ m)) (t k : ℕ) :
    valDrop m ξ₀ t k ≤ 1 := by
  unfold valDrop
  split_ifs
  · exact le_rfl
  · exact norm_syrCharFun_le_one _ _

/-- Exact one-step damped recurrence for `valDrop` at EVERY `(t, k)`. -/
theorem valDrop_step_le (m : ℕ) (ξ₀ : ZMod (3 ^ m)) (t k : ℕ) :
    valDrop m ξ₀ t k ≤
      (1 / 4 : ℝ) * valDrop m ξ₀ (t + 1) k +
        (1 / 2 : ℝ) * (if isWhiteDrop m ξ₀ t k then Real.cos (Real.pi / 20) else 1) *
          valDrop m ξ₀ (t + 1) (k + 1) +
        (1 / 4 : ℝ) * valDrop m ξ₀ (t + 1) (k + 2) := by
  by_cases hbd : m - k ≤ 1
  · have hbd1 : m - (k + 1) ≤ 1 := by omega
    have hbd2 : m - (k + 2) ≤ 1 := by omega
    have hnotw : ¬ isWhiteDrop m ξ₀ t k := by unfold isWhiteDrop; omega
    simp only [valDrop, hbd, hbd1, hbd2, hnotw, ↓reduceIte]
    ring_nf
    exact le_rfl
  · have hge2 : 2 ≤ m - k := by omega
    have hval0 : valDrop m ξ₀ t k = ‖syrCharFun (m - k) (freqDrop m ξ₀ t k)‖ := by
      unfold valDrop; simp [hbd]
    rw [hval0]
    let η : ZMod (3 ^ (m - k)) := freqDrop m ξ₀ (t + 1) k
    have h4η : 4 * η = freqDrop m ξ₀ t k := freqDrop_four_mul m ξ₀ t k
    have hexp := norm_syrCharFun_four_mul_le (m - k) η
    rw [h4η] at hexp
    have h0 : ‖syrCharFun (m - k) η‖ ≤ valDrop m ξ₀ (t + 1) k := by
      unfold valDrop; simp [hbd, η]
    have hcast_norm : ∀ (a b : ℕ) (hab : a = b) (x : ZMod (3 ^ a)),
        ‖syrCharFun a x‖ =
          ‖syrCharFun b (ZMod.castHom (Nat.pow_dvd_pow 3 (le_of_eq hab.symm)) (ZMod (3 ^ b)) x)‖ := by
      intro a b hab x; subst hab; simp
    have h1 : ‖syrCharFun (m - k) (3 * η)‖ ≤ valDrop m ξ₀ (t + 1) (k + 1) := by
      have h3m : ‖syrCharFun (m - k) (3 * η)‖ =
          ‖syrCharFun (m - (k + 1)) (freqDrop m ξ₀ (t + 1) (k + 1))‖ := by
        rw [hcast_norm (m - k) (m - (k + 1) + 1) (by omega) (3 * η)]
        have hmul3 :
            ZMod.castHom (Nat.pow_dvd_pow 3 (by omega : m - (k + 1) + 1 ≤ m - k))
                (ZMod (3 ^ (m - (k + 1) + 1))) (3 * η) =
              3 * ZMod.castHom (Nat.pow_dvd_pow 3 (by omega : m - (k + 1) + 1 ≤ m - k))
                (ZMod (3 ^ (m - (k + 1) + 1))) η := by
          rw [map_mul, map_ofNat]
        rw [hmul3, syrCharFun_three_mul]
        congr 2
        exact projThree_freqDrop ξ₀ (by omega)
      rw [h3m]
      unfold valDrop
      split_ifs
      · exact norm_syrCharFun_le_one _ _
      · exact le_rfl
    have h2 : ‖syrCharFun (m - k) (9 * η)‖ ≤ valDrop m ξ₀ (t + 1) (k + 2) := by
      have h9m : ‖syrCharFun (m - k) (9 * η)‖ =
          ‖syrCharFun (m - (k + 2)) (freqDrop m ξ₀ (t + 1) (k + 2))‖ := by
        rw [hcast_norm (m - k) (m - (k + 2) + 1 + 1) (by omega) (9 * η)]
        have hmul9 :
            ZMod.castHom (Nat.pow_dvd_pow 3 (by omega : m - (k + 2) + 1 + 1 ≤ m - k))
                (ZMod (3 ^ (m - (k + 2) + 1 + 1))) (9 * η) =
              3 * (3 * ZMod.castHom (Nat.pow_dvd_pow 3 (by omega : m - (k + 2) + 1 + 1 ≤ m - k))
                (ZMod (3 ^ (m - (k + 2) + 1 + 1))) η) := by
          have h9 : (9 : ZMod (3 ^ (m - k))) * η = 3 * (3 * η) := by ring
          rw [h9, map_mul, map_mul, map_ofNat]
        rw [hmul9, syrCharFun_three_mul, map_mul, map_ofNat, syrCharFun_three_mul]
        congr 2
        unfold projThree η
        rw [castHom_three_comp (by omega) (by omega), castHom_three_comp (by omega) (by omega)]
        unfold freqDrop
        exact castHom_three_comp (by omega) (Nat.sub_le m k) _
      rw [h9m]
      unfold valDrop
      split_ifs
      · exact norm_syrCharFun_le_one _ _
      · exact le_rfl
    have hcos : |Real.cos (Real.pi * (η.val : ℝ) / ((3 ^ (m - k) : ℕ) : ℝ))| ≤
        if isWhiteDrop m ξ₀ t k then Real.cos (Real.pi / 20) else 1 := by
      split_ifs with hw
      · exact abs_cos_le_of_not_isSmallAngle (by omega) hw.2
      · exact Real.abs_cos_le_one _
    have hcos_nn : 0 ≤ if isWhiteDrop m ξ₀ t k then Real.cos (Real.pi / 20) else 1 := by
      split_ifs
      · exact le_of_lt cos_pi_div_20_pos
      · norm_num
    have hmid :
        |Real.cos (Real.pi * (η.val : ℝ) / ((3 ^ (m - k) : ℕ) : ℝ))| *
            ‖syrCharFun (m - k) (3 * η)‖ ≤
          (if isWhiteDrop m ξ₀ t k then Real.cos (Real.pi / 20) else 1) *
            valDrop m ξ₀ (t + 1) (k + 1) :=
      mul_le_mul hcos h1 (norm_nonneg _) hcos_nn
    linarith

/-- Plain (undamped) one-step recurrence for `valDrop`. -/
theorem valDrop_step_le_plain (m : ℕ) (ξ₀ : ZMod (3 ^ m)) (t k : ℕ) :
    valDrop m ξ₀ t k ≤
      (1 / 4 : ℝ) * valDrop m ξ₀ (t + 1) k +
        (1 / 2 : ℝ) * valDrop m ξ₀ (t + 1) (k + 1) +
        (1 / 4 : ℝ) * valDrop m ξ₀ (t + 1) (k + 2) := by
  have h1 := valDrop_step_le m ξ₀ t k
  have hc : (if isWhiteDrop m ξ₀ t k then Real.cos (Real.pi / 20) else 1) ≤ 1 := by
    split_ifs
    · exact cos_pi_div_20_le_one
    · exact le_rfl
  have hmid :
      (if isWhiteDrop m ξ₀ t k then Real.cos (Real.pi / 20) else 1) *
          valDrop m ξ₀ (t + 1) (k + 1) ≤
        1 * valDrop m ξ₀ (t + 1) (k + 1) :=
    mul_le_mul_of_nonneg_right hc (valDrop_nonneg m ξ₀ (t + 1) (k + 1))
  linarith

/-- Exact 1D binomial unrolling of `valDrop` over `T` steps. -/
theorem valDrop_le_binom_sum (m : ℕ) (ξ₀ : ZMod (3 ^ m)) (t₀ k₀ T : ℕ) :
    valDrop m ξ₀ t₀ k₀ ≤
      ∑ k ∈ Finset.range (2 * T + 1), binomProb T k * valDrop m ξ₀ (t₀ + T) (k₀ + k) := by
  induction T with
  | zero =>
    simp [binomProb]
  | succ T ih =>
    refine le_trans ih ?_
    have hstep :
        ∑ k ∈ Finset.range (2 * T + 1), binomProb T k * valDrop m ξ₀ (t₀ + T) (k₀ + k) ≤
          ∑ k ∈ Finset.range (2 * T + 1), binomProb T k *
            ((1 / 4 : ℝ) * valDrop m ξ₀ (t₀ + (T + 1)) (k₀ + k) +
              (1 / 2 : ℝ) * valDrop m ξ₀ (t₀ + (T + 1)) (k₀ + (k + 1)) +
              (1 / 4 : ℝ) * valDrop m ξ₀ (t₀ + (T + 1)) (k₀ + (k + 2))) := by
      apply Finset.sum_le_sum
      intro k _
      apply mul_le_mul_of_nonneg_left _ (binomProb_nonneg T k)
      simpa [Nat.add_assoc] using valDrop_step_le_plain m ξ₀ (t₀ + T) (k₀ + k)
    exact le_trans hstep
      (le_of_eq (sum_binomProb_succ T (fun k => valDrop m ξ₀ (t₀ + (T + 1)) (k₀ + k))).symm)

/-! ### `Fin P → Fin 3` Walk Algebra and Exact Martingale Identity -/

theorem stepWeight_pos (a : Fin 3) : 0 < stepWeight a := by
  unfold stepWeight; split_ifs <;> norm_num

theorem pathWeight_nonneg {P : ℕ} (s : Fin P → Fin 3) : 0 ≤ pathWeight s :=
  Finset.prod_nonneg (fun i _ => le_of_lt (stepWeight_pos (s i)))

theorem sum_walk_succ {P : ℕ} (F : (Fin (P + 1) → Fin 3) → ℝ) :
    ∑ s : Fin (P + 1) → Fin 3, F s =
      (∑ s : Fin P → Fin 3, F (Fin.cons 0 s)) +
        (∑ s : Fin P → Fin 3, F (Fin.cons 1 s)) +
        (∑ s : Fin P → Fin 3, F (Fin.cons 2 s)) := by
  let e : Fin 3 × (Fin P → Fin 3) ≃ (Fin (P + 1) → Fin 3) :=
    (Fin.consEquiv (fun _ : Fin (P + 1) => Fin 3))
  rw [← Fintype.sum_equiv e (fun p => F (e p)) F (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  simpa [e, Fin.consEquiv] using
    Fin.sum_univ_three (fun a : Fin 3 => ∑ s : Fin P → Fin 3, F (Fin.cons a s))

theorem pathWeight_cons {P : ℕ} (a : Fin 3) (s : Fin P → Fin 3) :
    pathWeight (Fin.cons a s) = stepWeight a * pathWeight s := by
  unfold pathWeight
  rw [Fin.prod_univ_succ]
  simp

theorem prefixDrop_cons_zero {P : ℕ} (a : Fin 3) (s : Fin P → Fin 3) :
    prefixDrop (Fin.cons a s) 0 = 0 := by
  unfold prefixDrop
  simp

theorem prefixDrop_cons_succ {P : ℕ} (a : Fin 3) (s : Fin P → Fin 3) (j : ℕ) :
    prefixDrop (Fin.cons a s) (j + 1) = a.val + prefixDrop s j := by
  unfold prefixDrop
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.val_zero, Nat.zero_lt_succ, ↓reduceIte, Fin.cons_succ, Fin.val_succ]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have hiff : (i.val + 1 < j + 1) ↔ (i.val < j) := by omega
  simp only [hiff]

theorem prefixDrop_zero {P : ℕ} (s : Fin P → Fin 3) : prefixDrop s 0 = 0 := by
  unfold prefixDrop; simp

theorem prefixDrop_mono {P : ℕ} (s : Fin P → Fin 3) {j₁ j₂ : ℕ} (h : j₁ ≤ j₂) :
    prefixDrop s j₁ ≤ prefixDrop s j₂ := by
  unfold prefixDrop
  apply Finset.sum_le_sum
  intro i _
  split_ifs <;> omega

theorem prefixDrop_succ_eq {P : ℕ} (s : Fin P → Fin 3) (i : Fin P) :
    prefixDrop s (i.val + 1) = prefixDrop s i.val + (s i).val := by
  unfold prefixDrop
  have hsplit :
      ∑ j : Fin P, (if j.val < i.val + 1 then (s j).val else 0) =
        ∑ j : Fin P, ((if j.val < i.val then (s j).val else 0) +
          (if j = i then (s j).val else 0)) := by
    apply Finset.sum_congr rfl
    intro j _
    by_cases hji : j = i
    · subst hji; simp
    · have hne : j.val ≠ i.val := fun h => hji (Fin.ext h)
      have hiff : (j.val < i.val + 1) ↔ (j.val < i.val) := by omega
      simp [hji, hiff]
  rw [hsplit, Finset.sum_add_distrib]
  simp

theorem prefixDrop_le_two_mul {P : ℕ} (s : Fin P → Fin 3) (j : ℕ) :
    prefixDrop s j ≤ 2 * j := by
  induction P generalizing j with
  | zero =>
    simp [prefixDrop]
  | succ P ih =>
    cases j with
    | zero => rw [prefixDrop_zero]
    | succ j =>
      have hs : s = Fin.cons (s 0) (Fin.tail s) := (Fin.cons_self_tail s).symm
      rw [hs, prefixDrop_cons_succ]
      have h0 : (s 0).val ≤ 2 := by omega
      have h1 := ih (Fin.tail s) j
      omega

theorem sum_pathWeight_eq_one (P : ℕ) : ∑ s : Fin P → Fin 3, pathWeight s = 1 := by
  induction P with
  | zero =>
    rw [Fintype.sum_unique]
    simp [pathWeight]
  | succ P ih =>
    rw [sum_walk_succ]
    simp only [pathWeight_cons, ← Finset.mul_sum, ih, mul_one, stepWeight]
    norm_num

theorem pathCost_nonneg (m : ℕ) (ξ₀ : ZMod (3 ^ m)) (t₀ k₀ : ℕ) {P : ℕ}
    (s : Fin P → Fin 3) : 0 ≤ pathCost m ξ₀ t₀ k₀ s := by
  unfold pathCost
  apply Finset.prod_nonneg
  intro i _
  split_ifs
  · exact le_of_lt cos_pi_div_20_pos
  · norm_num

theorem pathCost_le_one (m : ℕ) (ξ₀ : ZMod (3 ^ m)) (t₀ k₀ : ℕ) {P : ℕ}
    (s : Fin P → Fin 3) : pathCost m ξ₀ t₀ k₀ s ≤ 1 := by
  unfold pathCost
  apply prod_le_one_of_mem_Icc
  · intro i _; split_ifs; exact le_of_lt cos_pi_div_20_pos; norm_num
  · intro i _; split_ifs; exact cos_pi_div_20_le_one; exact le_rfl

theorem martingaleWeight_nonneg (m : ℕ) (ξ₀ : ZMod (3 ^ m)) (t₀ k₀ : ℕ) {P : ℕ}
    (s : Fin P → Fin 3) : 0 ≤ martingaleWeight m ξ₀ t₀ k₀ s := by
  unfold martingaleWeight
  apply Finset.prod_nonneg
  intro i _
  split_ifs
  · exact div_nonneg (le_of_lt cos_pi_div_20_pos) (le_of_lt gamma20_pos)
  · exact div_nonneg zero_le_one (le_of_lt gamma20_pos)
  · norm_num

theorem pathCost_cons (m : ℕ) (ξ₀ : ZMod (3 ^ m)) (t₀ k₀ : ℕ) {P : ℕ}
    (a : Fin 3) (s : Fin P → Fin 3) :
    pathCost m ξ₀ t₀ k₀ (Fin.cons a s) =
      (if isWhiteDrop m ξ₀ t₀ k₀ ∧ a.val = 1 then Real.cos (Real.pi / 20) else 1) *
        pathCost m ξ₀ (t₀ + 1) (k₀ + a.val) s := by
  unfold pathCost
  rw [Fin.prod_univ_succ]
  simp only [Fin.val_zero, add_zero, prefixDrop_cons_zero, Fin.cons_zero, Fin.val_succ,
    prefixDrop_cons_succ, Fin.cons_succ]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  have ht : t₀ + (i.val + 1) = t₀ + 1 + i.val := by omega
  have hk : k₀ + (a.val + prefixDrop s i.val) = k₀ + a.val + prefixDrop s i.val := by omega
  rw [ht, hk]

theorem martingaleWeight_cons (m : ℕ) (ξ₀ : ZMod (3 ^ m)) (t₀ k₀ : ℕ) {P : ℕ}
    (a : Fin 3) (s : Fin P → Fin 3) :
    martingaleWeight m ξ₀ t₀ k₀ (Fin.cons a s) =
      (if isWhiteDrop m ξ₀ t₀ k₀ then
          (if a.val = 1 then Real.cos (Real.pi / 20) else 1) / gamma20
        else 1) *
        martingaleWeight m ξ₀ (t₀ + 1) (k₀ + a.val) s := by
  unfold martingaleWeight
  rw [Fin.prod_univ_succ]
  simp only [Fin.val_zero, add_zero, prefixDrop_cons_zero, Fin.cons_zero, Fin.val_succ,
    prefixDrop_cons_succ, Fin.cons_succ]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  have ht : t₀ + (i.val + 1) = t₀ + 1 + i.val := by omega
  have hk : k₀ + (a.val + prefixDrop s i.val) = k₀ + a.val + prefixDrop s i.val := by omega
  rw [ht, hk]

/-- Exact factorization: `pathCost = gamma20 ^ whiteCount * martingaleWeight`. -/
theorem pathCost_eq_gamma_pow_mul_martingaleWeight (m : ℕ) (ξ₀ : ZMod (3 ^ m)) (t₀ k₀ : ℕ)
    {P : ℕ} (s : Fin P → Fin 3) :
    pathCost m ξ₀ t₀ k₀ s =
      gamma20 ^ whiteCount m ξ₀ t₀ k₀ s * martingaleWeight m ξ₀ t₀ k₀ s := by
  unfold pathCost martingaleWeight whiteCount
  have hg : gamma20 ≠ 0 := ne_of_gt gamma20_pos
  have hpow :
      gamma20 ^ (Finset.univ.filter (fun i : Fin P =>
          isWhiteDrop m ξ₀ (t₀ + i.val) (k₀ + prefixDrop s i.val))).card =
        ∏ i : Fin P,
          if isWhiteDrop m ξ₀ (t₀ + i.val) (k₀ + prefixDrop s i.val) then gamma20 else 1 := by
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  rw [hpow, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hw : isWhiteDrop m ξ₀ (t₀ + i.val) (k₀ + prefixDrop s i.val)
  · by_cases h1 : (s i).val = 1
    · simp only [hw, h1, and_self, ↓reduceIte]
      field_simp
    · simp only [hw, h1, and_false, ↓reduceIte]
      field_simp
  · simp [hw]

/-- Exact `P`-step walk unrolling of `valDrop` keeping all cosine factors. -/
theorem valDrop_le_walk_sum (m : ℕ) (ξ₀ : ZMod (3 ^ m)) (P : ℕ) :
    ∀ t₀ k₀ : ℕ,
      valDrop m ξ₀ t₀ k₀ ≤
        ∑ s : Fin P → Fin 3,
          pathWeight s * pathCost m ξ₀ t₀ k₀ s * valDrop m ξ₀ (t₀ + P) (k₀ + prefixDrop s P) := by
  induction P with
  | zero =>
    intro t₀ k₀
    rw [Fintype.sum_unique]
    simp [pathWeight, pathCost, prefixDrop]
  | succ P ih =>
    intro t₀ k₀
    rw [sum_walk_succ]
    have h0 :
        ∑ s : Fin P → Fin 3,
            pathWeight (Fin.cons 0 s) * pathCost m ξ₀ t₀ k₀ (Fin.cons 0 s) *
              valDrop m ξ₀ (t₀ + (P + 1)) (k₀ + prefixDrop (Fin.cons 0 s) (P + 1)) =
          (1 / 4 : ℝ) * ∑ s : Fin P → Fin 3,
            pathWeight s * pathCost m ξ₀ (t₀ + 1) k₀ s *
              valDrop m ξ₀ (t₀ + 1 + P) (k₀ + prefixDrop s P) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      rw [pathWeight_cons, pathCost_cons, prefixDrop_cons_succ]
      simp only [Fin.val_zero, zero_ne_one, and_false, ↓reduceIte, add_zero, zero_add, stepWeight]
      have ht : t₀ + (P + 1) = t₀ + 1 + P := by omega
      rw [ht]; ring
    have h1 :
        ∑ s : Fin P → Fin 3,
            pathWeight (Fin.cons 1 s) * pathCost m ξ₀ t₀ k₀ (Fin.cons 1 s) *
              valDrop m ξ₀ (t₀ + (P + 1)) (k₀ + prefixDrop (Fin.cons 1 s) (P + 1)) =
          (1 / 2 : ℝ) * (if isWhiteDrop m ξ₀ t₀ k₀ then Real.cos (Real.pi / 20) else 1) *
            ∑ s : Fin P → Fin 3,
              pathWeight s * pathCost m ξ₀ (t₀ + 1) (k₀ + 1) s *
                valDrop m ξ₀ (t₀ + 1 + P) (k₀ + 1 + prefixDrop s P) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      rw [pathWeight_cons, pathCost_cons, prefixDrop_cons_succ]
      simp only [Fin.val_one, and_true, ↓reduceIte, stepWeight]
      have ht : t₀ + (P + 1) = t₀ + 1 + P := by omega
      have hk : k₀ + (1 + prefixDrop s P) = k₀ + 1 + prefixDrop s P := by omega
      rw [ht, hk]; ring
    have h2 :
        ∑ s : Fin P → Fin 3,
            pathWeight (Fin.cons 2 s) * pathCost m ξ₀ t₀ k₀ (Fin.cons 2 s) *
              valDrop m ξ₀ (t₀ + (P + 1)) (k₀ + prefixDrop (Fin.cons 2 s) (P + 1)) =
          (1 / 4 : ℝ) * ∑ s : Fin P → Fin 3,
            pathWeight s * pathCost m ξ₀ (t₀ + 1) (k₀ + 2) s *
              valDrop m ξ₀ (t₀ + 1 + P) (k₀ + 2 + prefixDrop s P) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      rw [pathWeight_cons, pathCost_cons, prefixDrop_cons_succ]
      have h2v : (2 : Fin 3).val = 2 := rfl
      simp only [h2v, show (2 : ℕ) ≠ 1 by omega, and_false, ↓reduceIte, stepWeight]
      have ht : t₀ + (P + 1) = t₀ + 1 + P := by omega
      have hk : k₀ + (2 + prefixDrop s P) = k₀ + 2 + prefixDrop s P := by omega
      rw [ht, hk]; ring
    rw [h0, h1, h2]
    have hstep := valDrop_step_le m ξ₀ t₀ k₀
    have hc_nn : 0 ≤ if isWhiteDrop m ξ₀ t₀ k₀ then Real.cos (Real.pi / 20) else 1 := by
      split_ifs; exact le_of_lt cos_pi_div_20_pos; norm_num
    have hi0 := ih (t₀ + 1) k₀
    have hi1 := ih (t₀ + 1) (k₀ + 1)
    have hi2 := ih (t₀ + 1) (k₀ + 2)
    have hmid := mul_le_mul_of_nonneg_left hi1 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) hc_nn)
    linarith

/-- **Exact Martingale Identity**: `E[gamma20^(-N_white) * pathCost] = 1` for every `(t₀, k₀, P)`. -/
theorem sum_pathWeight_mul_martingaleWeight (m : ℕ) (ξ₀ : ZMod (3 ^ m)) (P : ℕ) :
    ∀ t₀ k₀ : ℕ,
      ∑ s : Fin P → Fin 3, pathWeight s * martingaleWeight m ξ₀ t₀ k₀ s = 1 := by
  induction P with
  | zero =>
    intro t₀ k₀
    rw [Fintype.sum_unique]
    simp [pathWeight, martingaleWeight]
  | succ P ih =>
    intro t₀ k₀
    rw [sum_walk_succ]
    have h0 :
        ∑ s : Fin P → Fin 3,
            pathWeight (Fin.cons 0 s) * martingaleWeight m ξ₀ t₀ k₀ (Fin.cons 0 s) =
          (1 / 4 : ℝ) * (if isWhiteDrop m ξ₀ t₀ k₀ then 1 / gamma20 else 1) := by
      have hfactor : ∀ s : Fin P → Fin 3,
          pathWeight (Fin.cons 0 s) * martingaleWeight m ξ₀ t₀ k₀ (Fin.cons 0 s) =
            ((1 / 4 : ℝ) * (if isWhiteDrop m ξ₀ t₀ k₀ then 1 / gamma20 else 1)) *
              (pathWeight s * martingaleWeight m ξ₀ (t₀ + 1) k₀ s) := by
        intro s
        rw [pathWeight_cons, martingaleWeight_cons]
        simp only [Fin.val_zero, zero_ne_one, ↓reduceIte, add_zero, stepWeight]
        ring
      simp_rw [hfactor, ← Finset.mul_sum, ih (t₀ + 1) k₀, mul_one]
    have h1 :
        ∑ s : Fin P → Fin 3,
            pathWeight (Fin.cons 1 s) * martingaleWeight m ξ₀ t₀ k₀ (Fin.cons 1 s) =
          (1 / 2 : ℝ) *
            (if isWhiteDrop m ξ₀ t₀ k₀ then Real.cos (Real.pi / 20) / gamma20 else 1) := by
      have hfactor : ∀ s : Fin P → Fin 3,
          pathWeight (Fin.cons 1 s) * martingaleWeight m ξ₀ t₀ k₀ (Fin.cons 1 s) =
            ((1 / 2 : ℝ) *
                (if isWhiteDrop m ξ₀ t₀ k₀ then Real.cos (Real.pi / 20) / gamma20 else 1)) *
              (pathWeight s * martingaleWeight m ξ₀ (t₀ + 1) (k₀ + 1) s) := by
        intro s
        rw [pathWeight_cons, martingaleWeight_cons]
        simp only [Fin.val_one, ↓reduceIte, stepWeight]
        ring
      simp_rw [hfactor, ← Finset.mul_sum, ih (t₀ + 1) (k₀ + 1), mul_one]
    have h2 :
        ∑ s : Fin P → Fin 3,
            pathWeight (Fin.cons 2 s) * martingaleWeight m ξ₀ t₀ k₀ (Fin.cons 2 s) =
          (1 / 4 : ℝ) * (if isWhiteDrop m ξ₀ t₀ k₀ then 1 / gamma20 else 1) := by
      have hfactor : ∀ s : Fin P → Fin 3,
          pathWeight (Fin.cons 2 s) * martingaleWeight m ξ₀ t₀ k₀ (Fin.cons 2 s) =
            ((1 / 4 : ℝ) * (if isWhiteDrop m ξ₀ t₀ k₀ then 1 / gamma20 else 1)) *
              (pathWeight s * martingaleWeight m ξ₀ (t₀ + 1) (k₀ + 2) s) := by
        intro s
        rw [pathWeight_cons, martingaleWeight_cons]
        have h2v : (2 : Fin 3).val = 2 := rfl
        simp only [h2v, show (2 : ℕ) ≠ 1 by omega, ↓reduceIte, stepWeight]
        ring
      simp_rw [hfactor, ← Finset.mul_sum, ih (t₀ + 1) (k₀ + 2), mul_one]
    rw [h0, h1, h2]
    by_cases hw : isWhiteDrop m ξ₀ t₀ k₀
    · simp only [hw, ↓reduceIte]
      have hcomb :
          (1 / 4 : ℝ) * (1 / gamma20) + (1 / 2 : ℝ) * (Real.cos (Real.pi / 20) / gamma20) +
              (1 / 4 : ℝ) * (1 / gamma20) =
            ((1 + Real.cos (Real.pi / 20)) / 2) / gamma20 := by ring
      rw [hcomb]
      exact div_self (ne_of_gt gamma20_pos)
    · simp only [hw, ↓reduceIte]
      ring

/-- **Exact Martingale Tail Bound**: for ANY event `Q` on `Fin P → Fin 3` and ANY `L : ℕ`,
`∑_{s ∈ Q} pathWeight s * pathCost s ≤ gamma20^L + ∑_{s ∈ Q ∧ whiteCount s < L} pathWeight s`. -/
theorem sum_pathCost_le_gamma_pow_add (m : ℕ) (ξ₀ : ZMod (3 ^ m)) (t₀ k₀ L : ℕ) {P : ℕ}
    (Q : (Fin P → Fin 3) → Prop) :
    ∑ s ∈ Finset.univ.filter Q, pathWeight s * pathCost m ξ₀ t₀ k₀ s ≤
      gamma20 ^ L +
        ∑ s ∈ Finset.univ.filter (fun s => Q s ∧ whiteCount m ξ₀ t₀ k₀ s < L), pathWeight s := by
  have hsplit :
      ∑ s ∈ Finset.univ.filter Q, pathWeight s * pathCost m ξ₀ t₀ k₀ s =
        (∑ s ∈ (Finset.univ.filter Q).filter (fun s => L ≤ whiteCount m ξ₀ t₀ k₀ s),
            pathWeight s * pathCost m ξ₀ t₀ k₀ s) +
          (∑ s ∈ (Finset.univ.filter Q).filter (fun s => ¬ L ≤ whiteCount m ξ₀ t₀ k₀ s),
            pathWeight s * pathCost m ξ₀ t₀ k₀ s) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  rw [hsplit]
  have hhi :
      ∑ s ∈ (Finset.univ.filter Q).filter (fun s => L ≤ whiteCount m ξ₀ t₀ k₀ s),
          pathWeight s * pathCost m ξ₀ t₀ k₀ s ≤ gamma20 ^ L := by
    calc
      ∑ s ∈ (Finset.univ.filter Q).filter (fun s => L ≤ whiteCount m ξ₀ t₀ k₀ s),
          pathWeight s * pathCost m ξ₀ t₀ k₀ s
          ≤ ∑ s ∈ (Finset.univ.filter Q).filter (fun s => L ≤ whiteCount m ξ₀ t₀ k₀ s),
              gamma20 ^ L * (pathWeight s * martingaleWeight m ξ₀ t₀ k₀ s) := by
            apply Finset.sum_le_sum
            intro s hs
            rw [Finset.mem_filter] at hs
            rw [pathCost_eq_gamma_pow_mul_martingaleWeight]
            have hpow : gamma20 ^ whiteCount m ξ₀ t₀ k₀ s ≤ gamma20 ^ L :=
              pow_le_pow_of_le_one (le_of_lt gamma20_pos) (le_of_lt gamma20_lt_one) hs.2
            have hmw : 0 ≤ pathWeight s * martingaleWeight m ξ₀ t₀ k₀ s :=
              mul_nonneg (pathWeight_nonneg s) (martingaleWeight_nonneg m ξ₀ t₀ k₀ s)
            calc
              pathWeight s * (gamma20 ^ whiteCount m ξ₀ t₀ k₀ s * martingaleWeight m ξ₀ t₀ k₀ s)
                  = gamma20 ^ whiteCount m ξ₀ t₀ k₀ s * (pathWeight s * martingaleWeight m ξ₀ t₀ k₀ s) := by
                    ring
              _ ≤ gamma20 ^ L * (pathWeight s * martingaleWeight m ξ₀ t₀ k₀ s) :=
                    mul_le_mul_of_nonneg_right hpow hmw
      _ = gamma20 ^ L *
            ∑ s ∈ (Finset.univ.filter Q).filter (fun s => L ≤ whiteCount m ξ₀ t₀ k₀ s),
              pathWeight s * martingaleWeight m ξ₀ t₀ k₀ s := by rw [← Finset.mul_sum]
      _ ≤ gamma20 ^ L *
            ∑ s : Fin P → Fin 3, pathWeight s * martingaleWeight m ξ₀ t₀ k₀ s := by
            apply mul_le_mul_of_nonneg_left _ (pow_nonneg (le_of_lt gamma20_pos) L)
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              (fun s _ _ => mul_nonneg (pathWeight_nonneg s) (martingaleWeight_nonneg m ξ₀ t₀ k₀ s))
      _ = gamma20 ^ L := by rw [sum_pathWeight_mul_martingaleWeight, mul_one]
  have hlo :
      ∑ s ∈ (Finset.univ.filter Q).filter (fun s => ¬ L ≤ whiteCount m ξ₀ t₀ k₀ s),
          pathWeight s * pathCost m ξ₀ t₀ k₀ s ≤
        ∑ s ∈ Finset.univ.filter (fun s => Q s ∧ whiteCount m ξ₀ t₀ k₀ s < L), pathWeight s := by
    have hfilt : (Finset.univ.filter Q).filter (fun s => ¬ L ≤ whiteCount m ξ₀ t₀ k₀ s) =
        Finset.univ.filter (fun s => Q s ∧ whiteCount m ξ₀ t₀ k₀ s < L) := by
      ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]
    rw [hfilt]
    apply Finset.sum_le_sum
    intro s _
    calc
      pathWeight s * pathCost m ξ₀ t₀ k₀ s ≤ pathWeight s * 1 :=
        mul_le_mul_of_nonneg_left (pathCost_le_one m ξ₀ t₀ k₀ s) (pathWeight_nonneg s)
      _ = pathWeight s := mul_one _
  linarith

/-- Marginal law of `prefixDrop s j` under `pathWeight` is exact `binomProb j`. -/
theorem sum_pathWeight_prefixDrop (P : ℕ) :
    ∀ (j : ℕ), j ≤ P → ∀ (f : ℕ → ℝ),
      ∑ s : Fin P → Fin 3, pathWeight s * f (prefixDrop s j) =
        ∑ r ∈ Finset.range (2 * j + 1), binomProb j r * f r := by
  induction P with
  | zero =>
    intro j hj f
    have hj0 : j = 0 := by omega
    subst hj0
    rw [Fintype.sum_unique]
    simp [pathWeight, prefixDrop, binomProb]
  | succ P ih =>
    intro j hj f
    cases j with
    | zero =>
      rw [Nat.mul_zero, zero_add, Finset.sum_range_one]
      simp only [prefixDrop_zero, ← Finset.sum_mul, sum_pathWeight_eq_one, one_mul,
        binomProb, Nat.choose_self, pow_zero, Nat.cast_one, div_one]
    | succ j =>
      rw [sum_walk_succ]
      have h0 :
          ∑ s : Fin P → Fin 3, pathWeight (Fin.cons 0 s) * f (prefixDrop (Fin.cons 0 s) (j + 1)) =
            (1 / 4 : ℝ) * ∑ r ∈ Finset.range (2 * j + 1), binomProb j r * f r := by
        have hrew : ∀ s : Fin P → Fin 3,
            pathWeight (Fin.cons 0 s) * f (prefixDrop (Fin.cons 0 s) (j + 1)) =
              (1 / 4 : ℝ) * (pathWeight s * f (prefixDrop s j)) := by
          intro s
          rw [pathWeight_cons, prefixDrop_cons_succ]
          simp [stepWeight]; ring
        simp_rw [hrew, ← Finset.mul_sum]
        rw [ih j (by omega) f]
      have h1 :
          ∑ s : Fin P → Fin 3, pathWeight (Fin.cons 1 s) * f (prefixDrop (Fin.cons 1 s) (j + 1)) =
            (1 / 2 : ℝ) * ∑ r ∈ Finset.range (2 * j + 1), binomProb j r * f (r + 1) := by
        have hrew : ∀ s : Fin P → Fin 3,
            pathWeight (Fin.cons 1 s) * f (prefixDrop (Fin.cons 1 s) (j + 1)) =
              (1 / 2 : ℝ) * (pathWeight s * f (prefixDrop s j + 1)) := by
          intro s
          rw [pathWeight_cons, prefixDrop_cons_succ]
          simp only [Fin.val_one, stepWeight, ↓reduceIte]
          rw [Nat.add_comm 1 (prefixDrop s j)]; ring
        simp_rw [hrew, ← Finset.mul_sum]
        rw [ih j (by omega) (fun r => f (r + 1))]
      have h2 :
          ∑ s : Fin P → Fin 3, pathWeight (Fin.cons 2 s) * f (prefixDrop (Fin.cons 2 s) (j + 1)) =
            (1 / 4 : ℝ) * ∑ r ∈ Finset.range (2 * j + 1), binomProb j r * f (r + 2) := by
        have hrew : ∀ s : Fin P → Fin 3,
            pathWeight (Fin.cons 2 s) * f (prefixDrop (Fin.cons 2 s) (j + 1)) =
              (1 / 4 : ℝ) * (pathWeight s * f (prefixDrop s j + 2)) := by
          intro s
          rw [pathWeight_cons, prefixDrop_cons_succ]
          have h2v : (2 : Fin 3).val = 2 := rfl
          simp only [h2v, stepWeight, show (2 : ℕ) ≠ 1 by omega, ↓reduceIte]
          rw [Nat.add_comm 2 (prefixDrop s j)]; ring
        simp_rw [hrew, ← Finset.mul_sum]
        rw [ih j (by omega) (fun r => f (r + 2))]
      rw [h0, h1, h2, sum_binomProb_succ j f]
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro r _
      ring

/-- Combined marginal law of `k + prefixDrop s j` under `binomProb d₁ k * pathWeight s`. -/
theorem sum_binom_pathWeight_totalDrop (d₁ P j : ℕ) (hj : j ≤ P) (f : ℕ → ℝ) :
    ∑ k ∈ Finset.range (2 * d₁ + 1), binomProb d₁ k *
      (∑ s : Fin P → Fin 3, pathWeight s * f (k + prefixDrop s j)) =
    ∑ r ∈ Finset.range (2 * (d₁ + j) + 1), binomProb (d₁ + j) r * f r := by
  have hinner : ∀ k ∈ Finset.range (2 * d₁ + 1),
      ∑ s : Fin P → Fin 3, pathWeight s * f (k + prefixDrop s j) =
        ∑ k₂ ∈ Finset.range (2 * j + 1), binomProb j k₂ * f (k + k₂) := by
    intro k _
    exact sum_pathWeight_prefixDrop P j hj (fun r => f (k + r))
  calc
    ∑ k ∈ Finset.range (2 * d₁ + 1), binomProb d₁ k *
        (∑ s : Fin P → Fin 3, pathWeight s * f (k + prefixDrop s j))
        = ∑ k ∈ Finset.range (2 * d₁ + 1), binomProb d₁ k *
            (∑ k₂ ∈ Finset.range (2 * j + 1), binomProb j k₂ * f (k + k₂)) := by
          apply Finset.sum_congr rfl
          intro k hk
          rw [hinner k hk]
    _ = ∑ r ∈ Finset.range (2 * (d₁ + j) + 1), binomProb (d₁ + j) r * f r :=
          sum_binomProb_add d₁ j f

end WalkAndMartingale


/-!
## 3. Exact Integer Geometry of Black Runs
-/

/-- Deep-black predicate at `(t, k)`: height `m - k ≥ 2` and a small-angle witness `u`
at `(t + 1, k)` divisible by `4^q`. -/
def isDeepBlack (m : ℕ) (ξ₀ : ZMod (3 ^ m)) (t q k : ℕ) : Prop :=
  k + 2 ≤ m ∧
    ∃ u : ℤ,
      (u : ZMod (3 ^ (m - k))) = freqDrop m ξ₀ (t + 1) k ∧
      20 * |u| < ((3 ^ (m - k) : ℕ) : ℤ) ∧
      (4 : ℤ) ^ q ∣ u

section BlackGeometry

/-- Exact `4`-adic valuation extraction for any nonzero integer `u`:
`u = 4^d * w` with `¬ (4 ∣ w)`. -/
theorem exists_pow_four_mul_not_dvd {u : ℤ} (hu : u ≠ 0) :
    ∃ d : ℕ, ∃ w : ℤ, u = (4 : ℤ) ^ d * w ∧ ¬ ((4 : ℤ) ∣ w) := by
  have haux : ∀ (n : ℕ) (u : ℤ), u.natAbs = n → u ≠ 0 →
      ∃ d : ℕ, ∃ w : ℤ, u = (4 : ℤ) ^ d * w ∧ ¬ ((4 : ℤ) ∣ w) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro u hn hu0
      by_cases h4 : (4 : ℤ) ∣ u
      · rcases h4 with ⟨u', rfl⟩
        have hu'0 : u' ≠ 0 := by
          intro h; subst h; simp at hu0
        have hlt : u'.natAbs < n := by
          have hmul : (4 * u').natAbs = 4 * u'.natAbs := by
            rw [Int.natAbs_mul]; rfl
          have hpos : 0 < u'.natAbs := Int.natAbs_pos.mpr hu'0
          omega
        rcases ih u'.natAbs hlt u' rfl hu'0 with ⟨d, w, hdw, hnd⟩
        refine ⟨d + 1, w, ?_, hnd⟩
        rw [hdw, pow_succ']; ring
      · exact ⟨0, u, by simp, h4⟩
  exact haux u.natAbs u rfl hu

/-- A small-angle witness of a primitive root frequency is nonzero. -/
theorem black_witness_ne_zero {m : ℕ} (_hm : 1 ≤ m) {ξ₀ : ZMod (3 ^ m)}
    (hξ : ¬ ((3 : ZMod (3 ^ m)) ∣ ξ₀)) {u : ℤ}
    (hu : (u : ZMod (3 ^ m)) = freqDrop m ξ₀ 1 0) : u ≠ 0 := by
  intro hu0
  subst hu0
  have hfreq0 : freqDrop m ξ₀ 1 0 = 0 := by simpa using hu.symm
  have hξ0 : ξ₀ = 0 := by
    have h4 := freqDrop_four_mul m ξ₀ 0 0
    simp only [Nat.sub_zero, zero_add, freqDrop_zero_zero] at h4
    rw [← h4, hfreq0, mul_zero]
  exact hξ ⟨0, by rw [hξ0, mul_zero]⟩

/-- Triangle horizontal width bound: `20 * |4^d * w| < 3^m` with `w ≠ 0` implies `5 * d < 4 * m`
(using pure integer arithmetic `243 = 3^5 < 4^4 = 256`). -/
theorem black_width_bound {m d : ℕ} {w : ℤ} (hw : w ≠ 0)
    (hsmall : 20 * |(4 : ℤ) ^ d * w| < ((3 ^ m : ℕ) : ℤ)) :
    5 * d < 4 * m := by
  have hw1 : (1 : ℤ) ≤ |w| := Int.one_le_abs hw
  have h4pos : (0 : ℤ) ≤ (4 : ℤ) ^ d := by positivity
  have habs : |(4 : ℤ) ^ d * w| = (4 : ℤ) ^ d * |w| := by
    rw [abs_mul, abs_of_nonneg h4pos]
  rw [habs] at hsmall
  have h4lt : (4 : ℤ) ^ d < ((3 ^ m : ℕ) : ℤ) := by nlinarith
  have h4ltN : 4 ^ d < 3 ^ m := by exact_mod_cast h4lt
  have hpow4 : (4 ^ d) ^ 4 < (3 ^ m) ^ 4 := Nat.pow_lt_pow_left h4ltN (by decide)
  have h243 : (3 ^ 5) ^ d ≤ (4 ^ 4) ^ d := Nat.pow_le_pow_left (by decide : 3 ^ 5 ≤ 4 ^ 4) d
  have hlt3 : 3 ^ (5 * d) < 3 ^ (4 * m) := by
    calc
      3 ^ (5 * d) = (3 ^ 5) ^ d := by rw [pow_mul]
      _ ≤ (4 ^ 4) ^ d := h243
      _ = (4 ^ d) ^ 4 := by rw [← pow_mul, mul_comm 4 d, pow_mul]
      _ < (3 ^ m) ^ 4 := hpow4
      _ = 3 ^ (4 * m) := by rw [← pow_mul, mul_comm m 4]
  exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mp hlt3

/-- Iterated `4^n` shift identity for `freqDrop`. -/
theorem freqDrop_pow_four_mul (m : ℕ) (ξ₀ : ZMod (3 ^ m)) (t n k : ℕ) :
    (4 : ZMod (3 ^ (m - k))) ^ n * freqDrop m ξ₀ (t + n) k = freqDrop m ξ₀ t k := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : t + (n + 1) = (t + n) + 1 := by omega
    rw [h1, pow_succ, mul_assoc, freqDrop_four_mul, ih]

/-- Root witness `u₀ = 4^d * w₀` projects to `w₀ ≡ freqDrop m ξ₀ (d + 1) k (mod 3^(m - k))`
for every drop `k`. -/
theorem root_witness_at_exit {m d : ℕ} {ξ₀ : ZMod (3 ^ m)} {w₀ : ℤ}
    (hu : ((4 : ℤ) ^ d * w₀ : ZMod (3 ^ m)) = freqDrop m ξ₀ 1 0) (k : ℕ) :
    (w₀ : ZMod (3 ^ (m - k))) = freqDrop m ξ₀ (d + 1) k := by
  have htop : (w₀ : ZMod (3 ^ m)) = freqDrop m ξ₀ (d + 1) 0 := by
    have h4 := freqDrop_pow_four_mul m ξ₀ 1 d 0
    simp only [Nat.sub_zero] at h4
    have h1d : 1 + d = d + 1 := by omega
    rw [h1d] at h4
    have heq : (4 : ZMod (3 ^ m)) ^ d * (w₀ : ZMod (3 ^ m)) =
        (4 : ZMod (3 ^ m)) ^ d * freqDrop m ξ₀ (d + 1) 0 := by
      rw [h4, ← hu]
      push_cast
      rfl
    have hinv : inv2ModThreePow m ^ (2 * d) * (4 : ZMod (3 ^ m)) ^ d = 1 := by
      have h4eq : (4 : ZMod (3 ^ m)) = 2 ^ 2 := by norm_num
      rw [h4eq, ← pow_mul, ← mul_pow, mul_comm (inv2ModThreePow m) 2,
          two_mul_inv2ModThreePow, one_pow]
    calc
      (w₀ : ZMod (3 ^ m))
          = (inv2ModThreePow m ^ (2 * d) * (4 : ZMod (3 ^ m)) ^ d) * (w₀ : ZMod (3 ^ m)) := by
            rw [hinv, one_mul]
      _ = inv2ModThreePow m ^ (2 * d) * ((4 : ZMod (3 ^ m)) ^ d * (w₀ : ZMod (3 ^ m))) := by ring
      _ = inv2ModThreePow m ^ (2 * d) * ((4 : ZMod (3 ^ m)) ^ d * freqDrop m ξ₀ (d + 1) 0) := by
            rw [heq]
      _ = (inv2ModThreePow m ^ (2 * d) * (4 : ZMod (3 ^ m)) ^ d) * freqDrop m ξ₀ (d + 1) 0 := by ring
      _ = freqDrop m ξ₀ (d + 1) 0 := by rw [hinv, one_mul]
  have hproj := congrArg
    (ZMod.castHom (Nat.pow_dvd_pow 3 (Nat.sub_le m k)) (ZMod (3 ^ (m - k)))) htop
  rw [map_intCast] at hproj
  have hfr : ZMod.castHom (Nat.pow_dvd_pow 3 (Nat.sub_le m k)) (ZMod (3 ^ (m - k)))
      (freqDrop m ξ₀ (d + 1) 0) = freqDrop m ξ₀ (d + 1) k := by
    simpa using freqDrop_castHom (m := m) (t := d + 1) (k₁ := 0) (k₂ := k) ξ₀ (Nat.zero_le k)
  rw [hfr] at hproj
  exact hproj

/-- **Universal Exit-White Ceiling**: right after the right edge `t = d + 1` of the root black
triangle (`u₀ = 4^d * w₀`, `4 ∤ w₀`), EVERY drop `k ≤ d + 1` with `k + 2 ≤ m` is deterministically
WHITE (`3^(d+1) = 3 * 3^d < 16 * 4^d`). -/
theorem exit_white_of_drop_le {m d k : ℕ} {ξ₀ : ZMod (3 ^ m)} {w₀ : ℤ}
    (hu : ((4 : ℤ) ^ d * w₀ : ZMod (3 ^ m)) = freqDrop m ξ₀ 1 0)
    (hsmall : 20 * |(4 : ℤ) ^ d * w₀| < ((3 ^ m : ℕ) : ℤ))
    (hnd : ¬ ((4 : ℤ) ∣ w₀))
    (hk : k ≤ d + 1) (hkm : k + 2 ≤ m) :
    isWhiteDrop m ξ₀ (d + 1) k := by
  refine ⟨by omega, ?_⟩
  rintro ⟨u', hu'_eq, hu'_small⟩
  have hcong_eq : ((4 * u' - w₀ : ℤ) : ZMod (3 ^ (m - k))) = 0 := by
    push_cast
    rw [hu'_eq, freqDrop_four_mul, root_witness_at_exit hu k, sub_self]
  have hdvd : ((3 ^ (m - k) : ℕ) : ℤ) ∣ 4 * u' - w₀ :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (4 * u' - w₀) (3 ^ (m - k))).mp hcong_eq
  have hne : 4 * u' - w₀ ≠ 0 := by
    intro h0
    apply hnd
    refine ⟨u', ?_⟩
    omega
  have h3le : ((3 ^ (m - k) : ℕ) : ℤ) ≤ |4 * u' - w₀| := by
    rcases hdvd with ⟨q, hq⟩
    have hq0 : q ≠ 0 := by intro h; subst h; simp at hq; exact hne hq
    have hq1 : (1 : ℤ) ≤ |q| := Int.one_le_abs hq0
    have h3nn : (0 : ℤ) ≤ ((3 ^ (m - k) : ℕ) : ℤ) := by positivity
    rw [hq, abs_mul, abs_of_nonneg h3nn]
    nlinarith
  have htri : |4 * u' - w₀| ≤ 4 * |u'| + |w₀| := by
    have h1 := abs_sub (4 * u') w₀
    have h2 : |4 * u'| = 4 * |u'| := by rw [abs_mul]; norm_num
    linarith
  have h4pos : (0 : ℤ) ≤ (4 : ℤ) ^ d := by positivity
  have habs_u0 : |(4 : ℤ) ^ d * w₀| = (4 : ℤ) ^ d * |w₀| := by
    rw [abs_mul, abs_of_nonneg h4pos]
  rw [habs_u0] at hsmall
  have h16 : 16 * (4 : ℤ) ^ d * ((3 ^ (m - k) : ℕ) : ℤ) < ((3 ^ m : ℕ) : ℤ) := by
    have hmul : 20 * (4 : ℤ) ^ d * ((3 ^ (m - k) : ℕ) : ℤ) ≤
        4 * (4 : ℤ) ^ d * (20 * |u'|) + 20 * ((4 : ℤ) ^ d * |w₀|) := by
      have h20 : 20 * ((3 ^ (m - k) : ℕ) : ℤ) ≤ 4 * (20 * |u'|) + 20 * |w₀| := by linarith
      have := mul_le_mul_of_nonneg_left h20 h4pos
      linarith
    have hlt1 : 4 * (4 : ℤ) ^ d * (20 * |u'|) < 4 * (4 : ℤ) ^ d * ((3 ^ (m - k) : ℕ) : ℤ) :=
      mul_lt_mul_of_pos_left hu'_small (by positivity)
    linarith
  have hsplit : ((3 ^ m : ℕ) : ℤ) = ((3 ^ (m - k) : ℕ) : ℤ) * ((3 ^ k : ℕ) : ℤ) := by
    have hm_eq : m = (m - k) + k := by omega
    conv_lhs => rw [hm_eq, pow_add]
    push_cast; rfl
  rw [hsplit] at h16
  have h3mk_pos : (0 : ℤ) < ((3 ^ (m - k) : ℕ) : ℤ) := by positivity
  have h16_lt : 16 * (4 : ℤ) ^ d < ((3 ^ k : ℕ) : ℤ) := by nlinarith
  have h3k_le : ((3 ^ k : ℕ) : ℤ) ≤ 3 * (4 : ℤ) ^ d := by
    have h1 : 3 ^ k ≤ 3 ^ (d + 1) := Nat.pow_le_pow_right (by decide) hk
    have h2 : 3 ^ d ≤ 4 ^ d := Nat.pow_le_pow_left (by decide) d
    have h3 : 3 ^ (d + 1) = 3 * 3 ^ d := by rw [pow_succ']
    have hnat : 3 ^ k ≤ 3 * 4 ^ d := by omega
    exact_mod_cast hnat
  linarith

/-- **Deterministic Consecutive-Black Rigidity**: if a path `s : Fin P → Fin 3` visits `W ≥ 1`
consecutive non-white steps starting at index `a` (while staying above boundary `m - k ≥ 2`),
then the entry point `(t₀ + a, k₀ + prefixDrop s a)` is `isDeepBlack` with `4^(W - 1) ∣ u`. -/
theorem black_run_rigidity {m P : ℕ} {ξ₀ : ZMod (3 ^ m)} (t₀ k₀ : ℕ) (s : Fin P → Fin 3)
    (hbound : k₀ + prefixDrop s P + 2 ≤ m)
    {a W : ℕ} (hW : 1 ≤ W) (haW : a + W ≤ P)
    (hall : ∀ j < W, ¬ isWhiteDrop m ξ₀ (t₀ + (a + j)) (k₀ + prefixDrop s (a + j))) :
    isDeepBlack m ξ₀ (t₀ + a) (W - 1) (k₀ + prefixDrop s a) := by
  have haux : ∀ (n a : ℕ), a + n < P →
      (∀ j ≤ n, ¬ isWhiteDrop m ξ₀ (t₀ + (a + j)) (k₀ + prefixDrop s (a + j))) →
      isDeepBlack m ξ₀ (t₀ + a) n (k₀ + prefixDrop s a) := by
    intro n
    induction n with
    | zero =>
      intro a ha hblk
      have hdrop : prefixDrop s a ≤ prefixDrop s P := prefixDrop_mono s (by omega)
      have hkm : k₀ + prefixDrop s a + 2 ≤ m := by omega
      have hnotw := hblk 0 le_rfl
      simp only [add_zero] at hnotw
      have hsm : isSmallAngle (m - (k₀ + prefixDrop s a))
          (freqDrop m ξ₀ (t₀ + a + 1) (k₀ + prefixDrop s a)) := by
        by_contra hnsm
        exact hnotw ⟨by omega, hnsm⟩
      rcases hsm with ⟨u, hu_eq, hu_small⟩
      exact ⟨hkm, u, hu_eq, hu_small, by simp⟩
    | succ n ih =>
      intro a han hblk
      have hdrop0 : prefixDrop s a ≤ prefixDrop s P := prefixDrop_mono s (by omega)
      have hkm0 : k₀ + prefixDrop s a + 2 ≤ m := by omega
      have hnotw0 := hblk 0 (Nat.zero_le _)
      simp only [add_zero] at hnotw0
      have hsm0 : isSmallAngle (m - (k₀ + prefixDrop s a))
          (freqDrop m ξ₀ (t₀ + a + 1) (k₀ + prefixDrop s a)) := by
        by_contra hnsm
        exact hnotw0 ⟨by omega, hnsm⟩
      rcases hsm0 with ⟨u, hu_eq, hu_small⟩
      have hnext := ih (a + 1) (by omega) (fun j hj => by
        have h := hblk (j + 1) (by omega)
        have ha1 : a + 1 + j = a + (j + 1) := by omega
        rwa [ha1])
      rcases hnext with ⟨hkm1, u', hu'_eq, hu'_small, hu'_dvd⟩
      let i : Fin P := ⟨a, by omega⟩
      have hstep_eq : prefixDrop s (a + 1) = prefixDrop s a + (s i).val :=
        prefixDrop_succ_eq s i
      have hsle : (s i).val ≤ 2 := by omega
      have hr_eq : m - (k₀ + prefixDrop s a) = m - (k₀ + prefixDrop s (a + 1)) + (s i).val := by
        omega
      have hu_small' : 20 * |u| < ((3 ^ (m - (k₀ + prefixDrop s (a + 1)) + (s i).val) : ℕ) : ℤ) := by
        rwa [← hr_eq]
      have hcong : ((u - 4 * u' : ℤ) : ZMod (3 ^ (m - (k₀ + prefixDrop s (a + 1))))) = 0 := by
        push_cast
        have hproj_u : (u : ZMod (3 ^ (m - (k₀ + prefixDrop s (a + 1))))) =
            freqDrop m ξ₀ (t₀ + a + 1) (k₀ + prefixDrop s (a + 1)) := by
          have hp := congrArg (ZMod.castHom
            (Nat.pow_dvd_pow 3 (by omega : m - (k₀ + prefixDrop s (a + 1)) ≤ m - (k₀ + prefixDrop s a)))
            (ZMod (3 ^ (m - (k₀ + prefixDrop s (a + 1)))))) hu_eq
          rw [map_intCast] at hp
          have hfr := freqDrop_castHom (m := m) (t := t₀ + a + 1)
            (k₁ := k₀ + prefixDrop s a) (k₂ := k₀ + prefixDrop s (a + 1)) ξ₀ (by omega)
          rw [hfr] at hp
          exact hp
        have ht_eq : t₀ + (a + 1) + 1 = (t₀ + a + 1) + 1 := by omega
        rw [hproj_u, hu'_eq, ht_eq, freqDrop_four_mul, sub_self]
      have hrig : u = 4 * u' := smallAngle_rigidity_step hsle hu_small' hu'_small hcong
      refine ⟨hkm0, u, hu_eq, hu_small, ?_⟩
      rcases hu'_dvd with ⟨q, hq⟩
      refine ⟨q, ?_⟩
      rw [hrig, hq, pow_succ']; ring
  exact haux (W - 1) a (by omega) (fun j hj => hall j (by omega))

/-- **Property A (Same-Witness Thickness Bound)**: above the ceiling `k₁ ≤ (5 * d) / 4`,
any two drops `k₁ ≤ k₂` at time `t = d + 1 + p` sharing the same small-angle witness `u`
satisfy `k₂ - k₁ < 2 * (p + 1)`. -/
theorem deepBlack_same_witness_gap {m d p k₁ k₂ : ℕ} {ξ₀ : ZMod (3 ^ m)} {w₀ u : ℤ}
    (hu0 : ((4 : ℤ) ^ d * w₀ : ZMod (3 ^ m)) = freqDrop m ξ₀ 1 0)
    (hsmall0 : 20 * |(4 : ℤ) ^ d * w₀| < ((3 ^ m : ℕ) : ℤ))
    (hnd : ¬ ((4 : ℤ) ∣ w₀))
    (hle : k₁ ≤ k₂) (hceil : k₁ ≤ (5 * d) / 4) (hkm2 : k₂ + 2 ≤ m)
    (hu1 : (u : ZMod (3 ^ (m - k₁))) = freqDrop m ξ₀ (d + 1 + p + 1) k₁)
    (hu2_small : 20 * |u| < ((3 ^ (m - k₂) : ℕ) : ℤ)) :
    k₂ - k₁ < 2 * (p + 1) := by
  have hcong : (((4 : ℤ) ^ (p + 1) * u - w₀ : ℤ) : ZMod (3 ^ (m - k₁))) = 0 := by
    push_cast
    rw [hu1]
    have ht : d + 1 + p + 1 = (d + 1) + (p + 1) := by omega
    rw [ht, freqDrop_pow_four_mul, root_witness_at_exit hu0 k₁, sub_self]
  have hdvd : ((3 ^ (m - k₁) : ℕ) : ℤ) ∣ (4 : ℤ) ^ (p + 1) * u - w₀ :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hcong
  have hne : (4 : ℤ) ^ (p + 1) * u - w₀ ≠ 0 := by
    intro h0
    apply hnd
    refine ⟨(4 : ℤ) ^ p * u, ?_⟩
    rw [pow_succ'] at h0
    linarith
  have h3le : ((3 ^ (m - k₁) : ℕ) : ℤ) ≤ |(4 : ℤ) ^ (p + 1) * u - w₀| := by
    rcases hdvd with ⟨q, hq⟩
    have hq0 : q ≠ 0 := by intro h; subst h; simp at hq; exact hne hq
    have hq1 : (1 : ℤ) ≤ |q| := Int.one_le_abs hq0
    have h3nn : (0 : ℤ) ≤ ((3 ^ (m - k₁) : ℕ) : ℤ) := by positivity
    rw [hq, abs_mul, abs_of_nonneg h3nn]
    nlinarith
  have htri : |(4 : ℤ) ^ (p + 1) * u - w₀| ≤ (4 : ℤ) ^ (p + 1) * |u| + |w₀| := by
    have h1 := abs_sub ((4 : ℤ) ^ (p + 1) * u) w₀
    have h2 : |(4 : ℤ) ^ (p + 1) * u| = (4 : ℤ) ^ (p + 1) * |u| := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
    linarith
  -- Ceiling bound: `k₁ ≤ (5 * d) / 4` implies `3^k₁ ≤ 4^d`, hence `20 * |w₀| < 3^(m - k₁)`
  have h3k1_le_4d : 3 ^ k₁ ≤ 4 ^ d := by
    have h4k1 : 4 * k₁ ≤ 5 * d := by omega
    have hpow4 : (3 ^ k₁) ^ 4 ≤ (4 ^ d) ^ 4 := by
      calc
        (3 ^ k₁) ^ 4 = 3 ^ (4 * k₁) := by rw [← pow_mul, mul_comm k₁ 4]
        _ ≤ 3 ^ (5 * d) := Nat.pow_le_pow_right (by decide) h4k1
        _ = (3 ^ 5) ^ d := by rw [pow_mul]
        _ ≤ (4 ^ 4) ^ d := Nat.pow_le_pow_left (by decide : 3 ^ 5 ≤ 4 ^ 4) d
        _ = (4 ^ d) ^ 4 := by rw [← pow_mul, mul_comm 4 d, pow_mul]
    by_contra hgt
    have hlt : 4 ^ d < 3 ^ k₁ := by omega
    have := Nat.pow_lt_pow_left hlt (by decide : 4 ≠ 0)
    omega
  have hw0_small : 20 * |w₀| < ((3 ^ (m - k₁) : ℕ) : ℤ) := by
    have h4pos : (0 : ℤ) ≤ (4 : ℤ) ^ d := by positivity
    have habs_u0 : |(4 : ℤ) ^ d * w₀| = (4 : ℤ) ^ d * |w₀| := by
      rw [abs_mul, abs_of_nonneg h4pos]
    rw [habs_u0] at hsmall0
    have h3k1Z : ((3 ^ k₁ : ℕ) : ℤ) ≤ (4 : ℤ) ^ d := by exact_mod_cast h3k1_le_4d
    have hsplit : ((3 ^ m : ℕ) : ℤ) = ((3 ^ (m - k₁) : ℕ) : ℤ) * ((3 ^ k₁ : ℕ) : ℤ) := by
      have hm_eq : m = (m - k₁) + k₁ := by omega
      conv_lhs => rw [hm_eq, pow_add]
      push_cast; rfl
    have hmul : 20 * |w₀| * ((3 ^ k₁ : ℕ) : ℤ) ≤ 20 * ((4 : ℤ) ^ d * |w₀|) := by
      have := mul_le_mul_of_nonneg_left h3k1Z (by positivity : (0 : ℤ) ≤ 20 * |w₀|)
      linarith
    have h3k1_pos : (0 : ℤ) < ((3 ^ k₁ : ℕ) : ℤ) := by positivity
    nlinarith
  -- Combine `3^(m - k₁) < 2 * 4^(p + 1) * |u|` with `20 * |u| < 3^(m - k₂)`
  have h10 : 10 * ((3 ^ (m - k₁) : ℕ) : ℤ) < (4 : ℤ) ^ (p + 1) * ((3 ^ (m - k₂) : ℕ) : ℤ) := by
    have hstep1 : ((3 ^ (m - k₁) : ℕ) : ℤ) < 2 * ((4 : ℤ) ^ (p + 1) * |u|) := by linarith
    have hstep2 : (4 : ℤ) ^ (p + 1) * (20 * |u|) < (4 : ℤ) ^ (p + 1) * ((3 ^ (m - k₂) : ℕ) : ℤ) :=
      mul_lt_mul_of_pos_left hu2_small (by positivity)
    linarith
  have hsplit2 : ((3 ^ (m - k₁) : ℕ) : ℤ) =
      ((3 ^ (m - k₂) : ℕ) : ℤ) * ((3 ^ (k₂ - k₁) : ℕ) : ℤ) := by
    have hmk : m - k₁ = (m - k₂) + (k₂ - k₁) := by omega
    conv_lhs => rw [hmk, pow_add]
    push_cast; rfl
  rw [hsplit2] at h10
  have h3mk2_pos : (0 : ℤ) < ((3 ^ (m - k₂) : ℕ) : ℤ) := by positivity
  have hgapZ : ((3 ^ (k₂ - k₁) : ℕ) : ℤ) < (4 : ℤ) ^ (p + 1) := by nlinarith
  have hgapN : 3 ^ (k₂ - k₁) < 4 ^ (p + 1) := by exact_mod_cast hgapZ
  have h4lt9 : 4 ^ (p + 1) < 3 ^ (2 * (p + 1)) := by
    calc
      4 ^ (p + 1) < 9 ^ (p + 1) := Nat.pow_lt_pow_left (by decide) (by omega)
      _ = (3 ^ 2) ^ (p + 1) := by norm_num
      _ = 3 ^ (2 * (p + 1)) := by rw [← pow_mul]
  exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mp (lt_trans hgapN h4lt9)

/-- **Property B (Distinct-Witness Vertical Separation)**: at fixed time `t`, any two drops
`k₁ ≤ k₂` with distinct witnesses `u₁ ≠ u₂` both divisible by `4^q` satisfy `q + 1 ≤ k₂ - k₁`. -/
theorem deepBlack_diff_witness_sep {m t q k₁ k₂ : ℕ} {ξ₀ : ZMod (3 ^ m)} {u₁ u₂ : ℤ}
    (hle : k₁ ≤ k₂) (hkm2 : k₂ + 2 ≤ m) (hne : u₁ ≠ u₂)
    (hu1_eq : (u₁ : ZMod (3 ^ (m - k₁))) = freqDrop m ξ₀ (t + 1) k₁)
    (hu1_small : 20 * |u₁| < ((3 ^ (m - k₁) : ℕ) : ℤ))
    (hu1_dvd : (4 : ℤ) ^ q ∣ u₁)
    (hu2_eq : (u₂ : ZMod (3 ^ (m - k₂))) = freqDrop m ξ₀ (t + 1) k₂)
    (hu2_small : 20 * |u₂| < ((3 ^ (m - k₂) : ℕ) : ℤ))
    (hu2_dvd : (4 : ℤ) ^ q ∣ u₂) :
    q + 1 ≤ k₂ - k₁ := by
  have hproj_u1 : (u₁ : ZMod (3 ^ (m - k₂))) = freqDrop m ξ₀ (t + 1) k₂ := by
    have hp := congrArg (ZMod.castHom
      (Nat.pow_dvd_pow 3 (by omega : m - k₂ ≤ m - k₁)) (ZMod (3 ^ (m - k₂)))) hu1_eq
    rw [map_intCast, freqDrop_castHom ξ₀ hle] at hp
    exact hp
  have hcong : ((u₁ - u₂ : ℤ) : ZMod (3 ^ (m - k₂))) = 0 := by
    push_cast
    rw [hproj_u1, hu2_eq, sub_self]
  have hdvd3 : ((3 ^ (m - k₂) : ℕ) : ℤ) ∣ u₁ - u₂ :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (u₁ - u₂) (3 ^ (m - k₂))).mp hcong
  have hdvd4 : ((4 ^ q : ℕ) : ℤ) ∣ u₁ - u₂ := by
    have h := dvd_sub hu1_dvd hu2_dvd
    simpa using h
  have hdvd3N : 3 ^ (m - k₂) ∣ (u₁ - u₂).natAbs := Int.natCast_dvd.mp hdvd3
  have hdvd4N : 4 ^ q ∣ (u₁ - u₂).natAbs := Int.natCast_dvd.mp hdvd4
  have hcop : Nat.Coprime (3 ^ (m - k₂)) (4 ^ q) :=
    (show Nat.Coprime 3 4 by decide).pow (m - k₂) q
  have hdvd_prodN : 3 ^ (m - k₂) * 4 ^ q ∣ (u₁ - u₂).natAbs :=
    hcop.mul_dvd_of_dvd_of_dvd hdvd3N hdvd4N
  have hpos_diff : 0 < (u₁ - u₂).natAbs := Int.natAbs_pos.mpr (sub_ne_zero.mpr hne)
  have hleN : 3 ^ (m - k₂) * 4 ^ q ≤ (u₁ - u₂).natAbs := Nat.le_of_dvd hpos_diff hdvd_prodN
  have hleZ : ((3 ^ (m - k₂) : ℕ) : ℤ) * (4 : ℤ) ^ q ≤ |u₁ - u₂| := by
    have hcast : ((3 ^ (m - k₂) * 4 ^ q : ℕ) : ℤ) ≤ ((u₁ - u₂).natAbs : ℤ) := by
      exact_mod_cast hleN
    simpa [Int.natCast_natAbs] using hcast
  have htri : |u₁ - u₂| ≤ |u₁| + |u₂| := abs_sub u₁ u₂
  have h3mono : ((3 ^ (m - k₂) : ℕ) : ℤ) ≤ ((3 ^ (m - k₁) : ℕ) : ℤ) := by
    exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 3) (by omega : m - k₂ ≤ m - k₁)
  have h10 : 10 * ((3 ^ (m - k₂) : ℕ) : ℤ) * (4 : ℤ) ^ q < ((3 ^ (m - k₁) : ℕ) : ℤ) := by
    linarith
  have hsplit : ((3 ^ (m - k₁) : ℕ) : ℤ) =
      ((3 ^ (m - k₂) : ℕ) : ℤ) * ((3 ^ (k₂ - k₁) : ℕ) : ℤ) := by
    have hmk : m - k₁ = (m - k₂) + (k₂ - k₁) := by omega
    conv_lhs => rw [hmk, pow_add]
    push_cast; rfl
  rw [hsplit] at h10
  have h3mk2_pos : (0 : ℤ) < ((3 ^ (m - k₂) : ℕ) : ℤ) := by positivity
  have hltZ : (4 : ℤ) ^ q < ((3 ^ (k₂ - k₁) : ℕ) : ℤ) := by
    have h4pos : (0 : ℤ) < (4 : ℤ) ^ q := by positivity
    nlinarith
  have hltN : 3 ^ q < 3 ^ (k₂ - k₁) := by
    have h34 : 3 ^ q ≤ 4 ^ q := Nat.pow_le_pow_left (by decide) q
    have h43 : 4 ^ q < 3 ^ (k₂ - k₁) := by exact_mod_cast hltZ
    omega
  have hqlt : q < k₂ - k₁ := (Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mp hltN
  omega

/-- **Property C (Interval Density of Deep-Black Drops)**: at time `t = d + 1 + p`,
every interval `[a, a + (q + 1))` contains at most `2 * (p + 1)` deep-black drops
with `k ≤ (5 * d) / 4`. -/
theorem deepBlack_interval_card_le {m d p q : ℕ} {ξ₀ : ZMod (3 ^ m)} {w₀ : ℤ}
    (hu0 : ((4 : ℤ) ^ d * w₀ : ZMod (3 ^ m)) = freqDrop m ξ₀ 1 0)
    (hsmall0 : 20 * |(4 : ℤ) ^ d * w₀| < ((3 ^ m : ℕ) : ℤ))
    (hnd : ¬ ((4 : ℤ) ∣ w₀))
    (S : Finset ℕ)
    (hS : ∀ k ∈ S, k ≤ (5 * d) / 4 ∧ isDeepBlack m ξ₀ (d + 1 + p) q k)
    (a : ℕ) :
    (S.filter (fun k => a ≤ k ∧ k < a + (q + 1))).card ≤ 2 * (p + 1) := by
  let F := S.filter (fun k => a ≤ k ∧ k < a + (q + 1))
  by_cases hemp : F.Nonempty
  · let kmin := F.min' hemp
    have hkmin_mem : kmin ∈ F := Finset.min'_mem F hemp
    have hkmin_S : kmin ∈ S := (Finset.mem_filter.mp hkmin_mem).1
    have hkmin_bounds : a ≤ kmin ∧ kmin < a + (q + 1) := (Finset.mem_filter.mp hkmin_mem).2
    rcases hS kmin hkmin_S with ⟨hkmin_ceil, hkmin_m, umin, humin_eq, humin_small, humin_dvd⟩
    have hsub : F ⊆ Finset.Ico kmin (kmin + 2 * (p + 1)) := by
      intro k hk
      have hk_ge : kmin ≤ k := Finset.min'_le F k hk
      have hk_S : k ∈ S := (Finset.mem_filter.mp hk).1
      have hk_bounds : a ≤ k ∧ k < a + (q + 1) := (Finset.mem_filter.mp hk).2
      rcases hS k hk_S with ⟨_, hk_m, u, hu_eq, hu_small, hu_dvd⟩
      have hu_eq_min : umin = u := by
        by_contra hne
        have hsep := deepBlack_diff_witness_sep hk_ge hk_m hne
          humin_eq humin_small humin_dvd hu_eq hu_small hu_dvd
        omega
      subst hu_eq_min
      have hgap := deepBlack_same_witness_gap hu0 hsmall0 hnd hk_ge hkmin_ceil hk_m
        humin_eq hu_small
      exact Finset.mem_Ico.mpr ⟨hk_ge, by omega⟩
    calc
      F.card ≤ (Finset.Ico kmin (kmin + 2 * (p + 1))).card := Finset.card_le_card hsub
      _ = 2 * (p + 1) := by rw [Nat.card_Ico, Nat.add_sub_cancel_left]
  · change F.card ≤ 2 * (p + 1)
    rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.card_empty]
    exact Nat.zero_le _

end BlackGeometry

/-!
## 4. Three-Case Weighted-Max Contraction & `tao_prop_117`
-/

/-- Weighted running maximum `max(1, max_{1 ≤ r ≤ m} r^A * syrMaxPrim r)` for Tao's
Section 7.4 monotonicity induction. -/
noncomputable def syrWeightedMax (A : ℕ) : ℕ → ℝ
  | 0 => 1
  | m + 1 => max (syrWeightedMax A m) ((((m + 1 : ℕ) : ℝ) ^ A) * syrMaxPrim (m + 1))

/-- Recursive constant-scale jump schedule `a₀ = 0`, `a_{i+1} = a_i + W_i` for Case 3,
where `W_i = 128 * L * 20^A * (a_i + 1) + 1` (depends ONLY on `A` and `L`, independent of `m`). -/
def case3Start (A L : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => case3Start A L i + (128 * L * 20 ^ A * (case3Start A L i + 1) + 1)

/-- Window width `W_i = 128 * L * 20^A * (a_i + 1) + 1` at interval index `i`. -/
def case3Width (A L i : ℕ) : ℕ :=
  128 * L * 20 ^ A * (case3Start A L i + 1) + 1

section Prop117Proof

theorem syrWeightedMax_ge_one (A m : ℕ) : 1 ≤ syrWeightedMax A m := by
  induction m with
  | zero => exact le_rfl
  | succ m ih => exact le_trans ih (le_max_left _ _)

theorem syrWeightedMax_pos (A m : ℕ) : 0 < syrWeightedMax A m :=
  lt_of_lt_of_le zero_lt_one (syrWeightedMax_ge_one A m)

theorem syrWeightedMax_mono (A : ℕ) {r m : ℕ} (h : r ≤ m) :
    syrWeightedMax A r ≤ syrWeightedMax A m := by
  induction h with
  | refl => exact le_rfl
  | @step k _ ih => exact le_trans ih (le_max_left _ _)

theorem pow_mul_syrMaxPrim_le_syrWeightedMax (A : ℕ) {r m : ℕ} (hr : 1 ≤ r) (hrm : r ≤ m) :
    (r : ℝ) ^ A * syrMaxPrim r ≤ syrWeightedMax A m := by
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  exact le_trans (le_max_right _ _) (syrWeightedMax_mono A hrm)

theorem syrWeightedMax_succ_eq_of_lt {A m : ℕ}
    (hlt : (((m + 1 : ℕ) : ℝ) ^ A) * syrMaxPrim (m + 1) < syrWeightedMax A (m + 1)) :
    syrWeightedMax A (m + 1) = syrWeightedMax A m := by
  change max (syrWeightedMax A m) ((((m + 1 : ℕ) : ℝ) ^ A) * syrMaxPrim (m + 1)) = syrWeightedMax A m
  change (((m + 1 : ℕ) : ℝ) ^ A) * syrMaxPrim (m + 1) <
    max (syrWeightedMax A m) ((((m + 1 : ℕ) : ℝ) ^ A) * syrMaxPrim (m + 1)) at hlt
  exact max_eq_left (le_of_not_gt fun hlt' =>
    lt_irrefl _ (by rwa [max_eq_right (le_of_lt hlt')] at hlt))

theorem syrWeightedMax_le_of_step_lt {A m₀ : ℕ}
    (hstep : ∀ m : ℕ, m₀ < m → (m : ℝ) ^ A * syrMaxPrim m < syrWeightedMax A m) :
    ∀ m : ℕ, syrWeightedMax A m ≤ syrWeightedMax A m₀ := by
  intro m
  induction m with
  | zero => exact syrWeightedMax_mono A (Nat.zero_le m₀)
  | succ m ih =>
    by_cases hm : m + 1 ≤ m₀
    · exact syrWeightedMax_mono A hm
    · rw [syrWeightedMax_succ_eq_of_lt (hstep (m + 1) (by omega))]
      exact ih

/-- Every `valDrop m ξ₀ t k` is controlled by `syrWeightedMax A m` via the inverse `A`-th power
of the remaining height `max (m - k) 1`. -/
theorem valDrop_le_weightedMax {A m : ℕ} {ξ₀ : ZMod (3 ^ m)}
    (hξ : ¬ ((3 : ZMod (3 ^ m)) ∣ ξ₀)) (t k : ℕ) :
    ((max (m - k) 1 : ℕ) : ℝ) ^ A * valDrop m ξ₀ t k ≤ syrWeightedMax A m := by
  by_cases hbd : m - k ≤ 1
  · have hmax : max (m - k) 1 = 1 := max_eq_right hbd
    unfold valDrop
    simp only [hbd, ↓reduceIte, hmax, Nat.cast_one, one_pow, mul_one]
    exact syrWeightedMax_ge_one A m
  · have hge2 : 2 ≤ m - k := by omega
    have hmax : max (m - k) 1 = m - k := max_eq_left (by omega)
    unfold valDrop
    simp only [hbd, ↓reduceIte, hmax]
    have hprim : ¬ ((3 : ZMod (3 ^ (m - k))) ∣ freqDrop m ξ₀ t k) :=
      not_three_dvd_freqDrop hξ (by omega)
    have hle1 : ‖syrCharFun (m - k) (freqDrop m ξ₀ t k)‖ ≤ syrMaxPrim (m - k) :=
      norm_syrCharFun_le_syrMaxPrim (by omega) hprim
    have hle2 : ((m - k : ℕ) : ℝ) ^ A * ‖syrCharFun (m - k) (freqDrop m ξ₀ t k)‖ ≤
        ((m - k : ℕ) : ℝ) ^ A * syrMaxPrim (m - k) :=
      mul_le_mul_of_nonneg_left hle1 (by positivity)
    exact le_trans hle2 (pow_mul_syrMaxPrim_le_syrWeightedMax A (by omega) (Nat.sub_le m k))

/-- Bernoulli lower bound on `((m - s : ℕ) / (m : ℝ))^A`:
if `K * A * s ≤ m` with `1 ≤ K` and `1 ≤ m`, then `1 - 1 / K ≤ ((m - s : ℕ) / m)^A`. -/
private theorem bernoulli_height_ratio {A K m s : ℕ} (hK : 1 ≤ K) (hm : 1 ≤ m)
    (hbound : K * A * s ≤ m) :
    1 - 1 / (K : ℝ) ≤ (((m - s : ℕ) : ℝ) / (m : ℝ)) ^ A := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  by_cases hA : A = 0
  · subst hA; simp only [pow_zero]; linarith [div_nonneg zero_le_one (le_of_lt hK_pos)]
  · have hKA : 1 ≤ K * A := Nat.mul_pos hK (Nat.pos_of_ne_zero hA)
    have hs_le : s ≤ m := by nlinarith
    have hratio : ((m - s : ℕ) : ℝ) / (m : ℝ) = 1 - (s : ℝ) / (m : ℝ) := by
      rw [Nat.cast_sub hs_le, sub_div, div_self (ne_of_gt hm_pos)]
    rw [hratio]
    have hbern : 1 - (A : ℝ) * ((s : ℝ) / (m : ℝ)) ≤ (1 - (s : ℝ) / (m : ℝ)) ^ A := by
      have hsm : -((s : ℝ) / (m : ℝ)) ≥ -1 := by
        have : (s : ℝ) / (m : ℝ) ≤ 1 := (div_le_one hm_pos).mpr (by exact_mod_cast hs_le)
        linarith
      have hb := one_add_mul_le_pow (a := -((s : ℝ) / (m : ℝ))) (by linarith) A
      simpa [sub_eq_add_neg, mul_neg] using hb
    have hAs : (A : ℝ) * ((s : ℝ) / (m : ℝ)) ≤ 1 / (K : ℝ) := by
      rw [mul_div_assoc', div_le_div_iff₀ hm_pos hK_pos, one_mul]
      have hcast : (K : ℝ) * (A : ℝ) * (s : ℝ) ≤ (m : ℝ) := by exact_mod_cast hbound
      linarith
    linarith

/-- Helper: when `s < m` and `K * A * s ≤ m`, `valDrop m ξ₀ t k` for `k ≤ s` satisfies
`(m : ℝ)^A * valDrop m ξ₀ t k ≤ (1 - 1 / K)⁻¹ * syrWeightedMax A m`. -/
private theorem pow_mul_valDrop_le_of_drop_le {A K m s : ℕ} {ξ₀ : ZMod (3 ^ m)}
    (hξ : ¬ ((3 : ZMod (3 ^ m)) ∣ ξ₀)) (hK : 2 ≤ K) (hA : 1 ≤ A) (hm : 1 ≤ m)
    (hbound : K * A * s ≤ m) {t k : ℕ} (hk : k ≤ s) :
    (1 - 1 / (K : ℝ)) * ((m : ℝ) ^ A * valDrop m ξ₀ t k) ≤ syrWeightedMax A m := by
  have hKA : 2 ≤ K * A := by nlinarith
  have hs_lt : s < m := by nlinarith
  have hmk_pos : 1 ≤ m - s := by omega
  have hbern := bernoulli_height_ratio (by omega : 1 ≤ K) hm hbound
  have hratio_le : (((m - s : ℕ) : ℝ) / (m : ℝ)) ^ A ≤
      (((max (m - k) 1 : ℕ) : ℝ) / (m : ℝ)) ^ A := by
    apply pow_le_pow_left₀ (by positivity)
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hnat : m - s ≤ max (m - k) 1 := le_trans (by omega : m - s ≤ m - k) (le_max_left _ _)
    exact_mod_cast hnat
  have h1 : 1 - 1 / (K : ℝ) ≤ (((max (m - k) 1 : ℕ) : ℝ) / (m : ℝ)) ^ A :=
    le_trans hbern hratio_le
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hval_nn : 0 ≤ (m : ℝ) ^ A * valDrop m ξ₀ t k :=
    mul_nonneg (by positivity) (valDrop_nonneg m ξ₀ t k)
  calc
    (1 - 1 / (K : ℝ)) * ((m : ℝ) ^ A * valDrop m ξ₀ t k)
        ≤ ((((max (m - k) 1 : ℕ) : ℝ) / (m : ℝ)) ^ A) * ((m : ℝ) ^ A * valDrop m ξ₀ t k) :=
          mul_le_mul_of_nonneg_right h1 hval_nn
    _ = ((max (m - k) 1 : ℕ) : ℝ) ^ A * valDrop m ξ₀ t k := by
          rw [div_pow]
          have hmA : (m : ℝ) ^ A ≠ 0 := by positivity
          field_simp
    _ ≤ syrWeightedMax A m := valDrop_le_weightedMax hξ t k

/-- **Case 1 (White Root)**: if `(0, 0)` is white and `K * A * 2 ≤ m` (with `1 / K < (1 - γ₂₀) / 4`),
then `m^A * valDrop m ξ₀ 0 0 ≤ (1 - (1 - γ₂₀) / 8) * syrWeightedMax A m`. -/
theorem case1_white_contraction {A K m : ℕ} {ξ₀ : ZMod (3 ^ m)}
    (hξ : ¬ ((3 : ZMod (3 ^ m)) ∣ ξ₀)) (hA : 1 ≤ A) (hK : 4 ≤ K)
    (hK_delta : 1 / (K : ℝ) < (1 - gamma20) / 4)
    (hm : K * A * 2 ≤ m)
    (hwhite : isWhiteDrop m ξ₀ 0 0) :
    (m : ℝ) ^ A * valDrop m ξ₀ 0 0 ≤ (1 - (1 - gamma20) / 8) * syrWeightedMax A m := by
  have hKA : 4 ≤ K * A := by nlinarith
  have hm1 : 1 ≤ m := by nlinarith
  have hstep := valDrop_step_le m ξ₀ 0 0
  simp only [hwhite, ↓reduceIte, zero_add] at hstep
  have hKpos : (0 : ℝ) < 1 - 1 / (K : ℝ) := by
    have : (1 : ℝ) / (K : ℝ) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (4 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
      linarith
    linarith
  have hb0 := pow_mul_valDrop_le_of_drop_le hξ (by omega) hA hm1 hm (t := 1) (k := 0) (by omega)
  have hb1 := pow_mul_valDrop_le_of_drop_le hξ (by omega) hA hm1 hm (t := 1) (k := 1) (by omega)
  have hb2 := pow_mul_valDrop_le_of_drop_le hξ (by omega) hA hm1 hm (t := 1) (k := 2) (by omega)
  have hmul : (1 - 1 / (K : ℝ)) * ((m : ℝ) ^ A * valDrop m ξ₀ 0 0) ≤
      gamma20 * syrWeightedMax A m := by
    have hcos_nn : 0 ≤ Real.cos (Real.pi / 20) := le_of_lt cos_pi_div_20_pos
    have hscale :
        (1 - 1 / (K : ℝ)) * ((m : ℝ) ^ A * valDrop m ξ₀ 0 0) ≤
          (1 / 4 : ℝ) * ((1 - 1 / (K : ℝ)) * ((m : ℝ) ^ A * valDrop m ξ₀ 1 0)) +
            (1 / 2 : ℝ) * Real.cos (Real.pi / 20) *
              ((1 - 1 / (K : ℝ)) * ((m : ℝ) ^ A * valDrop m ξ₀ 1 1)) +
            (1 / 4 : ℝ) * ((1 - 1 / (K : ℝ)) * ((m : ℝ) ^ A * valDrop m ξ₀ 1 2)) := by
      have hmA_nn : 0 ≤ (1 - 1 / (K : ℝ)) * (m : ℝ) ^ A := mul_nonneg (le_of_lt hKpos) (by positivity)
      have := mul_le_mul_of_nonneg_left hstep hmA_nn
      linarith
    have hmid : (1 / 2 : ℝ) * Real.cos (Real.pi / 20) *
          ((1 - 1 / (K : ℝ)) * ((m : ℝ) ^ A * valDrop m ξ₀ 1 1)) ≤
        (1 / 2 : ℝ) * Real.cos (Real.pi / 20) * syrWeightedMax A m :=
      mul_le_mul_of_nonneg_left hb1 (mul_nonneg (by norm_num) hcos_nn)
    unfold gamma20
    linarith
  -- Compare `gamma20 ≤ (1 - 1 / K) * (1 - (1 - gamma20) / 8)`
  have hδ0 : 0 < 1 - gamma20 := sub_pos.mpr gamma20_lt_one
  have hδ1 : 1 - gamma20 < 1 := by linarith [gamma20_pos]
  have hcomp : gamma20 ≤ (1 - 1 / (K : ℝ)) * (1 - (1 - gamma20) / 8) := by nlinarith
  have hM_nn : 0 ≤ syrWeightedMax A m := le_of_lt (syrWeightedMax_pos A m)
  have hfinal : (1 - 1 / (K : ℝ)) * ((m : ℝ) ^ A * valDrop m ξ₀ 0 0) ≤
      (1 - 1 / (K : ℝ)) * ((1 - (1 - gamma20) / 8) * syrWeightedMax A m) := by
    calc
      (1 - 1 / (K : ℝ)) * ((m : ℝ) ^ A * valDrop m ξ₀ 0 0)
          ≤ gamma20 * syrWeightedMax A m := hmul
      _ ≤ ((1 - 1 / (K : ℝ)) * (1 - (1 - gamma20) / 8)) * syrWeightedMax A m :=
            mul_le_mul_of_nonneg_right hcomp hM_nn
      _ = (1 - 1 / (K : ℝ)) * ((1 - (1 - gamma20) / 8) * syrWeightedMax A m) := by ring
  exact le_of_mul_le_mul_left hfinal hKpos

/-- **Case 2 (Short Black Root)**: if `(0, 0)` has small-angle witness `u₀ = 4^d * w₀` (`4 ∤ w₀`)
with `K * A * (2 * d + 4) ≤ m`, then 1D binomial unrolling + exit-white ceiling + symmetry gives
`m^A * valDrop m ξ₀ 0 0 ≤ (1 - (1 - γ₂₀) / 8) * syrWeightedMax A m`. -/
theorem case2_small_black_contraction {A K m d : ℕ} {ξ₀ : ZMod (3 ^ m)} {w₀ : ℤ}
    (hξ : ¬ ((3 : ZMod (3 ^ m)) ∣ ξ₀)) (hA : 1 ≤ A) (hK : 4 ≤ K)
    (hK_delta : 1 / (K : ℝ) < (1 - gamma20) / 4)
    (hu0 : ((4 : ℤ) ^ d * w₀ : ZMod (3 ^ m)) = freqDrop m ξ₀ 1 0)
    (hsmall0 : 20 * |(4 : ℤ) ^ d * w₀| < ((3 ^ m : ℕ) : ℤ))
    (hnd : ¬ ((4 : ℤ) ∣ w₀))
    (hshort : K * A * (2 * d + 4) ≤ m) :
    (m : ℝ) ^ A * valDrop m ξ₀ 0 0 ≤ (1 - (1 - gamma20) / 8) * syrWeightedMax A m := by
  have hKA : 4 ≤ K * A := by nlinarith
  have h4s : 4 * (2 * d + 4) ≤ m := by nlinarith
  have hm1 : 1 ≤ m := by omega
  have hKpos : (0 : ℝ) < 1 - 1 / (K : ℝ) := by
    have : (1 : ℝ) / (K : ℝ) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (4 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
      linarith
    linarith
  have hunroll := valDrop_le_binom_sum m ξ₀ 0 0 (d + 1)
  simp only [zero_add] at hunroll
  -- Bound `(1 - 1/K) * m^A * valDrop (d + 1) k` for every `k ≤ 2*(d + 1)`:
  -- `≤ gamma20 * M_m` when `k ≤ d + 1` (by exit-white ceiling!), and `≤ M_m` otherwise.
  have hpt : ∀ k ∈ Finset.range (2 * (d + 1) + 1),
      (1 - 1 / (K : ℝ)) * ((m : ℝ) ^ A * valDrop m ξ₀ (d + 1) k) ≤
        (if k ≤ d + 1 then gamma20 else 1) * syrWeightedMax A m := by
    intro k hk
    rw [Finset.mem_range] at hk
    by_cases hkle : k ≤ d + 1
    · simp only [hkle, ↓reduceIte]
      have hkm : k + 2 ≤ m := by omega
      have hw : isWhiteDrop m ξ₀ (d + 1) k :=
        exit_white_of_drop_le hu0 hsmall0 hnd hkle hkm
      have hstep := valDrop_step_le m ξ₀ (d + 1) k
      simp only [hw, ↓reduceIte] at hstep
      have hb0 := pow_mul_valDrop_le_of_drop_le hξ (by omega) hA hm1 hshort
        (t := d + 2) (k := k) (by omega)
      have hb1 := pow_mul_valDrop_le_of_drop_le hξ (by omega) hA hm1 hshort
        (t := d + 2) (k := k + 1) (by omega)
      have hb2 := pow_mul_valDrop_le_of_drop_le hξ (by omega) hA hm1 hshort
        (t := d + 2) (k := k + 2) (by omega)
      have hcos_nn : 0 ≤ Real.cos (Real.pi / 20) := le_of_lt cos_pi_div_20_pos
      have hmA_nn : 0 ≤ (1 - 1 / (K : ℝ)) * (m : ℝ) ^ A :=
        mul_nonneg (le_of_lt hKpos) (by positivity)
      have hscale :
          (1 - 1 / (K : ℝ)) * ((m : ℝ) ^ A * valDrop m ξ₀ (d + 1) k) ≤
            (1 / 4 : ℝ) * ((1 - 1 / (K : ℝ)) * ((m : ℝ) ^ A * valDrop m ξ₀ (d + 2) k)) +
              (1 / 2 : ℝ) * Real.cos (Real.pi / 20) *
                ((1 - 1 / (K : ℝ)) * ((m : ℝ) ^ A * valDrop m ξ₀ (d + 2) (k + 1))) +
              (1 / 4 : ℝ) * ((1 - 1 / (K : ℝ)) * ((m : ℝ) ^ A * valDrop m ξ₀ (d + 2) (k + 2))) := by
        have := mul_le_mul_of_nonneg_left hstep hmA_nn
        linarith
      have hmid : (1 / 2 : ℝ) * Real.cos (Real.pi / 20) *
            ((1 - 1 / (K : ℝ)) * ((m : ℝ) ^ A * valDrop m ξ₀ (d + 2) (k + 1))) ≤
          (1 / 2 : ℝ) * Real.cos (Real.pi / 20) * syrWeightedMax A m :=
        mul_le_mul_of_nonneg_left hb1 (mul_nonneg (by norm_num) hcos_nn)
      unfold gamma20
      linarith
    · simp only [hkle, ↓reduceIte, one_mul]
      exact pow_mul_valDrop_le_of_drop_le hξ (by omega) hA hm1 hshort
        (t := d + 1) (k := k) (by omega)
  have hsum_le :
      (1 - 1 / (K : ℝ)) * ((m : ℝ) ^ A * valDrop m ξ₀ 0 0) ≤
        (∑ k ∈ Finset.range (2 * (d + 1) + 1),
            binomProb (d + 1) k * (if k ≤ d + 1 then gamma20 else 1)) * syrWeightedMax A m := by
    have hmA_nn : 0 ≤ (1 - 1 / (K : ℝ)) * (m : ℝ) ^ A := mul_nonneg (le_of_lt hKpos) (by positivity)
    calc
      (1 - 1 / (K : ℝ)) * ((m : ℝ) ^ A * valDrop m ξ₀ 0 0)
          ≤ ((1 - 1 / (K : ℝ)) * (m : ℝ) ^ A) *
              ∑ k ∈ Finset.range (2 * (d + 1) + 1), binomProb (d + 1) k * valDrop m ξ₀ (d + 1) k := by
            have := mul_le_mul_of_nonneg_left hunroll hmA_nn
            linarith
      _ = ∑ k ∈ Finset.range (2 * (d + 1) + 1),
            binomProb (d + 1) k * ((1 - 1 / (K : ℝ)) * ((m : ℝ) ^ A * valDrop m ξ₀ (d + 1) k)) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro k _; ring
      _ ≤ ∑ k ∈ Finset.range (2 * (d + 1) + 1),
            binomProb (d + 1) k * ((if k ≤ d + 1 then gamma20 else 1) * syrWeightedMax A m) :=
            Finset.sum_le_sum (fun k hk => mul_le_mul_of_nonneg_left (hpt k hk) (binomProb_nonneg _ _))
      _ = (∑ k ∈ Finset.range (2 * (d + 1) + 1),
            binomProb (d + 1) k * (if k ≤ d + 1 then gamma20 else 1)) * syrWeightedMax A m := by
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro k _; ring
  -- Evaluate the binomial average using `binomProb_half_ge (d + 1) ≥ 1/2`
  have havg :
      ∑ k ∈ Finset.range (2 * (d + 1) + 1),
          binomProb (d + 1) k * (if k ≤ d + 1 then gamma20 else 1) ≤
        1 - (1 - gamma20) / 2 := by
    have hrewrite :
        ∑ k ∈ Finset.range (2 * (d + 1) + 1),
            binomProb (d + 1) k * (if k ≤ d + 1 then gamma20 else 1) =
          (∑ k ∈ Finset.range (2 * (d + 1) + 1), binomProb (d + 1) k) -
            (1 - gamma20) * (∑ k ∈ Finset.range (d + 1 + 1), binomProb (d + 1) k) := by
      have hsplit := Finset.sum_range_add_sum_Ico
        (fun k => binomProb (d + 1) k * (if k ≤ d + 1 then gamma20 else 1))
        (by omega : d + 1 + 1 ≤ 2 * (d + 1) + 1)
      have hsplit1 := Finset.sum_range_add_sum_Ico
        (fun k => binomProb (d + 1) k) (by omega : d + 1 + 1 ≤ 2 * (d + 1) + 1)
      have hL :
          ∑ k ∈ Finset.range (d + 1 + 1),
              binomProb (d + 1) k * (if k ≤ d + 1 then gamma20 else 1) =
            gamma20 * ∑ k ∈ Finset.range (d + 1 + 1), binomProb (d + 1) k := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k hk
        rw [Finset.mem_range] at hk
        simp only [show k ≤ d + 1 by omega, ↓reduceIte]; ring
      have hR :
          ∑ k ∈ Finset.Ico (d + 1 + 1) (2 * (d + 1) + 1),
              binomProb (d + 1) k * (if k ≤ d + 1 then gamma20 else 1) =
            ∑ k ∈ Finset.Ico (d + 1 + 1) (2 * (d + 1) + 1), binomProb (d + 1) k := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [Finset.mem_Ico] at hk
        simp only [show ¬ k ≤ d + 1 by omega, ↓reduceIte, mul_one]
      rw [← hsplit, hL, hR, ← hsplit1]
      ring
    rw [hrewrite, sum_binomProb_eq_one]
    have hhalf := binomProb_half_ge (d + 1)
    have hδ0 : 0 ≤ 1 - gamma20 := le_of_lt (sub_pos.mpr gamma20_lt_one)
    nlinarith
  have hδ0 : 0 < 1 - gamma20 := sub_pos.mpr gamma20_lt_one
  have hδ1 : 1 - gamma20 < 1 := by linarith [gamma20_pos]
  have hcomp : 1 - (1 - gamma20) / 2 ≤ (1 - 1 / (K : ℝ)) * (1 - (1 - gamma20) / 8) := by nlinarith
  have hM_nn : 0 ≤ syrWeightedMax A m := le_of_lt (syrWeightedMax_pos A m)
  have hfinal :
      (1 - 1 / (K : ℝ)) * ((m : ℝ) ^ A * valDrop m ξ₀ 0 0) ≤
        (1 - 1 / (K : ℝ)) * ((1 - (1 - gamma20) / 8) * syrWeightedMax A m) := by
    calc
      (1 - 1 / (K : ℝ)) * ((m : ℝ) ^ A * valDrop m ξ₀ 0 0)
          ≤ (1 - (1 - gamma20) / 2) * syrWeightedMax A m :=
            le_trans hsum_le (mul_le_mul_of_nonneg_right havg hM_nn)
      _ ≤ ((1 - 1 / (K : ℝ)) * (1 - (1 - gamma20) / 8)) * syrWeightedMax A m :=
            mul_le_mul_of_nonneg_right hcomp hM_nn
      _ = (1 - 1 / (K : ℝ)) * ((1 - (1 - gamma20) / 8) * syrWeightedMax A m) := by ring
  exact le_of_mul_le_mul_left hfinal hKpos

private theorem case3Start_mono (A L : ℕ) {i j : ℕ} (h : i ≤ j) :
    case3Start A L i ≤ case3Start A L j := by
  induction h with
  | refl => exact le_rfl
  | @step k _ ih =>
    change case3Start A L i ≤ case3Start A L k + (128 * L * 20 ^ A * (case3Start A L k + 1) + 1)
    omega

private theorem case3Start_succ (A L i : ℕ) :
    case3Start A L (i + 1) = case3Start A L i + case3Width A L i := rfl

/-- Deterministic pigeonhole: if `whiteCount < L` on the `P = case3Start A L L` post-exit steps
and the walk stays above boundary `m - k ≥ 2`, then at least one of the `L` disjoint intervals
`[a_i, a_i + W_i)` is entirely non-white, forcing `isDeepBlack` at `a_i` with width `W_i - 1`. -/
private theorem exists_deepBlack_of_whiteCount_lt {A L m t₀ k₀ : ℕ} {ξ₀ : ZMod (3 ^ m)}
    (s : Fin (case3Start A L L) → Fin 3)
    (hbound : k₀ + prefixDrop s (case3Start A L L) + 2 ≤ m)
    (hlt : whiteCount m ξ₀ t₀ k₀ s < L) :
    ∃ i < L,
      isDeepBlack m ξ₀ (t₀ + case3Start A L i) (case3Width A L i - 1)
        (k₀ + prefixDrop s (case3Start A L i)) := by
  by_contra hnone
  push Not at hnone
  -- Every interval `[a_i, a_i + W_i)` (`i < L`) contains at least one white index `p_i : Fin P`
  have hex : ∀ i : Fin L, ∃ p : Fin (case3Start A L L),
      case3Start A L i.val ≤ p.val ∧ p.val < case3Start A L (i.val + 1) ∧
        isWhiteDrop m ξ₀ (t₀ + p.val) (k₀ + prefixDrop s p.val) := by
    intro i
    by_contra hno
    push Not at hno
    have haW : case3Start A L i.val + case3Width A L i.val ≤ case3Start A L L := by
      rw [← case3Start_succ]
      exact case3Start_mono A L (by omega)
    have hW1 : 1 ≤ case3Width A L i.val := by unfold case3Width; omega
    have hdb := black_run_rigidity t₀ k₀ s hbound hW1 haW (fun j hj => by
      have hp_lt : case3Start A L i.val + j < case3Start A L L := by omega
      have h := hno ⟨case3Start A L i.val + j, hp_lt⟩
      dsimp only at h
      exact h (by omega) (by rw [case3Start_succ]; omega))
    exact hnone i.val i.isLt hdb
  choose f hf_lo hf_hi hf_w using hex
  have hinj : Function.Injective f := by
    intro i₁ i₂ heq
    by_contra hne
    have hval : (f i₁).val = (f i₂).val := congrArg Fin.val heq
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt' | hgt'
    · have h1 := hf_hi i₁
      have h2 := hf_lo i₂
      have hm := case3Start_mono A L (by omega : i₁.val + 1 ≤ i₂.val)
      omega
    · have h1 := hf_hi i₂
      have h2 := hf_lo i₁
      have hm := case3Start_mono A L (by omega : i₂.val + 1 ≤ i₁.val)
      omega
  have hcard : L ≤ whiteCount m ξ₀ t₀ k₀ s := by
    unfold whiteCount
    have hsub : Finset.univ.image f ⊆
        Finset.univ.filter (fun p : Fin (case3Start A L L) =>
          isWhiteDrop m ξ₀ (t₀ + p.val) (k₀ + prefixDrop s p.val)) := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf_w i⟩
    calc
      L = (Finset.univ : Finset (Fin L)).card := by simp
      _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hinj).symm
      _ ≤ _ := Finset.card_le_card hsub
  omega

/-- Case 3 Helper 1: Unroll `d + 1` steps via 1D binomial + `P` steps via `Fin P → Fin 3`,
split at `g_tail = 19 * m / 20`, and apply the exact martingale bound. -/
private theorem case3_martingale_split {A L m d P : ℕ} {ξ₀ : ZMod (3 ^ m)}
    (hξ : ¬ ((3 : ZMod (3 ^ m)) ∣ ξ₀)) :
    (m : ℝ) ^ A * valDrop m ξ₀ 0 0 ≤
      ((m : ℝ) ^ A * badProb (d + 1 + P) (19 * m / 20) +
        (20 : ℝ) ^ A * gamma20 ^ L +
        (20 : ℝ) ^ A *
          ∑ k ∈ Finset.range (2 * (d + 1) + 1), binomProb (d + 1) k *
            ∑ s ∈ Finset.univ.filter (fun s : Fin P → Fin 3 =>
              k + prefixDrop s P < 19 * m / 20 ∧ whiteCount m ξ₀ (d + 1) k s < L),
              pathWeight s) * syrWeightedMax A m := by
  let g_tail : ℕ := 19 * m / 20
  have hM_nn : 0 ≤ syrWeightedMax A m := le_of_lt (syrWeightedMax_pos A m)
  have hunroll1 := valDrop_le_binom_sum m ξ₀ 0 0 (d + 1)
  simp only [zero_add] at hunroll1
  have hunroll2 :
      valDrop m ξ₀ 0 0 ≤
        ∑ k ∈ Finset.range (2 * (d + 1) + 1), binomProb (d + 1) k *
          (∑ s : Fin P → Fin 3,
            pathWeight s * pathCost m ξ₀ (d + 1) k s *
              valDrop m ξ₀ (d + 1 + P) (k + prefixDrop s P)) := by
    refine le_trans hunroll1 ?_
    apply Finset.sum_le_sum
    intro k _
    exact mul_le_mul_of_nonneg_left (valDrop_le_walk_sum m ξ₀ P (d + 1) k) (binomProb_nonneg _ _)
  have hsplit_inner : ∀ k ∈ Finset.range (2 * (d + 1) + 1),
      (m : ℝ) ^ A *
          (∑ s : Fin P → Fin 3,
            pathWeight s * pathCost m ξ₀ (d + 1) k s *
              valDrop m ξ₀ (d + 1 + P) (k + prefixDrop s P)) ≤
        ((m : ℝ) ^ A * ∑ s : Fin P → Fin 3,
            pathWeight s * (if g_tail ≤ k + prefixDrop s P then (1 : ℝ) else 0) +
          (20 : ℝ) ^ A *
            (gamma20 ^ L +
              ∑ s ∈ Finset.univ.filter (fun s : Fin P → Fin 3 =>
                k + prefixDrop s P < g_tail ∧ whiteCount m ξ₀ (d + 1) k s < L),
                pathWeight s)) * syrWeightedMax A m := by
    intro k _
    have hsp := (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun s : Fin P → Fin 3 => g_tail ≤ k + prefixDrop s P)
      (fun s => pathWeight s * pathCost m ξ₀ (d + 1) k s *
        valDrop m ξ₀ (d + 1 + P) (k + prefixDrop s P))).symm
    rw [hsp, mul_add]
    have htail_k :
        (m : ℝ) ^ A *
            ∑ s ∈ Finset.univ.filter (fun s : Fin P → Fin 3 => g_tail ≤ k + prefixDrop s P),
              pathWeight s * pathCost m ξ₀ (d + 1) k s *
                valDrop m ξ₀ (d + 1 + P) (k + prefixDrop s P) ≤
          (m : ℝ) ^ A *
            (∑ s : Fin P → Fin 3,
              pathWeight s * (if g_tail ≤ k + prefixDrop s P then (1 : ℝ) else 0)) *
            syrWeightedMax A m := by
      have h1 :
          ∑ s ∈ Finset.univ.filter (fun s : Fin P → Fin 3 => g_tail ≤ k + prefixDrop s P),
              pathWeight s * pathCost m ξ₀ (d + 1) k s *
                valDrop m ξ₀ (d + 1 + P) (k + prefixDrop s P) ≤
            (∑ s ∈ Finset.univ.filter (fun s : Fin P → Fin 3 => g_tail ≤ k + prefixDrop s P),
              pathWeight s) * syrWeightedMax A m := by
        rw [Finset.sum_mul]
        apply Finset.sum_le_sum
        intro s _
        have hpc : pathCost m ξ₀ (d + 1) k s ≤ 1 := pathCost_le_one _ _ _ _ _
        have hvd : valDrop m ξ₀ (d + 1 + P) (k + prefixDrop s P) ≤ syrWeightedMax A m :=
          le_trans (valDrop_le_one _ _ _ _) (syrWeightedMax_ge_one A m)
        have hpw : 0 ≤ pathWeight s := pathWeight_nonneg s
        have hvd_nn : 0 ≤ valDrop m ξ₀ (d + 1 + P) (k + prefixDrop s P) := valDrop_nonneg _ _ _ _
        calc
          pathWeight s * pathCost m ξ₀ (d + 1) k s *
              valDrop m ξ₀ (d + 1 + P) (k + prefixDrop s P)
              ≤ pathWeight s * 1 * syrWeightedMax A m :=
                mul_le_mul (mul_le_mul_of_nonneg_left hpc hpw) hvd hvd_nn (mul_nonneg hpw zero_le_one)
          _ = pathWeight s * syrWeightedMax A m := by ring
      have hf :
          ∑ s ∈ Finset.univ.filter (fun s : Fin P → Fin 3 => g_tail ≤ k + prefixDrop s P),
              pathWeight s =
            ∑ s : Fin P → Fin 3,
              pathWeight s * (if g_tail ≤ k + prefixDrop s P then (1 : ℝ) else 0) := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro s _; split_ifs <;> ring
      rw [hf] at h1
      have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ A)
      linarith
    have hmain_k :
        (m : ℝ) ^ A *
            ∑ s ∈ Finset.univ.filter (fun s : Fin P → Fin 3 => ¬ g_tail ≤ k + prefixDrop s P),
              pathWeight s * pathCost m ξ₀ (d + 1) k s *
                valDrop m ξ₀ (d + 1 + P) (k + prefixDrop s P) ≤
          (20 : ℝ) ^ A *
            (gamma20 ^ L +
              ∑ s ∈ Finset.univ.filter (fun s : Fin P → Fin 3 =>
                k + prefixDrop s P < g_tail ∧ whiteCount m ξ₀ (d + 1) k s < L),
                pathWeight s) *
            syrWeightedMax A m := by
      have hfilt :
          Finset.univ.filter (fun s : Fin P → Fin 3 => ¬ g_tail ≤ k + prefixDrop s P) =
            Finset.univ.filter (fun s : Fin P → Fin 3 => k + prefixDrop s P < g_tail) := by
        ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]
      have hle_cost :
          (m : ℝ) ^ A *
              ∑ s ∈ Finset.univ.filter (fun s : Fin P → Fin 3 => k + prefixDrop s P < g_tail),
                pathWeight s * pathCost m ξ₀ (d + 1) k s *
                  valDrop m ξ₀ (d + 1 + P) (k + prefixDrop s P) ≤
            (20 : ℝ) ^ A *
              (∑ s ∈ Finset.univ.filter (fun s : Fin P → Fin 3 => k + prefixDrop s P < g_tail),
                pathWeight s * pathCost m ξ₀ (d + 1) k s) *
              syrWeightedMax A m := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
        apply Finset.sum_le_sum
        intro s hs
        rw [Finset.mem_filter] at hs
        have hrem : m ≤ 20 * (m - (k + prefixDrop s P)) := by dsimp only [g_tail] at hs; omega
        have hrem_max : (m : ℝ) ≤ 20 * ((max (m - (k + prefixDrop s P)) 1 : ℕ) : ℝ) := by
          have hnat : m ≤ 20 * max (m - (k + prefixDrop s P)) 1 :=
            le_trans hrem (Nat.mul_le_mul_left 20 (le_max_left _ _))
          exact_mod_cast hnat
        have hpow_le : (m : ℝ) ^ A ≤
            (20 : ℝ) ^ A * ((max (m - (k + prefixDrop s P)) 1 : ℕ) : ℝ) ^ A := by
          rw [← mul_pow]
          exact pow_le_pow_left₀ (Nat.cast_nonneg m) hrem_max A
        have hvd_le : (m : ℝ) ^ A * valDrop m ξ₀ (d + 1 + P) (k + prefixDrop s P) ≤
            (20 : ℝ) ^ A * syrWeightedMax A m := by
          calc
            (m : ℝ) ^ A * valDrop m ξ₀ (d + 1 + P) (k + prefixDrop s P)
                ≤ ((20 : ℝ) ^ A * ((max (m - (k + prefixDrop s P)) 1 : ℕ) : ℝ) ^ A) *
                    valDrop m ξ₀ (d + 1 + P) (k + prefixDrop s P) :=
                  mul_le_mul_of_nonneg_right hpow_le (valDrop_nonneg _ _ _ _)
            _ = (20 : ℝ) ^ A *
                  (((max (m - (k + prefixDrop s P)) 1 : ℕ) : ℝ) ^ A *
                    valDrop m ξ₀ (d + 1 + P) (k + prefixDrop s P)) := by ring
            _ ≤ (20 : ℝ) ^ A * syrWeightedMax A m :=
                  mul_le_mul_of_nonneg_left (valDrop_le_weightedMax hξ _ _) (by positivity)
        have hwc_nn : 0 ≤ pathWeight s * pathCost m ξ₀ (d + 1) k s :=
          mul_nonneg (pathWeight_nonneg s) (pathCost_nonneg _ _ _ _ _)
        have := mul_le_mul_of_nonneg_left hvd_le hwc_nn
        linarith
      rw [hfilt]
      refine le_trans hle_cost ?_
      apply mul_le_mul_of_nonneg_right _ hM_nn
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hmc := sum_pathCost_le_gamma_pow_add m ξ₀ (d + 1) k L
        (fun s : Fin P → Fin 3 => k + prefixDrop s P < g_tail)
      have heq1 :
          ∑ s ∈ Finset.univ.filter (fun s : Fin P → Fin 3 => k + prefixDrop s P < g_tail),
              pathWeight s * pathCost m ξ₀ (d + 1) k s =
            ∑ s ∈ @Finset.filter (Fin P → Fin 3) (fun s => k + prefixDrop s P < g_tail)
                (Classical.decPred _) Finset.univ,
              pathWeight s * pathCost m ξ₀ (d + 1) k s := by
        apply Finset.sum_congr _ (fun _ _ => rfl)
        ext s; simp
      have heq2 :
          ∑ s ∈ Finset.univ.filter (fun s : Fin P → Fin 3 =>
              k + prefixDrop s P < g_tail ∧ whiteCount m ξ₀ (d + 1) k s < L), pathWeight s =
            ∑ s ∈ @Finset.filter (Fin P → Fin 3) (fun s =>
                k + prefixDrop s P < g_tail ∧ whiteCount m ξ₀ (d + 1) k s < L)
                (fun s => @instDecidableAnd _ _ (Classical.propDecidable _) (Nat.decLt _ _))
                Finset.univ,
              pathWeight s := by
        apply Finset.sum_congr _ (fun _ _ => rfl)
        ext s; simp
      rw [heq1, heq2]
      exact hmc
    linarith
  -- Sum over `k` and identify the tail with `badProb (d + 1 + P) g_tail`
  have htail_id :
      ∑ k ∈ Finset.range (2 * (d + 1) + 1), binomProb (d + 1) k *
          (∑ s : Fin P → Fin 3,
            pathWeight s * (if g_tail ≤ k + prefixDrop s P then (1 : ℝ) else 0)) =
        badProb (d + 1 + P) g_tail := by
    rw [sum_binom_pathWeight_totalDrop (d + 1) P P le_rfl (fun r => if g_tail ≤ r then (1 : ℝ) else 0)]
    rw [← sum_binomProb_tail_eq_badProb, Finset.sum_filter]
    apply Finset.sum_congr rfl; intro r _; split_ifs <;> ring
  let T_k : ℕ → ℝ := fun k =>
    ∑ s : Fin P → Fin 3, pathWeight s * (if g_tail ≤ k + prefixDrop s P then (1 : ℝ) else 0)
  let W_k : ℕ → ℝ := fun k =>
    ∑ s ∈ Finset.univ.filter (fun s : Fin P → Fin 3 =>
      k + prefixDrop s P < g_tail ∧ whiteCount m ξ₀ (d + 1) k s < L), pathWeight s
  have hsum_step :
      (m : ℝ) ^ A * valDrop m ξ₀ 0 0 ≤
        ∑ k ∈ Finset.range (2 * (d + 1) + 1), binomProb (d + 1) k *
          (((m : ℝ) ^ A * T_k k + (20 : ℝ) ^ A * (gamma20 ^ L + W_k k)) * syrWeightedMax A m) := by
    calc
      (m : ℝ) ^ A * valDrop m ξ₀ 0 0
          ≤ (m : ℝ) ^ A *
              ∑ k ∈ Finset.range (2 * (d + 1) + 1), binomProb (d + 1) k *
                (∑ s : Fin P → Fin 3,
                  pathWeight s * pathCost m ξ₀ (d + 1) k s *
                    valDrop m ξ₀ (d + 1 + P) (k + prefixDrop s P)) :=
            mul_le_mul_of_nonneg_left hunroll2 (by positivity)
      _ = ∑ k ∈ Finset.range (2 * (d + 1) + 1), binomProb (d + 1) k *
            ((m : ℝ) ^ A * ∑ s : Fin P → Fin 3,
              pathWeight s * pathCost m ξ₀ (d + 1) k s *
                valDrop m ξ₀ (d + 1 + P) (k + prefixDrop s P)) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro k _; ring
      _ ≤ _ := Finset.sum_le_sum (fun k hk =>
            mul_le_mul_of_nonneg_left (hsplit_inner k hk) (binomProb_nonneg _ _))
  have hsum_eq :
      ∑ k ∈ Finset.range (2 * (d + 1) + 1), binomProb (d + 1) k *
          (((m : ℝ) ^ A * T_k k + (20 : ℝ) ^ A * (gamma20 ^ L + W_k k)) * syrWeightedMax A m) =
        ((m : ℝ) ^ A * (∑ k ∈ Finset.range (2 * (d + 1) + 1), binomProb (d + 1) k * T_k k) +
          (20 : ℝ) ^ A * gamma20 ^ L *
            (∑ k ∈ Finset.range (2 * (d + 1) + 1), binomProb (d + 1) k) +
          (20 : ℝ) ^ A *
            (∑ k ∈ Finset.range (2 * (d + 1) + 1), binomProb (d + 1) k * W_k k)) *
          syrWeightedMax A m := by
    have hrew : ∀ k, binomProb (d + 1) k *
        (((m : ℝ) ^ A * T_k k + (20 : ℝ) ^ A * (gamma20 ^ L + W_k k)) * syrWeightedMax A m) =
        ((m : ℝ) ^ A * syrWeightedMax A m) * (binomProb (d + 1) k * T_k k) +
          ((20 : ℝ) ^ A * gamma20 ^ L * syrWeightedMax A m) * binomProb (d + 1) k +
          ((20 : ℝ) ^ A * syrWeightedMax A m) * (binomProb (d + 1) k * W_k k) := by
      intro k; ring
    simp_rw [hrew, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  rw [hsum_eq, htail_id, sum_binomProb_eq_one, mul_one] at hsum_step
  exact hsum_step

/-- Case 3 Helper 2: Deterministic pigeonhole + Vandermonde marginal union bound over `i < L`. -/
private theorem case3_union_bound {A L m d : ℕ} {ξ₀ : ZMod (3 ^ m)} :
    ∑ k ∈ Finset.range (2 * (d + 1) + 1), binomProb (d + 1) k *
        ∑ s ∈ Finset.univ.filter (fun s : Fin (case3Start A L L) → Fin 3 =>
          k + prefixDrop s (case3Start A L L) < 19 * m / 20 ∧ whiteCount m ξ₀ (d + 1) k s < L),
          pathWeight s ≤
      ∑ i ∈ Finset.range L,
        ∑ r ∈ Finset.range (2 * (d + 1 + case3Start A L i) + 1),
          binomProb (d + 1 + case3Start A L i) r *
            (if isDeepBlack m ξ₀ (d + 1 + case3Start A L i) (case3Width A L i - 1) r then
              (1 : ℝ) else 0) := by
  let g_tail : ℕ := 19 * m / 20
  let G : ℕ → ℕ → ℝ := fun k i =>
    ∑ s : Fin (case3Start A L L) → Fin 3,
      pathWeight s *
        (if isDeepBlack m ξ₀ (d + 1 + case3Start A L i) (case3Width A L i - 1)
            (k + prefixDrop s (case3Start A L i)) then (1 : ℝ) else 0)
  have hinner_ub : ∀ k ∈ Finset.range (2 * (d + 1) + 1),
      ∑ s ∈ Finset.univ.filter (fun s : Fin (case3Start A L L) → Fin 3 =>
          k + prefixDrop s (case3Start A L L) < g_tail ∧ whiteCount m ξ₀ (d + 1) k s < L),
          pathWeight s ≤
        ∑ i ∈ Finset.range L, G k i := by
    intro k _
    dsimp only [G]
    rw [Finset.sum_comm, Finset.sum_filter]
    apply Finset.sum_le_sum
    intro s _
    by_cases hcond : k + prefixDrop s (case3Start A L L) < g_tail ∧ whiteCount m ξ₀ (d + 1) k s < L
    · simp only [hcond, and_self, ↓reduceIte]
      have hbd_s : k + prefixDrop s (case3Start A L L) + 2 ≤ m := by
        dsimp only [g_tail] at hcond; omega
      rcases exists_deepBlack_of_whiteCount_lt s hbd_s hcond.2 with ⟨i, hiL, hdb⟩
      refine le_trans ?_ (Finset.single_le_sum (f := fun j =>
          pathWeight s *
            (if isDeepBlack m ξ₀ (d + 1 + case3Start A L j) (case3Width A L j - 1)
                (k + prefixDrop s (case3Start A L j)) then (1 : ℝ) else 0))
        (fun j _ => mul_nonneg (pathWeight_nonneg s) (by split_ifs <;> norm_num))
        (Finset.mem_range.mpr hiL))
      simp [hdb]
    · simp only [hcond, ↓reduceIte]
      exact Finset.sum_nonneg (fun j _ =>
        mul_nonneg (pathWeight_nonneg s) (by split_ifs <;> norm_num))
  have hstep1 :
      ∑ k ∈ Finset.range (2 * (d + 1) + 1), binomProb (d + 1) k *
          ∑ s ∈ Finset.univ.filter (fun s : Fin (case3Start A L L) → Fin 3 =>
            k + prefixDrop s (case3Start A L L) < g_tail ∧ whiteCount m ξ₀ (d + 1) k s < L),
            pathWeight s ≤
        ∑ k ∈ Finset.range (2 * (d + 1) + 1), binomProb (d + 1) k * ∑ i ∈ Finset.range L, G k i :=
    Finset.sum_le_sum (fun k hk =>
      mul_le_mul_of_nonneg_left (hinner_ub k hk) (binomProb_nonneg _ _))
  have hstep2 :
      ∑ k ∈ Finset.range (2 * (d + 1) + 1), binomProb (d + 1) k * ∑ i ∈ Finset.range L, G k i =
        ∑ i ∈ Finset.range L,
          ∑ k ∈ Finset.range (2 * (d + 1) + 1), binomProb (d + 1) k * G k i := by
    simp_rw [Finset.mul_sum]
    exact Finset.sum_comm
  have hstep3 :
      ∑ i ∈ Finset.range L,
          ∑ k ∈ Finset.range (2 * (d + 1) + 1), binomProb (d + 1) k * G k i =
        ∑ i ∈ Finset.range L,
          ∑ r ∈ Finset.range (2 * (d + 1 + case3Start A L i) + 1),
            binomProb (d + 1 + case3Start A L i) r *
              (if isDeepBlack m ξ₀ (d + 1 + case3Start A L i) (case3Width A L i - 1) r then
                (1 : ℝ) else 0) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    dsimp only [G]
    exact sum_binom_pathWeight_totalDrop (d + 1) (case3Start A L L) (case3Start A L i)
      (case3Start_mono A L (le_of_lt hi))
      (fun r => if isDeepBlack m ξ₀ (d + 1 + case3Start A L i) (case3Width A L i - 1) r then
        (1 : ℝ) else 0)
  exact le_trans hstep1 (le_of_eq (hstep2.trans hstep3))

/-- Case 3 Helper 3: Per-interval bound for fixed `i < L` via ceiling Chernoff + spaced
anti-concentration (`B = 2 * (a_i + 1)`, `W = W_i`). -/
private theorem case3_per_interval_bound {A L m d i : ℕ} {ξ₀ : ZMod (3 ^ m)} {w₀ : ℤ}
    (hL1 : 1 ≤ L) (hi : i < L)
    (hu0 : ((4 : ℤ) ^ d * w₀ : ZMod (3 ^ m)) = freqDrop m ξ₀ 1 0)
    (hsmall0 : 20 * |(4 : ℤ) ^ d * w₀| < ((3 ^ m : ℕ) : ℤ))
    (hnd : ¬ ((4 : ℤ) ∣ w₀))
    (hd_9P : 9 * case3Start A L L + 16 ≤ d)
    (h93_bd : (93 / 100 : ℝ) ^ d ≤ (1 / (10 * (L : ℝ) * (20 : ℝ) ^ A)) ^ 9)
    (hd_sqrt : (40 * 20 ^ A * L * (case3Start A L L + 1)) ^ 2 ≤ d) :
    (20 : ℝ) ^ A *
        ∑ r ∈ Finset.range (2 * (d + 1 + case3Start A L i) + 1),
          binomProb (d + 1 + case3Start A L i) r *
            (if isDeepBlack m ξ₀ (d + 1 + case3Start A L i) (case3Width A L i - 1) r then
              (1 : ℝ) else 0) ≤
      (1 / 10 + 1 / 32 + 1 / 10 : ℝ) / (L : ℝ) := by
  let P : ℕ := case3Start A L L
  let ai : ℕ := case3Start A L i
  let Wi : ℕ := case3Width A L i
  let ti : ℕ := d + 1 + ai
  have hai_le_P : ai ≤ P := case3Start_mono A L (le_of_lt hi)
  have hWi_ge : 1 ≤ Wi := by dsimp only [Wi, case3Width]; omega
  let S_lo := (Finset.range (2 * ti + 1)).filter (fun r =>
    r ≤ (5 * d) / 4 ∧ isDeepBlack m ξ₀ ti (Wi - 1) r)
  have hsplit_r :
      ∑ r ∈ Finset.range (2 * ti + 1),
          binomProb ti r * (if isDeepBlack m ξ₀ ti (Wi - 1) r then (1 : ℝ) else 0) ≤
        badProb ti ((5 * d) / 4) + ∑ r ∈ S_lo, binomProb ti r := by
    rw [← sum_binomProb_tail_eq_badProb]
    have h1 := (Finset.sum_filter_add_sum_filter_not (Finset.range (2 * ti + 1))
      (fun r => (5 * d) / 4 ≤ r)
      (fun r => binomProb ti r * (if isDeepBlack m ξ₀ ti (Wi - 1) r then (1 : ℝ) else 0))).symm
    rw [h1]
    have hhi :
        ∑ r ∈ (Finset.range (2 * ti + 1)).filter ((5 * d) / 4 ≤ ·),
            binomProb ti r * (if isDeepBlack m ξ₀ ti (Wi - 1) r then (1 : ℝ) else 0) ≤
          ∑ r ∈ (Finset.range (2 * ti + 1)).filter ((5 * d) / 4 ≤ ·), binomProb ti r := by
      apply Finset.sum_le_sum
      intro r _
      split_ifs
      · linarith
      · linarith [binomProb_nonneg ti r]
    have hlo :
        ∑ r ∈ (Finset.range (2 * ti + 1)).filter (fun r => ¬ (5 * d) / 4 ≤ r),
            binomProb ti r * (if isDeepBlack m ξ₀ ti (Wi - 1) r then (1 : ℝ) else 0) ≤
          ∑ r ∈ S_lo, binomProb ti r := by
      rw [Finset.sum_filter]
      have hrew :
          ∑ r ∈ Finset.range (2 * ti + 1),
              (if ¬ (5 * d) / 4 ≤ r then
                binomProb ti r * (if isDeepBlack m ξ₀ ti (Wi - 1) r then (1 : ℝ) else 0)
              else 0) =
            ∑ r ∈ (Finset.range (2 * ti + 1)).filter (fun r =>
                ¬ (5 * d) / 4 ≤ r ∧ isDeepBlack m ξ₀ ti (Wi - 1) r),
              binomProb ti r := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro r _
        by_cases h1 : ¬ (5 * d) / 4 ≤ r <;> by_cases h2 : isDeepBlack m ξ₀ ti (Wi - 1) r <;>
          simp [h1, h2]
      rw [hrew]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun r hr => by
          rw [Finset.mem_filter] at hr ⊢
          exact ⟨hr.1, by omega, hr.2.2⟩)
        (fun r _ _ => binomProb_nonneg ti r)
    linarith
  have hB1 : (20 : ℝ) ^ A * badProb ti ((5 * d) / 4) ≤ (1 / 10 : ℝ) / (L : ℝ) := by
    have h9le8 : 9 * ti ≤ 8 * ((5 * d) / 4) := by dsimp only [ti, ai, P] at hai_le_P ⊢; omega
    have hbp9 := badProb_pow_nine_le h9le8
    have hd_le_5d : d ≤ (5 * d) / 4 := by omega
    have h93_le : (93 / 100 : ℝ) ^ ((5 * d) / 4) ≤ (93 / 100 : ℝ) ^ d :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hd_le_5d
    have hbp_le : badProb ti ((5 * d) / 4) ≤ 1 / (10 * (L : ℝ) * (20 : ℝ) ^ A) := by
      by_contra hgt
      push Not at hgt
      have hlt9 := pow_lt_pow_left₀ hgt
        (by positivity : (0 : ℝ) ≤ 1 / (10 * (L : ℝ) * (20 : ℝ) ^ A)) (by decide : 9 ≠ 0)
      linarith
    have hmul := mul_le_mul_of_nonneg_left hbp_le (by positivity : (0 : ℝ) ≤ (20 : ℝ) ^ A)
    have h20 : (20 : ℝ) ^ A ≠ 0 := by positivity
    have hLne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have heq : (20 : ℝ) ^ A * (1 / (10 * (L : ℝ) * (20 : ℝ) ^ A)) = (1 / 10 : ℝ) / (L : ℝ) := by
      field_simp
    linarith
  have hspaced :
      ∑ r ∈ S_lo, binomProb ti r ≤
        2 * ((2 * (ai + 1) : ℕ) : ℝ) / Real.sqrt ((ti : ℝ) + 1) +
          2 * ((2 * (ai + 1) : ℕ) : ℝ) / (Wi : ℝ) := by
    apply sum_binomProb_spaced_le hWi_ge
    · intro r hr
      have hr' := (Finset.mem_filter.mp hr).1
      rw [Finset.mem_range] at hr'; omega
    · intro a
      have hWi_eq : Wi = (Wi - 1) + 1 := by omega
      have hcard := deepBlack_interval_card_le (p := ai) (q := Wi - 1) hu0 hsmall0 hnd S_lo
        (fun k hk => (Finset.mem_filter.mp hk).2) a
      rwa [← hWi_eq] at hcard
  have hB2a : (20 : ℝ) ^ A * (2 * ((2 * (ai + 1) : ℕ) : ℝ) / (Wi : ℝ)) ≤
      (1 / 32 : ℝ) / (L : ℝ) := by
    have hWi_geR : (128 : ℝ) * (L : ℝ) * (20 : ℝ) ^ A * ((ai : ℝ) + 1) ≤ (Wi : ℝ) := by
      have hnat : 128 * L * 20 ^ A * (ai + 1) ≤ Wi := by dsimp only [Wi, ai, case3Width]; omega
      exact_mod_cast hnat
    have hWi_pos : (0 : ℝ) < (Wi : ℝ) := Nat.cast_pos.mpr (by omega)
    have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
    have hcast : ((2 * (ai + 1) : ℕ) : ℝ) = 2 * ((ai : ℝ) + 1) := by push_cast; ring
    rw [hcast, mul_div_assoc', div_le_div_iff₀ hWi_pos hL_pos]
    nlinarith
  have hB2b : (20 : ℝ) ^ A * (2 * ((2 * (ai + 1) : ℕ) : ℝ) / Real.sqrt ((ti : ℝ) + 1)) ≤
      (1 / 10 : ℝ) / (L : ℝ) := by
    have hsq_pos : (0 : ℝ) < Real.sqrt ((ti : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
    have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsqrt_ge : (40 : ℝ) * (20 : ℝ) ^ A * (L : ℝ) * ((P : ℝ) + 1) ≤
        Real.sqrt ((ti : ℝ) + 1) := by
      have hsq : ((40 : ℝ) * (20 : ℝ) ^ A * (L : ℝ) * ((P : ℝ) + 1)) ^ 2 ≤ (ti : ℝ) + 1 := by
        have hnat : (40 * 20 ^ A * L * (P + 1)) ^ 2 ≤ ti + 1 := by dsimp only [ti, P]; omega
        have hcast : (((40 * 20 ^ A * L * (P + 1)) ^ 2 : ℕ) : ℝ) ≤ ((ti + 1 : ℕ) : ℝ) := by
          exact_mod_cast hnat
        have hD : (((40 * 20 ^ A * L * (P + 1)) ^ 2 : ℕ) : ℝ) =
            ((40 : ℝ) * (20 : ℝ) ^ A * (L : ℝ) * ((P : ℝ) + 1)) ^ 2 := by
          push_cast; ring
        rw [← hD]; simpa using hcast
      have h1 := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (by positivity)] at h1
    have hai_leR : (ai : ℝ) + 1 ≤ (P : ℝ) + 1 := by
      have : ai + 1 ≤ P + 1 := by omega
      exact_mod_cast this
    have hcast : ((2 * (ai + 1) : ℕ) : ℝ) = 2 * ((ai : ℝ) + 1) := by push_cast; ring
    rw [hcast, mul_div_assoc', div_le_div_iff₀ hsq_pos hL_pos]
    nlinarith [show (0 : ℝ) ≤ (20 : ℝ) ^ A * (L : ℝ) by positivity]
  have hcomb :
      (20 : ℝ) ^ A *
          ∑ r ∈ Finset.range (2 * ti + 1),
            binomProb ti r * (if isDeepBlack m ξ₀ ti (Wi - 1) r then (1 : ℝ) else 0) ≤
        (20 : ℝ) ^ A * badProb ti ((5 * d) / 4) +
          (20 : ℝ) ^ A * (2 * ((2 * (ai + 1) : ℕ) : ℝ) / Real.sqrt ((ti : ℝ) + 1)) +
          (20 : ℝ) ^ A * (2 * ((2 * (ai + 1) : ℕ) : ℝ) / (Wi : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_left (le_trans hsplit_r (add_le_add le_rfl hspaced))
      (by positivity : (0 : ℝ) ≤ (20 : ℝ) ^ A)
    linarith
  have hdiv_add :
      (1 / 10 : ℝ) / (L : ℝ) + (1 / 10 : ℝ) / (L : ℝ) + (1 / 32 : ℝ) / (L : ℝ) =
        (1 / 10 + 1 / 32 + 1 / 10 : ℝ) / (L : ℝ) := by ring
  linarith

/-- **Case 3 (Large Black Root)**: for fixed `A ≥ 1` and `K ≥ 4`, there exists a threshold `M₃`
such that for EVERY `m ≥ M₃` and EVERY primitive `ξ₀ : ZMod (3^m)` whose root `(0, 0)` has
small-angle witness `u₀ = 4^d * w₀` (`4 ∤ w₀`) with `m < K * A * (2 * d + 4)`,
`m^A * valDrop m ξ₀ 0 0 ≤ (1 / 2) * syrWeightedMax A m`. -/
theorem exists_case3_large_black_threshold (A K : ℕ) (hA : 1 ≤ A) (hK : 4 ≤ K) :
    ∃ M₃ : ℕ, ∀ m : ℕ, M₃ ≤ m →
      ∀ (ξ₀ : ZMod (3 ^ m)), ¬ ((3 : ZMod (3 ^ m)) ∣ ξ₀) →
        ∀ (d : ℕ) (w₀ : ℤ),
          ((4 : ℤ) ^ d * w₀ : ZMod (3 ^ m)) = freqDrop m ξ₀ 1 0 →
          20 * |(4 : ℤ) ^ d * w₀| < ((3 ^ m : ℕ) : ℤ) →
          ¬ ((4 : ℤ) ∣ w₀) →
          m < K * A * (2 * d + 4) →
          (m : ℝ) ^ A * valDrop m ξ₀ 0 0 ≤ (1 / 2 : ℝ) * syrWeightedMax A m := by
  -- Step 1: Choose `L ≥ 1` depending ONLY on `A` so `gamma20^L ≤ 1 / (8 * 20^A)`
  have hlim_g : Filter.Tendsto (fun n : ℕ => gamma20 ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt gamma20_pos) gamma20_lt_one
  rcases (Metric.tendsto_atTop.mp hlim_g) (1 / (8 * (20 : ℝ) ^ A)) (by positivity) with ⟨L₀, hL₀⟩
  let L : ℕ := max L₀ 1
  have hL1 : 1 ≤ L := le_max_right _ _
  have hgammaL : gamma20 ^ L ≤ 1 / (8 * (20 : ℝ) ^ A) := by
    have hd := hL₀ L (le_max_left _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg (le_of_lt gamma20_pos) L)] at hd
    exact le_of_lt hd
  -- Step 2: Fix constant schedule `P := case3Start A L L` and thresholds `Q_tail, D_ceil, D_sqrt`
  let P : ℕ := case3Start A L L
  have h93_0 : (0 : ℝ) ≤ 93 / 100 := by norm_num
  have h93_1 : (93 / 100 : ℝ) < 1 := by norm_num
  rcases exists_pow_mul_const_pow_le (9 * A) h93_0 h93_1
      (by positivity : (0 : ℝ) < (1 / 10 : ℝ) ^ 9 / (4 : ℝ) ^ (9 * A)) with ⟨Q_tail, hQ_tail⟩
  have hlim_93 : Filter.Tendsto (fun n : ℕ => (93 / 100 : ℝ) ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one h93_0 h93_1
  rcases (Metric.tendsto_atTop.mp hlim_93) ((1 / (10 * (L : ℝ) * (20 : ℝ) ^ A)) ^ 9)
      (by positivity) with ⟨D_ceil, hD_ceil⟩
  let D_sqrt : ℕ := (40 * 20 ^ A * L * (P + 1)) ^ 2
  let D_req : ℕ := max (max D_ceil D_sqrt) (9 * P + 16)
  let M₃ : ℕ := max (max (max 100 (8 * K * A)) (max (25 * (P + 2)) (2 * Q_tail + 4)))
    (4 * K * A * D_req + 4 * K * A)
  refine ⟨M₃, ?_⟩
  intro m hm ξ₀ hξ d w₀ hu0 hsmall0 hnd hlarge
  have hm_100 : 100 ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
    (le_trans (le_max_left _ _) hm)
  have hm_25P : 25 * (P + 2) ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_trans (le_max_left _ _) hm)
  have hm_Qt : 2 * Q_tail + 4 ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
    (le_trans (le_max_left _ _) hm)
  have hw0_ne : w₀ ≠ 0 := by
    have hu0_cast : (((4 : ℤ) ^ d * w₀ : ℤ) : ZMod (3 ^ m)) = freqDrop m ξ₀ 1 0 := by
      simpa using hu0
    have hu0_ne := black_witness_ne_zero (by omega : 1 ≤ m) hξ hu0_cast
    intro h; subst h; simp at hu0_ne
  have h5d : 5 * d < 4 * m := black_width_bound hw0_ne hsmall0
  have hd_lo : D_req ≤ d := by
    have hm_ge2 : 4 * K * A * D_req + 4 * K * A ≤ m := le_trans (le_max_right _ _) hm
    have hKA_pos : 0 < K * A := by nlinarith
    nlinarith
  have hd_ceil : D_ceil ≤ d := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hd_lo
  have hd_sqrt : D_sqrt ≤ d := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hd_lo
  have hd_9P : 9 * P + 16 ≤ d := le_trans (le_max_right _ _) hd_lo
  have h93_bd : (93 / 100 : ℝ) ^ d ≤ (1 / (10 * (L : ℝ) * (20 : ℝ) ^ A)) ^ 9 := by
    have hd := hD_ceil d hd_ceil
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg h93_0 d)] at hd
    exact le_of_lt hd
  -- Piece 1: `m^A * badProb (d + 1 + P) (19*m / 20) ≤ 1/10`
  have hP1 : (m : ℝ) ^ A * badProb (d + 1 + P) (19 * m / 20) ≤ 1 / 10 := by
    have h9le8 : 9 * (d + 1 + P) ≤ 8 * (19 * m / 20) := by omega
    have hbp9 := badProb_pow_nine_le h9le8
    have h93_le : (93 / 100 : ℝ) ^ (19 * m / 20) ≤ (93 / 100 : ℝ) ^ (m / 2) :=
      pow_le_pow_of_le_one h93_0 (le_of_lt h93_1) (by omega)
    have hm_le : (m : ℝ) ≤ 4 * ((m / 2 : ℕ) : ℝ) := by
      have : m ≤ 4 * (m / 2) := by omega
      exact_mod_cast this
    have hpow_le : ((m : ℝ) ^ A) ^ 9 ≤ (4 : ℝ) ^ (9 * A) * ((m / 2 : ℕ) : ℝ) ^ (9 * A) := by
      rw [← pow_mul, mul_comm A 9, ← mul_pow]
      exact pow_le_pow_left₀ (Nat.cast_nonneg m) hm_le (9 * A)
    have hq_bd := hQ_tail (m / 2) (by omega)
    have hbp_nn : 0 ≤ badProb (d + 1 + P) (19 * m / 20) := by
      rw [← sum_binomProb_tail_eq_badProb]
      exact Finset.sum_nonneg (fun k _ => binomProb_nonneg _ _)
    have h9 : ((m : ℝ) ^ A * badProb (d + 1 + P) (19 * m / 20)) ^ 9 ≤ (1 / 10 : ℝ) ^ 9 := by
      rw [mul_pow]
      calc
        ((m : ℝ) ^ A) ^ 9 * (badProb (d + 1 + P) (19 * m / 20)) ^ 9
            ≤ ((4 : ℝ) ^ (9 * A) * ((m / 2 : ℕ) : ℝ) ^ (9 * A)) * (93 / 100 : ℝ) ^ (m / 2) :=
              mul_le_mul hpow_le (le_trans hbp9 h93_le)
                (pow_nonneg hbp_nn 9) (by positivity)
        _ = (4 : ℝ) ^ (9 * A) * (((m / 2 : ℕ) : ℝ) ^ (9 * A) * (93 / 100 : ℝ) ^ (m / 2)) := by ring
        _ ≤ (4 : ℝ) ^ (9 * A) * ((1 / 10 : ℝ) ^ 9 / (4 : ℝ) ^ (9 * A)) :=
              mul_le_mul_of_nonneg_left hq_bd (by positivity)
        _ = (1 / 10 : ℝ) ^ 9 := by field_simp
    by_contra hgt
    push Not at hgt
    have := pow_lt_pow_left₀ hgt (by norm_num : (0 : ℝ) ≤ 1 / 10) (by decide : 9 ≠ 0)
    linarith
  -- Piece 2: `20^A * gamma20^L ≤ 1/8`
  have hP2 : (20 : ℝ) ^ A * gamma20 ^ L ≤ 1 / 8 := by
    have := mul_le_mul_of_nonneg_left hgammaL (by positivity : (0 : ℝ) ≤ (20 : ℝ) ^ A)
    have h20 : (20 : ℝ) ^ A ≠ 0 := by positivity
    have heq : (20 : ℝ) ^ A * (1 / (8 * (20 : ℝ) ^ A)) = 1 / 8 := by field_simp
    linarith
  -- Piece 3: Combine `case3_union_bound` and `case3_per_interval_bound`
  have hP3 :
      (20 : ℝ) ^ A *
          ∑ k ∈ Finset.range (2 * (d + 1) + 1), binomProb (d + 1) k *
            ∑ s ∈ Finset.univ.filter (fun s : Fin P → Fin 3 =>
              k + prefixDrop s P < 19 * m / 20 ∧ whiteCount m ξ₀ (d + 1) k s < L),
              pathWeight s ≤
        1 / 10 + 1 / 32 + 1 / 10 := by
    calc
      (20 : ℝ) ^ A *
          ∑ k ∈ Finset.range (2 * (d + 1) + 1), binomProb (d + 1) k *
            ∑ s ∈ Finset.univ.filter (fun s : Fin P → Fin 3 =>
              k + prefixDrop s P < 19 * m / 20 ∧ whiteCount m ξ₀ (d + 1) k s < L),
              pathWeight s
          ≤ (20 : ℝ) ^ A *
              ∑ i ∈ Finset.range L,
                ∑ r ∈ Finset.range (2 * (d + 1 + case3Start A L i) + 1),
                  binomProb (d + 1 + case3Start A L i) r *
                    (if isDeepBlack m ξ₀ (d + 1 + case3Start A L i) (case3Width A L i - 1) r then
                      (1 : ℝ) else 0) :=
            mul_le_mul_of_nonneg_left case3_union_bound (by positivity)
      _ = ∑ i ∈ Finset.range L,
            (20 : ℝ) ^ A *
              ∑ r ∈ Finset.range (2 * (d + 1 + case3Start A L i) + 1),
                binomProb (d + 1 + case3Start A L i) r *
                  (if isDeepBlack m ξ₀ (d + 1 + case3Start A L i) (case3Width A L i - 1) r then
                    (1 : ℝ) else 0) := by rw [Finset.mul_sum]
      _ ≤ ∑ _i ∈ Finset.range L, ((1 / 10 + 1 / 32 + 1 / 10 : ℝ) / (L : ℝ)) :=
            Finset.sum_le_sum (fun i hi =>
              case3_per_interval_bound hL1 (Finset.mem_range.mp hi) hu0 hsmall0 hnd
                hd_9P h93_bd hd_sqrt)
      _ = (L : ℝ) * ((1 / 10 + 1 / 32 + 1 / 10 : ℝ) / (L : ℝ)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = 1 / 10 + 1 / 32 + 1 / 10 := by
            have hLne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            field_simp
  -- Assemble with `case3_martingale_split`
  have hmart := case3_martingale_split (A := A) (L := L) (d := d) (P := P) hξ
  have htot :
      (m : ℝ) ^ A * badProb (d + 1 + P) (19 * m / 20) +
        (20 : ℝ) ^ A * gamma20 ^ L +
        (20 : ℝ) ^ A *
          ∑ k ∈ Finset.range (2 * (d + 1) + 1), binomProb (d + 1) k *
            ∑ s ∈ Finset.univ.filter (fun s : Fin P → Fin 3 =>
              k + prefixDrop s P < 19 * m / 20 ∧ whiteCount m ξ₀ (d + 1) k s < L),
              pathWeight s ≤ 1 / 2 := by
    linarith
  exact le_trans hmart (mul_le_mul_of_nonneg_right htot (le_of_lt (syrWeightedMax_pos A m)))

/-- **Tao (2019), Proposition 1.17 (Unconditional Super-Polynomial Fourier Decay)**:
for EVERY `A : ℕ`, there exists `C > 0` such that for ALL `m ≥ 1` and ALL primitive
frequencies `ξ : ZMod (3^m)` (`¬ (3 ∣ ξ)`),
`‖syrCharFun m ξ‖ ≤ C * (m : ℝ) ^ (-(A : ℝ))`. -/
theorem tao_prop_117 :
    ∀ A : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ m : ℕ, 1 ≤ m → ∀ ξ : ZMod (3 ^ m), ¬ ((3 : ZMod (3 ^ m)) ∣ ξ) →
        ‖syrCharFun m ξ‖ ≤ C * (m : ℝ) ^ (-(A : ℝ)) := by
  intro A
  by_cases hA0 : A = 0
  · subst hA0
    refine ⟨1, zero_lt_one, fun m _ ξ _ => ?_⟩
    simpa using norm_syrCharFun_le_one m ξ
  · have hA : 1 ≤ A := by omega
    have hδ0 : 0 < 1 - gamma20 := sub_pos.mpr gamma20_lt_one
    rcases exists_nat_gt (4 / (1 - gamma20)) with ⟨K₀, hK₀⟩
    let K : ℕ := max K₀ 4
    have hK4 : 4 ≤ K := le_max_right _ _
    have hK_delta : 1 / (K : ℝ) < (1 - gamma20) / 4 := by
      have hK_gt : 4 / (1 - gamma20) < (K : ℝ) :=
        lt_of_lt_of_le hK₀ (by exact_mod_cast le_max_left K₀ 4)
      have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [div_lt_div_iff₀ hK_pos (by norm_num)]
      have hmul := (div_lt_iff₀ hδ0).mp hK_gt
      linarith
    rcases exists_case3_large_black_threshold A K hA hK4 with ⟨M₃, hM₃⟩
    let m₀ : ℕ := max (max 2 (K * A * 2)) M₃
    have hstep_lt : ∀ m : ℕ, m₀ < m → (m : ℝ) ^ A * syrMaxPrim m < syrWeightedMax A m := by
      intro m hm
      have hm2 : 2 ≤ m := by omega
      have hm_c1 : K * A * 2 ≤ m := by omega
      have hm_c3 : M₃ ≤ m := by omega
      have hm_pos : (0 : ℝ) < (m : ℝ) ^ A := by positivity
      have hbound_all : ∀ ξ : ZMod (3 ^ m), ¬ ((3 : ZMod (3 ^ m)) ∣ ξ) →
          ‖syrCharFun m ξ‖ ≤
            ((1 - (1 - gamma20) / 8) * syrWeightedMax A m) / (m : ℝ) ^ A := by
        intro ξ hξ
        rw [le_div_iff₀ hm_pos, mul_comm]
        have hval_eq : valDrop m ξ 0 0 = ‖syrCharFun m ξ‖ := by
          unfold valDrop
          simp only [Nat.sub_zero, show ¬ m ≤ 1 by omega, ↓reduceIte, freqDrop_zero_zero]
        rw [← hval_eq]
        by_cases hwhite : isWhiteDrop m ξ 0 0
        · exact case1_white_contraction hξ hA hK4 hK_delta hm_c1 hwhite
        · have hsm : isSmallAngle m (freqDrop m ξ 1 0) := by
            by_contra hnsm
            exact hwhite ⟨by omega, hnsm⟩
          rcases hsm with ⟨u₀, hu₀_eq, hu₀_small⟩
          have hu₀_ne : u₀ ≠ 0 := black_witness_ne_zero (by omega) hξ hu₀_eq
          rcases exists_pow_four_mul_not_dvd hu₀_ne with ⟨d, w₀, rfl, hnd⟩
          have hu₀_cast : ((4 : ℤ) ^ d * w₀ : ZMod (3 ^ m)) = freqDrop m ξ 1 0 := by
            simpa using hu₀_eq
          by_cases hshort : K * A * (2 * d + 4) ≤ m
          · exact case2_small_black_contraction hξ hA hK4 hK_delta hu₀_cast hu₀_small hnd hshort
          · have h3 := hM₃ m hm_c3 ξ hξ d w₀ hu₀_cast hu₀_small hnd (by omega)
            have hhalf : (1 / 2 : ℝ) ≤ 1 - (1 - gamma20) / 8 := by linarith [gamma20_pos]
            exact le_trans h3 (mul_le_mul_of_nonneg_right hhalf (le_of_lt (syrWeightedMax_pos A m)))
      have hmax_le : syrMaxPrim m ≤
          ((1 - (1 - gamma20) / 8) * syrWeightedMax A m) / (m : ℝ) ^ A :=
        (syrMaxPrim_le_iff (by omega)).mpr hbound_all
      have hmul_le : (m : ℝ) ^ A * syrMaxPrim m ≤ (1 - (1 - gamma20) / 8) * syrWeightedMax A m := by
        have := (le_div_iff₀ hm_pos).mp hmax_le
        linarith
      have hM_pos : 0 < syrWeightedMax A m := syrWeightedMax_pos A m
      nlinarith
    have hglobal := syrWeightedMax_le_of_step_lt hstep_lt
    refine ⟨syrWeightedMax A m₀, syrWeightedMax_pos A m₀, fun m hm ξ hξ => ?_⟩
    have hnorm_le : (m : ℝ) ^ A * ‖syrCharFun m ξ‖ ≤ syrWeightedMax A m₀ := by
      calc
        (m : ℝ) ^ A * ‖syrCharFun m ξ‖
            ≤ (m : ℝ) ^ A * syrMaxPrim m :=
              mul_le_mul_of_nonneg_left (norm_syrCharFun_le_syrMaxPrim hm hξ) (by positivity)
        _ ≤ syrWeightedMax A m := pow_mul_syrMaxPrim_le_syrWeightedMax A hm le_rfl
        _ ≤ syrWeightedMax A m₀ := hglobal m
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hrpow : (m : ℝ) ^ (-(A : ℝ)) = ((m : ℝ) ^ A)⁻¹ := by
      rw [Real.rpow_neg (le_of_lt hm_pos), Real.rpow_natCast]
    rw [hrpow, ← div_eq_mul_inv, le_div_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) ^ A)]
    linarith

end Prop117Proof
