module

public import Collatz.LagariasWeissLaw
public import Collatz.TaoFLLN
public import Collatz.TaoNaturalDensityCore
public import Collatz.TaoProp108
public import Collatz.TaoProp114
public import Collatz.TaoSection2

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sharp Cramér–Lundberg Linear Peak-Excursion Laws for Collatz and Syracuse Orbits

Building unconditionally on `Collatz.LagariasWeissLaw`, `Collatz.TaoFLLN`,
`Collatz.TaoNaturalDensityCore`, `Collatz.TaoProp108`, `Collatz.TaoProp114`, and
`Collatz.TaoSection2` using strictly elementary finite `Finset` sums (zero edits to
existing audited modules, standard Lean foundations `{propext, Classical.choice, Quot.sound}`),
this module establishes:

1. **Shared Finite-Sum Engine (`SharedDyadicTVEngine`)**:
   - `dyadicOdd_syracuseVals_tv`: uniform total-variation transfer on `dyadicOdd X` to
     `geomTruncProb n P Q` with explicit error `≤ 24 * 2^n' / X + 2 * (8/9)^n + n * (1/2)^P`.
   - `empFreq_tail_stability`: universal `[0, 1]`-bounded empirical frequency tail stability
     `|c t₂ / t₂ - c t₁ / t₁| ≤ (t₂ - t₁) / t₂`.

2. **Exact Finite-Sum Supermartingale Doob Maximal Inequality (`CramerDoob`)**:
   - `geomTrunc_doob_supermartingale_max_le`: for all `n P : ℕ` and `u > 0`,
     `geomTruncProb n P (fun as => ∃ m ≤ n, u ≤ syrRatio m as) ≤ 1 / u`, exploiting the
     exact favorable truncation inequality `1 - 2^(-P) ≤ 1 - 4^(-P) ≤ 1`.

3. **Unconditional Cramér–Lundberg Peak-Excursion Laws (`CramerPeakLaws`)**:
   - `tao_cramer_peak_rpow_superpoly` & `tao_cramer_peak_rpow_syracuse_superpoly`:
     uniform-in-`Λ > 0` quantitative bounds `≤ 8 / Λ + C_{ε, A} / (log X)^A` (Collatz) and
     `≤ 2 / Λ + C_{ε, A} / (log X)^A` (Syracuse) up to first passage below `n^ε`.
   - `tao_cramer_peak_cutoff_quant_natDensity` & `tao_cramer_peak_cutoff_syracuse_quant_natDensity`:
     fixed-cutoff `N₀ ≥ N_*` quantitative bounds `≤ 8 / Λ + K_η * (log N₀)^(-1/10 + η)`
     (and `2 / Λ` for Syracuse) in `upperNatDensity`, with `N_*` and `K_η` independent of `Λ`.
   - `tao_linear_peak_natDensityOne`, `tao_linear_peak_syracuse_natDensityOne`, and
     `tao_linear_peak_ap_natDensityOne`: for EVERY diverging `f → +∞` (no `o(n^ε)` upper
     bound required) and EVERY diverging `g → +∞`, natural density `1` of integers `n`
     reach `≤ f n` while staying strictly below `g n * n` at every intermediate step
     (and along every arithmetic progression `n ↦ a * n + b`).
-/

@[expose] public section

/-!
## 1. Shared Finite-Sum Engine
-/

section SharedDyadicTVEngine

open scoped Classical

private theorem log_two_gt_069_cp : (69 / 100 : ℝ) < Real.log 2 := by
  linarith [Real.log_two_gt_d9]

private theorem log_two_lt_070_cp : Real.log 2 < (7 / 10 : ℝ) := by
  linarith [Real.log_two_lt_d9]

private theorem log_four_thirds_gt_quarter_cp : (1 / 4 : ℝ) < Real.log (4 / 3 : ℝ) := by
  have h1 : Real.exp (1 / 4 : ℝ) < 4 / 3 := by
    have h := Real.exp_bound (x := (1 / 4 : ℝ)) (n := 3) (by norm_num) (by omega)
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_zero] at h
    norm_num [Nat.factorial] at h
    linarith [(abs_le.mp h).2]
  have h2 := Real.log_lt_log (Real.exp_pos _) h1
  rwa [Real.log_exp] at h2

private theorem log_four_thirds_le_third_cp : Real.log (4 / 3 : ℝ) ≤ 1 / 3 := by
  have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 / 3 by norm_num)
  linarith

private theorem dyadicOdd_eq_image_Icc (X : ℕ) (hX : 1 ≤ X) :
    dyadicOdd X = (Finset.Icc ((X / 2 + 1) / 2) ((X - 1) / 2)).image (fun k => 2 * k + 1) := by
  ext N
  simp only [dyadicOdd, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_image, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hlo, hhi⟩, ⟨k, rfl⟩⟩
    exact ⟨k, ⟨by omega, by omega⟩, by ring⟩
  · rintro ⟨k, ⟨hlo, hhi⟩, rfl⟩
    exact ⟨⟨by omega, by omega⟩, ⟨k, by ring⟩⟩

/-- Exact cardinality bound `|(dyadicOdd X).card - X / 4| ≤ 1` for all `X ≥ 1`. -/
theorem dyadicOdd_card_abs_sub_le (X : ℕ) (hX : 1 ≤ X) :
    |((dyadicOdd X).card : ℝ) - (X : ℝ) / 4| ≤ 1 := by
  rw [dyadicOdd_eq_image_Icc X hX, Finset.card_image_of_injective _ (fun a b h => by omega),
    Nat.card_Icc]
  have hlo : X ≤ 4 * ((X - 1) / 2 + 1 - (X / 2 + 1) / 2) + 4 := by omega
  have hhi : 4 * ((X - 1) / 2 + 1 - (X / 2 + 1) / 2) ≤ X + 4 := by omega
  have hloR : (X : ℝ) ≤ 4 * (((X - 1) / 2 + 1 - (X / 2 + 1) / 2 : ℕ) : ℝ) + 4 := by
    exact_mod_cast hlo
  have hhiR : 4 * (((X - 1) / 2 + 1 - (X / 2 + 1) / 2 : ℕ) : ℝ) ≤ (X : ℝ) + 4 := by
    exact_mod_cast hhi
  rw [abs_le]
  constructor <;> linarith

private theorem dyadicOdd_mod_card_approx {X q r : ℕ} (hq_even : q % 2 = 0)
    (hq_pos : 1 ≤ q) (h8q : 8 * q ≤ X) (hr_lt : r < q) (hr_odd : Odd r) :
    |(((dyadicOdd X).filter (fun N => N % q = r)).card : ℝ) - (X : ℝ) / (2 * (q : ℝ))| ≤ 2 := by
  set S := (dyadicOdd X).filter (fun N => N % q = r)
  have hsub :
      (Finset.Icc (X / 2 / q + 1) (X / q - 1)).image (fun m => m * q + r) ⊆ S := by
    intro N hN
    rcases Finset.mem_image.mp hN with ⟨m, hm, rfl⟩
    rw [Finset.mem_Icc] at hm
    simp only [S, dyadicOdd, Finset.mem_filter, Finset.mem_Ioc]
    have hlo : X / 2 < m * q + r := by
      have h1 : X / 2 < (X / 2 / q + 1) * q := by
        have := Nat.div_add_mod (X / 2) q
        have := Nat.mod_lt (X / 2) (by omega : 0 < q)
        nlinarith
      have h2 : (X / 2 / q + 1) * q ≤ m * q := Nat.mul_le_mul_right q hm.1
      omega
    have hhi : m * q + r ≤ X := by
      have h1 : (X / q - 1) * q + q ≤ X := by
        have hxq : 1 ≤ X / q := by
          rw [Nat.le_div_iff_mul_le (by omega)]; omega
        have hmul : (X / q) * q ≤ X := Nat.div_mul_le_self X q
        have heq : (X / q - 1) * q + q = (X / q) * q := by
          calc
            (X / q - 1) * q + q = (X / q - 1 + 1) * q := by ring
            _ = (X / q) * q := by rw [Nat.sub_add_cancel hxq]
        omega
      have h2 : m * q ≤ (X / q - 1) * q := Nat.mul_le_mul_right q hm.2
      omega
    have hodd : Odd (m * q + r) := by
      rcases hr_odd with ⟨t, ht⟩
      have hq2 : q = 2 * (q / 2) := by omega
      refine ⟨m * (q / 2) + t, ?_⟩
      calc
        m * q + r = m * (2 * (q / 2)) + (2 * t + 1) := by rw [← hq2, ← ht]
        _ = 2 * (m * (q / 2) + t) + 1 := by ring
    have hmod : (m * q + r) % q = r := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr_lt]
    exact ⟨⟨⟨hlo, hhi⟩, hodd⟩, hmod⟩
  have hsup : S ⊆ (Finset.Icc (X / 2 / q) (X / q)).image (fun m => m * q + r) := by
    intro N hN
    simp only [S, dyadicOdd, Finset.mem_filter, Finset.mem_Ioc] at hN
    rw [Finset.mem_image]
    refine ⟨N / q, Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
    · exact Nat.div_le_div_right (le_of_lt hN.1.1.1)
    · exact Nat.div_le_div_right hN.1.1.2
    · have hdm := Nat.div_add_mod N q
      rw [hN.2] at hdm
      linarith [mul_comm q (N / q)]
  have hinj : Function.Injective (fun m : ℕ => m * q + r) := by
    intro a b hab
    dsimp only at hab
    have h1 : a * q = b * q := by omega
    exact Nat.eq_of_mul_eq_mul_right (by omega) h1
  have hcard_lo :
      (Finset.Icc (X / 2 / q + 1) (X / q - 1)).card ≤ S.card := by
    rw [← Finset.card_image_of_injective _ hinj]
    exact Finset.card_le_card hsub
  have hcard_hi :
      S.card ≤ (Finset.Icc (X / 2 / q) (X / q)).card := by
    rw [← Finset.card_image_of_injective (Finset.Icc (X / 2 / q) (X / q)) hinj]
    exact Finset.card_le_card hsup
  rw [Nat.card_Icc] at hcard_lo hcard_hi
  have hxq_ge : 8 ≤ X / q := by
    rw [Nat.le_div_iff_mul_le (by omega)]; omega
  have hxq_half : X / 2 / q ≤ X / q := Nat.div_le_div_right (Nat.div_le_self X 2)
  have h2q_pos : (0 : ℝ) < 2 * (q : ℝ) := by positivity
  have hq_posR : (0 : ℝ) < (q : ℝ) := by positivity
  have hdiv1_lo : (X : ℝ) / (q : ℝ) - 1 < ((X / q : ℕ) : ℝ) := by
    have hlt : X < (X / q + 1) * q := by
      have := Nat.div_add_mod X q
      have := Nat.mod_lt X (by omega : 0 < q)
      nlinarith
    have hltR : (X : ℝ) < (((X / q : ℕ) : ℝ) + 1) * (q : ℝ) := by exact_mod_cast hlt
    rw [sub_lt_iff_lt_add, div_lt_iff₀ hq_posR]
    exact hltR
  have hdiv1_hi : ((X / q : ℕ) : ℝ) ≤ (X : ℝ) / (q : ℝ) := by
    rw [le_div_iff₀ hq_posR]
    exact_mod_cast Nat.div_mul_le_self X q
  have hdiv2_lo : (X : ℝ) / (2 * (q : ℝ)) - 1 < ((X / 2 / q : ℕ) : ℝ) := by
    have h1 : X / 2 / q = X / (2 * q) := Nat.div_div_eq_div_mul X 2 q
    rw [h1]
    have hlt : X < (X / (2 * q) + 1) * (2 * q) := by
      have := Nat.div_add_mod X (2 * q)
      have := Nat.mod_lt X (by omega : 0 < 2 * q)
      nlinarith
    have hltR : (X : ℝ) < (((X / (2 * q) : ℕ) : ℝ) + 1) * (2 * (q : ℝ)) := by exact_mod_cast hlt
    rw [sub_lt_iff_lt_add, div_lt_iff₀ h2q_pos]
    exact hltR
  have hdiv2_hi : ((X / 2 / q : ℕ) : ℝ) ≤ (X : ℝ) / (2 * (q : ℝ)) := by
    have h1 : X / 2 / q = X / (2 * q) := Nat.div_div_eq_div_mul X 2 q
    rw [h1, le_div_iff₀ h2q_pos]
    exact_mod_cast Nat.div_mul_le_self X (2 * q)
  have hdiff_lo : ((X / q : ℕ) : ℝ) - ((X / 2 / q : ℕ) : ℝ) - 1 ≤ (S.card : ℝ) := by
    by_cases hge : X / 2 / q + 1 ≤ X / q - 1 + 1
    · have hcast : ((X / q - 1 + 1 - (X / 2 / q + 1) : ℕ) : ℝ) =
          ((X / q : ℕ) : ℝ) - ((X / 2 / q : ℕ) : ℝ) - 1 := by
        have hnat : X / q - 1 + 1 = X / q := by omega
        rw [hnat, Nat.cast_sub (by omega : X / 2 / q + 1 ≤ X / q)]
        push_cast; ring
      have hleR : ((X / q - 1 + 1 - (X / 2 / q + 1) : ℕ) : ℝ) ≤ (S.card : ℝ) := by
        exact_mod_cast hcard_lo
      linarith
    · have hneg : ((X / q : ℕ) : ℝ) - ((X / 2 / q : ℕ) : ℝ) - 1 ≤ 0 := by
        have hlt : X / q ≤ X / 2 / q + 1 := by omega
        have hltR : ((X / q : ℕ) : ℝ) ≤ ((X / 2 / q : ℕ) : ℝ) + 1 := by exact_mod_cast hlt
        linarith
      linarith [Nat.cast_nonneg (α := ℝ) S.card]
  have hdiff_hi : (S.card : ℝ) ≤ ((X / q : ℕ) : ℝ) - ((X / 2 / q : ℕ) : ℝ) + 1 := by
    have hcast : ((X / q + 1 - X / 2 / q : ℕ) : ℝ) =
        ((X / q : ℕ) : ℝ) - ((X / 2 / q : ℕ) : ℝ) + 1 := by
      rw [Nat.cast_sub (by omega : X / 2 / q ≤ X / q + 1)]
      push_cast; ring
    have hleR : (S.card : ℝ) ≤ ((X / q + 1 - X / 2 / q : ℕ) : ℝ) := by exact_mod_cast hcard_hi
    linarith
  have hhalf : (X : ℝ) / (q : ℝ) - (X : ℝ) / (2 * (q : ℝ)) = (X : ℝ) / (2 * (q : ℝ)) := by
    field_simp [ne_of_gt hq_posR]; ring
  rw [abs_le]
  constructor <;> linarith

/-- Uniform dyadic odd total-variation transfer to `geomTruncProb n P Q`:
for `X ≥ 16`, `n ≥ 1`, `n' ≥ 3 * n`, `P ≥ n'`, and `8 * 2 ^ n' ≤ X`, the uniform frequency
of `Q (syracuseVals n N)` over `N ∈ dyadicOdd X` agrees with `geomTruncProb n P Q` up to
`24 * 2 ^ n' / X + 2 * (8 / 9) ^ n + n * (1 / 2) ^ P`. -/
theorem dyadicOdd_syracuseVals_tv {X n n' P : ℕ}
    (hX16 : 16 ≤ X) (hn : 1 ≤ n) (hn' : 3 * n ≤ n') (hP : n' ≤ P)
    (h8q : 8 * 2 ^ n' ≤ X) (Q : List ℕ → Prop) :
    |((((dyadicOdd X).filter (fun N => Q (syracuseVals n N))).card : ℝ) /
        ((dyadicOdd X).card : ℝ)) - geomTruncProb n P Q| ≤
      24 * ((2 ^ n' : ℕ) : ℝ) / (X : ℝ) + 2 * (8 / 9 : ℝ) ^ n + (n : ℝ) * (1 / 2 : ℝ) ^ P := by
  set S := dyadicOdd X
  have hCX_abs : |(S.card : ℝ) - (X : ℝ) / 4| ≤ 1 := dyadicOdd_card_abs_sub_le X (by omega)
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hCX_ge : (X : ℝ) / 8 ≤ (S.card : ℝ) := by
    have hX16R : (16 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX16
    linarith [(abs_le.mp hCX_abs).1]
  have hCX_pos : (0 : ℝ) < (S.card : ℝ) := by linarith
  let w : ℕ → ℝ := fun _ => 1 / (S.card : ℝ)
  have hw_nn : ∀ x ∈ S, 0 ≤ w x := fun _ _ => by positivity
  have hw_sum : ∑ x ∈ S, w x = 1 := by
    simp only [w, Finset.sum_const, nsmul_eq_mul]
    field_simp [ne_of_gt hCX_pos]
  have hw_odd : ∀ x ∈ S, Odd x := fun x hx => (Finset.mem_filter.mp hx).2
  have htv := syracuseVals_tv_le_of_mod_two_pow_tv hw_nn hw_sum hw_odd hn hn' hP Q
  have hlhs_eq :
      ∑ x ∈ S.filter (fun x => Q (syracuseVals n x)), w x =
        ((S.filter (fun x => Q (syracuseVals n x))).card : ℝ) / (S.card : ℝ) := by
    simp only [w, Finset.sum_const, nsmul_eq_mul, mul_one_div]
  rw [hlhs_eq] at htv
  set q : ℕ := 2 ^ n'
  have hn'3 : 3 ≤ n' := by omega
  have hq8 : 8 ≤ q := by
    change 2 ^ 3 ≤ 2 ^ n'
    exact Nat.pow_le_pow_right (by omega) hn'3
  have hq_even : q % 2 = 0 := by
    have hqeq : q = 2 * 2 ^ (n' - 1) := by
      dsimp only [q]
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    rw [hqeq]; exact Nat.mul_mod_right 2 _
  have hq_posR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2pow_eq : (2 : ℝ) ^ (-((n' : ℤ) - 1)) = 2 / (q : ℝ) := by
    have hsub : -((n' : ℤ) - 1) = (1 : ℤ) - (n' : ℤ) := by omega
    rw [hsub, zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one, zpow_natCast]
    simp [q]
  have hterm_le : ∀ r ∈ (Finset.range q).filter Odd,
      |(∑ x ∈ S.filter (fun x => x % q = r), w x) - (2 : ℝ) ^ (-((n' : ℤ) - 1))| ≤
        24 / (X : ℝ) := by
    intro r hr
    rw [Finset.mem_filter, Finset.mem_range] at hr
    have hsum_r :
        ∑ x ∈ S.filter (fun x => x % q = r), w x =
          ((S.filter (fun x => x % q = r)).card : ℝ) / (S.card : ℝ) := by
      simp only [w, Finset.sum_const, nsmul_eq_mul, mul_one_div]
    rw [hsum_r, h2pow_eq]
    set cr : ℝ := ((S.filter (fun x => x % q = r)).card : ℝ)
    have hcr : |cr - (X : ℝ) / (2 * (q : ℝ))| ≤ 2 :=
      dyadicOdd_mod_card_approx hq_even (by omega) h8q hr.1 hr.2
    have hrew : cr / (S.card : ℝ) - 2 / (q : ℝ) =
        ((cr - (X : ℝ) / (2 * (q : ℝ))) - (2 / (q : ℝ)) * ((S.card : ℝ) - (X : ℝ) / 4)) /
          (S.card : ℝ) := by
      field_simp [ne_of_gt hCX_pos, ne_of_gt hq_posR]
      ring
    rw [hrew, abs_div, abs_of_pos hCX_pos]
    have hnum :
        |(cr - (X : ℝ) / (2 * (q : ℝ))) - (2 / (q : ℝ)) * ((S.card : ℝ) - (X : ℝ) / 4)| ≤ 3 := by
      have htri := abs_sub (cr - (X : ℝ) / (2 * (q : ℝ)))
        ((2 / (q : ℝ)) * ((S.card : ℝ) - (X : ℝ) / 4))
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 / (q : ℝ))] at htri
      have h2q_le : 2 / (q : ℝ) ≤ 1 := by
        rw [div_le_one hq_posR]; exact_mod_cast (by omega : 2 ≤ q)
      have hmul : (2 / (q : ℝ)) * |(S.card : ℝ) - (X : ℝ) / 4| ≤ 1 := by
        nlinarith [abs_nonneg ((S.card : ℝ) - (X : ℝ) / 4)]
      linarith
    calc
      |(cr - (X : ℝ) / (2 * (q : ℝ))) - (2 / (q : ℝ)) * ((S.card : ℝ) - (X : ℝ) / 4)| /
          (S.card : ℝ)
          ≤ 3 / (S.card : ℝ) := div_le_div_of_nonneg_right hnum (le_of_lt hCX_pos)
      _ ≤ 3 / ((X : ℝ) / 8) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hCX_ge
      _ = 24 / (X : ℝ) := by field_simp [ne_of_gt hX_pos]; ring
  have hodd_card : ((Finset.range q).filter Odd).card ≤ q / 2 := by
    have hsub : (Finset.range q).filter Odd ⊆ (Finset.range (q / 2)).image (fun k => 2 * k + 1) := by
      intro r hr
      rw [Finset.mem_filter, Finset.mem_range] at hr
      rcases hr.2 with ⟨k, rfl⟩
      exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), by ring⟩
    calc
      ((Finset.range q).filter Odd).card
          ≤ ((Finset.range (q / 2)).image (fun k => 2 * k + 1)).card := Finset.card_le_card hsub
      _ ≤ (Finset.range (q / 2)).card := Finset.card_image_le
      _ = q / 2 := Finset.card_range _
  have hD_le :
      ∑ r ∈ (Finset.range q).filter Odd,
        |(∑ x ∈ S.filter (fun x => x % q = r), w x) - (2 : ℝ) ^ (-((n' : ℤ) - 1))| ≤
        12 * (q : ℝ) / (X : ℝ) := by
    calc
      ∑ r ∈ (Finset.range q).filter Odd,
          |(∑ x ∈ S.filter (fun x => x % q = r), w x) - (2 : ℝ) ^ (-((n' : ℤ) - 1))|
          ≤ ∑ _r ∈ (Finset.range q).filter Odd, (24 / (X : ℝ)) :=
            Finset.sum_le_sum hterm_le
      _ = (((Finset.range q).filter Odd).card : ℝ) * (24 / (X : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((q / 2 : ℕ) : ℝ) * (24 / (X : ℝ)) := by
            exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hodd_card) (by positivity)
      _ ≤ ((q : ℝ) / 2) * (24 / (X : ℝ)) := by
            have hq2 : ((q / 2 : ℕ) : ℝ) ≤ (q : ℝ) / 2 := by
              rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
              exact_mod_cast Nat.div_mul_le_self q 2
            exact mul_le_mul_of_nonneg_right hq2 (by positivity)
      _ = 12 * (q : ℝ) / (X : ℝ) := by ring
  calc
    |((((dyadicOdd X).filter (fun N => Q (syracuseVals n N))).card : ℝ) /
        ((dyadicOdd X).card : ℝ)) - geomTruncProb n P Q|
        = |(((S.filter (fun x => Q (syracuseVals n x))).card : ℝ) / (S.card : ℝ)) -
            geomTruncProb n P Q| := by
          congr 3
    _ ≤ 2 * (∑ r ∈ (Finset.range (2 ^ n')).filter Odd,
          |(∑ x ∈ S.filter (fun x => x % 2 ^ n' = r), w x) - (2 : ℝ) ^ (-((n' : ℤ) - 1))|) +
        2 * (8 / 9 : ℝ) ^ n + (n : ℝ) * (1 / 2 : ℝ) ^ P := htv
    _ ≤ 2 * (12 * ((2 ^ n' : ℕ) : ℝ) / (X : ℝ)) +
        2 * (8 / 9 : ℝ) ^ n + (n : ℝ) * (1 / 2 : ℝ) ^ P := by
          have hD' : ∑ r ∈ (Finset.range (2 ^ n')).filter Odd,
              |(∑ x ∈ S.filter (fun x => x % 2 ^ n' = r), w x) - (2 : ℝ) ^ (-((n' : ℤ) - 1))| ≤
              12 * ((2 ^ n' : ℕ) : ℝ) / (X : ℝ) := by
            refine le_trans (le_of_eq ?_) hD_le
            apply Finset.sum_congr (Finset.filter_congr_decidable _ _ _)
            intro r _
            congr 2
          linarith only [hD']
    _ = 24 * ((2 ^ n' : ℕ) : ℝ) / (X : ℝ) +
        2 * (8 / 9 : ℝ) ^ n + (n : ℝ) * (1 / 2 : ℝ) ^ P := by ring

/-- Universal `[0, 1]`-bounded empirical-frequency tail stability:
any counting function `c : ℕ → ℕ` with `c 0 = 0` and unit increments `0 ≤ c(t+1) - c(t) ≤ 1`
satisfies `|c t₂ / t₂ - c t₁ / t₁| ≤ (t₂ - t₁) / t₂` for all `1 ≤ t₁ ≤ t₂`. -/
theorem empFreq_tail_stability {c : ℕ → ℕ} (hc0 : c 0 = 0)
    (hc_step : ∀ t, c t ≤ c (t + 1) ∧ c (t + 1) ≤ c t + 1)
    {t₁ t₂ : ℕ} (ht₁ : 1 ≤ t₁) (hle : t₁ ≤ t₂) :
    |(c t₂ : ℝ) / (t₂ : ℝ) - (c t₁ : ℝ) / (t₁ : ℝ)| ≤ ((t₂ - t₁ : ℕ) : ℝ) / (t₂ : ℝ) := by
  have hc_le_self : ∀ t, c t ≤ t := by
    intro t
    induction t with
    | zero => omega
    | succ t ih => have := (hc_step t).2; omega
  have hc_inc : ∀ a b, a ≤ b → c a ≤ c b ∧ c b ≤ c a + (b - a) := by
    intro a b
    induction b with
    | zero =>
      intro hab; have : a = 0 := by omega
      subst this; exact ⟨le_rfl, by omega⟩
    | succ b ih =>
      intro hab
      by_cases h : a = b + 1
      · subst h; exact ⟨le_rfl, by omega⟩
      · have hab' : a ≤ b := by omega
        have ⟨h1, h2⟩ := ih hab'
        have hs := hc_step b
        exact ⟨le_trans h1 hs.1, by omega⟩
  have ⟨hlo, hhi⟩ := hc_inc t₁ t₂ hle
  have ht₁_pos : (0 : ℝ) < (t₁ : ℝ) := Nat.cast_pos.mpr (by omega)
  have ht₂_pos : (0 : ℝ) < (t₂ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hloR : (c t₁ : ℝ) ≤ (c t₂ : ℝ) := Nat.cast_le.mpr hlo
  have hhiR : (c t₂ : ℝ) ≤ (c t₁ : ℝ) + ((t₂ - t₁ : ℕ) : ℝ) := by exact_mod_cast hhi
  have hct1_le : (c t₁ : ℝ) ≤ (t₁ : ℝ) := Nat.cast_le.mpr (hc_le_self t₁)
  have hsubR : ((t₂ - t₁ : ℕ) : ℝ) = (t₂ : ℝ) - (t₁ : ℝ) := Nat.cast_sub hle
  rw [abs_le]
  constructor
  · have h1 : (c t₁ : ℝ) / (t₂ : ℝ) ≤ (c t₂ : ℝ) / (t₂ : ℝ) :=
      div_le_div_of_nonneg_right hloR (le_of_lt ht₂_pos)
    have h2 : (c t₁ : ℝ) / (t₁ : ℝ) - (c t₁ : ℝ) / (t₂ : ℝ) =
        ((c t₁ : ℝ) / (t₁ : ℝ)) * (((t₂ - t₁ : ℕ) : ℝ) / (t₂ : ℝ)) := by
      rw [hsubR]; field_simp [ne_of_gt ht₁_pos, ne_of_gt ht₂_pos]
    have h3 : (c t₁ : ℝ) / (t₁ : ℝ) ≤ 1 := (div_le_one ht₁_pos).mpr hct1_le
    have h4 : ((c t₁ : ℝ) / (t₁ : ℝ)) * (((t₂ - t₁ : ℕ) : ℝ) / (t₂ : ℝ)) ≤
        ((t₂ - t₁ : ℕ) : ℝ) / (t₂ : ℝ) := by
      nlinarith [div_nonneg (Nat.cast_nonneg (α := ℝ) (t₂ - t₁)) (le_of_lt ht₂_pos)]
    linarith
  · have h1 : (c t₂ : ℝ) / (t₂ : ℝ) ≤ ((c t₁ : ℝ) + ((t₂ - t₁ : ℕ) : ℝ)) / (t₂ : ℝ) :=
      div_le_div_of_nonneg_right hhiR (le_of_lt ht₂_pos)
    have h2 : (c t₁ : ℝ) / (t₂ : ℝ) ≤ (c t₁ : ℝ) / (t₁ : ℝ) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) ht₁_pos (Nat.cast_le.mpr hle)
    rw [add_div] at h1
    linarith

end SharedDyadicTVEngine

/-!
## 2. Deterministic Collatz-to-Syracuse Peak Transfer & Affine Comparison
-/

section CramerDeterministic

open scoped Classical

/-- Multiplicative Syracuse random-walk ratio `3^m / 2^{∑_{i < m} a_i}` of a valuation list `as`. -/
noncomputable def syrRatio (m : ℕ) (as : List ℕ) : ℝ :=
  (3 : ℝ) ^ m / (2 : ℝ) ^ (as.take m).sum

private theorem collatzIter_pow_two_mul_cp (a m : ℕ) :
    ∀ k ≤ a, collatzIter k (2 ^ a * m) = 2 ^ (a - k) * m := by
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    rw [collatzIter_succ', ih (by omega)]
    have hsub : a - k = (a - (k + 1)) + 1 := by omega
    rw [hsub, pow_succ', mul_assoc]
    have hev : (2 * (2 ^ (a - (k + 1)) * m)) % 2 = 0 := Nat.mul_mod_right 2 _
    rw [collatzStep_even hev]
    exact Nat.mul_div_cancel_left _ (by omega)

private theorem collatzIter_within_syracuse_step_cp {x : ℕ} (hodd : x % 2 = 1) :
    ∀ r ≤ syracuseVal x,
      collatzIter (r + 1) x = 2 ^ (syracuseVal x - r) * syracuseStep x := by
  intro r hr
  have h1 : collatzIter 1 x = 2 ^ syracuseVal x * syracuseStep x := by
    rw [collatzIter_succ, collatzIter_zero, collatzStep_odd hodd]
    exact (syracuseVal_mul_syracuseStep x).symm
  rw [collatzIter_add, h1]
  exact collatzIter_pow_two_mul_cp (syracuseVal x) (syracuseStep x) r hr

private theorem syracuseCollatzSteps_succ_right_cp (j m : ℕ) :
    syracuseCollatzSteps (j + 1) m =
      syracuseCollatzSteps j m + (1 + syracuseVal (syracuseIter j m)) := by
  rw [syracuseCollatzSteps_add j 1 m]
  simp [syracuseCollatzSteps]
  omega

private theorem syracuseIter_odd_of_odd {N : ℕ} (hN : Odd N) (j : ℕ) :
    Odd (syracuseIter j N) := by
  induction j with
  | zero => simpa using hN
  | succ j ih =>
    rw [syracuseIter_succ', Nat.odd_iff]
    exact syracuseStep_mod_two _

private theorem exists_block_of_lt_syracuseCollatzSteps {m N t : ℕ}
    (ht : t < syracuseCollatzSteps m N) :
    ∃ j < m, syracuseCollatzSteps j N ≤ t ∧ t < syracuseCollatzSteps (j + 1) N := by
  induction m with
  | zero => simp [syracuseCollatzSteps] at ht
  | succ m ih =>
    by_cases hlt : t < syracuseCollatzSteps m N
    · rcases ih hlt with ⟨j, hj, hlo, hhi⟩
      exact ⟨j, by omega, hlo, hhi⟩
    · exact ⟨m, by omega, by omega, ht⟩

/-- Deterministic Collatz-to-Syracuse peak transfer: every intermediate Collatz iterate
up to `collatzFirstPassageTime B n` is either `≤ n` or at most `4 * syracuseIter j (stripTwos n)`
for some `j < firstPassageTime B (stripTwos n)`. -/
theorem collatz_peak_le_four_mul_syracuse_peak {B : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hr : reachesLe B (stripTwos n)) {k : ℕ} (hk : k ≤ collatzFirstPassageTime B n) :
    collatzIter k n ≤ n ∨
      ∃ j < firstPassageTime B (stripTwos n),
        collatzIter k n ≤ 4 * syracuseIter j (stripTwos n) := by
  set a := twoVal n
  set N := stripTwos n
  set mstar := firstPassageTime B N
  have hN_odd : N % 2 = 1 := stripTwos_mod_two hn
  have hN_Odd : Odd N := Nat.odd_iff.mpr hN_odd
  have hk_le : k ≤ a + syracuseCollatzSteps mstar N :=
    le_trans hk (collatzFirstPassageTime_le_add_syracuseCollatzSteps hn hr)
  by_cases hka : k ≤ a
  · left
    have hn_eq : n = 2 ^ a * N := (twoVal_mul_stripTwos n).symm
    conv_lhs => rw [hn_eq]
    rw [collatzIter_pow_two_mul_cp a N k hka]
    calc
      2 ^ (a - k) * N ≤ 2 ^ a * N := Nat.mul_le_mul_right N (Nat.pow_le_pow_right (by omega) (by omega))
      _ = n := hn_eq.symm
  · right
    set t := k - a
    have hk_eq : k = t + a := by omega
    rw [hk_eq, collatzIter_add, collatzIter_twoVal]
    change ∃ j < mstar, collatzIter t N ≤ 4 * syracuseIter j N
    by_cases ht_eq : t = syracuseCollatzSteps mstar N
    · have hmstar_pos : 1 ≤ mstar := by
        by_contra h0
        have hm0 : mstar = 0 := by omega
        rw [hm0] at ht_eq
        simp [syracuseCollatzSteps] at ht_eq
        omega
      rw [ht_eq, collatzIter_syracuseCollatzSteps hN_odd]
      refine ⟨mstar - 1, by omega, ?_⟩
      have hstep : syracuseIter mstar N = syracuseStep (syracuseIter (mstar - 1) N) := by
        have hm1 : mstar = (mstar - 1) + 1 := by omega
        conv_lhs => rw [hm1, syracuseIter_succ']
      rw [hstep]
      have hmul := syracuseVal_mul_syracuseStep (syracuseIter (mstar - 1) N)
      have hpos_j : 1 ≤ syracuseIter (mstar - 1) N := by
        rcases syracuseIter_odd_of_odd hN_Odd (mstar - 1) with ⟨q, hq⟩; omega
      have hle2 : syracuseStep (syracuseIter (mstar - 1) N) ≤
          2 ^ syracuseVal (syracuseIter (mstar - 1) N) *
            syracuseStep (syracuseIter (mstar - 1) N) :=
        Nat.le_mul_of_pos_left _ Nat.one_le_two_pow
      omega
    · have ht_lt : t < syracuseCollatzSteps mstar N := by omega
      rcases exists_block_of_lt_syracuseCollatzSteps ht_lt with ⟨j, hj, hlo, hhi⟩
      refine ⟨j, hj, ?_⟩
      set r := t - syracuseCollatzSteps j N
      have ht_split : t = r + syracuseCollatzSteps j N := by omega
      rw [ht_split, collatzIter_add, collatzIter_syracuseCollatzSteps hN_odd]
      have hodd_j : syracuseIter j N % 2 = 1 :=
        Nat.odd_iff.mp (syracuseIter_odd_of_odd hN_Odd j)
      have hpos_j : 1 ≤ syracuseIter j N := by omega
      cases hr_eq : r with
      | zero =>
        simp only [collatzIter_zero]; omega
      | succ r' =>
        have hr'_le : r' ≤ syracuseVal (syracuseIter j N) := by
          rw [syracuseCollatzSteps_succ_right_cp] at hhi
          have : r' + 1 = t - syracuseCollatzSteps j N := hr_eq.symm
          omega
        rw [collatzIter_within_syracuse_step_cp hodd_j r' hr'_le]
        have hmul := syracuseVal_mul_syracuseStep (syracuseIter j N)
        have hle_pow : 2 ^ (syracuseVal (syracuseIter j N) - r') *
            syracuseStep (syracuseIter j N) ≤
            2 ^ syracuseVal (syracuseIter j N) * syracuseStep (syracuseIter j N) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega))
        omega

/-- Single-block affine comparison on `dyadicOdd Y`: for `Y ≥ 8`, `N ∈ dyadicOdd Y`, and
`m ≤ ⌊(log Y / log 2) / 5⌋₊`, we have `3^m < N` and
`syracuseIter m N < (syrRatio m (syracuseVals m N) + 1) * N`. -/
theorem syracuseIter_lt_ratio_add_one_mul {Y N m : ℕ} (hY8 : 8 ≤ Y)
    (hN : N ∈ dyadicOdd Y) (hm : m ≤ ⌊(Real.log (Y : ℝ) / Real.log 2) / 5⌋₊) :
    (3 : ℝ) ^ m < (N : ℝ) ∧
      (syracuseIter m N : ℝ) < (syrRatio m (syracuseVals m N) + 1) * (N : ℝ) := by
  have hY_pos : (0 : ℝ) < (Y : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlogY_nn : 0 ≤ Real.log (Y : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Y))
  have hmR : (m : ℝ) ≤ (Real.log (Y : ℝ) / Real.log 2) / 5 :=
    le_trans (Nat.cast_le.mpr hm) (Nat.floor_le (by positivity))
  have h5m : (5 * m : ℝ) * Real.log 2 ≤ Real.log (Y : ℝ) := by
    have h1 : (5 : ℝ) * (m : ℝ) ≤ Real.log (Y : ℝ) / Real.log 2 := by linarith
    have h2 := (le_div_iff₀ hlog2_pos).mp h1
    linarith
  have h2_5m : (2 : ℝ) ^ (5 * m) ≤ (Y : ℝ) := by
    have h1 : Real.log ((2 : ℝ) ^ (5 * m)) ≤ Real.log (Y : ℝ) := by
      rw [Real.log_pow]; simpa using h5m
    exact (Real.log_le_log_iff (by positivity) hY_pos).mp h1
  have h3m_cube : ((3 : ℝ) ^ m) ^ 3 ≤ (Y : ℝ) := by
    calc
      ((3 : ℝ) ^ m) ^ 3 = ((3 : ℝ) ^ 3) ^ m := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ = (27 : ℝ) ^ m := by norm_num
      _ ≤ (32 : ℝ) ^ m := pow_le_pow_left₀ (by norm_num) (by norm_num) m
      _ = ((2 : ℝ) ^ 5) ^ m := by norm_num
      _ = (2 : ℝ) ^ (5 * m) := by rw [← pow_mul]
      _ ≤ (Y : ℝ) := h2_5m
  have hY_le_cube : (Y : ℝ) ≤ ((Y : ℝ) / 2) ^ 3 := by
    have hY8R : (8 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY8
    have hYsq : (8 : ℝ) ≤ (Y : ℝ) * (Y : ℝ) := by nlinarith
    have hrew : ((Y : ℝ) / 2) ^ 3 = (Y : ℝ) * ((Y : ℝ) * (Y : ℝ) / 8) := by ring
    rw [hrew]
    nlinarith
  have h3m_le_half : (3 : ℝ) ^ m ≤ (Y : ℝ) / 2 := by
    by_contra hlt
    push Not at hlt
    have hcube : ((Y : ℝ) / 2) ^ 3 < ((3 : ℝ) ^ m) ^ 3 :=
      pow_lt_pow_left₀ hlt (by positivity) (by omega)
    linarith
  have hN_lo : (Y : ℝ) / 2 < (N : ℝ) := by
    have h1 : Y / 2 < N := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hN).1).1
    have h2 : Y < 2 * N := by omega
    have h2R : (Y : ℝ) < 2 * (N : ℝ) := by exact_mod_cast h2
    linarith
  have h3m_lt_N : (3 : ℝ) ^ m < (N : ℝ) := lt_of_le_of_lt h3m_le_half hN_lo
  refine ⟨h3m_lt_N, ?_⟩
  have haff := syracuseIter_affine_eq m N
  have hc_lt := syrAffineConst_lt (syracuseVals m N)
  rw [syracuseVals_length] at hc_lt
  have haffR :
      (2 : ℝ) ^ (syracuseVals m N).sum * (syracuseIter m N : ℝ) =
        (3 : ℝ) ^ m * (N : ℝ) + (syrAffineConst (syracuseVals m N) : ℝ) := by
    exact_mod_cast haff
  have hc_ltR :
      (syrAffineConst (syracuseVals m N) : ℝ) <
        (3 : ℝ) ^ m * (2 : ℝ) ^ (syracuseVals m N).sum := by
    exact_mod_cast hc_lt
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (syracuseVals m N).sum := by positivity
  have htake : (syracuseVals m N).take m = syracuseVals m N := by
    rw [List.take_of_length_le (by rw [syracuseVals_length])]
  unfold syrRatio
  rw [htake]
  have hmul_lt :
      (2 : ℝ) ^ (syracuseVals m N).sum * (syracuseIter m N : ℝ) <
        (2 : ℝ) ^ (syracuseVals m N).sum *
          (((3 : ℝ) ^ m / (2 : ℝ) ^ (syracuseVals m N).sum + 1) * (N : ℝ)) := by
    have hrew :
        (2 : ℝ) ^ (syracuseVals m N).sum *
            (((3 : ℝ) ^ m / (2 : ℝ) ^ (syracuseVals m N).sum + 1) * (N : ℝ)) =
          (3 : ℝ) ^ m * (N : ℝ) + (N : ℝ) * (2 : ℝ) ^ (syracuseVals m N).sum := by
      field_simp [ne_of_gt hpow_pos]
    rw [haffR, hrew]
    nlinarith
  exact lt_of_mul_lt_mul_left hmul_lt (le_of_lt hpow_pos)

/-- Elementary Syracuse exponential growth bound: for any odd `M`, `syracuseIter d M ≤ 2^d * M`. -/
theorem syracuseIter_le_pow_two_mul {M : ℕ} (hM : Odd M) (d : ℕ) :
    syracuseIter d M ≤ 2 ^ d * M := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [syracuseIter_succ']
    set x := syracuseIter d M
    have hx_odd : Odd x := syracuseIter_odd_of_odd hM d
    have hx_pos : 1 ≤ x := by rcases hx_odd with ⟨q, hq⟩; omega
    have hv_pos : 1 ≤ syracuseVal x := syracuseVal_pos_of_odd hx_odd
    have hmul := syracuseVal_mul_syracuseStep x
    have h2v : 2 ≤ 2 ^ syracuseVal x := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ syracuseVal x := Nat.pow_le_pow_right (by omega) hv_pos
    have hstep_le : syracuseStep x ≤ 2 * x := by
      have h1 : 2 * syracuseStep x ≤ 2 ^ syracuseVal x * syracuseStep x :=
        Nat.mul_le_mul_right _ h2v
      omega
    calc
      syracuseStep x ≤ 2 * x := hstep_le
      _ ≤ 2 * (2 ^ d * M) := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (d + 1) * M := by rw [pow_succ']; ring

/-- Deterministic post-`n^(1/8)` peak transfer (Collatz): if `n ≥ 1024`, the orbit stays
`< Λ * n` up to hitting `n^(1/8)`, the `n^(1/8)` hitting time exceeds
`((7/8)/log(4/3) - 1/100) log n`, and the `B`-hitting time is below
`(1/log(4/3) + 1/100) log n`, then the entire Collatz orbit up to hitting `B` stays `< Λ * n`. -/
theorem collatz_post_rpow_peak_lt_self {n : ℕ} (hn : 1024 ≤ n) {B Λ : ℝ} (hΛ : 1 ≤ Λ)
    (hr8 : reachesLe ((n : ℝ) ^ (1 / 8 : ℝ)) (stripTwos n))
    (hpeak8 : ∀ k ≤ collatzFirstPassageTime ((n : ℝ) ^ (1 / 8 : ℝ)) n,
      (collatzIter k n : ℝ) < Λ * (n : ℝ))
    (hhit8 : (7 / 8 : ℝ) / Real.log (4 / 3 : ℝ) - 1 / 100 <
      (firstPassageTime ((n : ℝ) ^ (1 / 8 : ℝ)) (stripTwos n) : ℝ) / Real.log (n : ℝ))
    (hrB : reachesLe B (stripTwos n))
    (hhitB : (firstPassageTime B (stripTwos n) : ℝ) / Real.log (n : ℝ) <
      1 / Real.log (4 / 3 : ℝ) + 1 / 100) :
    ∀ k ≤ collatzFirstPassageTime B n, (collatzIter k n : ℝ) < Λ * (n : ℝ) := by
  have hn1 : 1 ≤ n := by omega
  have hcr8 : collatzReachesLe ((n : ℝ) ^ (1 / 8 : ℝ)) n :=
    (collatzReachesLe_iff_reachesLe_stripTwos hn1).mpr hr8
  have hcrB : collatzReachesLe B n :=
    (collatzReachesLe_iff_reachesLe_stripTwos hn1).mpr hrB
  by_cases hB_ge : (n : ℝ) ^ (1 / 8 : ℝ) ≤ B
  · intro k hk
    exact hpeak8 k (le_trans hk (collatzFirstPassageTime_anti hB_ge hcr8))
  · push Not at hB_ge
    set N := stripTwos n
    set a := twoVal n
    set mstar := firstPassageTime ((n : ℝ) ^ (1 / 8 : ℝ)) N
    set mB := firstPassageTime B N
    have hN_odd : N % 2 = 1 := stripTwos_mod_two hn1
    have hN_Odd : Odd N := Nat.odd_iff.mpr hN_odd
    have hm_le : mstar ≤ mB := firstPassageTime_anti (le_of_lt hB_ge) hrB
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have h43_gt : (1 / 4 : ℝ) < Real.log (4 / 3 : ℝ) := log_four_thirds_gt_quarter_cp
    have h43_pos : 0 < Real.log (4 / 3 : ℝ) := by linarith
    have hgap_R : ((mB - mstar : ℕ) : ℝ) < (3 / 5 : ℝ) * Real.log (n : ℝ) := by
      have hsub : ((mB - mstar : ℕ) : ℝ) = (mB : ℝ) - (mstar : ℝ) := Nat.cast_sub hm_le
      have h1 : (mB : ℝ) / Real.log (n : ℝ) - (mstar : ℝ) / Real.log (n : ℝ) <
          (1 / 8 : ℝ) / Real.log (4 / 3 : ℝ) + 2 / 100 := by
        have hrew : (1 : ℝ) / Real.log (4 / 3 : ℝ) - (7 / 8 : ℝ) / Real.log (4 / 3 : ℝ) =
            (1 / 8 : ℝ) / Real.log (4 / 3 : ℝ) := by ring
        linarith
      have hinv : (1 / 8 : ℝ) / Real.log (4 / 3 : ℝ) < 1 / 2 := by
        rw [div_lt_iff₀ h43_pos]; linarith
      have h2 : ((mB : ℝ) - (mstar : ℝ)) / Real.log (n : ℝ) < 3 / 5 := by
        rw [sub_div]; linarith
      rw [hsub]
      exact (div_lt_iff₀ hlogn_pos).mp h2
    have h4n35_lt : 4 * (n : ℝ) ^ (3 / 5 : ℝ) < (n : ℝ) := by
      have h1024 : (1024 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have h25 : (4 : ℝ) < (n : ℝ) ^ (2 / 5 : ℝ) := by
        have h16 : (16 : ℝ) ≤ (n : ℝ) ^ (2 / 5 : ℝ) := by
          have hpow : (16 : ℝ) = (1024 : ℝ) ^ (2 / 5 : ℝ) := by
            have h1 : (1024 : ℝ) = (2 : ℝ) ^ (10 : ℝ) := by norm_num
            rw [h1, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
            norm_num
          rw [hpow]
          exact Real.rpow_le_rpow (by norm_num) h1024 (by norm_num)
        linarith
      have hmul := mul_lt_mul_of_pos_right h25 (Real.rpow_pos_of_pos hn_pos (3 / 5 : ℝ))
      rw [← Real.rpow_add hn_pos] at hmul
      norm_num at hmul
      linarith
    have hrpow_lt_n : (n : ℝ) ^ (1 / 8 : ℝ) < (n : ℝ) := by
      have h1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
      calc
        (n : ℝ) ^ (1 / 8 : ℝ) < (n : ℝ) ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt h1 (by norm_num)
        _ = (n : ℝ) := Real.rpow_one _
    have h4mul_lt_n :
        4 * (2 : ℝ) ^ (mB - mstar) * (n : ℝ) ^ (1 / 8 : ℝ) < (n : ℝ) := by
      have h2_le : (2 : ℝ) ^ (mB - mstar) ≤ (n : ℝ) ^ ((3 / 5 : ℝ) * Real.log 2) := by
        have hlog_lhs : Real.log ((2 : ℝ) ^ (mB - mstar)) ≤
            Real.log ((n : ℝ) ^ ((3 / 5 : ℝ) * Real.log 2)) := by
          rw [Real.log_pow, Real.log_rpow hn_pos]
          nlinarith [log_two_gt_069_cp]
        exact (Real.log_le_log_iff (by positivity) (Real.rpow_pos_of_pos hn_pos _)).mp hlog_lhs
      have hexp : (3 / 5 : ℝ) * Real.log 2 + 1 / 8 ≤ 3 / 5 := by
        linarith [log_two_lt_070_cp]
      have h1 : (n : ℝ) ^ ((3 / 5 : ℝ) * Real.log 2) * (n : ℝ) ^ (1 / 8 : ℝ) ≤
          (n : ℝ) ^ (3 / 5 : ℝ) := by
        rw [← Real.rpow_add hn_pos]
        exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) hexp
      nlinarith [Real.rpow_pos_of_pos hn_pos (1 / 8 : ℝ)]
    intro k hk
    by_cases hk8 : k ≤ collatzFirstPassageTime ((n : ℝ) ^ (1 / 8 : ℝ)) n
    · exact hpeak8 k hk8
    · push Not at hk8
      have hk_leB : k ≤ a + syracuseCollatzSteps mB N :=
        le_trans hk (collatzFirstPassageTime_le_add_syracuseCollatzSteps hn1 hrB)
      by_cases hkm : k ≤ a + syracuseCollatzSteps mstar N
      · have hlt_n : (collatzIter k n : ℝ) < (n : ℝ) := by
          by_cases hm0 : mstar = 0
          · rw [hm0] at hkm; simp [syracuseCollatzSteps] at hkm
            have hn_eq : n = 2 ^ a * N := (twoVal_mul_stripTwos n).symm
            have hck : collatzIter k n = 2 ^ (a - k) * N := by
              conv_lhs => rw [hn_eq]
              exact collatzIter_pow_two_mul_cp a N k hkm
            have hk_pos : 1 ≤ k := by omega
            have h2lt : 2 ^ (a - k) * 2 ≤ 2 ^ a := by
              rw [← pow_succ]; exact Nat.pow_le_pow_right (by omega) (by omega)
            have hN_pos : 1 ≤ N := by omega
            have hlt_nat : collatzIter k n < n := by
              rw [hck, hn_eq]
              calc
                2 ^ (a - k) * N < 2 ^ (a - k) * 2 * N := by nlinarith [Nat.one_le_two_pow (n := a - k)]
                _ ≤ 2 ^ a * N := Nat.mul_le_mul_right N h2lt
            exact Nat.cast_lt.mpr hlt_nat
          · have hm_pos : 1 ≤ mstar := by omega
            set k0 := collatzFirstPassageTime ((n : ℝ) ^ (1 / 8 : ℝ)) n
            have hk0_gt : a + syracuseCollatzSteps (mstar - 1) N < k0 :=
              add_syracuseCollatzSteps_pred_lt_collatzFirstPassageTime hn1 hr8 hm_pos
            have hk0_le : (collatzIter k0 n : ℝ) ≤ (n : ℝ) ^ (1 / 8 : ℝ) := by
              unfold k0 collatzFirstPassageTime
              rw [dite_eq_left hcr8]
              exact Nat.find_spec hcr8
            set x := syracuseIter (mstar - 1) N
            have hx_odd : x % 2 = 1 := Nat.odd_iff.mp (syracuseIter_odd_of_odd hN_Odd (mstar - 1))
            have hstep_eq : syracuseCollatzSteps mstar N =
                syracuseCollatzSteps (mstar - 1) N + (1 + syracuseVal x) := by
              have h1 : mstar = (mstar - 1) + 1 := by omega
              conv_lhs => rw [h1, syracuseCollatzSteps_succ_right_cp]
            set r0 := k0 - (a + syracuseCollatzSteps (mstar - 1) N) - 1
            set r1 := k - (a + syracuseCollatzSteps (mstar - 1) N) - 1
            have hr0_le : r0 ≤ syracuseVal x := by dsimp only [r0]; omega
            have hr1_le : r1 ≤ syracuseVal x := by dsimp only [r1]; omega
            have hr0_le_r1 : r0 ≤ r1 := by dsimp only [r0, r1]; omega
            have hck0 : collatzIter k0 n = 2 ^ (syracuseVal x - r0) * syracuseStep x := by
              have hsplit : k0 = (r0 + 1) + syracuseCollatzSteps (mstar - 1) N + a := by
                dsimp only [r0]; omega
              rw [hsplit, collatzIter_add, collatzIter_twoVal, collatzIter_add,
                collatzIter_syracuseCollatzSteps hN_odd]
              exact collatzIter_within_syracuse_step_cp hx_odd r0 hr0_le
            have hck1 : collatzIter k n = 2 ^ (syracuseVal x - r1) * syracuseStep x := by
              have hsplit : k = (r1 + 1) + syracuseCollatzSteps (mstar - 1) N + a := by
                dsimp only [r1]; omega
              rw [hsplit, collatzIter_add, collatzIter_twoVal, collatzIter_add,
                collatzIter_syracuseCollatzSteps hN_odd]
              exact collatzIter_within_syracuse_step_cp hx_odd r1 hr1_le
            have hle_k0 : collatzIter k n ≤ collatzIter k0 n := by
              rw [hck1, hck0]
              exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega))
            have hle_k0R : (collatzIter k n : ℝ) ≤ (collatzIter k0 n : ℝ) := Nat.cast_le.mpr hle_k0
            linarith
        nlinarith
      · push Not at hkm
        set t := k - a
        have hk_eq : k = t + a := by omega
        rw [hk_eq, collatzIter_add, collatzIter_twoVal]
        change (collatzIter t N : ℝ) < Λ * (n : ℝ)
        have hlt_n : (collatzIter t N : ℝ) < (n : ℝ) := by
          by_cases ht_eq : t = syracuseCollatzSteps mB N
          · rw [ht_eq, collatzIter_syracuseCollatzSteps hN_odd]
            have hleB : (syracuseIter mB N : ℝ) ≤ B := by
              rw [← firstPassageLoc_eq_syracuseIter hrB]
              exact firstPassageLoc_le hrB
            linarith
          · have ht_lt : t < syracuseCollatzSteps mB N := by omega
            rcases exists_block_of_lt_syracuseCollatzSteps ht_lt with ⟨j, hj, hlo, hhi⟩
            have hj_ge : mstar ≤ j := by
              by_contra hltj
              have hmono : syracuseCollatzSteps (j + 1) N ≤ syracuseCollatzSteps mstar N := by
                have hdiff : mstar = (j + 1) + (mstar - (j + 1)) := by omega
                conv_rhs => rw [hdiff, syracuseCollatzSteps_add]
                omega
              omega
            set r := t - syracuseCollatzSteps j N
            have ht_split : t = r + syracuseCollatzSteps j N := by omega
            rw [ht_split, collatzIter_add, collatzIter_syracuseCollatzSteps hN_odd]
            have hodd_j : syracuseIter j N % 2 = 1 :=
              Nat.odd_iff.mp (syracuseIter_odd_of_odd hN_Odd j)
            have hpos_j : 1 ≤ syracuseIter j N := by omega
            have hcol_le4 : collatzIter r (syracuseIter j N) ≤ 4 * syracuseIter j N := by
              cases hr_eq : r with
              | zero => simp only [collatzIter_zero]; omega
              | succ r' =>
                have hr'_le : r' ≤ syracuseVal (syracuseIter j N) := by
                  rw [syracuseCollatzSteps_succ_right_cp] at hhi
                  have : r' + 1 = t - syracuseCollatzSteps j N := hr_eq.symm
                  omega
                rw [collatzIter_within_syracuse_step_cp hodd_j r' hr'_le]
                have hmul := syracuseVal_mul_syracuseStep (syracuseIter j N)
                have hle_pow : 2 ^ (syracuseVal (syracuseIter j N) - r') *
                    syracuseStep (syracuseIter j N) ≤
                    2 ^ syracuseVal (syracuseIter j N) * syracuseStep (syracuseIter j N) :=
                  Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega))
                omega
            set d := j - mstar
            have hj_eq : j = d + mstar := by omega
            have hsyr_le : syracuseIter j N ≤ 2 ^ d * syracuseIter mstar N := by
              rw [hj_eq, syracuseIter_add]
              exact syracuseIter_le_pow_two_mul (syracuseIter_odd_of_odd hN_Odd mstar) d
            have hd_le : d ≤ mB - mstar := by omega
            have h2d_le : 2 ^ d ≤ 2 ^ (mB - mstar) := Nat.pow_le_pow_right (by omega) hd_le
            have hmstar_le : (syracuseIter mstar N : ℝ) ≤ (n : ℝ) ^ (1 / 8 : ℝ) := by
              rw [← firstPassageLoc_eq_syracuseIter hr8]
              exact firstPassageLoc_le hr8
            have hcolR : (collatzIter r (syracuseIter j N) : ℝ) ≤
                4 * (2 : ℝ) ^ (mB - mstar) * (syracuseIter mstar N : ℝ) := by
              have hnat : collatzIter r (syracuseIter j N) ≤
                  4 * 2 ^ (mB - mstar) * syracuseIter mstar N :=
                calc
                  collatzIter r (syracuseIter j N) ≤ 4 * syracuseIter j N := hcol_le4
                  _ ≤ 4 * (2 ^ d * syracuseIter mstar N) := Nat.mul_le_mul_left 4 hsyr_le
                  _ = 4 * 2 ^ d * syracuseIter mstar N := by ring
                  _ ≤ 4 * 2 ^ (mB - mstar) * syracuseIter mstar N :=
                    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 h2d_le)
              exact_mod_cast hnat
            have hmul_le : 4 * (2 : ℝ) ^ (mB - mstar) * (syracuseIter mstar N : ℝ) ≤
                4 * (2 : ℝ) ^ (mB - mstar) * (n : ℝ) ^ (1 / 8 : ℝ) :=
              mul_le_mul_of_nonneg_left hmstar_le (by positivity)
            linarith
        nlinarith

/-- Deterministic post-`n^(1/8)` peak transfer (Syracuse version). -/
theorem syracuse_post_rpow_peak_lt_self {n : ℕ} (hn : 1024 ≤ n) {B Λ : ℝ} (hΛ : 1 ≤ Λ)
    (hr8 : reachesLe ((n : ℝ) ^ (1 / 8 : ℝ)) (stripTwos n))
    (hpeak8 : ∀ j ≤ firstPassageTime ((n : ℝ) ^ (1 / 8 : ℝ)) (stripTwos n),
      (syracuseIter j (stripTwos n) : ℝ) < Λ * (n : ℝ))
    (hhit8 : (7 / 8 : ℝ) / Real.log (4 / 3 : ℝ) - 1 / 100 <
      (firstPassageTime ((n : ℝ) ^ (1 / 8 : ℝ)) (stripTwos n) : ℝ) / Real.log (n : ℝ))
    (hrB : reachesLe B (stripTwos n))
    (hhitB : (firstPassageTime B (stripTwos n) : ℝ) / Real.log (n : ℝ) <
      1 / Real.log (4 / 3 : ℝ) + 1 / 100) :
    ∀ j ≤ firstPassageTime B (stripTwos n), (syracuseIter j (stripTwos n) : ℝ) < Λ * (n : ℝ) := by
  have hn1 : 1 ≤ n := by omega
  by_cases hB_ge : (n : ℝ) ^ (1 / 8 : ℝ) ≤ B
  · intro j hj
    exact hpeak8 j (le_trans hj (firstPassageTime_anti hB_ge hr8))
  · push Not at hB_ge
    set N := stripTwos n
    set mstar := firstPassageTime ((n : ℝ) ^ (1 / 8 : ℝ)) N
    set mB := firstPassageTime B N
    have hN_Odd : Odd N := Nat.odd_iff.mpr (stripTwos_mod_two hn1)
    have hm_le : mstar ≤ mB := firstPassageTime_anti (le_of_lt hB_ge) hrB
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have h43_gt : (1 / 4 : ℝ) < Real.log (4 / 3 : ℝ) := log_four_thirds_gt_quarter_cp
    have h43_pos : 0 < Real.log (4 / 3 : ℝ) := by linarith
    have hgap_R : ((mB - mstar : ℕ) : ℝ) < (3 / 5 : ℝ) * Real.log (n : ℝ) := by
      have hsub : ((mB - mstar : ℕ) : ℝ) = (mB : ℝ) - (mstar : ℝ) := Nat.cast_sub hm_le
      have h1 : (mB : ℝ) / Real.log (n : ℝ) - (mstar : ℝ) / Real.log (n : ℝ) <
          (1 / 8 : ℝ) / Real.log (4 / 3 : ℝ) + 2 / 100 := by
        have hrew : (1 : ℝ) / Real.log (4 / 3 : ℝ) - (7 / 8 : ℝ) / Real.log (4 / 3 : ℝ) =
            (1 / 8 : ℝ) / Real.log (4 / 3 : ℝ) := by ring
        linarith
      have hinv : (1 / 8 : ℝ) / Real.log (4 / 3 : ℝ) < 1 / 2 := by
        rw [div_lt_iff₀ h43_pos]; linarith
      have h2 : ((mB : ℝ) - (mstar : ℝ)) / Real.log (n : ℝ) < 3 / 5 := by
        rw [sub_div]; linarith
      rw [hsub]
      exact (div_lt_iff₀ hlogn_pos).mp h2
    have h4n35_lt : 4 * (n : ℝ) ^ (3 / 5 : ℝ) < (n : ℝ) := by
      have h1024 : (1024 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have h25 : (4 : ℝ) < (n : ℝ) ^ (2 / 5 : ℝ) := by
        have h16 : (16 : ℝ) ≤ (n : ℝ) ^ (2 / 5 : ℝ) := by
          have hpow : (16 : ℝ) = (1024 : ℝ) ^ (2 / 5 : ℝ) := by
            have h1 : (1024 : ℝ) = (2 : ℝ) ^ (10 : ℝ) := by norm_num
            rw [h1, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
            norm_num
          rw [hpow]
          exact Real.rpow_le_rpow (by norm_num) h1024 (by norm_num)
        linarith
      have hmul := mul_lt_mul_of_pos_right h25 (Real.rpow_pos_of_pos hn_pos (3 / 5 : ℝ))
      rw [← Real.rpow_add hn_pos] at hmul
      norm_num at hmul
      linarith
    have hmul_lt_n : (2 : ℝ) ^ (mB - mstar) * (n : ℝ) ^ (1 / 8 : ℝ) < (n : ℝ) := by
      have h2_le : (2 : ℝ) ^ (mB - mstar) ≤ (n : ℝ) ^ ((3 / 5 : ℝ) * Real.log 2) := by
        have hlog_lhs : Real.log ((2 : ℝ) ^ (mB - mstar)) ≤
            Real.log ((n : ℝ) ^ ((3 / 5 : ℝ) * Real.log 2)) := by
          rw [Real.log_pow, Real.log_rpow hn_pos]
          nlinarith [log_two_gt_069_cp]
        exact (Real.log_le_log_iff (by positivity) (Real.rpow_pos_of_pos hn_pos _)).mp hlog_lhs
      have hexp : (3 / 5 : ℝ) * Real.log 2 + 1 / 8 ≤ 3 / 5 := by
        linarith [log_two_lt_070_cp]
      have h1 : (n : ℝ) ^ ((3 / 5 : ℝ) * Real.log 2) * (n : ℝ) ^ (1 / 8 : ℝ) ≤
          (n : ℝ) ^ (3 / 5 : ℝ) := by
        rw [← Real.rpow_add hn_pos]
        exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) hexp
      nlinarith [Real.rpow_pos_of_pos hn_pos (1 / 8 : ℝ), Real.rpow_pos_of_pos hn_pos (3 / 5 : ℝ)]
    intro j hj
    by_cases hj8 : j ≤ mstar
    · exact hpeak8 j hj8
    · push Not at hj8
      set d := j - mstar
      have hj_eq : j = d + mstar := by omega
      have hsyr_le : syracuseIter j N ≤ 2 ^ d * syracuseIter mstar N := by
        rw [hj_eq, syracuseIter_add]
        exact syracuseIter_le_pow_two_mul (syracuseIter_odd_of_odd hN_Odd mstar) d
      have h2d_le : 2 ^ d ≤ 2 ^ (mB - mstar) := Nat.pow_le_pow_right (by omega) (by omega)
      have hmstar_le : (syracuseIter mstar N : ℝ) ≤ (n : ℝ) ^ (1 / 8 : ℝ) := by
        rw [← firstPassageLoc_eq_syracuseIter hr8]
        exact firstPassageLoc_le hr8
      have h1 : (syracuseIter j N : ℝ) ≤ (2 : ℝ) ^ (mB - mstar) * (syracuseIter mstar N : ℝ) := by
        have hnat : syracuseIter j N ≤ 2 ^ (mB - mstar) * syracuseIter mstar N :=
          le_trans hsyr_le (Nat.mul_le_mul_right _ h2d_le)
        exact_mod_cast hnat
      have h2 : (2 : ℝ) ^ (mB - mstar) * (syracuseIter mstar N : ℝ) ≤
          (2 : ℝ) ^ (mB - mstar) * (n : ℝ) ^ (1 / 8 : ℝ) :=
        mul_le_mul_of_nonneg_left hmstar_le (by positivity)
      nlinarith

end CramerDeterministic

/-!
## 3. Exact Finite-Sum Supermartingale Doob Maximal Inequality
-/

section CramerDoob

open scoped Classical

private noncomputable def tupleRatio {d P : ℕ} (t : Fin d → Fin P) : ℝ :=
  (3 : ℝ) ^ d / (2 : ℝ) ^ (∑ i : Fin d, ((t i).val + 1))

private noncomputable def tuplePrefixRatio {n P : ℕ} (m : ℕ) (t : Fin n → Fin P) : ℝ :=
  syrRatio m (List.ofFn (fun i : Fin n => (t i).val + 1))

private theorem sum_geom_step_ratio (P : ℕ) :
    ∑ a : Fin P, (1 / 2 : ℝ) ^ (a.val + 1) * ((3 : ℝ) / (2 : ℝ) ^ (a.val + 1)) =
      1 - (1 / 4 : ℝ) ^ P := by
  have h1 : ∀ a : Fin P,
      (1 / 2 : ℝ) ^ (a.val + 1) * ((3 : ℝ) / (2 : ℝ) ^ (a.val + 1)) =
        (3 / 4 : ℝ) * (1 / 4 : ℝ) ^ a.val := by
    intro a
    rw [pow_succ, pow_succ]
    have hpow : (1 / 4 : ℝ) ^ a.val = (1 / 2 : ℝ) ^ a.val * (1 / 2 : ℝ) ^ a.val := by
      rw [← mul_pow]; norm_num
    rw [hpow, one_div_pow]
    ring
  simp_rw [h1, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun k => (1 / 4 : ℝ) ^ k) P]
  have hg := geom_sum_mul (1 / 4 : ℝ) P
  linarith

private theorem sum_geomTupleWeight_mul_tupleRatio (d P : ℕ) :
    ∑ t : Fin d → Fin P, geomTupleWeight t * tupleRatio t = (1 - (1 / 4 : ℝ) ^ P) ^ d := by
  induction d with
  | zero =>
    simp [geomTupleWeight, tupleRatio]
  | succ d ih =>
    let e : Fin P × (Fin d → Fin P) ≃ (Fin (d + 1) → Fin P) :=
      Fin.consEquiv (fun _ : Fin (d + 1) => Fin P)
    rw [← Fintype.sum_equiv e
      (fun p => geomTupleWeight (e p) * tupleRatio (e p))
      (fun t => geomTupleWeight t * tupleRatio t)
      (fun _ => rfl)]
    rw [Fintype.sum_prod_type]
    have hfactor : ∀ (a : Fin P) (t' : Fin d → Fin P),
        geomTupleWeight (e (a, t')) * tupleRatio (e (a, t')) =
          ((1 / 2 : ℝ) ^ (a.val + 1) * ((3 : ℝ) / (2 : ℝ) ^ (a.val + 1))) *
            (geomTupleWeight t' * tupleRatio t') := by
      intro a t'
      have h0 : (e (a, t') 0).val = a.val := rfl
      have hs : ∀ i : Fin d, (e (a, t') i.succ).val = (t' i).val := fun _ => rfl
      have hwt : geomTupleWeight (e (a, t')) =
          (1 / 2 : ℝ) ^ (a.val + 1) * geomTupleWeight t' := by
        unfold geomTupleWeight
        rw [Fin.sum_univ_succ, pow_add]
        simp_rw [h0, hs]
      have hrat : tupleRatio (e (a, t')) =
          ((3 : ℝ) / (2 : ℝ) ^ (a.val + 1)) * tupleRatio t' := by
        unfold tupleRatio
        rw [Fin.sum_univ_succ, pow_succ', pow_add]
        simp_rw [h0, hs]
        ring
      rw [hwt, hrat]
      ring
    simp_rw [hfactor, ← Finset.mul_sum, ih, ← Finset.sum_mul, sum_geom_step_ratio, pow_succ']

private def splitFinEquiv {n P m : ℕ} (hm : m ≤ n) :
    (Fin m → Fin P) × (Fin (n - m) → Fin P) ≃ (Fin n → Fin P) where
  toFun p i :=
    if h : i.val < m then p.1 ⟨i.val, h⟩
    else p.2 ⟨i.val - m, by omega⟩
  invFun t :=
    (fun i => t ⟨i.val, lt_of_lt_of_le i.isLt hm⟩,
     fun j => t ⟨m + j.val, by omega⟩)
  left_inv p := by
    ext i
    · simp [i.isLt]
    · have hnot : ¬ (m + i.val < m) := by omega
      simp [hnot]
  right_inv t := by
    funext i
    by_cases h : i.val < m
    · simp [h]
    · simp only [h, ↓reduceDIte]
      congr 1; ext; dsimp; omega

private theorem splitFinEquiv_left {n P m : ℕ} (hm : m ≤ n)
    (t₁ : Fin m → Fin P) (t₂ : Fin (n - m) → Fin P) (i : Fin m) :
    splitFinEquiv hm (t₁, t₂) ⟨i.val, lt_of_lt_of_le i.isLt hm⟩ = t₁ i := by
  simp [splitFinEquiv, i.isLt]

private theorem splitFinEquiv_right {n P m : ℕ} (hm : m ≤ n)
    (t₁ : Fin m → Fin P) (t₂ : Fin (n - m) → Fin P) (j : Fin (n - m)) :
    splitFinEquiv hm (t₁, t₂) ⟨m + j.val, by omega⟩ = t₂ j := by
  have hnot : ¬ (m + j.val < m) := by omega
  simp [splitFinEquiv, hnot]

private theorem splitFinEquiv_sum {n P m : ℕ} (hm : m ≤ n)
    (t₁ : Fin m → Fin P) (t₂ : Fin (n - m) → Fin P) :
    ∑ i : Fin n, ((splitFinEquiv hm (t₁, t₂) i).val + 1) =
      (∑ i : Fin m, ((t₁ i).val + 1)) + ∑ j : Fin (n - m), ((t₂ j).val + 1) := by
  let hsum : m + (n - m) = n := Nat.add_sub_of_le hm
  let eIdx : Fin m ⊕ Fin (n - m) ≃ Fin n := finSumFinEquiv.trans (finCongr hsum)
  rw [← Fintype.sum_equiv eIdx
    (fun x => (splitFinEquiv hm (t₁, t₂) (eIdx x)).val + 1)
    (fun i => (splitFinEquiv hm (t₁, t₂) i).val + 1)
    (fun _ => rfl)]
  rw [Fintype.sum_sum_type]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    have he : eIdx (Sum.inl i) = ⟨i.val, lt_of_lt_of_le i.isLt hm⟩ := by
      ext; simp [eIdx]
    rw [he, splitFinEquiv_left hm t₁ t₂ i]
  · apply Finset.sum_congr rfl
    intro j _
    have he : eIdx (Sum.inr j) = ⟨m + j.val, by omega⟩ := by
      ext; simp [eIdx]
    rw [he, splitFinEquiv_right hm t₁ t₂ j]

private theorem splitFinEquiv_weight {n P m : ℕ} (hm : m ≤ n)
    (t₁ : Fin m → Fin P) (t₂ : Fin (n - m) → Fin P) :
    geomTupleWeight (splitFinEquiv hm (t₁, t₂)) =
      geomTupleWeight t₁ * geomTupleWeight t₂ := by
  unfold geomTupleWeight
  rw [splitFinEquiv_sum hm t₁ t₂, pow_add]

private theorem splitFinEquiv_ratio {n P m : ℕ} (hm : m ≤ n)
    (t₁ : Fin m → Fin P) (t₂ : Fin (n - m) → Fin P) :
    tupleRatio (splitFinEquiv hm (t₁, t₂)) =
      tupleRatio t₁ * tupleRatio t₂ := by
  unfold tupleRatio
  have h3 : (3 : ℝ) ^ n = (3 : ℝ) ^ m * (3 : ℝ) ^ (n - m) := by
    rw [← pow_add, Nat.add_sub_of_le hm]
  rw [splitFinEquiv_sum hm t₁ t₂, pow_add, h3]
  ring

private theorem list_ofFn_take_eq {n P m : ℕ} (hm : m ≤ n) (t : Fin n → Fin P) :
    (List.ofFn (fun i : Fin n => (t i).val + 1)).take m =
      List.ofFn (fun i : Fin m => (t ⟨i.val, lt_of_lt_of_le i.isLt hm⟩).val + 1) := by
  apply List.ext_getElem
  · simp [hm]
  · intro k hk1 hk2
    simp

private theorem tuplePrefixRatio_eq_tupleRatio {n P : ℕ} (t : Fin n → Fin P) :
    tuplePrefixRatio n t = tupleRatio t := by
  unfold tuplePrefixRatio syrRatio tupleRatio
  rw [list_ofFn_take_eq le_rfl t, List.sum_ofFn]

private theorem splitFinEquiv_prefixRatio {n P m k : ℕ} (hm : m ≤ n) (hk : k ≤ m)
    (t₁ : Fin m → Fin P) (t₂ : Fin (n - m) → Fin P) :
    tuplePrefixRatio k (splitFinEquiv hm (t₁, t₂)) = tuplePrefixRatio k t₁ := by
  unfold tuplePrefixRatio syrRatio
  rw [list_ofFn_take_eq (le_trans hk hm), list_ofFn_take_eq hk]
  congr 2
  apply congrArg List.sum
  apply congrArg List.ofFn
  funext i
  have h := splitFinEquiv_left hm t₁ t₂ ⟨i.val, lt_of_lt_of_le i.isLt hk⟩
  exact congrArg (fun x : Fin P => x.val + 1) h

/-- **Exact finite-sum supermartingale Doob maximal inequality**:
for ALL `n P : ℕ` and ALL `u > 0`,
`geomTruncProb n P (fun as => ∃ m ≤ n, u ≤ syrRatio m as) ≤ 1 / u`.
Zero truncation error is lost because `0 ≤ 1 - 2^(-P) ≤ 1 - 4^(-P) ≤ 1`. -/
theorem geomTrunc_doob_supermartingale_max_le (n P : ℕ) {u : ℝ} (hu : 0 < u) :
    geomTruncProb n P (fun as => ∃ m ≤ n, u ≤ syrRatio m as) ≤ 1 / u := by
  unfold geomTruncProb
  set B : Finset (Fin n → Fin P) :=
    Finset.univ.filter (fun t => ∃ m ≤ n, u ≤ tuplePrefixRatio m t)
  refine le_trans (b := ∑ t ∈ B, geomTupleWeight t)
    (le_of_eq (Finset.sum_congr (by ext t; simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]; rfl) (fun _ _ => rfl))) ?_
  let Bm : ℕ → Finset (Fin n → Fin P) := fun m =>
    Finset.univ.filter (fun t => u ≤ tuplePrefixRatio m t ∧ ∀ k < m, tuplePrefixRatio k t < u)
  have hB_eq : B = (Finset.range (n + 1)).biUnion Bm := by
    ext t
    simp only [B, Bm, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_range]
    constructor
    · intro hex
      set m0 := Nat.find hex
      have hm0_spec : m0 ≤ n ∧ u ≤ tuplePrefixRatio m0 t := Nat.find_spec hex
      refine ⟨m0, by omega, hm0_spec.2, ?_⟩
      intro k hk
      by_contra hge
      push Not at hge
      exact Nat.find_min hex hk ⟨by omega, hge⟩
    · rintro ⟨m, hm, hge, _⟩
      exact ⟨m, by omega, hge⟩
  have hdisj : Set.PairwiseDisjoint (Finset.range (n + 1) : Set ℕ) Bm := by
    intro m₁ _ m₂ _ hne
    change Disjoint (Bm m₁) (Bm m₂)
    rw [Finset.disjoint_left]
    intro t ht₁ ht₂
    simp only [Bm, Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · linarith [ht₂.2 m₁ hlt]
    · linarith [ht₁.2 m₂ hgt]
  have hp_le_q : (1 - (1 / 2 : ℝ) ^ P) ≤ (1 - (1 / 4 : ℝ) ^ P) := by
    have h42 : (1 / 4 : ℝ) ^ P ≤ (1 / 2 : ℝ) ^ P :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) P
    linarith
  have hp_nn : 0 ≤ (1 - (1 / 2 : ℝ) ^ P) := by
    have h1 : (1 / 2 : ℝ) ^ P ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  have hper_m : ∀ m ∈ Finset.range (n + 1),
      u * ∑ t ∈ Bm m, geomTupleWeight t ≤
        ∑ t ∈ Bm m, geomTupleWeight t * tupleRatio t := by
    intro m hm_mem
    have hm : m ≤ n := by rw [Finset.mem_range] at hm_mem; omega
    let e := splitFinEquiv (P := P) hm
    let B'm : Finset (Fin m → Fin P) :=
      Finset.univ.filter (fun t₁ => u ≤ tuplePrefixRatio m t₁ ∧ ∀ k < m, tuplePrefixRatio k t₁ < u)
    have hmem_iff : ∀ p : (Fin m → Fin P) × (Fin (n - m) → Fin P),
        e p ∈ Bm m ↔ p.1 ∈ B'm := by
      intro ⟨t₁, t₂⟩
      simp only [Bm, B'm, Finset.mem_filter, Finset.mem_univ, true_and]
      change (u ≤ tuplePrefixRatio m (splitFinEquiv hm (t₁, t₂)) ∧
          ∀ k < m, tuplePrefixRatio k (splitFinEquiv hm (t₁, t₂)) < u) ↔ _
      rw [splitFinEquiv_prefixRatio hm le_rfl t₁ t₂]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1, fun k hk => by rw [← splitFinEquiv_prefixRatio hm (le_of_lt hk) t₁ t₂]; exact h2 k hk⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1, fun k hk => by rw [splitFinEquiv_prefixRatio hm (le_of_lt hk) t₁ t₂]; exact h2 k hk⟩
    have hsum_w :
        ∑ t ∈ Bm m, geomTupleWeight t =
          (∑ t₁ ∈ B'm, geomTupleWeight t₁) * (1 - (1 / 2 : ℝ) ^ P) ^ (n - m) := by
      have h1 :
          ∑ t ∈ Bm m, geomTupleWeight t =
            ∑ t : Fin n → Fin P, if t ∈ Bm m then geomTupleWeight t else 0 := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      rw [h1, ← Fintype.sum_equiv e
        (fun p => if e p ∈ Bm m then geomTupleWeight (e p) else 0)
        (fun t => if t ∈ Bm m then geomTupleWeight t else 0)
        (fun _ => rfl), Fintype.sum_prod_type]
      simp_rw [hmem_iff]
      dsimp only [e]
      simp_rw [splitFinEquiv_weight hm]
      have h2 :
          ∑ t₁ : Fin m → Fin P, ∑ t₂ : Fin (n - m) → Fin P,
              (if t₁ ∈ B'm then geomTupleWeight t₁ * geomTupleWeight t₂ else 0) =
            ∑ t₁ : Fin m → Fin P,
              (if t₁ ∈ B'm then geomTupleWeight t₁ else 0) *
                ∑ t₂ : Fin (n - m) → Fin P, geomTupleWeight t₂ := by
        apply Finset.sum_congr rfl
        intro t₁ _
        by_cases h : t₁ ∈ B'm <;> simp [h, Finset.mul_sum]
      rw [h2, ← Finset.sum_mul, sum_geomTupleWeight (n - m) P, ← Finset.sum_filter,
        Finset.filter_mem_eq_inter, Finset.univ_inter]
    have hsum_wr :
        ∑ t ∈ Bm m, geomTupleWeight t * tupleRatio t =
          (∑ t₁ ∈ B'm, geomTupleWeight t₁ * tupleRatio t₁) * (1 - (1 / 4 : ℝ) ^ P) ^ (n - m) := by
      have h1 :
          ∑ t ∈ Bm m, geomTupleWeight t * tupleRatio t =
            ∑ t : Fin n → Fin P, if t ∈ Bm m then geomTupleWeight t * tupleRatio t else 0 := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      rw [h1, ← Fintype.sum_equiv e
        (fun p => if e p ∈ Bm m then geomTupleWeight (e p) * tupleRatio (e p) else 0)
        (fun t => if t ∈ Bm m then geomTupleWeight t * tupleRatio t else 0)
        (fun _ => rfl), Fintype.sum_prod_type]
      simp_rw [hmem_iff]
      dsimp only [e]
      simp_rw [splitFinEquiv_weight hm, splitFinEquiv_ratio hm]
      have h2 :
          ∑ t₁ : Fin m → Fin P, ∑ t₂ : Fin (n - m) → Fin P,
              (if t₁ ∈ B'm then (geomTupleWeight t₁ * geomTupleWeight t₂) * (tupleRatio t₁ * tupleRatio t₂) else 0) =
            ∑ t₁ : Fin m → Fin P,
              (if t₁ ∈ B'm then geomTupleWeight t₁ * tupleRatio t₁ else 0) *
                ∑ t₂ : Fin (n - m) → Fin P, geomTupleWeight t₂ * tupleRatio t₂ := by
        apply Finset.sum_congr rfl
        intro t₁ _
        by_cases h : t₁ ∈ B'm
        · simp only [h, ↓reduceIte, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro t₂ _; ring
        · simp [h]
      rw [h2, ← Finset.sum_mul, sum_geomTupleWeight_mul_tupleRatio (n - m) P, ← Finset.sum_filter,
        Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [hsum_w, hsum_wr]
    have hpre : u * ∑ t₁ ∈ B'm, geomTupleWeight t₁ ≤
        ∑ t₁ ∈ B'm, geomTupleWeight t₁ * tupleRatio t₁ := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro t₁ ht₁
      have hge : u ≤ tupleRatio t₁ := by
        rw [← tuplePrefixRatio_eq_tupleRatio]
        exact (Finset.mem_filter.mp ht₁).2.1
      have hw : 0 ≤ geomTupleWeight t₁ := geomTupleWeight_nonneg t₁
      nlinarith
    have hpre_nn : 0 ≤ ∑ t₁ ∈ B'm, geomTupleWeight t₁ * tupleRatio t₁ :=
      Finset.sum_nonneg (fun t₁ _ => mul_nonneg (geomTupleWeight_nonneg t₁) (by unfold tupleRatio; positivity))
    have hpow_le : (1 - (1 / 2 : ℝ) ^ P) ^ (n - m) ≤ (1 - (1 / 4 : ℝ) ^ P) ^ (n - m) :=
      pow_le_pow_left₀ hp_nn hp_le_q (n - m)
    calc
      u * ((∑ t₁ ∈ B'm, geomTupleWeight t₁) * (1 - (1 / 2 : ℝ) ^ P) ^ (n - m))
          = (u * ∑ t₁ ∈ B'm, geomTupleWeight t₁) * (1 - (1 / 2 : ℝ) ^ P) ^ (n - m) := by ring
      _ ≤ (∑ t₁ ∈ B'm, geomTupleWeight t₁ * tupleRatio t₁) * (1 - (1 / 2 : ℝ) ^ P) ^ (n - m) :=
            mul_le_mul_of_nonneg_right hpre (pow_nonneg hp_nn _)
      _ ≤ (∑ t₁ ∈ B'm, geomTupleWeight t₁ * tupleRatio t₁) * (1 - (1 / 4 : ℝ) ^ P) ^ (n - m) :=
            mul_le_mul_of_nonneg_left hpow_le hpre_nn
  have htotal : u * ∑ t ∈ B, geomTupleWeight t ≤ 1 := by
    calc
      u * ∑ t ∈ B, geomTupleWeight t
          = u * ∑ m ∈ Finset.range (n + 1), ∑ t ∈ Bm m, geomTupleWeight t := by
            rw [hB_eq, Finset.sum_biUnion hdisj]
      _ = ∑ m ∈ Finset.range (n + 1), u * ∑ t ∈ Bm m, geomTupleWeight t := Finset.mul_sum _ _ _
      _ ≤ ∑ m ∈ Finset.range (n + 1), ∑ t ∈ Bm m, geomTupleWeight t * tupleRatio t :=
            Finset.sum_le_sum hper_m
      _ = ∑ t ∈ B, geomTupleWeight t * tupleRatio t := by
            rw [hB_eq, Finset.sum_biUnion hdisj]
      _ ≤ ∑ t : Fin n → Fin P, geomTupleWeight t * tupleRatio t :=
            Finset.sum_le_univ_sum_of_nonneg (fun t => mul_nonneg (geomTupleWeight_nonneg t) (by unfold tupleRatio; positivity))
      _ = (1 - (1 / 4 : ℝ) ^ P) ^ n := sum_geomTupleWeight_mul_tupleRatio n P
      _ ≤ 1 := pow_le_one₀ (by linarith) (by linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) P])
  rw [le_div_iff₀ hu]
  linarith

end CramerDoob

/-!
## 4. Cramér–Lundberg Peak-Excursion Laws (at `n^ε`, Fixed Cutoff `N₀`, & Natural Density `1`)
-/

section CramerPeakLaws

open scoped Classical

private theorem twoVal_pow_two_mul_of_odd {N : ℕ} (hN : Odd N) (a : ℕ) :
    twoVal (2 ^ a * N) = a := by
  have hN_odd : N % 2 = 1 := Nat.odd_iff.mp hN
  have hN_pos : 1 ≤ N := by omega
  induction a with
  | zero =>
    simp only [pow_zero, one_mul]
    exact twoVal_odd hN_odd
  | succ a ih =>
    have hmul : 2 ^ (a + 1) * N = 2 * (2 ^ a * N) := by rw [pow_succ']; ring
    rw [hmul, twoVal_even (by positivity : 2 * (2 ^ a * N) ≠ 0) (Nat.mul_mod_right 2 _),
      Nat.mul_div_cancel_left _ (by omega), ih]

private theorem dyadic_block_card_sum_le (X a₀ : ℕ) (P_blk : ℕ → ℕ → Prop) :
    ∑ a ∈ Finset.range a₀,
      ∑ j ∈ (Finset.range (Nat.log 2 X + 1)).filter (fun j => P_blk a (X / 2 ^ a / 2 ^ j)),
        (dyadicOdd (X / 2 ^ a / 2 ^ j)).card ≤ X := by
  let S : Finset ℕ :=
    (Finset.range a₀).biUnion (fun a =>
      ((Finset.range (Nat.log 2 X + 1)).filter (fun j => P_blk a (X / 2 ^ a / 2 ^ j))).biUnion
        (fun j => (dyadicOdd (X / 2 ^ a / 2 ^ j)).image (fun N => 2 ^ a * N)))
  have hS_sub : S ⊆ Finset.Icc 1 X := by
    intro n hn
    simp only [S, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_range,
      dyadicOdd, Finset.mem_Ioc] at hn
    rcases hn with ⟨a, _, j, ⟨_, _⟩, N, ⟨⟨hlo, hhi⟩, hodd⟩, rfl⟩
    rw [Finset.mem_Icc]
    have hN_pos : 1 ≤ N := by rcases hodd with ⟨q, hq⟩; omega
    refine ⟨Nat.one_le_iff_ne_zero.mpr (by positivity), ?_⟩
    have h1 : N ≤ X / 2 ^ a := le_trans hhi (Nat.div_le_self _ _)
    calc
      2 ^ a * N ≤ 2 ^ a * (X / 2 ^ a) := Nat.mul_le_mul_left _ h1
      _ ≤ X := Nat.mul_div_le X (2 ^ a)
  have hdisj_a : Set.PairwiseDisjoint (Finset.range a₀ : Set ℕ)
      (fun a => ((Finset.range (Nat.log 2 X + 1)).filter (fun j => P_blk a (X / 2 ^ a / 2 ^ j))).biUnion
        (fun j => (dyadicOdd (X / 2 ^ a / 2 ^ j)).image (fun N => 2 ^ a * N))) := by
    intro a₁ _ a₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro n hn₁ hn₂
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, dyadicOdd] at hn₁ hn₂
    rcases hn₁ with ⟨j₁, _, N₁, ⟨_, hodd₁⟩, rfl⟩
    rcases hn₂ with ⟨j₂, _, N₂, ⟨_, hodd₂⟩, heq⟩
    have htv1 : twoVal (2 ^ a₁ * N₁) = a₁ := twoVal_pow_two_mul_of_odd hodd₁ a₁
    have htv2 : twoVal (2 ^ a₂ * N₂) = a₂ := twoVal_pow_two_mul_of_odd hodd₂ a₂
    rw [← heq] at htv1
    exact hne (htv1.symm.trans htv2)
  have hdisj_j : ∀ a, Set.PairwiseDisjoint
      (((Finset.range (Nat.log 2 X + 1)).filter (fun j => P_blk a (X / 2 ^ a / 2 ^ j))) : Set ℕ)
      (fun j => (dyadicOdd (X / 2 ^ a / 2 ^ j)).image (fun N => 2 ^ a * N)) := by
    intro a j₁ _ j₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro n hn₁ hn₂
    simp only [Finset.mem_image, dyadicOdd, Finset.mem_filter, Finset.mem_Ioc] at hn₁ hn₂
    rcases hn₁ with ⟨N₁, ⟨⟨hlo₁, hhi₁⟩, _⟩, rfl⟩
    rcases hn₂ with ⟨N₂, ⟨⟨hlo₂, hhi₂⟩, _⟩, heq⟩
    have hN_eq : N₂ = N₁ := Nat.eq_of_mul_eq_mul_left Nat.one_le_two_pow heq
    subst hN_eq
    have hstep : ∀ k, X / 2 ^ a / 2 ^ k / 2 = X / 2 ^ a / 2 ^ (k + 1) := by
      intro k
      rw [Nat.div_div_eq_div_mul, pow_succ]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [hstep j₁] at hlo₁
      have hle : X / 2 ^ a / 2 ^ j₂ ≤ X / 2 ^ a / 2 ^ (j₁ + 1) :=
        Nat.div_le_div_left (Nat.pow_le_pow_right (by omega) (by omega)) (by positivity)
      omega
    · rw [hstep j₂] at hlo₂
      have hle : X / 2 ^ a / 2 ^ j₁ ≤ X / 2 ^ a / 2 ^ (j₂ + 1) :=
        Nat.div_le_div_left (Nat.pow_le_pow_right (by omega) (by omega)) (by positivity)
      omega
  have hcard_S :
      S.card = ∑ a ∈ Finset.range a₀,
        ∑ j ∈ (Finset.range (Nat.log 2 X + 1)).filter (fun j => P_blk a (X / 2 ^ a / 2 ^ j)),
          (dyadicOdd (X / 2 ^ a / 2 ^ j)).card := by
    rw [Finset.card_biUnion hdisj_a]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.card_biUnion (hdisj_j a)]
    apply Finset.sum_congr rfl
    intro j _
    exact Finset.card_image_of_injective _ (fun x y h => Nat.eq_of_mul_eq_mul_left Nat.one_le_two_pow h)
  rw [← hcard_S]
  calc
    S.card ≤ (Finset.Icc 1 X).card := Finset.card_le_card hS_sub
    _ = X := by rw [Nat.card_Icc]; omega

private theorem exists_dyadic_block_mem {X N a : ℕ} (hN_odd : Odd N) (hN_pos : 1 ≤ N)
    (hN_le : N ≤ X / 2 ^ a) :
    ∃ j < Nat.log 2 X + 1, N ∈ dyadicOdd (X / 2 ^ a / 2 ^ j) ∧ N ≤ X / 2 ^ a / 2 ^ j := by
  set Y := X / 2 ^ a
  set j := Nat.log 2 (Y / N)
  have hYN_pos : 1 ≤ Y / N := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hj_le_log : j ≤ Nat.log 2 X := by
    have h1 : Y / N ≤ X := le_trans (Nat.div_le_self Y N) (Nat.div_le_self X (2 ^ a))
    exact Nat.log_mono_right h1
  have hpow_le : 2 ^ j ≤ Y / N := Nat.pow_log_le_self 2 (by omega)
  have hlt_pow : Y / N < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by omega) (Y / N)
  have hN_hi : N ≤ Y / 2 ^ j := by
    rw [Nat.le_div_iff_mul_le (by positivity)]
    rw [Nat.le_div_iff_mul_le (by omega)] at hpow_le
    linarith [mul_comm (2 ^ j) N]
  have hN_lo : Y / 2 ^ j / 2 < N := by
    rw [Nat.div_div_eq_div_mul, ← pow_succ, Nat.div_lt_iff_lt_mul (by positivity)]
    have hmul_lt : Y < 2 ^ (j + 1) * N := by
      have hdm := Nat.div_add_mod Y N
      have hmod := Nat.mod_lt Y (by omega : 0 < N)
      nlinarith
    linarith [mul_comm (2 ^ (j + 1)) N]
  refine ⟨j, by omega, ?_, hN_hi⟩
  simp only [dyadicOdd, Finset.mem_filter, Finset.mem_Ioc]
  exact ⟨⟨hN_lo, hN_hi⟩, hN_odd⟩

private theorem eventually_poly_log_le_rpow (A : ℕ) (α : ℝ) (hα : 0 < α) :
    ∃ X₀ : ℕ, 16 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X → (Real.log (X : ℝ)) ^ A ≤ (X : ℝ) ^ α := by
  set c : ℝ := α / (2 * ((A : ℝ) + 1))
  have hc_pos : 0 < c := by positivity
  set K : ℝ := (1 / c) ^ A
  have hK_pos : 0 < K := by positivity
  set X₀ : ℕ := max 16 (Nat.ceil (K ^ (2 / α)) + 1)
  refine ⟨X₀, le_max_left _ _, ?_⟩
  intro X hX
  have hX16 : 16 ≤ X := le_trans (le_max_left _ _) hX
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hlog_le_xc : Real.log (X : ℝ) ≤ (1 / c) * (X : ℝ) ^ c := by
    have h1 : Real.log ((X : ℝ) ^ c) ≤ (X : ℝ) ^ c := by
      linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hX_pos c)]
    rw [Real.log_rpow hX_pos] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 1 / c)
    have hrew : (1 / c) * (c * Real.log (X : ℝ)) = Real.log (X : ℝ) := by
      field_simp [ne_of_gt hc_pos]
    linarith
  have hpow_le : (Real.log (X : ℝ)) ^ A ≤ K * (X : ℝ) ^ (α / 2) := by
    have h1 := pow_le_pow_left₀ (Real.log_nonneg hX1) hlog_le_xc A
    rw [mul_pow, ← Real.rpow_natCast ((X : ℝ) ^ c) A, ← Real.rpow_mul (le_of_lt hX_pos)] at h1
    have hcA : c * (A : ℝ) ≤ α / 2 := by
      dsimp only [c]
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℝ) < 2 * ((A : ℝ) + 1))]
      nlinarith
    have h2 : (X : ℝ) ^ (c * (A : ℝ)) ≤ (X : ℝ) ^ (α / 2) :=
      Real.rpow_le_rpow_of_exponent_le hX1 hcA
    exact le_trans h1 (mul_le_mul_of_nonneg_left h2 (le_of_lt hK_pos))
  have hK_le : K ≤ (X : ℝ) ^ (α / 2) := by
    have hX_ge : K ^ (2 / α) ≤ (X : ℝ) := by
      have hceil : Nat.ceil (K ^ (2 / α)) ≤ X := by
        have := le_trans (le_max_right 16 _) hX; omega
      exact le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hceil)
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (le_of_lt hK_pos) _) hX_ge
      (by positivity : (0 : ℝ) ≤ α / 2)
    rw [← Real.rpow_mul (le_of_lt hK_pos)] at h1
    have hmul : (2 / α) * (α / 2) = 1 := by field_simp [ne_of_gt hα]
    rw [hmul, Real.rpow_one] at h1
    exact h1
  calc
    (Real.log (X : ℝ)) ^ A ≤ K * (X : ℝ) ^ (α / 2) := hpow_le
    _ ≤ (X : ℝ) ^ (α / 2) * (X : ℝ) ^ (α / 2) :=
          mul_le_mul_of_nonneg_right hK_le (Real.rpow_nonneg (le_of_lt hX_pos) _)
    _ = (X : ℝ) ^ α := by rw [← Real.rpow_add hX_pos]; ring_nf

private theorem rpow_ge_of_log_ge {x α M : ℝ} (hx : 0 < x) (hM : M ≤ α * Real.log x) :
    M + 1 ≤ x ^ α := by
  have h1 : Real.exp M ≤ x ^ α := by
    rw [Real.rpow_def_of_pos hx, mul_comm]
    exact Real.exp_le_exp.mpr hM
  linarith [Real.add_one_le_exp M]

/-- Single-block dyadic TV error bound on every `Y ≥ ⌊X^(1/3)⌋₊` whenever `20000 ≤ log X`
and `(log X)^A ≤ X^(1/200)`. -/
private theorem cramer_dyadic_err_bound {X Y A : ℕ}
    (hlogX : 20000 ≤ Real.log (X : ℝ))
    (hlogA : (Real.log (X : ℝ)) ^ A ≤ (X : ℝ) ^ (1 / 200 : ℝ))
    (hYL : ⌊(X : ℝ) ^ (1 / 3 : ℝ)⌋₊ ≤ Y) :
    let n₀ := ⌊(Real.log (Y : ℝ) / Real.log 2) / 5⌋₊
    16 ≤ Y ∧ 1 ≤ n₀ ∧ 8 * 2 ^ (3 * n₀) ≤ Y ∧
    (1 / 4 : ℝ) * Real.log (X : ℝ) ≤ Real.log (Y : ℝ) ∧
    24 * ((2 ^ (3 * n₀) : ℕ) : ℝ) / (Y : ℝ) + 2 * (8 / 9 : ℝ) ^ n₀ +
      (n₀ : ℝ) * (1 / 2 : ℝ) ^ (3 * n₀) ≤ 1 / (Real.log (X : ℝ)) ^ A := by
  dsimp only
  set n₀ := ⌊(Real.log (Y : ℝ) / Real.log 2) / 5⌋₊
  have hX_pos : (0 : ℝ) < (X : ℝ) := by
    by_contra h0
    have hX0 : X = 0 := by
      have : (X : ℝ) ≤ 0 := le_of_not_gt h0
      exact_mod_cast le_antisymm this (Nat.cast_nonneg X)
    subst hX0; simp at hlogX; linarith
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by
    by_contra hlt
    have hX0 : X = 0 := by
      have : (X : ℝ) < 1 := lt_of_not_ge hlt
      have : X < 1 := by exact_mod_cast this
      omega
    subst hX0; simp at hlogX; linarith
  have hlogX_pos : 0 < Real.log (X : ℝ) := by linarith
  have hX13_100 : (100 : ℝ) ≤ (X : ℝ) ^ (1 / 3 : ℝ) := by
    linarith [rpow_ge_of_log_ge hX_pos (α := 1 / 3) (M := 100) (by linarith)]
  have hY_ge_X13 : (X : ℝ) ^ (1 / 3 : ℝ) / 2 ≤ (Y : ℝ) := by
    have h1 : (X : ℝ) ^ (1 / 3 : ℝ) - 1 < (⌊(X : ℝ) ^ (1 / 3 : ℝ)⌋₊ : ℝ) := by
      have := Nat.lt_floor_add_one ((X : ℝ) ^ (1 / 3 : ℝ)); linarith
    have h2 : (⌊(X : ℝ) ^ (1 / 3 : ℝ)⌋₊ : ℝ) ≤ (Y : ℝ) := Nat.cast_le.mpr hYL
    linarith
  have hY16 : 16 ≤ Y := by
    have hR : (16 : ℝ) ≤ (Y : ℝ) := by linarith
    exact_mod_cast hR
  have hY_pos : (0 : ℝ) < (Y : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogY_ge : (1 / 4 : ℝ) * Real.log (X : ℝ) ≤ Real.log (Y : ℝ) := by
    have h1 := Real.log_le_log (by positivity) hY_ge_X13
    rw [Real.log_div (ne_of_gt (Real.rpow_pos_of_pos hX_pos _)) (by norm_num),
      Real.log_rpow hX_pos] at h1
    linarith [log_two_lt_070_cp]
  have hn₀_ge : (1 / 15 : ℝ) * Real.log (X : ℝ) ≤ (n₀ : ℝ) := by
    have hfl : (Real.log (Y : ℝ) / Real.log 2) / 5 - 1 < (n₀ : ℝ) := by
      have := Nat.lt_floor_add_one ((Real.log (Y : ℝ) / Real.log 2) / 5); linarith
    have hdiv : (10 / 7 : ℝ) * Real.log (Y : ℝ) ≤ Real.log (Y : ℝ) / Real.log 2 := by
      rw [le_div_iff₀ (Real.log_pos (by norm_num))]
      nlinarith [log_two_lt_070_cp]
    linarith
  have hn₀_1 : 1 ≤ n₀ := by
    have : (1 : ℝ) ≤ (n₀ : ℝ) := by linarith
    exact_mod_cast this
  have h2_5n₀ : (2 : ℝ) ^ (5 * n₀) ≤ (Y : ℝ) := by
    have h1 : (n₀ : ℝ) ≤ (Real.log (Y : ℝ) / Real.log 2) / 5 :=
      Nat.floor_le (div_nonneg (div_nonneg (by linarith) (Real.log_nonneg (by norm_num))) (by norm_num))
    have h2 : (5 * n₀ : ℝ) * Real.log 2 ≤ Real.log (Y : ℝ) := by
      have h3 : (5 : ℝ) * (n₀ : ℝ) ≤ Real.log (Y : ℝ) / Real.log 2 := by linarith
      have h4 := (le_div_iff₀ (Real.log_pos (by norm_num))).mp h3
      linarith
    have h3 : Real.log ((2 : ℝ) ^ (5 * n₀)) ≤ Real.log (Y : ℝ) := by
      rw [Real.log_pow]; simpa using h2
    exact (Real.log_le_log_iff (by positivity) hY_pos).mp h3
  have h2_3n₀ : ((2 ^ (3 * n₀) : ℕ) : ℝ) ≤ (Y : ℝ) ^ (3 / 5 : ℝ) := by
    have h1 : ((2 : ℝ) ^ (3 * n₀)) ^ (5 : ℕ) ≤ (Y : ℝ) ^ (3 : ℕ) := by
      calc
        ((2 : ℝ) ^ (3 * n₀)) ^ (5 : ℕ) = ((2 : ℝ) ^ (5 * n₀)) ^ (3 : ℕ) := by
          rw [← pow_mul, ← pow_mul]; congr 1; ring
        _ ≤ (Y : ℝ) ^ (3 : ℕ) := pow_le_pow_left₀ (by positivity) h2_5n₀ 3
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 5)
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (3 * n₀)) 5, ← Real.rpow_mul (by positivity),
      ← Real.rpow_natCast (Y : ℝ) 3, ← Real.rpow_mul (le_of_lt hY_pos)] at h2
    norm_num at h2
    simpa using h2
  have h8_le : 8 * 2 ^ (3 * n₀) ≤ Y := by
    have hY25 : (8 : ℝ) ≤ (Y : ℝ) ^ (2 / 5 : ℝ) := by
      linarith [rpow_ge_of_log_ge hY_pos (α := 2 / 5) (M := 8) (by linarith)]
    have hmul : (8 : ℝ) * ((2 ^ (3 * n₀) : ℕ) : ℝ) ≤ (Y : ℝ) := by
      calc
        (8 : ℝ) * ((2 ^ (3 * n₀) : ℕ) : ℝ)
            ≤ (Y : ℝ) ^ (2 / 5 : ℝ) * (Y : ℝ) ^ (3 / 5 : ℝ) :=
              mul_le_mul hY25 h2_3n₀ (by positivity) (by positivity)
        _ = (Y : ℝ) := by rw [← Real.rpow_add hY_pos]; norm_num
    exact_mod_cast hmul
  have hinv_le : (X : ℝ) ^ (-(1 / 200 : ℝ)) ≤ 1 / (Real.log (X : ℝ)) ^ A := by
    rw [Real.rpow_neg (le_of_lt hX_pos), inv_eq_one_div]
    exact one_div_le_one_div_of_le (pow_pos hlogX_pos A) hlogA
  have hX_500 : (8 : ℝ) ≤ (X : ℝ) ^ (1 / 500 : ℝ) := by
    linarith [rpow_ge_of_log_ge hX_pos (α := 1 / 500) (M := 8) (by linarith)]
  have hX_20 : (1000 : ℝ) ≤ (X : ℝ) ^ (1 / 20 : ℝ) := by
    linarith [rpow_ge_of_log_ge hX_pos (α := 1 / 20) (M := 1000) (by linarith)]
  have hterm1 : 24 * ((2 ^ (3 * n₀) : ℕ) : ℝ) / (Y : ℝ) ≤ (1 / 3 : ℝ) * (X : ℝ) ^ (-(1 / 200 : ℝ)) := by
    have h1 : ((2 ^ (3 * n₀) : ℕ) : ℝ) / (Y : ℝ) ≤ (Y : ℝ) ^ (-(2 / 5 : ℝ)) := by
      rw [div_le_iff₀ hY_pos]
      have hrew : (Y : ℝ) ^ (-(2 / 5 : ℝ)) * (Y : ℝ) = (Y : ℝ) ^ (3 / 5 : ℝ) := by
        calc
          (Y : ℝ) ^ (-(2 / 5 : ℝ)) * (Y : ℝ)
              = (Y : ℝ) ^ (-(2 / 5 : ℝ)) * (Y : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = (Y : ℝ) ^ (-(2 / 5 : ℝ) + 1) := (Real.rpow_add hY_pos _ _).symm
          _ = (Y : ℝ) ^ (3 / 5 : ℝ) := by norm_num
      linarith
    have hY_ge_X14 : (X : ℝ) ^ (1 / 4 : ℝ) ≤ (Y : ℝ) := by
      have h12 : (2 : ℝ) ≤ (X : ℝ) ^ (1 / 12 : ℝ) := by
        linarith [rpow_ge_of_log_ge hX_pos (α := 1 / 12) (M := 2) (by linarith)]
      have hmul := mul_le_mul_of_nonneg_right h12 (Real.rpow_nonneg (le_of_lt hX_pos) (1 / 4 : ℝ))
      rw [← Real.rpow_add hX_pos] at hmul
      norm_num at hmul
      linarith
    have h2 : (Y : ℝ) ^ (-(2 / 5 : ℝ)) ≤ (X : ℝ) ^ (-(1 / 10 : ℝ)) := by
      have h := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hX_pos _) hY_ge_X14 (by norm_num : -(2 / 5 : ℝ) ≤ 0)
      rw [← Real.rpow_mul (le_of_lt hX_pos)] at h
      norm_num at h
      exact h
    have h3 : (X : ℝ) ^ (-(1 / 10 : ℝ)) ≤ (X : ℝ) ^ (-(1 / 20 : ℝ)) * (X : ℝ) ^ (-(1 / 200 : ℝ)) := by
      rw [← Real.rpow_add hX_pos]
      exact Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
    have h4 : (24 : ℝ) * (X : ℝ) ^ (-(1 / 20 : ℝ)) ≤ 1 / 3 := by
      rw [Real.rpow_neg (le_of_lt hX_pos), mul_inv_le_iff₀ (Real.rpow_pos_of_pos hX_pos _)]
      linarith
    calc
      24 * ((2 ^ (3 * n₀) : ℕ) : ℝ) / (Y : ℝ)
          = 24 * (((2 ^ (3 * n₀) : ℕ) : ℝ) / (Y : ℝ)) := by ring
      _ ≤ 24 * (X : ℝ) ^ (-(1 / 10 : ℝ)) := by nlinarith
      _ ≤ 24 * ((X : ℝ) ^ (-(1 / 20 : ℝ)) * (X : ℝ) ^ (-(1 / 200 : ℝ))) := by nlinarith
      _ = (24 * (X : ℝ) ^ (-(1 / 20 : ℝ))) * (X : ℝ) ^ (-(1 / 200 : ℝ)) := by ring
      _ ≤ (1 / 3 : ℝ) * (X : ℝ) ^ (-(1 / 200 : ℝ)) := by nlinarith [Real.rpow_pos_of_pos hX_pos (-(1 / 200 : ℝ))]
  have h89_le : (8 / 9 : ℝ) ^ n₀ ≤ (1 / 8 : ℝ) * (X : ℝ) ^ (-(1 / 200 : ℝ)) := by
    have h89_log : Real.log (8 / 9 : ℝ) ≤ -(1 / 9 : ℝ) := by
      have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 8 / 9 by norm_num)
      linarith
    have hlog_le : Real.log ((8 / 9 : ℝ) ^ n₀) ≤ Real.log ((X : ℝ) ^ (-(7 / 1000 : ℝ))) := by
      rw [Real.log_pow, Real.log_rpow hX_pos]
      have h1 : (n₀ : ℝ) * Real.log (8 / 9 : ℝ) ≤ (n₀ : ℝ) * (-(1 / 9 : ℝ)) :=
        mul_le_mul_of_nonneg_left h89_log (Nat.cast_nonneg n₀)
      linarith
    have hpow_le : (8 / 9 : ℝ) ^ n₀ ≤ (X : ℝ) ^ (-(7 / 1000 : ℝ)) :=
      (Real.log_le_log_iff (by positivity) (Real.rpow_pos_of_pos hX_pos _)).mp hlog_le
    have hsplit : (X : ℝ) ^ (-(7 / 1000 : ℝ)) =
        (X : ℝ) ^ (-(1 / 500 : ℝ)) * (X : ℝ) ^ (-(1 / 200 : ℝ)) := by
      rw [← Real.rpow_add hX_pos]; norm_num
    have hinv8 : (X : ℝ) ^ (-(1 / 500 : ℝ)) ≤ 1 / 8 := by
      rw [Real.rpow_neg (le_of_lt hX_pos), inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) hX_500
    rw [hsplit] at hpow_le
    nlinarith [Real.rpow_pos_of_pos hX_pos (-(1 / 200 : ℝ))]
  have hterm3 : (n₀ : ℝ) * (1 / 2 : ℝ) ^ (3 * n₀) ≤ (8 / 9 : ℝ) ^ n₀ := by
    have hnat : n₀ ≤ 2 ^ n₀ := le_of_lt Nat.lt_two_pow_self
    have hR : (n₀ : ℝ) ≤ (2 : ℝ) ^ n₀ := by exact_mod_cast hnat
    calc
      (n₀ : ℝ) * (1 / 2 : ℝ) ^ (3 * n₀)
          ≤ (2 : ℝ) ^ n₀ * (1 / 2 : ℝ) ^ (3 * n₀) :=
            mul_le_mul_of_nonneg_right hR (by positivity)
      _ = (1 / 4 : ℝ) ^ n₀ := by
            rw [show 3 * n₀ = n₀ + 2 * n₀ by omega, pow_add, ← mul_assoc, ← mul_pow]
            norm_num [pow_mul]
      _ ≤ (8 / 9 : ℝ) ^ n₀ := pow_le_pow_left₀ (by norm_num) (by norm_num) n₀
  refine ⟨hY16, hn₀_1, h8_le, hlogY_ge, ?_⟩
  have hX200_nn : 0 ≤ (X : ℝ) ^ (-(1 / 200 : ℝ)) := Real.rpow_nonneg (le_of_lt hX_pos) _
  linarith

/-- Per-element deterministic extraction: if `n ∈ Icc 2 X` satisfies the FLLN uniform
trajectory bound and `GoodTV`, yet violates the `Λ`-peak bound up to `n^ε`, then its odd part
`stripTwos n` lies in a dyadic block `Y ≥ ⌊X^(1/3)⌋₊` and violates the single-block Doob
threshold `Λ / cΛ` within `n₀(Y)` Syracuse steps. -/
private theorem cramer_good_element_in_doob {ε Λ : ℝ} {X n a₀ : ℕ} {isCollatz : Bool}
    (hε0 : 0 < ε) (hε1 : ε < 1)
    (hΛ : (if isCollatz then (8 : ℝ) else (2 : ℝ)) ≤ Λ)
    (hlogX_20000 : 20000 ≤ Real.log (X : ℝ))
    (hlogX_8eps : 8 / ε ≤ Real.log (X : ℝ))
    (h2a₀_le : ((2 ^ a₀ : ℕ) : ℝ) ≤ (X : ℝ) ^ (1 / 6 : ℝ))
    (hn2 : 2 ≤ n) (hnX : n ≤ X)
    (hsqrt : Real.sqrt (X : ℝ) ≤ (n : ℝ))
    (ha_lt : twoVal n < a₀)
    (hGF : ∀ m ≤ ⌊((1 - ε / 2) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ)⌋₊,
      |Real.log (syracuseIter m (stripTwos n) : ℝ) / Real.log (n : ℝ) -
        (1 - (Real.log (4 / 3 : ℝ) / Real.log (n : ℝ)) * (m : ℝ))| < min (1 / 112 : ℝ) (ε / 8))
    (hnot_peak : ¬ (if isCollatz then
        collatzReachesLe ((n : ℝ) ^ ε) n ∧
        ∀ k ≤ collatzFirstPassageTime ((n : ℝ) ^ ε) n, (collatzIter k n : ℝ) < Λ * (n : ℝ)
      else
        reachesLe ((n : ℝ) ^ ε) (stripTwos n) ∧
        ∀ j ≤ firstPassageTime ((n : ℝ) ^ ε) (stripTwos n),
          (syracuseIter j (stripTwos n) : ℝ) < Λ * (n : ℝ))) :
    ∃ a < a₀, ∃ j < Nat.log 2 X + 1,
      ⌊(X : ℝ) ^ (1 / 3 : ℝ)⌋₊ ≤ X / 2 ^ a / 2 ^ j ∧
      ∃ N ∈ dyadicOdd (X / 2 ^ a / 2 ^ j),
        (∃ m ≤ ⌊(Real.log ((X / 2 ^ a / 2 ^ j : ℕ) : ℝ) / Real.log 2) / 5⌋₊,
          Λ / (if isCollatz then (8 : ℝ) else (2 : ℝ)) ≤
            syrRatio m (syracuseVals ⌊(Real.log ((X / 2 ^ a / 2 ^ j : ℕ) : ℝ) / Real.log 2) / 5⌋₊ N)) ∧
        2 ^ a * N = n := by
  set cΛ : ℝ := if isCollatz then 8 else 2
  set δ₀ : ℝ := min (1 / 112 : ℝ) (ε / 8)
  set a := twoVal n
  set N := stripTwos n
  have hn1 : 1 ≤ n := by omega
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_odd : Odd N := Nat.odd_iff.mpr (stripTwos_mod_two hn1)
  have hN_pos : 1 ≤ N := by rcases hN_odd with ⟨q, hq⟩; omega
  have hn_eq : n = 2 ^ a * N := (twoVal_mul_stripTwos n).symm
  have hN_le_Xa : N ≤ X / 2 ^ a := by
    rw [Nat.le_div_iff_mul_le (by positivity)]
    linarith [mul_comm N (2 ^ a)]
  have hN_ge_X13 : (X : ℝ) ^ (1 / 3 : ℝ) ≤ (N : ℝ) := by
    have h2a_le : ((2 ^ a : ℕ) : ℝ) ≤ (X : ℝ) ^ (1 / 6 : ℝ) := by
      have h1 : 2 ^ a ≤ 2 ^ a₀ := Nat.pow_le_pow_right (by omega) (le_of_lt ha_lt)
      exact le_trans (Nat.cast_le.mpr h1) h2a₀_le
    have hnR : (n : ℝ) = ((2 ^ a : ℕ) : ℝ) * (N : ℝ) := by exact_mod_cast hn_eq
    have hsqrt_eq : Real.sqrt (X : ℝ) = (X : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow (X : ℝ)
    have hprod : (X : ℝ) ^ (1 / 6 : ℝ) * (X : ℝ) ^ (1 / 3 : ℝ) ≤
        (X : ℝ) ^ (1 / 6 : ℝ) * (N : ℝ) := by
      rw [← Real.rpow_add hX_pos]
      norm_num
      have h1 : ((2 ^ a : ℕ) : ℝ) * (N : ℝ) ≤ (X : ℝ) ^ (1 / 6 : ℝ) * (N : ℝ) :=
        mul_le_mul_of_nonneg_right h2a_le (Nat.cast_nonneg N)
      linarith
    exact le_of_mul_le_mul_left hprod (Real.rpow_pos_of_pos hX_pos (1 / 6 : ℝ))
  have hLmin_le_N : ⌊(X : ℝ) ^ (1 / 3 : ℝ)⌋₊ ≤ N := Nat.floor_le_of_le hN_ge_X13
  rcases exists_dyadic_block_mem hN_odd hN_pos hN_le_Xa with ⟨j, hj_lt, hN_dyad, hN_le_Y⟩
  set Y := X / 2 ^ a / 2 ^ j
  have hLmin_le_Y : ⌊(X : ℝ) ^ (1 / 3 : ℝ)⌋₊ ≤ Y := le_trans hLmin_le_N hN_le_Y
  have hX13_100 : (100 : ℝ) ≤ (X : ℝ) ^ (1 / 3 : ℝ) := by
    linarith [rpow_ge_of_log_ge hX_pos (α := 1 / 3) (M := 100) (by linarith)]
  have hY_ge_X13 : (X : ℝ) ^ (1 / 3 : ℝ) / 2 ≤ (Y : ℝ) := by
    have h1 : (X : ℝ) ^ (1 / 3 : ℝ) - 1 < (⌊(X : ℝ) ^ (1 / 3 : ℝ)⌋₊ : ℝ) := by
      have := Nat.lt_floor_add_one ((X : ℝ) ^ (1 / 3 : ℝ)); linarith
    have h2 : (⌊(X : ℝ) ^ (1 / 3 : ℝ)⌋₊ : ℝ) ≤ (Y : ℝ) := Nat.cast_le.mpr hLmin_le_Y
    linarith
  have hY8 : 8 ≤ Y := by
    have : (8 : ℝ) ≤ (Y : ℝ) := by linarith
    exact_mod_cast this
  have hlogY_ge : (1 / 4 : ℝ) * Real.log (X : ℝ) ≤ Real.log (Y : ℝ) := by
    have h1 := Real.log_le_log (by positivity) hY_ge_X13
    rw [Real.log_div (ne_of_gt (Real.rpow_pos_of_pos hX_pos _)) (by norm_num),
      Real.log_rpow hX_pos] at h1
    linarith [log_two_lt_070_cp]
  set n₀ := ⌊(Real.log (Y : ℝ) / Real.log 2) / 5⌋₊
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogn_ge_half : (1 / 2 : ℝ) * Real.log (X : ℝ) ≤ Real.log (n : ℝ) := by
    have h1 := Real.log_le_log (Real.sqrt_pos.mpr hX_pos) hsqrt
    rw [Real.log_sqrt (le_of_lt hX_pos)] at h1
    linarith
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith
  have hlogn_le_X : Real.log (n : ℝ) ≤ Real.log (X : ℝ) :=
    Real.log_le_log hn_pos (Nat.cast_le.mpr hnX)
  set T := ⌊((1 - ε / 2) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ)⌋₊
  have h43_gt : (1 / 4 : ℝ) < Real.log (4 / 3 : ℝ) := log_four_thirds_gt_quarter_cp
  have h43_le : Real.log (4 / 3 : ℝ) ≤ 1 / 3 := log_four_thirds_le_third_cp
  have h43_pos : 0 < Real.log (4 / 3 : ℝ) := by linarith
  have hST_le : (syracuseIter T N : ℝ) ≤ (n : ℝ) ^ ε := by
    have hdevT := (abs_lt.mp (hGF T le_rfl)).2
    have hT_gt : ((1 - ε / 2) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ) - 1 < (T : ℝ) := by
      have := Nat.lt_floor_add_one (((1 - ε / 2) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ))
      linarith
    have hmul_T : (1 - ε / 2) * Real.log (n : ℝ) - Real.log (4 / 3 : ℝ) <
        Real.log (4 / 3 : ℝ) * (T : ℝ) := by
      have h1 := mul_lt_mul_of_pos_left hT_gt h43_pos
      have hrew : Real.log (4 / 3 : ℝ) *
          (((1 - ε / 2) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ) - 1) =
          (1 - ε / 2) * Real.log (n : ℝ) - Real.log (4 / 3 : ℝ) := by
        field_simp [ne_of_gt h43_pos]
      linarith
    have hdiv_T : 1 - (Real.log (4 / 3 : ℝ) / Real.log (n : ℝ)) * (T : ℝ) <
        ε / 2 + Real.log (4 / 3 : ℝ) / Real.log (n : ℝ) := by
      have h1 : (1 - ε / 2) - Real.log (4 / 3 : ℝ) / Real.log (n : ℝ) <
          (Real.log (4 / 3 : ℝ) / Real.log (n : ℝ)) * (T : ℝ) := by
        rw [mul_comm, ← mul_div_assoc, lt_div_iff₀ hlogn_pos]
        have hrew : ((1 - ε / 2) - Real.log (4 / 3 : ℝ) / Real.log (n : ℝ)) * Real.log (n : ℝ) =
            (1 - ε / 2) * Real.log (n : ℝ) - Real.log (4 / 3 : ℝ) := by
          field_simp [ne_of_gt hlogn_pos]
        linarith
      linarith
    have h43_div_le : Real.log (4 / 3 : ℝ) / Real.log (n : ℝ) ≤ ε / 4 := by
      rw [div_le_iff₀ hlogn_pos]
      have hrew4 : 4 / ε = (1 / 2 : ℝ) * (8 / ε) := by ring
      have h1 : 4 / ε ≤ Real.log (n : ℝ) := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ ε / 4)
      have hrew : (ε / 4) * (4 / ε) = 1 := by field_simp [ne_of_gt hε0]
      linarith
    have hδ₀_eps : δ₀ ≤ ε / 8 := min_le_right _ _
    have hlog_ST_lt : Real.log (syracuseIter T N : ℝ) < Real.log ((n : ℝ) ^ ε) := by
      rw [Real.log_rpow hn_pos]
      have hlt : Real.log (syracuseIter T N : ℝ) / Real.log (n : ℝ) < ε := by linarith
      exact (div_lt_iff₀ hlogn_pos).mp hlt
    have hST_pos : (0 : ℝ) < (syracuseIter T N : ℝ) := by
      rcases syracuseIter_odd_of_odd hN_odd T with ⟨q, hq⟩
      exact Nat.cast_pos.mpr (by omega)
    exact le_of_lt ((Real.log_lt_log_iff hST_pos (Real.rpow_pos_of_pos hn_pos ε)).mp hlog_ST_lt)
  have hr_eps : reachesLe ((n : ℝ) ^ ε) N := ⟨T, hST_le⟩
  have hcr_eps : collatzReachesLe ((n : ℝ) ^ ε) n :=
    (collatzReachesLe_iff_reachesLe_stripTwos hn1).mpr hr_eps
  set mstar := firstPassageTime ((n : ℝ) ^ ε) N
  have hmstar_le_T : mstar ≤ T := by
    unfold mstar firstPassageTime
    rw [dite_eq_left hr_eps]
    exact Nat.find_min' hr_eps hST_le
  have hreg2 : ∀ m, n₀ < m → m ≤ mstar → 4 * (syracuseIter m N : ℝ) < (n : ℝ) := by
    intro m hm_gt hm_le
    have hm_le_T : m ≤ T := le_trans hm_le hmstar_le_T
    have hdevm := (abs_lt.mp (hGF m hm_le_T)).2
    have hm_ge_log : (1 / 14 : ℝ) * Real.log (n : ℝ) < (m : ℝ) := by
      have hfl : (Real.log (Y : ℝ) / Real.log 2) / 5 < ((n₀ : ℝ) + 1) :=
        Nat.lt_floor_add_one _
      have hm_ge : (n₀ : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (by omega : n₀ + 1 ≤ m)
      have hdiv : (10 / 7 : ℝ) * Real.log (Y : ℝ) < Real.log (Y : ℝ) / Real.log 2 := by
        rw [lt_div_iff₀ (Real.log_pos (by norm_num))]
        nlinarith [log_two_lt_070_cp]
      linarith
    have hdrift : (1 / 56 : ℝ) < (Real.log (4 / 3 : ℝ) / Real.log (n : ℝ)) * (m : ℝ) := by
      rw [mul_comm, ← mul_div_assoc, lt_div_iff₀ hlogn_pos]
      nlinarith
    have hδ₀_112 : δ₀ ≤ 1 / 112 := min_le_left _ _
    have hSm_lt : (syracuseIter m N : ℝ) < (n : ℝ) ^ (111 / 112 : ℝ) := by
      have hlog_lt : Real.log (syracuseIter m N : ℝ) < Real.log ((n : ℝ) ^ (111 / 112 : ℝ)) := by
        rw [Real.log_rpow hn_pos]
        have h1 : Real.log (syracuseIter m N : ℝ) / Real.log (n : ℝ) < 111 / 112 := by linarith
        exact (div_lt_iff₀ hlogn_pos).mp h1
      have hSm_pos : (0 : ℝ) < (syracuseIter m N : ℝ) := by
        rcases syracuseIter_odd_of_odd hN_odd m with ⟨q, hq⟩
        exact Nat.cast_pos.mpr (by omega)
      exact (Real.log_lt_log_iff hSm_pos (Real.rpow_pos_of_pos hn_pos _)).mp hlog_lt
    have h4_le_n112 : (4 : ℝ) ≤ (n : ℝ) ^ (1 / 112 : ℝ) := by
      have h1 := rpow_ge_of_log_ge hn_pos (α := 1 / 112) (M := 4) (by linarith)
      linarith
    have hmul := mul_lt_mul_of_pos_left hSm_lt (by norm_num : (0 : ℝ) < 4)
    have hprod : 4 * (n : ℝ) ^ (111 / 112 : ℝ) ≤ (n : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_right h4_le_n112 (Real.rpow_nonneg (le_of_lt hn_pos) (111 / 112 : ℝ))
      rw [← Real.rpow_add hn_pos] at h1
      norm_num at h1
      exact h1
    linarith
  have hN_le_nR : (N : ℝ) ≤ (n : ℝ) := by
    have : N ≤ n := by
      rw [hn_eq]; exact Nat.le_mul_of_pos_left N Nat.one_le_two_pow
    exact_mod_cast this
  have hN_posR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hex_doob : ∃ m ≤ n₀, Λ / cΛ ≤ syrRatio m (syracuseVals n₀ N) := by
    cases isCollatz
    · simp only [Bool.false_eq_true, ↓reduceIte] at hnot_peak
      have hΛ2 : 2 ≤ Λ := by simpa [cΛ] using hΛ
      have hnot_all : ¬ ∀ j ≤ mstar, (syracuseIter j N : ℝ) < Λ * (n : ℝ) :=
        fun hall => hnot_peak ⟨hr_eps, hall⟩
      push Not at hnot_all
      rcases hnot_all with ⟨m, hm_le, hge⟩
      have hm_le_n₀ : m ≤ n₀ := by
        by_contra hgt
        have hlt := hreg2 m (by omega) hm_le
        have h1 : (n : ℝ) ≤ Λ * (n : ℝ) := by nlinarith only [hΛ2, hn_pos]
        have hnn : (0 : ℝ) ≤ (syracuseIter m N : ℝ) := Nat.cast_nonneg _
        linarith only [hlt, hge, h1, hnn]
      have haff := (syracuseIter_lt_ratio_add_one_mul hY8 hN_dyad hm_le_n₀).2
      have htake : syrRatio m (syracuseVals m N) = syrRatio m (syracuseVals n₀ N) := by
        unfold syrRatio
        rw [syracuseVals_take hm_le_n₀ N, List.take_of_length_le (by rw [syracuseVals_length])]
      rw [htake] at haff
      have h1 : Λ * (N : ℝ) < (syrRatio m (syracuseVals n₀ N) + 1) * (N : ℝ) := by
        have h2 : Λ * (N : ℝ) ≤ (syracuseIter m N : ℝ) := by nlinarith only [hge, hN_le_nR, hΛ2]
        linarith only [h2, haff]
      have h2 : Λ < syrRatio m (syracuseVals n₀ N) + 1 :=
        lt_of_mul_lt_mul_right h1 (le_of_lt hN_posR)
      refine ⟨m, hm_le_n₀, ?_⟩
      change Λ / 2 ≤ syrRatio m (syracuseVals n₀ N)
      linarith only [h2, hΛ2]
    · simp only [↓reduceIte] at hnot_peak
      have hΛ8 : 8 ≤ Λ := by simpa [cΛ] using hΛ
      have hnot_all : ¬ ∀ k ≤ collatzFirstPassageTime ((n : ℝ) ^ ε) n,
          (collatzIter k n : ℝ) < Λ * (n : ℝ) :=
        fun hall => hnot_peak ⟨hcr_eps, hall⟩
      push Not at hnot_all
      rcases hnot_all with ⟨k, hk, hge⟩
      rcases collatz_peak_le_four_mul_syracuse_peak hn1 hr_eps hk with hle_n | ⟨m, hm_lt, hle4⟩
      · have hle_nR : (collatzIter k n : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hle_n
        nlinarith only [hge, hle_nR, hΛ8, hn_pos]
      · have h4Sm_ge : Λ * (n : ℝ) ≤ 4 * (syracuseIter m N : ℝ) := by
          have hle4R : (collatzIter k n : ℝ) ≤ 4 * (syracuseIter m N : ℝ) := by exact_mod_cast hle4
          linarith only [hge, hle4R]
        have hm_le_n₀ : m ≤ n₀ := by
          by_contra hgt
          have hlt := hreg2 m (by omega) (le_of_lt hm_lt)
          nlinarith only [h4Sm_ge, hlt, hΛ8, hn_pos]
        have haff := (syracuseIter_lt_ratio_add_one_mul hY8 hN_dyad hm_le_n₀).2
        have htake : syrRatio m (syracuseVals m N) = syrRatio m (syracuseVals n₀ N) := by
          unfold syrRatio
          rw [syracuseVals_take hm_le_n₀ N, List.take_of_length_le (by rw [syracuseVals_length])]
        rw [htake] at haff
        have h1 : (Λ / 4) * (N : ℝ) < (syrRatio m (syracuseVals n₀ N) + 1) * (N : ℝ) := by
          have h2 : (Λ / 4) * (N : ℝ) ≤ (syracuseIter m N : ℝ) := by nlinarith only [h4Sm_ge, hN_le_nR, hΛ8]
          linarith only [h2, haff]
        have h2 : Λ / 4 < syrRatio m (syracuseVals n₀ N) + 1 :=
          lt_of_mul_lt_mul_right h1 (le_of_lt hN_posR)
        refine ⟨m, hm_le_n₀, ?_⟩
        change Λ / 8 ≤ syrRatio m (syracuseVals n₀ N)
        linarith only [h2, hΛ8]
  exact ⟨a, ha_lt, j, hj_lt, hLmin_le_Y, N, hN_dyad, hex_doob, hn_eq.symm⟩

/-- Shared single-block Doob + FLLN master bound producing both the Collatz (`8 / Λ`) and
Syracuse (`2 / Λ`) uniform-in-`Λ` peak laws up to `n^ε`. -/
private theorem tao_cramer_peak_rpow_core {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (A : ℕ)
    (isCollatz : Bool) :
    ∃ C : ℝ, 0 < C ∧ ∀ Λ : ℝ, 0 < Λ → ∀ X : ℕ, 2 ≤ X →
      (((Finset.Icc 1 X).filter (fun n : ℕ => ¬ (
        if isCollatz then
          collatzReachesLe ((n : ℝ) ^ ε) n ∧
          ∀ k ≤ collatzFirstPassageTime ((n : ℝ) ^ ε) n,
            (collatzIter k n : ℝ) < Λ * (n : ℝ)
        else
          reachesLe ((n : ℝ) ^ ε) (stripTwos n) ∧
          ∀ j ≤ firstPassageTime ((n : ℝ) ^ ε) (stripTwos n),
            (syracuseIter j (stripTwos n) : ℝ) < Λ * (n : ℝ)))).card : ℝ) / (X : ℝ) ≤
        (if isCollatz then (8 : ℝ) else (2 : ℝ)) / Λ + C / (Real.log (X : ℝ)) ^ A := by
  set cΛ : ℝ := if isCollatz then 8 else 2
  set δ₀ : ℝ := min (1 / 112 : ℝ) (ε / 8)
  have hδ₀_pos : 0 < δ₀ := lt_min (by norm_num) (by linarith)
  have hε2_0 : 0 < ε / 2 := by linarith
  have hε2_1 : ε / 2 < 1 := by linarith
  rcases tao_flln_uniform_trajectory_superpoly hε2_0 hε2_1 hδ₀_pos A with ⟨C_flln, hC_flln, hFLLN⟩
  rcases syracuse_partial_sum_flln_all_superpoly (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1) A with ⟨C_tv, hC_tv, hTV⟩
  rcases eventually_poly_log_le_rpow (A + 1) (1 / 12 : ℝ) (by norm_num) with ⟨X_p1, _, hXp1⟩
  rcases eventually_poly_log_le_rpow A (1 / 200 : ℝ) (by norm_num) with ⟨X_p2, _, hXp2⟩
  set X_eps : ℕ := Nat.ceil (Real.exp (max (8 / ε) 20000)) + 1
  set X₁ : ℕ := max (max X_p1 X_p2) (max 16 X_eps)
  have hX₁_ge2 : 2 ≤ X₁ := le_trans (by omega : 2 ≤ 16) (le_trans (le_max_left _ _) (le_max_right _ _))
  have hlogX₁_pos : 0 < Real.log (X₁ : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X₁))
  set C : ℝ := max ((Real.log (X₁ : ℝ)) ^ A + 1) (C_flln + C_tv + 1)
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C, hC_pos, ?_⟩
  intro Λ hΛ X hX2
  set BadSet : Finset ℕ := (Finset.Icc 1 X).filter (fun n : ℕ => ¬ (
    if isCollatz then
      collatzReachesLe ((n : ℝ) ^ ε) n ∧
      ∀ k ≤ collatzFirstPassageTime ((n : ℝ) ^ ε) n, (collatzIter k n : ℝ) < Λ * (n : ℝ)
    else
      reachesLe ((n : ℝ) ^ ε) (stripTwos n) ∧
      ∀ j ≤ firstPassageTime ((n : ℝ) ^ ε) (stripTwos n),
        (syracuseIter j (stripTwos n) : ℝ) < Λ * (n : ℝ)))
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hBad_le_one : (BadSet.card : ℝ) / (X : ℝ) ≤ 1 := by
    rw [div_le_one hX_pos]
    have hle : BadSet.card ≤ (Finset.Icc 1 X).card := Finset.card_filter_le _ _
    rw [Nat.card_Icc] at hle
    exact_mod_cast (by omega : BadSet.card ≤ X)
  by_cases hX_lt : X < X₁
  · have hlog_le : (Real.log (X : ℝ)) ^ A ≤ (Real.log (X₁ : ℝ)) ^ A :=
      pow_le_pow_left₀ (le_of_lt hlogX_pos)
        (Real.log_le_log hX_pos (Nat.cast_le.mpr (le_of_lt hX_lt))) A
    have h1_le : 1 ≤ C / (Real.log (X : ℝ)) ^ A := by
      rw [le_div_iff₀ (pow_pos hlogX_pos A)]
      have hC1 : (Real.log (X₁ : ℝ)) ^ A + 1 ≤ C := le_max_left _ _
      linarith
    have hcΛ_nn : 0 ≤ cΛ / Λ := by
      have : 0 ≤ cΛ := by dsimp only [cΛ]; split_ifs <;> norm_num
      exact div_nonneg this (le_of_lt hΛ)
    linarith
  by_cases hΛ_lt : Λ < cΛ
  · have h1_le : 1 ≤ cΛ / Λ := (one_le_div hΛ).mpr (le_of_lt hΛ_lt)
    have hC_nn : 0 ≤ C / (Real.log (X : ℝ)) ^ A :=
      div_nonneg (le_of_lt hC_pos) (pow_nonneg (le_of_lt hlogX_pos) A)
    linarith
  push Not at hX_lt hΛ_lt
  have hX_p1 : X_p1 ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX_lt
  have hX_p2 : X_p2 ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX_lt
  have hX_eps : X_eps ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hX_lt
  have hlogX_ge_max : max (8 / ε) 20000 ≤ Real.log (X : ℝ) := by
    have h1 : Real.exp (max (8 / ε) 20000) ≤ (X : ℝ) := by
      have h2 : Nat.ceil (Real.exp (max (8 / ε) 20000)) ≤ X := by omega
      exact le_trans (Nat.le_ceil _) (Nat.cast_le.mpr h2)
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at h2
  have hlogX_20000 : 20000 ≤ Real.log (X : ℝ) := le_trans (le_max_right _ _) hlogX_ge_max
  have hlogX_8eps : 8 / ε ≤ Real.log (X : ℝ) := le_trans (le_max_left _ _) hlogX_ge_max
  set a₀ : ℕ := ⌊((A + 1 : ℕ) : ℝ) * (Real.log (Real.log (X : ℝ)) / Real.log 2) + 1⌋₊ + 1
  have h2a₀_le : ((2 ^ a₀ : ℕ) : ℝ) ≤ (X : ℝ) ^ (1 / 6 : ℝ) := by
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlogX_1 : 1 ≤ Real.log (X : ℝ) := by linarith
    have hloglog_nn : 0 ≤ Real.log (Real.log (X : ℝ)) := Real.log_nonneg hlogX_1
    have ha₀R : (a₀ : ℝ) ≤ ((A + 1 : ℕ) : ℝ) * (Real.log (Real.log (X : ℝ)) / Real.log 2) + 2 := by
      have hfl : (⌊((A + 1 : ℕ) : ℝ) * (Real.log (Real.log (X : ℝ)) / Real.log 2) + 1⌋₊ : ℝ) ≤
          ((A + 1 : ℕ) : ℝ) * (Real.log (Real.log (X : ℝ)) / Real.log 2) + 1 :=
        Nat.floor_le (by positivity)
      dsimp only [a₀]; rw [Nat.cast_add, Nat.cast_one]; linarith
    have hpow_le : (2 : ℝ) ^ a₀ ≤ 4 * (Real.log (X : ℝ)) ^ (A + 1) := by
      have hlog_lhs : Real.log ((2 : ℝ) ^ a₀) ≤ Real.log (4 * (Real.log (X : ℝ)) ^ (A + 1)) := by
        rw [Real.log_pow, Real.log_mul (by norm_num) (ne_of_gt (pow_pos hlogX_pos (A + 1))),
          Real.log_pow, show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
        have hmul := mul_le_mul_of_nonneg_right ha₀R (le_of_lt hlog2_pos)
        have hrew : (((A + 1 : ℕ) : ℝ) * (Real.log (Real.log (X : ℝ)) / Real.log 2) + 2) * Real.log 2 =
            ((A + 1 : ℕ) : ℝ) * Real.log (Real.log (X : ℝ)) + 2 * Real.log 2 := by
          field_simp [ne_of_gt hlog2_pos]
        rw [hrew] at hmul
        norm_num at hmul ⊢
        linarith
      exact (Real.log_le_log_iff (by positivity) (by positivity)).mp hlog_lhs
    have h4_le : (4 : ℝ) ≤ (X : ℝ) ^ (1 / 12 : ℝ) := by
      linarith [rpow_ge_of_log_ge hX_pos (α := 1 / 12) (M := 4) (by linarith)]
    have hlog_rpow := hXp1 X hX_p1
    calc
      ((2 ^ a₀ : ℕ) : ℝ) = (2 : ℝ) ^ a₀ := by push_cast; rfl
      _ ≤ 4 * (Real.log (X : ℝ)) ^ (A + 1) := hpow_le
      _ ≤ (X : ℝ) ^ (1 / 12 : ℝ) * (X : ℝ) ^ (1 / 12 : ℝ) :=
            mul_le_mul h4_le hlog_rpow (pow_nonneg (le_of_lt hlogX_pos) _) (by positivity)
      _ = (X : ℝ) ^ (1 / 6 : ℝ) := by
            rw [← Real.rpow_add hX_pos]; norm_num
  let GoodFLLN : ℕ → Prop := fun n =>
    (∀ m ≤ ⌊((1 - ε / 2) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ)⌋₊,
      |Real.log (syracuseIter m (stripTwos n) : ℝ) / Real.log (n : ℝ) -
        (1 - (Real.log (4 / 3 : ℝ) / Real.log (n : ℝ)) * (m : ℝ))| < δ₀) ∧
    (∀ m ≤ ⌊((1 - ε / 2) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ)⌋₊,
      (syracuseIter m (stripTwos n) : ℝ) ≤ (n : ℝ) ^ (1 + δ₀))
  let GoodTV : ℕ → Prop := fun n =>
    Real.sqrt (X : ℝ) ≤ (n : ℝ) ∧
    (twoVal n : ℝ) ≤ ((A + 1 : ℕ) : ℝ) * (Real.log (Real.log (X : ℝ)) / Real.log 2) + 1
  set Lmin : ℕ := ⌊(X : ℝ) ^ (1 / 3 : ℝ)⌋₊
  set BadFLLN : Finset ℕ := (Finset.Icc 2 X).filter (fun n => ¬ GoodFLLN n)
  set BadTV : Finset ℕ := (Finset.Icc 2 X).filter (fun n => ¬ GoodTV n)
  let BadBlk : ℕ → ℕ → Finset ℕ := fun a j =>
    let Y := X / 2 ^ a / 2 ^ j
    let n₀ := ⌊(Real.log (Y : ℝ) / Real.log 2) / 5⌋₊
    ((dyadicOdd Y).filter (fun N =>
      ∃ m ≤ n₀, Λ / cΛ ≤ syrRatio m (syracuseVals n₀ N))).image (fun N => 2 ^ a * N)
  set BadDoob : Finset ℕ :=
    (Finset.range a₀).biUnion (fun a =>
      ((Finset.range (Nat.log 2 X + 1)).filter (fun j => Lmin ≤ X / 2 ^ a / 2 ^ j)).biUnion
        (fun j => BadBlk a j))
  have hsub_bad : BadSet ⊆ BadFLLN ∪ (BadTV ∪ BadDoob) := by
    intro n hn
    simp only [BadSet, Finset.mem_filter, Finset.mem_Icc] at hn
    rcases hn with ⟨⟨hn1, hnX⟩, hnot_peak⟩
    have hn2 : 2 ≤ n := by
      by_contra hlt
      have hn_eq1 : n = 1 := by omega
      subst hn_eq1
      apply hnot_peak
      have hΛ1 : 1 < Λ := by
        have : (2 : ℝ) ≤ cΛ := by dsimp only [cΛ]; split_ifs <;> norm_num
        linarith
      simp only [Nat.cast_one, Real.one_rpow]
      split_ifs
      · have hcr1 : collatzReachesLe (1 : ℝ) 1 := ⟨0, by simp [collatzIter_zero]⟩
        have hfp0 : collatzFirstPassageTime (1 : ℝ) 1 = 0 := by
          unfold collatzFirstPassageTime
          rw [dite_eq_left hcr1]
          exact Nat.eq_zero_of_le_zero (Nat.find_min' hcr1 (by simp [collatzIter_zero]))
        refine ⟨hcr1, fun k hk => ?_⟩
        rw [hfp0] at hk
        have hk0 : k = 0 := by omega
        subst hk0; rw [collatzIter_zero]; norm_num; linarith
      · have hst1 : stripTwos 1 = 1 := by unfold stripTwos; decide
        have hr1 : reachesLe (1 : ℝ) (stripTwos 1) := ⟨0, by rw [syracuseIter_zero, hst1]; norm_num⟩
        have hfp0 : firstPassageTime (1 : ℝ) (stripTwos 1) = 0 := by
          unfold firstPassageTime
          rw [dite_eq_left hr1]
          exact Nat.eq_zero_of_le_zero (Nat.find_min' hr1 (by rw [syracuseIter_zero, hst1]; norm_num))
        refine ⟨hr1, fun j hj => ?_⟩
        rw [hfp0] at hj
        have hj0 : j = 0 := by omega
        subst hj0; rw [syracuseIter_zero, hst1]; norm_num; linarith
    simp only [Finset.mem_union]
    by_cases hGF : GoodFLLN n
    · by_cases hGTV : GoodTV n
      · right; right
        have ha_lt : twoVal n < a₀ := by
          dsimp only [a₀]
          have hfl : twoVal n ≤ ⌊((A + 1 : ℕ) : ℝ) * (Real.log (Real.log (X : ℝ)) / Real.log 2) + 1⌋₊ :=
            Nat.le_floor hGTV.2
          omega
        rcases cramer_good_element_in_doob hε0 hε1 hΛ_lt hlogX_20000 hlogX_8eps h2a₀_le
            hn2 hnX hGTV.1 ha_lt hGF.1 hnot_peak with
          ⟨a, ha, j, hj, hYL, N, hN_dyad, hdoob, hmul⟩
        simp only [BadDoob, BadBlk, Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter,
          Finset.mem_image]
        exact ⟨a, ha, j, ⟨hj, hYL⟩, N, ⟨hN_dyad, hdoob⟩, hmul⟩
      · right; left
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn2, hnX⟩, hGTV⟩
    · left
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn2, hnX⟩, hGF⟩
  have hcard_FLLN : (BadFLLN.card : ℝ) ≤ C_flln * (X : ℝ) / (Real.log (X : ℝ)) ^ A :=
    hFLLN X hX2
  have hcard_TV : (BadTV.card : ℝ) ≤ C_tv * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
    have hsub_tv : BadTV ⊆ (Finset.Icc 2 X).filter (fun n : ℕ => ¬ (
        Real.sqrt (X : ℝ) ≤ (n : ℝ) ∧
        (twoVal n : ℝ) ≤ ((A + 1 : ℕ) : ℝ) * (Real.log (Real.log (X : ℝ)) / Real.log 2) + 1 ∧
        ∀ m ≤ ⌊((1 - 1 / 2) / Real.log (4 / 3 : ℝ)) * Real.log (n : ℝ)⌋₊,
          |((syracuseVals m (stripTwos n)).sum : ℝ) - 2 * (m : ℝ)| ≤ 1 * Real.log (n : ℝ))) := by
      intro n hn
      rw [Finset.mem_filter] at hn ⊢
      exact ⟨hn.1, fun h => hn.2 ⟨h.1, h.2.1⟩⟩
    exact le_trans (Nat.cast_le.mpr (Finset.card_le_card hsub_tv)) (hTV X hX2)
  have hcard_Doob :
      (BadDoob.card : ℝ) ≤ (cΛ / Λ + 1 / (Real.log (X : ℝ)) ^ A) * (X : ℝ) := by
    have h1 : BadDoob.card ≤ ∑ a ∈ Finset.range a₀,
        ∑ j ∈ (Finset.range (Nat.log 2 X + 1)).filter (fun j => Lmin ≤ X / 2 ^ a / 2 ^ j),
          (BadBlk a j).card := by
      calc
        BadDoob.card
            ≤ ∑ a ∈ Finset.range a₀,
                (((Finset.range (Nat.log 2 X + 1)).filter (fun j => Lmin ≤ X / 2 ^ a / 2 ^ j)).biUnion
                  (fun j => BadBlk a j)).card := Finset.card_biUnion_le
        _ ≤ ∑ a ∈ Finset.range a₀,
              ∑ j ∈ (Finset.range (Nat.log 2 X + 1)).filter (fun j => Lmin ≤ X / 2 ^ a / 2 ^ j),
                (BadBlk a j).card := Finset.sum_le_sum (fun _ _ => Finset.card_biUnion_le)
    have h1R : (BadDoob.card : ℝ) ≤ ∑ a ∈ Finset.range a₀,
        ∑ j ∈ (Finset.range (Nat.log 2 X + 1)).filter (fun j => Lmin ≤ X / 2 ^ a / 2 ^ j),
          ((BadBlk a j).card : ℝ) := by
      have := Nat.cast_le (α := ℝ).mpr h1
      simpa [Nat.cast_sum] using this
    have hper_blk : ∀ a ∈ Finset.range a₀,
        ∀ j ∈ (Finset.range (Nat.log 2 X + 1)).filter (fun j => Lmin ≤ X / 2 ^ a / 2 ^ j),
          ((BadBlk a j).card : ℝ) ≤
            (cΛ / Λ + 1 / (Real.log (X : ℝ)) ^ A) * ((dyadicOdd (X / 2 ^ a / 2 ^ j)).card : ℝ) := by
      intro a _ j hj
      have hLmin_Y : Lmin ≤ X / 2 ^ a / 2 ^ j := (Finset.mem_filter.mp hj).2
      set Y := X / 2 ^ a / 2 ^ j
      set n₀ := ⌊(Real.log (Y : ℝ) / Real.log 2) / 5⌋₊
      rcases cramer_dyadic_err_bound hlogX_20000 (hXp2 X hX_p2) hLmin_Y with
        ⟨hY16, hn₀_1, h8_le, _, herr_le⟩
      have himg : (BadBlk a j).card ≤
          ((dyadicOdd Y).filter (fun N =>
            ∃ m ≤ n₀, Λ / cΛ ≤ syrRatio m (syracuseVals n₀ N))).card :=
        Finset.card_image_le
      have hCY_pos : (0 : ℝ) < ((dyadicOdd Y).card : ℝ) := by
        have h := (abs_le.mp (dyadicOdd_card_abs_sub_le Y (by omega))).1
        have hY16R : (16 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY16
        linarith
      have htv := dyadicOdd_syracuseVals_tv hY16 hn₀_1 le_rfl le_rfl h8_le
        (fun as => ∃ m ≤ n₀, Λ / cΛ ≤ syrRatio m as)
      have hcΛ_pos : 0 < cΛ := by dsimp only [cΛ]; split_ifs <;> norm_num
      have hdoob := geomTrunc_doob_supermartingale_max_le n₀ (3 * n₀)
        (u := Λ / cΛ) (div_pos hΛ hcΛ_pos)
      have h1div : 1 / (Λ / cΛ) = cΛ / Λ := by field_simp [ne_of_gt hΛ, ne_of_gt hcΛ_pos]
      rw [h1div] at hdoob
      have hratio_le :
          (((dyadicOdd Y).filter (fun N =>
              ∃ m ≤ n₀, Λ / cΛ ≤ syrRatio m (syracuseVals n₀ N))).card : ℝ) /
              ((dyadicOdd Y).card : ℝ) ≤
            cΛ / Λ + 1 / (Real.log (X : ℝ)) ^ A := by
        have htv_add := sub_le_iff_le_add'.mp (abs_le.mp htv).2
        have hdoob' : geomTruncProb ⌊(Real.log (Y : ℝ) / Real.log 2) / 5⌋₊
            (3 * ⌊(Real.log (Y : ℝ) / Real.log 2) / 5⌋₊)
            (fun as => ∃ m ≤ n₀, Λ / cΛ ≤ syrRatio m as) ≤ cΛ / Λ := hdoob
        refine le_trans (le_of_eq ?_) (le_trans htv_add (by linarith only [hdoob', herr_le]))
        congr 2
        exact congrArg Finset.card (by ext N; simp only [Finset.mem_filter, n₀])
      have hmul := (div_le_iff₀ hCY_pos).mp hratio_le
      have himgR : ((BadBlk a j).card : ℝ) ≤
          (((dyadicOdd Y).filter (fun N =>
            ∃ m ≤ n₀, Λ / cΛ ≤ syrRatio m (syracuseVals n₀ N))).card : ℝ) :=
        Nat.cast_le.mpr himg
      linarith only [hmul, himgR]
    have hsum_blk :
        ∑ a ∈ Finset.range a₀,
          ∑ j ∈ (Finset.range (Nat.log 2 X + 1)).filter (fun j => Lmin ≤ X / 2 ^ a / 2 ^ j),
            ((BadBlk a j).card : ℝ) ≤
          (cΛ / Λ + 1 / (Real.log (X : ℝ)) ^ A) *
            ∑ a ∈ Finset.range a₀,
              ∑ j ∈ (Finset.range (Nat.log 2 X + 1)).filter (fun j => Lmin ≤ X / 2 ^ a / 2 ^ j),
                ((dyadicOdd (X / 2 ^ a / 2 ^ j)).card : ℝ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro a ha
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (hper_blk a ha)
    have hcard_sum :
        ∑ a ∈ Finset.range a₀,
          ∑ j ∈ (Finset.range (Nat.log 2 X + 1)).filter (fun j => Lmin ≤ X / 2 ^ a / 2 ^ j),
            ((dyadicOdd (X / 2 ^ a / 2 ^ j)).card : ℝ) ≤ (X : ℝ) := by
      have hnat :
          ∑ a ∈ Finset.range a₀,
            ∑ j ∈ (Finset.range (Nat.log 2 X + 1)).filter (fun j => Lmin ≤ X / 2 ^ a / 2 ^ j),
              (dyadicOdd (X / 2 ^ a / 2 ^ j)).card ≤ X := by
        refine le_trans (le_of_eq ?_) (dyadic_block_card_sum_le X a₀ (fun _ Y => Lmin ≤ Y))
        apply Finset.sum_congr rfl
        intro a _
        exact Finset.sum_congr (by ext j; simp only [Finset.mem_filter]) (fun _ _ => rfl)
      have hR : ((∑ a ∈ Finset.range a₀,
          ∑ j ∈ (Finset.range (Nat.log 2 X + 1)).filter (fun j => Lmin ≤ X / 2 ^ a / 2 ^ j),
            (dyadicOdd (X / 2 ^ a / 2 ^ j)).card : ℕ) : ℝ) ≤ (X : ℝ) :=
        Nat.cast_le.mpr hnat
      simpa only [Nat.cast_sum] using hR
    have hcoeff_nn : 0 ≤ cΛ / Λ + 1 / (Real.log (X : ℝ)) ^ A := by
      have hcΛ_pos : 0 < cΛ := by dsimp only [cΛ]; split_ifs <;> norm_num
      positivity
    calc
      (BadDoob.card : ℝ)
          ≤ (cΛ / Λ + 1 / (Real.log (X : ℝ)) ^ A) *
              ∑ a ∈ Finset.range a₀,
                ∑ j ∈ (Finset.range (Nat.log 2 X + 1)).filter (fun j => Lmin ≤ X / 2 ^ a / 2 ^ j),
                  ((dyadicOdd (X / 2 ^ a / 2 ^ j)).card : ℝ) := le_trans h1R hsum_blk
      _ ≤ (cΛ / Λ + 1 / (Real.log (X : ℝ)) ^ A) * (X : ℝ) :=
            mul_le_mul_of_nonneg_left hcard_sum hcoeff_nn
  have hbad_card :
      (BadSet.card : ℝ) ≤ (BadFLLN.card : ℝ) + (BadTV.card : ℝ) + (BadDoob.card : ℝ) := by
    have h1 : BadSet.card ≤ BadFLLN.card + (BadTV.card + BadDoob.card) :=
      calc
        BadSet.card ≤ (BadFLLN ∪ (BadTV ∪ BadDoob)).card := Finset.card_le_card hsub_bad
        _ ≤ BadFLLN.card + (BadTV ∪ BadDoob).card := Finset.card_union_le _ _
        _ ≤ BadFLLN.card + (BadTV.card + BadDoob.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
    have h1R : (BadSet.card : ℝ) ≤ (BadFLLN.card : ℝ) + ((BadTV.card : ℝ) + (BadDoob.card : ℝ)) := by
      exact_mod_cast h1
    linarith
  have hC_ge2 : C_flln + C_tv + 1 ≤ C := le_max_right _ _
  have htot :
      (BadSet.card : ℝ) ≤ (cΛ / Λ + C / (Real.log (X : ℝ)) ^ A) * (X : ℝ) := by
    have hrew1 :
        C_flln * (X : ℝ) / (Real.log (X : ℝ)) ^ A + C_tv * (X : ℝ) / (Real.log (X : ℝ)) ^ A +
          (cΛ / Λ + 1 / (Real.log (X : ℝ)) ^ A) * (X : ℝ) =
        (cΛ / Λ + (C_flln + C_tv + 1) / (Real.log (X : ℝ)) ^ A) * (X : ℝ) := by ring
    have hCdiv : (C_flln + C_tv + 1) / (Real.log (X : ℝ)) ^ A ≤ C / (Real.log (X : ℝ)) ^ A :=
      div_le_div_of_nonneg_right hC_ge2 (pow_nonneg (le_of_lt hlogX_pos) A)
    have hmul := mul_le_mul_of_nonneg_right (by linarith : cΛ / Λ + (C_flln + C_tv + 1) / (Real.log (X : ℝ)) ^ A ≤
      cΛ / Λ + C / (Real.log (X : ℝ)) ^ A) (le_of_lt hX_pos)
    linarith
  exact (div_le_iff₀ hX_pos).mpr htot

/-- **Theorem 1A (Collatz Cramér–Lundberg peak law at `n^ε`, uniform in `Λ > 0`)**:
For every `ε ∈ (0, 1)` and `A : ℕ`, there exists `C > 0` (independent of `Λ`) such that for
all `Λ > 0` and all `X ≥ 2`, the fraction of `n ∈ [1, X]` failing either
`collatzReachesLe (n^ε) n` or `∀ k ≤ collatzFirstPassageTime (n^ε) n, collatzIter k n < Λ * n`
is at most `8 / Λ + C / (log X)^A`. -/
theorem tao_cramer_peak_rpow_superpoly {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ Λ : ℝ, 0 < Λ → ∀ X : ℕ, 2 ≤ X →
      (((Finset.Icc 1 X).filter (fun n : ℕ => ¬ (
        collatzReachesLe ((n : ℝ) ^ ε) n ∧
        ∀ k ≤ collatzFirstPassageTime ((n : ℝ) ^ ε) n,
          (collatzIter k n : ℝ) < Λ * (n : ℝ)))).card : ℝ) / (X : ℝ) ≤
        8 / Λ + C / (Real.log (X : ℝ)) ^ A := by
  simpa using tao_cramer_peak_rpow_core hε0 hε1 A true

/-- **Theorem 1A (Syracuse Cramér–Lundberg peak law at `n^ε`, uniform in `Λ > 0`)**:
For every `ε ∈ (0, 1)` and `A : ℕ`, there exists `C > 0` (independent of `Λ`) such that for
all `Λ > 0` and all `X ≥ 2`, the fraction of `n ∈ [1, X]` failing either
`reachesLe (n^ε) (stripTwos n)` or
`∀ j ≤ firstPassageTime (n^ε) (stripTwos n), syracuseIter j (stripTwos n) < Λ * n`
is at most `2 / Λ + C / (log X)^A`. -/
theorem tao_cramer_peak_rpow_syracuse_superpoly {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ Λ : ℝ, 0 < Λ → ∀ X : ℕ, 2 ≤ X →
      (((Finset.Icc 1 X).filter (fun n : ℕ => ¬ (
        reachesLe ((n : ℝ) ^ ε) (stripTwos n) ∧
        ∀ j ≤ firstPassageTime ((n : ℝ) ^ ε) (stripTwos n),
          (syracuseIter j (stripTwos n) : ℝ) < Λ * (n : ℝ)))).card : ℝ) / (X : ℝ) ≤
        2 / Λ + C / (Real.log (X : ℝ)) ^ A := by
  simpa using tao_cramer_peak_rpow_core hε0 hε1 A false

private theorem upperNatDensity_le_of_div_log_saving {P : ℕ → Prop} {c C : ℝ}
    (_hc : 0 ≤ c) (hC : 0 < C)
    (hbound : ∀ X : ℕ, 2 ≤ X →
      (((Finset.Icc 1 X).filter P).card : ℝ) / (X : ℝ) ≤ c + C / Real.log (X : ℝ)) :
    upperNatDensity P ≤ c := by
  by_contra hgt
  have hgt' : c < upperNatDensity P := lt_of_not_ge hgt
  set δ := (upperNatDensity P - c) / 2
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  set X₀ := max 2 (Nat.ceil (Real.exp (C / δ)) + 1)
  have hle : upperNatDensity P ≤ c + δ := by
    apply upperNatDensity_le_of_eventually
    refine ⟨X₀, fun X hX => ?_⟩
    have hX2 : 2 ≤ X := le_trans (le_max_left _ _) hX
    have hlog_gt : C / δ < Real.log (X : ℝ) := by
      have h1 : Real.exp (C / δ) < (X : ℝ) := by
        have h2 : Nat.ceil (Real.exp (C / δ)) < X := by
          have := le_trans (le_max_right 2 _) hX; omega
        exact lt_of_le_of_lt (Nat.le_ceil _) (Nat.cast_lt.mpr h2)
      have h2 := Real.log_lt_log (Real.exp_pos _) h1
      rwa [Real.log_exp] at h2
    have hlog_pos : 0 < Real.log (X : ℝ) := lt_trans (div_pos hC hδ_pos) hlog_gt
    have hCdiv : C / Real.log (X : ℝ) < δ := by
      rw [div_lt_iff₀ hlog_pos]
      have h1 := mul_lt_mul_of_pos_right hlog_gt hδ_pos
      rwa [div_mul_cancel₀ C (ne_of_gt hδ_pos), mul_comm] at h1
    have hratio : natRatio P X = (((Finset.Icc 1 X).filter P).card : ℝ) / (X : ℝ) := by
      unfold natRatio; rfl
    rw [hratio]
    linarith [hbound X hX2]
  dsimp only [δ] at hle
  linarith

private theorem upperNatDensity_rpow8_hit_zero :
    upperNatDensity (fun n : ℕ => ¬ (
      reachesLe ((n : ℝ) ^ (1 / 8 : ℝ)) (stripTwos n) ∧
      |(firstPassageTime ((n : ℝ) ^ (1 / 8 : ℝ)) (stripTwos n) : ℝ) / Real.log (n : ℝ) -
        (1 - 1 / 8) / Real.log (4 / 3 : ℝ)| < 1 / 100)) = 0 := by
  rcases tao_hitting_time_rpow_syracuse_superpoly (by norm_num : (0 : ℝ) < 1 / 8)
    (by norm_num : (1 / 8 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1 / 100) 1 with ⟨C_ht, hC_ht, hht⟩
  have h1 : HasNatDensityOne (fun n : ℕ =>
      reachesLe ((n : ℝ) ^ (1 / 8 : ℝ)) (stripTwos n) ∧
      |(firstPassageTime ((n : ℝ) ^ (1 / 8 : ℝ)) (stripTwos n) : ℝ) / Real.log (n : ℝ) -
        (1 - 1 / 8) / Real.log (4 / 3 : ℝ)| < 1 / 100) := by
    apply hasNatDensityOne_of_Icc2_log_saving hC_ht
    intro X hX
    have h := hht X hX
    rw [pow_one] at h
    refine le_trans (le_of_eq ?_) h
    exact_mod_cast congrArg Finset.card (Finset.filter_congr_decidable _ _ _)
  rw [hasNatDensityOne_iff_compl_zero] at h1
  exact (upperNatDensity_eq_zero_iff _).mpr h1

private theorem upperNatDensity_rpow8_peak_le_collatz {Λ : ℝ} (hΛ : 0 < Λ) :
    upperNatDensity (fun n : ℕ => ¬ (
      collatzReachesLe ((n : ℝ) ^ (1 / 8 : ℝ)) n ∧
      ∀ k ≤ collatzFirstPassageTime ((n : ℝ) ^ (1 / 8 : ℝ)) n,
        (collatzIter k n : ℝ) < Λ * (n : ℝ))) ≤ 8 / Λ := by
  rcases tao_cramer_peak_rpow_superpoly (by norm_num : (0 : ℝ) < 1 / 8)
    (by norm_num : (1 / 8 : ℝ) < 1) 1 with ⟨C_pk, hC_pk, hpk⟩
  apply upperNatDensity_le_of_div_log_saving (by positivity) hC_pk
  intro X hX
  have h := hpk Λ hΛ X hX
  rw [pow_one] at h
  refine le_trans (le_of_eq ?_) h
  congr 1
  exact_mod_cast congrArg Finset.card (Finset.filter_congr_decidable _ _ _)

private theorem upperNatDensity_rpow8_peak_le_syracuse {Λ : ℝ} (hΛ : 0 < Λ) :
    upperNatDensity (fun n : ℕ => ¬ (
      reachesLe ((n : ℝ) ^ (1 / 8 : ℝ)) (stripTwos n) ∧
      ∀ j ≤ firstPassageTime ((n : ℝ) ^ (1 / 8 : ℝ)) (stripTwos n),
        (syracuseIter j (stripTwos n) : ℝ) < Λ * (n : ℝ))) ≤ 2 / Λ := by
  rcases tao_cramer_peak_rpow_syracuse_superpoly (by norm_num : (0 : ℝ) < 1 / 8)
    (by norm_num : (1 / 8 : ℝ) < 1) 1 with ⟨C_pk, hC_pk, hpk⟩
  apply upperNatDensity_le_of_div_log_saving (by positivity) hC_pk
  intro X hX
  have h := hpk Λ hΛ X hX
  rw [pow_one] at h
  refine le_trans (le_of_eq ?_) h
  congr 1
  exact_mod_cast congrArg Finset.card (Finset.filter_congr_decidable _ _ _)

/-- **Theorem 1B (Fixed-cutoff quantitative Cramér–Lundberg law in `upperNatDensity`, uniform in `Λ`)**:
For every `η > 0`, there exist `K > 0` and `N_* ≥ 3` (**both independent of `Λ`**) such that
for ALL `N₀ ≥ N_*` and ALL `Λ > 0`, the upper natural density of `n` failing either
`collatzReachesLe N₀ n` or `∀ k ≤ collatzFirstPassageTime N₀ n, collatzIter k n < Λ * n`
is at most `8 / Λ + K * (Real.log N₀)^(-1/10 + η)`. -/
theorem tao_cramer_peak_cutoff_quant_natDensity {η : ℝ} (hη : 0 < η) :
    ∃ K : ℝ, 0 < K ∧ ∃ N_star : ℕ, 3 ≤ N_star ∧
      ∀ N₀ : ℕ, N_star ≤ N₀ → ∀ Λ : ℝ, 0 < Λ →
        upperNatDensity (fun n : ℕ => ¬ (
          collatzReachesLe (N₀ : ℝ) n ∧
          ∀ k ≤ collatzFirstPassageTime (N₀ : ℝ) n,
            (collatzIter k n : ℝ) < Λ * (n : ℝ))) ≤
          8 / Λ + K * (Real.log (N₀ : ℝ)) ^ (-(1 / 10 : ℝ) + η) := by
  rcases tao_timed_cutoff_quant_natDensity hη with ⟨K₀, hK₀, htimed⟩
  rcases htimed (1 / 100 : ℝ) (by norm_num) with ⟨N_star, hN_star3, hN₀_bound⟩
  refine ⟨2 * K₀, by linarith only [hK₀], N_star, hN_star3, ?_⟩
  intro N₀ hN₀ Λ hΛ
  by_cases hΛ8 : Λ < 8
  · have h1 : 1 ≤ 8 / Λ := (one_le_div hΛ).mpr (le_of_lt hΛ8)
    have hlogN₀ : 0 < Real.log (N₀ : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N₀))
    have hK_nn : 0 ≤ 2 * K₀ * (Real.log (N₀ : ℝ)) ^ (-(1 / 10 : ℝ) + η) :=
      mul_nonneg (by linarith only [hK₀]) (Real.rpow_nonneg (le_of_lt hlogN₀) _)
    have hle1 := upperNatDensity_le_one (fun n : ℕ => ¬ (
      collatzReachesLe (N₀ : ℝ) n ∧
      ∀ k ≤ collatzFirstPassageTime (N₀ : ℝ) n, (collatzIter k n : ℝ) < Λ * (n : ℝ)))
    linarith only [h1, hK_nn, hle1]
  have hΛ8' : 8 ≤ Λ := le_of_not_gt hΛ8
  let E₁ : ℕ → Prop := fun n => ¬ (
    collatzReachesLe ((n : ℝ) ^ (1 / 8 : ℝ)) n ∧
    ∀ k ≤ collatzFirstPassageTime ((n : ℝ) ^ (1 / 8 : ℝ)) n,
      (collatzIter k n : ℝ) < Λ * (n : ℝ))
  let E₂ : ℕ → Prop := fun n => ¬ (
    reachesLe ((n : ℝ) ^ (1 / 8 : ℝ)) (stripTwos n) ∧
    |(firstPassageTime ((n : ℝ) ^ (1 / 8 : ℝ)) (stripTwos n) : ℝ) / Real.log (n : ℝ) -
      (1 - 1 / 8) / Real.log (4 / 3 : ℝ)| < 1 / 100)
  let E₃ : ℕ → Prop := fun n => ¬ (
    reachesLe (N₀ : ℝ) (stripTwos n) ∧
    collatzReachesLe (N₀ : ℝ) n ∧
    (firstPassageTime (N₀ : ℝ) (stripTwos n) : ℝ) / Real.log (n : ℝ) <
      1 / Real.log (4 / 3 : ℝ) + 1 / 100 ∧
    (collatzFirstPassageTime (N₀ : ℝ) n : ℝ) / Real.log (n : ℝ) <
      3 / Real.log (4 / 3 : ℝ) + 1 / 100)
  have hE1 : upperNatDensity E₁ ≤ 8 / Λ :=
    le_trans (upperNatDensity_mono (fun _ _ h => h)) (upperNatDensity_rpow8_peak_le_collatz hΛ)
  have hE2 : upperNatDensity E₂ ≤ 0 :=
    le_trans (upperNatDensity_mono (fun _ _ h => h)) (le_of_eq upperNatDensity_rpow8_hit_zero)
  have hE3 : upperNatDensity E₃ ≤ 2 * K₀ * (Real.log (N₀ : ℝ)) ^ (-(1 / 10 : ℝ) + η) := by
    have h1 := upperNatDensity_bad_upper_cutoff_le (by norm_num : (0 : ℝ) < 1 / 100) N₀
    have h2 := hN₀_bound N₀ hN₀
    have h3 : upperNatDensity E₃ ≤ 2 * upperNatDensity (fun N : ℕ => Odd N ∧
        ¬ JointTimedDescent N₀ (1 / Real.log (4 / 3 : ℝ) + (1 / 100 : ℝ) / 2)
          (3 / Real.log (4 / 3 : ℝ) + (1 / 100 : ℝ) / 2) N) :=
      le_trans (upperNatDensity_mono (fun _ _ h => h)) h1
    have h4 : 2 * upperNatDensity (fun N : ℕ => Odd N ∧
        ¬ JointTimedDescent N₀ (1 / Real.log (4 / 3 : ℝ) + (1 / 100 : ℝ) / 2)
          (3 / Real.log (4 / 3 : ℝ) + (1 / 100 : ℝ) / 2) N) ≤
        2 * (K₀ * (Real.log (N₀ : ℝ)) ^ (-(1 / 10 : ℝ) + η)) :=
      mul_le_mul_of_nonneg_left (le_trans (upperNatDensity_mono (fun _ _ h => h)) h2) (by norm_num)
    linarith only [h3, h4]
  have hmono : upperNatDensity (fun n : ℕ => ¬ (
      collatzReachesLe (N₀ : ℝ) n ∧
      ∀ k ≤ collatzFirstPassageTime (N₀ : ℝ) n, (collatzIter k n : ℝ) < Λ * (n : ℝ))) ≤
      upperNatDensity (fun n => E₁ n ∨ (E₂ n ∨ E₃ n)) := by
    apply upperNatDensity_mono_eventually (N₀ := 1024)
    intro n hn hbad
    by_cases h1 : E₁ n
    · exact Or.inl h1
    · by_cases h2 : E₂ n
      · exact Or.inr (Or.inl h2)
      · by_cases h3 : E₃ n
        · exact Or.inr (Or.inr h3)
        · exfalso
          have h1' := not_not.mp h1
          have h2' := not_not.mp h2
          have h3' := not_not.mp h3
          apply hbad
          refine ⟨h3'.2.1, ?_⟩
          have hhit8 : (7 / 8 : ℝ) / Real.log (4 / 3 : ℝ) - 1 / 100 <
              (firstPassageTime ((n : ℝ) ^ (1 / 8 : ℝ)) (stripTwos n) : ℝ) / Real.log (n : ℝ) := by
            have hlt := (abs_lt.mp h2'.2).1
            have h78 : (1 : ℝ) - 1 / 8 = 7 / 8 := by norm_num
            rw [h78] at hlt
            linarith only [hlt]
          exact collatz_post_rpow_peak_lt_self hn (by linarith only [hΛ8']) h2'.1 h1'.2 hhit8 h3'.1 h3'.2.2.1
  have hor1 := upperNatDensity_or_le E₁ (fun n => E₂ n ∨ E₃ n)
  have hor2 := upperNatDensity_or_le E₂ E₃
  linarith only [hmono, hor1, hor2, hE1, hE2, hE3]

/-- **Theorem 1B (Syracuse fixed-cutoff quantitative Cramér–Lundberg law, uniform in `Λ`)**:
same bound with sharp `2 / Λ` leading constant for the Syracuse peak. -/
theorem tao_cramer_peak_cutoff_syracuse_quant_natDensity {η : ℝ} (hη : 0 < η) :
    ∃ K : ℝ, 0 < K ∧ ∃ N_star : ℕ, 3 ≤ N_star ∧
      ∀ N₀ : ℕ, N_star ≤ N₀ → ∀ Λ : ℝ, 0 < Λ →
        upperNatDensity (fun n : ℕ => ¬ (
          reachesLe (N₀ : ℝ) (stripTwos n) ∧
          ∀ j ≤ firstPassageTime (N₀ : ℝ) (stripTwos n),
            (syracuseIter j (stripTwos n) : ℝ) < Λ * (n : ℝ))) ≤
          2 / Λ + K * (Real.log (N₀ : ℝ)) ^ (-(1 / 10 : ℝ) + η) := by
  rcases tao_timed_cutoff_quant_natDensity hη with ⟨K₀, hK₀, htimed⟩
  rcases htimed (1 / 100 : ℝ) (by norm_num) with ⟨N_star, hN_star3, hN₀_bound⟩
  refine ⟨2 * K₀, by linarith only [hK₀], N_star, hN_star3, ?_⟩
  intro N₀ hN₀ Λ hΛ
  by_cases hΛ2 : Λ < 2
  · have h1 : 1 ≤ 2 / Λ := (one_le_div hΛ).mpr (le_of_lt hΛ2)
    have hlogN₀ : 0 < Real.log (N₀ : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N₀))
    have hK_nn : 0 ≤ 2 * K₀ * (Real.log (N₀ : ℝ)) ^ (-(1 / 10 : ℝ) + η) :=
      mul_nonneg (by linarith only [hK₀]) (Real.rpow_nonneg (le_of_lt hlogN₀) _)
    have hle1 := upperNatDensity_le_one (fun n : ℕ => ¬ (
      reachesLe (N₀ : ℝ) (stripTwos n) ∧
      ∀ j ≤ firstPassageTime (N₀ : ℝ) (stripTwos n),
        (syracuseIter j (stripTwos n) : ℝ) < Λ * (n : ℝ)))
    linarith only [h1, hK_nn, hle1]
  have hΛ2' : 2 ≤ Λ := le_of_not_gt hΛ2
  let E₁ : ℕ → Prop := fun n => ¬ (
    reachesLe ((n : ℝ) ^ (1 / 8 : ℝ)) (stripTwos n) ∧
    ∀ j ≤ firstPassageTime ((n : ℝ) ^ (1 / 8 : ℝ)) (stripTwos n),
      (syracuseIter j (stripTwos n) : ℝ) < Λ * (n : ℝ))
  let E₂ : ℕ → Prop := fun n => ¬ (
    reachesLe ((n : ℝ) ^ (1 / 8 : ℝ)) (stripTwos n) ∧
    |(firstPassageTime ((n : ℝ) ^ (1 / 8 : ℝ)) (stripTwos n) : ℝ) / Real.log (n : ℝ) -
      (1 - 1 / 8) / Real.log (4 / 3 : ℝ)| < 1 / 100)
  let E₃ : ℕ → Prop := fun n => ¬ (
    reachesLe (N₀ : ℝ) (stripTwos n) ∧
    collatzReachesLe (N₀ : ℝ) n ∧
    (firstPassageTime (N₀ : ℝ) (stripTwos n) : ℝ) / Real.log (n : ℝ) <
      1 / Real.log (4 / 3 : ℝ) + 1 / 100 ∧
    (collatzFirstPassageTime (N₀ : ℝ) n : ℝ) / Real.log (n : ℝ) <
      3 / Real.log (4 / 3 : ℝ) + 1 / 100)
  have hE1 : upperNatDensity E₁ ≤ 2 / Λ :=
    le_trans (upperNatDensity_mono (fun _ _ h => h)) (upperNatDensity_rpow8_peak_le_syracuse hΛ)
  have hE2 : upperNatDensity E₂ ≤ 0 :=
    le_trans (upperNatDensity_mono (fun _ _ h => h)) (le_of_eq upperNatDensity_rpow8_hit_zero)
  have hE3 : upperNatDensity E₃ ≤ 2 * K₀ * (Real.log (N₀ : ℝ)) ^ (-(1 / 10 : ℝ) + η) := by
    have h1 := upperNatDensity_bad_upper_cutoff_le (by norm_num : (0 : ℝ) < 1 / 100) N₀
    have h2 := hN₀_bound N₀ hN₀
    have h3 : upperNatDensity E₃ ≤ 2 * upperNatDensity (fun N : ℕ => Odd N ∧
        ¬ JointTimedDescent N₀ (1 / Real.log (4 / 3 : ℝ) + (1 / 100 : ℝ) / 2)
          (3 / Real.log (4 / 3 : ℝ) + (1 / 100 : ℝ) / 2) N) :=
      le_trans (upperNatDensity_mono (fun _ _ h => h)) h1
    have h4 : 2 * upperNatDensity (fun N : ℕ => Odd N ∧
        ¬ JointTimedDescent N₀ (1 / Real.log (4 / 3 : ℝ) + (1 / 100 : ℝ) / 2)
          (3 / Real.log (4 / 3 : ℝ) + (1 / 100 : ℝ) / 2) N) ≤
        2 * (K₀ * (Real.log (N₀ : ℝ)) ^ (-(1 / 10 : ℝ) + η)) :=
      mul_le_mul_of_nonneg_left (le_trans (upperNatDensity_mono (fun _ _ h => h)) h2) (by norm_num)
    linarith only [h3, h4]
  have hmono : upperNatDensity (fun n : ℕ => ¬ (
      reachesLe (N₀ : ℝ) (stripTwos n) ∧
      ∀ j ≤ firstPassageTime (N₀ : ℝ) (stripTwos n),
        (syracuseIter j (stripTwos n) : ℝ) < Λ * (n : ℝ))) ≤
      upperNatDensity (fun n => E₁ n ∨ (E₂ n ∨ E₃ n)) := by
    apply upperNatDensity_mono_eventually (N₀ := 1024)
    intro n hn hbad
    by_cases h1 : E₁ n
    · exact Or.inl h1
    · by_cases h2 : E₂ n
      · exact Or.inr (Or.inl h2)
      · by_cases h3 : E₃ n
        · exact Or.inr (Or.inr h3)
        · exfalso
          have h1' := not_not.mp h1
          have h2' := not_not.mp h2
          have h3' := not_not.mp h3
          apply hbad
          refine ⟨h3'.1, ?_⟩
          have hhit8 : (7 / 8 : ℝ) / Real.log (4 / 3 : ℝ) - 1 / 100 <
              (firstPassageTime ((n : ℝ) ^ (1 / 8 : ℝ)) (stripTwos n) : ℝ) / Real.log (n : ℝ) := by
            have hlt := (abs_lt.mp h2'.2).1
            have h78 : (1 : ℝ) - 1 / 8 = 7 / 8 := by norm_num
            rw [h78] at hlt
            linarith only [hlt]
          exact syracuse_post_rpow_peak_lt_self hn (by linarith only [hΛ2']) h2'.1 h1'.2 hhit8 h3'.1 h3'.2.2.1
  have hor1 := upperNatDensity_or_le E₁ (fun n => E₂ n ∨ E₃ n)
  have hor2 := upperNatDensity_or_le E₂ E₃
  linarith only [hmono, hor1, hor2, hE1, hE2, hE3]

/-- **Theorem 1C (Universal Linear Peak Law in Natural Density `1`, Collatz)**:
For EVERY diverging `f : ℕ → ℝ` (`f → +∞`, with NO `o(n^ε)` upper bound required) and EVERY
diverging `g : ℕ → ℝ` (`g → +∞`), natural density `1` of integers `n` satisfy both
`collatzReachesLe (f n) n` and `∀ k ≤ collatzFirstPassageTime (f n) n, collatzIter k n < g n * n`. -/
theorem tao_linear_peak_natDensityOne
    {f g : ℕ → ℝ} (hf : Filter.Tendsto f Filter.atTop Filter.atTop)
    (hg : Filter.Tendsto g Filter.atTop Filter.atTop) :
    HasNatDensityOne (fun n : ℕ =>
      collatzReachesLe (f n) n ∧
      ∀ k ≤ collatzFirstPassageTime (f n) n, (collatzIter k n : ℝ) < g n * (n : ℝ)) := by
  rw [hasNatDensityOne_iff_compl_zero, ← upperNatDensity_eq_zero_iff]
  set δ := upperNatDensity (fun n : ℕ => ¬ (
    collatzReachesLe (f n) n ∧
    ∀ k ≤ collatzFirstPassageTime (f n) n, (collatzIter k n : ℝ) < g n * (n : ℝ)))
  apply le_antisymm _ (upperNatDensity_nonneg _)
  by_contra hle
  have hpos : 0 < δ := lt_of_not_ge hle
  rcases tao_cramer_peak_cutoff_quant_natDensity (by norm_num : (0 : ℝ) < 1 / 20) with
    ⟨K, hK, N_star, hN_star3, hquant⟩
  set Λ := max 8 (24 / δ)
  have hΛ_pos : 0 < Λ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have h8_le : 8 / Λ ≤ δ / 3 := by
    rw [div_le_iff₀ hΛ_pos]
    have h1 : 24 / δ ≤ Λ := le_max_right _ _
    have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt (div_pos hpos (by norm_num : (0 : ℝ) < 3)))
    have hrew : (δ / 3) * (24 / δ) = 8 := by field_simp [ne_of_gt hpos]; ring
    linarith
  set N₀ : ℕ := max N_star (Nat.ceil (Real.exp ((3 * K / δ) ^ (20 : ℕ))) + 1)
  have hN₀_ge : N_star ≤ N₀ := le_max_left _ _
  have hK_le : K * (Real.log (N₀ : ℝ)) ^ (-(1 / 10 : ℝ) + 1 / 20) ≤ δ / 3 := by
    have hlog_ge : (3 * K / δ) ^ (20 : ℕ) ≤ Real.log (N₀ : ℝ) := by
      have h1 : Real.exp ((3 * K / δ) ^ (20 : ℕ)) ≤ (N₀ : ℝ) := by
        have h2 : Nat.ceil (Real.exp ((3 * K / δ) ^ (20 : ℕ))) ≤ N₀ := by
          have := le_max_right N_star (Nat.ceil (Real.exp ((3 * K / δ) ^ (20 : ℕ))) + 1); omega
        exact le_trans (Nat.le_ceil _) (Nat.cast_le.mpr h2)
      have h2 := Real.log_le_log (Real.exp_pos _) h1
      rwa [Real.log_exp] at h2
    have hlog_pos : 0 < Real.log (N₀ : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N₀))
    have hpow20 : 3 * K / δ ≤ (Real.log (N₀ : ℝ)) ^ (1 / 20 : ℝ) := by
      have h1 := Real.rpow_le_rpow (by positivity) hlog_ge (by norm_num : (0 : ℝ) ≤ 1 / 20)
      rw [← Real.rpow_natCast (3 * K / δ) 20, ← Real.rpow_mul (by positivity)] at h1
      norm_num at h1
      exact h1
    have hrew_exp : -(1 / 10 : ℝ) + 1 / 20 = -(1 / 20 : ℝ) := by norm_num
    rw [hrew_exp, Real.rpow_neg (le_of_lt hlog_pos), mul_inv_le_iff₀ (Real.rpow_pos_of_pos hlog_pos _)]
    have h1 := mul_le_mul_of_nonneg_left hpow20 (le_of_lt (div_pos hpos (by norm_num : (0 : ℝ) < 3)))
    have h2 : (δ / 3) * (3 * K / δ) = K := by field_simp [ne_of_gt hpos]
    linarith
  have hf_ev := (Filter.tendsto_atTop.mp hf) (N₀ : ℝ)
  have hg_ev := (Filter.tendsto_atTop.mp hg) Λ
  rw [Filter.eventually_atTop] at hf_ev hg_ev
  rcases hf_ev with ⟨M₁, hM₁⟩
  rcases hg_ev with ⟨M₂, hM₂⟩
  have hmono : δ ≤ upperNatDensity (fun n : ℕ => ¬ (
      collatzReachesLe (N₀ : ℝ) n ∧
      ∀ k ≤ collatzFirstPassageTime (N₀ : ℝ) n, (collatzIter k n : ℝ) < Λ * (n : ℝ))) := by
    apply upperNatDensity_mono_eventually (N₀ := max 1 (max M₁ M₂))
    intro n hn hbad hgood
    apply hbad
    have hfN₀ : (N₀ : ℝ) ≤ f n := hM₁ n (le_trans (le_trans (le_max_left _ _) (le_max_right 1 _)) hn)
    have hgΛ : Λ ≤ g n := hM₂ n (le_trans (le_trans (le_max_right _ _) (le_max_right 1 _)) hn)
    have hcr_f : collatzReachesLe (f n) n := by
      rcases hgood.1 with ⟨k, hk⟩
      exact ⟨k, le_trans hk hfN₀⟩
    refine ⟨hcr_f, fun k hk => ?_⟩
    have hk_le : k ≤ collatzFirstPassageTime (N₀ : ℝ) n :=
      le_trans hk (collatzFirstPassageTime_anti hfN₀ hgood.1)
    have hlt := hgood.2 k hk_le
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith
  linarith [hquant N₀ hN₀_ge Λ hΛ_pos]

/-- **Theorem 1C (Universal Linear Peak Law in Natural Density `1`, Syracuse)**. -/
theorem tao_linear_peak_syracuse_natDensityOne
    {f g : ℕ → ℝ} (hf : Filter.Tendsto f Filter.atTop Filter.atTop)
    (hg : Filter.Tendsto g Filter.atTop Filter.atTop) :
    HasNatDensityOne (fun n : ℕ =>
      reachesLe (f n) (stripTwos n) ∧
      ∀ j ≤ firstPassageTime (f n) (stripTwos n),
        (syracuseIter j (stripTwos n) : ℝ) < g n * (n : ℝ)) := by
  rw [hasNatDensityOne_iff_compl_zero, ← upperNatDensity_eq_zero_iff]
  set δ := upperNatDensity (fun n : ℕ => ¬ (
    reachesLe (f n) (stripTwos n) ∧
    ∀ j ≤ firstPassageTime (f n) (stripTwos n),
      (syracuseIter j (stripTwos n) : ℝ) < g n * (n : ℝ)))
  apply le_antisymm _ (upperNatDensity_nonneg _)
  by_contra hle
  have hpos : 0 < δ := lt_of_not_ge hle
  rcases tao_cramer_peak_cutoff_syracuse_quant_natDensity (by norm_num : (0 : ℝ) < 1 / 20) with
    ⟨K, hK, N_star, hN_star3, hquant⟩
  set Λ := max 2 (6 / δ)
  have hΛ_pos : 0 < Λ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have h2_le : 2 / Λ ≤ δ / 3 := by
    rw [div_le_iff₀ hΛ_pos]
    have h1 : 6 / δ ≤ Λ := le_max_right _ _
    have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt (div_pos hpos (by norm_num : (0 : ℝ) < 3)))
    have hrew : (δ / 3) * (6 / δ) = 2 := by field_simp [ne_of_gt hpos]; ring
    linarith
  set N₀ : ℕ := max N_star (Nat.ceil (Real.exp ((3 * K / δ) ^ (20 : ℕ))) + 1)
  have hN₀_ge : N_star ≤ N₀ := le_max_left _ _
  have hK_le : K * (Real.log (N₀ : ℝ)) ^ (-(1 / 10 : ℝ) + 1 / 20) ≤ δ / 3 := by
    have hlog_ge : (3 * K / δ) ^ (20 : ℕ) ≤ Real.log (N₀ : ℝ) := by
      have h1 : Real.exp ((3 * K / δ) ^ (20 : ℕ)) ≤ (N₀ : ℝ) := by
        have h2 : Nat.ceil (Real.exp ((3 * K / δ) ^ (20 : ℕ))) ≤ N₀ := by
          have := le_max_right N_star (Nat.ceil (Real.exp ((3 * K / δ) ^ (20 : ℕ))) + 1); omega
        exact le_trans (Nat.le_ceil _) (Nat.cast_le.mpr h2)
      have h2 := Real.log_le_log (Real.exp_pos _) h1
      rwa [Real.log_exp] at h2
    have hlog_pos : 0 < Real.log (N₀ : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N₀))
    have hpow20 : 3 * K / δ ≤ (Real.log (N₀ : ℝ)) ^ (1 / 20 : ℝ) := by
      have h1 := Real.rpow_le_rpow (by positivity) hlog_ge (by norm_num : (0 : ℝ) ≤ 1 / 20)
      rw [← Real.rpow_natCast (3 * K / δ) 20, ← Real.rpow_mul (by positivity)] at h1
      norm_num at h1
      exact h1
    have hrew_exp : -(1 / 10 : ℝ) + 1 / 20 = -(1 / 20 : ℝ) := by norm_num
    rw [hrew_exp, Real.rpow_neg (le_of_lt hlog_pos), mul_inv_le_iff₀ (Real.rpow_pos_of_pos hlog_pos _)]
    have h1 := mul_le_mul_of_nonneg_left hpow20 (le_of_lt (div_pos hpos (by norm_num : (0 : ℝ) < 3)))
    have h2 : (δ / 3) * (3 * K / δ) = K := by field_simp [ne_of_gt hpos]
    linarith
  have hf_ev := (Filter.tendsto_atTop.mp hf) (N₀ : ℝ)
  have hg_ev := (Filter.tendsto_atTop.mp hg) Λ
  rw [Filter.eventually_atTop] at hf_ev hg_ev
  rcases hf_ev with ⟨M₁, hM₁⟩
  rcases hg_ev with ⟨M₂, hM₂⟩
  have hmono : δ ≤ upperNatDensity (fun n : ℕ => ¬ (
      reachesLe (N₀ : ℝ) (stripTwos n) ∧
      ∀ j ≤ firstPassageTime (N₀ : ℝ) (stripTwos n),
        (syracuseIter j (stripTwos n) : ℝ) < Λ * (n : ℝ))) := by
    apply upperNatDensity_mono_eventually (N₀ := max 1 (max M₁ M₂))
    intro n hn hbad hgood
    apply hbad
    have hfN₀ : (N₀ : ℝ) ≤ f n := hM₁ n (le_trans (le_trans (le_max_left _ _) (le_max_right 1 _)) hn)
    have hgΛ : Λ ≤ g n := hM₂ n (le_trans (le_trans (le_max_right _ _) (le_max_right 1 _)) hn)
    have hr_f : reachesLe (f n) (stripTwos n) := by
      rcases hgood.1 with ⟨j, hj⟩; exact ⟨j, le_trans hj hfN₀⟩
    refine ⟨hr_f, fun j hj => ?_⟩
    have hj_le : j ≤ firstPassageTime (N₀ : ℝ) (stripTwos n) :=
      le_trans hj (firstPassageTime_anti hfN₀ hgood.1)
    have hlt := hgood.2 j hj_le
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  linarith [hquant N₀ hN₀_ge Λ hΛ_pos]

/-- **Corollary 1C-AP (Universal Linear Peak Law along every arithmetic progression `a * n + b`)**:
for every `a ≥ 1`, `b : ℕ`, and diverging `f → +∞`, `g → +∞`, natural density `1` of `n` satisfy
both `collatzReachesLe (f n) (a * n + b)` and
`∀ k ≤ collatzFirstPassageTime (f n) (a * n + b), collatzIter k (a * n + b) < g n * (a * n + b)`. -/
theorem tao_linear_peak_ap_natDensityOne {a : ℕ} (ha : 1 ≤ a) (b : ℕ)
    {f g : ℕ → ℝ} (hf : Filter.Tendsto f Filter.atTop Filter.atTop)
    (hg : Filter.Tendsto g Filter.atTop Filter.atTop) :
    HasNatDensityOne (fun n : ℕ =>
      collatzReachesLe (f n) (a * n + b) ∧
      ∀ k ≤ collatzFirstPassageTime (f n) (a * n + b),
        (collatzIter k (a * n + b) : ℝ) < g n * ((a * n + b : ℕ) : ℝ)) := by
  let f' : ℕ → ℝ := fun m => f ((m - b) / a)
  let g' : ℕ → ℝ := fun m => g ((m - b) / a)
  have hdiv_tendsto : Filter.Tendsto (fun m : ℕ => (m - b) / a) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro M
    refine ⟨a * M + b, fun m hm => ?_⟩
    rw [Nat.le_div_iff_mul_le ha]
    have : a * M ≤ m - b := by omega
    linarith [mul_comm M a]
  have hf' : Filter.Tendsto f' Filter.atTop Filter.atTop := hf.comp hdiv_tendsto
  have hg' : Filter.Tendsto g' Filter.atTop Filter.atTop := hg.comp hdiv_tendsto
  have hmain := hasNatDensityOne_ap_of_hasNatDensityOne
    (tao_linear_peak_natDensityOne hf' hg') ha b
  have hrew : ∀ n : ℕ, a * n / a = n := fun n => Nat.mul_div_right n ha
  simpa [f', g', Nat.add_sub_cancel, hrew] using hmain

end CramerPeakLaws
