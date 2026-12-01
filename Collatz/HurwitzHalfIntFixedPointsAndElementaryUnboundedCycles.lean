module

public import Collatz.EffectiveLog235AndFiveXOneCycles
public import Collatz.FiveAndSevenXOneTwoAndThreeCycles
public import Collatz.HurwitzQuaternionCollatz
public import Collatz.ParameterizedOddACycleEliminationZeroPNT
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Zify

/-!
# Half-Integer Hurwitz `128`-Map `N(u) = 3` Fixed-Point Atlas and Elementary Unbounded Cycles

This module establishes unconditionally (using only default Lean bounds, elementary
arithmetic, zero PNT, and standard Lean foundational principles):

1. **Part 1 — Complete `64`-Multiplier (`128`-Map) Half-Integer Hurwitz `N(u) = 3` Atlas, `[1]*16`
   Fixed-Point Theorem & Lipschitz `ℤ[i, j, k]` Contrast (`[DC1]`)**:
   - Minimal-norm `1 + 12 + 3 = 16` cosets of `ℍ_H / 2ℍ_H` (`hurwitz16Reps`) with uniqueness and
     sharp `N(u) = 3` contraction for `28 ≤ q.norm` plus `{N ≤ 27}` invariance (`7,729` points);
   - Exact `64` non-Lipschitz half-integer `N(u) = 3` multipliers (`halfIntRealPos8`,
     `halfIntRealNeg8`, `halfIntImag3List48`) giving `128` Left+Right maps globally classified
     via `cycSig` (`C_3`) and `swapIJ` (`τ_{ab}` anti-automorphism);
   - Pure algebraic `[1]*16` Fixed-Point Theorem (`realPos8_fixed_points_exact`): for every
     `u = (+3 ± i ± j ± k) / 2`, `2 - u` is a Hurwitz unit (`norm = 1`), giving `16` exact
     fixed points `{(2 - u).conj * r}` (resp. `{r * (2 - u).conj}`) of norm `≤ 2` and `0` cycles
     of length `≥ 2`, globally attracting every `q : Hurwitz`;
   - Chiral `[1, 5, 5, 5, 5]` (`realNeg8`) and `7`-cycle / `11`-cycle spectra across all `96`
     `imag3` maps (`[1, 7, 7]`, `[1, 3, 7]`, `[1, 3, 7, 7]`, `[1, 3, 7, 11]`, `[1, 5, 5, 5, 5]`,
     `[1, 5, 5, 5, 5, 5]`);
   - Lipschitz `ℤ[i, j, k]` (`π = 2`) `1 + 4 + 6 + 4 + 1` coset profile, sharp `N ≥ 12` contraction,
     `N = 10` non-contraction witness `ofLipschitz 1 0 3 0`, and `[1, 1, 1, 1]` convergence;
2. **Part 2 — Elementary Zero-Transcendence Unbounded `m = 2` Cycle Law (`3 ≤ a ≤ 501`) &
   `181x + 1` Ramanujan–Nagell Cycles (`[DK4]` + `[DL3]` + `[DM1]`)**:
   - Complete unbounded-`x₀` `2`-cycle classification over all `250` odd moduli `3 ≤ a ≤ 501`
     (`500` signs): ONLY `3x - 1: {5, 7}`, `5x + 1: {1, 3}`, `181x + 1: {27, 611}`, and
     `181x + 1: {35, 99}`, bridged cleanly to both `SyrMCycle` and `AxbMCycle`;
3. **Part 3 — Elementary Unbounded `m = 3` Completeness (`3 ≤ a ≤ 101`) & `3x ± 1` (`m = 3..7`)
   (`[DN1]`):
   - Across all `50` odd moduli `3 ≤ a ≤ 101` (`100` signs), `98/100` signs have ZERO primitive
     `3`-cycles anywhere in `ℕ` while `5x + 1` has ONLY `{13, 33, 83}` and `{17, 43, 27}`;
   - `3x + 1` has ZERO primitive `m`-cycles in `ℕ` for `3 ≤ m ≤ 7`, and `3x - 1` has ONLY
     `{17, 25, 37, 55, 41, 61, 91}` at `m = 7`;
4. **Part 4 — Master Capstone Theorem**:
   `hurwitz_half_int_fixed_points_and_elementary_unbounded_cycles_master`.
-/

@[expose] public section

namespace HurwitzHalfIntFixedPointsAndElementaryUnboundedCycles

/-!
===============================================================================
PART 1: COMPLETE 64-MULTIPLIER (128-MAP) HALF-INTEGER HURWITZ ATLAS (`[DC1]`)
===============================================================================
-/

section HalfIntHurwitzAtlas

open Hurwitz

/-- Construct a Hurwitz quaternion from doubled `(1, i, j, k)` coordinates `(A, B, C, D)`
of common parity: `((A - D)/2) + ((B - D)/2) i + ((C - D)/2) j + D ω`. -/
def fromDoubled (A B C D : ℤ) : Hurwitz :=
  ⟨(A - D) / 2, (B - D) / 2, (C - D) / 2, D⟩

/-- Canonical minimal-norm `16`-element coset system of `ℍ_H / 2ℍ_H`:
`1` zero + `12` norm-`1` units + `3` norm-`2` (`1+i, 1+j, 1+k`) representatives (`C_3`/`τ`-symmetric). -/
def hurwitz16Reps : List Hurwitz :=
  [⟨0, 0, 0, 0⟩,
   ⟨1, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨-1, -1, -1, 2⟩,
   ⟨0, 0, 0, 1⟩, ⟨1, 1, 1, -1⟩, ⟨0, 0, -1, 1⟩, ⟨1, 1, 0, -1⟩,
   ⟨0, -1, 0, 1⟩, ⟨1, 0, 1, -1⟩, ⟨0, -1, -1, 1⟩, ⟨1, 0, 0, -1⟩,
   ⟨1, 1, 0, 0⟩, ⟨1, 0, 1, 0⟩, ⟨0, -1, -1, 2⟩]

theorem hurwitz16Reps_profile :
    hurwitz16Reps.Nodup ∧ hurwitz16Reps.length = 16 ∧
    (hurwitz16Reps.filter (fun r => decide (r.norm = 0))).length = 1 ∧
    (hurwitz16Reps.filter (fun r => decide (r.norm = 1))).length = 12 ∧
    (hurwitz16Reps.filter (fun r => decide (r.norm = 2))).length = 3 := by
  decide

def hurwitzMod2RepRaw (a b c d : ℤ) : Hurwitz :=
  match a, b, c, d with
  | 0, 0, 0, 0 => ⟨0, 0, 0, 0⟩
  | 1, 0, 0, 0 => ⟨1, 0, 0, 0⟩
  | 0, 1, 0, 0 => ⟨0, 1, 0, 0⟩
  | 0, 0, 1, 0 => ⟨0, 0, 1, 0⟩
  | 1, 1, 1, 0 => ⟨-1, -1, -1, 2⟩
  | 0, 0, 0, 1 => ⟨0, 0, 0, 1⟩
  | 1, 1, 1, 1 => ⟨1, 1, 1, -1⟩
  | 0, 0, 1, 1 => ⟨0, 0, -1, 1⟩
  | 1, 1, 0, 1 => ⟨1, 1, 0, -1⟩
  | 0, 1, 0, 1 => ⟨0, -1, 0, 1⟩
  | 1, 0, 1, 1 => ⟨1, 0, 1, -1⟩
  | 0, 1, 1, 1 => ⟨0, -1, -1, 1⟩
  | 1, 0, 0, 1 => ⟨1, 0, 0, -1⟩
  | 1, 1, 0, 0 => ⟨1, 1, 0, 0⟩
  | 1, 0, 1, 0 => ⟨1, 0, 1, 0⟩
  | _, _, _, _ => ⟨0, -1, -1, 2⟩

/-- Minimal-norm representative `r ∈ hurwitz16Reps` with `2 ∣ (q + r)`. -/
def hurwitzMod2Rep (q : Hurwitz) : Hurwitz :=
  hurwitzMod2RepRaw (q.a % 2) (q.b % 2) (q.c % 2) (q.d % 2)

theorem hurwitzMod2Rep_mem (q : Hurwitz) : hurwitzMod2Rep q ∈ hurwitz16Reps := by
  unfold hurwitzMod2Rep
  rcases Int.emod_two_eq_zero_or_one q.a with ha | ha <;>
    rcases Int.emod_two_eq_zero_or_one q.b with hb | hb <;>
    rcases Int.emod_two_eq_zero_or_one q.c with hc | hc <;>
    rcases Int.emod_two_eq_zero_or_one q.d with hd | hd <;>
    rw [ha, hb, hc, hd] <;> decide

theorem hurwitzMod2Rep_norm_le_two (q : Hurwitz) : (hurwitzMod2Rep q).norm ≤ 2 := by
  have hm := hurwitzMod2Rep_mem q
  have hall : hurwitz16Reps.all (fun r => decide (r.norm ≤ 2)) = true := by decide
  exact decide_eq_true_eq.mp (List.all_eq_true.mp hall _ hm)

theorem hurwitzMod2Rep_add_even (q : Hurwitz) :
    2 ∣ (q + hurwitzMod2Rep q).a ∧ 2 ∣ (q + hurwitzMod2Rep q).b ∧
    2 ∣ (q + hurwitzMod2Rep q).c ∧ 2 ∣ (q + hurwitzMod2Rep q).d := by
  unfold hurwitzMod2Rep
  rcases Int.emod_two_eq_zero_or_one q.a with ha | ha <;>
    rcases Int.emod_two_eq_zero_or_one q.b with hb | hb <;>
    rcases Int.emod_two_eq_zero_or_one q.c with hc | hc <;>
    rcases Int.emod_two_eq_zero_or_one q.d with hd | hd <;>
    rw [ha, hb, hc, hd] <;>
    simp only [hurwitzMod2RepRaw, add_a, add_b, add_c, add_d] <;>
    exact ⟨Int.dvd_of_emod_eq_zero (by omega), Int.dvd_of_emod_eq_zero (by omega),
      Int.dvd_of_emod_eq_zero (by omega), Int.dvd_of_emod_eq_zero (by omega)⟩

theorem hurwitzMod2Rep_unique {q r : Hurwitz} (hr : r ∈ hurwitz16Reps)
    (he : 2 ∣ (q + r).a ∧ 2 ∣ (q + r).b ∧ 2 ∣ (q + r).c ∧ 2 ∣ (q + r).d) :
    hurwitzMod2Rep q = r := by
  have he0 := hurwitzMod2Rep_add_even q
  set r0 := hurwitzMod2Rep q
  have hmod : r0.a % 2 = r.a % 2 ∧ r0.b % 2 = r.b % 2 ∧ r0.c % 2 = r.c % 2 ∧ r0.d % 2 = r.d % 2 := by
    rcases he0 with ⟨⟨a0, ha0⟩, ⟨b0, hb0⟩, ⟨c0, hc0⟩, ⟨d0, hd0⟩⟩
    rcases he with ⟨⟨a1, ha1⟩, ⟨b1, hb1⟩, ⟨c1, hc1⟩, ⟨d1, hd1⟩⟩
    simp only [add_a, add_b, add_c, add_d] at ha0 hb0 hc0 hd0 ha1 hb1 hc1 hd1
    exact ⟨by omega, by omega, by omega, by omega⟩
  have hun : hurwitz16Reps.all (fun x => hurwitz16Reps.all (fun y =>
      !(x.a % 2 == y.a % 2 && x.b % 2 == y.b % 2 && x.c % 2 == y.c % 2 && x.d % 2 == y.d % 2) ||
        x == y)) = true := by decide
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp hun r0 (hurwitzMod2Rep_mem q)) r hr
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    beq_eq_false_iff_ne, beq_iff_eq, ne_eq] at h1
  rcases h1 with (((h | h) | h) | h) | h
  · exact absurd hmod.1 h
  · exact absurd hmod.2.1 h
  · exact absurd hmod.2.2.1 h
  · exact absurd hmod.2.2.2 h
  · exact h

/-- Exact quotient by `2` in `ℍ_H`. -/
def hurwitzHalf (q : Hurwitz) : Hurwitz := ⟨q.a / 2, q.b / 2, q.c / 2, q.d / 2⟩

lemma two_mul_hurwitzHalf {q : Hurwitz} (he : 2 ∣ q.a ∧ 2 ∣ q.b ∧ 2 ∣ q.c ∧ 2 ∣ q.d) :
    (2 : Hurwitz) * hurwitzHalf q = q := by
  rw [two_mul]
  rcases he with ⟨⟨a', ha⟩, ⟨b', hb⟩, ⟨c', hc⟩, ⟨d', hd⟩⟩
  change (⟨(hurwitzHalf q).a + (hurwitzHalf q).a, (hurwitzHalf q).b + (hurwitzHalf q).b,
    (hurwitzHalf q).c + (hurwitzHalf q).c, (hurwitzHalf q).d + (hurwitzHalf q).d⟩ : Hurwitz) = q
  cases q; ext <;> dsimp only [hurwitzHalf] at * <;> omega

lemma four_mul_norm_hurwitzHalf {q : Hurwitz} (he : 2 ∣ q.a ∧ 2 ∣ q.b ∧ 2 ∣ q.c ∧ 2 ∣ q.d) :
    4 * (hurwitzHalf q).norm = q.norm := by
  have h2 := two_mul_hurwitzHalf he
  have hn := congrArg Hurwitz.norm h2
  rw [Hurwitz.norm_mul] at hn
  have hn2 : (2 : Hurwitz).norm = 4 := by decide
  rw [hn2] at hn
  exact hn

/-- Left `π = 2` Hurwitz Collatz map `T_{u, L}^{(2)}`. -/
def hurwitz2StepL (u q : Hurwitz) : Hurwitz :=
  if 2 ∣ q.a ∧ 2 ∣ q.b ∧ 2 ∣ q.c ∧ 2 ∣ q.d then hurwitzHalf q
  else hurwitzHalf (u * q + hurwitzMod2Rep (u * q))

/-- Right `π = 2` Hurwitz Collatz map `T_{u, R}^{(2)}`. -/
def hurwitz2StepR (u q : Hurwitz) : Hurwitz :=
  if 2 ∣ q.a ∧ 2 ∣ q.b ∧ 2 ∣ q.c ∧ 2 ∣ q.d then hurwitzHalf q
  else hurwitzHalf (q * u + hurwitzMod2Rep (q * u))

private lemma hurwitz2Step_norm_mul_four_odd {p : Hurwitz} (s : Hurwitz)
    (hs : s = hurwitzHalf (p + hurwitzMod2Rep p)) :
    4 * s.norm = (p + hurwitzMod2Rep p).norm := by
  rw [hs]
  exact four_mul_norm_hurwitzHalf (hurwitzMod2Rep_add_even p)

/-- **Sharp `N(u) = 3` Contraction (`28 ≤ q.norm`) and `{N ≤ 27}` Invariance**. -/
theorem hurwitz2Step_norm3_contraction_box27 {u q : Hurwitz} (hu : u.norm = 3) :
    (28 ≤ q.norm → (hurwitz2StepL u q).norm < q.norm ∧ (hurwitz2StepR u q).norm < q.norm) ∧
    (q.norm ≤ 27 → (hurwitz2StepL u q).norm ≤ 27 ∧ (hurwitz2StepR u q).norm ≤ 27) := by
  have one_side : ∀ (p : Hurwitz) (s : Hurwitz),
      p.norm = 3 * q.norm →
      s = hurwitzHalf (p + hurwitzMod2Rep p) →
      (28 ≤ q.norm → s.norm < q.norm) ∧ (q.norm ≤ 27 → s.norm ≤ 27) := by
    intro p s hp_norm hs
    have h4s := hurwitz2Step_norm_mul_four_odd s hs
    have hcs := normZ_add_cauchy_schwarz p (hurwitzMod2Rep p)
    have hr2 : (hurwitzMod2Rep p).norm ≤ 2 := hurwitzMod2Rep_norm_le_two p
    have hpr_cast : ((p + hurwitzMod2Rep p).norm : ℤ) = (p + hurwitzMod2Rep p).normZ := norm_cast _
    have hp_cast : (p.norm : ℤ) = p.normZ := norm_cast _
    have hr_cast : ((hurwitzMod2Rep p).norm : ℤ) = (hurwitzMod2Rep p).normZ := norm_cast _
    have hs_cast : (s.norm : ℤ) = s.normZ := norm_cast _
    have hq_cast : (q.norm : ℤ) = q.normZ := norm_cast _
    have hpZ : p.normZ = 3 * q.normZ := by omega
    have hrZ : (hurwitzMod2Rep p).normZ ≤ 2 := by omega
    have hr0 : 0 ≤ (hurwitzMod2Rep p).normZ := normZ_nonneg _
    have hq0 : 0 ≤ q.normZ := normZ_nonneg _
    have h4sZ : 4 * (s.norm : ℤ) = (p + hurwitzMod2Rep p).normZ := by omega
    constructor
    · intro hq28
      by_contra hge
      have hgeZ : (q.norm : ℤ) ≤ (s.norm : ℤ) := by omega
      have hdiff_ge : q.normZ - 2 ≤ (p + hurwitzMod2Rep p).normZ - p.normZ - (hurwitzMod2Rep p).normZ := by
        linarith only [h4sZ, hpZ, hrZ, hq_cast, hgeZ]
      have hdiff_nn : 0 ≤ q.normZ - 2 := by omega
      have hsq1 : (q.normZ - 2) ^ 2 ≤ ((p + hurwitzMod2Rep p).normZ - p.normZ - (hurwitzMod2Rep p).normZ) ^ 2 := by
        nlinarith only [hdiff_ge, hdiff_nn]
      have hbound : 4 * p.normZ * (hurwitzMod2Rep p).normZ ≤ 24 * q.normZ := by
        rw [hpZ]; nlinarith only [hrZ, hq0]
      nlinarith only [hsq1, hcs, hbound, hq28, hq_cast]
    · intro hq27
      have hqZ27 : q.normZ ≤ 27 := by omega
      have hsum_le : (p + hurwitzMod2Rep p).normZ ≤ 3 * q.normZ + 2 +
          ((p + hurwitzMod2Rep p).normZ - p.normZ - (hurwitzMod2Rep p).normZ) := by
        linarith only [hpZ, hrZ]
      have hcs2 : ((p + hurwitzMod2Rep p).normZ - p.normZ - (hurwitzMod2Rep p).normZ) ^ 2 ≤ 648 := by
        have h1 : 4 * p.normZ * (hurwitzMod2Rep p).normZ ≤ 4 * (3 * 27) * 2 := by
          rw [hpZ]; nlinarith only [hq0, hqZ27, hr0, hrZ]
        linarith only [hcs, h1]
      have hdiff_lt : (p + hurwitzMod2Rep p).normZ - p.normZ - (hurwitzMod2Rep p).normZ ≤ 25 := by
        nlinarith only [hcs2]
      have : 4 * (s.norm : ℤ) ≤ 108 := by linarith only [h4sZ, hsum_le, hqZ27, hdiff_lt]
      omega
  have hL_norm : (u * q).norm = 3 * q.norm := by rw [Hurwitz.norm_mul, hu]
  have hR_norm : (q * u).norm = 3 * q.norm := by rw [Hurwitz.norm_mul, hu, mul_comm]
  constructor
  · intro h28
    by_cases he : 2 ∣ q.a ∧ 2 ∣ q.b ∧ 2 ∣ q.c ∧ 2 ∣ q.d
    · have hev : hurwitz2StepL u q = hurwitzHalf q ∧ hurwitz2StepR u q = hurwitzHalf q := by
        simp only [hurwitz2StepL, hurwitz2StepR, he, and_self, ↓reduceIte]
      have h4 := four_mul_norm_hurwitzHalf he
      rw [hev.1, hev.2]; omega
    · simp only [hurwitz2StepL, hurwitz2StepR, he, ↓reduceIte]
      exact ⟨(one_side (u * q) _ hL_norm rfl).1 h28, (one_side (q * u) _ hR_norm rfl).1 h28⟩
  · intro h27
    by_cases he : 2 ∣ q.a ∧ 2 ∣ q.b ∧ 2 ∣ q.c ∧ 2 ∣ q.d
    · have hev : hurwitz2StepL u q = hurwitzHalf q ∧ hurwitz2StepR u q = hurwitzHalf q := by
        simp only [hurwitz2StepL, hurwitz2StepR, he, and_self, ↓reduceIte]
      have h4 := four_mul_norm_hurwitzHalf he
      rw [hev.1, hev.2]; omega
    · simp only [hurwitz2StepL, hurwitz2StepR, he, ↓reduceIte]
      exact ⟨(one_side (u * q) _ hL_norm rfl).2 h27, (one_side (q * u) _ hR_norm rfl).2 h27⟩

/-- All `8` real-`(+3)` half-integer multipliers `(+3 ± i ± j ± k) / 2`. -/
def halfIntRealPos8 : List Hurwitz :=
  [(-1, -1, -1), (-1, -1, 1), (-1, 1, -1), (-1, 1, 1),
   (1, -1, -1), (1, -1, 1), (1, 1, -1), (1, 1, 1)].map fun t => fromDoubled 3 t.1 t.2.1 t.2.2

/-- All `8` real-`(-3)` half-integer multipliers `(-3 ± i ± j ± k) / 2`. -/
def halfIntRealNeg8 : List Hurwitz :=
  [(-1, -1, -1), (-1, -1, 1), (-1, 1, -1), (-1, 1, 1),
   (1, -1, -1), (1, -1, 1), (1, 1, -1), (1, 1, 1)].map fun t => fromDoubled (-3) t.1 t.2.1 t.2.2

/-- All `16` imaginary-`i` (`(±1, ±3, ±1, ±1) / 2`) generators under `C_3`. -/
def halfIntImagI16 : List Hurwitz :=
  ([3, -3].flatMap fun s3 =>
    [1, -1].flatMap fun sa =>
      [1, -1].flatMap fun sc =>
        [1, -1].map fun sd => fromDoubled sa s3 sc sd)

/-- `C_3` automorphism permuting imaginary units `i ↦ j ↦ k ↦ i`. -/
def cycSig (q : Hurwitz) : Hurwitz :=
  ⟨q.a - q.c, -q.c, q.b - q.c, 2 * q.c + q.d⟩

/-- Anti-automorphism `τ_{ab}` swapping `i ↔ j` and fixing `k`. -/
def swapIJ (q : Hurwitz) : Hurwitz :=
  ⟨q.a, q.c, q.b, q.d⟩

/-- All `48` imaginary-`(±3)` half-integer multipliers (generated by `C_3` from `halfIntImagI16`). -/
def halfIntImag3List48 : List Hurwitz :=
  halfIntImagI16.flatMap fun u => [u, cycSig u, cycSig (cycSig u)]

/-- All `64` non-Lipschitz half-integer `N(u) = 3` Hurwitz multipliers. -/
def halfIntN3List64 : List Hurwitz :=
  halfIntRealPos8 ++ halfIntRealNeg8 ++ halfIntImag3List48

theorem halfIntN3List64_profile :
    halfIntN3List64.Nodup ∧ halfIntN3List64.length = 64 ∧
    halfIntRealPos8.length = 8 ∧ halfIntRealNeg8.length = 8 ∧ halfIntImag3List48.length = 48 ∧
    (∀ u ∈ halfIntN3List64, u.norm = 3 ∧ ¬ u.IsLipschitz) := by
  have h1 : (halfIntN3List64.Nodup ∧ halfIntN3List64.length = 64 ∧
      halfIntRealPos8.length = 8 ∧ halfIntRealNeg8.length = 8 ∧ halfIntImag3List48.length = 48) := by decide
  have hall : halfIntN3List64.all (fun u => decide (u.norm = 3) && decide (u.d % 2 ≠ 0)) = true := by decide
  refine ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2, fun u hu => ?_⟩
  have hp := Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hall u hu)
  refine ⟨decide_eq_true_eq.mp hp.1, ?_⟩
  intro hl
  rcases hl with ⟨k, hk⟩
  have hd := decide_eq_true_eq.mp hp.2
  omega

/-- **Algebraic `[1]*16` Fixed-Point Theorem (`[DC1]`)**:
For EVERY `u = (+3 ± i ± j ± k) / 2 ∈ halfIntRealPos8`, `(2 - u)` is a Hurwitz unit (`norm = 1`),
and the fixed points of `hurwitz2StepL u` (resp. `hurwitz2StepR u`) in ALL of `ℍ_H` are EXACTLY the
`16` distinct elements `(2 - u).conj * r` (resp. `r * (2 - u).conj`) for `r ∈ hurwitz16Reps`, all
of norm `≤ 2`! -/
theorem realPos8_fixed_points_exact {u : Hurwitz} (hu : u ∈ halfIntRealPos8) :
    (2 - u).norm = 1 ∧
    let fpsL := hurwitz16Reps.map (fun r => (2 - u).conj * r)
    let fpsR := hurwitz16Reps.map (fun r => r * (2 - u).conj)
    fpsL.Nodup ∧ fpsL.length = 16 ∧
    fpsR.Nodup ∧ fpsR.length = 16 ∧
    (∀ q ∈ fpsL, q.norm ≤ 2 ∧ hurwitz2StepL u q = q) ∧
    (∀ q ∈ fpsR, q.norm ≤ 2 ∧ hurwitz2StepR u q = q) ∧
    (∀ q : Hurwitz, hurwitz2StepL u q = q ↔ q ∈ fpsL) ∧
    (∀ q : Hurwitz, hurwitz2StepR u q = q ↔ q ∈ fpsR) := by
  have hu_unit : (2 - u).norm = 1 := by
    have hall : halfIntRealPos8.all (fun x => decide ((2 - x).norm = 1)) = true := by decide
    exact decide_eq_true_eq.mp (List.all_eq_true.mp hall u hu)
  have hu_cast : (2 - u).normZ = 1 := by rw [← Hurwitz.norm_cast, hu_unit]; rfl
  have hunitL : (2 - u).conj * (2 - u) = 1 := by
    rw [Hurwitz.conj_mul_self, hu_cast]; rfl
  have hunitR : (2 - u) * (2 - u).conj = 1 := by
    rw [Hurwitz.mul_conj, hu_cast]; rfl
  have hconj_norm : (2 - u).conj.norm = 1 := by rw [Hurwitz.norm_conj, hu_unit]
  have h2u_def : u = 2 - (2 - u) := by abel
  have hmulL_inj : Function.Injective (fun r : Hurwitz => (2 - u).conj * r) := by
    intro r₁ r₂ heq
    have h := congrArg (fun x => (2 - u) * x) heq
    dsimp only at h
    rw [← mul_assoc, ← mul_assoc, hunitR, one_mul, one_mul] at h
    exact h
  have hmulR_inj : Function.Injective (fun r : Hurwitz => r * (2 - u).conj) := by
    intro r₁ r₂ heq
    have h := congrArg (fun x => x * (2 - u)) heq
    dsimp only at h
    rw [mul_assoc, mul_assoc, hunitL, mul_one, mul_one] at h
    exact h
  have hL_fix : ∀ r ∈ hurwitz16Reps,
      ((2 - u).conj * r).norm ≤ 2 ∧ hurwitz2StepL u ((2 - u).conj * r) = (2 - u).conj * r := by
    intro r hr
    set q := (2 - u).conj * r
    have hqn : q.norm = r.norm := by rw [Hurwitz.norm_mul, hconj_norm, one_mul]
    have hrn : r.norm ≤ 2 := by
      have hall : hurwitz16Reps.all (fun x => decide (x.norm ≤ 2)) = true := by decide
      exact decide_eq_true_eq.mp (List.all_eq_true.mp hall r hr)
    refine ⟨by omega, ?_⟩
    by_cases hr0 : r = 0
    · subst hr0
      have hq0 : q = 0 := by simp [q]
      rw [hq0]
      have h0dvd : (2 : ℤ) ∣ 0 := ⟨0, rfl⟩
      simp [hurwitz2StepL, h0dvd, hurwitzHalf]; rfl
    · have hrn_pos : 1 ≤ r.norm := by
        have hne : r.norm ≠ 0 := fun h0 => hr0 ((Hurwitz.norm_eq_zero_iff r).mp h0)
        omega
      have hnot_even : ¬ (2 ∣ q.a ∧ 2 ∣ q.b ∧ 2 ∣ q.c ∧ 2 ∣ q.d) := by
        intro he
        have h4 := four_mul_norm_hurwitzHalf he
        omega
      have huq_add : u * q + r = 2 * q := by
        have h2u : u = 2 - (2 - u) := by abel
        calc u * q + r
            = (2 - (2 - u)) * q + r := by conv_lhs => rw [h2u]
          _ = 2 * q - (2 - u) * ((2 - u).conj * r) + r := by rw [sub_mul]
          _ = 2 * q - ((2 - u) * (2 - u).conj) * r + r := by rw [mul_assoc]
          _ = 2 * q := by rw [hunitR, one_mul]; abel
      have hdvd : 2 ∣ (u * q + r).a ∧ 2 ∣ (u * q + r).b ∧
          2 ∣ (u * q + r).c ∧ 2 ∣ (u * q + r).d := by
        rw [huq_add, two_mul]
        exact ⟨⟨q.a, by simp; ring⟩, ⟨q.b, by simp; ring⟩, ⟨q.c, by simp; ring⟩, ⟨q.d, by simp; ring⟩⟩
      have hrep : hurwitzMod2Rep (u * q) = r := hurwitzMod2Rep_unique hr hdvd
      simp only [hurwitz2StepL, hnot_even, ↓reduceIte, hrep, huq_add]
      have hhalf2 : ∀ z : Hurwitz, hurwitzHalf (2 * z) = z := by
        intro z
        rw [two_mul]
        cases z; ext <;> simp [hurwitzHalf] <;> omega
      exact hhalf2 q
  have hR_fix : ∀ r ∈ hurwitz16Reps,
      (r * (2 - u).conj).norm ≤ 2 ∧ hurwitz2StepR u (r * (2 - u).conj) = r * (2 - u).conj := by
    intro r hr
    set q := r * (2 - u).conj
    have hqn : q.norm = r.norm := by rw [Hurwitz.norm_mul, hconj_norm, mul_one]
    have hrn : r.norm ≤ 2 := by
      have hall : hurwitz16Reps.all (fun x => decide (x.norm ≤ 2)) = true := by decide
      exact decide_eq_true_eq.mp (List.all_eq_true.mp hall r hr)
    refine ⟨by omega, ?_⟩
    by_cases hr0 : r = 0
    · subst hr0
      have hq0 : q = 0 := by simp [q]
      rw [hq0]
      have h0dvd : (2 : ℤ) ∣ 0 := ⟨0, rfl⟩
      simp [hurwitz2StepR, h0dvd, hurwitzHalf]; rfl
    · have hrn_pos : 1 ≤ r.norm := by
        have hne : r.norm ≠ 0 := fun h0 => hr0 ((Hurwitz.norm_eq_zero_iff r).mp h0)
        omega
      have hnot_even : ¬ (2 ∣ q.a ∧ 2 ∣ q.b ∧ 2 ∣ q.c ∧ 2 ∣ q.d) := by
        intro he
        have h4 := four_mul_norm_hurwitzHalf he
        omega
      have hqu_add : q * u + r = 2 * q := by
        have h2u : u = 2 - (2 - u) := by abel
        have hcomm2 : q * (2 : Hurwitz) = (2 : Hurwitz) * q := by
          have h2eq : (2 : Hurwitz) = ⟨2, 0, 0, 0⟩ := rfl
          cases q; rw [h2eq]; ext <;> simp <;> ring
        calc q * u + r
            = q * (2 - (2 - u)) + r := by conv_lhs => rw [h2u]
          _ = q * (2 : Hurwitz) - (r * (2 - u).conj) * (2 - u) + r := by rw [mul_sub]
          _ = 2 * q - r * ((2 - u).conj * (2 - u)) + r := by rw [hcomm2, mul_assoc]
          _ = 2 * q := by rw [hunitL, mul_one]; abel
      have hdvd : 2 ∣ (q * u + r).a ∧ 2 ∣ (q * u + r).b ∧
          2 ∣ (q * u + r).c ∧ 2 ∣ (q * u + r).d := by
        rw [hqu_add, two_mul]
        exact ⟨⟨q.a, by simp; ring⟩, ⟨q.b, by simp; ring⟩, ⟨q.c, by simp; ring⟩, ⟨q.d, by simp; ring⟩⟩
      have hrep : hurwitzMod2Rep (q * u) = r := hurwitzMod2Rep_unique hr hdvd
      simp only [hurwitz2StepR, hnot_even, ↓reduceIte, hrep, hqu_add]
      have hhalf2 : ∀ z : Hurwitz, hurwitzHalf (2 * z) = z := by
        intro z
        rw [two_mul]
        cases z; ext <;> simp [hurwitzHalf] <;> omega
      exact hhalf2 q
  refine ⟨hu_unit,
    hurwitz16Reps_profile.1.map hmulL_inj, by simp [hurwitz16Reps_profile.2.1],
    hurwitz16Reps_profile.1.map hmulR_inj, by simp [hurwitz16Reps_profile.2.1], ?_, ?_, ?_, ?_⟩
  · intro q hq
    rcases List.mem_map.mp hq with ⟨r, hr, rfl⟩
    exact hL_fix r hr
  · intro q hq
    rcases List.mem_map.mp hq with ⟨r, hr, rfl⟩
    exact hR_fix r hr
  · intro q
    constructor
    · intro hfix
      by_cases he : 2 ∣ q.a ∧ 2 ∣ q.b ∧ 2 ∣ q.c ∧ 2 ∣ q.d
      · have hfix' : hurwitzHalf q = q := by simpa [hurwitz2StepL, he] using hfix
        have h2 := two_mul_hurwitzHalf he
        rw [hfix'] at h2
        have hq0 : q = 0 := by
          have h2eq : (2 : Hurwitz) = ⟨2, 0, 0, 0⟩ := rfl
          rw [h2eq] at h2
          cases q
          have h' := Hurwitz.ext_iff.mp h2
          simp only [Hurwitz.mul_a, Hurwitz.mul_b, Hurwitz.mul_c, Hurwitz.mul_d] at h'
          ext <;> simp <;> omega
        subst hq0
        exact List.mem_map.mpr ⟨0, by decide, by simp⟩
      · simp only [hurwitz2StepL, he, ↓reduceIte] at hfix
        set r := hurwitzMod2Rep (u * q)
        have h2 := two_mul_hurwitzHalf (hurwitzMod2Rep_add_even (u * q))
        rw [hfix] at h2
        have hdiff : (2 - u) * q = r := by
          calc (2 - u) * q = (2 : Hurwitz) * q - u * q := sub_mul (2 : Hurwitz) u q
            _ = (u * q + r) - u * q := by rw [h2]
            _ = r := by abel
        have hq_eq : q = (2 - u).conj * r := by
          calc q = 1 * q := (one_mul q).symm
            _ = ((2 - u).conj * (2 - u)) * q := by rw [hunitL]
            _ = (2 - u).conj * ((2 - u) * q) := mul_assoc _ _ _
            _ = (2 - u).conj * r := by rw [hdiff]
        exact List.mem_map.mpr ⟨r, hurwitzMod2Rep_mem _, hq_eq.symm⟩
    · intro hq
      rcases List.mem_map.mp hq with ⟨r, hr, rfl⟩
      exact (hL_fix r hr).2
  · intro q
    constructor
    · intro hfix
      by_cases he : 2 ∣ q.a ∧ 2 ∣ q.b ∧ 2 ∣ q.c ∧ 2 ∣ q.d
      · have hfix' : hurwitzHalf q = q := by simpa [hurwitz2StepR, he] using hfix
        have h2 := two_mul_hurwitzHalf he
        rw [hfix'] at h2
        have hq0 : q = 0 := by
          have h2eq : (2 : Hurwitz) = ⟨2, 0, 0, 0⟩ := rfl
          rw [h2eq] at h2
          cases q
          have h' := Hurwitz.ext_iff.mp h2
          simp only [Hurwitz.mul_a, Hurwitz.mul_b, Hurwitz.mul_c, Hurwitz.mul_d] at h'
          ext <;> simp <;> omega
        subst hq0
        exact List.mem_map.mpr ⟨0, by decide, by simp⟩
      · simp only [hurwitz2StepR, he, ↓reduceIte] at hfix
        set r := hurwitzMod2Rep (q * u)
        have h2 := two_mul_hurwitzHalf (hurwitzMod2Rep_add_even (q * u))
        rw [hfix] at h2
        have hcomm2 : q * (2 : Hurwitz) = (2 : Hurwitz) * q := by
          have h2eq : (2 : Hurwitz) = ⟨2, 0, 0, 0⟩ := rfl
          cases q; rw [h2eq]; ext <;> simp <;> ring
        have hdiff : q * (2 - u) = r := by
          calc q * (2 - u) = q * (2 : Hurwitz) - q * u := mul_sub q (2 : Hurwitz) u
            _ = (2 : Hurwitz) * q - q * u := by rw [hcomm2]
            _ = (q * u + r) - q * u := by rw [h2]
            _ = r := by abel
        have hq_eq : q = r * (2 - u).conj := by
          calc q = q * 1 := (mul_one q).symm
            _ = q * ((2 - u) * (2 - u).conj) := by rw [hunitR]
            _ = (q * (2 - u)) * (2 - u).conj := (mul_assoc _ _ _).symm
            _ = r * (2 - u).conj := by rw [hdiff]
        exact List.mem_map.mpr ⟨r, hurwitzMod2Rep_mem _, hq_eq.symm⟩
    · intro hq
      rcases List.mem_map.mp hq with ⟨r, hr, rfl⟩
      exact (hR_fix r hr).2

private lemma cycSig_add (p q : Hurwitz) : cycSig (p + q) = cycSig p + cycSig q := by
  cases p; cases q; ext <;> simp [cycSig] <;> ring

private lemma cycSig_mul (p q : Hurwitz) : cycSig (p * q) = cycSig p * cycSig q := by
  cases p; cases q; ext <;> simp [cycSig] <;> ring

private lemma cycSig_pow3 (q : Hurwitz) : cycSig (cycSig (cycSig q)) = q := by
  cases q; ext <;> simp [cycSig] <;> omega

private lemma cycSig_inj : Function.Injective cycSig := by
  intro p q h
  have := congrArg (fun x => cycSig (cycSig x)) h
  rwa [cycSig_pow3, cycSig_pow3] at this

private lemma cycSig_norm (q : Hurwitz) : (cycSig q).norm = q.norm := by
  zify; rw [Hurwitz.norm_cast, Hurwitz.norm_cast]
  cases q; simp [cycSig, Hurwitz.normZ]; ring

private lemma cycSig_mod2Rep (q : Hurwitz) : cycSig (hurwitzMod2Rep q) = hurwitzMod2Rep (cycSig q) := by
  have he := hurwitzMod2Rep_add_even q
  have h16 : cycSig (hurwitzMod2Rep q) ∈ hurwitz16Reps := by
    have hall : hurwitz16Reps.all (fun r => decide (cycSig r ∈ hurwitz16Reps)) = true := by decide
    exact decide_eq_true_eq.mp (List.all_eq_true.mp hall _ (hurwitzMod2Rep_mem q))
  have hdvd : 2 ∣ (cycSig q + cycSig (hurwitzMod2Rep q)).a ∧
      2 ∣ (cycSig q + cycSig (hurwitzMod2Rep q)).b ∧
      2 ∣ (cycSig q + cycSig (hurwitzMod2Rep q)).c ∧
      2 ∣ (cycSig q + cycSig (hurwitzMod2Rep q)).d := by
    rw [← cycSig_add]
    rcases he with ⟨⟨a', ha⟩, ⟨b', hb⟩, ⟨c', hc⟩, ⟨d', hd⟩⟩
    exact ⟨⟨a' - c', by simp [cycSig, ha, hc]; ring⟩,
      ⟨-c', by simp [cycSig, hc]⟩,
      ⟨b' - c', by simp [cycSig, hb, hc]; ring⟩,
      ⟨2 * c' + d', by simp [cycSig, hc, hd]; ring⟩⟩
  exact (hurwitzMod2Rep_unique h16 hdvd).symm

private lemma cycSig_stepL (u q : Hurwitz) :
    cycSig (hurwitz2StepL u q) = hurwitz2StepL (cycSig u) (cycSig q) := by
  have he_iff : (2 ∣ q.a ∧ 2 ∣ q.b ∧ 2 ∣ q.c ∧ 2 ∣ q.d) ↔
      (2 ∣ (cycSig q).a ∧ 2 ∣ (cycSig q).b ∧ 2 ∣ (cycSig q).c ∧ 2 ∣ (cycSig q).d) := by
    constructor
    · rintro ⟨⟨a', ha⟩, ⟨b', hb⟩, ⟨c', hc⟩, ⟨d', hd⟩⟩
      exact ⟨⟨a' - c', by simp [cycSig, ha, hc]; ring⟩,
        ⟨-c', by simp [cycSig, hc]⟩,
        ⟨b' - c', by simp [cycSig, hb, hc]; ring⟩,
        ⟨2 * c' + d', by simp [cycSig, hc, hd]; ring⟩⟩
    · rintro ⟨⟨a', ha⟩, ⟨b', hb⟩, ⟨c', hc⟩, ⟨d', hd⟩⟩
      simp only [cycSig] at ha hb hc hd
      exact ⟨⟨a' - b', by omega⟩, ⟨c' - b', by omega⟩, ⟨-b', by omega⟩, ⟨d' + 2 * b', by omega⟩⟩
  have hhalf_cyc : ∀ z : Hurwitz, (2 ∣ z.a ∧ 2 ∣ z.b ∧ 2 ∣ z.c ∧ 2 ∣ z.d) →
      cycSig (hurwitzHalf z) = hurwitzHalf (cycSig z) := by
    rintro z ⟨⟨a', ha⟩, ⟨b', hb⟩, ⟨c', hc⟩, ⟨d', hd⟩⟩
    ext <;> simp [cycSig, hurwitzHalf, ha, hb, hc, hd] <;> omega
  by_cases he : 2 ∣ q.a ∧ 2 ∣ q.b ∧ 2 ∣ q.c ∧ 2 ∣ q.d
  · have he' := he_iff.mp he
    simp only [hurwitz2StepL, he, he']
    exact hhalf_cyc q he
  · have he' : ¬ (2 ∣ (cycSig q).a ∧ 2 ∣ (cycSig q).b ∧ 2 ∣ (cycSig q).c ∧ 2 ∣ (cycSig q).d) :=
      fun h => he (he_iff.mpr h)
    simp only [hurwitz2StepL, he, he', ↓reduceIte]
    rw [← cycSig_mul, ← cycSig_mod2Rep, ← cycSig_add]
    exact hhalf_cyc _ (hurwitzMod2Rep_add_even (u * q))

private lemma cycSig_iterate_stepL (u : Hurwitz) (k : ℕ) (q : Hurwitz) :
    cycSig ((hurwitz2StepL u)^[k] q) = (hurwitz2StepL (cycSig u))^[k] (cycSig q) := by
  induction k generalizing q with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', cycSig_stepL, ih]

private lemma swapIJ_add (p q : Hurwitz) : swapIJ (p + q) = swapIJ p + swapIJ q := by
  cases p; cases q; ext <;> simp [swapIJ]

private lemma swapIJ_mul (p q : Hurwitz) : swapIJ (p * q) = swapIJ q * swapIJ p := by
  cases p; cases q; ext <;> simp [swapIJ] <;> ring

private lemma swapIJ_invol (q : Hurwitz) : swapIJ (swapIJ q) = q := by
  cases q; rfl

private lemma swapIJ_inj : Function.Injective swapIJ := by
  intro p q h
  have := congrArg swapIJ h
  rwa [swapIJ_invol, swapIJ_invol] at this

private lemma swapIJ_norm (q : Hurwitz) : (swapIJ q).norm = q.norm := by
  zify; rw [Hurwitz.norm_cast, Hurwitz.norm_cast]
  cases q; simp [swapIJ, Hurwitz.normZ]; ring

private lemma swapIJ_mod2Rep (q : Hurwitz) : swapIJ (hurwitzMod2Rep q) = hurwitzMod2Rep (swapIJ q) := by
  have he := hurwitzMod2Rep_add_even q
  have h16 : swapIJ (hurwitzMod2Rep q) ∈ hurwitz16Reps := by
    have hall : hurwitz16Reps.all (fun r => decide (swapIJ r ∈ hurwitz16Reps)) = true := by decide
    exact decide_eq_true_eq.mp (List.all_eq_true.mp hall _ (hurwitzMod2Rep_mem q))
  have hdvd : 2 ∣ (swapIJ q + swapIJ (hurwitzMod2Rep q)).a ∧
      2 ∣ (swapIJ q + swapIJ (hurwitzMod2Rep q)).b ∧
      2 ∣ (swapIJ q + swapIJ (hurwitzMod2Rep q)).c ∧
      2 ∣ (swapIJ q + swapIJ (hurwitzMod2Rep q)).d := by
    rw [← swapIJ_add]
    rcases he with ⟨⟨a', ha⟩, ⟨b', hb⟩, ⟨c', hc⟩, ⟨d', hd⟩⟩
    exact ⟨⟨a', by simp [swapIJ, ha]⟩, ⟨c', by simp [swapIJ, hc]⟩,
      ⟨b', by simp [swapIJ, hb]⟩, ⟨d', by simp [swapIJ, hd]⟩⟩
  exact (hurwitzMod2Rep_unique h16 hdvd).symm

private lemma swapIJ_stepL (u q : Hurwitz) :
    swapIJ (hurwitz2StepL u q) = hurwitz2StepR (swapIJ u) (swapIJ q) := by
  have he_iff : (2 ∣ q.a ∧ 2 ∣ q.b ∧ 2 ∣ q.c ∧ 2 ∣ q.d) ↔
      (2 ∣ (swapIJ q).a ∧ 2 ∣ (swapIJ q).b ∧ 2 ∣ (swapIJ q).c ∧ 2 ∣ (swapIJ q).d) := by
    constructor <;> rintro ⟨ha, hb, hc, hd⟩ <;> exact ⟨ha, hc, hb, hd⟩
  have hhalf_sw : ∀ z : Hurwitz, (2 ∣ z.a ∧ 2 ∣ z.b ∧ 2 ∣ z.c ∧ 2 ∣ z.d) →
      swapIJ (hurwitzHalf z) = hurwitzHalf (swapIJ z) := by
    rintro z ⟨⟨a', ha⟩, ⟨b', hb⟩, ⟨c', hc⟩, ⟨d', hd⟩⟩
    ext <;> simp [swapIJ, hurwitzHalf, ha, hb, hc, hd]
  by_cases he : 2 ∣ q.a ∧ 2 ∣ q.b ∧ 2 ∣ q.c ∧ 2 ∣ q.d
  · have he' := he_iff.mp he
    simp only [hurwitz2StepL, hurwitz2StepR, he, he']
    exact hhalf_sw q he
  · have he' : ¬ (2 ∣ (swapIJ q).a ∧ 2 ∣ (swapIJ q).b ∧ 2 ∣ (swapIJ q).c ∧ 2 ∣ (swapIJ q).d) :=
      fun h => he (he_iff.mpr h)
    simp only [hurwitz2StepL, hurwitz2StepR, he, he']
    rw [← swapIJ_mul, ← swapIJ_mod2Rep, ← swapIJ_add]
    exact hhalf_sw _ (hurwitzMod2Rep_add_even (u * q))

private lemma swapIJ_iterate_stepL (u : Hurwitz) (k : ℕ) (q : Hurwitz) :
    swapIJ ((hurwitz2StepL u)^[k] q) = (hurwitz2StepR (swapIJ u))^[k] (swapIJ q) := by
  induction k generalizing q with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', swapIJ_stepL, ih]

/-! ### Exact Pure-`ℕ` Doubled-Coordinate Checker for All `24` Base Half-Integer Maps -/

def allLoop : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | k + 1, f => f k && allLoop k f

private lemma allLoop_eq_true (n : ℕ) (f : ℕ → Bool) :
    allLoop n f = true ↔ ∀ i : ℕ, i < n → f i = true := by
  induction n with
  | zero => simp [allLoop]
  | succ k ih =>
    simp only [allLoop, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨hk, hlt⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl
      · exact hlt i hi'
      · exact hk
    · intro h
      exact ⟨h k (Nat.lt_succ_self k), fun i hi => h i (Nat.lt_succ_of_lt hi)⟩

@[inline] def nrm4D (q0 q1 q2 q3 : ℕ) : ℕ :=
  let u0 := if 256 ≤ q0 then q0 - 256 else 256 - q0
  let u1 := if 256 ≤ q1 then q1 - 256 else 256 - q1
  let u2 := if 256 ≤ q2 then q2 - 256 else 256 - q2
  let u3 := if 256 ≤ q3 then q3 - 256 else 256 - q3
  u0 * u0 + u1 * u1 + u2 * u2 + u3 * u3

@[inline] def repDNat (q0 q1 q2 q3 : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let sh := if 2 ≤ q0 % 4 then 2 else 0
  let p0 := (q0 + sh) % 4
  let p1 := (q1 + sh) % 4
  let p2 := (q2 + sh) % 4
  let p3 := (q3 + sh) % 4
  if p0 == 0 then
    match p1, p2, p3 with
    | 0, 0, 0 => (256, 256, 256, 256)
    | 0, 0, _ => (256, 256, 256, 258)
    | 0, _, 0 => (256, 256, 258, 256)
    | 0, _, _ => (258, 258, 256, 256)
    | _, 0, 0 => (256, 258, 256, 256)
    | _, 0, _ => (258, 256, 258, 256)
    | _, _, 0 => (258, 256, 256, 258)
    | _, _, _ => (258, 256, 256, 256)
  else
    (257, 258 - p1, 258 - p2, 258 - p3)

@[inline] def sgD (pos is3 : Bool) (x : ℕ) : ℕ :=
  let t := if pos then x else 512 - x
  if is3 then 3 * t else t + 512

@[inline] def stepD (p0 t0 p1 t1 p2 t2 p3 t3 : Bool) (q0 q1 q2 q3 : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  if q0 % 2 == 0 && (q0 % 4 == q1 % 4) && (q1 % 4 == q2 % 4) && (q2 % 4 == q3 % 4) then
    (q0 / 2 + 128, q1 / 2 + 128, q2 / 2 + 128, q3 / 2 + 128)
  else
    let pr0 := (sgD p0 t0 q0 + sgD (!p1) t1 q1 + sgD (!p2) t2 q2 + sgD (!p3) t3 q3 - 1024) / 2
    let pr1 := (sgD p0 t0 q1 + sgD p1 t1 q0 + sgD p2 t2 q3 + sgD (!p3) t3 q2 - 1024) / 2
    let pr2 := (sgD p0 t0 q2 + sgD (!p1) t1 q3 + sgD p2 t2 q0 + sgD p3 t3 q1 - 1024) / 2
    let pr3 := (sgD p0 t0 q3 + sgD p1 t1 q2 + sgD (!p2) t2 q1 + sgD p3 t3 q0 - 1024) / 2
    let r := repDNat pr0 pr1 pr2 pr3
    ((pr0 + r.1 - 768) / 2, (pr1 + r.2.1 - 768) / 2, (pr2 + r.2.2.1 - 768) / 2, (pr3 + r.2.2.2 - 768) / 2)

def dropD (p0 t0 p1 t1 p2 t2 p3 t3 : Bool) (n0 : ℕ) : ℕ → ℕ × ℕ × ℕ × ℕ → Bool
  | 0, _ => false
  | k + 1, (q0, q1, q2, q3) =>
    let q := stepD p0 t0 p1 t1 p2 t2 p3 t3 q0 q1 q2 q3
    let nq := nrm4D q.1 q.2.1 q.2.2.1 q.2.2.2
    nq < n0 || nq ≤ 12 || dropD p0 t0 p1 t1 p2 t2 p3 t3 n0 k q

/-- Per-map parity-indexed `{N ≤ 27}` contraction verifier across all `d ∈ [246..266]`. -/
def checkMapBand (p0 t0 p1 t1 p2 t2 p3 t3 : Bool) (par : ℕ) : Bool :=
  allLoop 11 fun k3 =>
    let d := 246 + par + 2 * k3
    if 266 < d then true else
    let u3 := if 256 ≤ d then d - 256 else 256 - d
    let dd := u3 * u3
    if 108 < dd then true else
    allLoop 11 fun k0 =>
      let q0 := 246 + par + 2 * k0
      if 266 < q0 then true else
      let u0 := if 256 ≤ q0 then q0 - 256 else 256 - q0
      let aa := u0 * u0 + dd
      if 108 < aa then true else
      allLoop 11 fun k1 =>
        let q1 := 246 + par + 2 * k1
        if 266 < q1 then true else
        let u1 := if 256 ≤ q1 then q1 - 256 else 256 - q1
        let ab := aa + u1 * u1
        if 108 < ab then true else
        allLoop 11 fun k2 =>
          let q2 := 246 + par + 2 * k2
          if 266 < q2 then true else
          let u2 := if 256 ≤ q2 then q2 - 256 else 256 - q2
          let n0 := ab + u2 * u2
          if 108 < n0 || n0 ≤ 12 then true
          else if par == 0 && d % 4 == q0 % 4 && q0 % 4 == q1 % 4 && q1 % 4 == q2 % 4 then true
          else dropD p0 t0 p1 t1 p2 t2 p3 t3 n0 8 (q0, q1, q2, d)

private lemma band_rpos_ppp_0 : checkMapBand true  true  true  false true  false true  false 0 = true := rfl
private lemma band_rpos_ppp_1 : checkMapBand true  true  true  false true  false true  false 1 = true := rfl
private lemma band_rpos_ppm_0 : checkMapBand true  true  true  false true  false false false 0 = true := rfl
private lemma band_rpos_ppm_1 : checkMapBand true  true  true  false true  false false false 1 = true := rfl
private lemma band_rpos_pmm_0 : checkMapBand true  true  true  false false false false false 0 = true := rfl
private lemma band_rpos_pmm_1 : checkMapBand true  true  true  false false false false false 1 = true := rfl
private lemma band_rpos_mmm_0 : checkMapBand true  true  false false false false false false 0 = true := rfl
private lemma band_rpos_mmm_1 : checkMapBand true  true  false false false false false false 1 = true := rfl
private lemma band_rneg_ppp_0 : checkMapBand false true  true  false true  false true  false 0 = true := rfl
private lemma band_rneg_ppp_1 : checkMapBand false true  true  false true  false true  false 1 = true := rfl
private lemma band_rneg_ppm_0 : checkMapBand false true  true  false true  false false false 0 = true := rfl
private lemma band_rneg_ppm_1 : checkMapBand false true  true  false true  false false false 1 = true := rfl
private lemma band_rneg_pmm_0 : checkMapBand false true  true  false false false false false 0 = true := rfl
private lemma band_rneg_pmm_1 : checkMapBand false true  true  false false false false false 1 = true := rfl
private lemma band_rneg_mmm_0 : checkMapBand false true  false false false false false false 0 = true := rfl
private lemma band_rneg_mmm_1 : checkMapBand false true  false false false false false false 1 = true := rfl
private lemma band_i3_pppp_0 : checkMapBand true  false true  true  true  false true  false 0 = true := rfl
private lemma band_i3_pppp_1 : checkMapBand true  false true  true  true  false true  false 1 = true := rfl
private lemma band_i3_pppm_0 : checkMapBand true  false true  true  true  false false false 0 = true := rfl
private lemma band_i3_pppm_1 : checkMapBand true  false true  true  true  false false false 1 = true := rfl
private lemma band_i3_ppmp_0 : checkMapBand true  false true  true  false false true  false 0 = true := rfl
private lemma band_i3_ppmp_1 : checkMapBand true  false true  true  false false true  false 1 = true := rfl
private lemma band_i3_ppmm_0 : checkMapBand true  false true  true  false false false false 0 = true := rfl
private lemma band_i3_ppmm_1 : checkMapBand true  false true  true  false false false false 1 = true := rfl
private lemma band_i3_mppp_0 : checkMapBand false false true  true  true  false true  false 0 = true := rfl
private lemma band_i3_mppp_1 : checkMapBand false false true  true  true  false true  false 1 = true := rfl
private lemma band_i3_mppm_0 : checkMapBand false false true  true  true  false false false 0 = true := rfl
private lemma band_i3_mppm_1 : checkMapBand false false true  true  true  false false false 1 = true := rfl
private lemma band_i3_mpmp_0 : checkMapBand false false true  true  false false true  false 0 = true := rfl
private lemma band_i3_mpmp_1 : checkMapBand false false true  true  false false true  false 1 = true := rfl
private lemma band_i3_mpmm_0 : checkMapBand false false true  true  false false false false 0 = true := rfl
private lemma band_i3_mpmm_1 : checkMapBand false false true  true  false false false false 1 = true := rfl
private lemma band_i3_pmpp_0 : checkMapBand true  false false true  true  false true  false 0 = true := rfl
private lemma band_i3_pmpp_1 : checkMapBand true  false false true  true  false true  false 1 = true := rfl
private lemma band_i3_pmpm_0 : checkMapBand true  false false true  true  false false false 0 = true := rfl
private lemma band_i3_pmpm_1 : checkMapBand true  false false true  true  false false false 1 = true := rfl
private lemma band_i3_pmmp_0 : checkMapBand true  false false true  false false true  false 0 = true := rfl
private lemma band_i3_pmmp_1 : checkMapBand true  false false true  false false true  false 1 = true := rfl
private lemma band_i3_pmmm_0 : checkMapBand true  false false true  false false false false 0 = true := rfl
private lemma band_i3_pmmm_1 : checkMapBand true  false false true  false false false false 1 = true := rfl
private lemma band_i3_mmpp_0 : checkMapBand false false false true  true  false true  false 0 = true := rfl
private lemma band_i3_mmpp_1 : checkMapBand false false false true  true  false true  false 1 = true := rfl
private lemma band_i3_mmpm_0 : checkMapBand false false false true  true  false false false 0 = true := rfl
private lemma band_i3_mmpm_1 : checkMapBand false false false true  true  false false false 1 = true := rfl
private lemma band_i3_mmmp_0 : checkMapBand false false false true  false false true  false 0 = true := rfl
private lemma band_i3_mmmp_1 : checkMapBand false false false true  false false true  false 1 = true := rfl
private lemma band_i3_mmmm_0 : checkMapBand false false false true  false false false false 0 = true := rfl
private lemma band_i3_mmmm_1 : checkMapBand false false false true  false false false false 1 = true := rfl

private lemma box27_dbl_bounds {q : Hurwitz} (hq : q.norm ≤ 27) :
    -10 ≤ 2 * q.a + q.d ∧ 2 * q.a + q.d ≤ 10 ∧
    -10 ≤ 2 * q.b + q.d ∧ 2 * q.b + q.d ≤ 10 ∧
    -10 ≤ 2 * q.c + q.d ∧ 2 * q.c + q.d ≤ 10 ∧
    -10 ≤ q.d ∧ q.d ≤ 10 := by
  have h4 := four_mul_normZ q
  rw [← norm_cast] at h4
  have hz108 : (4 * q.norm : ℤ) ≤ 108 := by exact_mod_cast (show 4 * q.norm ≤ 108 by omega)
  have hd : -10 ≤ q.d ∧ q.d ≤ 10 := by
    constructor <;> nlinarith only [h4, hz108, sq_nonneg (2 * q.a + q.d), sq_nonneg (2 * q.b + q.d), sq_nonneg (2 * q.c + q.d)]
  have ha : -10 ≤ 2 * q.a + q.d ∧ 2 * q.a + q.d ≤ 10 := by
    constructor <;> nlinarith only [h4, hz108, sq_nonneg (2 * q.b + q.d), sq_nonneg (2 * q.c + q.d), sq_nonneg q.d]
  have hb : -10 ≤ 2 * q.b + q.d ∧ 2 * q.b + q.d ≤ 10 := by
    constructor <;> nlinarith only [h4, hz108, sq_nonneg (2 * q.a + q.d), sq_nonneg (2 * q.c + q.d), sq_nonneg q.d]
  have hc : -10 ≤ 2 * q.c + q.d ∧ 2 * q.c + q.d ≤ 10 := by
    constructor <;> nlinarith only [h4, hz108, sq_nonneg (2 * q.a + q.d), sq_nonneg (2 * q.b + q.d), sq_nonneg q.d]
  exact ⟨ha.1, ha.2, hb.1, hb.2, hc.1, hc.2, hd.1, hd.2⟩

def dblOfH (q : Hurwitz) : ℕ × ℕ × ℕ × ℕ :=
  ((2 * q.a + q.d + 256).toNat, (2 * q.b + q.d + 256).toNat,
   (2 * q.c + q.d + 256).toNat, (q.d + 256).toNat)

private lemma dblOfH_inj {p q : Hurwitz} (hp : p.norm ≤ 27) (hq : q.norm ≤ 27)
    (h : dblOfH p = dblOfH q) : p = q := by
  have hpB := box27_dbl_bounds hp
  have hqB := box27_dbl_bounds hq
  dsimp only [dblOfH] at h
  have h0 := congrArg Prod.fst h
  have h1 := congrArg (fun t => t.2.1) h
  have h2 := congrArg (fun t => t.2.2.1) h
  have h3 := congrArg (fun t => t.2.2.2) h
  cases p; cases q
  dsimp only at hpB hqB h0 h1 h2 h3
  ext <;> simp <;> omega

private lemma nrm4D_dblOfH {q : Hurwitz} (hq : q.norm ≤ 27) :
    nrm4D (dblOfH q).1 (dblOfH q).2.1 (dblOfH q).2.2.1 (dblOfH q).2.2.2 = 4 * q.norm := by
  rcases box27_dbl_bounds hq with ⟨h0a, h0b, h1a, h1b, h2a, h2b, h3a, h3b⟩
  have h4 := four_mul_normZ q
  have h4n : (4 * q.norm : ℤ) = (2 * q.a + q.d) ^ 2 + (2 * q.b + q.d) ^ 2 + (2 * q.c + q.d) ^ 2 + q.d ^ 2 := by
    rw [norm_cast]; omega
  dsimp only [nrm4D, dblOfH]
  have hsq : ∀ (x : ℤ), -10 ≤ x →
      let xN := (x + 256).toNat
      let u := if 256 ≤ xN then xN - 256 else 256 - xN
      (u * u : ℤ) = x ^ 2 := by
    intro x hx xN u
    have hxN : (xN : ℤ) = x + 256 := by dsimp only [xN]; omega
    by_cases hle : 256 ≤ xN
    · have hu : ((if 256 ≤ xN then xN - 256 else 256 - xN : ℕ) : ℤ) = x := by
        simp only [hle, ↓reduceIte]; omega
      change (u : ℤ) * (u : ℤ) = x ^ 2
      dsimp only [u]; rw [hu]; ring
    · have hu : ((if 256 ≤ xN then xN - 256 else 256 - xN : ℕ) : ℤ) = -x := by
        simp only [hle, ↓reduceIte]; omega
      change (u : ℤ) * (u : ℤ) = x ^ 2
      dsimp only [u]; rw [hu]; ring
  have e0 := hsq (2 * q.a + q.d) h0a
  have e1 := hsq (2 * q.b + q.d) h1a
  have e2 := hsq (2 * q.c + q.d) h2a
  have e3 := hsq q.d h3a
  zify at h4n e0 e1 e2 e3 ⊢
  linarith only [h4n, e0, e1, e2, e3]

private lemma sgD_int (pos is3 : Bool) {x : ℤ} {xN : ℕ} (hx : (xN : ℤ) = x + 256)
    (hxlo : -10 ≤ x) (hxhi : x ≤ 10) :
    (sgD pos is3 xN : ℤ) =
      768 + (if is3 then (if pos then 3 else -3) else (if pos then 1 else -1)) * x := by
  cases pos <;> cases is3 <;> simp [sgD] <;> omega

private lemma repDNat_32_check :
    allLoop 2 (fun da => allLoop 2 fun db => allLoop 2 fun dc => allLoop 2 fun dd => allLoop 2 fun kd2 =>
      let q0 := 256 + 2 * da + 2 * kd2 + dd
      let q1 := 256 + 2 * db + 2 * kd2 + dd
      let q2 := 256 + 2 * dc + 2 * kd2 + dd
      let q3 := 256 + 2 * kd2 + dd
      let r := hurwitzMod2RepRaw (da : ℤ) (db : ℤ) (dc : ℤ) (dd : ℤ)
      repDNat q0 q1 q2 q3 ==
        ((2 * r.a + r.d + 256).toNat, (2 * r.b + r.d + 256).toNat,
         (2 * r.c + r.d + 256).toNat, (r.d + 256).toNat)) = true := by
  decide

private lemma nat_mod2_eq {x y : ℕ} (h : ((x : ℤ) - (y : ℤ)) % 2 = 0) : x % 2 = y % 2 := by
  have hx := Nat.div_add_mod x 2
  have hy := Nat.div_add_mod y 2
  have hxm := Nat.mod_lt x (by decide : 0 < 2)
  have hym := Nat.mod_lt y (by decide : 0 < 2)
  omega

private lemma nat_mod4_eq {x y : ℕ} (h : ((x : ℤ) - (y : ℤ)) % 4 = 0) : x % 4 = y % 4 := by
  have hx := Nat.div_add_mod x 4
  have hy := Nat.div_add_mod y 4
  have hxm := Nat.mod_lt x (by decide : 0 < 4)
  have hym := Nat.mod_lt y (by decide : 0 < 4)
  omega

private lemma pr_of_1024 (sN : ℕ) (y : ℤ) (hS : (sN : ℤ) = 3072 + 2 * y) (hlb : -120 ≤ 2 * y) :
    (((sN - 1024) / 2 : ℕ) : ℤ) = y + 1024 := by
  have hge : 1024 ≤ sN := by omega
  omega

private lemma stepD_nat_div_eq (pr r : ℕ) (x1 x2 y1 y2 e1 e2 : ℤ)
    (hpr : (pr : ℤ) = 2 * x1 + x2 + 1024)
    (hr : (r : ℤ) = 2 * y1 + y2 + 256)
    (he1 : x1 + y1 = 2 * e1) (he2 : x2 + y2 = 2 * e2)
    (hb : -10 ≤ 2 * e1 + e2) :
    (pr + r - 768) / 2 = (2 * e1 + e2 + 256).toNat := by
  omega

private lemma stepD_nat_div_eq_d (pr r : ℕ) (x y e : ℤ)
    (hpr : (pr : ℤ) = x + 1024) (hr : (r : ℤ) = y + 256)
    (he : x + y = 2 * e) (hb : -10 ≤ e) :
    (pr + r - 768) / 2 = (e + 256).toNat := by
  omega

private lemma repDNat_sound (p : Hurwitz) (off : ℤ) (hoff : off = 256 ∨ off = 1024)
    (q0 q1 q2 q3 : ℕ)
    (hq0 : (q0 : ℤ) = 2 * p.a + p.d + off)
    (hq1 : (q1 : ℤ) = 2 * p.b + p.d + off)
    (hq2 : (q2 : ℤ) = 2 * p.c + p.d + off)
    (hq3 : (q3 : ℤ) = p.d + off) :
    repDNat q0 q1 q2 q3 = dblOfH (hurwitzMod2Rep p) := by
  have hmod_eq : ∀ x y : ℕ, x % 4 = y % 4 → x % 4 = y % 4 := fun _ _ h => h
  have ha_2 : p.a % 2 = 0 ∨ p.a % 2 = 1 := Int.emod_two_eq_zero_or_one p.a
  have hb_2 : p.b % 2 = 0 ∨ p.b % 2 = 1 := Int.emod_two_eq_zero_or_one p.b
  have hc_2 : p.c % 2 = 0 ∨ p.c % 2 = 1 := Int.emod_two_eq_zero_or_one p.c
  have hd_2 : p.d % 2 = 0 ∨ p.d % 2 = 1 := Int.emod_two_eq_zero_or_one p.d
  set da : ℕ := (p.a % 2).toNat
  set db : ℕ := (p.b % 2).toNat
  set dc : ℕ := (p.c % 2).toNat
  set dd : ℕ := (p.d % 2).toNat
  set kd2 : ℕ := ((p.d / 2) % 2).toNat
  have hda : da < 2 ∧ (da : ℤ) = p.a % 2 := by
    rcases ha_2 with h | h <;> exact ⟨by dsimp only [da]; omega, by dsimp only [da]; omega⟩
  have hdb : db < 2 ∧ (db : ℤ) = p.b % 2 := by
    rcases hb_2 with h | h <;> exact ⟨by dsimp only [db]; omega, by dsimp only [db]; omega⟩
  have hdc : dc < 2 ∧ (dc : ℤ) = p.c % 2 := by
    rcases hc_2 with h | h <;> exact ⟨by dsimp only [dc]; omega, by dsimp only [dc]; omega⟩
  have hdd : dd < 2 ∧ (dd : ℤ) = p.d % 2 := by
    rcases hd_2 with h | h <;> exact ⟨by dsimp only [dd]; omega, by dsimp only [dd]; omega⟩
  have hkd2_2 : (p.d / 2) % 2 = 0 ∨ (p.d / 2) % 2 = 1 := Int.emod_two_eq_zero_or_one (p.d / 2)
  have hkd2 : kd2 < 2 ∧ (kd2 : ℤ) = (p.d / 2) % 2 := by
    rcases hkd2_2 with h | h <;> exact ⟨by dsimp only [kd2]; omega, by dsimp only [kd2]; omega⟩
  have hq0_mod4 : q0 % 4 = (256 + 2 * da + 2 * kd2 + dd) % 4 :=
    nat_mod4_eq (by rcases hoff with rfl | rfl <;> omega)
  have hq1_mod4 : q1 % 4 = (256 + 2 * db + 2 * kd2 + dd) % 4 :=
    nat_mod4_eq (by rcases hoff with rfl | rfl <;> omega)
  have hq2_mod4 : q2 % 4 = (256 + 2 * dc + 2 * kd2 + dd) % 4 :=
    nat_mod4_eq (by rcases hoff with rfl | rfl <;> omega)
  have hq3_mod4 : q3 % 4 = (256 + 2 * kd2 + dd) % 4 :=
    nat_mod4_eq (by rcases hoff with rfl | rfl <;> omega)
  have hmod_other : ∀ x y a b : ℕ, x % 4 = y % 4 → a % 4 = b % 4 →
      (x + if 2 ≤ a % 4 then 2 else 0) % 4 = (y + if 2 ≤ b % 4 then 2 else 0) % 4 := by
    intro x y a b hx ha
    rw [Nat.add_mod, hx, ha, ← Nat.add_mod]
  have hrep_eq : repDNat q0 q1 q2 q3 =
      repDNat (256 + 2 * da + 2 * kd2 + dd) (256 + 2 * db + 2 * kd2 + dd)
        (256 + 2 * dc + 2 * kd2 + dd) (256 + 2 * kd2 + dd) := by
    dsimp only [repDNat]
    have hp0_eq := hmod_other _ _ _ _ hq0_mod4 hq0_mod4
    have hp1_eq := hmod_other _ _ _ _ hq1_mod4 hq0_mod4
    have hp2_eq := hmod_other _ _ _ _ hq2_mod4 hq0_mod4
    have hp3_eq := hmod_other _ _ _ _ hq3_mod4 hq0_mod4
    rw [hp0_eq, hp1_eq, hp2_eq, hp3_eq]
  have hchk := (allLoop_eq_true 2 _).mp repDNat_32_check da hda.1
  have hchk := (allLoop_eq_true 2 _).mp hchk db hdb.1
  have hchk := (allLoop_eq_true 2 _).mp hchk dc hdc.1
  have hchk := (allLoop_eq_true 2 _).mp hchk dd hdd.1
  have hchk := (allLoop_eq_true 2 _).mp hchk kd2 hkd2.1
  have hbeq := beq_iff_eq.mp hchk
  rw [hrep_eq, hbeq]
  dsimp only [dblOfH, hurwitzMod2Rep]
  rw [← hda.2, ← hdb.2, ← hdc.2, ← hdd.2]

def uOfFlags (p0 t0 p1 t1 p2 t2 p3 t3 : Bool) : Hurwitz :=
  fromDoubled
    (if t0 then (if p0 then 3 else -3) else (if p0 then 1 else -1))
    (if t1 then (if p1 then 3 else -3) else (if p1 then 1 else -1))
    (if t2 then (if p2 then 3 else -3) else (if p2 then 1 else -1))
    (if t3 then (if p3 then 3 else -3) else (if p3 then 1 else -1))

private lemma uOfFlags_norm3 (p0 t0 p1 t1 p2 t2 p3 t3 : Bool)
    (hsum : (if t0 then 9 else 1) + (if t1 then 9 else 1) + (if t2 then 9 else 1) + (if t3 then 9 else 1) = 12) :
    (uOfFlags p0 t0 p1 t1 p2 t2 p3 t3).norm = 3 := by
  have hall : (∀ b0 b1 b2 b3 c0 c1 c2 c3 : Bool,
      ((if b1 then 9 else 1) + (if b3 then 9 else 1) + (if c1 then 9 else 1) + (if c3 then 9 else 1) = 12) →
      (uOfFlags b0 b1 b2 b3 c0 c1 c2 c3).norm = 3) := by decide
  exact hall p0 t0 p1 t1 p2 t2 p3 t3 hsum

private lemma stepD_sound (p0 t0 p1 t1 p2 t2 p3 t3 : Bool)
    (hsum : (if t0 then 9 else 1) + (if t1 then 9 else 1) + (if t2 then 9 else 1) + (if t3 then 9 else 1) = 12)
    (q : Hurwitz) (hq : q.norm ≤ 27) :
    stepD p0 t0 p1 t1 p2 t2 p3 t3 (dblOfH q).1 (dblOfH q).2.1 (dblOfH q).2.2.1 (dblOfH q).2.2.2 =
      dblOfH (hurwitz2StepL (uOfFlags p0 t0 p1 t1 p2 t2 p3 t3) q) := by
  set u := uOfFlags p0 t0 p1 t1 p2 t2 p3 t3
  have hu3 : u.norm = 3 := uOfFlags_norm3 p0 t0 p1 t1 p2 t2 p3 t3 hsum
  rcases box27_dbl_bounds hq with ⟨h0a, h0b, h1a, h1b, h2a, h2b, h3a, h3b⟩
  have hinv := (hurwitz2Step_norm3_contraction_box27 (q := q) hu3).2 hq
  rcases box27_dbl_bounds hinv.1 with ⟨h0a', _, h1a', _, h2a', _, h3a', _⟩
  set q0 := (dblOfH q).1; set q1 := (dblOfH q).2.1
  set q2 := (dblOfH q).2.2.1; set q3 := (dblOfH q).2.2.2
  have hq0 : (q0 : ℤ) = 2 * q.a + q.d + 256 := by dsimp only [q0, dblOfH]; omega
  have hq1 : (q1 : ℤ) = 2 * q.b + q.d + 256 := by dsimp only [q1, dblOfH]; omega
  have hq2 : (q2 : ℤ) = 2 * q.c + q.d + 256 := by dsimp only [q2, dblOfH]; omega
  have hq3 : (q3 : ℤ) = q.d + 256 := by dsimp only [q3, dblOfH]; omega
  have he_iff : (q0 % 2 == 0 && (q0 % 4 == q1 % 4) && (q1 % 4 == q2 % 4) && (q2 % 4 == q3 % 4)) = true ↔
      (2 ∣ q.a ∧ 2 ∣ q.b ∧ 2 ∣ q.c ∧ 2 ∣ q.d) := by
    simp only [Bool.and_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨⟨⟨h0_2, h01⟩, h12⟩, h23⟩
      have hd : 2 ∣ q.d := by
        have ht : ((q0 % 2 : ℕ) : ℤ) = (2 * q.a + q.d) % 2 := by omega
        have : (2 * q.a + q.d) % 2 = 0 := by rw [← ht, h0_2]; rfl
        exact Int.dvd_of_emod_eq_zero (by omega)
      have ha : 2 ∣ q.a := by
        have ht : ((q0 % 4 : ℕ) : ℤ) = (2 * q.a + q.d) % 4 := by omega
        have ht3 : ((q3 % 4 : ℕ) : ℤ) = q.d % 4 := by omega
        have hm : (2 * q.a + q.d) % 4 = q.d % 4 := by omega
        exact Int.dvd_of_emod_eq_zero (by omega)
      have hb : 2 ∣ q.b := by
        have ht : ((q1 % 4 : ℕ) : ℤ) = (2 * q.b + q.d) % 4 := by omega
        have ht3 : ((q3 % 4 : ℕ) : ℤ) = q.d % 4 := by omega
        have hm : (2 * q.b + q.d) % 4 = q.d % 4 := by omega
        exact Int.dvd_of_emod_eq_zero (by omega)
      have hc : 2 ∣ q.c := by
        have ht : ((q2 % 4 : ℕ) : ℤ) = (2 * q.c + q.d) % 4 := by omega
        have ht3 : ((q3 % 4 : ℕ) : ℤ) = q.d % 4 := by omega
        have hm : (2 * q.c + q.d) % 4 = q.d % 4 := by omega
        exact Int.dvd_of_emod_eq_zero (by omega)
      exact ⟨ha, hb, hc, hd⟩
    · rintro ⟨⟨a', ha⟩, ⟨b', hb⟩, ⟨c', hc⟩, ⟨d', hd⟩⟩
      refine ⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩
  by_cases he : 2 ∣ q.a ∧ 2 ∣ q.b ∧ 2 ∣ q.c ∧ 2 ∣ q.d
  · have hbe := he_iff.mpr he
    have hstep_if : stepD p0 t0 p1 t1 p2 t2 p3 t3 q0 q1 q2 q3 =
        (q0 / 2 + 128, q1 / 2 + 128, q2 / 2 + 128, q3 / 2 + 128) := by
      simp only [stepD, hbe, ↓reduceIte]
    rw [hstep_if]
    simp only [hurwitz2StepL, he.1, he.2.1, he.2.2.1, he.2.2.2, and_self, ↓reduceIte]
    rcases he with ⟨⟨a', ha⟩, ⟨b', hb⟩, ⟨c', hc⟩, ⟨d', hd⟩⟩
    have ha_div : q.a / 2 = a' := by omega
    have hb_div : q.b / 2 = b' := by omega
    have hc_div : q.c / 2 = c' := by omega
    have hd_div : q.d / 2 = d' := by omega
    dsimp only [dblOfH, hurwitzHalf]
    rw [ha_div, hb_div, hc_div, hd_div]
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> dsimp only <;> omega
  · have hbe : (q0 % 2 == 0 && (q0 % 4 == q1 % 4) && (q1 % 4 == q2 % 4) && (q2 % 4 == q3 % 4)) = false := by
      cases h : (q0 % 2 == 0 && (q0 % 4 == q1 % 4) && (q1 % 4 == q2 % 4) && (q2 % 4 == q3 % 4))
      · rfl
      · exact False.elim (he (he_iff.mp h))
    simp only [stepD, hbe, Bool.false_eq_true, ↓reduceIte, hurwitz2StepL, he]
    set U0 : ℤ := if t0 then (if p0 then 3 else -3) else (if p0 then 1 else -1)
    set U1 : ℤ := if t1 then (if p1 then 3 else -3) else (if p1 then 1 else -1)
    set U2 : ℤ := if t2 then (if p2 then 3 else -3) else (if p2 then 1 else -1)
    set U3 : ℤ := if t3 then (if p3 then 3 else -3) else (if p3 then 1 else -1)
    have hU_par : (U0 - U3) % 2 = 0 ∧ (U1 - U3) % 2 = 0 ∧ (U2 - U3) % 2 = 0 := by
      cases t0 <;> cases p0 <;> cases t1 <;> cases p1 <;> cases t2 <;> cases p2 <;> cases t3 <;> cases p3 <;>
        exact ⟨by decide, by decide, by decide⟩
    have hU0_def : 2 * u.a + u.d = U0 := by
      change 2 * ((U0 - U3) / 2) + U3 = U0; omega
    have hU1_def : 2 * u.b + u.d = U1 := by
      change 2 * ((U1 - U3) / 2) + U3 = U1; omega
    have hU2_def : 2 * u.c + u.d = U2 := by
      change 2 * ((U2 - U3) / 2) + U3 = U2; omega
    have hU3_def : u.d = U3 := rfl
    set Q0 : ℤ := 2 * q.a + q.d
    set Q1 : ℤ := 2 * q.b + q.d
    set Q2 : ℤ := 2 * q.c + q.d
    set Q3 : ℤ := q.d
    have hmul0 : 2 * (2 * (u * q).a + (u * q).d) = U0 * Q0 - U1 * Q1 - U2 * Q2 - U3 * Q3 := by
      rw [← hU0_def, ← hU1_def, ← hU2_def, ← hU3_def]
      dsimp only [Q0, Q1, Q2, Q3, mul_a, mul_d]; ring
    have hmul1 : 2 * (2 * (u * q).b + (u * q).d) = U0 * Q1 + U1 * Q0 + U2 * Q3 - U3 * Q2 := by
      rw [← hU0_def, ← hU1_def, ← hU2_def, ← hU3_def]
      dsimp only [Q0, Q1, Q2, Q3, mul_b, mul_d]; ring
    have hmul2 : 2 * (2 * (u * q).c + (u * q).d) = U0 * Q2 - U1 * Q3 + U2 * Q0 + U3 * Q1 := by
      rw [← hU0_def, ← hU1_def, ← hU2_def, ← hU3_def]
      dsimp only [Q0, Q1, Q2, Q3, mul_c, mul_d]; ring
    have hmul3 : 2 * ((u * q).d) = U0 * Q3 + U1 * Q2 - U2 * Q1 + U3 * Q0 := by
      rw [← hU0_def, ← hU1_def, ← hU2_def, ← hU3_def]
      dsimp only [Q0, Q1, Q2, Q3, mul_d]; ring
    have hneg1 : (if t1 then (if !p1 then (3 : ℤ) else -3) else (if !p1 then 1 else -1)) = -U1 := by
      cases p1 <;> cases t1 <;> rfl
    have hneg2 : (if t2 then (if !p2 then (3 : ℤ) else -3) else (if !p2 then 1 else -1)) = -U2 := by
      cases p2 <;> cases t2 <;> rfl
    have hneg3 : (if t3 then (if !p3 then (3 : ℤ) else -3) else (if !p3 then 1 else -1)) = -U3 := by
      cases p3 <;> cases t3 <;> rfl
    have hs0_0 := sgD_int p0 t0 hq0 h0a h0b
    have hs0_1 := sgD_int (!p1) t1 hq1 h1a h1b
    have hs0_2 := sgD_int (!p2) t2 hq2 h2a h2b
    have hs0_3 := sgD_int (!p3) t3 hq3 h3a h3b
    have hs1_0 := sgD_int p1 t1 hq0 h0a h0b
    have hs1_1 := sgD_int p0 t0 hq1 h1a h1b
    have hs1_2 := sgD_int p2 t2 hq3 h3a h3b
    have hs1_3 := sgD_int (!p3) t3 hq2 h2a h2b
    have hs2_0 := sgD_int p0 t0 hq2 h2a h2b
    have hs2_1 := sgD_int (!p1) t1 hq3 h3a h3b
    have hs2_2 := sgD_int p2 t2 hq0 h0a h0b
    have hs2_3 := sgD_int p3 t3 hq1 h1a h1b
    have hs3_0 := sgD_int p0 t0 hq3 h3a h3b
    have hs3_1 := sgD_int p1 t1 hq2 h2a h2b
    have hs3_2 := sgD_int (!p2) t2 hq1 h1a h1b
    have hs3_3 := sgD_int p3 t3 hq0 h0a h0b
    rw [hneg1] at hs0_1 hs2_1
    rw [hneg2] at hs0_2 hs3_2
    rw [hneg3] at hs0_3 hs1_3
    set pr0 := (sgD p0 t0 q0 + sgD (!p1) t1 q1 + sgD (!p2) t2 q2 + sgD (!p3) t3 q3 - 1024) / 2
    set pr1 := (sgD p0 t0 q1 + sgD p1 t1 q0 + sgD p2 t2 q3 + sgD (!p3) t3 q2 - 1024) / 2
    set pr2 := (sgD p0 t0 q2 + sgD (!p1) t1 q3 + sgD p2 t2 q0 + sgD p3 t3 q1 - 1024) / 2
    set pr3 := (sgD p0 t0 q3 + sgD p1 t1 q2 + sgD (!p2) t2 q1 + sgD p3 t3 q0 - 1024) / 2
    have mul_box_b : ∀ x y : ℤ, (-3 ≤ x ∧ x ≤ 3) → (-10 ≤ y ∧ y ≤ 10) → -30 ≤ x * y ∧ x * y ≤ 30 := by
      intro x y hx hy; constructor <;> nlinarith only [hx.1, hx.2, hy.1, hy.2]
    have hU0b : -3 ≤ U0 ∧ U0 ≤ 3 := by cases p0 <;> cases t0 <;> decide
    have hU1b : -3 ≤ U1 ∧ U1 ≤ 3 := by cases p1 <;> cases t1 <;> decide
    have hU2b : -3 ≤ U2 ∧ U2 ≤ 3 := by cases p2 <;> cases t2 <;> decide
    have hU3b : -3 ≤ U3 ∧ U3 ≤ 3 := by cases p3 <;> cases t3 <;> decide
    have hpr0 : (pr0 : ℤ) = 2 * (u * q).a + (u * q).d + 1024 := by
      have hs : (sgD p0 t0 q0 + sgD (!p1) t1 q1 + sgD (!p2) t2 q2 + sgD (!p3) t3 q3 : ℤ) =
          3072 + 2 * (2 * (u * q).a + (u * q).d) := by
        rw [hs0_0, hs0_1, hs0_2, hs0_3]; linarith only [hmul0]
      have hlb : -120 ≤ 2 * (2 * (u * q).a + (u * q).d) := by
        have a0 := mul_box_b U0 Q0 hU0b ⟨h0a, h0b⟩; have a1 := mul_box_b U1 Q1 hU1b ⟨h1a, h1b⟩
        have a2 := mul_box_b U2 Q2 hU2b ⟨h2a, h2b⟩; have a3 := mul_box_b U3 Q3 hU3b ⟨h3a, h3b⟩
        linarith only [a0.1, a1.2, a2.2, a3.2, hmul0]
      exact pr_of_1024 _ _ hs hlb
    have hpr1 : (pr1 : ℤ) = 2 * (u * q).b + (u * q).d + 1024 := by
      have hs : (sgD p0 t0 q1 + sgD p1 t1 q0 + sgD p2 t2 q3 + sgD (!p3) t3 q2 : ℤ) =
          3072 + 2 * (2 * (u * q).b + (u * q).d) := by
        rw [hs1_1, hs1_0, hs1_2, hs1_3]; linarith only [hmul1]
      have hlb : -120 ≤ 2 * (2 * (u * q).b + (u * q).d) := by
        have a0 := mul_box_b U0 Q1 hU0b ⟨h1a, h1b⟩; have a1 := mul_box_b U1 Q0 hU1b ⟨h0a, h0b⟩
        have a2 := mul_box_b U2 Q3 hU2b ⟨h3a, h3b⟩; have a3 := mul_box_b U3 Q2 hU3b ⟨h2a, h2b⟩
        linarith only [a0.1, a1.1, a2.1, a3.2, hmul1]
      exact pr_of_1024 _ _ hs hlb
    have hpr2 : (pr2 : ℤ) = 2 * (u * q).c + (u * q).d + 1024 := by
      have hs : (sgD p0 t0 q2 + sgD (!p1) t1 q3 + sgD p2 t2 q0 + sgD p3 t3 q1 : ℤ) =
          3072 + 2 * (2 * (u * q).c + (u * q).d) := by
        rw [hs2_0, hs2_1, hs2_2, hs2_3]; linarith only [hmul2]
      have hlb : -120 ≤ 2 * (2 * (u * q).c + (u * q).d) := by
        have a0 := mul_box_b U0 Q2 hU0b ⟨h2a, h2b⟩; have a1 := mul_box_b U1 Q3 hU1b ⟨h3a, h3b⟩
        have a2 := mul_box_b U2 Q0 hU2b ⟨h0a, h0b⟩; have a3 := mul_box_b U3 Q1 hU3b ⟨h1a, h1b⟩
        linarith only [a0.1, a1.2, a2.1, a3.1, hmul2]
      exact pr_of_1024 _ _ hs hlb
    have hpr3 : (pr3 : ℤ) = (u * q).d + 1024 := by
      have hs : (sgD p0 t0 q3 + sgD p1 t1 q2 + sgD (!p2) t2 q1 + sgD p3 t3 q0 : ℤ) =
          3072 + 2 * ((u * q).d) := by
        rw [hs3_0, hs3_1, hs3_2, hs3_3]; linarith only [hmul3]
      have hlb : -120 ≤ 2 * ((u * q).d) := by
        have a0 := mul_box_b U0 Q3 hU0b ⟨h3a, h3b⟩; have a1 := mul_box_b U1 Q2 hU1b ⟨h2a, h2b⟩
        have a2 := mul_box_b U2 Q1 hU2b ⟨h1a, h1b⟩; have a3 := mul_box_b U3 Q0 hU3b ⟨h0a, h0b⟩
        linarith only [a0.1, a1.1, a2.2, a3.1, hmul3]
      exact pr_of_1024 _ _ hs hlb
    have hrep := repDNat_sound (u * q) 1024 (Or.inr rfl) pr0 pr1 pr2 pr3 hpr0 hpr1 hpr2 hpr3
    set r := repDNat pr0 pr1 pr2 pr3
    have hrep_b := box27_dbl_bounds (le_trans (hurwitzMod2Rep_norm_le_two (u * q)) (by decide))
    have hr0 : (r.1 : ℤ) = 2 * (hurwitzMod2Rep (u * q)).a + (hurwitzMod2Rep (u * q)).d + 256 := by
      rw [hrep]; dsimp only [dblOfH]; omega
    have hr1 : (r.2.1 : ℤ) = 2 * (hurwitzMod2Rep (u * q)).b + (hurwitzMod2Rep (u * q)).d + 256 := by
      rw [hrep]; dsimp only [dblOfH]; omega
    have hr2 : (r.2.2.1 : ℤ) = 2 * (hurwitzMod2Rep (u * q)).c + (hurwitzMod2Rep (u * q)).d + 256 := by
      rw [hrep]; dsimp only [dblOfH]; omega
    have hr3 : (r.2.2.2 : ℤ) = (hurwitzMod2Rep (u * q)).d + 256 := by
      rw [hrep]; dsimp only [dblOfH]; omega
    have hq_even := hurwitzMod2Rep_add_even (u * q)
    change 2 ∣ ((u * q).a + (hurwitzMod2Rep (u * q)).a) ∧
      2 ∣ ((u * q).b + (hurwitzMod2Rep (u * q)).b) ∧
      2 ∣ ((u * q).c + (hurwitzMod2Rep (u * q)).c) ∧
      2 ∣ ((u * q).d + (hurwitzMod2Rep (u * q)).d) at hq_even
    rcases hq_even with ⟨⟨ea, hea⟩, ⟨eb, heb⟩, ⟨ec, hec⟩, ⟨ed, hed⟩⟩
    have ha_div : (u * q + hurwitzMod2Rep (u * q)).a / 2 = ea := by
      change ((u * q).a + (hurwitzMod2Rep (u * q)).a) / 2 = ea; omega
    have hb_div : (u * q + hurwitzMod2Rep (u * q)).b / 2 = eb := by
      change ((u * q).b + (hurwitzMod2Rep (u * q)).b) / 2 = eb; omega
    have hc_div : (u * q + hurwitzMod2Rep (u * q)).c / 2 = ec := by
      change ((u * q).c + (hurwitzMod2Rep (u * q)).c) / 2 = ec; omega
    have hd_div : (u * q + hurwitzMod2Rep (u * q)).d / 2 = ed := by
      change ((u * q).d + (hurwitzMod2Rep (u * q)).d) / 2 = ed; omega
    have he' : ¬ (2 ∣ q.a ∧ 2 ∣ q.b ∧ 2 ∣ q.c ∧ 2 ∣ q.d) := he
    have hStep : hurwitz2StepL u q = ⟨ea, eb, ec, ed⟩ := by
      dsimp only [hurwitz2StepL]
      simp only [he', ↓reduceIte, hurwitzHalf]
      ext
      · exact ha_div
      · exact hb_div
      · exact hc_div
      · exact hd_div
    have hSa : (hurwitz2StepL u q).a = ea := congrArg Hurwitz.a hStep
    have hSb : (hurwitz2StepL u q).b = eb := congrArg Hurwitz.b hStep
    have hSc : (hurwitz2StepL u q).c = ec := congrArg Hurwitz.c hStep
    have hSd : (hurwitz2StepL u q).d = ed := congrArg Hurwitz.d hStep
    have h0a'' : -10 ≤ 2 * ea + ed := by rw [← hSa, ← hSd]; exact h0a'
    have h1a'' : -10 ≤ 2 * eb + ed := by rw [← hSb, ← hSd]; exact h1a'
    have h2a'' : -10 ≤ 2 * ec + ed := by rw [← hSc, ← hSd]; exact h2a'
    have h3a'' : -10 ≤ ed := by rw [← hSd]; exact h3a'
    have c0 := stepD_nat_div_eq pr0 r.1 (u * q).a (u * q).d
      (hurwitzMod2Rep (u * q)).a (hurwitzMod2Rep (u * q)).d ea ed hpr0 hr0 hea hed h0a''
    have c1 := stepD_nat_div_eq pr1 r.2.1 (u * q).b (u * q).d
      (hurwitzMod2Rep (u * q)).b (hurwitzMod2Rep (u * q)).d eb ed hpr1 hr1 heb hed h1a''
    have c2 := stepD_nat_div_eq pr2 r.2.2.1 (u * q).c (u * q).d
      (hurwitzMod2Rep (u * q)).c (hurwitzMod2Rep (u * q)).d ec ed hpr2 hr2 hec hed h2a''
    have c3 := stepD_nat_div_eq_d pr3 r.2.2.2 (u * q).d
      (hurwitzMod2Rep (u * q)).d ed hpr3 hr3 hed h3a''
    dsimp only [dblOfH]
    rw [c0, c1, c2, c3]
    dsimp only [hurwitzHalf]
    rw [ha_div, hb_div, hc_div, hd_div]

private lemma dropD_sound (p0 t0 p1 t1 p2 t2 p3 t3 : Bool)
    (hsum : (if t0 then 9 else 1) + (if t1 then 9 else 1) + (if t2 then 9 else 1) + (if t3 then 9 else 1) = 12)
    (n0 k : ℕ) (q : Hurwitz) (hq : q.norm ≤ 27)
    (hdrop : dropD p0 t0 p1 t1 p2 t2 p3 t3 n0 k (dblOfH q) = true) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ k ∧
      (4 * ((hurwitz2StepL (uOfFlags p0 t0 p1 t1 p2 t2 p3 t3))^[m] q).norm < n0 ∨
       4 * ((hurwitz2StepL (uOfFlags p0 t0 p1 t1 p2 t2 p3 t3))^[m] q).norm ≤ 12) := by
  set u := uOfFlags p0 t0 p1 t1 p2 t2 p3 t3
  have hu3 : u.norm = 3 := uOfFlags_norm3 p0 t0 p1 t1 p2 t2 p3 t3 hsum
  induction k generalizing q with
  | zero => simp [dropD] at hdrop
  | succ k ih =>
    dsimp only [dropD] at hdrop
    rw [stepD_sound p0 t0 p1 t1 p2 t2 p3 t3 hsum q hq] at hdrop
    have hq1 : (hurwitz2StepL u q).norm ≤ 27 :=
      ((hurwitz2Step_norm3_contraction_box27 (q := q) hu3).2 hq).1
    rw [nrm4D_dblOfH hq1] at hdrop
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hdrop
    rcases hdrop with (hlt | h12) | hrec
    · exact ⟨1, le_refl 1, Nat.succ_pos k, Or.inl hlt⟩
    · exact ⟨1, le_refl 1, Nat.succ_pos k, Or.inr h12⟩
    · obtain ⟨m, hm1, hmk, hres⟩ := ih (hurwitz2StepL u q) hq1 hrec
      refine ⟨m + 1, by omega, by omega, ?_⟩
      simpa only [Function.iterate_succ_apply] using hres

/-- Base-`24` Left multipliers `(u, flags)` covering ALL `64` half-int multipliers via `cycSig`. -/
def base24Flagged : List (Hurwitz × (Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool)) :=
  [
   (uOfFlags true true true false true false true false, (true, true, true, false, true, false, true, false)),
   (uOfFlags true true true false true false false false, (true, true, true, false, true, false, false, false)),
   (uOfFlags true true true false false false false false, (true, true, true, false, false, false, false, false)),
   (uOfFlags true true false false false false false false, (true, true, false, false, false, false, false, false)),
   (uOfFlags false true true false true false true false, (false, true, true, false, true, false, true, false)),
   (uOfFlags false true true false true false false false, (false, true, true, false, true, false, false, false)),
   (uOfFlags false true true false false false false false, (false, true, true, false, false, false, false, false)),
   (uOfFlags false true false false false false false false, (false, true, false, false, false, false, false, false)),
   (uOfFlags true false true true true false true false, (true, false, true, true, true, false, true, false)),
   (uOfFlags true false true true true false false false, (true, false, true, true, true, false, false, false)),
   (uOfFlags true false true true false false true false, (true, false, true, true, false, false, true, false)),
   (uOfFlags true false true true false false false false, (true, false, true, true, false, false, false, false)),
   (uOfFlags false false true true true false true false, (false, false, true, true, true, false, true, false)),
   (uOfFlags false false true true true false false false, (false, false, true, true, true, false, false, false)),
   (uOfFlags false false true true false false true false, (false, false, true, true, false, false, true, false)),
   (uOfFlags false false true true false false false false, (false, false, true, true, false, false, false, false)),
   (uOfFlags true false false true true false true false, (true, false, false, true, true, false, true, false)),
   (uOfFlags true false false true true false false false, (true, false, false, true, true, false, false, false)),
   (uOfFlags true false false true false false true false, (true, false, false, true, false, false, true, false)),
   (uOfFlags true false false true false false false false, (true, false, false, true, false, false, false, false)),
   (uOfFlags false false false true true false true false, (false, false, false, true, true, false, true, false)),
   (uOfFlags false false false true true false false false, (false, false, false, true, true, false, false, false)),
   (uOfFlags false false false true false false true false, (false, false, false, true, false, false, true, false)),
   (uOfFlags false false false true false false false false, (false, false, false, true, false, false, false, false))
  ]

private lemma checkMapBand_sound (p0 t0 p1 t1 p2 t2 p3 t3 : Bool)
    (heven : checkMapBand p0 t0 p1 t1 p2 t2 p3 t3 0 = true)
    (hodd : checkMapBand p0 t0 p1 t1 p2 t2 p3 t3 1 = true)
    (z : Hurwitz) (hz4 : 4 ≤ z.norm) (hz27 : z.norm ≤ 27)
    (he : ¬ (2 ∣ z.a ∧ 2 ∣ z.b ∧ 2 ∣ z.c ∧ 2 ∣ z.d)) :
    dropD p0 t0 p1 t1 p2 t2 p3 t3 (4 * z.norm) 8 (dblOfH z) = true := by
  rcases box27_dbl_bounds hz27 with ⟨h0a, h0b, h1a, h1b, h2a, h2b, h3a, h3b⟩
  set q0 := (dblOfH z).1; set q1 := (dblOfH z).2.1
  set q2 := (dblOfH z).2.2.1; set q3 := (dblOfH z).2.2.2
  have hq3_rng : 246 ≤ q3 ∧ q3 ≤ 266 := by dsimp only [q3, dblOfH]; omega
  have hq0_rng : 246 ≤ q0 ∧ q0 ≤ 266 := by dsimp only [q0, dblOfH]; omega
  have hq1_rng : 246 ≤ q1 ∧ q1 ≤ 266 := by dsimp only [q1, dblOfH]; omega
  have hq2_rng : 246 ≤ q2 ∧ q2 ≤ 266 := by dsimp only [q2, dblOfH]; omega
  have hq0Z : (q0 : ℤ) = 2 * z.a + z.d + 256 := by dsimp only [q0, dblOfH]; omega
  have hq1Z : (q1 : ℤ) = 2 * z.b + z.d + 256 := by dsimp only [q1, dblOfH]; omega
  have hq2Z : (q2 : ℤ) = 2 * z.c + z.d + 256 := by dsimp only [q2, dblOfH]; omega
  have hq3Z : (q3 : ℤ) = z.d + 256 := by dsimp only [q3, dblOfH]; omega
  have hpar0 : q0 % 2 = q3 % 2 := nat_mod2_eq (by rw [hq0Z, hq3Z]; omega)
  have hpar1 : q1 % 2 = q3 % 2 := nat_mod2_eq (by rw [hq1Z, hq3Z]; omega)
  have hpar2 : q2 % 2 = q3 % 2 := nat_mod2_eq (by rw [hq2Z, hq3Z]; omega)
  have hnot_be_q : (q3 % 2 == 0 && q3 % 4 == q0 % 4 && q0 % 4 == q1 % 4 && q1 % 4 == q2 % 4) = false := by
    refine Bool.eq_false_iff.mpr fun h => he ?_
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨⟨hq3_zero, hd0⟩, h01⟩, h12⟩
    have hq3m2 := Nat.div_add_mod q3 2
    have hq0m4 := Nat.div_add_mod q0 4
    have hq1m4 := Nat.div_add_mod q1 4
    have hq2m4 := Nat.div_add_mod q2 4
    have hq3m4 := Nat.div_add_mod q3 4
    exact ⟨Int.dvd_of_emod_eq_zero (by omega), Int.dvd_of_emod_eq_zero (by omega),
      Int.dvd_of_emod_eq_zero (by omega), Int.dvd_of_emod_eq_zero (by omega)⟩
  have hnrm := nrm4D_dblOfH hz27
  dsimp only [nrm4D] at hnrm
  set u3 := if 256 ≤ q3 then q3 - 256 else 256 - q3
  set u0 := if 256 ≤ q0 then q0 - 256 else 256 - q0
  set u1 := if 256 ≤ q1 then q1 - 256 else 256 - q1
  set u2 := if 256 ≤ q2 then q2 - 256 else 256 - q2
  have hdd_le : u3 * u3 ≤ 108 := by
    have h1 : u3 * u3 ≤ u0 * u0 + u1 * u1 + u2 * u2 + u3 * u3 := Nat.le_add_left _ _
    omega
  have haa_le : u0 * u0 + u3 * u3 ≤ 4 * z.norm := by nlinarith
  have hab_le : u0 * u0 + u3 * u3 + u1 * u1 ≤ 4 * z.norm := by nlinarith
  have hn0_eq : u0 * u0 + u3 * u3 + u1 * u1 + u2 * u2 = 4 * z.norm := by linarith
  have hnot_dd : ¬ 108 < u3 * u3 := by omega
  have hnot_aa : ¬ 108 < u0 * u0 + u3 * u3 := by omega
  have hnot_ab : ¬ 108 < u0 * u0 + u3 * u3 + u1 * u1 := by omega
  have hnot_n0 : (decide (108 < 4 * z.norm) || decide (4 * z.norm ≤ 12)) = false := by simp; omega
  dsimp only [u3] at hnot_dd
  dsimp only [u0, u3] at hnot_aa
  dsimp only [u0, u1, u3] at hnot_ab
  dsimp only [u0, u1, u2, u3] at hn0_eq
  have hrun : ∀ (par : ℕ), q3 % 2 = par → checkMapBand p0 t0 p1 t1 p2 t2 p3 t3 par = true →
      dropD p0 t0 p1 t1 p2 t2 p3 t3 (4 * z.norm) 8 (q0, q1, q2, q3) = true := by
    intro par hpar hband
    dsimp only [checkMapBand] at hband
    have hk3_lt : (q3 - (246 + par)) / 2 < 11 := by omega
    have l3 := (allLoop_eq_true 11 _).mp hband ((q3 - (246 + par)) / 2) hk3_lt
    have hq3_eq : 246 + par + 2 * ((q3 - (246 + par)) / 2) = q3 := by omega
    rw [hq3_eq] at l3
    simp only [show ¬ 266 < q3 by omega, hnot_dd, ↓reduceIte] at l3
    have hk0_lt : (q0 - (246 + par)) / 2 < 11 := by omega
    have l0 := (allLoop_eq_true 11 _).mp l3 ((q0 - (246 + par)) / 2) hk0_lt
    have hq0_eq : 246 + par + 2 * ((q0 - (246 + par)) / 2) = q0 := by omega
    rw [hq0_eq] at l0
    simp only [show ¬ 266 < q0 by omega, hnot_aa, ↓reduceIte] at l0
    have hk1_lt : (q1 - (246 + par)) / 2 < 11 := by omega
    have l1 := (allLoop_eq_true 11 _).mp l0 ((q1 - (246 + par)) / 2) hk1_lt
    have hq1_eq : 246 + par + 2 * ((q1 - (246 + par)) / 2) = q1 := by omega
    rw [hq1_eq] at l1
    simp only [show ¬ 266 < q1 by omega, hnot_ab, ↓reduceIte] at l1
    have hk2_lt : (q2 - (246 + par)) / 2 < 11 := by omega
    have l2 := (allLoop_eq_true 11 _).mp l1 ((q2 - (246 + par)) / 2) hk2_lt
    have hq2_eq : 246 + par + 2 * ((q2 - (246 + par)) / 2) = q2 := by omega
    rw [hq2_eq] at l2
    simp only [show ¬ 266 < q2 by omega, ↓reduceIte] at l2
    rw [hn0_eq] at l2
    simp only [hnot_n0, Bool.false_eq_true, ↓reduceIte] at l2
    rw [← hpar, hnot_be_q] at l2
    simpa only [Bool.false_eq_true, ↓reduceIte] using l2
  rcases Nat.mod_two_eq_zero_or_one q3 with hp0 | hp1
  · exact hrun 0 hp0 heven
  · exact hrun 1 hp1 hodd

private lemma base24_eventually_box3 (p0 t0 p1 t1 p2 t2 p3 t3 : Bool)
    (hmem : (p0, t0, p1, t1, p2, t2, p3, t3) ∈ base24Flagged.map Prod.snd) :
    ∀ q : Hurwitz, ∃ k : ℕ, ((hurwitz2StepL (uOfFlags p0 t0 p1 t1 p2 t2 p3 t3))^[k] q).norm ≤ 3 := by
  have hsum : (if t0 then 9 else 1) + (if t1 then 9 else 1) + (if t2 then 9 else 1) + (if t3 then 9 else 1) = 12 := by
    have hall : (base24Flagged.map Prod.snd).all (fun f =>
        decide ((if f.2.1 then 9 else 1) + (if f.2.2.2.1 then 9 else 1) +
          (if f.2.2.2.2.2.1 then 9 else 1) + (if f.2.2.2.2.2.2.2 then 9 else 1) = 12)) = true := by decide
    exact decide_eq_true_eq.mp (List.all_eq_true.mp hall _ hmem)
  set u := uOfFlags p0 t0 p1 t1 p2 t2 p3 t3
  have hu3 : u.norm = 3 := uOfFlags_norm3 p0 t0 p1 t1 p2 t2 p3 t3 hsum
  have hband0 : checkMapBand p0 t0 p1 t1 p2 t2 p3 t3 0 = true := by
    rcases List.mem_map.mp hmem with ⟨pair, hpair_mem, hpair_eq⟩
    dsimp only [base24Flagged] at hpair_mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpair_mem
    rcases hpair_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (dsimp only at hpair_eq; simp only [Prod.mk.injEq] at hpair_eq;
       rcases hpair_eq with ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩;
       rw [← e0, ← e1, ← e2, ← e3, ← e4, ← e5, ← e6, ← e7])
    · exact band_rpos_ppp_0
    · exact band_rpos_ppm_0
    · exact band_rpos_pmm_0
    · exact band_rpos_mmm_0
    · exact band_rneg_ppp_0
    · exact band_rneg_ppm_0
    · exact band_rneg_pmm_0
    · exact band_rneg_mmm_0
    · exact band_i3_pppp_0
    · exact band_i3_pppm_0
    · exact band_i3_ppmp_0
    · exact band_i3_ppmm_0
    · exact band_i3_mppp_0
    · exact band_i3_mppm_0
    · exact band_i3_mpmp_0
    · exact band_i3_mpmm_0
    · exact band_i3_pmpp_0
    · exact band_i3_pmpm_0
    · exact band_i3_pmmp_0
    · exact band_i3_pmmm_0
    · exact band_i3_mmpp_0
    · exact band_i3_mmpm_0
    · exact band_i3_mmmp_0
    · exact band_i3_mmmm_0
  have hband1 : checkMapBand p0 t0 p1 t1 p2 t2 p3 t3 1 = true := by
    rcases List.mem_map.mp hmem with ⟨pair, hpair_mem, hpair_eq⟩
    dsimp only [base24Flagged] at hpair_mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpair_mem
    rcases hpair_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (dsimp only at hpair_eq; simp only [Prod.mk.injEq] at hpair_eq;
       rcases hpair_eq with ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩;
       rw [← e0, ← e1, ← e2, ← e3, ← e4, ← e5, ← e6, ← e7])
    · exact band_rpos_ppp_1
    · exact band_rpos_ppm_1
    · exact band_rpos_pmm_1
    · exact band_rpos_mmm_1
    · exact band_rneg_ppp_1
    · exact band_rneg_ppm_1
    · exact band_rneg_pmm_1
    · exact band_rneg_mmm_1
    · exact band_i3_pppp_1
    · exact band_i3_pppm_1
    · exact band_i3_ppmp_1
    · exact band_i3_ppmm_1
    · exact band_i3_mppp_1
    · exact band_i3_mppm_1
    · exact band_i3_mpmp_1
    · exact band_i3_mpmm_1
    · exact band_i3_pmpp_1
    · exact band_i3_pmpm_1
    · exact band_i3_pmmp_1
    · exact band_i3_pmmm_1
    · exact band_i3_mmpp_1
    · exact band_i3_mmpm_1
    · exact band_i3_mmmp_1
    · exact band_i3_mmmm_1
  have hmid_drop : ∀ z : Hurwitz, 4 ≤ z.norm → z.norm ≤ 27 →
      ∃ m : ℕ, 1 ≤ m ∧ ((hurwitz2StepL u)^[m] z).norm < z.norm := by
    intro z hz4 hz27
    by_cases he : 2 ∣ z.a ∧ 2 ∣ z.b ∧ 2 ∣ z.c ∧ 2 ∣ z.d
    · refine ⟨1, le_refl 1, ?_⟩
      have h1 : hurwitz2StepL u z = hurwitzHalf z := by
        simp only [hurwitz2StepL, he, and_self, ↓reduceIte]
      have h4 := four_mul_norm_hurwitzHalf he
      rw [Function.iterate_one, h1]; omega
    · have hdrop24 := checkMapBand_sound p0 t0 p1 t1 p2 t2 p3 t3 hband0 hband1 z hz4 hz27 he
      obtain ⟨m, hm1, _, hres⟩ := dropD_sound p0 t0 p1 t1 p2 t2 p3 t3 hsum (4 * z.norm) 8 z hz27 hdrop24
      change 4 * ((hurwitz2StepL u)^[m] z).norm < 4 * z.norm ∨
        4 * ((hurwitz2StepL u)^[m] z).norm ≤ 12 at hres
      refine ⟨m, hm1, ?_⟩
      rcases hres with hlt | h12 <;> omega
  have reach : ∀ n : ℕ, ∀ z : Hurwitz, z.norm = n → ∃ k : ℕ, ((hurwitz2StepL u)^[k] z).norm ≤ 3 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro z hzn
      by_cases h3 : z.norm ≤ 3
      · exact ⟨0, h3⟩
      · by_cases h27 : z.norm ≤ 27
        · obtain ⟨m, _, hm⟩ := hmid_drop z (by omega) h27
          obtain ⟨k, hk⟩ := ih ((hurwitz2StepL u)^[m] z).norm (by omega) _ rfl
          exact ⟨k + m, by rw [Function.iterate_add_apply]; exact hk⟩
        · have hlt := (hurwitz2Step_norm3_contraction_box27 (q := z) hu3).1 (by omega) |>.1
          obtain ⟨k, hk⟩ := ih (hurwitz2StepL u z).norm (by omega) _ rfl
          exact ⟨k + 1, by simpa [Function.iterate_succ_apply] using hk⟩
  exact fun q => reach q.norm q rfl

def cycs_rpos_ppp : List (List Hurwitz) := [[⟨-1, -1, -1, 2⟩], [⟨-1, -1, 0, 1⟩], [⟨-1, -1, 0, 2⟩], [⟨-1, 0, -1, 1⟩], [⟨-1, 0, -1, 2⟩], [⟨-1, 0, 0, 1⟩], [⟨0, -1, 0, 1⟩], [⟨0, 0, -1, 1⟩], [⟨0, 0, 0, 0⟩], [⟨0, 0, 0, 1⟩], [⟨0, 0, 1, 0⟩], [⟨0, 1, 0, 0⟩], [⟨0, 1, 1, -1⟩], [⟨0, 1, 1, 0⟩], [⟨1, 0, 0, 0⟩], [⟨1, 1, 1, -1⟩]]
def cycs_rpos_ppm : List (List Hurwitz) := [[⟨-1, 0, 0, 1⟩], [⟨0, 0, -1, 1⟩], [⟨0, 0, 0, 0⟩], [⟨0, 0, 0, 1⟩], [⟨0, 0, 1, 0⟩], [⟨0, 1, 0, -1⟩], [⟨0, 1, 0, 0⟩], [⟨0, 1, 1, -1⟩], [⟨0, 1, 1, 0⟩], [⟨1, 0, 0, 0⟩], [⟨1, 0, 1, -1⟩], [⟨1, 1, 0, -1⟩], [⟨1, 1, 0, 0⟩], [⟨1, 1, 1, -2⟩], [⟨1, 1, 1, -1⟩], [⟨1, 2, 1, -2⟩]]
def cycs_rpos_pmm : List (List Hurwitz) := [[⟨-1, 0, -1, 1⟩], [⟨0, -1, -1, 1⟩], [⟨0, 0, -1, 0⟩], [⟨0, 0, -1, 1⟩], [⟨0, 0, 0, 0⟩], [⟨0, 0, 0, 1⟩], [⟨0, 1, -1, 0⟩], [⟨0, 1, 0, -1⟩], [⟨0, 1, 0, 0⟩], [⟨1, 0, -1, 0⟩], [⟨1, 0, 0, -1⟩], [⟨1, 0, 0, 0⟩], [⟨1, 1, 0, -1⟩], [⟨1, 1, 0, 0⟩], [⟨1, 1, 1, -2⟩], [⟨1, 1, 1, -1⟩]]
def cycs_rpos_mmm : List (List Hurwitz) := [[⟨0, -1, -1, 1⟩], [⟨0, -1, 0, 0⟩], [⟨0, -1, 0, 1⟩], [⟨0, 0, -1, 0⟩], [⟨0, 0, -1, 1⟩], [⟨0, 0, 0, -1⟩], [⟨0, 0, 0, 0⟩], [⟨1, -1, 0, 0⟩], [⟨1, 0, -1, 0⟩], [⟨1, 0, 0, -1⟩], [⟨1, 0, 0, 0⟩], [⟨1, 0, 1, -1⟩], [⟨1, 1, 0, -1⟩], [⟨1, 1, 1, -2⟩], [⟨1, 1, 1, -1⟩], [⟨2, 1, 1, -2⟩]]
def cycs_rneg_ppp : List (List Hurwitz) := [[⟨0, 0, 0, 0⟩], [⟨-1, -1, -1, 2⟩, ⟨1, 1, 1, -2⟩, ⟨0, -1, 0, 1⟩, ⟨-1, 0, -1, 1⟩, ⟨1, 0, 1, -1⟩], [⟨-1, -1, 0, 1⟩, ⟨1, 1, 0, -1⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, -1, 0⟩, ⟨1, 1, 1, -1⟩], [⟨-1, 0, 0, 1⟩, ⟨1, 0, 0, -1⟩, ⟨0, 0, 0, 1⟩, ⟨0, 0, 0, -1⟩, ⟨1, 0, 0, 0⟩], [⟨0, -1, -1, 1⟩, ⟨0, 1, 0, 0⟩, ⟨0, -1, 0, 0⟩, ⟨0, 0, -1, 1⟩, ⟨0, 1, 1, -1⟩]]
def cycs_rneg_ppm : List (List Hurwitz) := [[⟨0, 0, 0, 0⟩], [⟨-1, -1, -1, 1⟩, ⟨1, 0, 0, 0⟩, ⟨0, 1, 1, -1⟩, ⟨0, -1, -1, 1⟩, ⟨1, 1, 1, -1⟩], [⟨-1, -1, -1, 2⟩, ⟨1, 1, 0, -1⟩, ⟨-1, -1, 0, 1⟩, ⟨0, 0, -1, 1⟩, ⟨1, 1, 1, -2⟩], [⟨-1, 0, 0, 1⟩, ⟨1, 0, 0, -1⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, -1, 0⟩, ⟨1, 0, 1, -1⟩], [⟨0, -1, 0, 0⟩, ⟨0, 0, 0, 1⟩, ⟨0, 1, 0, -1⟩, ⟨0, -1, 0, 1⟩, ⟨0, 1, 0, 0⟩]]
def cycs_rneg_pmm : List (List Hurwitz) := [[⟨0, 0, 0, 0⟩], [⟨-1, -1, -1, 2⟩, ⟨1, 0, 0, -1⟩, ⟨-1, 0, 0, 1⟩, ⟨0, -1, -1, 1⟩, ⟨1, 1, 1, -2⟩], [⟨-1, -1, 0, 1⟩, ⟨1, 0, 0, 0⟩, ⟨0, 1, 0, -1⟩, ⟨0, -1, 0, 1⟩, ⟨1, 1, 0, -1⟩], [⟨-1, 0, -1, 1⟩, ⟨1, 0, 1, -1⟩, ⟨0, 1, 0, 0⟩, ⟨0, -1, 0, 0⟩, ⟨1, 1, 1, -1⟩], [⟨0, 0, -1, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, -1, 1⟩, ⟨0, 0, 1, -1⟩, ⟨0, 0, 0, 1⟩]]
def cycs_rneg_mmm : List (List Hurwitz) := [[⟨0, 0, 0, 0⟩], [⟨-1, -1, -1, 2⟩, ⟨1, 0, 1, -1⟩, ⟨-1, 0, -1, 1⟩, ⟨0, -1, 0, 1⟩, ⟨1, 1, 1, -2⟩], [⟨-1, -1, 0, 1⟩, ⟨1, 1, 1, -1⟩, ⟨0, 0, -1, 0⟩, ⟨0, 0, 1, 0⟩, ⟨1, 1, 0, -1⟩], [⟨-1, 0, 0, 1⟩, ⟨1, 0, 0, 0⟩, ⟨0, 0, 0, -1⟩, ⟨0, 0, 0, 1⟩, ⟨1, 0, 0, -1⟩], [⟨0, -1, -1, 1⟩, ⟨0, 1, 1, -1⟩, ⟨0, 0, -1, 1⟩, ⟨0, -1, 0, 0⟩, ⟨0, 1, 0, 0⟩]]
def cycs_i3_pppp : List (List Hurwitz) := [[⟨0, 0, 0, 0⟩], [⟨-2, -1, -2, 2⟩, ⟨1, 1, 0, -2⟩, ⟨2, 1, 2, -2⟩, ⟨0, 0, 1, 1⟩, ⟨-2, -1, -1, 3⟩], [⟨-1, -1, -1, 1⟩, ⟨1, 0, 0, -1⟩, ⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 1⟩, ⟨-1, 0, 0, 1⟩], [⟨-1, -1, -1, 2⟩, ⟨0, 0, -1, 0⟩, ⟨1, 1, 0, -1⟩, ⟨1, 1, 1, -1⟩, ⟨0, 0, 1, 0⟩], [⟨-1, -1, 0, 1⟩, ⟨0, -1, -1, 1⟩, ⟨0, 0, -1, 1⟩, ⟨0, 1, 0, 0⟩, ⟨0, 1, 1, -1⟩]]
def cycs_i3_pppm : List (List Hurwitz) := [[⟨0, 0, 0, 0⟩], [⟨-1, -1, -1, 2⟩, ⟨0, 0, -1, 1⟩, ⟨1, 1, 0, -1⟩, ⟨1, 1, 1, -2⟩, ⟨0, 0, 1, 0⟩], [⟨-1, -1, 0, 0⟩, ⟨0, -2, -1, 2⟩, ⟨1, 0, -1, 1⟩, ⟨1, 2, 0, -1⟩, ⟨0, 2, 1, -2⟩], [⟨-1, 0, -1, 1⟩, ⟨0, 0, -1, 0⟩, ⟨1, 0, 0, -1⟩, ⟨1, 1, 1, -1⟩, ⟨-1, 0, 0, 1⟩], [⟨0, -1, 0, 1⟩, ⟨0, 0, 0, 1⟩, ⟨0, 1, 0, 0⟩, ⟨0, 1, 0, -1⟩, ⟨0, 0, 1, -1⟩]]
def cycs_i3_ppmp : List (List Hurwitz) := [[⟨0, 0, 0, 0⟩], [⟨-1, -1, -2, 3⟩, ⟨-1, 0, -2, 1⟩, ⟨0, 1, 1, -2⟩, ⟨1, 0, 2, -1⟩, ⟨0, -1, 0, 2⟩], [⟨-1, -1, -1, 2⟩, ⟨0, 0, -1, 0⟩, ⟨1, 1, 1, -2⟩, ⟨1, 1, 1, -1⟩, ⟨0, 0, 0, 1⟩], [⟨-1, -1, 0, 1⟩, ⟨0, -1, -1, 1⟩, ⟨1, 1, 0, -1⟩, ⟨0, 1, 0, 0⟩, ⟨-1, 0, 0, 1⟩], [⟨-1, 0, -1, 1⟩, ⟨0, 0, 0, -1⟩, ⟨1, 0, 1, -1⟩, ⟨1, 0, 0, 0⟩, ⟨0, 0, -1, 1⟩]]
def cycs_i3_ppmm : List (List Hurwitz) := [[⟨0, 0, 0, 0⟩], [⟨-1, -2, -1, 3⟩, ⟨0, -1, -2, 2⟩, ⟨1, 1, -1, -1⟩, ⟨1, 2, 1, -3⟩, ⟨-1, 0, 1, 0⟩], [⟨-1, -1, -1, 1⟩, ⟨1, 0, 0, -1⟩, ⟨1, 1, 1, -1⟩, ⟨0, 1, 0, 0⟩, ⟨-1, 0, -1, 1⟩], [⟨-1, -1, -1, 2⟩, ⟨0, -1, -1, 1⟩, ⟨1, 1, 0, -1⟩, ⟨0, 1, 1, -1⟩, ⟨-1, 0, 0, 1⟩], [⟨-1, -1, 0, 0⟩, ⟨1, -1, 1, 0⟩, ⟨1, 0, 0, 1⟩, ⟨0, 1, -1, 1⟩, ⟨-1, 1, -1, 0⟩], [⟨0, 0, -1, 0⟩, ⟨1, 1, 1, -2⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 1⟩, ⟨0, 0, -1, 1⟩]]
def cycs_i3_mppp : List (List Hurwitz) := [[⟨0, 0, 0, 0⟩], [⟨-1, -2, -1, 3⟩, ⟨0, 1, -1, 0⟩, ⟨1, 1, 2, -2⟩], [⟨-1, -1, -1, 1⟩, ⟨1, 1, 0, -1⟩, ⟨0, 0, 1, 0⟩, ⟨-1, -1, -1, 2⟩, ⟨0, 0, -1, 0⟩, ⟨1, 1, 1, -1⟩, ⟨-1, 0, 0, 1⟩], [⟨0, -1, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩, ⟨0, 0, 1, -1⟩, ⟨0, -1, 0, 1⟩, ⟨0, 0, -1, 1⟩, ⟨0, 1, 1, -1⟩]]
def cycs_i3_mppm : List (List Hurwitz) := [[⟨0, 0, 0, 0⟩], [⟨-1, -1, -1, 2⟩, ⟨1, 1, 0, -1⟩, ⟨0, 1, 1, -1⟩, ⟨-1, -1, 0, 1⟩, ⟨0, 0, -1, 1⟩, ⟨1, 1, 1, -2⟩, ⟨0, 0, 1, 0⟩], [⟨-1, 0, -1, 1⟩, ⟨1, 0, 0, -1⟩, ⟨1, 1, 1, -1⟩, ⟨-1, 0, 0, 1⟩, ⟨0, 0, -1, 0⟩, ⟨1, 0, 1, -1⟩, ⟨0, 0, 0, 1⟩]]
def cycs_i3_mpmp : List (List Hurwitz) := [[⟨0, 0, 0, 0⟩], [⟨-1, 1, 0, 0⟩, ⟨0, -1, 1, 0⟩, ⟨1, 0, -1, 1⟩], [⟨-1, -1, 0, 1⟩, ⟨0, -1, -1, 1⟩, ⟨1, 1, 0, -1⟩, ⟨-1, 0, 0, 1⟩, ⟨0, -1, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩]]
def cycs_i3_mpmm : List (List Hurwitz) := [[⟨0, 0, 0, 0⟩], [⟨-1, -2, -1, 2⟩, ⟨2, 1, 0, -1⟩, ⟨-1, 1, 0, 0⟩], [⟨-1, -1, -1, 2⟩, ⟨1, 0, 0, -1⟩, ⟨1, 1, 1, -1⟩, ⟨-1, 0, 0, 1⟩, ⟨0, -1, -1, 1⟩, ⟨1, 1, 0, -1⟩, ⟨0, 1, 1, -1⟩], [⟨-1, -1, -1, 1⟩, ⟨1, 0, 1, -1⟩, ⟨0, 0, 0, 1⟩, ⟨0, 0, -1, 0⟩, ⟨1, 1, 1, -2⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, -1, 1⟩, ⟨0, 1, 0, -1⟩, ⟨-1, -1, 0, 1⟩, ⟨1, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩]]
def cycs_i3_pmpp : List (List Hurwitz) := [[⟨0, 0, 0, 0⟩], [⟨-1, -2, -1, 3⟩, ⟨-1, -1, 1, 1⟩, ⟨0, 1, 2, -2⟩, ⟨1, 1, 0, -2⟩, ⟨0, -1, -2, 2⟩], [⟨-1, -1, -1, 1⟩, ⟨-1, 0, 0, 1⟩, ⟨1, 1, 1, -1⟩, ⟨1, 0, 1, -1⟩, ⟨0, -1, 0, 0⟩], [⟨-1, -1, -1, 2⟩, ⟨0, 0, 1, 0⟩, ⟨1, 1, 1, -2⟩, ⟨1, 0, 0, -1⟩, ⟨0, -1, -1, 1⟩], [⟨-1, -1, 0, 1⟩, ⟨0, 1, 1, -1⟩, ⟨1, 1, 0, -1⟩, ⟨1, 0, 0, 0⟩, ⟨0, -1, 0, 1⟩], [⟨-1, 0, -1, 0⟩, ⟨0, 1, -1, 1⟩, ⟨1, 0, 0, 1⟩, ⟨1, -1, 1, 0⟩, ⟨0, -1, 1, -1⟩]]
def cycs_i3_pmpm : List (List Hurwitz) := [[⟨0, 0, 0, 0⟩], [⟨-2, -1, -1, 2⟩, ⟨0, 1, 0, 1⟩, ⟨2, 1, 1, -1⟩, ⟨2, 0, 1, -2⟩, ⟨0, -1, 0, -1⟩], [⟨-1, -1, -2, 3⟩, ⟨0, -1, 0, 2⟩, ⟨1, 0, 2, -1⟩, ⟨1, 1, 2, -3⟩, ⟨-1, 0, -1, 0⟩], [⟨-1, -1, 0, 1⟩, ⟨-1, 0, 0, 1⟩, ⟨1, 1, 1, -1⟩, ⟨1, 0, 0, -1⟩, ⟨0, -1, 0, 0⟩], [⟨0, -1, -1, 1⟩, ⟨0, -1, 0, 1⟩, ⟨0, 0, 1, 0⟩, ⟨1, 1, 1, -2⟩, ⟨0, 0, -1, 0⟩], [⟨0, 0, -1, 1⟩, ⟨1, 0, 0, 0⟩, ⟨1, 0, 1, -1⟩, ⟨0, 0, 1, -1⟩, ⟨0, 1, 0, -1⟩]]
def cycs_i3_pmmp : List (List Hurwitz) := [[⟨0, 0, 0, 0⟩], [⟨-1, -2, 0, 1⟩, ⟨0, 1, 1, -2⟩, ⟨1, 2, 0, -1⟩, ⟨1, 0, -1, 1⟩, ⟨0, -2, -1, 2⟩], [⟨-1, -1, -1, 2⟩, ⟨0, 0, 1, 0⟩, ⟨1, 0, 1, -1⟩, ⟨1, 0, 0, -1⟩, ⟨0, 0, -1, 0⟩], [⟨-1, -1, 0, 1⟩, ⟨0, 1, 1, -1⟩, ⟨1, 1, 1, -1⟩, ⟨1, 0, 0, 0⟩, ⟨0, -1, -1, 1⟩], [⟨-1, 0, -1, 1⟩, ⟨0, 0, 0, 1⟩, ⟨0, -1, 0, 1⟩, ⟨0, -1, 0, 0⟩, ⟨0, 0, 0, -1⟩]]
def cycs_i3_pmmm : List (List Hurwitz) := [[⟨0, 0, 0, 0⟩], [⟨-2, -1, -1, 2⟩, ⟨0, 0, 1, 1⟩, ⟨2, 1, 2, -2⟩, ⟨2, 1, 1, -3⟩, ⟨0, 0, -1, -1⟩], [⟨-1, -2, -1, 1⟩, ⟨-1, 0, 1, 0⟩, ⟨1, 2, 1, -1⟩, ⟨2, 1, 0, -1⟩, ⟨1, -1, -1, 0⟩], [⟨-1, -1, -1, 1⟩, ⟨-1, 0, 0, 1⟩, ⟨0, 0, 0, 1⟩, ⟨1, 0, 0, 0⟩, ⟨1, 0, 0, -1⟩], [⟨-1, -1, -1, 2⟩, ⟨0, -1, 0, 1⟩, ⟨1, 0, 1, -1⟩, ⟨1, 1, 1, -2⟩, ⟨0, 0, -1, 0⟩], [⟨0, -1, -1, 1⟩, ⟨0, -1, 0, 0⟩, ⟨0, 0, 1, -1⟩, ⟨0, 1, 1, -1⟩, ⟨1, 1, 0, -1⟩]]
def cycs_i3_mmpp : List (List Hurwitz) := [[⟨0, 0, 0, 0⟩], [⟨-1, -1, -2, 2⟩, ⟨0, 0, 1, 1⟩, ⟨1, 0, 1, -2⟩], [⟨-1, -1, -1, 1⟩, ⟨0, 1, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, -1, 0, 0⟩, ⟨-1, 0, -1, 1⟩, ⟨0, 0, 0, 1⟩, ⟨1, 0, 1, -1⟩], [⟨-1, -1, -1, 2⟩, ⟨0, 0, 1, 0⟩, ⟨1, 1, 1, -2⟩, ⟨0, -1, -1, 1⟩, ⟨-1, 0, 0, 1⟩, ⟨1, 1, 1, -1⟩, ⟨1, 0, 0, -1⟩]]
def cycs_i3_mmpm : List (List Hurwitz) := [[⟨0, 0, 0, 0⟩], [⟨-1, -1, 0, 1⟩, ⟨0, 1, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨0, -1, 0, 0⟩, ⟨-1, 0, 0, 1⟩, ⟨1, 1, 1, -1⟩, ⟨1, 0, 0, -1⟩], [⟨0, -1, -1, 1⟩, ⟨0, 0, 1, 0⟩, ⟨1, 1, 1, -2⟩, ⟨0, 0, -1, 0⟩, ⟨0, -1, 0, 1⟩, ⟨0, 1, 1, -1⟩, ⟨1, 1, 0, -1⟩]]
def cycs_i3_mmmp : List (List Hurwitz) := [[⟨0, 0, 0, 0⟩], [⟨0, -1, 0, 2⟩, ⟨1, 0, 1, -2⟩, ⟨0, 1, -1, 0⟩], [⟨-1, -1, -1, 2⟩, ⟨0, 0, 1, 0⟩, ⟨1, 0, 0, -1⟩, ⟨-1, 0, -1, 1⟩, ⟨0, 0, 0, 1⟩, ⟨1, 0, 1, -1⟩, ⟨0, 0, -1, 0⟩], [⟨-1, -1, 0, 1⟩, ⟨1, 1, 1, -2⟩, ⟨0, 0, -1, 1⟩, ⟨0, -1, 0, 1⟩, ⟨0, 0, 1, -1⟩, ⟨1, 1, 0, -1⟩, ⟨0, -1, -1, 1⟩]]
def cycs_i3_mmmm : List (List Hurwitz) := [[⟨0, 0, 0, 0⟩], [⟨0, -1, -2, 2⟩, ⟨0, -1, 1, 0⟩, ⟨1, 2, 1, -2⟩], [⟨-1, -1, -1, 1⟩, ⟨0, 0, 1, 0⟩, ⟨1, 1, 0, -1⟩, ⟨0, -1, -1, 1⟩, ⟨-1, -1, 0, 1⟩, ⟨1, 1, 1, -1⟩, ⟨1, 0, 0, -1⟩], [⟨-1, -1, -1, 2⟩, ⟨1, 0, 1, -1⟩, ⟨0, 1, 0, -1⟩, ⟨0, 0, -1, 1⟩, ⟨0, -1, 0, 1⟩, ⟨1, 1, 1, -2⟩, ⟨0, 0, -1, 0⟩]]

/-- Exact membership predicate in a finite list of doubled `ℕ⁴` quadruples. -/
@[inline] def memDList (x : ℕ × ℕ × ℕ × ℕ) (xs : List (ℕ × ℕ × ℕ × ℕ)) : Bool :=
  xs.any fun y => x.1 == y.1 && x.2.1 == y.2.1 && x.2.2.1 == y.2.2.1 && x.2.2.2 == y.2.2.2

private lemma memDList_eq_true (x : ℕ × ℕ × ℕ × ℕ) (xs : List (ℕ × ℕ × ℕ × ℕ)) :
    memDList x xs = true ↔ x ∈ xs := by
  simp only [memDList, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨y1, y2, y3, y4⟩, hy, ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩⟩
    obtain ⟨x1, x2, x3, x4⟩ := x
    dsimp only at h1 h2 h3 h4
    subst h1; subst h2; subst h3; subst h4
    exact hy
  · intro hx
    exact ⟨x, hx, ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩⟩

/-- Bounded pure-`ℕ` reachability check inside `{N ≤ 27}` towards target quadruples `tgt`. -/
def reachesD (p0 t0 p1 t1 p2 t2 p3 t3 : Bool) (tgt : List (ℕ × ℕ × ℕ × ℕ)) :
    ℕ → ℕ × ℕ × ℕ × ℕ → Bool
  | 0, x => memDList x tgt
  | k + 1, x => memDList x tgt ||
      reachesD p0 t0 p1 t1 p2 t2 p3 t3 tgt k
        (stepD p0 t0 p1 t1 p2 t2 p3 t3 x.1 x.2.1 x.2.2.1 x.2.2.2)

private lemma reachesD_sound (p0 t0 p1 t1 p2 t2 p3 t3 : Bool)
    (hsum : (if t0 then 9 else 1) + (if t1 then 9 else 1) + (if t2 then 9 else 1) + (if t3 then 9 else 1) = 12)
    (tgtH : List Hurwitz) (htgt3 : ∀ x ∈ tgtH, x.norm ≤ 3)
    (k : ℕ) (q : Hurwitz) (hq : q.norm ≤ 27)
    (hreach : reachesD p0 t0 p1 t1 p2 t2 p3 t3 (tgtH.map dblOfH) k (dblOfH q) = true) :
    ∃ m : ℕ, m ≤ k ∧ ((hurwitz2StepL (uOfFlags p0 t0 p1 t1 p2 t2 p3 t3))^[m] q) ∈ tgtH := by
  set u := uOfFlags p0 t0 p1 t1 p2 t2 p3 t3
  have hu3 : u.norm = 3 := uOfFlags_norm3 p0 t0 p1 t1 p2 t2 p3 t3 hsum
  induction k generalizing q with
  | zero =>
    dsimp only [reachesD] at hreach
    rw [memDList_eq_true, List.mem_map] at hreach
    rcases hreach with ⟨x, hx, hxd⟩
    have hx27 : x.norm ≤ 27 := Nat.le_trans (htgt3 x hx) (by omega)
    have hqx : x = q := dblOfH_inj hx27 hq hxd
    subst hqx
    exact ⟨0, le_refl 0, hx⟩
  | succ k ih =>
    dsimp only [reachesD] at hreach
    rw [Bool.or_eq_true] at hreach
    rcases hreach with hmem | hrec
    · rw [memDList_eq_true, List.mem_map] at hmem
      rcases hmem with ⟨x, hx, hxd⟩
      have hx27 : x.norm ≤ 27 := Nat.le_trans (htgt3 x hx) (by omega)
      have hqx : x = q := dblOfH_inj hx27 hq hxd
      subst hqx
      exact ⟨0, Nat.zero_le _, hx⟩
    · rw [stepD_sound p0 t0 p1 t1 p2 t2 p3 t3 hsum q hq] at hrec
      have hq1 : (hurwitz2StepL u q).norm ≤ 27 :=
        ((hurwitz2Step_norm3_contraction_box27 (q := q) hu3).2 hq).1
      obtain ⟨m, hmk, hm_mem⟩ := ih (hurwitz2StepL u q) hq1 hrec
      exact ⟨m + 1, by omega, by simpa only [Function.iterate_succ_apply] using hm_mem⟩

/-- Check all `145` points of `{q : Hurwitz | q.norm ≤ 3}` reach `tgt` within `13` steps. -/
def checkBox3D (p0 t0 p1 t1 p2 t2 p3 t3 : Bool) (tgt : List (ℕ × ℕ × ℕ × ℕ)) : Bool :=
  allLoop 7 fun i3 =>
    let q3 := 253 + i3
    let off := 1 - q3 % 2
    allLoop 4 fun i0 =>
      let q0 := 253 + off + 2 * i0
      if 259 < q0 then true else
      allLoop 4 fun i1 =>
        let q1 := 253 + off + 2 * i1
        if 259 < q1 then true else
        allLoop 4 fun i2 =>
          let q2 := 253 + off + 2 * i2
          if 259 < q2 then true else
          if 12 < nrm4D q0 q1 q2 q3 then true else
          reachesD p0 t0 p1 t1 p2 t2 p3 t3 tgt 13 (q0, q1, q2, q3)

/-- Check cyclic closure of a `ℕ⁴` chain under a single doubled step map. -/
def checkChainD (step : ℕ × ℕ × ℕ × ℕ → ℕ × ℕ × ℕ × ℕ) (hd : ℕ × ℕ × ℕ × ℕ) :
    List (ℕ × ℕ × ℕ × ℕ) → Bool
  | [] => false
  | [x] =>
    let y := step x
    y.1 == hd.1 && y.2.1 == hd.2.1 && y.2.2.1 == hd.2.2.1 && y.2.2.2 == hd.2.2.2
  | x :: y :: xs =>
    let sx := step x
    (sx.1 == y.1 && sx.2.1 == y.2.1 && sx.2.2.1 == y.2.2.1 && sx.2.2.2 == y.2.2.2) &&
    checkChainD step hd (y :: xs)

private lemma checkChainD_sound (step : ℕ × ℕ × ℕ × ℕ → ℕ × ℕ × ℕ × ℕ)
    (hd : Hurwitz) (l : List Hurwitz)
    (hc : checkChainD step (dblOfH hd) (l.map dblOfH) = true) :
    (∀ (j : ℕ) (hj : j + 1 < l.length), step (dblOfH l[j]) = dblOfH l[j + 1]) ∧
    (∀ (hne : l ≠ []), step (dblOfH (l[l.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.zero_lt_one))) = dblOfH hd) := by
  induction l with
  | nil => simp [checkChainD] at hc
  | cons x xs ih =>
    cases xs with
    | nil =>
      dsimp only [List.map, checkChainD] at hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      have heq : step (dblOfH x) = dblOfH hd := by
        obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hc
        rcases hst : step (dblOfH x) with ⟨s1, s2, s3, s4⟩
        rcases hhd : dblOfH hd with ⟨d1, d2, d3, d4⟩
        rw [hst, hhd] at h1 h2 h3 h4
        dsimp only at h1 h2 h3 h4
        subst h1; subst h2; subst h3; subst h4; rfl
      refine ⟨fun j hj => by simp at hj, fun _ => heq⟩
    | cons y ys =>
      dsimp only [List.map, checkChainD] at hc
      rw [Bool.and_eq_true] at hc
      rcases hc with ⟨hxy, htail⟩
      simp only [Bool.and_eq_true, beq_iff_eq] at hxy
      have hstep_xy : step (dblOfH x) = dblOfH y := by
        obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hxy
        rcases hst : step (dblOfH x) with ⟨s1, s2, s3, s4⟩
        rcases hyy : dblOfH y with ⟨y1, y2, y3, y4⟩
        rw [hst, hyy] at h1 h2 h3 h4
        dsimp only at h1 h2 h3 h4
        subst h1; subst h2; subst h3; subst h4; rfl
      obtain ⟨ih_adj, ih_last⟩ := ih htail
      refine ⟨fun j hj => ?_, fun _ => ?_⟩
      · cases j with
        | zero => exact hstep_xy
        | succ j' => exact ih_adj j' (Nat.succ_lt_succ_iff.mp hj)
      · exact ih_last (List.cons_ne_nil y ys)

/-- Combined pure-`Bool` checker for one base half-integer map's cycle list and `box3` capture. -/
def checkBaseBox3 (p0 t0 p1 t1 p2 t2 p3 t3 : Bool) (cycs : List (List Hurwitz)) : Bool :=
  let step := fun q : ℕ × ℕ × ℕ × ℕ => stepD p0 t0 p1 t1 p2 t2 p3 t3 q.1 q.2.1 q.2.2.1 q.2.2.2
  cycs.all (fun c => match c with
    | [] => false
    | hd :: _ => checkChainD step (dblOfH hd) (c.map dblOfH)) &&
  checkBox3D p0 t0 p1 t1 p2 t2 p3 t3 (cycs.flatten.map dblOfH)

/-- A closed minimal periodic orbit `c` under `f : Hurwitz → Hurwitz`. -/
def IsClosedCycle (f : Hurwitz → Hurwitz) (c : List Hurwitz) : Prop :=
  c ≠ [] ∧ c.Nodup ∧
  ∀ (i : ℕ) (hi : i < c.length),
    f c[i] = c[(i + 1) % c.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le i) hi))

/-- Complete exact cycle classification predicate for `f : Hurwitz → Hurwitz`:
disjoint closed cycles `cycs` attracting every `q : Hurwitz`. -/
def HasExactCycles (f : Hurwitz → Hurwitz) (cycs : List (List Hurwitz)) : Prop :=
  cycs.flatten.Nodup ∧
  (∀ c ∈ cycs, IsClosedCycle f c) ∧
  (∀ q : Hurwitz, ∃ k : ℕ, f^[k] q ∈ cycs.flatten)

private lemma flatten_nodup_mem {α : Type*} {ls : List (List α)} {c : List α}
    (hnd : ls.flatten.Nodup) (hc : c ∈ ls) : c.Nodup := by
  induction ls with
  | nil => simp at hc
  | cons a as ih =>
    simp only [List.flatten_cons, List.nodup_append] at hnd
    rcases List.mem_cons.mp hc with rfl | hmem
    · exact hnd.1
    · exact ih hnd.2.1 hmem

private lemma isClosedCycle_iterate_get {f : Hurwitz → Hurwitz} {c : List Hurwitz}
    (hc : IsClosedCycle f c) (k i : ℕ) (hi : i < c.length) :
    f^[k] c[i] = c[(i + k) % c.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le i) hi)) := by
  induction k generalizing i with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Nat.add_zero]
    simp only [Nat.mod_eq_of_lt hi]
  | succ k ih =>
    rw [Function.iterate_succ_apply, hc.2.2 i hi]
    have hlt := Nat.mod_lt (i + 1) (Nat.lt_of_le_of_lt (Nat.zero_le i) hi)
    rw [ih ((i + 1) % c.length) hlt]
    have hidx : ((i + 1) % c.length + k) % c.length = (i + (k + 1)) % c.length := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc, Nat.add_comm 1 k]
    simp only [hidx]

theorem hasExactCycles_map_equiv {f g : Hurwitz → Hurwitz} {cycs : List (List Hurwitz)}
    (hf : HasExactCycles f cycs) (φ ψ : Hurwitz → Hurwitz)
    (hψφ : ∀ q, ψ (φ q) = q) (hφψ : ∀ q, φ (ψ q) = q)
    (hconj : ∀ q, φ (f q) = g (φ q)) :
    HasExactCycles g (cycs.map (List.map φ)) := by
  have hφ_inj : Function.Injective φ := fun x y hxy => by
    have := congrArg ψ hxy
    rwa [hψφ, hψφ] at this
  have hconj_it : ∀ (k : ℕ) (q : Hurwitz), φ (f^[k] q) = g^[k] (φ q) := by
    intro k
    induction k with
    | zero => intro q; rfl
    | succ k ih =>
      intro q
      rw [Function.iterate_succ_apply', hconj, ih, Function.iterate_succ_apply']
  have hflat : (cycs.map (List.map φ)).flatten = cycs.flatten.map φ := by
    induction cycs with
    | nil => rfl
    | cons c cs ih => simp [List.map, List.flatten]
  refine ⟨?_, ?_, ?_⟩
  · rw [hflat]
    exact hf.1.map hφ_inj
  · intro c' hc'
    rw [List.mem_map] at hc'
    rcases hc' with ⟨c, hc_mem, rfl⟩
    have hc := hf.2.1 c hc_mem
    refine ⟨?_, hc.2.1.map hφ_inj, ?_⟩
    · intro hnil
      rw [List.map_eq_nil_iff] at hnil
      exact hc.1 hnil
    · intro i hi
      rw [List.length_map] at hi
      simp only [List.getElem_map, List.length_map]
      rw [← hconj, hc.2.2 i hi]
  · intro q
    obtain ⟨k, hk⟩ := hf.2.2 (ψ q)
    refine ⟨k, ?_⟩
    have hmem : φ (f^[k] (ψ q)) ∈ cycs.flatten.map φ := List.mem_map_of_mem hk
    rw [hconj_it, hφψ] at hmem
    rwa [hflat]

/-- Every periodic point under a map satisfying `HasExactCycles` belongs to one of the listed
cycles, with period divisible by the cycle length; and every orbit enters a unique cycle forever. -/
theorem hasExactCycles_periodic_and_orbit_classification {f : Hurwitz → Hurwitz}
    {cycs : List (List Hurwitz)} (hf : HasExactCycles f cycs) :
    (∀ q : Hurwitz, ∃ c ∈ cycs, ∃ k : ℕ, ∀ n : ℕ, k ≤ n → f^[n] q ∈ c) ∧
    (∀ q : Hurwitz, ∀ p : ℕ, 1 ≤ p → (f^[p] q = q ↔ ∃ c ∈ cycs, q ∈ c ∧ c.length ∣ p)) := by
  have hc_inv : ∀ c ∈ cycs, ∀ x ∈ c, ∀ t : ℕ, f^[t] x ∈ c := by
    intro c hc_mem x hx t
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    rw [isClosedCycle_iterate_get (hf.2.1 c hc_mem) t i hi]
    exact List.getElem_mem _
  constructor
  · intro q
    obtain ⟨k, hk⟩ := hf.2.2 q
    rw [List.mem_flatten] at hk
    rcases hk with ⟨c, hc_mem, hxc⟩
    refine ⟨c, hc_mem, k, fun n hn => ?_⟩
    obtain ⟨t, rfl⟩ : ∃ t, n = k + t := ⟨n - k, by omega⟩
    rw [Nat.add_comm, Function.iterate_add_apply]
    exact hc_inv c hc_mem _ hxc t
  · intro q p hp
    constructor
    · intro hper
      obtain ⟨k, hk⟩ := hf.2.2 q
      rw [List.mem_flatten] at hk
      rcases hk with ⟨c, hc_mem, hxc⟩
      have hmul_fix : ∀ t : ℕ, f^[t * p] q = q := by
        intro t
        induction t with
        | zero => simp
        | succ t ih => rw [Nat.succ_mul, Function.iterate_add_apply, hper, ih]
      have hq_in_c : q ∈ c := by
        have hstep : f^[k * p - k] (f^[k] q) ∈ c := hc_inv c hc_mem _ hxc _
        have hle : k ≤ k * p := Nat.le_mul_of_pos_right k hp
        rw [← Function.iterate_add_apply, show k * p - k + k = k * p by omega, hmul_fix k] at hstep
        exact hstep
      refine ⟨c, hc_mem, hq_in_c, ?_⟩
      obtain ⟨i, hi, hci⟩ := List.getElem_of_mem hq_in_c
      have hc := hf.2.1 c hc_mem
      have hper_i : f^[p] c[i] = c[i] := by rw [hci, hper]
      rw [isClosedCycle_iterate_get hc p i hi] at hper_i
      have hmod : (i + p) % c.length = i := (List.Nodup.getElem_inj_iff hc.2.1).mp hper_i
      have hmod2 : (i + p) % c.length = i % c.length := by rw [hmod, Nat.mod_eq_of_lt hi]
      have hdvd : (c.length : ℤ) ∣ ((i + p : ℕ) : ℤ) - (i : ℤ) := by
        rw [Int.dvd_iff_emod_eq_zero, Int.sub_emod]
        have h1 : (((i + p : ℕ) : ℤ) % (c.length : ℤ)) = (((i + p) % c.length : ℕ) : ℤ) := by norm_cast
        have h2 : ((i : ℤ) % (c.length : ℤ)) = ((i % c.length : ℕ) : ℤ) := by norm_cast
        rw [h1, h2, hmod2]; simp
      have hdvdZ : (c.length : ℤ) ∣ (p : ℤ) := by
        simpa [show ((i + p : ℕ) : ℤ) - (i : ℤ) = (p : ℤ) by omega] using hdvd
      exact Int.natCast_dvd_natCast.mp hdvdZ
    · rintro ⟨c, hc_mem, hqc, ⟨m, rfl⟩⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hqc
      have hc := hf.2.1 c hc_mem
      rw [isClosedCycle_iterate_get hc (c.length * m) i hi]
      congr 1
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]

private lemma hasExactCycles_of_cert (p0 t0 p1 t1 p2 t2 p3 t3 : Bool)
    (cycs : List (List Hurwitz))
    (hmem : (p0, t0, p1, t1, p2, t2, p3, t3) ∈ base24Flagged.map Prod.snd)
    (hnodup : cycs.flatten.Nodup)
    (hall3 : ∀ x ∈ cycs.flatten, x.norm ≤ 3)
    (hbool : checkBaseBox3 p0 t0 p1 t1 p2 t2 p3 t3 cycs = true) :
    HasExactCycles (hurwitz2StepL (uOfFlags p0 t0 p1 t1 p2 t2 p3 t3)) cycs := by
  have hsum : (if t0 then 9 else 1) + (if t1 then 9 else 1) + (if t2 then 9 else 1) + (if t3 then 9 else 1) = 12 := by
    have hall : (base24Flagged.map Prod.snd).all (fun f =>
        decide ((if f.2.1 then 9 else 1) + (if f.2.2.2.1 then 9 else 1) +
          (if f.2.2.2.2.2.1 then 9 else 1) + (if f.2.2.2.2.2.2.2 then 9 else 1) = 12)) = true := by decide
    exact decide_eq_true_eq.mp (List.all_eq_true.mp hall _ hmem)
  set u := uOfFlags p0 t0 p1 t1 p2 t2 p3 t3
  have hu3 : u.norm = 3 := uOfFlags_norm3 p0 t0 p1 t1 p2 t2 p3 t3 hsum
  dsimp only [checkBaseBox3] at hbool
  rw [Bool.and_eq_true] at hbool
  rcases hbool with ⟨hchains, hbox3⟩
  refine ⟨hnodup, ?_, ?_⟩
  · intro c hc_mem
    have hch := List.all_eq_true.mp hchains c hc_mem
    have hnd_c : c.Nodup := flatten_nodup_mem hnodup hc_mem
    cases c with
    | nil => simp at hch
    | cons hd tl =>
      refine ⟨List.cons_ne_nil hd tl, hnd_c, ?_⟩
      dsimp only at hch
      obtain ⟨h_adj, h_last⟩ := checkChainD_sound
        (fun q : ℕ × ℕ × ℕ × ℕ => stepD p0 t0 p1 t1 p2 t2 p3 t3 q.1 q.2.1 q.2.2.1 q.2.2.2)
        hd (hd :: tl) hch
      intro i hi
      have hxi3 : (hd :: tl)[i].norm ≤ 3 :=
        hall3 _ (List.mem_flatten.mpr ⟨hd :: tl, hc_mem, List.getElem_mem hi⟩)
      have hxi27 : (hd :: tl)[i].norm ≤ 27 := Nat.le_trans hxi3 (by omega)
      have hstep_nrm : (hurwitz2StepL u (hd :: tl)[i]).norm ≤ 27 :=
        ((hurwitz2Step_norm3_contraction_box27 (q := (hd :: tl)[i]) hu3).2 hxi27).1
      have hmod_lt : (i + 1) % (hd :: tl).length < (hd :: tl).length :=
        Nat.mod_lt _ (List.length_pos_of_ne_nil (List.cons_ne_nil hd tl))
      have hnext3 : (hd :: tl)[(i + 1) % (hd :: tl).length].norm ≤ 3 :=
        hall3 _ (List.mem_flatten.mpr ⟨hd :: tl, hc_mem, List.getElem_mem hmod_lt⟩)
      have hnext27 : (hd :: tl)[(i + 1) % (hd :: tl).length].norm ≤ 27 := Nat.le_trans hnext3 (by omega)
      have hdbl_eq : dblOfH (hurwitz2StepL u (hd :: tl)[i]) =
          dblOfH (hd :: tl)[(i + 1) % (hd :: tl).length] := by
        rw [← stepD_sound p0 t0 p1 t1 p2 t2 p3 t3 hsum (hd :: tl)[i] hxi27]
        by_cases hlt : i + 1 < (hd :: tl).length
        · have hmod : (i + 1) % (hd :: tl).length = i + 1 := Nat.mod_eq_of_lt hlt
          have := h_adj i hlt
          simp only [hmod]
          exact this
        · have heq_len : i + 1 = (hd :: tl).length := by omega
          have hmod : (i + 1) % (hd :: tl).length = 0 := by rw [heq_len, Nat.mod_self]
          have hi_last : i = (hd :: tl).length - 1 := by omega
          have := h_last (List.cons_ne_nil hd tl)
          simp only [hmod, ← hi_last] at this ⊢
          exact this
      exact dblOfH_inj hstep_nrm hnext27 hdbl_eq
  · intro q
    obtain ⟨k, hk3⟩ := base24_eventually_box3 p0 t0 p1 t1 p2 t2 p3 t3 hmem q
    set z := (hurwitz2StepL u)^[k] q
    have hz27 : z.norm ≤ 27 := Nat.le_trans hk3 (by omega)
    have h4 := four_mul_normZ z
    rw [← norm_cast] at h4
    have hz12 : (4 * z.norm : ℤ) ≤ 12 := by exact_mod_cast (show 4 * z.norm ≤ 12 by omega)
    set q0 := (dblOfH z).1; set q1 := (dblOfH z).2.1
    set q2 := (dblOfH z).2.2.1; set q3 := (dblOfH z).2.2.2
    have hq3_rng : 253 ≤ q3 ∧ q3 ≤ 259 := by
      dsimp only [q3, dblOfH]
      have : -3 ≤ z.d ∧ z.d ≤ 3 := by
        constructor <;> nlinarith only [h4, hz12, sq_nonneg (2 * z.a + z.d), sq_nonneg (2 * z.b + z.d), sq_nonneg (2 * z.c + z.d)]
      omega
    have hq0_rng : 253 ≤ q0 ∧ q0 ≤ 259 := by
      dsimp only [q0, dblOfH]
      have : -3 ≤ 2 * z.a + z.d ∧ 2 * z.a + z.d ≤ 3 := by
        constructor <;> nlinarith only [h4, hz12, sq_nonneg (2 * z.b + z.d), sq_nonneg (2 * z.c + z.d), sq_nonneg z.d]
      omega
    have hq1_rng : 253 ≤ q1 ∧ q1 ≤ 259 := by
      dsimp only [q1, dblOfH]
      have : -3 ≤ 2 * z.b + z.d ∧ 2 * z.b + z.d ≤ 3 := by
        constructor <;> nlinarith only [h4, hz12, sq_nonneg (2 * z.a + z.d), sq_nonneg (2 * z.c + z.d), sq_nonneg z.d]
      omega
    have hq2_rng : 253 ≤ q2 ∧ q2 ≤ 259 := by
      dsimp only [q2, dblOfH]
      have : -3 ≤ 2 * z.c + z.d ∧ 2 * z.c + z.d ≤ 3 := by
        constructor <;> nlinarith only [h4, hz12, sq_nonneg (2 * z.a + z.d), sq_nonneg (2 * z.b + z.d), sq_nonneg z.d]
      omega
    rcases box27_dbl_bounds hz27 with ⟨h0a, _, h1a, _, h2a, _, h3a, _⟩
    have hq0Z : (q0 : ℤ) = 2 * z.a + z.d + 256 := by dsimp only [q0, dblOfH]; omega
    have hq1Z : (q1 : ℤ) = 2 * z.b + z.d + 256 := by dsimp only [q1, dblOfH]; omega
    have hq2Z : (q2 : ℤ) = 2 * z.c + z.d + 256 := by dsimp only [q2, dblOfH]; omega
    have hq3Z : (q3 : ℤ) = z.d + 256 := by dsimp only [q3, dblOfH]; omega
    have hpar0 : q0 % 2 = q3 % 2 := nat_mod2_eq (by rw [hq0Z, hq3Z]; omega)
    have hpar1 : q1 % 2 = q3 % 2 := nat_mod2_eq (by rw [hq1Z, hq3Z]; omega)
    have hpar2 : q2 % 2 = q3 % 2 := nat_mod2_eq (by rw [hq2Z, hq3Z]; omega)
    have mod2_eq : ∀ x y : ℕ, 253 ≤ x → x ≤ 259 → x % 2 = y % 2 →
        253 + (1 - y % 2) + 2 * ((x - (253 + (1 - y % 2))) / 2) = x := by
      intro x y hx1 hx2 hxy
      rcases Nat.mod_two_eq_zero_or_one y with hy | hy <;> simp only [hy] <;> omega
    dsimp only [checkBox3D] at hbox3
    have l3 := (allLoop_eq_true 7 _).mp hbox3 (q3 - 253) (by omega)
    rw [show 253 + (q3 - 253) = q3 by omega] at l3
    set off := 1 - q3 % 2
    have hq0_eq : 253 + off + 2 * ((q0 - (253 + off)) / 2) = q0 := mod2_eq q0 q3 hq0_rng.1 hq0_rng.2 hpar0
    have hq1_eq : 253 + off + 2 * ((q1 - (253 + off)) / 2) = q1 := mod2_eq q1 q3 hq1_rng.1 hq1_rng.2 hpar1
    have hq2_eq : 253 + off + 2 * ((q2 - (253 + off)) / 2) = q2 := mod2_eq q2 q3 hq2_rng.1 hq2_rng.2 hpar2
    have l0 := (allLoop_eq_true 4 _).mp l3 ((q0 - (253 + off)) / 2) (by omega)
    rw [hq0_eq] at l0
    simp only [show ¬ 259 < q0 by omega, ↓reduceIte] at l0
    have l1 := (allLoop_eq_true 4 _).mp l0 ((q1 - (253 + off)) / 2) (by omega)
    rw [hq1_eq] at l1
    simp only [show ¬ 259 < q1 by omega, ↓reduceIte] at l1
    have l2 := (allLoop_eq_true 4 _).mp l1 ((q2 - (253 + off)) / 2) (by omega)
    rw [hq2_eq] at l2
    simp only [show ¬ 259 < q2 by omega, ↓reduceIte] at l2
    have hnrm := nrm4D_dblOfH hz27
    change nrm4D q0 q1 q2 q3 = 4 * z.norm at hnrm
    have hnot12 : ¬ 12 < nrm4D q0 q1 q2 q3 := by omega
    simp only [hnot12, ↓reduceIte] at l2
    obtain ⟨m, _, hm_mem⟩ := reachesD_sound p0 t0 p1 t1 p2 t2 p3 t3 hsum cycs.flatten hall3 13 z hz27 l2
    exact ⟨m + k, by rw [Function.iterate_add_apply]; exact hm_mem⟩

private lemma cert_box3_rpos_ppp : checkBaseBox3 true true true false true false true false cycs_rpos_ppp = true := rfl
private lemma cert_box3_rpos_ppm : checkBaseBox3 true true true false true false false false cycs_rpos_ppm = true := rfl
private lemma cert_box3_rpos_pmm : checkBaseBox3 true true true false false false false false cycs_rpos_pmm = true := rfl
private lemma cert_box3_rpos_mmm : checkBaseBox3 true true false false false false false false cycs_rpos_mmm = true := rfl
private lemma cert_box3_rneg_ppp : checkBaseBox3 false true true false true false true false cycs_rneg_ppp = true := rfl
private lemma cert_box3_rneg_ppm : checkBaseBox3 false true true false true false false false cycs_rneg_ppm = true := rfl
private lemma cert_box3_rneg_pmm : checkBaseBox3 false true true false false false false false cycs_rneg_pmm = true := rfl
private lemma cert_box3_rneg_mmm : checkBaseBox3 false true false false false false false false cycs_rneg_mmm = true := rfl
private lemma cert_box3_i3_pppp : checkBaseBox3 true false true true true false true false cycs_i3_pppp = true := rfl
private lemma cert_box3_i3_pppm : checkBaseBox3 true false true true true false false false cycs_i3_pppm = true := rfl
private lemma cert_box3_i3_ppmp : checkBaseBox3 true false true true false false true false cycs_i3_ppmp = true := rfl
private lemma cert_box3_i3_ppmm : checkBaseBox3 true false true true false false false false cycs_i3_ppmm = true := rfl
private lemma cert_box3_i3_mppp : checkBaseBox3 false false true true true false true false cycs_i3_mppp = true := rfl
private lemma cert_box3_i3_mppm : checkBaseBox3 false false true true true false false false cycs_i3_mppm = true := rfl
private lemma cert_box3_i3_mpmp : checkBaseBox3 false false true true false false true false cycs_i3_mpmp = true := rfl
private lemma cert_box3_i3_mpmm : checkBaseBox3 false false true true false false false false cycs_i3_mpmm = true := rfl
private lemma cert_box3_i3_pmpp : checkBaseBox3 true false false true true false true false cycs_i3_pmpp = true := rfl
private lemma cert_box3_i3_pmpm : checkBaseBox3 true false false true true false false false cycs_i3_pmpm = true := rfl
private lemma cert_box3_i3_pmmp : checkBaseBox3 true false false true false false true false cycs_i3_pmmp = true := rfl
private lemma cert_box3_i3_pmmm : checkBaseBox3 true false false true false false false false cycs_i3_pmmm = true := rfl
private lemma cert_box3_i3_mmpp : checkBaseBox3 false false false true true false true false cycs_i3_mmpp = true := rfl
private lemma cert_box3_i3_mmpm : checkBaseBox3 false false false true true false false false cycs_i3_mmpm = true := rfl
private lemma cert_box3_i3_mmmp : checkBaseBox3 false false false true false false true false cycs_i3_mmmp = true := rfl
private lemma cert_box3_i3_mmmm : checkBaseBox3 false false false true false false false false cycs_i3_mmmm = true := rfl

private lemma exact_rpos_ppp : HasExactCycles (hurwitz2StepL (uOfFlags true true true false true false true false)) cycs_rpos_ppp := by
  refine hasExactCycles_of_cert true true true false true false true false cycs_rpos_ppp (by decide) (by decide) ?_ cert_box3_rpos_ppp
  have hall : cycs_rpos_ppp.flatten.all (fun x => decide (x.norm ≤ 3)) = true := by decide
  exact fun x hx => decide_eq_true_eq.mp (List.all_eq_true.mp hall x hx)
private lemma exact_rpos_ppm : HasExactCycles (hurwitz2StepL (uOfFlags true true true false true false false false)) cycs_rpos_ppm := by
  refine hasExactCycles_of_cert true true true false true false false false cycs_rpos_ppm (by decide) (by decide) ?_ cert_box3_rpos_ppm
  have hall : cycs_rpos_ppm.flatten.all (fun x => decide (x.norm ≤ 3)) = true := by decide
  exact fun x hx => decide_eq_true_eq.mp (List.all_eq_true.mp hall x hx)
private lemma exact_rpos_pmm : HasExactCycles (hurwitz2StepL (uOfFlags true true true false false false false false)) cycs_rpos_pmm := by
  refine hasExactCycles_of_cert true true true false false false false false cycs_rpos_pmm (by decide) (by decide) ?_ cert_box3_rpos_pmm
  have hall : cycs_rpos_pmm.flatten.all (fun x => decide (x.norm ≤ 3)) = true := by decide
  exact fun x hx => decide_eq_true_eq.mp (List.all_eq_true.mp hall x hx)
private lemma exact_rpos_mmm : HasExactCycles (hurwitz2StepL (uOfFlags true true false false false false false false)) cycs_rpos_mmm := by
  refine hasExactCycles_of_cert true true false false false false false false cycs_rpos_mmm (by decide) (by decide) ?_ cert_box3_rpos_mmm
  have hall : cycs_rpos_mmm.flatten.all (fun x => decide (x.norm ≤ 3)) = true := by decide
  exact fun x hx => decide_eq_true_eq.mp (List.all_eq_true.mp hall x hx)
private lemma exact_rneg_ppp : HasExactCycles (hurwitz2StepL (uOfFlags false true true false true false true false)) cycs_rneg_ppp := by
  refine hasExactCycles_of_cert false true true false true false true false cycs_rneg_ppp (by decide) (by decide) ?_ cert_box3_rneg_ppp
  have hall : cycs_rneg_ppp.flatten.all (fun x => decide (x.norm ≤ 3)) = true := by decide
  exact fun x hx => decide_eq_true_eq.mp (List.all_eq_true.mp hall x hx)
private lemma exact_rneg_ppm : HasExactCycles (hurwitz2StepL (uOfFlags false true true false true false false false)) cycs_rneg_ppm := by
  refine hasExactCycles_of_cert false true true false true false false false cycs_rneg_ppm (by decide) (by decide) ?_ cert_box3_rneg_ppm
  have hall : cycs_rneg_ppm.flatten.all (fun x => decide (x.norm ≤ 3)) = true := by decide
  exact fun x hx => decide_eq_true_eq.mp (List.all_eq_true.mp hall x hx)
private lemma exact_rneg_pmm : HasExactCycles (hurwitz2StepL (uOfFlags false true true false false false false false)) cycs_rneg_pmm := by
  refine hasExactCycles_of_cert false true true false false false false false cycs_rneg_pmm (by decide) (by decide) ?_ cert_box3_rneg_pmm
  have hall : cycs_rneg_pmm.flatten.all (fun x => decide (x.norm ≤ 3)) = true := by decide
  exact fun x hx => decide_eq_true_eq.mp (List.all_eq_true.mp hall x hx)
private lemma exact_rneg_mmm : HasExactCycles (hurwitz2StepL (uOfFlags false true false false false false false false)) cycs_rneg_mmm := by
  refine hasExactCycles_of_cert false true false false false false false false cycs_rneg_mmm (by decide) (by decide) ?_ cert_box3_rneg_mmm
  have hall : cycs_rneg_mmm.flatten.all (fun x => decide (x.norm ≤ 3)) = true := by decide
  exact fun x hx => decide_eq_true_eq.mp (List.all_eq_true.mp hall x hx)
private lemma exact_i3_pppp : HasExactCycles (hurwitz2StepL (uOfFlags true false true true true false true false)) cycs_i3_pppp := by
  refine hasExactCycles_of_cert true false true true true false true false cycs_i3_pppp (by decide) (by decide) ?_ cert_box3_i3_pppp
  have hall : cycs_i3_pppp.flatten.all (fun x => decide (x.norm ≤ 3)) = true := by decide
  exact fun x hx => decide_eq_true_eq.mp (List.all_eq_true.mp hall x hx)
private lemma exact_i3_pppm : HasExactCycles (hurwitz2StepL (uOfFlags true false true true true false false false)) cycs_i3_pppm := by
  refine hasExactCycles_of_cert true false true true true false false false cycs_i3_pppm (by decide) (by decide) ?_ cert_box3_i3_pppm
  have hall : cycs_i3_pppm.flatten.all (fun x => decide (x.norm ≤ 3)) = true := by decide
  exact fun x hx => decide_eq_true_eq.mp (List.all_eq_true.mp hall x hx)
private lemma exact_i3_ppmp : HasExactCycles (hurwitz2StepL (uOfFlags true false true true false false true false)) cycs_i3_ppmp := by
  refine hasExactCycles_of_cert true false true true false false true false cycs_i3_ppmp (by decide) (by decide) ?_ cert_box3_i3_ppmp
  have hall : cycs_i3_ppmp.flatten.all (fun x => decide (x.norm ≤ 3)) = true := by decide
  exact fun x hx => decide_eq_true_eq.mp (List.all_eq_true.mp hall x hx)
private lemma exact_i3_ppmm : HasExactCycles (hurwitz2StepL (uOfFlags true false true true false false false false)) cycs_i3_ppmm := by
  refine hasExactCycles_of_cert true false true true false false false false cycs_i3_ppmm (by decide) (by decide) ?_ cert_box3_i3_ppmm
  have hall : cycs_i3_ppmm.flatten.all (fun x => decide (x.norm ≤ 3)) = true := by decide
  exact fun x hx => decide_eq_true_eq.mp (List.all_eq_true.mp hall x hx)
private lemma exact_i3_mppp : HasExactCycles (hurwitz2StepL (uOfFlags false false true true true false true false)) cycs_i3_mppp := by
  refine hasExactCycles_of_cert false false true true true false true false cycs_i3_mppp (by decide) (by decide) ?_ cert_box3_i3_mppp
  have hall : cycs_i3_mppp.flatten.all (fun x => decide (x.norm ≤ 3)) = true := by decide
  exact fun x hx => decide_eq_true_eq.mp (List.all_eq_true.mp hall x hx)
private lemma exact_i3_mppm : HasExactCycles (hurwitz2StepL (uOfFlags false false true true true false false false)) cycs_i3_mppm := by
  refine hasExactCycles_of_cert false false true true true false false false cycs_i3_mppm (by decide) (by decide) ?_ cert_box3_i3_mppm
  have hall : cycs_i3_mppm.flatten.all (fun x => decide (x.norm ≤ 3)) = true := by decide
  exact fun x hx => decide_eq_true_eq.mp (List.all_eq_true.mp hall x hx)
private lemma exact_i3_mpmp : HasExactCycles (hurwitz2StepL (uOfFlags false false true true false false true false)) cycs_i3_mpmp := by
  refine hasExactCycles_of_cert false false true true false false true false cycs_i3_mpmp (by decide) (by decide) ?_ cert_box3_i3_mpmp
  have hall : cycs_i3_mpmp.flatten.all (fun x => decide (x.norm ≤ 3)) = true := by decide
  exact fun x hx => decide_eq_true_eq.mp (List.all_eq_true.mp hall x hx)
private lemma exact_i3_mpmm : HasExactCycles (hurwitz2StepL (uOfFlags false false true true false false false false)) cycs_i3_mpmm := by
  refine hasExactCycles_of_cert false false true true false false false false cycs_i3_mpmm (by decide) (by decide) ?_ cert_box3_i3_mpmm
  have hall : cycs_i3_mpmm.flatten.all (fun x => decide (x.norm ≤ 3)) = true := by decide
  exact fun x hx => decide_eq_true_eq.mp (List.all_eq_true.mp hall x hx)
private lemma exact_i3_pmpp : HasExactCycles (hurwitz2StepL (uOfFlags true false false true true false true false)) cycs_i3_pmpp := by
  refine hasExactCycles_of_cert true false false true true false true false cycs_i3_pmpp (by decide) (by decide) ?_ cert_box3_i3_pmpp
  have hall : cycs_i3_pmpp.flatten.all (fun x => decide (x.norm ≤ 3)) = true := by decide
  exact fun x hx => decide_eq_true_eq.mp (List.all_eq_true.mp hall x hx)
private lemma exact_i3_pmpm : HasExactCycles (hurwitz2StepL (uOfFlags true false false true true false false false)) cycs_i3_pmpm := by
  refine hasExactCycles_of_cert true false false true true false false false cycs_i3_pmpm (by decide) (by decide) ?_ cert_box3_i3_pmpm
  have hall : cycs_i3_pmpm.flatten.all (fun x => decide (x.norm ≤ 3)) = true := by decide
  exact fun x hx => decide_eq_true_eq.mp (List.all_eq_true.mp hall x hx)
private lemma exact_i3_pmmp : HasExactCycles (hurwitz2StepL (uOfFlags true false false true false false true false)) cycs_i3_pmmp := by
  refine hasExactCycles_of_cert true false false true false false true false cycs_i3_pmmp (by decide) (by decide) ?_ cert_box3_i3_pmmp
  have hall : cycs_i3_pmmp.flatten.all (fun x => decide (x.norm ≤ 3)) = true := by decide
  exact fun x hx => decide_eq_true_eq.mp (List.all_eq_true.mp hall x hx)
private lemma exact_i3_pmmm : HasExactCycles (hurwitz2StepL (uOfFlags true false false true false false false false)) cycs_i3_pmmm := by
  refine hasExactCycles_of_cert true false false true false false false false cycs_i3_pmmm (by decide) (by decide) ?_ cert_box3_i3_pmmm
  have hall : cycs_i3_pmmm.flatten.all (fun x => decide (x.norm ≤ 3)) = true := by decide
  exact fun x hx => decide_eq_true_eq.mp (List.all_eq_true.mp hall x hx)
private lemma exact_i3_mmpp : HasExactCycles (hurwitz2StepL (uOfFlags false false false true true false true false)) cycs_i3_mmpp := by
  refine hasExactCycles_of_cert false false false true true false true false cycs_i3_mmpp (by decide) (by decide) ?_ cert_box3_i3_mmpp
  have hall : cycs_i3_mmpp.flatten.all (fun x => decide (x.norm ≤ 3)) = true := by decide
  exact fun x hx => decide_eq_true_eq.mp (List.all_eq_true.mp hall x hx)
private lemma exact_i3_mmpm : HasExactCycles (hurwitz2StepL (uOfFlags false false false true true false false false)) cycs_i3_mmpm := by
  refine hasExactCycles_of_cert false false false true true false false false cycs_i3_mmpm (by decide) (by decide) ?_ cert_box3_i3_mmpm
  have hall : cycs_i3_mmpm.flatten.all (fun x => decide (x.norm ≤ 3)) = true := by decide
  exact fun x hx => decide_eq_true_eq.mp (List.all_eq_true.mp hall x hx)
private lemma exact_i3_mmmp : HasExactCycles (hurwitz2StepL (uOfFlags false false false true false false true false)) cycs_i3_mmmp := by
  refine hasExactCycles_of_cert false false false true false false true false cycs_i3_mmmp (by decide) (by decide) ?_ cert_box3_i3_mmmp
  have hall : cycs_i3_mmmp.flatten.all (fun x => decide (x.norm ≤ 3)) = true := by decide
  exact fun x hx => decide_eq_true_eq.mp (List.all_eq_true.mp hall x hx)
private lemma exact_i3_mmmm : HasExactCycles (hurwitz2StepL (uOfFlags false false false true false false false false)) cycs_i3_mmmm := by
  refine hasExactCycles_of_cert false false false true false false false false cycs_i3_mmmm (by decide) (by decide) ?_ cert_box3_i3_mmmm
  have hall : cycs_i3_mmmm.flatten.all (fun x => decide (x.norm ≤ 3)) = true := by decide
  exact fun x hx => decide_eq_true_eq.mp (List.all_eq_true.mp hall x hx)

private lemma exact_cyc1 {u : Hurwitz} {cycs : List (List Hurwitz)}
    (h : HasExactCycles (hurwitz2StepL u) cycs) :
    HasExactCycles (hurwitz2StepL (cycSig u)) (cycs.map (List.map cycSig)) :=
  hasExactCycles_map_equiv h cycSig (fun q => cycSig (cycSig q))
    cycSig_pow3 (fun q => cycSig_pow3 q) (fun q => cycSig_stepL u q)

private lemma exact_cyc2 {u : Hurwitz} {cycs : List (List Hurwitz)}
    (h : HasExactCycles (hurwitz2StepL u) cycs) :
    HasExactCycles (hurwitz2StepL (cycSig (cycSig u))) (cycs.map (List.map (cycSig ∘ cycSig))) := by
  have hconj2 : ∀ q, (cycSig ∘ cycSig) (hurwitz2StepL u q) =
      hurwitz2StepL (cycSig (cycSig u)) ((cycSig ∘ cycSig) q) := by
    intro q
    simp only [Function.comp_apply, cycSig_stepL]
  exact hasExactCycles_map_equiv h (cycSig ∘ cycSig) cycSig
    (fun q => cycSig_pow3 q) cycSig_pow3 hconj2

private lemma exact_right_of_left {u : Hurwitz} {cycs : List (List Hurwitz)}
    (h : HasExactCycles (hurwitz2StepL (swapIJ u)) cycs) :
    HasExactCycles (hurwitz2StepR u) (cycs.map (List.map swapIJ)) := by
  have hconj : ∀ q, swapIJ (hurwitz2StepL (swapIJ u) q) = hurwitz2StepR u (swapIJ q) := by
    intro q
    simpa [swapIJ_invol] using swapIJ_stepL (swapIJ u) q
  exact hasExactCycles_map_equiv h swapIJ swapIJ swapIJ_invol swapIJ_invol hconj

/-- Cycle lengths for `realPos8`: `[1]*16` (16 fixed points). -/
def lens16Ones : List ℕ := List.replicate 16 1

/-- Cycle lengths for `realNeg8`: `[1, 5, 5, 5, 5]`. -/
def lensNeg8 : List ℕ := [1, 5, 5, 5, 5]

/-- The `6` exact cycle spectra appearing across all `48` imaginary `N(u) = 3` half-integer maps. -/
def imag48Spectra : List (List ℕ) :=
  [[1, 7, 7], [1, 3, 7], [1, 3, 7, 7], [1, 3, 7, 11], [1, 5, 5, 5, 5], [1, 5, 5, 5, 5, 5]]

private def c3Specs (u : Hurwitz) (cycs : List (List Hurwitz)) : List (Hurwitz × List (List Hurwitz)) :=
  [(u, cycs), (cycSig u, cycs.map (List.map cycSig)), (cycSig (cycSig u), cycs.map (List.map (cycSig ∘ cycSig)))]

private def rposLeftSpecs : List (Hurwitz × List (List Hurwitz)) :=
  c3Specs (uOfFlags true true true false true false true false) cycs_rpos_ppp ++
  c3Specs (uOfFlags true true true false true false false false) cycs_rpos_ppm ++
  c3Specs (uOfFlags true true true false false false false false) cycs_rpos_pmm ++
  c3Specs (uOfFlags true true false false false false false false) cycs_rpos_mmm

private def rnegLeftSpecs : List (Hurwitz × List (List Hurwitz)) :=
  c3Specs (uOfFlags false true true false true false true false) cycs_rneg_ppp ++
  c3Specs (uOfFlags false true true false true false false false) cycs_rneg_ppm ++
  c3Specs (uOfFlags false true true false false false false false) cycs_rneg_pmm ++
  c3Specs (uOfFlags false true false false false false false false) cycs_rneg_mmm

private def imagLeftSpecs : List (Hurwitz × List (List Hurwitz)) :=
  c3Specs (uOfFlags true false true true true false true false) cycs_i3_pppp ++
  c3Specs (uOfFlags true false true true true false false false) cycs_i3_pppm ++
  c3Specs (uOfFlags true false true true false false true false) cycs_i3_ppmp ++
  c3Specs (uOfFlags true false true true false false false false) cycs_i3_ppmm ++
  c3Specs (uOfFlags false false true true true false true false) cycs_i3_mppp ++
  c3Specs (uOfFlags false false true true true false false false) cycs_i3_mppm ++
  c3Specs (uOfFlags false false true true false false true false) cycs_i3_mpmp ++
  c3Specs (uOfFlags false false true true false false false false) cycs_i3_mpmm ++
  c3Specs (uOfFlags true false false true true false true false) cycs_i3_pmpp ++
  c3Specs (uOfFlags true false false true true false false false) cycs_i3_pmpm ++
  c3Specs (uOfFlags true false false true false false true false) cycs_i3_pmmp ++
  c3Specs (uOfFlags true false false true false false false false) cycs_i3_pmmm ++
  c3Specs (uOfFlags false false false true true false true false) cycs_i3_mmpp ++
  c3Specs (uOfFlags false false false true true false false false) cycs_i3_mmpm ++
  c3Specs (uOfFlags false false false true false false true false) cycs_i3_mmmp ++
  c3Specs (uOfFlags false false false true false false false false) cycs_i3_mmmm

private lemma rposLeftSpecs_exact :
    ∀ p ∈ rposLeftSpecs, HasExactCycles (hurwitz2StepL p.1) p.2 ∧ p.2.map List.length = lens16Ones := by
  have h1 := exact_rpos_ppp; have h2 := exact_rpos_ppm; have h3 := exact_rpos_pmm; have h4 := exact_rpos_mmm
  have hl1 : cycs_rpos_ppp.map List.length = lens16Ones := by decide
  have hl2 : cycs_rpos_ppm.map List.length = lens16Ones := by decide
  have hl3 : cycs_rpos_pmm.map List.length = lens16Ones := by decide
  have hl4 : cycs_rpos_mmm.map List.length = lens16Ones := by decide
  intro p hp
  simp only [rposLeftSpecs, c3Specs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with (((rfl | rfl | rfl) | (rfl | rfl | rfl)) | (rfl | rfl | rfl)) | (rfl | rfl | rfl)
  · exact ⟨h1, hl1⟩
  · exact ⟨exact_cyc1 h1, by simp [List.map_map, Function.comp_def, hl1]⟩
  · exact ⟨exact_cyc2 h1, by simp [List.map_map, Function.comp_def, hl1]⟩
  · exact ⟨h2, hl2⟩
  · exact ⟨exact_cyc1 h2, by simp [List.map_map, Function.comp_def, hl2]⟩
  · exact ⟨exact_cyc2 h2, by simp [List.map_map, Function.comp_def, hl2]⟩
  · exact ⟨h3, hl3⟩
  · exact ⟨exact_cyc1 h3, by simp [List.map_map, Function.comp_def, hl3]⟩
  · exact ⟨exact_cyc2 h3, by simp [List.map_map, Function.comp_def, hl3]⟩
  · exact ⟨h4, hl4⟩
  · exact ⟨exact_cyc1 h4, by simp [List.map_map, Function.comp_def, hl4]⟩
  · exact ⟨exact_cyc2 h4, by simp [List.map_map, Function.comp_def, hl4]⟩

private lemma rnegLeftSpecs_exact :
    ∀ p ∈ rnegLeftSpecs, HasExactCycles (hurwitz2StepL p.1) p.2 ∧ p.2.map List.length = lensNeg8 := by
  have h1 := exact_rneg_ppp; have h2 := exact_rneg_ppm; have h3 := exact_rneg_pmm; have h4 := exact_rneg_mmm
  have hl1 : cycs_rneg_ppp.map List.length = lensNeg8 := by decide
  have hl2 : cycs_rneg_ppm.map List.length = lensNeg8 := by decide
  have hl3 : cycs_rneg_pmm.map List.length = lensNeg8 := by decide
  have hl4 : cycs_rneg_mmm.map List.length = lensNeg8 := by decide
  intro p hp
  simp only [rnegLeftSpecs, c3Specs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with (((rfl | rfl | rfl) | (rfl | rfl | rfl)) | (rfl | rfl | rfl)) | (rfl | rfl | rfl)
  · exact ⟨h1, hl1⟩
  · exact ⟨exact_cyc1 h1, by simp [List.map_map, Function.comp_def, hl1]⟩
  · exact ⟨exact_cyc2 h1, by simp [List.map_map, Function.comp_def, hl1]⟩
  · exact ⟨h2, hl2⟩
  · exact ⟨exact_cyc1 h2, by simp [List.map_map, Function.comp_def, hl2]⟩
  · exact ⟨exact_cyc2 h2, by simp [List.map_map, Function.comp_def, hl2]⟩
  · exact ⟨h3, hl3⟩
  · exact ⟨exact_cyc1 h3, by simp [List.map_map, Function.comp_def, hl3]⟩
  · exact ⟨exact_cyc2 h3, by simp [List.map_map, Function.comp_def, hl3]⟩
  · exact ⟨h4, hl4⟩
  · exact ⟨exact_cyc1 h4, by simp [List.map_map, Function.comp_def, hl4]⟩
  · exact ⟨exact_cyc2 h4, by simp [List.map_map, Function.comp_def, hl4]⟩

private lemma imagLeftSpecs_exact :
    ∀ p ∈ imagLeftSpecs, HasExactCycles (hurwitz2StepL p.1) p.2 ∧ p.2.map List.length ∈ imag48Spectra := by
  intro p hp
  simp only [imagLeftSpecs, c3Specs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with ((((((((((((((((rfl | rfl | rfl)) | (rfl | rfl | rfl)) | (rfl | rfl | rfl)) | (rfl | rfl | rfl)) | (rfl | rfl | rfl)) | (rfl | rfl | rfl)) | (rfl | rfl | rfl)) | (rfl | rfl | rfl)) | (rfl | rfl | rfl)) | (rfl | rfl | rfl)) | (rfl | rfl | rfl)) | (rfl | rfl | rfl)) | (rfl | rfl | rfl)) | (rfl | rfl | rfl)) | (rfl | rfl | rfl)) | (rfl | rfl | rfl)
  · exact ⟨exact_i3_pppp, by decide⟩
  · exact ⟨exact_cyc1 exact_i3_pppp, by simp [List.map_map, Function.comp_def]; decide⟩
  · exact ⟨exact_cyc2 exact_i3_pppp, by simp [List.map_map, Function.comp_def]; decide⟩
  · exact ⟨exact_i3_pppm, by decide⟩
  · exact ⟨exact_cyc1 exact_i3_pppm, by simp [List.map_map, Function.comp_def]; decide⟩
  · exact ⟨exact_cyc2 exact_i3_pppm, by simp [List.map_map, Function.comp_def]; decide⟩
  · exact ⟨exact_i3_ppmp, by decide⟩
  · exact ⟨exact_cyc1 exact_i3_ppmp, by simp [List.map_map, Function.comp_def]; decide⟩
  · exact ⟨exact_cyc2 exact_i3_ppmp, by simp [List.map_map, Function.comp_def]; decide⟩
  · exact ⟨exact_i3_ppmm, by decide⟩
  · exact ⟨exact_cyc1 exact_i3_ppmm, by simp [List.map_map, Function.comp_def]; decide⟩
  · exact ⟨exact_cyc2 exact_i3_ppmm, by simp [List.map_map, Function.comp_def]; decide⟩
  · exact ⟨exact_i3_mppp, by decide⟩
  · exact ⟨exact_cyc1 exact_i3_mppp, by simp [List.map_map, Function.comp_def]; decide⟩
  · exact ⟨exact_cyc2 exact_i3_mppp, by simp [List.map_map, Function.comp_def]; decide⟩
  · exact ⟨exact_i3_mppm, by decide⟩
  · exact ⟨exact_cyc1 exact_i3_mppm, by simp [List.map_map, Function.comp_def]; decide⟩
  · exact ⟨exact_cyc2 exact_i3_mppm, by simp [List.map_map, Function.comp_def]; decide⟩
  · exact ⟨exact_i3_mpmp, by decide⟩
  · exact ⟨exact_cyc1 exact_i3_mpmp, by simp [List.map_map, Function.comp_def]; decide⟩
  · exact ⟨exact_cyc2 exact_i3_mpmp, by simp [List.map_map, Function.comp_def]; decide⟩
  · exact ⟨exact_i3_mpmm, by decide⟩
  · exact ⟨exact_cyc1 exact_i3_mpmm, by simp [List.map_map, Function.comp_def]; decide⟩
  · exact ⟨exact_cyc2 exact_i3_mpmm, by simp [List.map_map, Function.comp_def]; decide⟩
  · exact ⟨exact_i3_pmpp, by decide⟩
  · exact ⟨exact_cyc1 exact_i3_pmpp, by simp [List.map_map, Function.comp_def]; decide⟩
  · exact ⟨exact_cyc2 exact_i3_pmpp, by simp [List.map_map, Function.comp_def]; decide⟩
  · exact ⟨exact_i3_pmpm, by decide⟩
  · exact ⟨exact_cyc1 exact_i3_pmpm, by simp [List.map_map, Function.comp_def]; decide⟩
  · exact ⟨exact_cyc2 exact_i3_pmpm, by simp [List.map_map, Function.comp_def]; decide⟩
  · exact ⟨exact_i3_pmmp, by decide⟩
  · exact ⟨exact_cyc1 exact_i3_pmmp, by simp [List.map_map, Function.comp_def]; decide⟩
  · exact ⟨exact_cyc2 exact_i3_pmmp, by simp [List.map_map, Function.comp_def]; decide⟩
  · exact ⟨exact_i3_pmmm, by decide⟩
  · exact ⟨exact_cyc1 exact_i3_pmmm, by simp [List.map_map, Function.comp_def]; decide⟩
  · exact ⟨exact_cyc2 exact_i3_pmmm, by simp [List.map_map, Function.comp_def]; decide⟩
  · exact ⟨exact_i3_mmpp, by decide⟩
  · exact ⟨exact_cyc1 exact_i3_mmpp, by simp [List.map_map, Function.comp_def]; decide⟩
  · exact ⟨exact_cyc2 exact_i3_mmpp, by simp [List.map_map, Function.comp_def]; decide⟩
  · exact ⟨exact_i3_mmpm, by decide⟩
  · exact ⟨exact_cyc1 exact_i3_mmpm, by simp [List.map_map, Function.comp_def]; decide⟩
  · exact ⟨exact_cyc2 exact_i3_mmpm, by simp [List.map_map, Function.comp_def]; decide⟩
  · exact ⟨exact_i3_mmmp, by decide⟩
  · exact ⟨exact_cyc1 exact_i3_mmmp, by simp [List.map_map, Function.comp_def]; decide⟩
  · exact ⟨exact_cyc2 exact_i3_mmmp, by simp [List.map_map, Function.comp_def]; decide⟩
  · exact ⟨exact_i3_mmmm, by decide⟩
  · exact ⟨exact_cyc1 exact_i3_mmmm, by simp [List.map_map, Function.comp_def]; decide⟩
  · exact ⟨exact_cyc2 exact_i3_mmmm, by simp [List.map_map, Function.comp_def]; decide⟩

/-- **Complete `128`-Map Half-Integer `N(u) = 3` Global Attractor & Cycle-Spectrum Atlas (`[DC1]`)**:
Across ALL `64` half-integer multipliers `u ∈ halfIntN3List64` and BOTH Left & Right actions
(`128` maps total):
1. `u ∈ halfIntRealPos8` (`8` L + `8` R = `16` maps): cycle spectrum `[1]*16`; EVERY `q : Hurwitz`
   converges to one of the exact `16` fixed points `(2 - u).conj * r` (L) or `r * (2 - u).conj` (R)
   of norm `≤ 2`, with ZERO cycles of length `≥ 2`.
2. `u ∈ halfIntRealNeg8` (`8` L + `8` R = `16` maps): EVERY map has exact cycle spectrum
   `[1, 5, 5, 5, 5]` (trivial `0` plus four `5`-cycles attracting all of `ℍ_H`).
3. `u ∈ halfIntImag3List48` (`48` L + `48` R = `96` maps): EVERY map satisfies `HasExactCycles`
   with exact cycle spectrum in `{[1,7,7], [1,3,7], [1,3,7,7], [1,3,7,11], [1,5,5,5,5], [1,5,5,5,5,5]}`,
   and ALL `6` spectra are realized by explicit `u ∈ halfIntImag3List48` witnesses! -/
theorem halfIntN3_128_global_atlas :
    (∀ u ∈ halfIntRealPos8,
      (∃ cycsL, HasExactCycles (hurwitz2StepL u) cycsL ∧ cycsL.map List.length = lens16Ones) ∧
      (∃ cycsR, HasExactCycles (hurwitz2StepR u) cycsR ∧ cycsR.map List.length = lens16Ones) ∧
      (∀ q : Hurwitz, ∃ k : ℕ, ∃ r ∈ hurwitz16Reps,
        (hurwitz2StepL u)^[k] q = (2 - u).conj * r ∧
        ∀ n : ℕ, k ≤ n → (hurwitz2StepL u)^[n] q = (2 - u).conj * r) ∧
      (∀ q : Hurwitz, ∃ k : ℕ, ∃ r ∈ hurwitz16Reps,
        (hurwitz2StepR u)^[k] q = r * (2 - u).conj ∧
        ∀ n : ℕ, k ≤ n → (hurwitz2StepR u)^[n] q = r * (2 - u).conj)) ∧
    (∀ u ∈ halfIntRealNeg8,
      (∃ cycsL, HasExactCycles (hurwitz2StepL u) cycsL ∧ cycsL.map List.length = lensNeg8) ∧
      (∃ cycsR, HasExactCycles (hurwitz2StepR u) cycsR ∧ cycsR.map List.length = lensNeg8)) ∧
    (∀ u ∈ halfIntImag3List48,
      (∃ cycsL, HasExactCycles (hurwitz2StepL u) cycsL ∧ cycsL.map List.length ∈ imag48Spectra) ∧
      (∃ cycsR, HasExactCycles (hurwitz2StepR u) cycsR ∧ cycsR.map List.length ∈ imag48Spectra)) ∧
    (∀ spec ∈ imag48Spectra, ∃ u ∈ halfIntImag3List48,
      ∃ cycsL, HasExactCycles (hurwitz2StepL u) cycsL ∧ cycsL.map List.length = spec) := by
  have hrpos_cov : ∀ u ∈ halfIntRealPos8, ∃ p ∈ rposLeftSpecs, p.1 = u := by
    have hall : halfIntRealPos8.all (fun u => decide (∃ p ∈ rposLeftSpecs, p.1 = u)) = true := by decide
    exact fun u hu => decide_eq_true_eq.mp (List.all_eq_true.mp hall u hu)
  have hrneg_cov : ∀ u ∈ halfIntRealNeg8, ∃ p ∈ rnegLeftSpecs, p.1 = u := by
    have hall : halfIntRealNeg8.all (fun u => decide (∃ p ∈ rnegLeftSpecs, p.1 = u)) = true := by decide
    exact fun u hu => decide_eq_true_eq.mp (List.all_eq_true.mp hall u hu)
  have himag_cov : ∀ u ∈ halfIntImag3List48, ∃ p ∈ imagLeftSpecs, p.1 = u := by
    have hall : halfIntImag3List48.all (fun u => decide (∃ p ∈ imagLeftSpecs, p.1 = u)) = true := by decide
    exact fun u hu => decide_eq_true_eq.mp (List.all_eq_true.mp hall u hu)
  have hsw_pos : ∀ u ∈ halfIntRealPos8, swapIJ u ∈ halfIntRealPos8 := by
    have hall : halfIntRealPos8.all (fun u => decide (swapIJ u ∈ halfIntRealPos8)) = true := by decide
    exact fun u hu => decide_eq_true_eq.mp (List.all_eq_true.mp hall u hu)
  have hsw_neg : ∀ u ∈ halfIntRealNeg8, swapIJ u ∈ halfIntRealNeg8 := by
    have hall : halfIntRealNeg8.all (fun u => decide (swapIJ u ∈ halfIntRealNeg8)) = true := by decide
    exact fun u hu => decide_eq_true_eq.mp (List.all_eq_true.mp hall u hu)
  have hsw_imag : ∀ u ∈ halfIntImag3List48, swapIJ u ∈ halfIntImag3List48 := by
    have hall : halfIntImag3List48.all (fun u => decide (swapIJ u ∈ halfIntImag3List48)) = true := by decide
    exact fun u hu => decide_eq_true_eq.mp (List.all_eq_true.mp hall u hu)
  have rpos_L : ∀ u ∈ halfIntRealPos8,
      ∃ cycsL, HasExactCycles (hurwitz2StepL u) cycsL ∧ cycsL.map List.length = lens16Ones := by
    intro u hu
    obtain ⟨p, hp, hpu⟩ := hrpos_cov u hu
    obtain ⟨hex, hlen⟩ := rposLeftSpecs_exact p hp
    exact ⟨p.2, hpu ▸ hex, hlen⟩
  have rneg_L : ∀ u ∈ halfIntRealNeg8,
      ∃ cycsL, HasExactCycles (hurwitz2StepL u) cycsL ∧ cycsL.map List.length = lensNeg8 := by
    intro u hu
    obtain ⟨p, hp, hpu⟩ := hrneg_cov u hu
    obtain ⟨hex, hlen⟩ := rnegLeftSpecs_exact p hp
    exact ⟨p.2, hpu ▸ hex, hlen⟩
  have imag_L : ∀ u ∈ halfIntImag3List48,
      ∃ cycsL, HasExactCycles (hurwitz2StepL u) cycsL ∧ cycsL.map List.length ∈ imag48Spectra := by
    intro u hu
    obtain ⟨p, hp, hpu⟩ := himag_cov u hu
    obtain ⟨hex, hlen⟩ := imagLeftSpecs_exact p hp
    exact ⟨p.2, hpu ▸ hex, hlen⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u hu
    obtain ⟨cycsL, hexL, hlenL⟩ := rpos_L u hu
    obtain ⟨cycsSw, hexSw, hlenSw⟩ := rpos_L (swapIJ u) (hsw_pos u hu)
    have hexR : HasExactCycles (hurwitz2StepR u) (cycsSw.map (List.map swapIJ)) :=
      exact_right_of_left hexSw
    have hlenR : (cycsSw.map (List.map swapIJ)).map List.length = lens16Ones := by
      simpa [List.map_map, Function.comp_def] using hlenSw
    have hfp := realPos8_fixed_points_exact hu
    have hL_conv : ∀ q : Hurwitz, ∃ k : ℕ, ∃ r ∈ hurwitz16Reps,
        (hurwitz2StepL u)^[k] q = (2 - u).conj * r ∧
        ∀ n : ℕ, k ≤ n → (hurwitz2StepL u)^[n] q = (2 - u).conj * r := by
      intro q
      obtain ⟨k, hk⟩ := hexL.2.2 q
      rw [List.mem_flatten] at hk
      rcases hk with ⟨c, hc_mem, hxc⟩
      have hlen1 : c.length = 1 := by
        have hm : c.length ∈ cycsL.map List.length := List.mem_map_of_mem hc_mem
        rw [hlenL, lens16Ones, List.mem_replicate] at hm
        exact hm.2
      obtain ⟨i, hi, hci⟩ := List.getElem_of_mem hxc
      have hfix : hurwitz2StepL u ((hurwitz2StepL u)^[k] q) = (hurwitz2StepL u)^[k] q := by
        rw [← hci]
        have hstep := (hexL.2.1 c hc_mem).2.2 i hi
        have hmod : (i + 1) % c.length = i := by rw [hlen1, Nat.mod_one]; omega
        simp only [hmod] at hstep
        exact hstep
      have hfps : ((hurwitz2StepL u)^[k] q) ∈ hurwitz16Reps.map (fun r => (2 - u).conj * r) :=
        (hfp.2.2.2.2.2.2.2.1 _).mp hfix
      rw [List.mem_map] at hfps
      rcases hfps with ⟨r, hr, hreq⟩
      have hstay : ∀ n : ℕ, k ≤ n → (hurwitz2StepL u)^[n] q = (2 - u).conj * r := by
        intro n hn
        obtain ⟨t, rfl⟩ : ∃ t, n = k + t := ⟨n - k, by omega⟩
        rw [Nat.add_comm, Function.iterate_add_apply]
        have hstay_x : ∀ m : ℕ, (hurwitz2StepL u)^[m] ((hurwitz2StepL u)^[k] q) = (hurwitz2StepL u)^[k] q := by
          intro m
          induction m with
          | zero => rfl
          | succ m ihm => rw [Function.iterate_succ_apply', ihm, hfix]
        rw [hstay_x t, hreq]
      exact ⟨k, r, hr, hreq.symm, hstay⟩
    have hR_conv : ∀ q : Hurwitz, ∃ k : ℕ, ∃ r ∈ hurwitz16Reps,
        (hurwitz2StepR u)^[k] q = r * (2 - u).conj ∧
        ∀ n : ℕ, k ≤ n → (hurwitz2StepR u)^[n] q = r * (2 - u).conj := by
      intro q
      obtain ⟨k, hk⟩ := hexR.2.2 q
      rw [List.mem_flatten] at hk
      rcases hk with ⟨c, hc_mem, hxc⟩
      have hlen1 : c.length = 1 := by
        have hm : c.length ∈ (cycsSw.map (List.map swapIJ)).map List.length := List.mem_map_of_mem hc_mem
        rw [hlenR, lens16Ones, List.mem_replicate] at hm
        exact hm.2
      obtain ⟨i, hi, hci⟩ := List.getElem_of_mem hxc
      have hfix : hurwitz2StepR u ((hurwitz2StepR u)^[k] q) = (hurwitz2StepR u)^[k] q := by
        rw [← hci]
        have hstep := (hexR.2.1 c hc_mem).2.2 i hi
        have hmod : (i + 1) % c.length = i := by rw [hlen1, Nat.mod_one]; omega
        simp only [hmod] at hstep
        exact hstep
      have hfps : ((hurwitz2StepR u)^[k] q) ∈ hurwitz16Reps.map (fun r => r * (2 - u).conj) :=
        (hfp.2.2.2.2.2.2.2.2 _).mp hfix
      rw [List.mem_map] at hfps
      rcases hfps with ⟨r, hr, hreq⟩
      have hstay : ∀ n : ℕ, k ≤ n → (hurwitz2StepR u)^[n] q = r * (2 - u).conj := by
        intro n hn
        obtain ⟨t, rfl⟩ : ∃ t, n = k + t := ⟨n - k, by omega⟩
        rw [Nat.add_comm, Function.iterate_add_apply]
        have hstay_x : ∀ m : ℕ, (hurwitz2StepR u)^[m] ((hurwitz2StepR u)^[k] q) = (hurwitz2StepR u)^[k] q := by
          intro m
          induction m with
          | zero => rfl
          | succ m ihm => rw [Function.iterate_succ_apply', ihm, hfix]
        rw [hstay_x t, hreq]
      exact ⟨k, r, hr, hreq.symm, hstay⟩
    exact ⟨⟨cycsL, hexL, hlenL⟩, ⟨cycsSw.map (List.map swapIJ), hexR, hlenR⟩, hL_conv, hR_conv⟩
  · intro u hu
    obtain ⟨cycsL, hexL, hlenL⟩ := rneg_L u hu
    obtain ⟨cycsSw, hexSw, hlenSw⟩ := rneg_L (swapIJ u) (hsw_neg u hu)
    exact ⟨⟨cycsL, hexL, hlenL⟩, ⟨cycsSw.map (List.map swapIJ), exact_right_of_left hexSw,
      by simpa [List.map_map, Function.comp_def] using hlenSw⟩⟩
  · intro u hu
    obtain ⟨cycsL, hexL, hlenL⟩ := imag_L u hu
    obtain ⟨cycsSw, hexSw, hlenSw⟩ := imag_L (swapIJ u) (hsw_imag u hu)
    exact ⟨⟨cycsL, hexL, hlenL⟩, ⟨cycsSw.map (List.map swapIJ), exact_right_of_left hexSw,
      by simpa [List.map_map, Function.comp_def] using hlenSw⟩⟩
  · intro spec hspec
    simp only [imag48Spectra, List.mem_cons, List.not_mem_nil, or_false] at hspec
    rcases hspec with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨uOfFlags false false true true true false false false, by decide, cycs_i3_mppm, exact_i3_mppm, by decide⟩
    · exact ⟨uOfFlags false false true true false false true false, by decide, cycs_i3_mpmp, exact_i3_mpmp, by decide⟩
    · exact ⟨uOfFlags false false true true true false true false, by decide, cycs_i3_mppp, exact_i3_mppp, by decide⟩
    · exact ⟨uOfFlags false false true true false false false false, by decide, cycs_i3_mpmm, exact_i3_mpmm, by decide⟩
    · exact ⟨uOfFlags true false true true true false true false, by decide, cycs_i3_pppp, exact_i3_pppp, by decide⟩
    · exact ⟨uOfFlags true false true true false false false false, by decide, cycs_i3_ppmm, exact_i3_ppmm, by decide⟩

/-! ### Exact Lipschitz `ℤ[i, j, k]` (`π = 2`) Coset Profile, Sharp `N ≥ 12` Bound & `[1, 1, 1, 1]` Atlas -/

/-- Canonical `16` coset representatives of `ℤ[i, j, k] / 2ℤ[i, j, k]`. -/
def lipschitz16Reps : List Hurwitz :=
  [0, 1].flatMap fun x =>
    [0, 1].flatMap fun y =>
      [0, 1].flatMap fun z =>
        [0, 1].map fun w => Hurwitz.ofLipschitz x y z w

theorem lipschitz16Reps_profile :
    lipschitz16Reps.Nodup ∧ lipschitz16Reps.length = 16 ∧
    (lipschitz16Reps.map Hurwitz.norm).count 0 = 1 ∧
    (lipschitz16Reps.map Hurwitz.norm).count 1 = 4 ∧
    (lipschitz16Reps.map Hurwitz.norm).count 2 = 6 ∧
    (lipschitz16Reps.map Hurwitz.norm).count 3 = 4 ∧
    (lipschitz16Reps.map Hurwitz.norm).count 4 = 1 ∧
    (∀ r ∈ lipschitz16Reps, r.IsLipschitz ∧ r.norm ≤ 4) := by
  have h1 : lipschitz16Reps.Nodup ∧ lipschitz16Reps.length = 16 ∧
      (lipschitz16Reps.map Hurwitz.norm).count 0 = 1 ∧
      (lipschitz16Reps.map Hurwitz.norm).count 1 = 4 ∧
      (lipschitz16Reps.map Hurwitz.norm).count 2 = 6 ∧
      (lipschitz16Reps.map Hurwitz.norm).count 3 = 4 ∧
      (lipschitz16Reps.map Hurwitz.norm).count 4 = 1 := by decide
  have hall : lipschitz16Reps.all (fun r => decide (r.d % 2 = 0) && decide (r.norm ≤ 4)) = true := by decide
  refine ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2.1, h1.2.2.2.2.2.2, fun r hr => ?_⟩
  have hp := Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hall r hr)
  have hd : r.d % 2 = 0 := decide_eq_true_eq.mp hp.1
  exact ⟨⟨r.d / 2, by omega⟩, decide_eq_true_eq.mp hp.2⟩

/-- Extract `(x, y, z, w)` coordinates in `ℤ[i, j, k]` (`q = ofLipschitz x y z w` when `Even q.d`). -/
def lipCoords (q : Hurwitz) : ℤ × ℤ × ℤ × ℤ :=
  (q.a + q.d / 2, q.b + q.d / 2, q.c + q.d / 2, q.d / 2)

private lemma ofLipschitz_lipCoords {q : Hurwitz} (hq : q.IsLipschitz) :
    Hurwitz.ofLipschitz (lipCoords q).1 (lipCoords q).2.1 (lipCoords q).2.2.1 (lipCoords q).2.2.2 = q := by
  rcases hq with ⟨w, hw⟩
  ext <;> simp [Hurwitz.ofLipschitz, lipCoords, hw]; omega

/-- Unique `{0, 1}^4` coset representative modulo `2ℤ[i, j, k]`. -/
def lipschitzMod2Rep (q : Hurwitz) : Hurwitz :=
  let c := lipCoords q
  Hurwitz.ofLipschitz (c.1 % 2) (c.2.1 % 2) (c.2.2.1 % 2) (c.2.2.2 % 2)


private lemma ofLipschitz_add (x y z w x' y' z' w' : ℤ) :
    Hurwitz.ofLipschitz x y z w + Hurwitz.ofLipschitz x' y' z' w' =
      Hurwitz.ofLipschitz (x + x') (y + y') (z + z') (w + w') := by
  ext <;> simp [Hurwitz.ofLipschitz] <;> ring

private lemma hurwitzHalf_ofLipschitz_even (px py pz pw : ℤ)
    (hx : 2 ∣ px) (hy : 2 ∣ py) (hz : 2 ∣ pz) (hw : 2 ∣ pw) :
    hurwitzHalf (Hurwitz.ofLipschitz px py pz pw) = Hurwitz.ofLipschitz (px / 2) (py / 2) (pz / 2) (pw / 2) := by
  rcases hx with ⟨x', rfl⟩; rcases hy with ⟨y', rfl⟩
  rcases hz with ⟨z', rfl⟩; rcases hw with ⟨w', rfl⟩
  ext <;> simp [hurwitzHalf, Hurwitz.ofLipschitz] <;> omega

private lemma lipStep_ofLipschitz (px py pz pw : ℤ) :
    let z := Hurwitz.ofLipschitz px py pz pw
    lipCoords (hurwitzHalf (z + lipschitzMod2Rep z)) =
      ((px + px % 2) / 2, (py + py % 2) / 2, (pz + pz % 2) / 2, (pw + pw % 2) / 2) := by
  intro z
  have hlc : lipCoords z = (px, py, pz, pw) := by
    dsimp only [lipCoords, z, Hurwitz.ofLipschitz]
    ext <;> dsimp only <;> omega
  dsimp only [lipschitzMod2Rep]
  rw [hlc]
  change lipCoords (hurwitzHalf (z + Hurwitz.ofLipschitz (px % 2) (py % 2) (pz % 2) (pw % 2))) = _
  dsimp only [z]
  rw [ofLipschitz_add, hurwitzHalf_ofLipschitz_even _ _ _ _
    (Int.dvd_of_emod_eq_zero (by omega)) (Int.dvd_of_emod_eq_zero (by omega))
    (Int.dvd_of_emod_eq_zero (by omega)) (Int.dvd_of_emod_eq_zero (by omega))]
  dsimp only [lipCoords, Hurwitz.ofLipschitz]
  ext <;> dsimp only <;> omega

private lemma lipschitzMod2Rep_mem (q : Hurwitz) : lipschitzMod2Rep q ∈ lipschitz16Reps := by
  dsimp only [lipschitzMod2Rep, lipschitz16Reps]
  set c := lipCoords q
  have h1 : c.1 % 2 = 0 ∨ c.1 % 2 = 1 := by omega
  have h2 : c.2.1 % 2 = 0 ∨ c.2.1 % 2 = 1 := by omega
  have h3 : c.2.2.1 % 2 = 0 ∨ c.2.2.1 % 2 = 1 := by omega
  have h4 : c.2.2.2 % 2 = 0 ∨ c.2.2.2 % 2 = 1 := by omega
  simp only [List.mem_flatMap, List.mem_map, List.mem_cons, List.not_mem_nil, or_false]
  exact ⟨c.1 % 2, h1, c.2.1 % 2, h2, c.2.2.1 % 2, h3, c.2.2.2 % 2, h4, rfl⟩

/-- Left and Right `π = 2` Collatz-type maps on the Lipschitz subring `ℤ[i, j, k]`. -/
def lipschitz2StepL (u q : Hurwitz) : Hurwitz :=
  let c := lipCoords q
  if c.1 % 2 = 0 ∧ c.2.1 % 2 = 0 ∧ c.2.2.1 % 2 = 0 ∧ c.2.2.2 % 2 = 0 then
    hurwitzHalf q
  else
    hurwitzHalf (u * q + lipschitzMod2Rep (u * q))

def lipschitz2StepR (u q : Hurwitz) : Hurwitz :=
  let c := lipCoords q
  if c.1 % 2 = 0 ∧ c.2.1 % 2 = 0 ∧ c.2.2.1 % 2 = 0 ∧ c.2.2.2 % 2 = 0 then
    hurwitzHalf q
  else
    hurwitzHalf (q * u + lipschitzMod2Rep (q * u))

theorem lipschitz2Step_isLipschitz {u q : Hurwitz} (hu : u.IsLipschitz) (hq : q.IsLipschitz) :
    (lipschitz2StepL u q).IsLipschitz ∧ (lipschitz2StepR u q).IsLipschitz := by
  have half_lip : ∀ z : Hurwitz, z.IsLipschitz →
      (let c := lipCoords z; c.1 % 2 = 0 ∧ c.2.1 % 2 = 0 ∧ c.2.2.1 % 2 = 0 ∧ c.2.2.2 % 2 = 0) →
      (hurwitzHalf z).IsLipschitz := by
    intro z hz hc
    rcases hz with ⟨w, hw⟩
    dsimp only [lipCoords] at hc
    have hw2 : 2 ∣ w := Int.dvd_of_emod_eq_zero (by omega)
    rcases hw2 with ⟨w', hw'⟩
    exact ⟨w', by dsimp only [hurwitzHalf]; omega⟩
  have add_even : ∀ p : Hurwitz, p.IsLipschitz → (hurwitzHalf (p + lipschitzMod2Rep p)).IsLipschitz := by
    intro p hp
    have hp_eq := ofLipschitz_lipCoords hp
    set c := lipCoords p
    have hadd : p + lipschitzMod2Rep p =
        Hurwitz.ofLipschitz (c.1 + c.1 % 2) (c.2.1 + c.2.1 % 2) (c.2.2.1 + c.2.2.1 % 2) (c.2.2.2 + c.2.2.2 % 2) := by
      dsimp only [lipschitzMod2Rep]
      conv_lhs => arg 1; rw [← hp_eq]
      exact ofLipschitz_add _ _ _ _ _ _ _ _
    have heven : 2 ∣ (c.2.2.2 + c.2.2.2 % 2) := Int.dvd_of_emod_eq_zero (by omega)
    rcases heven with ⟨w', hw'⟩
    have hd : (p + lipschitzMod2Rep p).d = 4 * w' := by
      rw [hadd]; dsimp only [Hurwitz.ofLipschitz]; omega
    exact ⟨w', by dsimp only [hurwitzHalf]; omega⟩
  have hclL : (u * q).IsLipschitz := (Hurwitz.lipschitz_subring_closed u q hu hq).2.2.2.2.2.2.2.1
  have hclR : (q * u).IsLipschitz := (Hurwitz.lipschitz_subring_closed q u hq hu).2.2.2.2.2.2.2.1
  constructor
  · by_cases he : (lipCoords q).1 % 2 = 0 ∧ (lipCoords q).2.1 % 2 = 0 ∧
        (lipCoords q).2.2.1 % 2 = 0 ∧ (lipCoords q).2.2.2 % 2 = 0
    · simp only [lipschitz2StepL, he, and_self, ↓reduceIte]
      exact half_lip q hq he
    · simp only [lipschitz2StepL, he, ↓reduceIte]
      exact add_even (u * q) hclL
  · by_cases he : (lipCoords q).1 % 2 = 0 ∧ (lipCoords q).2.1 % 2 = 0 ∧
        (lipCoords q).2.2.1 % 2 = 0 ∧ (lipCoords q).2.2.2 % 2 = 0
    · simp only [lipschitz2StepR, he, and_self, ↓reduceIte]
      exact half_lip q hq he
    · simp only [lipschitz2StepR, he, ↓reduceIte]
      exact add_even (q * u) hclR

/-- **Sharp `N ≥ 12` Contraction & `N ≤ 11` Invariance for Lipschitz `ℤ[i, j, k]` (`N(u) = 2`)**. -/
theorem lipschitz2Step_norm2_contraction_box11 {u q : Hurwitz}
    (hu : u.IsLipschitz) (hu2 : u.norm = 2) (hq : q.IsLipschitz) :
    (12 ≤ q.norm → (lipschitz2StepL u q).norm < q.norm ∧ (lipschitz2StepR u q).norm < q.norm) ∧
    (q.norm ≤ 11 → (lipschitz2StepL u q).norm ≤ 11 ∧ (lipschitz2StepR u q).norm ≤ 11) := by
  have one_side : ∀ (p q1 : Hurwitz), p.IsLipschitz → p.norm = 2 * q.norm →
      q1 = hurwitzHalf (p + lipschitzMod2Rep p) →
      (12 ≤ q.norm → q1.norm < q.norm) ∧ (q.norm ≤ 11 → q1.norm ≤ 11) := by
    intro p q1 hp hp_nrm hq1
    have hp_eq := ofLipschitz_lipCoords hp
    set c := lipCoords p
    have hadd : p + lipschitzMod2Rep p =
        Hurwitz.ofLipschitz (c.1 + c.1 % 2) (c.2.1 + c.2.1 % 2) (c.2.2.1 + c.2.2.1 % 2) (c.2.2.2 + c.2.2.2 % 2) := by
      dsimp only [lipschitzMod2Rep]
      conv_lhs => arg 1; rw [← hp_eq]
      exact ofLipschitz_add _ _ _ _ _ _ _ _
    have heven : 2 ∣ (c.1 + c.1 % 2) ∧ 2 ∣ (c.2.1 + c.2.1 % 2) ∧
        2 ∣ (c.2.2.1 + c.2.2.1 % 2) ∧ 2 ∣ (c.2.2.2 + c.2.2.2 % 2) :=
      ⟨Int.dvd_of_emod_eq_zero (by omega), Int.dvd_of_emod_eq_zero (by omega),
       Int.dvd_of_emod_eq_zero (by omega), Int.dvd_of_emod_eq_zero (by omega)⟩
    rcases heven with ⟨⟨x', hx'⟩, ⟨y', hy'⟩, ⟨z', hz'⟩, ⟨w', hw'⟩⟩
    have h4p : p + lipschitzMod2Rep p = Hurwitz.ofLipschitz (2 * x') (2 * y') (2 * z') (2 * w') := by
      rw [hadd, hx', hy', hz', hw']
    have hdvd4 : 2 ∣ (p + lipschitzMod2Rep p).a ∧ 2 ∣ (p + lipschitzMod2Rep p).b ∧
        2 ∣ (p + lipschitzMod2Rep p).c ∧ 2 ∣ (p + lipschitzMod2Rep p).d :=
      ⟨⟨x' - w', by rw [h4p]; simp [Hurwitz.ofLipschitz]; ring⟩,
       ⟨y' - w', by rw [h4p]; simp [Hurwitz.ofLipschitz]; ring⟩,
       ⟨z' - w', by rw [h4p]; simp [Hurwitz.ofLipschitz]; ring⟩,
       ⟨2 * w', by rw [h4p]; simp [Hurwitz.ofLipschitz]⟩⟩
    have h4norm : 4 * q1.norm = (p + lipschitzMod2Rep p).norm := by
      rw [hq1]; exact four_mul_norm_hurwitzHalf hdvd4
    have hcs := Hurwitz.normZ_add_cauchy_schwarz p (lipschitzMod2Rep p)
    have hr_le : (lipschitzMod2Rep p).norm ≤ 4 :=
      (lipschitz16Reps_profile.2.2.2.2.2.2.2 _ (lipschitzMod2Rep_mem p)).2
    have hN : (p.normZ : ℤ) = (2 * q.norm : ℤ) := by rw [← Hurwitz.norm_cast, hp_nrm]; rfl
    have hR_le : ((lipschitzMod2Rep p).normZ : ℤ) ≤ 4 := by
      rw [← Hurwitz.norm_cast]; exact_mod_cast hr_le
    have hR_nn : 0 ≤ (lipschitzMod2Rep p).normZ := Hurwitz.normZ_nonneg _
    have h4Z : (4 * q1.norm : ℤ) = (p + lipschitzMod2Rep p).normZ := by
      rw [← Hurwitz.norm_cast, ← h4norm]; rfl
    constructor
    · intro h12
      by_contra hge
      have hgeZ : (4 * q.norm : ℤ) ≤ (p + lipschitzMod2Rep p).normZ := by
        rw [← h4Z]; exact_mod_cast (by omega : 4 * q.norm ≤ 4 * q1.norm)
      have hdiff : 2 * (q.norm : ℤ) - (lipschitzMod2Rep p).normZ ≤
          (p + lipschitzMod2Rep p).normZ - p.normZ - (lipschitzMod2Rep p).normZ := by omega
      have hpos : 0 ≤ 2 * (q.norm : ℤ) - (lipschitzMod2Rep p).normZ := by omega
      have hsq : (2 * (q.norm : ℤ) - (lipschitzMod2Rep p).normZ) ^ 2 ≤
          ((p + lipschitzMod2Rep p).normZ - p.normZ - (lipschitzMod2Rep p).normZ) ^ 2 := by nlinarith
      nlinarith
    · intro h11
      by_contra hgt
      have hgtZ : (48 : ℤ) ≤ (p + lipschitzMod2Rep p).normZ := by
        rw [← h4Z]; exact_mod_cast (by omega : 48 ≤ 4 * q1.norm)
      have hdiff : 48 - 2 * (q.norm : ℤ) - (lipschitzMod2Rep p).normZ ≤
          (p + lipschitzMod2Rep p).normZ - p.normZ - (lipschitzMod2Rep p).normZ := by omega
      have hpos : 0 ≤ 48 - 2 * (q.norm : ℤ) - (lipschitzMod2Rep p).normZ := by omega
      have hsq : (48 - 2 * (q.norm : ℤ) - (lipschitzMod2Rep p).normZ) ^ 2 ≤
          ((p + lipschitzMod2Rep p).normZ - p.normZ - (lipschitzMod2Rep p).normZ) ^ 2 := by nlinarith
      nlinarith
  by_cases he : (lipCoords q).1 % 2 = 0 ∧ (lipCoords q).2.1 % 2 = 0 ∧
      (lipCoords q).2.2.1 % 2 = 0 ∧ (lipCoords q).2.2.2 % 2 = 0
  · have hdvd : 2 ∣ q.a ∧ 2 ∣ q.b ∧ 2 ∣ q.c ∧ 2 ∣ q.d := by
      rcases hq with ⟨w, hw⟩
      dsimp only [lipCoords] at he
      have hw2 : 2 ∣ w := Int.dvd_of_emod_eq_zero (by omega)
      rcases hw2 with ⟨w', hw'⟩
      exact ⟨Int.dvd_of_emod_eq_zero (by omega), Int.dvd_of_emod_eq_zero (by omega),
        Int.dvd_of_emod_eq_zero (by omega), ⟨2 * w', by omega⟩⟩
    have h4 := four_mul_norm_hurwitzHalf hdvd
    have hL : lipschitz2StepL u q = hurwitzHalf q := by simp [lipschitz2StepL, he]
    have hR : lipschitz2StepR u q = hurwitzHalf q := by simp [lipschitz2StepR, he]
    rw [hL, hR]
    exact ⟨fun h12 => ⟨by omega, by omega⟩, fun h11 => ⟨by omega, by omega⟩⟩
  · have hclL : (u * q).IsLipschitz := (Hurwitz.lipschitz_subring_closed u q hu hq).2.2.2.2.2.2.2.1
    have hclR : (q * u).IsLipschitz := (Hurwitz.lipschitz_subring_closed q u hq hu).2.2.2.2.2.2.2.1
    have hnL : (u * q).norm = 2 * q.norm := by rw [Hurwitz.norm_mul, hu2]
    have hnR : (q * u).norm = 2 * q.norm := by rw [Hurwitz.norm_mul, hu2, mul_comm]
    simp only [lipschitz2StepL, lipschitz2StepR, he, ↓reduceIte]
    have oL := one_side (u * q) (hurwitzHalf (u * q + lipschitzMod2Rep (u * q))) hclL hnL rfl
    have oR := one_side (q * u) (hurwitzHalf (q * u + lipschitzMod2Rep (q * u))) hclR hnR rfl
    exact ⟨fun h => ⟨oL.1 h, oR.1 h⟩, fun h => ⟨oL.2 h, oR.2 h⟩⟩

/-- Exact sharpness of `12 ≤ q.norm`: at `N = 10`, `ofLipschitz 1 0 3 0` maps under `1 + i` to
`ofLipschitz 1 1 2 2` of equal norm `10`! -/
theorem lipschitz_norm10_sharp_counterexample :
    (Hurwitz.ofLipschitz 1 0 3 0).IsLipschitz ∧
    (Hurwitz.ofLipschitz 1 0 3 0).norm = 10 ∧
    lipschitz2StepL (Hurwitz.ofLipschitz 1 1 0 0) (Hurwitz.ofLipschitz 1 0 3 0) = Hurwitz.ofLipschitz 1 1 2 2 ∧
    (Hurwitz.ofLipschitz 1 1 2 2).norm = 10 :=
  ⟨Hurwitz.ofLipschitz_isLipschitz 1 0 3 0, by decide, by decide, by decide⟩

@[inline] private def lipStepNat (idx : ℕ) (isR : Bool) (q : ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ :=
  if q.1 % 2 == 0 && q.2.1 % 2 == 0 && q.2.2.1 % 2 == 0 && q.2.2.2 % 2 == 0 then
    (q.1 / 2 + 8, q.2.1 / 2 + 8, q.2.2.1 / 2 + 8, q.2.2.2 / 2 + 8)
  else
    let (a, b, c, d) := (q.1, q.2.1, q.2.2.1, q.2.2.2)
    let p : ℕ × ℕ × ℕ × ℕ :=
      match idx, isR with
      | 0, false => (a + 16 - b, b + a - 16, c + 16 - d, d + c - 16)
      | 0, true  => (a + 16 - b, b + a - 16, c + d - 16, d + 16 - c)
      | 1, false => (a + b - 16, b + 16 - a, c + d - 16, d + 16 - c)
      | 1, true  => (a + b - 16, b + 16 - a, c + 16 - d, d + c - 16)
      | 2, false => (a + 16 - c, b + d - 16, c + a - 16, d + 16 - b)
      | 2, true  => (a + 16 - c, b + 16 - d, c + a - 16, d + b - 16)
      | _, false => (a + 16 - d, b + 16 - c, c + b - 16, d + a - 16)
      | _, true  => (a + 16 - d, b + c - 16, c + 16 - b, d + a - 16)
    ((p.1 + p.1 % 2) / 2 + 8, (p.2.1 + p.2.1 % 2) / 2 + 8,
     (p.2.2.1 + p.2.2.1 % 2) / 2 + 8, (p.2.2.2 + p.2.2.2 % 2) / 2 + 8)

@[inline] private def lipIsFixedNat (idx : ℕ) (isR : Bool) (q : ℕ × ℕ × ℕ × ℕ) : Bool :=
  let nq := lipStepNat idx isR q
  nq.1 == q.1 && nq.2.1 == q.2.1 && nq.2.2.1 == q.2.2.1 && nq.2.2.2 == q.2.2.2

private def lipReachFix (idx : ℕ) (isR : Bool) : ℕ → ℕ × ℕ × ℕ × ℕ → Bool
  | 0, q => lipIsFixedNat idx isR q
  | k + 1, q => lipIsFixedNat idx isR q || lipReachFix idx isR k (lipStepNat idx isR q)

private def lipNrm4 (q0 q1 q2 q3 : ℕ) : ℕ :=
  let u0 := if 16 ≤ q0 then q0 - 16 else 16 - q0
  let u1 := if 16 ≤ q1 then q1 - 16 else 16 - q1
  let u2 := if 16 ≤ q2 then q2 - 16 else 16 - q2
  let u3 := if 16 ≤ q3 then q3 - 16 else 16 - q3
  u0 * u0 + u1 * u1 + u2 * u2 + u3 * u3

private def lipCheckBox11 (idx : ℕ) (isR : Bool) : Bool :=
  allLoop 7 fun i0 =>
    let q0 := 13 + i0
    allLoop 7 fun i1 =>
      let q1 := 13 + i1
      allLoop 7 fun i2 =>
        let q2 := 13 + i2
        allLoop 7 fun i3 =>
          let q3 := 13 + i3
          if 11 < lipNrm4 q0 q1 q2 q3 then true else lipReachFix idx isR 7 (q0, q1, q2, q3)

private lemma lipCert0L : lipCheckBox11 0 false = true := rfl
private lemma lipCert0R : lipCheckBox11 0 true  = true := rfl
private lemma lipCert1L : lipCheckBox11 1 false = true := rfl
private lemma lipCert1R : lipCheckBox11 1 true  = true := rfl
private lemma lipCert2L : lipCheckBox11 2 false = true := rfl
private lemma lipCert2R : lipCheckBox11 2 true  = true := rfl
private lemma lipCert3L : lipCheckBox11 3 false = true := rfl
private lemma lipCert3R : lipCheckBox11 3 true  = true := rfl

private lemma lipCheckBox11_nonfix_check :
    ([0, 1, 2, 3].all fun idx => [false, true].all fun isR =>
      allLoop 7 fun i0 =>
        allLoop 7 fun i1 =>
          allLoop 7 fun i2 =>
            allLoop 7 fun i3 =>
              let q := (13 + i0, 13 + i1, 13 + i2, 13 + i3)
              if 11 < lipNrm4 q.1 q.2.1 q.2.2.1 q.2.2.2 then true else
              !(lipIsFixedNat idx isR q) ||
                ((q.1 == 16 || q.1 == 17) && (q.2.1 == 16 || q.2.1 == 17) &&
                 (q.2.2.1 == 16 || q.2.2.1 == 17) && (q.2.2.2 == 16 || q.2.2.2 == 17))) = true := rfl

private def lipVecOfH (q : Hurwitz) : ℕ × ℕ × ℕ × ℕ :=
  ((lipCoords q).1 + 16 |>.toNat, (lipCoords q).2.1 + 16 |>.toNat,
   (lipCoords q).2.2.1 + 16 |>.toNat, (lipCoords q).2.2.2 + 16 |>.toNat)

private lemma lipVecOfH_inj {p q : Hurwitz} (hp : p.IsLipschitz) (hq : q.IsLipschitz)
    (hp11 : p.norm ≤ 11) (hq11 : q.norm ≤ 11) (h : lipVecOfH p = lipVecOfH q) : p = q := by
  have bounds_of : ∀ z : Hurwitz, z.IsLipschitz → z.norm ≤ 11 →
      -3 ≤ (lipCoords z).1 ∧ (lipCoords z).1 ≤ 3 ∧
      -3 ≤ (lipCoords z).2.1 ∧ (lipCoords z).2.1 ≤ 3 ∧
      -3 ≤ (lipCoords z).2.2.1 ∧ (lipCoords z).2.2.1 ≤ 3 ∧
      -3 ≤ (lipCoords z).2.2.2 ∧ (lipCoords z).2.2.2 ≤ 3 := by
    intro z hz hz11
    have hn : (lipCoords z).1 ^ 2 + (lipCoords z).2.1 ^ 2 + (lipCoords z).2.2.1 ^ 2 + (lipCoords z).2.2.2 ^ 2 ≤ 11 := by
      have hz_eq := ofLipschitz_lipCoords hz
      have hnz := Hurwitz.normZ_ofLipschitz (lipCoords z).1 (lipCoords z).2.1 (lipCoords z).2.2.1 (lipCoords z).2.2.2
      rw [hz_eq, ← Hurwitz.norm_cast] at hnz
      exact_mod_cast (by linarith [show (z.norm : ℤ) ≤ 11 by exact_mod_cast hz11] : _)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      nlinarith only [hn, sq_nonneg (lipCoords z).1, sq_nonneg (lipCoords z).2.1,
        sq_nonneg (lipCoords z).2.2.1, sq_nonneg (lipCoords z).2.2.2]
  have hp_b := bounds_of p hp hp11
  have hq_b := bounds_of q hq hq11
  dsimp only [lipVecOfH] at h
  have h1 : (lipCoords p).1 = (lipCoords q).1 := by
    have := congrArg Prod.fst h; dsimp only at this; omega
  have h2 : (lipCoords p).2.1 = (lipCoords q).2.1 := by
    have := congrArg (fun t => t.2.1) h; dsimp only at this; omega
  have h3 : (lipCoords p).2.2.1 = (lipCoords q).2.2.1 := by
    have := congrArg (fun t => t.2.2.1) h; dsimp only at this; omega
  have h4 : (lipCoords p).2.2.2 = (lipCoords q).2.2.2 := by
    have := congrArg (fun t => t.2.2.2) h; dsimp only at this; omega
  rw [← ofLipschitz_lipCoords hp, ← ofLipschitz_lipCoords hq, h1, h2, h3, h4]

private def lipUnitOfIdx : ℕ → Hurwitz
  | 0 => Hurwitz.ofLipschitz 1 1 0 0
  | 1 => Hurwitz.ofLipschitz 1 (-1) 0 0
  | 2 => Hurwitz.ofLipschitz 1 0 1 0
  | _ => Hurwitz.ofLipschitz 1 0 0 1

private lemma lipUnitOfIdx_lip (idx : ℕ) : (lipUnitOfIdx idx).IsLipschitz ∧ (lipUnitOfIdx idx).norm = 2 := by
  rcases idx with _ | _ | _ | _ <;>
    simp only [lipUnitOfIdx] <;>
    exact ⟨Hurwitz.ofLipschitz_isLipschitz _ _ _ _, by decide⟩

private lemma lipVecOfH_step (px py pz pw : ℤ) :
    lipVecOfH (hurwitzHalf (Hurwitz.ofLipschitz px py pz pw +
      lipschitzMod2Rep (Hurwitz.ofLipschitz px py pz pw))) =
      (((px + px % 2) / 2 + 16).toNat, ((py + py % 2) / 2 + 16).toNat,
       ((pz + pz % 2) / 2 + 16).toNat, ((pw + pw % 2) / 2 + 16).toNat) := by
  dsimp only [lipVecOfH]
  rw [lipStep_ofLipschitz]

private lemma natHalf8_of_eq {p : ℕ} {x : ℤ} (hp : (p : ℤ) = x + 16) (h1 : -6 ≤ x) (h2 : x ≤ 6) :
    (p + p % 2) / 2 + 8 = ((x + x % 2) / 2 + 16).toNat := by
  omega

private lemma lipStepNat_sound (idx : ℕ) (isR : Bool) (hidx : idx < 4)
    {q : Hurwitz} (hq : q.IsLipschitz) (hq11 : q.norm ≤ 11) :
    lipStepNat idx isR (lipVecOfH q) =
      lipVecOfH (if isR then lipschitz2StepR (lipUnitOfIdx idx) q else lipschitz2StepL (lipUnitOfIdx idx) q) := by
  rcases hq with ⟨w, hw⟩
  have hn : (q.a + w) ^ 2 + (q.b + w) ^ 2 + (q.c + w) ^ 2 + w ^ 2 ≤ 11 := by
    have hz := Hurwitz.normZ_ofLipschitz (q.a + w) (q.b + w) (q.c + w) w
    have hq_eq : Hurwitz.ofLipschitz (q.a + w) (q.b + w) (q.c + w) w = q := by
      ext <;> simp [Hurwitz.ofLipschitz, hw]; omega
    rw [hq_eq, ← Hurwitz.norm_cast] at hz
    exact_mod_cast (by linarith [show (q.norm : ℤ) ≤ 11 by exact_mod_cast hq11] : _)
  have hb : -3 ≤ q.a + w ∧ q.a + w ≤ 3 ∧ -3 ≤ q.b + w ∧ q.b + w ≤ 3 ∧
      -3 ≤ q.c + w ∧ q.c + w ≤ 3 ∧ -3 ≤ w ∧ w ≤ 3 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      nlinarith only [hn, sq_nonneg (q.a + w), sq_nonneg (q.b + w), sq_nonneg (q.c + w), sq_nonneg w]
  have hw2 : q.d / 2 = w := by omega
  have hlc : lipCoords q = (q.a + w, q.b + w, q.c + w, w) := by simp [lipCoords, hw2]
  have hv_eq : lipVecOfH q =
      ((q.a + w + 16).toNat, (q.b + w + 16).toNat, (q.c + w + 16).toNat, (w + 16).toNat) := by
    dsimp only [lipVecOfH]; rw [hlc]
  by_cases he : (q.a + w) % 2 = 0 ∧ (q.b + w) % 2 = 0 ∧ (q.c + w) % 2 = 0 ∧ w % 2 = 0
  · have hbe : ((q.a + w + 16).toNat % 2 == 0 && (q.b + w + 16).toNat % 2 == 0 &&
        (q.c + w + 16).toNat % 2 == 0 && (w + 16).toNat % 2 == 0) = true := by
      simp only [Bool.and_eq_true, beq_iff_eq]; omega
    have hrhs_if : (if isR then lipschitz2StepR (lipUnitOfIdx idx) q else lipschitz2StepL (lipUnitOfIdx idx) q) =
        hurwitzHalf q := by
      cases isR <;> simp [lipschitz2StepR, lipschitz2StepL, hlc, he]
    rw [hrhs_if, hv_eq]
    dsimp only [lipStepNat]
    rw [hbe]; simp only [↓reduceIte]
    obtain ⟨w', rfl⟩ := Int.dvd_of_emod_eq_zero he.2.2.2
    obtain ⟨a', ha'⟩ := Int.dvd_of_emod_eq_zero (by omega : (q.a) % 2 = 0)
    obtain ⟨b', hb'⟩ := Int.dvd_of_emod_eq_zero (by omega : (q.b) % 2 = 0)
    obtain ⟨c', hc'⟩ := Int.dvd_of_emod_eq_zero (by omega : (q.c) % 2 = 0)
    dsimp only [lipVecOfH, lipCoords, hurwitzHalf]
    rw [ha', hb', hc', hw]
    have hdw2 : (2 * w' + 2 * w') / 2 / 2 = w' := by
      have h1 : (2 * w' + 2 * w') / 2 = 2 * w' := by omega
      rw [h1]; omega
    have ha2 : 2 * a' / 2 = a' := by omega
    have hb2 : 2 * b' / 2 = b' := by omega
    have hc2 : 2 * c' / 2 = c' := by omega
    rw [hdw2, ha2, hb2, hc2]
    have ha_lo : -3 ≤ 2 * a' + 2 * w' := by omega
    have hb_lo : -3 ≤ 2 * b' + 2 * w' := by omega
    have hc_lo : -3 ≤ 2 * c' + 2 * w' := by omega
    have hw_lo : -3 ≤ 2 * w' := by omega
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> dsimp only <;> omega
  · have hbe : ((q.a + w + 16).toNat % 2 == 0 && (q.b + w + 16).toNat % 2 == 0 &&
        (q.c + w + 16).toNat % 2 == 0 && (w + 16).toNat % 2 == 0) = false := by
      refine Bool.eq_false_iff.mpr fun h => he ?_
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      omega
    have he' : ¬ ((lipCoords q).1 % 2 = 0 ∧ (lipCoords q).2.1 % 2 = 0 ∧
        (lipCoords q).2.2.1 % 2 = 0 ∧ (lipCoords q).2.2.2 % 2 = 0) := by
      simpa [hlc] using he
    have hmulL0 : lipUnitOfIdx 0 * q = Hurwitz.ofLipschitz
        ((q.a + w) - (q.b + w)) ((q.b + w) + (q.a + w)) ((q.c + w) - w) (w + (q.c + w)) := by
      ext <;> simp [lipUnitOfIdx, Hurwitz.ofLipschitz, hw] <;> ring
    have hmulR0 : q * lipUnitOfIdx 0 = Hurwitz.ofLipschitz
        ((q.a + w) - (q.b + w)) ((q.b + w) + (q.a + w)) ((q.c + w) + w) (w - (q.c + w)) := by
      ext <;> simp [lipUnitOfIdx, Hurwitz.ofLipschitz, hw] <;> ring
    have hmulL1 : lipUnitOfIdx 1 * q = Hurwitz.ofLipschitz
        ((q.a + w) + (q.b + w)) ((q.b + w) - (q.a + w)) ((q.c + w) + w) (w - (q.c + w)) := by
      ext <;> simp [lipUnitOfIdx, Hurwitz.ofLipschitz, hw] <;> ring
    have hmulR1 : q * lipUnitOfIdx 1 = Hurwitz.ofLipschitz
        ((q.a + w) + (q.b + w)) ((q.b + w) - (q.a + w)) ((q.c + w) - w) (w + (q.c + w)) := by
      ext <;> simp [lipUnitOfIdx, Hurwitz.ofLipschitz, hw] <;> ring
    have hmulL2 : lipUnitOfIdx 2 * q = Hurwitz.ofLipschitz
        ((q.a + w) - (q.c + w)) ((q.b + w) + w) ((q.c + w) + (q.a + w)) (w - (q.b + w)) := by
      ext <;> simp [lipUnitOfIdx, Hurwitz.ofLipschitz, hw] <;> ring
    have hmulR2 : q * lipUnitOfIdx 2 = Hurwitz.ofLipschitz
        ((q.a + w) - (q.c + w)) ((q.b + w) - w) ((q.c + w) + (q.a + w)) (w + (q.b + w)) := by
      ext <;> simp [lipUnitOfIdx, Hurwitz.ofLipschitz, hw] <;> ring
    have hmulL3 : lipUnitOfIdx 3 * q = Hurwitz.ofLipschitz
        ((q.a + w) - w) ((q.b + w) - (q.c + w)) ((q.c + w) + (q.b + w)) (w + (q.a + w)) := by
      ext <;> simp [lipUnitOfIdx, Hurwitz.ofLipschitz, hw] <;> ring
    have hmulR3 : q * lipUnitOfIdx 3 = Hurwitz.ofLipschitz
        ((q.a + w) - w) ((q.b + w) + (q.c + w)) ((q.c + w) - (q.b + w)) (w + (q.a + w)) := by
      ext <;> simp [lipUnitOfIdx, Hurwitz.ofLipschitz, hw] <;> ring
    have hidx_cases : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 := by omega
    cases isR
    · simp only [lipschitz2StepL, he', Bool.false_eq_true, ↓reduceIte]
      rw [hv_eq]
      rcases hidx_cases with rfl | rfl | rfl | rfl
      · rw [hmulL0, lipVecOfH_step]; dsimp only [lipStepNat]; rw [hbe]; simp only [Bool.false_eq_true, ↓reduceIte]
        exact Prod.ext (natHalf8_of_eq (by omega) (by omega) (by omega))
          (Prod.ext (natHalf8_of_eq (by omega) (by omega) (by omega))
            (Prod.ext (natHalf8_of_eq (by omega) (by omega) (by omega))
              (natHalf8_of_eq (by omega) (by omega) (by omega))))
      · rw [hmulL1, lipVecOfH_step]; dsimp only [lipStepNat]; rw [hbe]; simp only [Bool.false_eq_true, ↓reduceIte]
        exact Prod.ext (natHalf8_of_eq (by omega) (by omega) (by omega))
          (Prod.ext (natHalf8_of_eq (by omega) (by omega) (by omega))
            (Prod.ext (natHalf8_of_eq (by omega) (by omega) (by omega))
              (natHalf8_of_eq (by omega) (by omega) (by omega))))
      · rw [hmulL2, lipVecOfH_step]; dsimp only [lipStepNat]; rw [hbe]; simp only [Bool.false_eq_true, ↓reduceIte]
        exact Prod.ext (natHalf8_of_eq (by omega) (by omega) (by omega))
          (Prod.ext (natHalf8_of_eq (by omega) (by omega) (by omega))
            (Prod.ext (natHalf8_of_eq (by omega) (by omega) (by omega))
              (natHalf8_of_eq (by omega) (by omega) (by omega))))
      · rw [hmulL3, lipVecOfH_step]; dsimp only [lipStepNat]; rw [hbe]; simp only [Bool.false_eq_true, ↓reduceIte]
        exact Prod.ext (natHalf8_of_eq (by omega) (by omega) (by omega))
          (Prod.ext (natHalf8_of_eq (by omega) (by omega) (by omega))
            (Prod.ext (natHalf8_of_eq (by omega) (by omega) (by omega))
              (natHalf8_of_eq (by omega) (by omega) (by omega))))
    · simp only [lipschitz2StepR, he', ↓reduceIte]
      rw [hv_eq]
      rcases hidx_cases with rfl | rfl | rfl | rfl
      · rw [hmulR0, lipVecOfH_step]; dsimp only [lipStepNat]; rw [hbe]; simp only [Bool.false_eq_true, ↓reduceIte]
        exact Prod.ext (natHalf8_of_eq (by omega) (by omega) (by omega))
          (Prod.ext (natHalf8_of_eq (by omega) (by omega) (by omega))
            (Prod.ext (natHalf8_of_eq (by omega) (by omega) (by omega))
              (natHalf8_of_eq (by omega) (by omega) (by omega))))
      · rw [hmulR1, lipVecOfH_step]; dsimp only [lipStepNat]; rw [hbe]; simp only [Bool.false_eq_true, ↓reduceIte]
        exact Prod.ext (natHalf8_of_eq (by omega) (by omega) (by omega))
          (Prod.ext (natHalf8_of_eq (by omega) (by omega) (by omega))
            (Prod.ext (natHalf8_of_eq (by omega) (by omega) (by omega))
              (natHalf8_of_eq (by omega) (by omega) (by omega))))
      · rw [hmulR2, lipVecOfH_step]; dsimp only [lipStepNat]; rw [hbe]; simp only [Bool.false_eq_true, ↓reduceIte]
        exact Prod.ext (natHalf8_of_eq (by omega) (by omega) (by omega))
          (Prod.ext (natHalf8_of_eq (by omega) (by omega) (by omega))
            (Prod.ext (natHalf8_of_eq (by omega) (by omega) (by omega))
              (natHalf8_of_eq (by omega) (by omega) (by omega))))
      · rw [hmulR3, lipVecOfH_step]; dsimp only [lipStepNat]; rw [hbe]; simp only [Bool.false_eq_true, ↓reduceIte]
        exact Prod.ext (natHalf8_of_eq (by omega) (by omega) (by omega))
          (Prod.ext (natHalf8_of_eq (by omega) (by omega) (by omega))
            (Prod.ext (natHalf8_of_eq (by omega) (by omega) (by omega))
              (natHalf8_of_eq (by omega) (by omega) (by omega))))

private lemma lip_sq_shift (x : ℤ) (hx : -3 ≤ x) :
    (((if 16 ≤ (x + 16).toNat then (x + 16).toNat - 16 else 16 - (x + 16).toNat : ℕ) : ℤ) ^ 2) = x ^ 2 := by
  have hxN : ((x + 16).toNat : ℤ) = x + 16 := by omega
  by_cases h : 16 ≤ (x + 16).toNat
  · have hu : ((if 16 ≤ (x + 16).toNat then (x + 16).toNat - 16 else 16 - (x + 16).toNat : ℕ) : ℤ) = x := by
      simp only [h, ↓reduceIte]; omega
    rw [hu]
  · have hu : ((if 16 ≤ (x + 16).toNat then (x + 16).toNat - 16 else 16 - (x + 16).toNat : ℕ) : ℤ) = -x := by
      simp only [h, ↓reduceIte]; omega
    rw [hu]; ring

private lemma lipReachFix_sound (idx : ℕ) (isR : Bool) (hidx : idx < 4) :
    let f : Hurwitz → Hurwitz := fun q =>
      if isR then lipschitz2StepR (lipUnitOfIdx idx) q else lipschitz2StepL (lipUnitOfIdx idx) q
    ∀ t : ℕ, ∀ z : Hurwitz, z.IsLipschitz → z.norm ≤ 11 →
      lipReachFix idx isR t (lipVecOfH z) = true →
      ∃ k : ℕ, k ≤ t ∧ f (f^[k] z) = f^[k] z := by
  intro f t
  have hstep_lip : ∀ z : Hurwitz, z.IsLipschitz → (f z).IsLipschitz := fun z hz => by
    have := lipschitz2Step_isLipschitz (lipUnitOfIdx_lip idx).1 hz
    cases isR <;> simp only [f, Bool.false_eq_true, ↓reduceIte] <;> [exact this.1; exact this.2]
  have hstep_11 : ∀ z : Hurwitz, z.IsLipschitz → z.norm ≤ 11 → (f z).norm ≤ 11 := fun z hz h11 => by
    have := (lipschitz2Step_norm2_contraction_box11 (lipUnitOfIdx_lip idx).1 (lipUnitOfIdx_lip idx).2 hz).2 h11
    cases isR <;> simp only [f, Bool.false_eq_true, ↓reduceIte] <;> [exact this.1; exact this.2]
  induction t with
  | zero =>
    intro z hz hz11 hr
    dsimp only [lipReachFix, lipIsFixedNat] at hr
    simp only [Bool.and_eq_true, beq_iff_eq] at hr
    rw [lipStepNat_sound idx isR hidx hz hz11] at hr
    have hf_lip := hstep_lip z hz
    have hf_11 := hstep_11 z hz hz11
    have hvec : lipVecOfH (f z) = lipVecOfH z := by
      obtain ⟨⟨⟨e1, e2⟩, e3⟩, e4⟩ := hr
      rcases hA : lipVecOfH (f z) with ⟨a1, a2, a3, a4⟩
      rcases hB : lipVecOfH z with ⟨b1, b2, b3, b4⟩
      rw [hA, hB] at e1 e2 e3 e4
      dsimp only at e1 e2 e3 e4
      subst e1; subst e2; subst e3; subst e4; rfl
    exact ⟨0, le_refl 0, lipVecOfH_inj hf_lip hz hf_11 hz11 hvec⟩
  | succ t ih =>
    intro z hz hz11 hr
    dsimp only [lipReachFix] at hr
    rw [Bool.or_eq_true] at hr
    rcases hr with hfx | hrec
    · simp only [lipIsFixedNat, Bool.and_eq_true, beq_iff_eq] at hfx
      rw [lipStepNat_sound idx isR hidx hz hz11] at hfx
      have hf_lip := hstep_lip z hz
      have hf_11 := hstep_11 z hz hz11
      have hvec : lipVecOfH (f z) = lipVecOfH z := by
        obtain ⟨⟨⟨e1, e2⟩, e3⟩, e4⟩ := hfx
        rcases hA : lipVecOfH (f z) with ⟨a1, a2, a3, a4⟩
        rcases hB : lipVecOfH z with ⟨b1, b2, b3, b4⟩
        rw [hA, hB] at e1 e2 e3 e4
        dsimp only at e1 e2 e3 e4
        subst e1; subst e2; subst e3; subst e4; rfl
      exact ⟨0, Nat.zero_le _, lipVecOfH_inj hf_lip hz hf_11 hz11 hvec⟩
    · rw [lipStepNat_sound idx isR hidx hz hz11] at hrec
      obtain ⟨k, hkt, hkfix⟩ := ih (f z) (hstep_lip z hz) (hstep_11 z hz hz11) hrec
      exact ⟨k + 1, by omega, by simpa only [Function.iterate_succ_apply] using hkfix⟩

private lemma lipIdx_converges (idx : ℕ) (hidx : idx < 4) (isR : Bool) :
    let f : Hurwitz → Hurwitz := fun q =>
      if isR then lipschitz2StepR (lipUnitOfIdx idx) q else lipschitz2StepL (lipUnitOfIdx idx) q
    let fps := lipschitz16Reps.filter fun p => decide (f p = p)
    fps.Nodup ∧ fps.length = 4 ∧ (∀ p ∈ fps, f p = p) ∧
    (∀ q : Hurwitz, q.IsLipschitz → ∃ k : ℕ, f^[k] q ∈ fps) := by
  intro f fps
  have hfp_meta : fps.Nodup ∧ fps.length = 4 := by
    rcases show idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 by omega with rfl | rfl | rfl | rfl <;>
      cases isR <;> exact ⟨by decide, by decide⟩
  have hstep_lip : ∀ z : Hurwitz, z.IsLipschitz → (f z).IsLipschitz := fun z hz => by
    have := lipschitz2Step_isLipschitz (lipUnitOfIdx_lip idx).1 hz
    cases isR <;> simp only [f, Bool.false_eq_true, ↓reduceIte] <;> [exact this.1; exact this.2]
  have hstep_11 : ∀ z : Hurwitz, z.IsLipschitz → z.norm ≤ 11 → (f z).norm ≤ 11 := fun z hz h11 => by
    have := (lipschitz2Step_norm2_contraction_box11 (lipUnitOfIdx_lip idx).1 (lipUnitOfIdx_lip idx).2 hz).2 h11
    cases isR <;> simp only [f, Bool.false_eq_true, ↓reduceIte] <;> [exact this.1; exact this.2]
  have hstep_lt : ∀ z : Hurwitz, z.IsLipschitz → 12 ≤ z.norm → (f z).norm < z.norm := fun z hz h12 => by
    have := (lipschitz2Step_norm2_contraction_box11 (lipUnitOfIdx_lip idx).1 (lipUnitOfIdx_lip idx).2 hz).1 h12
    cases isR <;> simp only [f, Bool.false_eq_true, ↓reduceIte] <;> [exact this.1; exact this.2]
  have h_it_11 : ∀ t : ℕ, ∀ z : Hurwitz, z.IsLipschitz → z.norm ≤ 11 →
      (f^[t] z).IsLipschitz ∧ (f^[t] z).norm ≤ 11 := by
    intro t
    induction t with
    | zero => intro z hz h11; exact ⟨hz, h11⟩
    | succ t ih =>
      intro z hz h11
      rw [Function.iterate_succ_apply]
      exact ih (f z) (hstep_lip z hz) (hstep_11 z hz h11)
  have h_it_lip : ∀ t : ℕ, ∀ z : Hurwitz, z.IsLipschitz → (f^[t] z).IsLipschitz := by
    intro t
    induction t with
    | zero => intro z hz; exact hz
    | succ t ih => intro z hz; rw [Function.iterate_succ_apply]; exact ih (f z) (hstep_lip z hz)
  have nrm_lip_eq : ∀ z : Hurwitz, z.IsLipschitz → z.norm ≤ 11 →
      13 ≤ (lipVecOfH z).1 ∧ (lipVecOfH z).1 ≤ 19 ∧
      13 ≤ (lipVecOfH z).2.1 ∧ (lipVecOfH z).2.1 ≤ 19 ∧
      13 ≤ (lipVecOfH z).2.2.1 ∧ (lipVecOfH z).2.2.1 ≤ 19 ∧
      13 ≤ (lipVecOfH z).2.2.2 ∧ (lipVecOfH z).2.2.2 ≤ 19 ∧
      lipNrm4 (lipVecOfH z).1 (lipVecOfH z).2.1 (lipVecOfH z).2.2.1 (lipVecOfH z).2.2.2 = z.norm := by
    intro z hz hz11
    rcases hz with ⟨w, hw⟩
    have hz_eq : Hurwitz.ofLipschitz (z.a + w) (z.b + w) (z.c + w) w = z := by
      ext <;> simp [Hurwitz.ofLipschitz, hw]; omega
    have hnz := Hurwitz.normZ_ofLipschitz (z.a + w) (z.b + w) (z.c + w) w
    rw [hz_eq, ← Hurwitz.norm_cast] at hnz
    have hn : (z.a + w) ^ 2 + (z.b + w) ^ 2 + (z.c + w) ^ 2 + w ^ 2 ≤ 11 := by
      exact_mod_cast (by linarith [show (z.norm : ℤ) ≤ 11 by exact_mod_cast hz11] : _)
    have hb : -3 ≤ z.a + w ∧ z.a + w ≤ 3 ∧ -3 ≤ z.b + w ∧ z.b + w ≤ 3 ∧
        -3 ≤ z.c + w ∧ z.c + w ≤ 3 ∧ -3 ≤ w ∧ w ≤ 3 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        nlinarith only [hn, sq_nonneg (z.a + w), sq_nonneg (z.b + w), sq_nonneg (z.c + w), sq_nonneg w]
    have hlc1 : (lipCoords z).1 = z.a + w := by dsimp only [lipCoords]; omega
    have hlc2 : (lipCoords z).2.1 = z.b + w := by dsimp only [lipCoords]; omega
    have hlc3 : (lipCoords z).2.2.1 = z.c + w := by dsimp only [lipCoords]; omega
    have hlc4 : (lipCoords z).2.2.2 = w := by dsimp only [lipCoords]; omega
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [lipVecOfH]; rw [hlc1]; omega
    · dsimp only [lipVecOfH]; rw [hlc1]; omega
    · dsimp only [lipVecOfH]; rw [hlc2]; omega
    · dsimp only [lipVecOfH]; rw [hlc2]; omega
    · dsimp only [lipVecOfH]; rw [hlc3]; omega
    · dsimp only [lipVecOfH]; rw [hlc3]; omega
    · dsimp only [lipVecOfH]; rw [hlc4]; omega
    · dsimp only [lipVecOfH]; rw [hlc4]; omega
    · have hZ : (lipNrm4 (lipVecOfH z).1 (lipVecOfH z).2.1 (lipVecOfH z).2.2.1 (lipVecOfH z).2.2.2 : ℤ) = (z.norm : ℤ) := by
        dsimp only [lipNrm4, lipVecOfH]
        rw [hlc1, hlc2, hlc3, hlc4]
        simp only [sq] at *
        have s0 := lip_sq_shift (z.a + w) hb.1
        have s1 := lip_sq_shift (z.b + w) hb.2.2.1
        have s2 := lip_sq_shift (z.c + w) hb.2.2.2.2.1
        have s3 := lip_sq_shift w hb.2.2.2.2.2.2.1
        simp only [sq] at s0 s1 s2 s3
        push_cast at s0 s1 s2 s3 ⊢
        linarith only [hnz, s0, s1, s2, s3]
      exact Int.ofNat.inj hZ
  have box11_hit : ∀ q : Hurwitz, q.IsLipschitz → q.norm ≤ 11 → ∃ k : ℕ, f^[k] q ∈ fps := by
    intro q hq hq11
    have hcert : lipCheckBox11 idx isR = true := by
      rcases show idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 by omega with rfl | rfl | rfl | rfl <;>
        cases isR
      · exact lipCert0L
      · exact lipCert0R
      · exact lipCert1L
      · exact lipCert1R
      · exact lipCert2L
      · exact lipCert2R
      · exact lipCert3L
      · exact lipCert3R
    obtain ⟨hv0a, hv0b, hv1a, hv1b, hv2a, hv2b, hv3a, hv3b, hnrm4⟩ := nrm_lip_eq q hq hq11
    dsimp only [lipCheckBox11] at hcert
    have l0 := (allLoop_eq_true 7 _).mp hcert ((lipVecOfH q).1 - 13) (by omega)
    rw [show 13 + ((lipVecOfH q).1 - 13) = (lipVecOfH q).1 by omega] at l0
    have l1 := (allLoop_eq_true 7 _).mp l0 ((lipVecOfH q).2.1 - 13) (by omega)
    rw [show 13 + ((lipVecOfH q).2.1 - 13) = (lipVecOfH q).2.1 by omega] at l1
    have l2 := (allLoop_eq_true 7 _).mp l1 ((lipVecOfH q).2.2.1 - 13) (by omega)
    rw [show 13 + ((lipVecOfH q).2.2.1 - 13) = (lipVecOfH q).2.2.1 by omega] at l2
    have l3 := (allLoop_eq_true 7 _).mp l2 ((lipVecOfH q).2.2.2 - 13) (by omega)
    rw [show 13 + ((lipVecOfH q).2.2.2 - 13) = (lipVecOfH q).2.2.2 by omega] at l3
    have hnot11 : ¬ 11 < lipNrm4 (lipVecOfH q).1 (lipVecOfH q).2.1 (lipVecOfH q).2.2.1 (lipVecOfH q).2.2.2 := by omega
    simp only [hnot11, ↓reduceIte] at l3
    obtain ⟨k, _, hkfix⟩ := lipReachFix_sound idx isR hidx 7 q hq hq11 l3
    set fp := f^[k] q
    have hfp_lip : fp.IsLipschitz := (h_it_11 k q hq hq11).1
    have hfp_11 : fp.norm ≤ 11 := (h_it_11 k q hq hq11).2
    obtain ⟨hu0a, hu0b, hu1a, hu1b, hu2a, hu2b, hu3a, hu3b, hnrmf⟩ := nrm_lip_eq fp hfp_lip hfp_11
    have hchk := lipCheckBox11_nonfix_check
    have hi_mem : idx ∈ ([0, 1, 2, 3] : List ℕ) := by
      rcases show idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 by omega with rfl | rfl | rfl | rfl <;> simp
    have hb_mem : isR ∈ ([false, true] : List Bool) := by cases isR <;> simp
    have j0 := (allLoop_eq_true 7 _).mp (List.all_eq_true.mp (List.all_eq_true.mp hchk idx hi_mem) isR hb_mem)
      ((lipVecOfH fp).1 - 13) (by omega)
    rw [show 13 + ((lipVecOfH fp).1 - 13) = (lipVecOfH fp).1 by omega] at j0
    have j1 := (allLoop_eq_true 7 _).mp j0 ((lipVecOfH fp).2.1 - 13) (by omega)
    rw [show 13 + ((lipVecOfH fp).2.1 - 13) = (lipVecOfH fp).2.1 by omega] at j1
    have j2 := (allLoop_eq_true 7 _).mp j1 ((lipVecOfH fp).2.2.1 - 13) (by omega)
    rw [show 13 + ((lipVecOfH fp).2.2.1 - 13) = (lipVecOfH fp).2.2.1 by omega] at j2
    have j3 := (allLoop_eq_true 7 _).mp j2 ((lipVecOfH fp).2.2.2 - 13) (by omega)
    rw [show 13 + ((lipVecOfH fp).2.2.2 - 13) = (lipVecOfH fp).2.2.2 by omega] at j3
    have hnot11f : ¬ 11 < lipNrm4 (lipVecOfH fp).1 (lipVecOfH fp).2.1 (lipVecOfH fp).2.2.1 (lipVecOfH fp).2.2.2 := by omega
    simp only [hnot11f, ↓reduceIte] at j3
    have hfixNat : lipIsFixedNat idx isR (lipVecOfH fp) = true := by
      have hst := lipStepNat_sound idx isR hidx hfp_lip hfp_11
      change lipStepNat idx isR (lipVecOfH fp) = lipVecOfH (f fp) at hst
      dsimp only [f] at hst
      dsimp only at hkfix
      rw [hkfix] at hst
      dsimp only [lipIsFixedNat]
      rw [hst]
      simp only [beq_self_eq_true, Bool.and_self]
    simp only [hfixNat, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at j3
    rcases j3 with ⟨⟨⟨c0, c1⟩, c2⟩, c3⟩
    have hc0 : (lipCoords fp).1 = 0 ∨ (lipCoords fp).1 = 1 := by
      dsimp only [lipVecOfH] at c0; omega
    have hc1 : (lipCoords fp).2.1 = 0 ∨ (lipCoords fp).2.1 = 1 := by
      dsimp only [lipVecOfH] at c1; omega
    have hc2 : (lipCoords fp).2.2.1 = 0 ∨ (lipCoords fp).2.2.1 = 1 := by
      dsimp only [lipVecOfH] at c2; omega
    have hc3 : (lipCoords fp).2.2.2 = 0 ∨ (lipCoords fp).2.2.2 = 1 := by
      dsimp only [lipVecOfH] at c3; omega
    refine ⟨k, ?_⟩
    rw [List.mem_filter]
    refine ⟨?_, decide_eq_true_eq.mpr hkfix⟩
    change fp ∈ lipschitz16Reps
    rw [← ofLipschitz_lipCoords hfp_lip]
    dsimp only [lipschitz16Reps]
    simp only [List.mem_flatMap, List.mem_map, List.mem_cons, List.not_mem_nil, or_false]
    exact ⟨_, hc0, _, hc1, _, hc2, _, hc3, rfl⟩
  refine ⟨hfp_meta.1, hfp_meta.2, ?_, ?_⟩
  · intro p hp
    rw [List.mem_filter] at hp
    exact decide_eq_true_eq.mp hp.2
  · intro q hq
    have h_strong : ∀ n : ℕ, ∀ z : Hurwitz, z.IsLipschitz → z.norm = n →
        ∃ k : ℕ, f^[k] z ∈ fps := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro z hz hzn
        by_cases h11 : z.norm ≤ 11
        · exact box11_hit z hz h11
        · obtain ⟨k, hk⟩ := ih (f z).norm (by have := hstep_lt z hz (by omega); omega) _ (hstep_lip z hz) rfl
          exact ⟨k + 1, by simpa only [Function.iterate_succ_apply] using hk⟩
    exact h_strong q.norm q hq rfl

/-- **Global `[1, 1, 1, 1]` Convergence on `ℤ[i, j, k]` (`N(u) = 2`)**:
For all `8` Left & Right maps generated by `1 + i, 1 - i, 1 + j, 1 + k`, EVERY Lipschitz
quaternion `q ∈ ℤ[i, j, k]` eventually lands on one of the exact `4` fixed points (`[1, 1, 1, 1]`),
all lying inside the `{0, 1}^4` unit box (`norm ≤ 4`)! -/
theorem lipschitz_norm2_four_units_converge :
    ∀ u ∈ [Hurwitz.ofLipschitz 1 1 0 0, Hurwitz.ofLipschitz 1 (-1) 0 0,
           Hurwitz.ofLipschitz 1 0 1 0, Hurwitz.ofLipschitz 1 0 0 1],
      (∀ isR : Bool,
        let f : Hurwitz → Hurwitz := fun q => if isR then lipschitz2StepR u q else lipschitz2StepL u q
        let fps := lipschitz16Reps.filter fun p => decide (f p = p)
        fps.Nodup ∧ fps.length = 4 ∧ (∀ p ∈ fps, f p = p) ∧
        (∀ q : Hurwitz, q.IsLipschitz → ∃ k : ℕ, f^[k] q ∈ fps)) := by
  intro u hu isR
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl
  · exact lipIdx_converges 0 (by omega) isR
  · exact lipIdx_converges 1 (by omega) isR
  · exact lipIdx_converges 2 (by omega) isR
  · exact lipIdx_converges 3 (by omega) isR

end HalfIntHurwitzAtlas

/-!
===============================================================================
PARTS 2 & 3: ELEMENTARY UNBOUNDED CYCLES (`k = 2, 3..501` AND `k = 3..7`)
===============================================================================
-/

section UnboundedElementaryCycles

open FiveAndSevenXOneTwoAndThreeCycles

/-- An exact `k`-odd-step Syracuse cycle on positive odd natural numbers under `x ↦ (a * x + b) / 2^v`:
here `k` counts total odd Syracuse iterates (which equals `C.K` for any `C : AxbMCycle a b m`). -/
structure SyrOddCycle (a : ℕ) (b : ℤ) (k : ℕ) where
  hk : 1 ≤ k
  x : Fin k → ℕ
  v : Fin k → ℕ
  hx_pos : ∀ i : Fin k, 1 ≤ x i
  hx_odd : ∀ i : Fin k, x i % 2 = 1
  hv_pos : ∀ i : Fin k, 1 ≤ v i
  hstep : ∀ i : Fin k,
    (a : ℤ) * (x i : ℤ) + b = (2 ^ (v i) : ℤ) * (x (nextIdx hk i) : ℤ)

/-- Total `2`-adic exponent sum `∑ i, C.v i` across the `k` odd steps of `C`. -/
def SyrOddCycle.K {a k : ℕ} {b : ℤ} (C : SyrOddCycle a b k) : ℕ :=
  ∑ i : Fin k, C.v i

/-- A `k`-odd-step cycle is primitive when its `k` odd states are pairwise distinct. -/
def SyrOddCycle.IsPrimitive {a k : ℕ} {b : ℤ} (C : SyrOddCycle a b k) : Prop :=
  Function.Injective C.x

private lemma nextIdx_shiftIdx {m : ℕ} (hm : 1 ≤ m) (i₀ : Fin m) (j : ℕ) :
    nextIdx hm (shiftIdx hm i₀ j) = shiftIdx hm i₀ (j + 1) := by
  rw [← shiftIdx_succ]

/-- Cyclic rotation of a `SyrOddCycle` to start at index `i₀`. -/
def SyrOddCycle.rotate {a k : ℕ} {b : ℤ} (C : SyrOddCycle a b k) (i₀ : Fin k) :
    SyrOddCycle a b k where
  hk := C.hk
  x j := C.x (shiftIdx C.hk i₀ j.1)
  v j := C.v (shiftIdx C.hk i₀ j.1)
  hx_pos j := C.hx_pos _
  hx_odd j := C.hx_odd _
  hv_pos j := C.hv_pos _
  hstep j := by
    have hnx : shiftIdx C.hk i₀ (nextIdx C.hk j).1 = nextIdx C.hk (shiftIdx C.hk i₀ j.1) := by
      have hj := nextIdx_shiftIdx C.hk i₀ j.1
      by_cases hlt : j.1 + 1 < k
      · have : (nextIdx C.hk j).1 = j.1 + 1 := by simp [nextIdx, Nat.mod_eq_of_lt hlt]
        rw [this, hj]
      · have heq : j.1 + 1 = k := by have := j.2; omega
        have h0 : (nextIdx C.hk j).1 = 0 := by simp [nextIdx, heq]
        rw [h0, shiftIdx_zero]
        have hj' := hj
        rw [heq, shiftIdx_m] at hj'
        exact hj'.symm
    rw [hnx]
    exact C.hstep (shiftIdx C.hk i₀ j.1)

theorem SyrOddCycle.rotate_K {a k : ℕ} {b : ℤ} (C : SyrOddCycle a b k) (i₀ : Fin k) :
    (C.rotate i₀).K = C.K := by
  unfold SyrOddCycle.K SyrOddCycle.rotate
  dsimp only
  have hbij := shiftIdx_bijective C.hk i₀
  exact Fintype.sum_bijective (fun r : Fin k => shiftIdx C.hk i₀ r.1) hbij _ _ (fun _ => rfl)

theorem SyrOddCycle.rotate_zero_x {a k : ℕ} {b : ℤ} (C : SyrOddCycle a b k) (i₀ : Fin k) :
    (C.rotate i₀).x ⟨0, C.hk⟩ = C.x i₀ := by
  simp [SyrOddCycle.rotate, shiftIdx_zero]

theorem SyrOddCycle.rotate_zero_v {a k : ℕ} {b : ℤ} (C : SyrOddCycle a b k) (i₀ : Fin k) :
    (C.rotate i₀).v ⟨0, C.hk⟩ = C.v i₀ := by
  simp [SyrOddCycle.rotate, shiftIdx_zero]

/-- Deterministic uniqueness of the odd-step `(v, y)` satisfying `(a * x + b) = 2^v * y` with `Odd y`. -/
theorem syrStep_unique {a x v₁ v₂ y₁ y₂ : ℕ} {b : ℤ}
    (h₁ : (a : ℤ) * (x : ℤ) + b = (2 ^ v₁ : ℤ) * (y₁ : ℤ))
    (h₂ : (a : ℤ) * (x : ℤ) + b = (2 ^ v₂ : ℤ) * (y₂ : ℤ))
    (_hy₁_pos : 1 ≤ y₁) (hy₁_odd : y₁ % 2 = 1)
    (_hy₂_pos : 1 ≤ y₂) (hy₂_odd : y₂ % 2 = 1) :
    v₁ = v₂ ∧ y₁ = y₂ := by
  have heqZ : ((2 ^ v₁ * y₁ : ℕ) : ℤ) = ((2 ^ v₂ * y₂ : ℕ) : ℤ) := by
    push_cast; linarith
  have heq : 2 ^ v₁ * y₁ = 2 ^ v₂ * y₂ := Int.ofNat.inj heqZ
  rcases Nat.lt_trichotomy v₁ v₂ with hlt | rfl | hgt
  · have hdvd : 2 ^ v₁ * y₁ = 2 ^ v₁ * (2 ^ (v₂ - v₁) * y₂) := by
      rw [← mul_assoc, ← pow_add, show v₁ + (v₂ - v₁) = v₂ by omega, heq]
    have hy1 : y₁ = 2 ^ (v₂ - v₁) * y₂ := Nat.mul_left_cancel (by positivity) hdvd
    have heven : 2 ∣ y₁ := by
      rw [hy1]
      have hpos : 1 ≤ v₂ - v₁ := by omega
      rw [← Nat.sub_add_cancel hpos, pow_succ', mul_assoc]
      exact dvd_mul_right 2 _
    omega
  · refine ⟨rfl, Nat.mul_left_cancel (by positivity) heq⟩
  · have hdvd : 2 ^ v₂ * (2 ^ (v₁ - v₂) * y₁) = 2 ^ v₂ * y₂ := by
      rw [← mul_assoc, ← pow_add, show v₂ + (v₁ - v₂) = v₁ by omega, heq]
    have hy2 : y₂ = 2 ^ (v₁ - v₂) * y₁ := (Nat.mul_left_cancel (by positivity) hdvd).symm
    have heven : 2 ∣ y₂ := by
      rw [hy2]
      have hpos : 1 ≤ v₁ - v₂ := by omega
      rw [← Nat.sub_add_cancel hpos, pow_succ', mul_assoc]
      exact dvd_mul_right 2 _
    omega

/-- If one iterate `C.x i₀ = 1` satisfies `(a : ℤ) + b = 2 ^ (C.v i₀)`, then `C.x i = 1` everywhere! -/
theorem syrOddCycle_all_one_of_one_and_pow2 {a k : ℕ} {b : ℤ} (C : SyrOddCycle a b k)
    (i₀ : Fin k) (hx0 : C.x i₀ = 1) (hp0 : (a : ℤ) + b = (2 ^ (C.v i₀) : ℤ)) :
    ∀ i : Fin k, C.x i = 1 := by
  have hshift : ∀ r : ℕ, C.x (shiftIdx C.hk i₀ r) = 1 ∧ C.v (shiftIdx C.hk i₀ r) = C.v i₀ := by
    intro r
    induction r with
    | zero => rw [shiftIdx_zero]; exact ⟨hx0, rfl⟩
    | succ r ih =>
      rw [shiftIdx_succ]
      have hst := C.hstep (shiftIdx C.hk i₀ r)
      rw [ih.1] at hst
      have hun := syrStep_unique hst (y₁ := C.x (nextIdx C.hk (shiftIdx C.hk i₀ r)))
        (v₂ := C.v i₀) (y₂ := 1) (by rw [Nat.cast_one, mul_one, mul_one]; exact hp0)
        (C.hx_pos _) (C.hx_odd _) (le_refl 1) (by decide)
      have hx_nx : C.x (nextIdx C.hk (shiftIdx C.hk i₀ r)) = 1 := hun.2
      have hv_nx_step := C.hstep (nextIdx C.hk (shiftIdx C.hk i₀ r))
      rw [hx_nx] at hv_nx_step
      have hun2 := syrStep_unique hv_nx_step
        (y₁ := C.x (nextIdx C.hk (nextIdx C.hk (shiftIdx C.hk i₀ r))))
        (v₂ := C.v i₀) (y₂ := 1) (by rw [Nat.cast_one, mul_one, mul_one]; exact hp0)
        (C.hx_pos _) (C.hx_odd _) (le_refl 1) (by decide)
      exact ⟨hx_nx, hun2.1⟩
  intro i
  obtain ⟨r, hr⟩ := (shiftIdx_bijective C.hk i₀).2 i
  rw [← hr]
  exact (hshift r.1).1

/-- General deterministic propagation around `Fin k`: if `P : ℕ → Prop` is preserved by
every odd Syracuse step `(a * x + b = 2^v * y)` with odd positive `y`, and `P (C.x i₀)`,
then `P (C.x i)` holds at EVERY vertex `i : Fin k`! -/
theorem syrOddCycle_propagate {a k : ℕ} {b : ℤ} (C : SyrOddCycle a b k)
    (P : ℕ → Prop)
    (hstepP : ∀ x y v : ℕ, 1 ≤ y → y % 2 = 1 → P x → (a : ℤ) * (x : ℤ) + b = (2 ^ v : ℤ) * (y : ℤ) → P y)
    (i₀ : Fin k) (h0 : P (C.x i₀)) :
    ∀ i : Fin k, P (C.x i) := by
  have hshift : ∀ r : ℕ, P (C.x (shiftIdx C.hk i₀ r)) := by
    intro r
    induction r with
    | zero => rw [shiftIdx_zero]; exact h0
    | succ r ih =>
      rw [shiftIdx_succ]
      exact hstepP _ _ _ (C.hx_pos _) (C.hx_odd _) ih (C.hstep _)
  intro i
  obtain ⟨r, hr⟩ := (shiftIdx_bijective C.hk i₀).2 i
  rw [← hr]
  exact hshift r.1

/-- **Exact Bridge `AxbMCycle a b m → SyrOddCycle a b C.K`**:
every valley cycle `C : AxbMCycle a b m` induces a `C.K`-odd-step Syracuse cycle starting at ANY
chosen valley `i₀ : Fin m`, with `(C.toSyrOddCycleAt ha ha_odd hb i₀).x ⟨0, C.K_pos⟩ = C.t i₀`! -/
noncomputable def syrOddCycleOfAxb {a m : ℕ} {b : ℤ} (C : AxbMCycle a b m)
    (ha : 3 ≤ a) (ha_odd : a % 2 = 1) (hb : b = 1 ∨ b = -1) (i₀ : Fin m) :
    SyrOddCycle a b C.K := by
  have hk_pos : 1 ≤ C.K := C.K_pos
  have hodd : ∀ r : ℕ, cycleOddSeq C i₀ r % 2 = 1 := by
    intro r
    dsimp only [cycleOddSeq]
    exact C.hodd _ _ (cycleOddState_lt C i₀ r)
  have hpos : ∀ r : ℕ, 1 ≤ cycleOddSeq C i₀ r := fun r => by
    have := hodd r; omega
  have hstep_ex : ∀ r : ℕ, ∃ v : ℕ, 1 ≤ v ∧
      (a : ℤ) * (cycleOddSeq C i₀ r : ℤ) + b = (2 ^ v : ℤ) * (cycleOddSeq C i₀ (r + 1) : ℤ) := by
    intro r
    obtain ⟨_, v, hv⟩ := cycleOddSeq_step ha_odd hb C i₀ r
    have heqZ : (a : ℤ) * (cycleOddSeq C i₀ r : ℤ) + b = (2 ^ v : ℤ) * (cycleOddSeq C i₀ (r + 1) : ℤ) := by
      rcases hb with rfl | rfl
      · simp only [beq_self_eq_true, ↓reduceIte] at hv
        exact_mod_cast hv
      · simp only [show ((-1 : ℤ) == 1) = false by rfl, Bool.false_eq_true, ↓reduceIte] at hv
        have h1le : 1 ≤ a * cycleOddSeq C i₀ r := by
          have := hpos r
          nlinarith
        zify [h1le] at hv
        exact hv
    have hv_pos : 1 ≤ v := by
      by_contra hv0
      have hvz : v = 0 := by omega
      rw [hvz, pow_zero, one_mul] at heqZ
      have hr0 := hodd r
      have hr1 := hodd (r + 1)
      have hax : (a * cycleOddSeq C i₀ r) % 2 = 1 := by rw [Nat.mul_mod, ha_odd, hr0]
      have heqN : ((a * cycleOddSeq C i₀ r : ℕ) : ℤ) + b = (cycleOddSeq C i₀ (r + 1) : ℤ) := by
        push_cast; exact heqZ
      rcases hb with rfl | rfl <;> omega
    exact ⟨v, hv_pos, heqZ⟩
  refine
    { hk := hk_pos
      x := fun j => cycleOddSeq C i₀ j.1
      v := fun j => Nat.find (hstep_ex j.1)
      hx_pos := fun j => hpos j.1
      hx_odd := fun j => hodd j.1
      hv_pos := fun j => (Nat.find_spec (hstep_ex j.1)).1
      hstep := fun j => ?_ }
  have hnx : cycleOddSeq C i₀ (nextIdx hk_pos j).1 = cycleOddSeq C i₀ (j.1 + 1) := by
    by_cases hlt : j.1 + 1 < C.K
    · simp [nextIdx, Nat.mod_eq_of_lt hlt]
    · have heq : j.1 + 1 = C.K := by have := j.2; omega
      have h0 : (nextIdx hk_pos j).1 = 0 := by simp [nextIdx, heq]
      rw [h0, heq, cycleOddSeq_K]
      rfl
  rw [hnx]
  exact (Nat.find_spec (hstep_ex j.1)).2

theorem syrOddCycleOfAxb_zero {a m : ℕ} {b : ℤ} (C : AxbMCycle a b m)
    (ha : 3 ≤ a) (ha_odd : a % 2 = 1) (hb : b = 1 ∨ b = -1) (i₀ : Fin m) :
    (syrOddCycleOfAxb C ha ha_odd hb i₀).x ⟨0, C.K_pos⟩ = C.t i₀ := by
  rfl

theorem syrOddCycleOfAxb_visits_all {a m : ℕ} {b : ℤ} (C : AxbMCycle a b m)
    (ha : 3 ≤ a) (ha_odd : a % 2 = 1) (hb : b = 1 ∨ b = -1) (i₀ i₁ : Fin m) :
    ∃ r : Fin C.K, (syrOddCycleOfAxb C ha ha_odd hb i₀).x r = C.t i₁ := by
  obtain ⟨⟨n, hn⟩, hsh⟩ := (shiftIdx_bijective C.hm i₀).2 i₁
  let f : ℕ → ℕ := fun j => C.k (shiftIdx C.hm i₀ j)
  let r : ℕ := ∑ j ∈ Finset.range n, f j
  have hK_eq : C.K = ∑ j ∈ Finset.range m, f j := by
    unfold AxbMCycle.K f
    have hbij := shiftIdx_bijective C.hm i₀
    have h1 : ∑ i : Fin m, C.k i = ∑ t : Fin m, C.k (shiftIdx C.hm i₀ t.1) :=
      (Fintype.sum_bijective _ hbij _ _ (fun _ => rfl)).symm
    rw [h1]
    exact Fin.sum_univ_eq_sum_range (fun j => C.k (shiftIdx C.hm i₀ j)) m
  have hr_lt : r < C.K := by
    rw [hK_eq]
    have hsplit : ∑ j ∈ Finset.range m, f j =
        (∑ j ∈ Finset.range n, f j) + ∑ j ∈ Finset.Ico n m, f j := by
      rw [← Nat.Ico_zero_eq_range n, ← Nat.Ico_zero_eq_range m,
        Finset.sum_Ico_consecutive _ (Nat.zero_le n) (Nat.le_of_lt hn)]
    rw [hsplit]
    have hmem : n ∈ Finset.Ico n m := Finset.mem_Ico.mpr ⟨le_refl n, hn⟩
    have hfn_le : f n ≤ ∑ j ∈ Finset.Ico n m, f j :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem
    have hfn_pos : 1 ≤ f n := C.hk_pos _
    dsimp only [r]; omega
  refine ⟨⟨r, hr_lt⟩, ?_⟩
  change cycleOddSeq C i₀ r = C.t i₁
  dsimp only [cycleOddSeq, cycleOddState, r, f]
  rw [cycleOddStep_blocks C i₀ n]
  dsimp only at hsh ⊢
  simp only [compIterPM_zero]
  rw [hsh]

private lemma syrOddCycleOfAxb_eq_cast {a m k : ℕ} {b : ℤ} (C : AxbMCycle a b m)
    (ha : 3 ≤ a) (ha_odd : a % 2 = 1) (hb : b = 1 ∨ b = -1) (i₀ : Fin m)
    (hk : C.K = k) :
    ∃ S : SyrOddCycle a b k, ∀ i : Fin m, ∃ r : Fin k, S.x r = C.t i := by
  subst hk
  exact ⟨syrOddCycleOfAxb C ha ha_odd hb i₀,
    fun i => syrOddCycleOfAxb_visits_all C ha ha_odd hb i₀ i⟩


/-! ### Part 2 (`[DK4] + [DL3] + [DM1]`): Elementary `k = 2` Cycle Law (`3 ≤ a ≤ 501`) & `181x + 1` -/

/-- Exact `2`-odd-step Diophantine equation:
`(2^{v₀+v₁} - a^2) x₀ = b (a + 2^{v₀})` and `(2^{v₀+v₁} - a^2) x₁ = b (a + 2^{v₁})`. -/
theorem syrTwoCycle_diophantine {a : ℕ} {b : ℤ} (C : SyrOddCycle a b 2) :
    ((2 ^ (C.v ⟨0, C.hk⟩ + C.v ⟨1, by omega⟩) : ℤ) - (a : ℤ) ^ 2) * (C.x ⟨0, C.hk⟩ : ℤ) =
      b * ((a : ℤ) + 2 ^ (C.v ⟨0, C.hk⟩)) ∧
    ((2 ^ (C.v ⟨0, C.hk⟩ + C.v ⟨1, by omega⟩) : ℤ) - (a : ℤ) ^ 2) * (C.x ⟨1, by omega⟩ : ℤ) =
      b * ((a : ℤ) + 2 ^ (C.v ⟨1, by omega⟩)) := by
  have h0 := C.hstep ⟨0, C.hk⟩
  have h1 := C.hstep ⟨1, by omega⟩
  have hn0 : nextIdx C.hk ⟨0, C.hk⟩ = ⟨1, by omega⟩ := by ext; simp [nextIdx]
  have hn1 : nextIdx C.hk ⟨1, by omega⟩ = ⟨0, C.hk⟩ := by ext; simp [nextIdx]
  rw [hn0] at h0
  rw [hn1] at h1
  rw [pow_add]
  constructor
  · calc ((2 ^ C.v ⟨0, C.hk⟩ : ℤ) * 2 ^ C.v ⟨1, by omega⟩ - (a : ℤ) ^ 2) * (C.x ⟨0, C.hk⟩ : ℤ)
        = (2 ^ C.v ⟨0, C.hk⟩ : ℤ) * ((2 ^ C.v ⟨1, by omega⟩ : ℤ) * (C.x ⟨0, C.hk⟩ : ℤ)) -
            (a : ℤ) * ((a : ℤ) * (C.x ⟨0, C.hk⟩ : ℤ)) := by ring
      _ = (2 ^ C.v ⟨0, C.hk⟩ : ℤ) * ((a : ℤ) * (C.x ⟨1, by omega⟩ : ℤ) + b) -
            (a : ℤ) * ((2 ^ C.v ⟨0, C.hk⟩ : ℤ) * (C.x ⟨1, by omega⟩ : ℤ) - b) := by
          rw [← h1, ← h0]; ring
      _ = b * ((a : ℤ) + 2 ^ C.v ⟨0, C.hk⟩) := by ring
  · calc ((2 ^ C.v ⟨0, C.hk⟩ : ℤ) * 2 ^ C.v ⟨1, by omega⟩ - (a : ℤ) ^ 2) * (C.x ⟨1, by omega⟩ : ℤ)
        = (2 ^ C.v ⟨1, by omega⟩ : ℤ) * ((2 ^ C.v ⟨0, C.hk⟩ : ℤ) * (C.x ⟨1, by omega⟩ : ℤ)) -
            (a : ℤ) * ((a : ℤ) * (C.x ⟨1, by omega⟩ : ℤ)) := by ring
      _ = (2 ^ C.v ⟨1, by omega⟩ : ℤ) * ((a : ℤ) * (C.x ⟨0, C.hk⟩ : ℤ) + b) -
            (a : ℤ) * ((2 ^ C.v ⟨1, by omega⟩ : ℤ) * (C.x ⟨0, C.hk⟩ : ℤ) - b) := by
          rw [← h0, ← h1]; ring
      _ = b * ((a : ℤ) + 2 ^ C.v ⟨1, by omega⟩) := by ring

/-- Elementary zero-transcendence `k = 2` bounds:
- For `b = 1`: `a^2 < 2^{v₀+v₁} ≤ (a+1)^2` and `2^{v₁}(2^{v₀} - 1) ≤ a^2 + a`;
- For `b = -1`: `(a-1)^2 ≤ 2^{v₀+v₁} < a^2`. -/
theorem syrTwoCycle_bracket_bounds {a : ℕ} {b : ℤ} (ha : 3 ≤ a) (hb : b = 1 ∨ b = -1)
    (C : SyrOddCycle a b 2) :
    let v0 := C.v ⟨0, C.hk⟩
    let v1 := C.v ⟨1, by omega⟩
    if b = 1 then a ^ 2 < 2 ^ (v0 + v1) ∧ 2 ^ (v0 + v1) ≤ (a + 1) ^ 2 ∧ 2 ^ v1 * (2 ^ v0 - 1) ≤ a ^ 2 + a
    else (a - 1) ^ 2 ≤ 2 ^ (v0 + v1) ∧ 2 ^ (v0 + v1) < a ^ 2 := by
  intro v0 v1
  obtain ⟨hd0, hd1⟩ := syrTwoCycle_diophantine C
  have hx0 : 1 ≤ C.x ⟨0, C.hk⟩ := C.hx_pos _
  have hx1 : 1 ≤ C.x ⟨1, by omega⟩ := C.hx_pos _
  have hv0 : 1 ≤ v0 := C.hv_pos _
  have hv1 : 1 ≤ v1 := C.hv_pos _
  rcases hb with rfl | rfl
  · simp only [↓reduceIte, one_mul] at hd0 hd1 ⊢
    have hD_pos : (0 : ℤ) < (2 ^ (v0 + v1) : ℤ) - (a : ℤ) ^ 2 := by
      have hr : (0 : ℤ) < (a : ℤ) + 2 ^ v0 := by positivity
      have hx : (0 : ℤ) < (C.x ⟨0, C.hk⟩ : ℤ) := by exact_mod_cast hx0
      nlinarith
    have hlt : a ^ 2 < 2 ^ (v0 + v1) := by
      exact_mod_cast (by push_cast; linarith : ((a ^ 2 : ℕ) : ℤ) < (2 ^ (v0 + v1) : ℤ))
    have hx1Z : (1 : ℤ) ≤ (C.x ⟨1, by omega⟩ : ℤ) := by exact_mod_cast hx1
    have hD_le : (2 ^ (v0 + v1) : ℤ) - (a : ℤ) ^ 2 ≤ (a : ℤ) + 2 ^ v1 := by
      nlinarith
    have hle_a1 : (2 ^ (v0 + v1) : ℕ) ≤ (a + 1) ^ 2 := by
      -- Since v0 ≥ 1, 2^{v1} ≤ 2^{v0+v1} / 2, actually even simpler: from hD_le for v1 AND v0:
      have hD_le0 : (2 ^ (v0 + v1) : ℤ) - (a : ℤ) ^ 2 ≤ (a : ℤ) + 2 ^ v0 := by
        have hx0Z : (1 : ℤ) ≤ (C.x ⟨0, C.hk⟩ : ℤ) := by exact_mod_cast hx0
        nlinarith
      -- Since 2^v0 * 2^v1 = 2^(v0+v1) and v0,v1 ≥ 1 => 2^v0 + 2^v1 <= 2^(v0+v1)/2 + 2
      -- Even directly: (a * x + 1) ≤ (a + 1) * x on both steps!
      have hs0 := C.hstep ⟨0, C.hk⟩
      have hs1 := C.hstep ⟨1, by omega⟩
      have hn0 : nextIdx C.hk ⟨0, C.hk⟩ = ⟨1, by omega⟩ := by ext; simp [nextIdx]
      have hn1 : nextIdx C.hk ⟨1, by omega⟩ = ⟨0, C.hk⟩ := by ext; simp [nextIdx]
      rw [hn0] at hs0; rw [hn1] at hs1
      have hx0Z : (1 : ℤ) ≤ (C.x ⟨0, C.hk⟩ : ℤ) := by exact_mod_cast hx0
      have hs0' : (a : ℤ) * (C.x ⟨0, C.hk⟩ : ℤ) + 1 = (2 ^ v0 : ℤ) * (C.x ⟨1, by omega⟩ : ℤ) := hs0
      have hs1' : (a : ℤ) * (C.x ⟨1, by omega⟩ : ℤ) + 1 = (2 ^ v1 : ℤ) * (C.x ⟨0, C.hk⟩ : ℤ) := hs1
      have h20 : 2 ^ v0 * C.x ⟨1, by omega⟩ ≤ (a + 1) * C.x ⟨0, C.hk⟩ := by
        have hZ : (2 ^ v0 : ℤ) * (C.x ⟨1, by omega⟩ : ℤ) ≤ ((a + 1 : ℕ) : ℤ) * (C.x ⟨0, C.hk⟩ : ℤ) := by
          calc (2 ^ v0 : ℤ) * (C.x ⟨1, by omega⟩ : ℤ)
              = (a : ℤ) * (C.x ⟨0, C.hk⟩ : ℤ) + 1 := hs0'.symm
            _ ≤ (a : ℤ) * (C.x ⟨0, C.hk⟩ : ℤ) + (C.x ⟨0, C.hk⟩ : ℤ) := by linarith only [hx0Z]
            _ = ((a + 1 : ℕ) : ℤ) * (C.x ⟨0, C.hk⟩ : ℤ) := by push_cast; ring
        exact_mod_cast hZ
      have h21 : 2 ^ v1 * C.x ⟨0, C.hk⟩ ≤ (a + 1) * C.x ⟨1, by omega⟩ := by
        have hZ : (2 ^ v1 : ℤ) * (C.x ⟨0, C.hk⟩ : ℤ) ≤ ((a + 1 : ℕ) : ℤ) * (C.x ⟨1, by omega⟩ : ℤ) := by
          calc (2 ^ v1 : ℤ) * (C.x ⟨0, C.hk⟩ : ℤ)
              = (a : ℤ) * (C.x ⟨1, by omega⟩ : ℤ) + 1 := hs1'.symm
            _ ≤ (a : ℤ) * (C.x ⟨1, by omega⟩ : ℤ) + (C.x ⟨1, by omega⟩ : ℤ) := by linarith only [hx1Z]
            _ = ((a + 1 : ℕ) : ℤ) * (C.x ⟨1, by omega⟩ : ℤ) := by push_cast; ring
        exact_mod_cast hZ
      have hprod : 2 ^ (v0 + v1) * (C.x ⟨0, C.hk⟩ * C.x ⟨1, by omega⟩) ≤
          (a + 1) ^ 2 * (C.x ⟨0, C.hk⟩ * C.x ⟨1, by omega⟩) := by
        calc 2 ^ (v0 + v1) * (C.x ⟨0, C.hk⟩ * C.x ⟨1, by omega⟩)
            = (2 ^ v0 * C.x ⟨1, by omega⟩) * (2 ^ v1 * C.x ⟨0, C.hk⟩) := by rw [pow_add]; ring
          _ ≤ ((a + 1) * C.x ⟨0, C.hk⟩) * ((a + 1) * C.x ⟨1, by omega⟩) := Nat.mul_le_mul h20 h21
          _ = (a + 1) ^ 2 * (C.x ⟨0, C.hk⟩ * C.x ⟨1, by omega⟩) := by ring
      exact Nat.le_of_mul_le_mul_right hprod (by positivity)
    have hpow_le : 2 ^ v1 * (2 ^ v0 - 1) ≤ a ^ 2 + a := by
      have hsubZ : (2 ^ v1 : ℤ) * ((2 ^ v0 : ℤ) - 1) ≤ (a : ℤ) ^ 2 + (a : ℤ) := by
        have hpow : (2 ^ (v0 + v1) : ℤ) = (2 ^ v1 : ℤ) * 2 ^ v0 := by rw [pow_add]; ring
        linarith
      have h1 : 1 ≤ 2 ^ v0 := Nat.one_le_pow _ _ (by omega)
      zify [h1]
      exact hsubZ
    exact ⟨hlt, hle_a1, hpow_le⟩
  · simp only [show ((-1 : ℤ) = 1) = False by decide, ↓reduceIte]
    have hD_neg : (2 ^ (v0 + v1) : ℤ) - (a : ℤ) ^ 2 < 0 := by
      have hr : (0 : ℤ) < (a : ℤ) + 2 ^ v0 := by positivity
      have hx : (0 : ℤ) < (C.x ⟨0, C.hk⟩ : ℤ) := by exact_mod_cast hx0
      nlinarith
    have hlt : 2 ^ (v0 + v1) < a ^ 2 := by
      exact_mod_cast (by push_cast; linarith : (2 ^ (v0 + v1) : ℤ) < ((a ^ 2 : ℕ) : ℤ))
    have hge : (a - 1) ^ 2 ≤ 2 ^ (v0 + v1) := by
      have hs0 := C.hstep ⟨0, C.hk⟩
      have hs1 := C.hstep ⟨1, by omega⟩
      have hn0 : nextIdx C.hk ⟨0, C.hk⟩ = ⟨1, by omega⟩ := by ext; simp [nextIdx]
      have hn1 : nextIdx C.hk ⟨1, by omega⟩ = ⟨0, C.hk⟩ := by ext; simp [nextIdx]
      rw [hn0] at hs0; rw [hn1] at hs1
      have ha1 : 1 ≤ a := by omega
      have h20 : (a - 1) * C.x ⟨0, C.hk⟩ ≤ 2 ^ v0 * C.x ⟨1, by omega⟩ := by
        have : ((a - 1 : ℕ) : ℤ) * (C.x ⟨0, C.hk⟩ : ℤ) ≤ (2 ^ v0 : ℤ) * (C.x ⟨1, by omega⟩ : ℤ) := by
          zify [ha1]; nlinarith
        exact_mod_cast this
      have h21 : (a - 1) * C.x ⟨1, by omega⟩ ≤ 2 ^ v1 * C.x ⟨0, C.hk⟩ := by
        have : ((a - 1 : ℕ) : ℤ) * (C.x ⟨1, by omega⟩ : ℤ) ≤ (2 ^ v1 : ℤ) * (C.x ⟨0, C.hk⟩ : ℤ) := by
          zify [ha1]; nlinarith
        exact_mod_cast this
      have hprod : (a - 1) ^ 2 * (C.x ⟨0, C.hk⟩ * C.x ⟨1, by omega⟩) ≤
          2 ^ (v0 + v1) * (C.x ⟨0, C.hk⟩ * C.x ⟨1, by omega⟩) := by
        calc (a - 1) ^ 2 * (C.x ⟨0, C.hk⟩ * C.x ⟨1, by omega⟩)
            = ((a - 1) * C.x ⟨0, C.hk⟩) * ((a - 1) * C.x ⟨1, by omega⟩) := by ring
          _ ≤ (2 ^ v0 * C.x ⟨1, by omega⟩) * (2 ^ v1 * C.x ⟨0, C.hk⟩) := Nat.mul_le_mul h20 h21
          _ = 2 ^ (v0 + v1) * (C.x ⟨0, C.hk⟩ * C.x ⟨1, by omega⟩) := by rw [pow_add]; ring
      exact Nat.le_of_mul_le_mul_right hprod (by positivity)
    exact ⟨hge, hlt⟩

/-- Binary-bisection bounded universal checker (recursion depth `d`, checking `2^d` indices). -/
def allHalves (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, lo => f lo
  | d + 1, lo => allHalves f d lo && allHalves f d (lo + 2 ^ d)

private lemma allHalves_eq_true (f : ℕ → Bool) (d lo : ℕ) :
    allHalves f d lo = true ↔ ∀ i : ℕ, i < 2 ^ d → f (lo + i) = true := by
  induction d generalizing lo with
  | zero =>
    simp only [allHalves, pow_zero]
    constructor
    · intro h i hi; rw [show i = 0 by omega, Nat.add_zero]; exact h
    · intro h; simpa using h 0 (by omega)
  | succ d ih =>
    simp only [allHalves, Bool.and_eq_true, ih, pow_succ']
    constructor
    · rintro ⟨hL, hR⟩ i hi
      by_cases hlt : i < 2 ^ d
      · exact hL i hlt
      · have := hR (i - 2 ^ d) (by omega)
        rwa [show lo + 2 ^ d + (i - 2 ^ d) = lo + i by omega] at this
    · intro h
      refine ⟨fun i hi => h i (by omega), fun i hi => ?_⟩
      simpa [Nat.add_assoc] using h (2 ^ d + i) (by omega)

/-- Bounded range checker over `[lo, lo + cnt)` by structural recursion on `cnt`. -/
def allRange (f : ℕ → Bool) (lo cnt : ℕ) : Bool :=
  match cnt with
  | 0 => true
  | c + 1 => f lo && allRange f (lo + 1) c

private lemma allRange_eq_true (f : ℕ → Bool) (lo cnt : ℕ) :
    allRange f lo cnt = true ↔ ∀ x : ℕ, lo ≤ x → x < lo + cnt → f x = true := by
  induction cnt generalizing lo with
  | zero => simp [allRange]; omega
  | succ c ih =>
    simp only [allRange, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h0, hr⟩ x hx1 hx2
      by_cases heq : x = lo
      · subst heq; exact h0
      · exact hr x (by omega) (by omega)
    · intro h
      exact ⟨h lo (le_refl _) (by omega), fun x hx1 hx2 => h x (by omega) (by omega)⟩

/-- Exact elementary `k = 2` verifier for odd modulus `a ∈ [3..501]` and sign `isPlus`. -/
def checkTwoAt (a : ℕ) (isPlus : Bool) : Bool :=
  allRange (fun K =>
    let powK := 2 ^ K
    let cond := if isPlus then (a * a < powK && powK ≤ (a + 1) * (a + 1))
                else ((a - 1) * (a - 1) ≤ powK && powK < a * a)
    if !cond then true
    else
      let D := if isPlus then powK - a * a else a * a - powK
      allRange (fun v0 =>
        let W := a + 2 ^ v0
        if W % D != 0 then true
        else
          let x0 := W / D
          if x0 % 2 == 0 then true
          else
            (x0 == 1 && (if isPlus then a + 1 else a - 1) == 2 ^ v0) ||
            (!isPlus && a == 3 && (x0 == 5 || x0 == 7)) ||
            (isPlus && a == 5 && (x0 == 1 || x0 == 3)) ||
            (isPlus && a == 181 && (x0 == 27 || x0 == 611 || x0 == 35 || x0 == 99))) 1 (K - 1)) 2 19

def checkTwo3To501 : Bool :=
  allHalves (fun k =>
    if 250 ≤ k then true
    else let a := 2 * k + 3; checkTwoAt a true && checkTwoAt a false) 8 0

private lemma cert_two_3_to_501 : checkTwo3To501 = true := rfl

private lemma checkTwoAt_sound {a : ℕ} {b : ℤ} (ha3 : 3 ≤ a) (ha501 : a ≤ 501)
    (hb : b = 1 ∨ b = -1) (C : SyrOddCycle a b 2)
    (hchk : checkTwoAt a (b == 1) = true) :
    (∀ i : Fin 2, C.x i = 1) ∨
    (a = 3 ∧ b = -1 ∧ ((C.x ⟨0, C.hk⟩ = 5 ∧ C.x ⟨1, by omega⟩ = 7) ∨
                       (C.x ⟨0, C.hk⟩ = 7 ∧ C.x ⟨1, by omega⟩ = 5))) ∨
    (a = 5 ∧ b = 1 ∧ ((C.x ⟨0, C.hk⟩ = 1 ∧ C.x ⟨1, by omega⟩ = 3) ∨
                      (C.x ⟨0, C.hk⟩ = 3 ∧ C.x ⟨1, by omega⟩ = 1))) ∨
    (a = 181 ∧ b = 1 ∧ ((C.x ⟨0, C.hk⟩ = 27 ∧ C.x ⟨1, by omega⟩ = 611) ∨
                        (C.x ⟨0, C.hk⟩ = 611 ∧ C.x ⟨1, by omega⟩ = 27) ∨
                        (C.x ⟨0, C.hk⟩ = 35 ∧ C.x ⟨1, by omega⟩ = 99) ∨
                        (C.x ⟨0, C.hk⟩ = 99 ∧ C.x ⟨1, by omega⟩ = 35))) := by
  set v0 := C.v ⟨0, C.hk⟩
  set v1 := C.v ⟨1, by omega⟩
  set x0 := C.x ⟨0, C.hk⟩
  set x1 := C.x ⟨1, by omega⟩
  have hv0_pos : 1 ≤ v0 := C.hv_pos _
  have hv1_pos : 1 ≤ v1 := C.hv_pos _
  have hK_ge2 : 2 ≤ v0 + v1 := by omega
  have hK_le20 : v0 + v1 < 2 + 19 := by
    have hbr := syrTwoCycle_bracket_bounds ha3 hb C
    have hpow20 : (502 : ℕ) ^ 2 < 2 ^ 20 := by decide
    rcases hb with rfl | rfl
    · simp only [↓reduceIte] at hbr
      have h1 : 2 ^ (v0 + v1) ≤ (a + 1) ^ 2 := hbr.2.1
      have h2 : (a + 1) ^ 2 ≤ 502 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have hlt : 2 ^ (v0 + v1) < 2 ^ 20 := by omega
      have hlt' : v0 + v1 < 20 := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hlt
      omega
    · simp only [show ((-1 : ℤ) = 1) = False by decide, ↓reduceIte] at hbr
      have h1 : 2 ^ (v0 + v1) < a ^ 2 := hbr.2
      have h2 : a ^ 2 ≤ 502 ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have hlt : 2 ^ (v0 + v1) < 2 ^ 20 := by omega
      have hlt' : v0 + v1 < 20 := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hlt
      omega
  have hv0_lt : v0 < 1 + (v0 + v1 - 1) := by omega
  obtain ⟨hd0, _⟩ := syrTwoCycle_diophantine C
  have hbr := syrTwoCycle_bracket_bounds ha3 hb C
  have hodd0 : x0 % 2 = 1 := C.hx_odd _
  dsimp only [checkTwoAt] at hchk
  have lK := (allRange_eq_true _ 2 19).mp hchk (v0 + v1) hK_ge2 hK_le20
  have hcond_eval : (if (b == 1) then (a * a < 2 ^ (v0 + v1) && 2 ^ (v0 + v1) ≤ (a + 1) * (a + 1))
      else ((a - 1) * (a - 1) ≤ 2 ^ (v0 + v1) && 2 ^ (v0 + v1) < a * a)) = true := by
    rcases hb with rfl | rfl
    · simp only [beq_self_eq_true, ↓reduceIte] at hbr ⊢
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨by nlinarith [hbr.1], by nlinarith [hbr.2.1]⟩
    · simp only [show ((-1 : ℤ) = 1) = False by decide, ↓reduceIte] at hbr
      simp only [show ((-1 : ℤ) == 1) = false by rfl, Bool.false_eq_true, ↓reduceIte,
        Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨by nlinarith [hbr.1], by nlinarith [hbr.2]⟩
  simp only [hcond_eval, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at lK
  have lV := (allRange_eq_true _ 1 (v0 + v1 - 1)).mp lK v0 hv0_pos hv0_lt
  set D := if (b == 1) then 2 ^ (v0 + v1) - a * a else a * a - 2 ^ (v0 + v1)
  have hx0_eq : D * x0 = a + 2 ^ v0 ∧ D ≠ 0 := by
    rcases hb with rfl | rfl
    · have h1 : a * a < 2 ^ (v0 + v1) := by
        simp only [↓reduceIte] at hbr; nlinarith [hbr.1]
      rw [one_mul] at hd0
      have hZ : ((D * x0 : ℕ) : ℤ) = ((a + 2 ^ v0 : ℕ) : ℤ) := by
        dsimp only [D]; simp only [beq_self_eq_true, ↓reduceIte]
        zify [Nat.le_of_lt h1]; rw [← sq]; exact hd0
      have hDne : D ≠ 0 := by
        dsimp only [D]; simp only [beq_self_eq_true, ↓reduceIte]; omega
      exact ⟨Int.ofNat.inj hZ, hDne⟩
    · simp only [show ((-1 : ℤ) = 1) = False by decide, ↓reduceIte] at hbr
      have h1 : 2 ^ (v0 + v1) < a * a := by nlinarith [hbr.2]
      have hZ : ((D * x0 : ℕ) : ℤ) = ((a + 2 ^ v0 : ℕ) : ℤ) := by
        dsimp only [D]; simp only [show ((-1 : ℤ) == 1) = false by rfl, Bool.false_eq_true, ↓reduceIte]
        zify [Nat.le_of_lt h1]; rw [← sq]; linarith
      have hDne : D ≠ 0 := by
        dsimp only [D]; simp only [show ((-1 : ℤ) == 1) = false by rfl, Bool.false_eq_true, ↓reduceIte]; omega
      exact ⟨Int.ofNat.inj hZ, hDne⟩
  have hmod0 : (a + 2 ^ v0) % D = 0 := by
    rw [← hx0_eq.1, Nat.mul_mod_right]
  have hdiv0 : (a + 2 ^ v0) / D = x0 := by
    rw [← hx0_eq.1, Nat.mul_div_cancel_left x0 (Nat.pos_of_ne_zero hx0_eq.2)]
  simp only [hmod0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hdiv0,
    show (x0 % 2 == 0) = false by simp [hodd0]] at lV
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at lV
  -- Split the 4 allowed outcomes
  have hstep0 := C.hstep ⟨0, C.hk⟩
  have hn0 : nextIdx C.hk ⟨0, C.hk⟩ = ⟨1, by omega⟩ := by ext; simp [nextIdx]
  rw [hn0] at hstep0
  change (a : ℤ) * (x0 : ℤ) + b = (2 ^ v0 : ℤ) * (x1 : ℤ) at hstep0
  rcases lV with ((⟨hx0_1, hpow⟩ | ⟨⟨hbneg, ha3'⟩, hx57⟩) | ⟨⟨hbpos, ha5'⟩, hx13⟩) | ⟨⟨hbpos, ha181⟩, hx27⟩
  · refine Or.inl (syrOddCycle_all_one_of_one_and_pow2 C ⟨0, C.hk⟩ hx0_1 ?_)
    rcases hb with rfl | rfl
    · exact_mod_cast (by simpa using hpow : a + 1 = 2 ^ v0)
    · have h' : a - 1 = 2 ^ v0 := by simpa using hpow
      have ha1 : 1 ≤ a := by omega
      zify [ha1] at h'
      exact h'
  · have hb_eq : b = -1 := by
      rcases hb with rfl | rfl
      · simp at hbneg
      · rfl
    subst hb_eq ha3'
    refine Or.inr (Or.inl ⟨rfl, rfl, ?_⟩)
    rcases hx57 with hx | hx
    · rw [hx] at hstep0
      have hun := syrStep_unique hstep0 (v₂ := 1) (y₂ := 7) (by norm_num)
        (C.hx_pos _) (C.hx_odd _) (by decide) (by decide)
      exact Or.inl ⟨hx, hun.2⟩
    · rw [hx] at hstep0
      have hun := syrStep_unique hstep0 (v₂ := 2) (y₂ := 5) (by norm_num)
        (C.hx_pos _) (C.hx_odd _) (by decide) (by decide)
      exact Or.inr ⟨hx, hun.2⟩
  · have hb_eq : b = 1 := by
      rcases hb with rfl | rfl
      · rfl
      · simp at hbpos
    subst hb_eq ha5'
    refine Or.inr (Or.inr (Or.inl ⟨rfl, rfl, ?_⟩))
    rcases hx13 with hx | hx
    · rw [hx] at hstep0
      have hun := syrStep_unique hstep0 (v₂ := 1) (y₂ := 3) (by norm_num)
        (C.hx_pos _) (C.hx_odd _) (by decide) (by decide)
      exact Or.inl ⟨hx, hun.2⟩
    · rw [hx] at hstep0
      have hun := syrStep_unique hstep0 (v₂ := 4) (y₂ := 1) (by norm_num)
        (C.hx_pos _) (C.hx_odd _) (by decide) (by decide)
      exact Or.inr ⟨hx, hun.2⟩
  · have hb_eq : b = 1 := by
      rcases hb with rfl | rfl
      · rfl
      · simp at hbpos
    subst hb_eq ha181
    refine Or.inr (Or.inr (Or.inr ⟨rfl, rfl, ?_⟩))
    rcases hx27 with ((hx | hx) | hx) | hx
    · rw [hx] at hstep0
      have hun := syrStep_unique hstep0 (v₂ := 3) (y₂ := 611) (by norm_num)
        (C.hx_pos _) (C.hx_odd _) (by decide) (by decide)
      exact Or.inl ⟨hx, hun.2⟩
    · rw [hx] at hstep0
      have hun := syrStep_unique hstep0 (v₂ := 12) (y₂ := 27) (by norm_num)
        (C.hx_pos _) (C.hx_odd _) (by decide) (by decide)
      exact Or.inr (Or.inl ⟨hx, hun.2⟩)
    · rw [hx] at hstep0
      have hun := syrStep_unique hstep0 (v₂ := 6) (y₂ := 99) (by norm_num)
        (C.hx_pos _) (C.hx_odd _) (by decide) (by decide)
      exact Or.inr (Or.inr (Or.inl ⟨hx, hun.2⟩))
    · rw [hx] at hstep0
      have hun := syrStep_unique hstep0 (v₂ := 9) (y₂ := 35) (by norm_num)
        (C.hx_pos _) (C.hx_odd _) (by decide) (by decide)
      exact Or.inr (Or.inr (Or.inr ⟨hx, hun.2⟩))

/-- **Explicit `4` Primitive `2`-Cycles (`SyrOddCycle` & `AxbMCycle` Witnesses)**:
1. `3x - 1`: `{5, 7}` (`v = (1, 2)`);
2. `5x + 1`: `{1, 3}` (`v = (1, 4)`);
3. `181x + 1`: `{27, 611}` (`v = (3, 12)`, Ramanujan–Nagell `181 * 27 + 1 = 2^3 * 611`);
4. `181x + 1`: `{35, 99}` (`v = (6, 9)`). -/
def syrCycle_3m1_5_7 : SyrOddCycle 3 (-1) 2 where
  hk := by omega
  x := ![5, 7]
  v := ![1, 2]
  hx_pos i := by fin_cases i <;> decide
  hx_odd i := by fin_cases i <;> decide
  hv_pos i := by fin_cases i <;> decide
  hstep i := by fin_cases i <;> decide

def axbCycle_3m1_5 : AxbMCycle 3 (-1) 1 where
  hm := by omega
  t := ![5]
  k := ![2]
  l := ![1]
  ht_pos i := by fin_cases i; decide
  ht_odd i := by fin_cases i; decide
  hk_pos i := by fin_cases i; decide
  hl_pos i := by fin_cases i; decide
  hodd i j hj := by fin_cases i; simp at hj; interval_cases j <;> decide
  heven i j hj1 hj2 := by fin_cases i; simp at hj1 hj2; interval_cases j; decide
  hclose i := by fin_cases i; decide

def syrCycle_5p1_1_3 : SyrOddCycle 5 1 2 where
  hk := by omega
  x := ![1, 3]
  v := ![1, 4]
  hx_pos i := by fin_cases i <;> decide
  hx_odd i := by fin_cases i <;> decide
  hv_pos i := by fin_cases i <;> decide
  hstep i := by fin_cases i <;> decide

def axbCycle_5p1_1 : AxbMCycle 5 1 1 where
  hm := by omega
  t := ![1]
  k := ![2]
  l := ![3]
  ht_pos i := by fin_cases i; decide
  ht_odd i := by fin_cases i; decide
  hk_pos i := by fin_cases i; decide
  hl_pos i := by fin_cases i; decide
  hodd i j hj := by fin_cases i; simp at hj; interval_cases j <;> decide
  heven i j hj1 hj2 := by fin_cases i; simp at hj1 hj2; interval_cases j <;> decide
  hclose i := by fin_cases i; decide

def syrCycle_181p1_27_611 : SyrOddCycle 181 1 2 where
  hk := by omega
  x := ![27, 611]
  v := ![3, 12]
  hx_pos i := by fin_cases i <;> decide
  hx_odd i := by fin_cases i <;> decide
  hv_pos i := by fin_cases i <;> decide
  hstep i := by fin_cases i <;> decide

def axbCycle_181p1_27_611 : AxbMCycle 181 1 2 where
  hm := by omega
  t := ![27, 611]
  k := ![1, 1]
  l := ![2, 11]
  ht_pos i := by fin_cases i <;> decide
  ht_odd i := by fin_cases i <;> decide
  hk_pos i := by fin_cases i <;> decide
  hl_pos i := by fin_cases i <;> decide
  hodd i j hj := by
    fin_cases i <;> dsimp only at hj ⊢
    · have : j = 0 := by change j < 1 at hj; omega
      subst this; decide
    · have : j = 0 := by change j < 1 at hj; omega
      subst this; decide
  heven i j hj1 hj2 := by
    fin_cases i <;> dsimp only at hj1 hj2 ⊢
    · have hjv : j = 1 ∨ j = 2 := by change 1 ≤ j at hj1; change j < 3 at hj2; omega
      rcases hjv with rfl | rfl <;> decide
    · have hjv : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨
          j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 := by
        change 1 ≤ j at hj1; change j < 12 at hj2; omega
      rcases hjv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  hclose i := by fin_cases i <;> decide

def syrCycle_181p1_35_99 : SyrOddCycle 181 1 2 where
  hk := by omega
  x := ![35, 99]
  v := ![6, 9]
  hx_pos i := by fin_cases i <;> decide
  hx_odd i := by fin_cases i <;> decide
  hv_pos i := by fin_cases i <;> decide
  hstep i := by fin_cases i <;> decide

def axbCycle_181p1_35_99 : AxbMCycle 181 1 2 where
  hm := by omega
  t := ![35, 99]
  k := ![1, 1]
  l := ![5, 8]
  ht_pos i := by fin_cases i <;> decide
  ht_odd i := by fin_cases i <;> decide
  hk_pos i := by fin_cases i <;> decide
  hl_pos i := by fin_cases i <;> decide
  hodd i j hj := by
    fin_cases i <;> dsimp only at hj ⊢
    · have : j = 0 := by change j < 1 at hj; omega
      subst this; decide
    · have : j = 0 := by change j < 1 at hj; omega
      subst this; decide
  heven i j hj1 hj2 := by
    fin_cases i <;> dsimp only at hj1 hj2 ⊢
    · have hjv : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by
        change 1 ≤ j at hj1; change j < 6 at hj2; omega
      rcases hjv with rfl | rfl | rfl | rfl | rfl <;> decide
    · have hjv : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 := by
        change 1 ≤ j at hj1; change j < 9 at hj2; omega
      rcases hjv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  hclose i := by fin_cases i <;> decide

/-- **Elementary Unbounded `k = 2` Cycle Classification (`3 ≤ a ≤ 501`, All `500` Sign-Cases)**:
With ZERO transcendence and ZERO upper bound on `x ∈ ℕ`, across ALL `250` odd moduli `3 ≤ a ≤ 501`
and BOTH `b = ±1`, EVERY `2`-odd-step cycle (whether viewed as `SyrOddCycle a b 2` or
`C : AxbMCycle a b m` with `C.K = 2`) is EITHER `{1}` (for `a + b = 2^v`) OR one of the exact
`4` primitive `2`-cycles: `3x - 1: {5, 7}`, `5x + 1: {1, 3}`, `181x + 1: {27, 611}`, `{35, 99}`! -/
theorem unbounded_k2_3_to_501_classification :
    (∀ {a : ℕ} {b : ℤ}, 3 ≤ a → a ≤ 501 → a % 2 = 1 → (b = 1 ∨ b = -1) →
      ∀ C : SyrOddCycle a b 2,
        (∀ i : Fin 2, C.x i = 1) ∨
        (a = 3 ∧ b = -1 ∧ ((C.x ⟨0, C.hk⟩ = 5 ∧ C.x ⟨1, by omega⟩ = 7) ∨
                           (C.x ⟨0, C.hk⟩ = 7 ∧ C.x ⟨1, by omega⟩ = 5))) ∨
        (a = 5 ∧ b = 1 ∧ ((C.x ⟨0, C.hk⟩ = 1 ∧ C.x ⟨1, by omega⟩ = 3) ∨
                          (C.x ⟨0, C.hk⟩ = 3 ∧ C.x ⟨1, by omega⟩ = 1))) ∨
        (a = 181 ∧ b = 1 ∧ ((C.x ⟨0, C.hk⟩ = 27 ∧ C.x ⟨1, by omega⟩ = 611) ∨
                            (C.x ⟨0, C.hk⟩ = 611 ∧ C.x ⟨1, by omega⟩ = 27) ∨
                            (C.x ⟨0, C.hk⟩ = 35 ∧ C.x ⟨1, by omega⟩ = 99) ∨
                            (C.x ⟨0, C.hk⟩ = 99 ∧ C.x ⟨1, by omega⟩ = 35)))) ∧
    (∀ {a m : ℕ} {b : ℤ}, 3 ≤ a → a ≤ 501 → a % 2 = 1 → (b = 1 ∨ b = -1) →
      ∀ C : AxbMCycle a b m, C.K = 2 →
        (∀ i : Fin m, C.t i = 1) ∨
        (a = 3 ∧ b = -1 ∧ ∀ i : Fin m, C.t i = 5 ∨ C.t i = 7) ∨
        (a = 5 ∧ b = 1 ∧ ∀ i : Fin m, C.t i = 1 ∨ C.t i = 3) ∨
        (a = 181 ∧ b = 1 ∧ ∀ i : Fin m, C.t i ∈ ([27, 611, 35, 99] : List ℕ))) ∧
    (axbCycle_3m1_5.K = 2 ∧ axbCycle_5p1_1.K = 2 ∧
     axbCycle_181p1_27_611.IsPrimitive ∧ axbCycle_181p1_27_611.K = 2 ∧
     axbCycle_181p1_35_99.IsPrimitive ∧ axbCycle_181p1_35_99.K = 2) := by
  have hSyr : ∀ {a : ℕ} {b : ℤ}, 3 ≤ a → a ≤ 501 → a % 2 = 1 → (b = 1 ∨ b = -1) →
      ∀ C : SyrOddCycle a b 2,
        (∀ i : Fin 2, C.x i = 1) ∨
        (a = 3 ∧ b = -1 ∧ ((C.x ⟨0, C.hk⟩ = 5 ∧ C.x ⟨1, by omega⟩ = 7) ∨
                           (C.x ⟨0, C.hk⟩ = 7 ∧ C.x ⟨1, by omega⟩ = 5))) ∨
        (a = 5 ∧ b = 1 ∧ ((C.x ⟨0, C.hk⟩ = 1 ∧ C.x ⟨1, by omega⟩ = 3) ∨
                          (C.x ⟨0, C.hk⟩ = 3 ∧ C.x ⟨1, by omega⟩ = 1))) ∨
        (a = 181 ∧ b = 1 ∧ ((C.x ⟨0, C.hk⟩ = 27 ∧ C.x ⟨1, by omega⟩ = 611) ∨
                            (C.x ⟨0, C.hk⟩ = 611 ∧ C.x ⟨1, by omega⟩ = 27) ∨
                            (C.x ⟨0, C.hk⟩ = 35 ∧ C.x ⟨1, by omega⟩ = 99) ∨
                            (C.x ⟨0, C.hk⟩ = 99 ∧ C.x ⟨1, by omega⟩ = 35))) := by
    intro a b ha3 ha501 ha_odd hb C
    have hk_lt : (a - 3) / 2 < 256 := by omega
    have hcert := (allHalves_eq_true _ 8 0).mp cert_two_3_to_501 ((a - 3) / 2) hk_lt
    simp only [Nat.zero_add, show ¬ 250 ≤ (a - 3) / 2 by omega, ↓reduceIte,
      show 2 * ((a - 3) / 2) + 3 = a by omega, Bool.and_eq_true] at hcert
    have hchk : checkTwoAt a (b == 1) = true := by
      rcases hb with rfl | rfl
      · exact hcert.1
      · exact hcert.2
    exact checkTwoAt_sound ha3 ha501 hb C hchk
  refine ⟨hSyr, ?_, ?_⟩
  · intro a m b ha3 ha501 ha_odd hb C hCK2
    obtain ⟨S0, hvis⟩ := syrOddCycleOfAxb_eq_cast C ha3 ha_odd hb ⟨0, C.hm⟩ hCK2
    rcases hSyr ha3 ha501 ha_odd hb S0 with h1 | h3 | h5 | h181
    · exact Or.inl fun i => by obtain ⟨r, hr⟩ := hvis i; rw [← hr]; exact h1 r
    · refine Or.inr (Or.inl ⟨h3.1, h3.2.1, fun i => ?_⟩)
      obtain ⟨r, hr⟩ := hvis i
      have hr57 : S0.x r = 5 ∨ S0.x r = 7 := by
        fin_cases r <;> dsimp only <;> rcases h3.2.2 with ⟨ha, hb'⟩ | ⟨ha, hb'⟩
        · exact Or.inl ha
        · exact Or.inr ha
        · exact Or.inr hb'
        · exact Or.inl hb'
      rw [← hr]; exact hr57
    · refine Or.inr (Or.inr (Or.inl ⟨h5.1, h5.2.1, fun i => ?_⟩))
      obtain ⟨r, hr⟩ := hvis i
      have hr13 : S0.x r = 1 ∨ S0.x r = 3 := by
        fin_cases r <;> dsimp only <;> rcases h5.2.2 with ⟨ha, hb'⟩ | ⟨ha, hb'⟩
        · exact Or.inl ha
        · exact Or.inr ha
        · exact Or.inr hb'
        · exact Or.inl hb'
      rw [← hr]; exact hr13
    · refine Or.inr (Or.inr (Or.inr ⟨h181.1, h181.2.1, fun i => ?_⟩))
      obtain ⟨r, hr⟩ := hvis i
      have hrm : S0.x r ∈ ([27, 611, 35, 99] : List ℕ) := by
        fin_cases r <;> dsimp only <;>
          rcases h181.2.2 with ⟨ha, hb'⟩ | ⟨ha, hb'⟩ | ⟨ha, hb'⟩ | ⟨ha, hb'⟩ <;>
          first | (rw [ha]; decide) | (rw [hb']; decide)
      rw [← hr]; exact hrm
  · refine ⟨rfl, rfl, fun i j hij => ?_, rfl, fun i j hij => ?_, rfl⟩
    · fin_cases i <;> fin_cases j <;> simp_all [axbCycle_181p1_27_611]
    · fin_cases i <;> fin_cases j <;> simp_all [axbCycle_181p1_35_99]

/-! ### Part 3 (`[DN1]`): General `k`-Step Bracket, Steiner Identity & `[3..101]` / `3x ± 1` (`k = 3..7`) -/

/-- General Steiner linear-combination accumulator matching `checkSyrComps`:
`syrW a Scur W [v_j, ..., v_{k-1}]` adds `a`-powers times `2^{prefix}`. -/
def syrW (a : ℕ) : ℕ → ℕ → List ℕ → ℕ
  | _, W, [] => W
  | Scur, W, v :: vs => syrW a (Scur + v) (a * W + 2 ^ Scur) vs

private lemma syrW_step_spec {a : ℕ} {b : ℤ} {k : ℕ} (C : SyrOddCycle a b k)
    (r : ℕ) (hr : r ≤ k) :
    let vs := (List.ofFn C.v).take r
    let Scur := vs.sum
    let W := syrW a 0 0 vs
    (2 ^ Scur : ℤ) * (C.x ⟨r % k, Nat.mod_lt r C.hk⟩ : ℤ) =
      (a ^ r : ℤ) * (C.x ⟨0, C.hk⟩ : ℤ) + b * (W : ℤ) := by
  induction r with
  | zero =>
    simp [syrW, Nat.zero_mod]
  | succ r ih =>
    have hlt : r < k := by omega
    have ih' := ih (by omega)
    dsimp only at ih' ⊢
    have htake : (List.ofFn C.v).take (r + 1) = (List.ofFn C.v).take r ++ [C.v ⟨r, hlt⟩] := by
      rw [List.take_add_one, List.getElem?_ofFn]
      simp [hlt]
    have hsyr_app : ∀ (vs : List ℕ) (v : ℕ) (s0 w0 : ℕ),
        syrW a s0 w0 (vs ++ [v]) = a * syrW a s0 w0 vs + 2 ^ (s0 + vs.sum) := by
      intro vs
      induction vs with
      | nil => intro v s0 w0; simp [syrW]
      | cons u us ihu =>
        intro v s0 w0
        simp only [List.cons_append, syrW, List.sum_cons, ihu v (s0 + u) (a * w0 + 2 ^ s0)]
        congr 2; omega
    have hW_eq : syrW a 0 0 ((List.ofFn C.v).take (r + 1)) =
        a * syrW a 0 0 ((List.ofFn C.v).take r) + 2 ^ ((List.ofFn C.v).take r).sum := by
      rw [htake, hsyr_app, Nat.zero_add]
    have hS_eq : ((List.ofFn C.v).take (r + 1)).sum = ((List.ofFn C.v).take r).sum + C.v ⟨r, hlt⟩ := by
      rw [htake, List.sum_append, List.sum_singleton]
    have hst := C.hstep ⟨r, hlt⟩
    have hnx : nextIdx C.hk ⟨r, hlt⟩ = ⟨(r + 1) % k, Nat.mod_lt _ C.hk⟩ := by
      ext; simp only [nextIdx]
    rw [hnx] at hst
    have hmod_r : r % k = r := Nat.mod_eq_of_lt hlt
    rw [hS_eq, hW_eq, pow_add, pow_succ']
    calc (2 ^ ((List.ofFn C.v).take r).sum * 2 ^ C.v ⟨r, hlt⟩ : ℤ) *
            (C.x ⟨(r + 1) % k, Nat.mod_lt (r + 1) C.hk⟩ : ℤ)
        = (2 ^ ((List.ofFn C.v).take r).sum : ℤ) *
            ((2 ^ C.v ⟨r, hlt⟩ : ℤ) * (C.x ⟨(r + 1) % k, Nat.mod_lt (r + 1) C.hk⟩ : ℤ)) := by ring
      _ = (2 ^ ((List.ofFn C.v).take r).sum : ℤ) * ((a : ℤ) * (C.x ⟨r, hlt⟩ : ℤ) + b) := by rw [← hst]
      _ = (a : ℤ) * ((2 ^ ((List.ofFn C.v).take r).sum : ℤ) * (C.x ⟨r % k, Nat.mod_lt r C.hk⟩ : ℤ)) +
            b * (2 ^ ((List.ofFn C.v).take r).sum : ℤ) := by simp only [hmod_r]; ring
      _ = (a : ℤ) * ((a ^ r : ℤ) * (C.x ⟨0, C.hk⟩ : ℤ) + b * (syrW a 0 0 ((List.ofFn C.v).take r) : ℤ)) +
            b * (2 ^ ((List.ofFn C.v).take r).sum : ℤ) := by rw [ih']
      _ = (a * a ^ r : ℤ) * (C.x ⟨0, C.hk⟩ : ℤ) +
            b * (((a * syrW a 0 0 ((List.ofFn C.v).take r) + 2 ^ ((List.ofFn C.v).take r).sum : ℕ) : ℤ)) := by
          push_cast; ring

private lemma finset_prod_lt_prod_pos {ι : Type*} [DecidableEq ι] (f g : ι → ℕ) :
    ∀ (s : Finset ι), s.Nonempty → (∀ i ∈ s, 0 < f i) → (∀ i ∈ s, f i < g i) →
      ∏ i ∈ s, f i < ∏ i ∈ s, g i := by
  intro s hs hpos hlt
  induction s using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha_pos : 0 < f a := hpos a (Finset.mem_insert_self _ _)
    have ha_lt : f a < g a := hlt a (Finset.mem_insert_self _ _)
    by_cases hs' : s.Nonempty
    · have hsub := ih hs' (fun i hi => hpos i (Finset.mem_insert_of_mem hi))
        (fun i hi => hlt i (Finset.mem_insert_of_mem hi))
      have hgs : 0 < ∏ i ∈ s, g i :=
        Finset.prod_pos fun i hi => lt_trans (hpos i (Finset.mem_insert_of_mem hi))
          (hlt i (Finset.mem_insert_of_mem hi))
      exact Nat.mul_lt_mul_of_lt_of_lt ha_lt hsub
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs']; simp only [Finset.prod_empty, mul_one]
      exact ha_lt

/-- General `k`-odd-step Steiner identity + `2^K` power bracket (`b = +1` vs `b = -1`). -/
theorem syrOddCycle_bracket_and_steiner {a k : ℕ} {b : ℤ} (ha : 3 ≤ a) (hb : b = 1 ∨ b = -1)
    (C : SyrOddCycle a b k) :
    (if b = 1 then a ^ k < 2 ^ C.K ∧ 2 ^ C.K ≤ (a + 1) ^ k
     else (a - 1) ^ k ≤ 2 ^ C.K ∧ 2 ^ C.K < a ^ k) ∧
    ((2 ^ C.K : ℤ) - (a ^ k : ℤ)) * (C.x ⟨0, C.hk⟩ : ℤ) =
      b * (syrW a 0 0 (List.ofFn C.v) : ℤ) := by
  have hS_sum : (List.ofFn C.v).sum = C.K := by
    rw [List.sum_ofFn]; rfl
  have htake_k : (List.ofFn C.v).take k = List.ofFn C.v := by
    exact List.take_of_length_le (by simp [List.length_ofFn])
  have hspec := syrW_step_spec C k (le_refl k)
  dsimp only at hspec
  have hmodk : (⟨k % k, Nat.mod_lt k C.hk⟩ : Fin k) = ⟨0, C.hk⟩ := by ext; simp
  rw [htake_k, hS_sum, hmodk] at hspec
  have hste : ((2 ^ C.K : ℤ) - (a ^ k : ℤ)) * (C.x ⟨0, C.hk⟩ : ℤ) =
      b * (syrW a 0 0 (List.ofFn C.v) : ℤ) := by
    linarith
  have hne_fin : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, C.hk⟩, Finset.mem_univ _⟩
  have hx_prod_pos : 0 < ∏ i : Fin k, C.x i := Finset.prod_pos fun i _ => C.hx_pos i
  refine ⟨?_, hste⟩
  rcases hb with rfl | rfl
  · simp only [↓reduceIte]
    have hstepN : ∀ i : Fin k, a * C.x i + 1 = 2 ^ (C.v i) * C.x (nextIdx C.hk i) := fun i =>
      Int.ofNat.inj (by simpa using C.hstep i)
    have hprodN : ∏ i : Fin k, (a * C.x i + 1) = 2 ^ C.K * ∏ i : Fin k, C.x i := by
      calc ∏ i : Fin k, (a * C.x i + 1)
          = ∏ i : Fin k, 2 ^ (C.v i) * C.x (nextIdx C.hk i) :=
            Finset.prod_congr rfl fun i _ => hstepN i
        _ = (∏ i : Fin k, 2 ^ (C.v i)) * ∏ i : Fin k, C.x (nextIdx C.hk i) := Finset.prod_mul_distrib
        _ = 2 ^ C.K * ∏ i : Fin k, C.x i := by
            congr 1
            · unfold SyrOddCycle.K; rw [← Finset.prod_pow_eq_pow_sum]
            · exact Fintype.prod_bijective (nextIdx C.hk) (nextIdx_bijective C.hk) _ _ (fun _ => rfl)
    have hlt : a ^ k * ∏ i : Fin k, C.x i < 2 ^ C.K * ∏ i : Fin k, C.x i := by
      rw [← hprodN, show a ^ k * ∏ i : Fin k, C.x i = ∏ i : Fin k, a * C.x i by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]]
      exact finset_prod_lt_prod_pos _ _ Finset.univ hne_fin
        (fun i _ => by have := C.hx_pos i; positivity)
        (fun i _ => by omega)
    have hle : 2 ^ C.K * ∏ i : Fin k, C.x i ≤ (a + 1) ^ k * ∏ i : Fin k, C.x i := by
      rw [← hprodN, show (a + 1) ^ k * ∏ i : Fin k, C.x i = ∏ i : Fin k, (a + 1) * C.x i by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]]
      exact Finset.prod_le_prod fun i _ => by have := C.hx_pos i; nlinarith
    exact ⟨Nat.lt_of_mul_lt_mul_right hlt, Nat.le_of_mul_le_mul_right hle hx_prod_pos⟩
  · simp only [show ((-1 : ℤ) = 1) = False by decide, ↓reduceIte]
    have hstepN : ∀ i : Fin k, a * C.x i - 1 = 2 ^ (C.v i) * C.x (nextIdx C.hk i) := fun i => by
      have hi1 : 1 ≤ a * C.x i := by have := C.hx_pos i; nlinarith
      exact Int.ofNat.inj (by
        simp only [Int.ofNat_eq_natCast]; rw [Int.ofNat_sub hi1]; push_cast; rw [sub_eq_add_neg]; exact C.hstep i)
    have hprodN : ∏ i : Fin k, (a * C.x i - 1) = 2 ^ C.K * ∏ i : Fin k, C.x i := by
      calc ∏ i : Fin k, (a * C.x i - 1)
          = ∏ i : Fin k, 2 ^ (C.v i) * C.x (nextIdx C.hk i) :=
            Finset.prod_congr rfl fun i _ => hstepN i
        _ = (∏ i : Fin k, 2 ^ (C.v i)) * ∏ i : Fin k, C.x (nextIdx C.hk i) := Finset.prod_mul_distrib
        _ = 2 ^ C.K * ∏ i : Fin k, C.x i := by
            congr 1
            · unfold SyrOddCycle.K; rw [← Finset.prod_pow_eq_pow_sum]
            · exact Fintype.prod_bijective (nextIdx C.hk) (nextIdx_bijective C.hk) _ _ (fun _ => rfl)
    have hle : (a - 1) ^ k * ∏ i : Fin k, C.x i ≤ 2 ^ C.K * ∏ i : Fin k, C.x i := by
      rw [← hprodN, show (a - 1) ^ k * ∏ i : Fin k, C.x i = ∏ i : Fin k, (a - 1) * C.x i by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]]
      exact Finset.prod_le_prod fun i _ => by
        have := C.hx_pos i
        have h1 : (a - 1) * C.x i + 1 ≤ a * C.x i := by
          have : 1 * C.x i + (a - 1) * C.x i = a * C.x i := by
            rw [← add_mul, show 1 + (a - 1) = a by omega]
          omega
        omega
    have hlt : 2 ^ C.K * ∏ i : Fin k, C.x i < a ^ k * ∏ i : Fin k, C.x i := by
      rw [← hprodN, show a ^ k * ∏ i : Fin k, C.x i = ∏ i : Fin k, a * C.x i by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]]
      exact finset_prod_lt_prod_pos _ _ Finset.univ hne_fin
        (fun i _ => by have := C.hx_pos i; have h2 : 2 ≤ a * C.x i := (by nlinarith); omega)
        (fun i _ => by have := C.hx_pos i; have h2 : 2 ≤ a * C.x i := (by nlinarith); omega)
    exact ⟨Nat.le_of_mul_le_mul_right hle hx_prod_pos, Nat.lt_of_mul_lt_mul_right hlt⟩

/-- Checker for `SyrOddCycle` compositions `(v_0, v_1, ..., v_{k-1})` rotated so `v_0` is minimal. -/
def checkSyrComps (a : ℕ) (isPlus : Bool) (m K D : ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => true
  | rem + 1, v0, minV, Scur, W =>
    if rem == 0 then
      if Scur + minV > K then true else
      let W' := a * W + 2 ^ Scur
      if W' % D != 0 then true else
      let x0 := W' / D
      if x0 % 2 == 0 then true else
      (x0 == 1 && (if isPlus then a + 1 else a - 1) == 2 ^ v0) ||
      (isPlus && a == 5 && m == 3 && K == 7 && (x0 == 13 || x0 == 33 || x0 == 83 || x0 == 17 || x0 == 43 || x0 == 27)) ||
      (!isPlus && a == 3 && ((m == 4 && K == 6 && (x0 == 5 || x0 == 7)) ||
                             (m == 6 && K == 9 && (x0 == 5 || x0 == 7)) ||
                             (m == 7 && K == 11 && (x0 == 17 || x0 == 25 || x0 == 37 || x0 == 55 || x0 == 41 || x0 == 61 || x0 == 91))))
    else
      if K < Scur + (rem + 1) * minV then true else
      let maxV := K - Scur - rem * minV
      allRange (fun v =>
        checkSyrComps a isPlus m K D rem v0 minV (Scur + v) (a * W + 2 ^ Scur)) minV (maxV - minV + 1)

def checkAtAK (a : ℕ) (isPlus : Bool) (m K : ℕ) : Bool :=
  let powK := 2 ^ K
  let cond := if isPlus then (a ^ m < powK && powK ≤ (a + 1) ^ m)
              else ((a - 1) ^ m ≤ powK && powK < a ^ m)
  if !cond then true else
  let D := if isPlus then powK - a ^ m else a ^ m - powK
  allRange (fun v0 =>
    checkSyrComps a isPlus m K D (m - 1) v0 v0 v0 1) 1 (K / m)

def checkM3_3To101 : Bool :=
  allHalves (fun k =>
    if 50 ≤ k then true
    else
      let a := 2 * k + 3
      allRange (fun K => checkAtAK a true 3 K && checkAtAK a false 3 K) 3 21) 6 0

def check3pm_3To7 : Bool :=
  allRange (fun m =>
    allRange (fun K => checkAtAK 3 true m K && checkAtAK 3 false m K) m (2 * m + 2)) 3 5

private lemma cert_m3_3_to_101 : checkM3_3To101 = true := rfl
private lemma cert_3pm_3_to_7 : check3pm_3To7 = true := rfl

private lemma sum_ge_length_mul_min (minV : ℕ) :
    ∀ vs : List ℕ, (∀ v ∈ vs, minV ≤ v) → vs.length * minV ≤ vs.sum
  | [], _ => by simp
  | u :: us, h => by
    have hu : minV ≤ u := h u (by simp)
    have ih := sum_ge_length_mul_min minV us (fun w hw => h w (by simp [hw]))
    simp only [List.length_cons, List.sum_cons, Nat.add_mul, one_mul]
    omega

private lemma checkSyrComps_sound (a : ℕ) (isPlus : Bool) (m K D v0 minV : ℕ)
    (rem : ℕ) (hrem : 1 ≤ rem) :
    ∀ (Scur W : ℕ) (vs : List ℕ),
      vs.length = rem →
      (∀ v ∈ vs, minV ≤ v) →
      Scur + vs.sum = K →
      checkSyrComps a isPlus m K D rem v0 minV Scur W = true →
      let Wf := syrW a Scur W vs
      Wf % D = 0 → (Wf / D) % 2 = 1 →
      let x0 := Wf / D
      (x0 = 1 ∧ (if isPlus then a + 1 else a - 1) = 2 ^ v0) ∨
      (isPlus = true ∧ a = 5 ∧ m = 3 ∧ K = 7 ∧ x0 ∈ ([13, 33, 83, 17, 43, 27] : List ℕ)) ∨
      (isPlus = false ∧ a = 3 ∧
        ((m = 4 ∧ K = 6 ∧ (x0 = 5 ∨ x0 = 7)) ∨
         (m = 6 ∧ K = 9 ∧ (x0 = 5 ∨ x0 = 7)) ∨
         (m = 7 ∧ K = 11 ∧ x0 ∈ ([17, 25, 37, 55, 41, 61, 91] : List ℕ)))) := by
  induction rem with
  | zero => omega
  | succ rem' ih =>
    intro Scur W vs hlen hmin hsum hchk Wf hdvd hodd x0
    cases vs with
    | nil => simp at hlen
    | cons v vs' =>
      by_cases h0 : rem' = 0
      · subst h0
        have hvs' : vs' = [] := List.length_eq_zero_iff.mp (by simpa using hlen)
        subst hvs'
        simp only [List.sum_singleton] at hsum
        have hmv : minV ≤ v := hmin v (by simp)
        have hWf : Wf = a * W + 2 ^ Scur := by simp [Wf, syrW]
        dsimp only [checkSyrComps] at hchk
        simp only [beq_self_eq_true, ↓reduceIte, show ¬ Scur + minV > K by omega] at hchk
        rw [← hWf] at hchk
        simp only [hdvd, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
          show (Wf / D % 2 == 0) = false by simp [hodd]] at hchk
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hchk
        rcases hchk with (⟨h1, hp⟩ | ⟨⟨⟨⟨hp, ha⟩, hm⟩, hK⟩, hx⟩) | ⟨⟨hn, ha⟩, hx⟩
        · exact Or.inl ⟨h1, hp⟩
        · refine Or.inr (Or.inl ⟨hp, ha, hm, hK, ?_⟩)
          simp only [List.mem_cons, List.not_mem_nil, or_false]
          rcases hx with ((((h | h) | h) | h) | h) | h <;> simp [x0, h]
        · refine Or.inr (Or.inr ⟨hn, ha, ?_⟩)
          rcases hx with (⟨⟨hm, hK⟩, hx⟩ | ⟨⟨hm, hK⟩, hx⟩) | ⟨⟨hm, hK⟩, hx⟩
          · exact Or.inl ⟨hm, hK, by simpa [x0] using hx⟩
          · exact Or.inr (Or.inl ⟨hm, hK, by simpa [x0] using hx⟩)
          · refine Or.inr (Or.inr ⟨hm, hK, ?_⟩)
            simp only [List.mem_cons, List.not_mem_nil, or_false]
            rcases hx with (((((h | h) | h) | h) | h) | h) | h <;> simp [x0, h]
      · have hrem1 : 1 ≤ rem' := by omega
        have hlen' : vs'.length = rem' := by simpa using hlen
        have hmin' : ∀ u ∈ vs', minV ≤ u := fun u hu => hmin u (List.mem_cons_of_mem v hu)
        have hsum_vs' : rem' * minV ≤ vs'.sum := by
          rw [← hlen']
          exact sum_ge_length_mul_min minV vs' hmin'
        have hv_ge : minV ≤ v := hmin v (by simp)
        have hv_le : v ≤ K - Scur - rem' * minV := by
          simp only [List.sum_cons] at hsum; omega
        dsimp only [checkSyrComps] at hchk
        have hsucc_le : Scur + (rem' + 1) * minV ≤ K := by
          rw [Nat.add_mul, one_mul]
          simp only [List.sum_cons] at hsum
          omega
        simp only [show (rem' == 0) = false by exact beq_false_of_ne h0, Bool.false_eq_true,
          ↓reduceIte, show ¬ K < Scur + (rem' + 1) * minV by omega] at hchk
        have hrec := (allRange_eq_true _ minV (K - Scur - rem' * minV - minV + 1)).mp hchk v hv_ge (by omega)
        have hsum_s : (Scur + v) + vs'.sum = K := by simp only [List.sum_cons] at hsum; omega
        exact ih hrem1 (Scur + v) (a * W + 2 ^ Scur) vs' hlen' hmin' hsum_s hrec hdvd hodd

private lemma checkAtAK_sound {a m : ℕ} {b : ℤ} (ha : 3 ≤ a) (hm : 2 ≤ m)
    (hb : b = 1 ∨ b = -1) (C : SyrOddCycle a b m)
    (hmin : ∀ i : Fin m, C.v ⟨0, C.hk⟩ ≤ C.v i)
    (hchk : checkAtAK a (b == 1) m C.K = true) :
    let x0 := C.x ⟨0, C.hk⟩
    (x0 = 1 ∧ (a : ℤ) + b = (2 ^ C.v ⟨0, C.hk⟩ : ℤ)) ∨
    (b = 1 ∧ a = 5 ∧ m = 3 ∧ C.K = 7 ∧ x0 ∈ ([13, 33, 83, 17, 43, 27] : List ℕ)) ∨
    (b = -1 ∧ a = 3 ∧
      ((m = 4 ∧ C.K = 6 ∧ (x0 = 5 ∨ x0 = 7)) ∨
       (m = 6 ∧ C.K = 9 ∧ (x0 = 5 ∨ x0 = 7)) ∨
       (m = 7 ∧ C.K = 11 ∧ x0 ∈ ([17, 25, 37, 55, 41, 61, 91] : List ℕ)))) := by
  have ⟨hbr, hste⟩ := syrOddCycle_bracket_and_steiner ha hb C
  set v0 := C.v ⟨0, C.hk⟩
  have hv0_ge1 : 1 ≤ v0 := C.hv_pos _
  have hm_v0_le : m * v0 ≤ C.K := by
    calc m * v0 = ∑ _i : Fin m, v0 := by simp
      _ ≤ ∑ i : Fin m, C.v i := Finset.sum_le_sum (fun i _ => hmin i)
  have hv0_lt : v0 < 1 + C.K / m := by
    have : v0 ≤ C.K / m := (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hm_v0_le)
    omega
  have hcond_true : (if (b == 1) then (a ^ m < 2 ^ C.K && 2 ^ C.K ≤ (a + 1) ^ m)
      else ((a - 1) ^ m ≤ 2 ^ C.K && 2 ^ C.K < a ^ m)) = true := by
    rcases hb with rfl | rfl
    · simp only [↓reduceIte] at hbr
      simp [hbr.1, hbr.2]
    · simp only [show ((-1 : ℤ) = 1) = False by decide, ↓reduceIte] at hbr
      simp [show ((-1 : ℤ) == 1) = false by rfl, hbr.1, hbr.2]
  dsimp only [checkAtAK] at hchk
  simp only [hcond_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
  have hrec := (allRange_eq_true _ 1 (C.K / m)).mp hchk v0 hv0_ge1 hv0_lt
  set D := if (b == 1) then 2 ^ C.K - a ^ m else a ^ m - 2 ^ C.K
  have hW_tail : List.ofFn C.v = v0 :: (List.ofFn C.v).tail := by
    have hlen : 1 ≤ (List.ofFn C.v).length := by rw [List.length_ofFn]; omega
    cases h : List.ofFn C.v with
    | nil => rw [h] at hlen; simp at hlen
    | cons u us =>
      have hu : u = v0 := by
        have := congrArg (fun l => l[0]?) h
        simp only [List.getElem?_ofFn, show (0 : ℕ) < m from C.hk, ↓reduceDIte,
          List.getElem?_cons_zero, Option.some.injEq] at this
        exact this.symm
      rw [hu]; simp
  have hW_eq : syrW a 0 0 (List.ofFn C.v) = syrW a v0 1 (List.ofFn C.v).tail := by
    conv_lhs => rw [hW_tail]
    simp [syrW]
  have hx0_mul : D * C.x ⟨0, C.hk⟩ = syrW a v0 1 (List.ofFn C.v).tail ∧ D ≠ 0 := by
    rw [← hW_eq]
    rcases hb with rfl | rfl
    · simp only [↓reduceIte] at hbr
      simp only [one_mul] at hste
      have hZ : ((D * C.x ⟨0, C.hk⟩ : ℕ) : ℤ) = (syrW a 0 0 (List.ofFn C.v) : ℤ) := by
        dsimp only [D]; simp only [beq_self_eq_true, ↓reduceIte]
        zify [Nat.le_of_lt hbr.1]; exact hste
      have hDne : D ≠ 0 := by
        dsimp only [D]; simp only [beq_self_eq_true, ↓reduceIte]; exact Nat.sub_ne_zero_of_lt hbr.1
      exact ⟨Int.ofNat.inj hZ, hDne⟩
    · simp only [show ((-1 : ℤ) = 1) = False by decide, ↓reduceIte] at hbr
      have hZ : ((D * C.x ⟨0, C.hk⟩ : ℕ) : ℤ) = (syrW a 0 0 (List.ofFn C.v) : ℤ) := by
        dsimp only [D]; simp only [show ((-1 : ℤ) == 1) = false by rfl, Bool.false_eq_true, ↓reduceIte]
        zify [Nat.le_of_lt hbr.2]; linarith
      have hDne : D ≠ 0 := by
        dsimp only [D]; simp only [show ((-1 : ℤ) == 1) = false by rfl, Bool.false_eq_true, ↓reduceIte]
        exact Nat.sub_ne_zero_of_lt hbr.2
      exact ⟨Int.ofNat.inj hZ, hDne⟩
  have hD_pos : 0 < D := Nat.pos_of_ne_zero hx0_mul.2
  have hdvd : syrW a v0 1 (List.ofFn C.v).tail % D = 0 := by
    rw [← hx0_mul.1, Nat.mul_mod_right]
  have hdiv : syrW a v0 1 (List.ofFn C.v).tail / D = C.x ⟨0, C.hk⟩ := by
    rw [← hx0_mul.1, Nat.mul_div_cancel_left _ hD_pos]
  have hodd : (syrW a v0 1 (List.ofFn C.v).tail / D) % 2 = 1 := by
    rw [hdiv]; exact C.hx_odd _
  have hlen_tail : (List.ofFn C.v).tail.length = m - 1 := by
    rw [List.length_tail, List.length_ofFn]
  have hmin_tail : ∀ v ∈ (List.ofFn C.v).tail, v0 ≤ v := by
    intro v hv
    have hv_mem : v ∈ List.ofFn C.v := by rw [hW_tail]; exact List.mem_cons_of_mem v0 hv
    rw [List.mem_ofFn] at hv_mem
    rcases hv_mem with ⟨i, rfl⟩
    exact hmin i
  have hsum_tail : v0 + (List.ofFn C.v).tail.sum = C.K := by
    have : (List.ofFn C.v).sum = C.K := by rw [List.sum_ofFn]; rfl
    rw [← this]; conv_rhs => rw [hW_tail]
    simp
  have hcs := checkSyrComps_sound a (b == 1) m C.K D v0 v0 (m - 1) (by omega) v0 1
    (List.ofFn C.v).tail hlen_tail hmin_tail hsum_tail hrec hdvd hodd
  rw [hdiv] at hcs
  rcases hcs with ⟨h1, hp⟩ | ⟨hp, ha5, hm3, hK7, hx⟩ | ⟨hn, ha3', hx⟩
  · refine Or.inl ⟨h1, ?_⟩
    rcases hb with rfl | rfl
    · simp only [beq_self_eq_true, ↓reduceIte] at hp; exact_mod_cast hp
    · simp only [show ((-1 : ℤ) == 1) = false by rfl, Bool.false_eq_true, ↓reduceIte] at hp
      have ha1 : 1 ≤ a := by omega
      zify [ha1] at hp; exact hp
  · have hb1 : b = 1 := by rcases hb with rfl | rfl <;> [rfl; simp at hp]
    exact Or.inr (Or.inl ⟨hb1, ha5, hm3, hK7, hx⟩)
  · have hbm1 : b = -1 := by rcases hb with rfl | rfl <;> [simp at hn; rfl]
    exact Or.inr (Or.inr ⟨hbm1, ha3', hx⟩)

/-- Explicit `k = 3` (`5x + 1`) and `k = 7` (`3x - 1`) `SyrOddCycle` / `AxbMCycle` witnesses. -/
def syrCycle_5p1_13_33_83 : SyrOddCycle 5 1 3 where
  hk := by omega
  x := ![13, 33, 83]
  v := ![1, 1, 5]
  hx_pos i := by fin_cases i <;> decide
  hx_odd i := by fin_cases i <;> decide
  hv_pos i := by fin_cases i <;> decide
  hstep i := by fin_cases i <;> decide

def axbCycle_5p1_13 : AxbMCycle 5 1 1 where
  hm := by omega
  t := ![13]
  k := ![3]
  l := ![4]
  ht_pos i := by fin_cases i; decide
  ht_odd i := by fin_cases i; decide
  hk_pos i := by fin_cases i; decide
  hl_pos i := by fin_cases i; decide
  hodd i j hj := by fin_cases i; simp at hj; interval_cases j <;> decide
  heven i j hj1 hj2 := by fin_cases i; simp at hj1 hj2; interval_cases j <;> decide
  hclose i := by fin_cases i; decide

def syrCycle_5p1_17_43_27 : SyrOddCycle 5 1 3 where
  hk := by omega
  x := ![17, 43, 27]
  v := ![1, 3, 3]
  hx_pos i := by fin_cases i <;> decide
  hx_odd i := by fin_cases i <;> decide
  hv_pos i := by fin_cases i <;> decide
  hstep i := by fin_cases i <;> decide

def syrCycle_3m1_17_seven : SyrOddCycle 3 (-1) 7 where
  hk := by omega
  x := ![17, 25, 37, 55, 41, 61, 91]
  v := ![1, 1, 1, 2, 1, 1, 4]
  hx_pos i := by fin_cases i <;> decide
  hx_odd i := by fin_cases i <;> decide
  hv_pos i := by fin_cases i <;> decide
  hstep i := by fin_cases i <;> decide

def axbCycle_3m1_17 : AxbMCycle 3 (-1) 2 where
  hm := by omega
  t := ![17, 41]
  k := ![4, 3]
  l := ![1, 3]
  ht_pos i := by fin_cases i <;> decide
  ht_odd i := by fin_cases i <;> decide
  hk_pos i := by fin_cases i <;> decide
  hl_pos i := by fin_cases i <;> decide
  hodd i j hj := by
    fin_cases i <;> dsimp only at hj ⊢
    · have hjv : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by change j < 4 at hj; omega
      rcases hjv with rfl | rfl | rfl | rfl <;> decide
    · have hjv : j = 0 ∨ j = 1 ∨ j = 2 := by change j < 3 at hj; omega
      rcases hjv with rfl | rfl | rfl <;> decide
  heven i j hj1 hj2 := by
    fin_cases i <;> dsimp only at hj1 hj2 ⊢
    · have : j = 4 := by change 4 ≤ j at hj1; change j < 5 at hj2; omega
      subst this; decide
    · have hjv : j = 3 ∨ j = 4 ∨ j = 5 := by change 3 ≤ j at hj1; change j < 6 at hj2; omega
      rcases hjv with rfl | rfl | rfl <;> decide
  hclose i := by fin_cases i <;> decide

/-- **Elementary Unbounded `k = 3` Cycle Classification (`3 ≤ a ≤ 101`, `100` Sign-Cases)**:
With ZERO transcendence and ZERO upper bound on `x ∈ ℕ`, across ALL `50` odd moduli `3 ≤ a ≤ 101`
and BOTH `b = ±1`, `98/100` sign-cases have ZERO primitive `3`-cycles, and the ONLY non-constant-`1`
`3`-odd-step cycles occur in `5x + 1` (`{13, 33, 83}` and `{17, 43, 27}`). -/
theorem unbounded_k3_3_to_101_classification :
    (∀ {a : ℕ} {b : ℤ}, 3 ≤ a → a ≤ 101 → a % 2 = 1 → (b = 1 ∨ b = -1) →
      ∀ C : SyrOddCycle a b 3,
        (∀ i : Fin 3, C.x i = 1) ∨
        (a = 5 ∧ b = 1 ∧
          ((∀ i : Fin 3, C.x i ∈ ([13, 33, 83] : List ℕ)) ∨
           (∀ i : Fin 3, C.x i ∈ ([17, 43, 27] : List ℕ))))) ∧
    (∀ {a m : ℕ} {b : ℤ}, 3 ≤ a → a ≤ 101 → a % 2 = 1 → (b = 1 ∨ b = -1) →
      ∀ C : AxbMCycle a b m, C.K = 3 →
        (∀ i : Fin m, C.t i = 1) ∨
        (a = 5 ∧ b = 1 ∧
          ((∀ i : Fin m, C.t i ∈ ([13, 33, 83] : List ℕ)) ∨
           (∀ i : Fin m, C.t i ∈ ([17, 43, 27] : List ℕ))))) ∧
    (axbCycle_5p1_13.K = 3 ∧ fiveXPlusOneTwoCycle17.IsPrimitive ∧ fiveXPlusOneTwoCycle17.K = 3) := by
  have hSyr : ∀ {a : ℕ} {b : ℤ}, 3 ≤ a → a ≤ 101 → a % 2 = 1 → (b = 1 ∨ b = -1) →
      ∀ C : SyrOddCycle a b 3,
        (∀ i : Fin 3, C.x i = 1) ∨
        (a = 5 ∧ b = 1 ∧
          ((∀ i : Fin 3, C.x i ∈ ([13, 33, 83] : List ℕ)) ∨
           (∀ i : Fin 3, C.x i ∈ ([17, 43, 27] : List ℕ)))) := by
    intro a b ha3 ha101 ha_odd hb C
    obtain ⟨i₀, _, hi₀_min⟩ := Finset.exists_min_image Finset.univ C.v ⟨⟨0, C.hk⟩, Finset.mem_univ _⟩
    set C' := C.rotate i₀
    have hK_range : 3 ≤ C'.K ∧ C'.K < 3 + 21 := by
      have hbr := (syrOddCycle_bracket_and_steiner ha3 hb C').1
      have hmin_ge : 3 ≤ C'.K := by
        calc 3 = ∑ _i : Fin 3, 1 := by simp
          _ ≤ ∑ i : Fin 3, C'.v i := Finset.sum_le_sum (fun i _ => C'.hv_pos i)
      have hpow24 : 102 ^ 3 < 2 ^ 24 := by decide
      have hlt24 : 2 ^ C'.K < 2 ^ 24 := by
        rcases hb with rfl | rfl
        · simp only [↓reduceIte] at hbr
          exact lt_of_le_of_lt (le_trans hbr.2 (Nat.pow_le_pow_left (by omega) 3)) hpow24
        · simp only [show ((-1 : ℤ) = 1) = False by decide, ↓reduceIte] at hbr
          exact lt_of_lt_of_le (lt_of_lt_of_le hbr.2 (Nat.pow_le_pow_left (by omega) 3)) (le_of_lt hpow24)
      have := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hlt24
      omega
    have hk_lt : (a - 3) / 2 < 64 := by omega
    have hcert := (allHalves_eq_true _ 6 0).mp cert_m3_3_to_101 ((a - 3) / 2) hk_lt
    simp only [Nat.zero_add, show ¬ 50 ≤ (a - 3) / 2 by omega, ↓reduceIte,
      show 2 * ((a - 3) / 2) + 3 = a by omega] at hcert
    have hKchk := (allRange_eq_true _ 3 21).mp hcert C'.K hK_range.1 hK_range.2
    rw [Bool.and_eq_true] at hKchk
    have hchkAK : checkAtAK a (b == 1) 3 C'.K = true := by
      rcases hb with rfl | rfl <;> [exact hKchk.1; exact hKchk.2]
    have hmin' : ∀ i : Fin 3, C'.v ⟨0, C'.hk⟩ ≤ C'.v i := fun i => by
      dsimp only [C', SyrOddCycle.rotate]; rw [shiftIdx_zero]
      exact hi₀_min _ (Finset.mem_univ _)
    have hres := checkAtAK_sound ha3 (by omega) hb C' hmin' hchkAK
    rcases hres with ⟨hx0_1, hp0⟩ | ⟨hb1, ha5, _, _, hx⟩ | ⟨hbm1, ha3', hx⟩
    · refine Or.inl ?_
      have hall1 := syrOddCycle_all_one_of_one_and_pow2 C' ⟨0, C'.hk⟩ hx0_1 hp0
      intro i
      obtain ⟨r, hr⟩ := (shiftIdx_bijective C.hk i₀).2 i
      simpa [C', SyrOddCycle.rotate, hr] using hall1 r
    · refine Or.inr ⟨ha5, hb1, ?_⟩
      have hmem : C'.x ⟨0, C'.hk⟩ ∈ ([13, 33, 83] : List ℕ) ∨
          C'.x ⟨0, C'.hk⟩ ∈ ([17, 43, 27] : List ℕ) := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
        rcases hx with h | h | h | h | h | h
        · left; left; exact h
        · left; right; left; exact h
        · left; right; right; exact h
        · right; left; exact h
        · right; right; left; exact h
        · right; right; right; exact h
      rcases hmem with hA | hB
      · left
        have hprop := syrOddCycle_propagate C' (fun x => x ∈ ([13, 33, 83] : List ℕ))
          (fun x y v hy1 hyo hxmem hst => by
            subst ha5 hb1
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hxmem
            rcases hxmem with rfl | rfl | rfl
            · have := syrStep_unique hst (v₂ := 1) (y₂ := 33) (by norm_num) hy1 hyo (by decide) (by decide)
              simp [this.2]
            · have := syrStep_unique hst (v₂ := 1) (y₂ := 83) (by norm_num) hy1 hyo (by decide) (by decide)
              simp [this.2]
            · have := syrStep_unique hst (v₂ := 5) (y₂ := 13) (by norm_num) hy1 hyo (by decide) (by decide)
              simp [this.2]) ⟨0, C'.hk⟩ hA
        intro i
        obtain ⟨r, hr⟩ := (shiftIdx_bijective C.hk i₀).2 i
        simpa [C', SyrOddCycle.rotate, hr] using hprop r
      · right
        have hprop := syrOddCycle_propagate C' (fun x => x ∈ ([17, 43, 27] : List ℕ))
          (fun x y v hy1 hyo hxmem hst => by
            subst ha5 hb1
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hxmem
            rcases hxmem with rfl | rfl | rfl
            · have := syrStep_unique hst (v₂ := 1) (y₂ := 43) (by norm_num) hy1 hyo (by decide) (by decide)
              simp [this.2]
            · have := syrStep_unique hst (v₂ := 3) (y₂ := 27) (by norm_num) hy1 hyo (by decide) (by decide)
              simp [this.2]
            · have := syrStep_unique hst (v₂ := 3) (y₂ := 17) (by norm_num) hy1 hyo (by decide) (by decide)
              simp [this.2]) ⟨0, C'.hk⟩ hB
        intro i
        obtain ⟨r, hr⟩ := (shiftIdx_bijective C.hk i₀).2 i
        simpa [C', SyrOddCycle.rotate, hr] using hprop r
    · rcases hx with ⟨hm4, _⟩ | ⟨hm6, _⟩ | ⟨hm7, _⟩ <;> omega
  refine ⟨hSyr, ?_, ?_⟩
  · intro a m b ha3 ha101 ha_odd hb C hCK3
    obtain ⟨S0, hvis⟩ := syrOddCycleOfAxb_eq_cast C ha3 ha_odd hb ⟨0, C.hm⟩ hCK3
    rcases hSyr ha3 ha101 ha_odd hb S0 with h1 | ⟨rfl, rfl, hA | hB⟩
    · exact Or.inl fun i => by obtain ⟨r, hr⟩ := hvis i; rw [← hr]; exact h1 r
    · exact Or.inr ⟨rfl, rfl, Or.inl fun i => by obtain ⟨r, hr⟩ := hvis i; rw [← hr]; exact hA r⟩
    · exact Or.inr ⟨rfl, rfl, Or.inr fun i => by obtain ⟨r, hr⟩ := hvis i; rw [← hr]; exact hB r⟩
  · refine ⟨rfl, ?_, rfl⟩
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [fiveXPlusOneTwoCycle17]

/-- **Elementary `3x ± 1` (`3 ≤ k ≤ 7`) Classification**:
- `3x + 1` (`3 ≤ k ≤ 7`): EVERY `SyrOddCycle 3 1 k` (and EVERY `AxbMCycle 3 1 m` with `3 ≤ C.K ≤ 7`)
  satisfies `∀ i, x i = 1` (ZERO primitive cycles)!
- `3x - 1` (`3 ≤ k ≤ 7`): `k ∈ {3, 5}` ONLY `{1}`; `k ∈ {4, 6}` ONLY `{1}` or `{5, 7}`;
  `k = 7` ONLY `{1}` or `{17, 25, 37, 55, 41, 61, 91}` (`axbCycle_3m1_17`)! -/
theorem unbounded_3xpm1_k3_to_7_classification :
    (∀ k : ℕ, 3 ≤ k → k ≤ 7 → ∀ C : SyrOddCycle 3 1 k, ∀ i : Fin k, C.x i = 1) ∧
    (∀ k : ℕ, 3 ≤ k → k ≤ 7 → ∀ C : SyrOddCycle 3 (-1) k,
      (∀ i : Fin k, C.x i = 1) ∨
      ((k = 4 ∨ k = 6) ∧ ∀ i : Fin k, C.x i = 5 ∨ C.x i = 7) ∨
      (k = 7 ∧ ∀ i : Fin k, C.x i ∈ ([17, 25, 37, 55, 41, 61, 91] : List ℕ))) ∧
    (∀ {m : ℕ}, ∀ C : AxbMCycle 3 1 m, 3 ≤ C.K → C.K ≤ 7 → ∀ i : Fin m, C.t i = 1) ∧
    (∀ {m : ℕ}, ∀ C : AxbMCycle 3 (-1) m, 3 ≤ C.K → C.K ≤ 7 →
      (∀ i : Fin m, C.t i = 1) ∨
      ((C.K = 4 ∨ C.K = 6) ∧ ∀ i : Fin m, C.t i = 5 ∨ C.t i = 7) ∨
      (C.K = 7 ∧ ∀ i : Fin m, C.t i ∈ ([17, 25, 37, 55, 41, 61, 91] : List ℕ))) ∧
    (axbCycle_3m1_17.IsPrimitive ∧ axbCycle_3m1_17.K = 7) := by
  have hcheck : ∀ {k : ℕ} {b : ℤ}, 3 ≤ k → k ≤ 7 → (b = 1 ∨ b = -1) →
      ∀ C : SyrOddCycle 3 b k,
        let i₀ := (Finset.exists_min_image Finset.univ C.v ⟨⟨0, C.hk⟩, Finset.mem_univ _⟩).choose
        checkAtAK 3 (b == 1) k (C.rotate i₀).K = true := by
    intro k b hk3 hk7 hb C i₀
    set C' := C.rotate i₀
    have hbr := (syrOddCycle_bracket_and_steiner (by omega : 3 ≤ 3) hb C').1
    have hK_lo : k ≤ C'.K := by
      calc k = ∑ _i : Fin k, 1 := by simp
        _ ≤ ∑ i : Fin k, C'.v i := Finset.sum_le_sum (fun i _ => C'.hv_pos i)
    have hK_hi : C'.K < k + (2 * k + 2) := by
      have hpow : 4 ^ k ≤ 2 ^ (2 * k + 1) := by
        rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul]
        exact Nat.pow_le_pow_right (by omega) (by omega)
      have hlt2 : 2 ^ C'.K < 2 ^ (2 * k + 2) := by
        rcases hb with rfl | rfl
        · simp only [↓reduceIte] at hbr
          exact lt_of_le_of_lt (le_trans hbr.2 hpow) (Nat.pow_lt_pow_right (by omega) (by omega))
        · simp only [show ((-1 : ℤ) = 1) = False by decide, ↓reduceIte] at hbr
          have hle3 : 3 ^ k ≤ 4 ^ k := Nat.pow_le_pow_left (by omega) k
          exact lt_of_lt_of_le (lt_of_lt_of_le hbr.2 (le_trans hle3 hpow))
            (Nat.pow_le_pow_right (by omega) (by omega))
      have := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hlt2
      omega
    have hm_chk := (allRange_eq_true _ 3 5).mp cert_3pm_3_to_7 k hk3 (by omega)
    have hK_chk := (allRange_eq_true _ k (2 * k + 2)).mp hm_chk C'.K hK_lo hK_hi
    rw [Bool.and_eq_true] at hK_chk
    rcases hb with rfl | rfl <;> [exact hK_chk.1; exact hK_chk.2]
  have hPlus : ∀ k : ℕ, 3 ≤ k → k ≤ 7 → ∀ C : SyrOddCycle 3 1 k, ∀ i : Fin k, C.x i = 1 := by
    intro k hk3 hk7 C i
    have hspec := (Finset.exists_min_image Finset.univ C.v ⟨⟨0, C.hk⟩, Finset.mem_univ _⟩).choose_spec
    set i₀ := (Finset.exists_min_image Finset.univ C.v ⟨⟨0, C.hk⟩, Finset.mem_univ _⟩).choose
    set C' := C.rotate i₀
    have hmin' : ∀ j : Fin k, C'.v ⟨0, C'.hk⟩ ≤ C'.v j := fun j => by
      dsimp only [C', SyrOddCycle.rotate]; rw [shiftIdx_zero]
      exact hspec.2 _ (Finset.mem_univ _)
    have hres := checkAtAK_sound (by omega : 3 ≤ 3) (by omega : 2 ≤ k) (Or.inl rfl) C' hmin'
      (hcheck hk3 hk7 (Or.inl rfl) C)
    rcases hres with ⟨hx0, hp0⟩ | ⟨_, ha5, _⟩ | ⟨hb1, _⟩
    · have hall1 := syrOddCycle_all_one_of_one_and_pow2 C' ⟨0, C'.hk⟩ hx0 hp0
      obtain ⟨r, hr⟩ := (shiftIdx_bijective C.hk i₀).2 i
      simpa [C', SyrOddCycle.rotate, hr] using hall1 r
    · omega
    · simp at hb1
  have hMinus : ∀ k : ℕ, 3 ≤ k → k ≤ 7 → ∀ C : SyrOddCycle 3 (-1) k,
      (∀ i : Fin k, C.x i = 1) ∨
      ((k = 4 ∨ k = 6) ∧ ∀ i : Fin k, C.x i = 5 ∨ C.x i = 7) ∨
      (k = 7 ∧ ∀ i : Fin k, C.x i ∈ ([17, 25, 37, 55, 41, 61, 91] : List ℕ)) := by
    intro k hk3 hk7 C
    have hspec := (Finset.exists_min_image Finset.univ C.v ⟨⟨0, C.hk⟩, Finset.mem_univ _⟩).choose_spec
    set i₀ := (Finset.exists_min_image Finset.univ C.v ⟨⟨0, C.hk⟩, Finset.mem_univ _⟩).choose
    set C' := C.rotate i₀
    have hmin' : ∀ j : Fin k, C'.v ⟨0, C'.hk⟩ ≤ C'.v j := fun j => by
      dsimp only [C', SyrOddCycle.rotate]; rw [shiftIdx_zero]
      exact hspec.2 _ (Finset.mem_univ _)
    have hres := checkAtAK_sound (by omega : 3 ≤ 3) (by omega : 2 ≤ k) (Or.inr rfl) C' hmin'
      (hcheck hk3 hk7 (Or.inr rfl) C)
    rcases hres with ⟨hx0, hp0⟩ | ⟨hb1, _⟩ | ⟨_, _, hx⟩
    · refine Or.inl ?_
      have hall1 := syrOddCycle_all_one_of_one_and_pow2 C' ⟨0, C'.hk⟩ hx0 hp0
      intro i
      obtain ⟨r, hr⟩ := (shiftIdx_bijective C.hk i₀).2 i
      simpa [C', SyrOddCycle.rotate, hr] using hall1 r
    · omega
    · rcases hx with ⟨rfl, _, h57⟩ | ⟨rfl, _, h57⟩ | ⟨rfl, _, h17⟩
      · refine Or.inr (Or.inl ⟨Or.inl rfl, fun i => ?_⟩)
        have hprop := syrOddCycle_propagate C' (fun x => x = 5 ∨ x = 7)
          (fun x y v hy1 hyo hxmem hst => by
            rcases hxmem with rfl | rfl
            · exact Or.inr (syrStep_unique hst (v₂ := 1) (y₂ := 7) (by norm_num) hy1 hyo (by decide) (by decide)).2
            · exact Or.inl (syrStep_unique hst (v₂ := 2) (y₂ := 5) (by norm_num) hy1 hyo (by decide) (by decide)).2)
          ⟨0, C'.hk⟩ h57
        obtain ⟨r, hr⟩ := (shiftIdx_bijective C.hk i₀).2 i
        simpa [C', SyrOddCycle.rotate, hr] using hprop r
      · refine Or.inr (Or.inl ⟨Or.inr rfl, fun i => ?_⟩)
        have hprop := syrOddCycle_propagate C' (fun x => x = 5 ∨ x = 7)
          (fun x y v hy1 hyo hxmem hst => by
            rcases hxmem with rfl | rfl
            · exact Or.inr (syrStep_unique hst (v₂ := 1) (y₂ := 7) (by norm_num) hy1 hyo (by decide) (by decide)).2
            · exact Or.inl (syrStep_unique hst (v₂ := 2) (y₂ := 5) (by norm_num) hy1 hyo (by decide) (by decide)).2)
          ⟨0, C'.hk⟩ h57
        obtain ⟨r, hr⟩ := (shiftIdx_bijective C.hk i₀).2 i
        simpa [C', SyrOddCycle.rotate, hr] using hprop r
      · refine Or.inr (Or.inr ⟨rfl, fun i => ?_⟩)
        have hprop := syrOddCycle_propagate C' (fun x => x ∈ ([17, 25, 37, 55, 41, 61, 91] : List ℕ))
          (fun x y v hy1 hyo hxmem hst => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hxmem
            rcases hxmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · have := syrStep_unique hst (v₂ := 1) (y₂ := 25) (by norm_num) hy1 hyo (by decide) (by decide); simp [this.2]
            · have := syrStep_unique hst (v₂ := 1) (y₂ := 37) (by norm_num) hy1 hyo (by decide) (by decide); simp [this.2]
            · have := syrStep_unique hst (v₂ := 1) (y₂ := 55) (by norm_num) hy1 hyo (by decide) (by decide); simp [this.2]
            · have := syrStep_unique hst (v₂ := 2) (y₂ := 41) (by norm_num) hy1 hyo (by decide) (by decide); simp [this.2]
            · have := syrStep_unique hst (v₂ := 1) (y₂ := 61) (by norm_num) hy1 hyo (by decide) (by decide); simp [this.2]
            · have := syrStep_unique hst (v₂ := 1) (y₂ := 91) (by norm_num) hy1 hyo (by decide) (by decide); simp [this.2]
            · have := syrStep_unique hst (v₂ := 4) (y₂ := 17) (by norm_num) hy1 hyo (by decide) (by decide); simp [this.2])
          ⟨0, C'.hk⟩ h17
        obtain ⟨r, hr⟩ := (shiftIdx_bijective C.hk i₀).2 i
        simpa [C', SyrOddCycle.rotate, hr] using hprop r
  refine ⟨hPlus, hMinus, ?_, ?_, ?_, rfl⟩
  · intro m C hK3 hK7 i
    obtain ⟨r, hr⟩ := syrOddCycleOfAxb_visits_all C (by omega) (by decide) (Or.inl rfl) ⟨0, C.hm⟩ i
    rw [← hr]
    exact hPlus C.K hK3 hK7 _ r
  · intro m C hK3 hK7
    let S0 := syrOddCycleOfAxb C (by omega : 3 ≤ 3) (by decide) (Or.inr rfl) ⟨0, C.hm⟩
    have hvis : ∀ i : Fin m, ∃ r : Fin C.K, S0.x r = C.t i :=
      fun i => syrOddCycleOfAxb_visits_all C (by omega) (by decide) (Or.inr rfl) ⟨0, C.hm⟩ i
    rcases hMinus C.K hK3 hK7 S0 with h1 | ⟨h46, h57⟩ | ⟨h7, h17⟩
    · exact Or.inl fun i => by obtain ⟨r, hr⟩ := hvis i; rw [← hr]; exact h1 r
    · exact Or.inr (Or.inl ⟨h46, fun i => by obtain ⟨r, hr⟩ := hvis i; rw [← hr]; exact h57 r⟩)
    · exact Or.inr (Or.inr ⟨h7, fun i => by obtain ⟨r, hr⟩ := hvis i; rw [← hr]; exact h17 r⟩)
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [axbCycle_3m1_17]

end UnboundedElementaryCycles

/-!
===============================================================================
PART 4: MASTER CAPSTONE THEOREM
===============================================================================
-/

section MasterCapstone

open FiveAndSevenXOneTwoAndThreeCycles

/-- **Master Capstone Theorem**: Unconditionally certifies (zero transcendence, zero upper bound
on `x ∈ ℕ`, standard foundational principles only):
1. Complete `64`-multiplier (`128`-map) half-integer Hurwitz `N(u) = 3` global atlas, sharp `N ≥ 28`
   contraction, `realPos8` exact `16` fixed-point formula `(2 - u).conj * r` (`r * (2 - u).conj`),
   `realNeg8` chiral `[1, 5, 5, 5, 5]` spectrum, `imag48` exact `6`-spectrum classification, and
   Lipschitz `ℤ[i, j, k]` (`N(u) = 2`) sharp `N ≥ 12` / `N = 10` counterexample / `[1, 1, 1, 1]`
   convergence contrast;
2. Elementary unbounded `k = 2` cycle classification over all `250` odd moduli `3 ≤ a ≤ 501`
   (`500` signs): ONLY `3x - 1: {5, 7}`, `5x + 1: {1, 3}`, `181x + 1: {27, 611}`, `{35, 99}`;
3. Elementary unbounded `k = 3` cycle classification over all `50` odd moduli `3 ≤ a ≤ 101`
   (`100` signs: `98/100` empty, `5x + 1` ONLY `{13, 33, 83}` & `{17, 43, 27}`) plus `3x ± 1`
   classification for `3 ≤ k ≤ 7` (`3x + 1` only `{1}`; `3x - 1` `k=7` only `{1}` or
   `{17, 25, 37, 55, 41, 61, 91}`), across both `SyrOddCycle` and `AxbMCycle`. -/
theorem hurwitz_half_int_fixed_points_and_elementary_unbounded_cycles_master :
    (halfIntN3List64.Nodup ∧ halfIntN3List64.length = 64 ∧
     halfIntRealPos8.length = 8 ∧ halfIntRealNeg8.length = 8 ∧ halfIntImag3List48.length = 48 ∧
     (∀ u ∈ halfIntN3List64, u.norm = 3 ∧ ¬ u.IsLipschitz)) ∧
    (∀ {u q : Hurwitz}, u.norm = 3 →
      (28 ≤ q.norm → (hurwitz2StepL u q).norm < q.norm ∧ (hurwitz2StepR u q).norm < q.norm) ∧
      (q.norm ≤ 27 → (hurwitz2StepL u q).norm ≤ 27 ∧ (hurwitz2StepR u q).norm ≤ 27)) ∧
    (∀ {u : Hurwitz}, u ∈ halfIntRealPos8 →
      (2 - u).norm = 1 ∧
      let fpsL := hurwitz16Reps.map (fun r => (2 - u).conj * r)
      let fpsR := hurwitz16Reps.map (fun r => r * (2 - u).conj)
      fpsL.Nodup ∧ fpsL.length = 16 ∧ fpsR.Nodup ∧ fpsR.length = 16 ∧
      (∀ q ∈ fpsL, q.norm ≤ 2 ∧ hurwitz2StepL u q = q) ∧
      (∀ q ∈ fpsR, q.norm ≤ 2 ∧ hurwitz2StepR u q = q) ∧
      (∀ q : Hurwitz, hurwitz2StepL u q = q ↔ q ∈ fpsL) ∧
      (∀ q : Hurwitz, hurwitz2StepR u q = q ↔ q ∈ fpsR)) ∧
    ((∀ u ∈ halfIntRealPos8,
        (∃ cycsL, HasExactCycles (hurwitz2StepL u) cycsL ∧ cycsL.map List.length = lens16Ones) ∧
        (∃ cycsR, HasExactCycles (hurwitz2StepR u) cycsR ∧ cycsR.map List.length = lens16Ones)) ∧
     (∀ u ∈ halfIntRealNeg8,
        (∃ cycsL, HasExactCycles (hurwitz2StepL u) cycsL ∧ cycsL.map List.length = lensNeg8) ∧
        (∃ cycsR, HasExactCycles (hurwitz2StepR u) cycsR ∧ cycsR.map List.length = lensNeg8)) ∧
     (∀ u ∈ halfIntImag3List48,
        (∃ cycsL, HasExactCycles (hurwitz2StepL u) cycsL ∧ cycsL.map List.length ∈ imag48Spectra) ∧
        (∃ cycsR, HasExactCycles (hurwitz2StepR u) cycsR ∧ cycsR.map List.length ∈ imag48Spectra)) ∧
     (∀ spec ∈ imag48Spectra, ∃ u ∈ halfIntImag3List48,
        ∃ cycsL, HasExactCycles (hurwitz2StepL u) cycsL ∧ cycsL.map List.length = spec)) ∧
    (∀ {u q : Hurwitz}, u.IsLipschitz → u.norm = 2 → q.IsLipschitz →
      (12 ≤ q.norm → (lipschitz2StepL u q).norm < q.norm ∧ (lipschitz2StepR u q).norm < q.norm) ∧
      (q.norm ≤ 11 → (lipschitz2StepL u q).norm ≤ 11 ∧ (lipschitz2StepR u q).norm ≤ 11)) ∧
    ((Hurwitz.ofLipschitz 1 0 3 0).IsLipschitz ∧ (Hurwitz.ofLipschitz 1 0 3 0).norm = 10 ∧
     lipschitz2StepL (Hurwitz.ofLipschitz 1 1 0 0) (Hurwitz.ofLipschitz 1 0 3 0) = Hurwitz.ofLipschitz 1 1 2 2 ∧
     (Hurwitz.ofLipschitz 1 1 2 2).norm = 10) ∧
    (∀ u ∈ [Hurwitz.ofLipschitz 1 1 0 0, Hurwitz.ofLipschitz 1 (-1) 0 0,
            Hurwitz.ofLipschitz 1 0 1 0, Hurwitz.ofLipschitz 1 0 0 1],
      ∀ isR : Bool,
        let f : Hurwitz → Hurwitz := fun q => if isR then lipschitz2StepR u q else lipschitz2StepL u q
        let fps := lipschitz16Reps.filter fun p => decide (f p = p)
        fps.Nodup ∧ fps.length = 4 ∧ (∀ p ∈ fps, f p = p) ∧
        (∀ q : Hurwitz, q.IsLipschitz → ∃ k : ℕ, f^[k] q ∈ fps)) ∧
    (∀ {a m : ℕ} {b : ℤ}, 3 ≤ a → a ≤ 501 → a % 2 = 1 → (b = 1 ∨ b = -1) →
      ∀ C : AxbMCycle a b m, C.K = 2 →
        (∀ i : Fin m, C.t i = 1) ∨
        (a = 3 ∧ b = -1 ∧ ∀ i : Fin m, C.t i = 5 ∨ C.t i = 7) ∨
        (a = 5 ∧ b = 1 ∧ ∀ i : Fin m, C.t i = 1 ∨ C.t i = 3) ∨
        (a = 181 ∧ b = 1 ∧ ∀ i : Fin m, C.t i ∈ ([27, 611, 35, 99] : List ℕ))) ∧
    (∀ {a m : ℕ} {b : ℤ}, 3 ≤ a → a ≤ 101 → a % 2 = 1 → (b = 1 ∨ b = -1) →
      ∀ C : AxbMCycle a b m, C.K = 3 →
        (∀ i : Fin m, C.t i = 1) ∨
        (a = 5 ∧ b = 1 ∧
          ((∀ i : Fin m, C.t i ∈ ([13, 33, 83] : List ℕ)) ∨
           (∀ i : Fin m, C.t i ∈ ([17, 43, 27] : List ℕ))))) ∧
    (∀ {m : ℕ}, ∀ C : AxbMCycle 3 1 m, 3 ≤ C.K → C.K ≤ 7 → ∀ i : Fin m, C.t i = 1) ∧
    (∀ {m : ℕ}, ∀ C : AxbMCycle 3 (-1) m, 3 ≤ C.K → C.K ≤ 7 →
      (∀ i : Fin m, C.t i = 1) ∨
      ((C.K = 4 ∨ C.K = 6) ∧ ∀ i : Fin m, C.t i = 5 ∨ C.t i = 7) ∨
      (C.K = 7 ∧ ∀ i : Fin m, C.t i ∈ ([17, 25, 37, 55, 41, 61, 91] : List ℕ))) :=
  ⟨halfIntN3List64_profile,
   fun hu => hurwitz2Step_norm3_contraction_box27 hu,
   fun hu => realPos8_fixed_points_exact hu,
   ⟨fun u hu => ⟨(halfIntN3_128_global_atlas.1 u hu).1, (halfIntN3_128_global_atlas.1 u hu).2.1⟩,
    halfIntN3_128_global_atlas.2.1,
    halfIntN3_128_global_atlas.2.2.1,
    halfIntN3_128_global_atlas.2.2.2⟩,
   fun hu hu2 hq => lipschitz2Step_norm2_contraction_box11 hu hu2 hq,
   lipschitz_norm10_sharp_counterexample,
   lipschitz_norm2_four_units_converge,
   unbounded_k2_3_to_501_classification.2.1,
   unbounded_k3_3_to_101_classification.2.1,
   unbounded_3xpm1_k3_to_7_classification.2.2.1,
   unbounded_3xpm1_k3_to_7_classification.2.2.2.1⟩

end MasterCapstone

end HurwitzHalfIntFixedPointsAndElementaryUnboundedCycles
end
