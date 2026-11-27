module

public import Collatz.ChebyshevLcm

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Zero-PNT Smooth-27720 Chebyshev Bound: `lcm(1, …, N) ≤ exp((1046 / 1000) * N)`

This module establishes the unconditional elementary Chebyshev-type LCM bound
`((Finset.Icc 1 N).lcm id : ℝ) ≤ Real.exp ((1046 / 1000 : ℝ) * N)` for ALL `N ≥ 1`,
strictly sharpening `Collatz.ChebyshevLcm.chebyshev30_lcm_le_exp` (`1.08 → 1.046`)
with **zero Prime Number Theorem**, **zero complex analysis**, and strictly standard
Lean foundations (`propext`, `Classical.choice`, `Quot.sound`):

1. **56-Term Smooth `M = 27720 = 2^3 · 3^2 · 5 · 7 · 11`, `K = 3`, `1`-Cut `A = 420` Divisibility (§1)**:
   - Exact balanced divisor-lattice coefficients `(d, c_d)` (`22` positive terms with `∑ c_d = 68`,
     `34` negative terms with `∑ |c_d| = 95`, `∑ c_d / d = 0`, `∑_{pos} c_d (27720/d) = 134178 = ∑_{neg}`).
   - Pure-kernel `rfl` `11`-block verification on `0 ≤ m < 13860` lifted to `0 ≤ m < 27720` via exact
     reflection `g(27719 - m) = 27 - g(m)` and then to all `y : ℕ`, yielding the exact divisibility
     `lcmUpTo N ^ 3 * smooth27720NegProd N ∣ smooth27720PosProd N * lcmUpTo (N / 420) ^ 3`.
2. **Tight Elementary `log 2, log 3, log 5, log 7, log 11` Brackets & Zero-MVT Stirling Bound (§2)**:
   - Elementary `atanh` brackets (`81/80`, `16/15`, `64/63`, `33/32`) on `log 3, log 5, log 7, log 11`.
   - Zero-MVT Stirling shift bounds via `log_factorial_le_stirling`, `Stirling.le_log_factorial_stirling`,
     and `Real.log_le_sub_one_of_pos`, paired with two `2520`-point pure-kernel `rfl` remainder checks
     (`11 ∤ d` and `11 ∣ d`) closing the analytic induction step for all `N ≥ 32768`.
3. **Pure-Kernel `rfl` Finite Base Verification on `[1, 32767]` (§3)**:
   - Sixteen depth-11 binary-tree `rfl` slices (`2048` each covering `[0, 32768)`) certifying
     `Real.log (lcmUpTo N : ℝ) ≤ (1046 / 1000 : ℝ) * N` for all `N < 32768`.
4. **Main Unconditional Theorems (§4)**:
   - `smooth27720_log_lcm_le : ∀ N : ℕ, 1 ≤ N → Real.log (lcmUpTo N : ℝ) ≤ (1046 / 1000 : ℝ) * N`
   - `smooth27720_lcm_le_exp : ∀ N : ℕ, 1 ≤ N → (((Finset.Icc 1 N).lcm id : ℕ) : ℝ) ≤ Real.exp ((1046 / 1000 : ℝ) * N)`
-/

@[expose] public section

/-!
## 1. The 56-Term `M = 27720, K = 3, A = 420` Divisor-Lattice Data and Exact Divisibility
-/

/-- Divisor-lattice entry `(d, c, v2, v3, v5, v7, v11)` where `d = 2^v2 · 3^v3 · 5^v5 · 7^v7 · 11^v11 ∣ 27720`. -/
structure SmoothTerm where
  d : ℕ
  c : ℕ
  v2 : ℕ
  v3 : ℕ
  v5 : ℕ
  v7 : ℕ
  v11 : ℕ

/-- The 22 positive `(d, c_d)` terms of the `M = 27720, K = 3, A = 420` scheme (`∑ c_d = 68`). -/
def smooth27720PosData : List SmoothTerm :=
  [ ⟨1, 3, 0, 0, 0, 0, 0⟩,
    ⟨6, 3, 1, 1, 0, 0, 0⟩,
    ⟨10, 3, 1, 0, 1, 0, 0⟩,
    ⟨15, 3, 0, 1, 1, 0, 0⟩,
    ⟨21, 2, 0, 1, 0, 1, 0⟩,
    ⟨22, 3, 1, 0, 0, 0, 1⟩,
    ⟨28, 3, 2, 0, 0, 1, 0⟩,
    ⟨35, 3, 0, 0, 1, 1, 0⟩,
    ⟨36, 3, 2, 2, 0, 0, 0⟩,
    ⟨55, 3, 0, 0, 1, 0, 1⟩,
    ⟨60, 2, 2, 1, 1, 0, 0⟩,
    ⟨90, 7, 1, 2, 1, 0, 0⟩,
    ⟨99, 5, 0, 2, 0, 0, 1⟩,
    ⟨126, 4, 1, 2, 0, 1, 0⟩,
    ⟨154, 3, 1, 0, 0, 1, 1⟩,
    ⟨168, 1, 3, 1, 0, 1, 0⟩,
    ⟨210, 8, 1, 1, 1, 1, 0⟩,
    ⟨220, 2, 2, 0, 1, 0, 1⟩,
    ⟨330, 2, 1, 1, 1, 0, 1⟩,
    ⟨504, 1, 3, 2, 0, 1, 0⟩,
    ⟨924, 3, 2, 1, 0, 1, 1⟩,
    ⟨1155, 1, 0, 1, 1, 1, 1⟩ ]

/-- The 34 negative `(d, |c_d|)` terms of the `M = 27720, K = 3, A = 420` scheme (`∑ |c_d| = 95`). -/
def smooth27720NegData : List SmoothTerm :=
  [ ⟨2, 3, 1, 0, 0, 0, 0⟩,
    ⟨3, 3, 0, 1, 0, 0, 0⟩,
    ⟨5, 3, 0, 0, 1, 0, 0⟩,
    ⟨7, 3, 0, 0, 0, 1, 0⟩,
    ⟨11, 3, 0, 0, 0, 0, 1⟩,
    ⟨18, 3, 1, 2, 0, 0, 0⟩,
    ⟨20, 2, 2, 0, 1, 0, 0⟩,
    ⟨24, 3, 3, 1, 0, 0, 0⟩,
    ⟨30, 6, 1, 1, 1, 0, 0⟩,
    ⟨40, 1, 3, 0, 1, 0, 0⟩,
    ⟨42, 2, 1, 1, 0, 1, 0⟩,
    ⟨44, 2, 2, 0, 0, 0, 1⟩,
    ⟨45, 1, 0, 2, 1, 0, 0⟩,
    ⟨63, 2, 0, 2, 0, 1, 0⟩,
    ⟨70, 3, 1, 0, 1, 1, 0⟩,
    ⟨84, 1, 2, 1, 0, 1, 0⟩,
    ⟨105, 8, 0, 1, 1, 1, 0⟩,
    ⟨110, 1, 1, 0, 1, 0, 1⟩,
    ⟨132, 3, 2, 1, 0, 0, 1⟩,
    ⟨165, 3, 0, 1, 1, 0, 1⟩,
    ⟨180, 4, 2, 2, 1, 0, 0⟩,
    ⟨198, 5, 1, 2, 0, 0, 1⟩,
    ⟨252, 3, 2, 2, 0, 1, 0⟩,
    ⟨308, 4, 2, 0, 0, 1, 1⟩,
    ⟨360, 1, 3, 2, 1, 0, 0⟩,
    ⟨385, 1, 0, 0, 1, 1, 1⟩,
    ⟨420, 2, 2, 1, 1, 1, 0⟩,
    ⟨440, 2, 3, 0, 1, 0, 1⟩,
    ⟨630, 2, 1, 2, 1, 1, 0⟩,
    ⟨990, 3, 1, 2, 1, 0, 1⟩,
    ⟨2310, 1, 1, 1, 1, 1, 1⟩,
    ⟨9240, 3, 3, 1, 1, 1, 1⟩,
    ⟨13860, 6, 2, 2, 1, 1, 1⟩,
    ⟨27720, 2, 3, 2, 1, 1, 1⟩ ]

/-- Numerator factorial product `∏_{c_d > 0} (⌊N / d⌋!)^{c_d}`. -/
def smooth27720PosProd (N : ℕ) : ℕ :=
  (smooth27720PosData.map fun e => (N / e.d).factorial ^ e.c).prod

/-- Denominator factorial product `∏_{c_d < 0} (⌊N / d⌋!)^{|c_d|}`. -/
def smooth27720NegProd (N : ℕ) : ℕ :=
  (smooth27720NegData.map fun e => (N / e.d).factorial ^ e.c).prod

/-- Positive floor sum `∑_{c_d > 0} c_d · ⌊y / d⌋`. -/
def smooth27720PosFloorSum (y : ℕ) : ℕ :=
  (smooth27720PosData.map fun e => e.c * (y / e.d)).sum

/-- Negative floor sum `∑_{c_d < 0} |c_d| · ⌊y / d⌋`. -/
def smooth27720NegFloorSum (y : ℕ) : ℕ :=
  (smooth27720NegData.map fun e => e.c * (y / e.d)).sum

section Smooth27720Divisibility

private def smoothTermValid (e : SmoothTerm) : Bool :=
  Nat.ble 1 e.d &&
  Nat.beq (27720 % e.d) 0 &&
  Nat.beq e.d (2 ^ e.v2 * 3 ^ e.v3 * 5 ^ e.v5 * 7 ^ e.v7 * 11 ^ e.v11) &&
  Nat.ble e.v2 3 &&
  Nat.ble e.v11 1

private theorem smooth27720PosData_valid : smooth27720PosData.all smoothTermValid = true := rfl
private theorem smooth27720NegData_valid : smooth27720NegData.all smoothTermValid = true := rfl

private theorem smoothTermValid_spec {e : SmoothTerm} (h : smoothTermValid e = true) :
    1 ≤ e.d ∧ e.d ∣ 27720 ∧
      e.d = 2 ^ e.v2 * 3 ^ e.v3 * 5 ^ e.v5 * 7 ^ e.v7 * 11 ^ e.v11 ∧
      e.v2 ≤ 3 ∧ e.v11 ≤ 1 := by
  unfold smoothTermValid at h
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at h
  exact ⟨h.1.1.1.1, Nat.dvd_of_mod_eq_zero h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

private theorem smooth27720PosData_mem_spec {e : SmoothTerm} (he : e ∈ smooth27720PosData) :
    1 ≤ e.d ∧ e.d ∣ 27720 ∧
      e.d = 2 ^ e.v2 * 3 ^ e.v3 * 5 ^ e.v5 * 7 ^ e.v7 * 11 ^ e.v11 ∧
      e.v2 ≤ 3 ∧ e.v11 ≤ 1 :=
  smoothTermValid_spec (List.all_eq_true.mp smooth27720PosData_valid e he)

private theorem smooth27720NegData_mem_spec {e : SmoothTerm} (he : e ∈ smooth27720NegData) :
    1 ≤ e.d ∧ e.d ∣ 27720 ∧
      e.d = 2 ^ e.v2 * 3 ^ e.v3 * 5 ^ e.v5 * 7 ^ e.v7 * 11 ^ e.v11 ∧
      e.v2 ≤ 3 ∧ e.v11 ≤ 1 :=
  smoothTermValid_spec (List.all_eq_true.mp smooth27720NegData_valid e he)

private theorem smooth27720Pos_sum_c : (smooth27720PosData.map fun e => e.c).sum = 68 := rfl
private theorem smooth27720Neg_sum_c : (smooth27720NegData.map fun e => e.c).sum = 95 := rfl
private theorem smooth27720Pos_sum_c_div :
    (smooth27720PosData.map fun e => e.c * (27720 / e.d)).sum = 134178 := rfl
private theorem smooth27720Neg_sum_c_div :
    (smooth27720NegData.map fun e => e.c * (27720 / e.d)).sum = 134178 := rfl

-- Fast flat 11-block checker for `0 ≤ m < 13860`.
private def s27720PosNo11 (m : ℕ) : ℕ :=
  3 * m + 3 * (m / 6) + 3 * (m / 10) + 3 * (m / 15) + 2 * (m / 21) + 3 * (m / 28) +
  3 * (m / 35) + 3 * (m / 36) + 2 * (m / 60) + 7 * (m / 90) + 4 * (m / 126) + (m / 168) +
  8 * (m / 210) + (m / 504)

private def s27720NegNo11 (m : ℕ) : ℕ :=
  3 * (m / 2) + 3 * (m / 3) + 3 * (m / 5) + 3 * (m / 7) + 3 * (m / 18) + 2 * (m / 20) +
  3 * (m / 24) + 6 * (m / 30) + (m / 40) + 2 * (m / 42) + (m / 45) + 2 * (m / 63) +
  3 * (m / 70) + (m / 84) + 8 * (m / 105) + 4 * (m / 180) + 3 * (m / 252) + (m / 360) +
  2 * (m / 420) + 2 * (m / 630)

private def s27720Pos11 (u : ℕ) : ℕ :=
  3 * (u / 2) + 3 * (u / 5) + 5 * (u / 9) + 3 * (u / 14) + 2 * (u / 20) + 2 * (u / 30) +
  3 * (u / 84) + (u / 105)

private def s27720Neg11 (u : ℕ) : ℕ :=
  3 * u + 2 * (u / 4) + (u / 10) + 3 * (u / 12) + 3 * (u / 15) + 5 * (u / 18) +
  4 * (u / 28) + (u / 35) + 2 * (u / 40) + 3 * (u / 90) + (u / 210) + 3 * (u / 840) +
  6 * (u / 1260)

private theorem smooth27720PosFloorSum_eq_split (m : ℕ) :
    smooth27720PosFloorSum m = s27720PosNo11 m + s27720Pos11 (m / 11) := by
  unfold smooth27720PosFloorSum smooth27720PosData s27720PosNo11 s27720Pos11
  simp only [List.map, List.sum_cons, List.sum_nil, add_zero, one_mul, Nat.div_one,
    Nat.div_div_eq_div_mul]
  norm_num only
  ring

private theorem smooth27720NegFloorSum_eq_split {m : ℕ} (hm : m < 27720) :
    smooth27720NegFloorSum m = s27720NegNo11 m + s27720Neg11 (m / 11) := by
  have h27 : m / 27720 = 0 := Nat.div_eq_of_lt hm
  unfold smooth27720NegFloorSum smooth27720NegData s27720NegNo11 s27720Neg11
  simp only [List.map, List.sum_cons, List.sum_nil, add_zero, one_mul,
    Nat.div_div_eq_div_mul, h27, mul_zero]
  norm_num only
  ring

private def s27720CheckD (m d : ℕ) : Bool :=
  if Nat.beq m 0 then Nat.beq d 1
  else if Nat.ble m 419 then Nat.ble 4 d && Nat.ble d 28
  else Nat.ble 1 d && Nat.ble d 28

private def s27720CheckBlockLoop (m0 p11 n11 : ℕ) : ℕ → Bool
  | 0 => true
  | s + 1 =>
      let m := m0 + s
      s27720CheckD m (s27720PosNo11 m + p11 + 1 - (s27720NegNo11 m + n11)) &&
        s27720CheckBlockLoop m0 p11 n11 s

private def s27720CheckBlock11 (u : ℕ) : Bool :=
  s27720CheckBlockLoop (11 * u) (s27720Pos11 u) (s27720Neg11 u) 11

private def s27720DivTree : ℕ → ℕ → Bool
  | 0, u => s27720CheckBlock11 u
  | d + 1, u => s27720DivTree d u && s27720DivTree d (u + 2 ^ d)

private theorem s27720DivTree_sound :
    ∀ (d lo : ℕ), s27720DivTree d lo = true →
      ∀ u < 2 ^ d, s27720CheckBlock11 (lo + u) = true := by
  intro d
  induction d with
  | zero =>
    intro lo h u hu
    have hu0 : u = 0 := by omega
    subst hu0
    simpa [s27720DivTree] using h
  | succ d ih =>
    intro lo h u hu
    unfold s27720DivTree at h
    rw [Bool.and_eq_true] at h
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; omega
    by_cases hul : u < 2 ^ d
    · exact ih lo h.1 u hul
    · have hu' : u - 2 ^ d < 2 ^ d := by omega
      have heq : lo + u = lo + 2 ^ d + (u - 2 ^ d) := by omega
      rw [heq]
      exact ih (lo + 2 ^ d) h.2 (u - 2 ^ d) hu'

private theorem s27720CheckBlockLoop_sound (m0 p11 n11 : ℕ) :
    ∀ k : ℕ, s27720CheckBlockLoop m0 p11 n11 k = true →
      ∀ s < k, s27720CheckD (m0 + s) (s27720PosNo11 (m0 + s) + p11 + 1 - (s27720NegNo11 (m0 + s) + n11)) = true := by
  intro k
  induction k with
  | zero => intro _ s hs; omega
  | succ k ih =>
    intro h s hs
    unfold s27720CheckBlockLoop at h
    rw [Bool.and_eq_true] at h
    by_cases hsk : s = k
    · subst hsk; exact h.1
    · exact ih h.2 s (by omega)

-- Five depth-8 pure-kernel `rfl` slices covering `u ∈ [0, 1280)` (`11 * 1260 = 13860`).
private theorem s27720_div_slice0 : s27720DivTree 8 0 = true := rfl
private theorem s27720_div_slice1 : s27720DivTree 8 256 = true := rfl
private theorem s27720_div_slice2 : s27720DivTree 8 512 = true := rfl
private theorem s27720_div_slice3 : s27720DivTree 8 768 = true := rfl
private theorem s27720_div_slice4 : s27720DivTree 8 1024 = true := rfl

private theorem s27720_half_period_bounds {m : ℕ} (hm : m < 13860) :
    smooth27720NegFloorSum m ≤ smooth27720PosFloorSum m ∧
    smooth27720PosFloorSum m ≤ smooth27720NegFloorSum m + 27 ∧
    (1 ≤ m → m < 420 → smooth27720NegFloorSum m + 3 ≤ smooth27720PosFloorSum m) := by
  set u := m / 11
  set s := m % 11
  have hu_lt : u < 1280 := by omega
  have hs_lt : s < 11 := Nat.mod_lt m (by decide)
  have hm_eq : 11 * u + s = m := Nat.div_add_mod m 11
  have hblk : s27720CheckBlock11 u = true := by
    by_cases h0 : u < 256
    · simpa using s27720DivTree_sound 8 0 s27720_div_slice0 u h0
    · by_cases h1 : u < 512
      · have := s27720DivTree_sound 8 256 s27720_div_slice1 (u - 256) (by omega)
        rwa [show 256 + (u - 256) = u by omega] at this
      · by_cases h2 : u < 768
        · have := s27720DivTree_sound 8 512 s27720_div_slice2 (u - 512) (by omega)
          rwa [show 512 + (u - 512) = u by omega] at this
        · by_cases h3 : u < 1024
          · have := s27720DivTree_sound 8 768 s27720_div_slice3 (u - 768) (by omega)
            rwa [show 768 + (u - 768) = u by omega] at this
          · have := s27720DivTree_sound 8 1024 s27720_div_slice4 (u - 1024) (by omega)
            rwa [show 1024 + (u - 1024) = u by omega] at this
  have hchk := s27720CheckBlockLoop_sound (11 * u) (s27720Pos11 u) (s27720Neg11 u) 11 hblk s hs_lt
  rw [hm_eq] at hchk
  have hp_eq : smooth27720PosFloorSum m = s27720PosNo11 m + s27720Pos11 u :=
    smooth27720PosFloorSum_eq_split m
  have hn_eq : smooth27720NegFloorSum m = s27720NegNo11 m + s27720Neg11 u :=
    smooth27720NegFloorSum_eq_split (by omega)
  rw [← hp_eq, ← hn_eq] at hchk
  unfold s27720CheckD at hchk
  by_cases hm0 : m = 0
  · subst hm0
    simp only [Nat.beq_eq, ↓reduceIte] at hchk
    omega
  · have hbeq0 : Nat.beq m 0 = false := by
      cases hb : Nat.beq m 0 with
      | false => rfl
      | true => exfalso; exact hm0 (Nat.beq_eq.mp hb)
    simp only [hbeq0, Bool.false_eq_true, ↓reduceIte] at hchk
    by_cases hm419 : m ≤ 419
    · have hble : Nat.ble m 419 = true := Nat.ble_eq.mpr hm419
      simp only [hble, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] at hchk
      refine ⟨by omega, by omega, fun _ _ => by omega⟩
    · have hble : Nat.ble m 419 = false := by
        cases hb : Nat.ble m 419 with
        | false => rfl
        | true => exfalso; exact hm419 (Nat.ble_eq.mp hb)
      simp only [hble, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.ble_eq] at hchk
      refine ⟨by omega, by omega, fun _ hlt => by omega⟩

private theorem div_reflect_sum {L : List SmoothTerm}
    (hL : ∀ e ∈ L, 1 ≤ e.d ∧ e.d ∣ 27720) {m : ℕ} (hm : m < 27720) :
    (L.map fun e => e.c * ((27719 - m) / e.d)).sum + (L.map fun e => e.c * (m / e.d)).sum +
      (L.map fun e => e.c).sum =
    (L.map fun e => e.c * (27720 / e.d)).sum := by
  induction L with
  | nil => simp
  | cons e L ih =>
    have he := hL e (List.mem_cons_self ..)
    have hrec := ih fun x hx => hL x (List.mem_cons_of_mem _ hx)
    have hdiv_ref : (27719 - m) / e.d + m / e.d + 1 = 27720 / e.d := by
      rcases he.2 with ⟨k, hk⟩
      have hd_pos : 0 < e.d := he.1
      have hdm : e.d * (m / e.d) + m % e.d = m := Nat.div_add_mod m e.d
      have hmlt : m % e.d < e.d := Nat.mod_lt m hd_pos
      have hq_lt : m / e.d < k := by
        by_contra hge
        push Not at hge
        have hmul := Nat.mul_le_mul_left e.d hge
        omega
      have hrem_eq : 27719 - m = e.d * (k - 1 - m / e.d) + (e.d - 1 - m % e.d) := by
        have hmul : e.d * (k - 1 - m / e.d) + e.d * (m / e.d) + e.d = e.d * k := by
          have : (k - 1 - m / e.d) + m / e.d + 1 = k := by omega
          calc
            e.d * (k - 1 - m / e.d) + e.d * (m / e.d) + e.d
                = e.d * ((k - 1 - m / e.d) + m / e.d + 1) := by ring
            _ = e.d * k := by rw [this]
        omega
      have hdiv_val : (27719 - m) / e.d = k - 1 - m / e.d := by
        rw [hrem_eq, Nat.mul_add_div hd_pos, Nat.div_eq_of_lt (by omega : e.d - 1 - m % e.d < e.d),
          add_zero]
      have h27720_div : 27720 / e.d = k := by
        rw [hk, Nat.mul_div_cancel_left k hd_pos]
      omega
    simp only [List.map_cons, List.sum_cons]
    have hmul_e : e.c * ((27719 - m) / e.d) + e.c * (m / e.d) + e.c = e.c * (27720 / e.d) := by
      calc
        e.c * ((27719 - m) / e.d) + e.c * (m / e.d) + e.c
            = e.c * ((27719 - m) / e.d + m / e.d + 1) := by ring
        _ = e.c * (27720 / e.d) := by rw [hdiv_ref]
    omega

private theorem smooth27720_period_bounds {m : ℕ} (hm : m < 27720) :
    smooth27720NegFloorSum m ≤ smooth27720PosFloorSum m ∧
    smooth27720PosFloorSum m ≤ smooth27720NegFloorSum m + 27 ∧
    (3 * (if 1 ≤ m then 1 else 0) + smooth27720NegFloorSum m ≤
      smooth27720PosFloorSum m + 3 * (if 420 ≤ m then 1 else 0)) := by
  by_cases hlt : m < 13860
  · obtain ⟨h1, h2, h3⟩ := s27720_half_period_bounds hlt
    refine ⟨h1, h2, ?_⟩
    by_cases hm1 : 1 ≤ m
    · by_cases hm420 : 420 ≤ m
      · simp only [hm1, hm420, ↓reduceIte]; omega
      · simp only [hm1, hm420, ↓reduceIte]; have := h3 hm1 (by omega); omega
    · simp only [hm1, ↓reduceIte]; split_ifs <;> omega
  · set m' := 27719 - m
    have hm' : m' < 13860 := by omega
    obtain ⟨h1, h2, _⟩ := s27720_half_period_bounds hm'
    have hrefP := div_reflect_sum (L := smooth27720PosData)
      (fun e he => ⟨(smooth27720PosData_mem_spec he).1, (smooth27720PosData_mem_spec he).2.1⟩) hm
    have hrefN := div_reflect_sum (L := smooth27720NegData)
      (fun e he => ⟨(smooth27720NegData_mem_spec he).1, (smooth27720NegData_mem_spec he).2.1⟩) hm
    rw [smooth27720Pos_sum_c, smooth27720Pos_sum_c_div] at hrefP
    rw [smooth27720Neg_sum_c, smooth27720Neg_sum_c_div] at hrefN
    change smooth27720PosFloorSum m' + smooth27720PosFloorSum m + 68 = 134178 at hrefP
    change smooth27720NegFloorSum m' + smooth27720NegFloorSum m + 95 = 134178 at hrefN
    refine ⟨by omega, by omega, ?_⟩
    split_ifs <;> omega

private theorem floor_sum_add_mul_period {L : List SmoothTerm}
    (hL : ∀ e ∈ L, 1 ≤ e.d ∧ e.d ∣ 27720) (q r : ℕ) :
    (L.map fun e => e.c * ((27720 * q + r) / e.d)).sum =
      (L.map fun e => e.c * (27720 / e.d)).sum * q + (L.map fun e => e.c * (r / e.d)).sum := by
  induction L with
  | nil => simp
  | cons e L ih =>
    have he := hL e (List.mem_cons_self ..)
    have hrec := ih fun x hx => hL x (List.mem_cons_of_mem _ hx)
    have hdiv : (27720 * q + r) / e.d = (27720 / e.d) * q + r / e.d := by
      rcases he.2 with ⟨k, hk⟩
      have hd_pos : 0 < e.d := he.1
      have hrew : 27720 * q + r = r + e.d * (k * q) := by rw [hk]; ring
      rw [hrew, Nat.add_mul_div_left _ _ hd_pos, hk, Nat.mul_div_cancel_left k hd_pos]
      ring
    simp only [List.map_cons, List.sum_cons, hdiv, hrec]
    ring

/-- Global floor-sum bounds for ALL `y : ℕ`:
`0 ≤ posFloorSum y - negFloorSum y ≤ 27` and `3·[1 ≤ y] + negFloorSum y ≤ posFloorSum y + 3·[420 ≤ y]`. -/
theorem smooth27720_floor_bounds (y : ℕ) :
    smooth27720NegFloorSum y ≤ smooth27720PosFloorSum y ∧
    smooth27720PosFloorSum y ≤ smooth27720NegFloorSum y + 27 ∧
    (3 * (if 1 ≤ y then 1 else 0) + smooth27720NegFloorSum y ≤
      smooth27720PosFloorSum y + 3 * (if 420 ≤ y then 1 else 0)) := by
  set q := y / 27720
  set r := y % 27720
  have hr : r < 27720 := Nat.mod_lt y (by decide)
  have hy : 27720 * q + r = y := Nat.div_add_mod y 27720
  have hP := floor_sum_add_mul_period (L := smooth27720PosData)
    (fun e he => ⟨(smooth27720PosData_mem_spec he).1, (smooth27720PosData_mem_spec he).2.1⟩) q r
  have hN := floor_sum_add_mul_period (L := smooth27720NegData)
    (fun e he => ⟨(smooth27720NegData_mem_spec he).1, (smooth27720NegData_mem_spec he).2.1⟩) q r
  rw [hy, smooth27720Pos_sum_c_div] at hP
  rw [hy, smooth27720Neg_sum_c_div] at hN
  change smooth27720PosFloorSum y = 134178 * q + smooth27720PosFloorSum r at hP
  change smooth27720NegFloorSum y = 134178 * q + smooth27720NegFloorSum r at hN
  obtain ⟨h1, h2, h3⟩ := smooth27720_period_bounds hr
  refine ⟨by omega, by omega, ?_⟩
  by_cases hq0 : q = 0
  · have hyr : y = r := by omega
    rw [hyr]; exact h3
  · have h420 : 420 ≤ y := by omega
    have h1y : 1 ≤ y := by omega
    simp only [h1y, h420, ↓reduceIte]
    omega

private theorem nat_log_eq_sum_indicator_s27 {p N b : ℕ} (hp : Nat.Prime p) (hb : Nat.log p N < b) :
    Nat.log p N = ∑ k ∈ Finset.Ico 1 b, (if 1 ≤ N / p ^ k then 1 else 0) := by
  have hiff : ∀ k ∈ Finset.Ico 1 b, (1 ≤ N / p ^ k) ↔ k ≤ Nat.log p N := by
    intro k hk
    have hpk_pos : 0 < p ^ k := pow_pos hp.pos k
    rw [Nat.le_div_iff_mul_le hpk_pos, one_mul]
    rcases eq_or_ne N 0 with rfl | hN0
    · simp only [Nat.log_zero_right]
      have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
      constructor <;> intro <;> omega
    · exact (Nat.le_log_iff_pow_le hp.one_lt hN0).symm
  rw [Finset.sum_congr rfl (fun k hk => if_congr (hiff k hk) rfl rfl), Finset.sum_boole]
  have hfilt : (Finset.Ico 1 b).filter (fun k => k ≤ Nat.log p N) =
      Finset.Ico 1 (Nat.log p N + 1) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_Ico]; omega
  rw [hfilt, Nat.card_Ico]; simp

private theorem factorization_lcmUpTo_div_eq_sum_s27 {p N d b : ℕ} (hp : Nat.Prime p)
    (hd : 0 < d) (hb : Nat.log p N < b) :
    (lcmUpTo (N / d)).factorization p = ∑ k ∈ Finset.Ico 1 b, (if d ≤ N / p ^ k then 1 else 0) := by
  have hlog : Nat.log p (N / d) < b :=
    lt_of_le_of_lt (Nat.log_mono_right (Nat.div_le_self N d)) hb
  rw [factorization_lcmUpTo (N / d) hp, nat_log_eq_sum_indicator_s27 hp hlog]
  apply Finset.sum_congr rfl
  intro k _
  have hiff : (1 ≤ (N / d) / p ^ k) ↔ d ≤ N / p ^ k := by
    rw [Nat.div_div_eq_div_mul, mul_comm d (p ^ k), ← Nat.div_div_eq_div_mul,
      Nat.le_div_iff_mul_le hd, one_mul]
  exact if_congr hiff rfl rfl

private theorem list_factorial_prod_ne_zero (L : List SmoothTerm) (N : ℕ) :
    (L.map fun e => (N / e.d).factorial ^ e.c).prod ≠ 0 := by
  induction L with
  | nil => simp
  | cons e L ih =>
    simp only [List.map_cons, List.prod_cons]
    exact mul_ne_zero (pow_ne_zero _ (Nat.factorial_ne_zero _)) ih

private theorem factorization_list_factorial_prod (L : List SmoothTerm) {p N b : ℕ}
    (hp : Nat.Prime p) (hb : Nat.log p N < b) :
    ((L.map fun e => (N / e.d).factorial ^ e.c).prod).factorization p =
      ∑ k ∈ Finset.Ico 1 b, (L.map fun e => e.c * ((N / p ^ k) / e.d)).sum := by
  induction L with
  | nil => simp
  | cons e L ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    rw [Nat.factorization_mul (pow_ne_zero _ (Nat.factorial_ne_zero _))
          (list_factorial_prod_ne_zero L N),
        Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, ih]
    have hlog : Nat.log p (N / e.d) < b :=
      lt_of_le_of_lt (Nat.log_mono_right (Nat.div_le_self N e.d)) hb
    have hfac : (N / e.d).factorial.factorization p = ∑ k ∈ Finset.Ico 1 b, (N / p ^ k) / e.d := by
      have : Fact (Nat.Prime p) := ⟨hp⟩
      rw [Nat.factorization_def _ hp, multiplicity_factorial hlog]
      apply Finset.sum_congr rfl
      intro k _
      rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm e.d (p ^ k)]
    rw [hfac, Finset.mul_sum, ← Finset.sum_add_distrib]

theorem smooth27720PosProd_pos (N : ℕ) : 0 < smooth27720PosProd N :=
  Nat.pos_of_ne_zero (list_factorial_prod_ne_zero smooth27720PosData N)

theorem smooth27720NegProd_pos (N : ℕ) : 0 < smooth27720NegProd N :=
  Nat.pos_of_ne_zero (list_factorial_prod_ne_zero smooth27720NegData N)

/-- **Exact Smooth-27720 Divisibility Identity**:
for every `N : ℕ`, `lcmUpTo N ^ 3 * smooth27720NegProd N ∣ smooth27720PosProd N * lcmUpTo (N / 420) ^ 3`. -/
theorem lcmUpTo_cube_mul_dvd_smooth27720 (N : ℕ) :
    lcmUpTo N ^ 3 * smooth27720NegProd N ∣ smooth27720PosProd N * lcmUpTo (N / 420) ^ 3 := by
  have hlhs_ne : lcmUpTo N ^ 3 * smooth27720NegProd N ≠ 0 :=
    mul_ne_zero (pow_ne_zero 3 (lcmUpTo_ne_zero N)) (ne_of_gt (smooth27720NegProd_pos N))
  have hrhs_ne : smooth27720PosProd N * lcmUpTo (N / 420) ^ 3 ≠ 0 :=
    mul_ne_zero (ne_of_gt (smooth27720PosProd_pos N)) (pow_ne_zero 3 (lcmUpTo_ne_zero _))
  rw [← Nat.factorization_le_iff_dvd hlhs_ne hrhs_ne]
  intro p
  by_cases hp : Nat.Prime p
  · set b : ℕ := Nat.log p N + 1
    have hb : Nat.log p N < b := Nat.lt_succ_self _
    rw [Nat.factorization_mul (pow_ne_zero 3 (lcmUpTo_ne_zero N)) (ne_of_gt (smooth27720NegProd_pos N)),
        Nat.factorization_mul (ne_of_gt (smooth27720PosProd_pos N)) (pow_ne_zero 3 (lcmUpTo_ne_zero _)),
        Finsupp.add_apply, Finsupp.add_apply,
        Nat.factorization_pow, Nat.factorization_pow,
        Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul]
    rw [factorization_lcmUpTo N hp, nat_log_eq_sum_indicator_s27 hp hb,
        factorization_lcmUpTo_div_eq_sum_s27 hp (by decide) hb,
        show smooth27720NegProd N = (smooth27720NegData.map fun e => (N / e.d).factorial ^ e.c).prod from rfl,
        show smooth27720PosProd N = (smooth27720PosData.map fun e => (N / e.d).factorial ^ e.c).prod from rfl,
        factorization_list_factorial_prod smooth27720NegData hp hb,
        factorization_list_factorial_prod smooth27720PosData hp hb,
        Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun k _ => (smooth27720_floor_bounds (N / p ^ k)).2.2
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-- Logarithmic form of `lcmUpTo_cube_mul_dvd_smooth27720`. -/
theorem three_mul_log_lcmUpTo_le_smooth27720 (N : ℕ) :
    3 * Real.log (lcmUpTo N : ℝ) - 3 * Real.log (lcmUpTo (N / 420) : ℝ) ≤
      Real.log (smooth27720PosProd N : ℝ) - Real.log (smooth27720NegProd N : ℝ) := by
  have hle : lcmUpTo N ^ 3 * smooth27720NegProd N ≤ smooth27720PosProd N * lcmUpTo (N / 420) ^ 3 :=
    Nat.le_of_dvd (mul_pos (smooth27720PosProd_pos N) (pow_pos (lcmUpTo_pos _) 3))
      (lcmUpTo_cube_mul_dvd_smooth27720 N)
  have hleR : ((lcmUpTo N : ℝ) ^ 3) * (smooth27720NegProd N : ℝ) ≤
      (smooth27720PosProd N : ℝ) * ((lcmUpTo (N / 420) : ℝ) ^ 3) := by
    exact_mod_cast hle
  have hposL : (0 : ℝ) < ((lcmUpTo N : ℝ) ^ 3) * (smooth27720NegProd N : ℝ) :=
    mul_pos (pow_pos (Nat.cast_pos.mpr (lcmUpTo_pos N)) 3)
      (Nat.cast_pos.mpr (smooth27720NegProd_pos N))
  have hlog := Real.log_le_log hposL hleR
  rw [Real.log_mul (ne_of_gt (pow_pos (Nat.cast_pos.mpr (lcmUpTo_pos N)) 3))
        (ne_of_gt (Nat.cast_pos.mpr (smooth27720NegProd_pos N))),
      Real.log_mul (ne_of_gt (Nat.cast_pos.mpr (smooth27720PosProd_pos N)))
        (ne_of_gt (pow_pos (Nat.cast_pos.mpr (lcmUpTo_pos _)) 3)),
      Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  linarith

end Smooth27720Divisibility

/-!
## 2. Tight 5-Prime Log Brackets and Zero-MVT Stirling Bound for `N ≥ 32768`
-/

section AnalyticSmooth27720

private theorem log_rat_atanh_bounds {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hqp : q < p)
    (hu3 : ((p : ℝ) - (q : ℝ)) / ((p : ℝ) + (q : ℝ)) ≤ 1 / 3) :
    let u := ((p : ℝ) - (q : ℝ)) / ((p : ℝ) + (q : ℝ))
    2 * u + (2 / 3 : ℝ) * u ^ 3 ≤ Real.log ((p : ℝ) / (q : ℝ)) ∧
    Real.log ((p : ℝ) / (q : ℝ)) ≤ 2 * u + (3 / 4 : ℝ) * u ^ 3 := by
  intro u
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hlt : (q : ℝ) < (p : ℝ) := Nat.cast_lt.mpr hqp
  have hu0 : 0 ≤ u := div_nonneg (by linarith) (by linarith)
  have hu1 : u < 1 := by linarith
  have hrat : (1 + u) / (1 - u) = (p : ℝ) / (q : ℝ) := by
    dsimp only [u]
    have hsum : (p : ℝ) + (q : ℝ) ≠ 0 := by linarith
    have hq0 : (q : ℝ) ≠ 0 := ne_of_gt hq_pos
    field_simp [hsum, hq0]
    ring
  rw [← hrat]
  exact ⟨atanh_log_lower hu0 hu1, atanh_log_upper hu0 hu3⟩

private theorem log_three_tight :
    (10986117 / 10000000 : ℝ) < Real.log 3 ∧ Real.log 3 < (10986124 / 10000000 : ℝ) := by
  have h81 := log_rat_atanh_bounds (p := 81) (q := 80) (by decide) (by decide) (by decide) (by norm_num)
  have h16 := log_rat_atanh_bounds (p := 16) (q := 15) (by decide) (by decide) (by decide) (by norm_num)
  have hrel : 5 * Real.log 3 = 8 * Real.log 2 + Real.log ((81 : ℝ) / 80) - Real.log ((16 : ℝ) / 15) := by
    have h243 : ((81 : ℝ) / 80) / ((16 : ℝ) / 15) = (3 : ℝ) ^ 5 / (2 : ℝ) ^ 8 := by norm_num
    have hlog := congrArg Real.log h243
    conv_lhs at hlog => rw [Real.log_div (by norm_num) (by norm_num)]
    conv_rhs at hlog => rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast at hlog
    linarith
  norm_num at h81 h16
  constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9, h81.1, h81.2, h16.1, h16.2, hrel]

private theorem log_five_tight :
    (1609435 / 1000000 : ℝ) < Real.log 5 ∧ Real.log 5 < (1609439 / 1000000 : ℝ) := by
  have h16 := log_rat_atanh_bounds (p := 16) (q := 15) (by decide) (by decide) (by decide) (by norm_num)
  have hrel : Real.log 5 = 4 * Real.log 2 - Real.log 3 - Real.log ((16 : ℝ) / 15) := by
    have h15 : (16 : ℝ) / 15 = (2 : ℝ) ^ 4 / (3 * 5) := by norm_num
    have hlog := congrArg Real.log h15
    conv_rhs at hlog =>
      rw [Real.log_div (by positivity) (by norm_num), Real.log_pow,
        Real.log_mul (by norm_num) (by norm_num)]
    push_cast at hlog
    linarith
  norm_num at h16
  constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9, log_three_tight.1, log_three_tight.2,
    h16.1, h16.2, hrel]

private theorem log_seven_tight :
    (1945909 / 1000000 : ℝ) < Real.log 7 ∧ Real.log 7 < (1945912 / 1000000 : ℝ) := by
  have h64 := log_rat_atanh_bounds (p := 64) (q := 63) (by decide) (by decide) (by decide) (by norm_num)
  have hrel : Real.log 7 = 6 * Real.log 2 - 2 * Real.log 3 - Real.log ((64 : ℝ) / 63) := by
    have h63 : (64 : ℝ) / 63 = (2 : ℝ) ^ 6 / ((3 : ℝ) ^ 2 * 7) := by norm_num
    have hlog := congrArg Real.log h63
    conv_rhs at hlog =>
      rw [Real.log_div (by positivity) (by positivity), Real.log_pow,
        Real.log_mul (by positivity) (by norm_num), Real.log_pow]
    push_cast at hlog
    linarith
  norm_num at h64
  constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9, log_three_tight.1, log_three_tight.2,
    h64.1, h64.2, hrel]

private theorem log_eleven_tight :
    (2397895 / 1000000 : ℝ) < Real.log 11 ∧ Real.log 11 < (2397897 / 1000000 : ℝ) := by
  have h33 := log_rat_atanh_bounds (p := 33) (q := 32) (by decide) (by decide) (by decide) (by norm_num)
  have hrel : Real.log 11 = 5 * Real.log 2 - Real.log 3 + Real.log ((33 : ℝ) / 32) := by
    have h32 : (33 : ℝ) / 32 = (3 * 11 : ℝ) / (2 : ℝ) ^ 5 := by norm_num
    have hlog := congrArg Real.log h32
    conv_rhs at hlog =>
      rw [Real.log_div (by norm_num) (by positivity), Real.log_mul (by norm_num) (by norm_num),
        Real.log_pow]
    push_cast at hlog
    linarith
  norm_num at h33
  constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9, log_three_tight.1, log_three_tight.2,
    h33.1, h33.2, hrel]

private theorem smoothTerm_log_d {e : SmoothTerm} (h : smoothTermValid e = true) :
    Real.log (e.d : ℝ) =
      (e.v2 : ℝ) * Real.log 2 + (e.v3 : ℝ) * Real.log 3 + (e.v5 : ℝ) * Real.log 5 +
      (e.v7 : ℝ) * Real.log 7 + (e.v11 : ℝ) * Real.log 11 := by
  have hspec := smoothTermValid_spec h
  have hd : (e.d : ℝ) =
      (2 : ℝ) ^ e.v2 * (3 : ℝ) ^ e.v3 * (5 : ℝ) ^ e.v5 * (7 : ℝ) ^ e.v7 * (11 : ℝ) ^ e.v11 := by
    exact_mod_cast hspec.2.2.1
  rw [hd, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]

-- Integer 10000-scaled bounds on `15 * log 2 - log e.d`.
private def s27720LoW (e : SmoothTerm) : ℕ :=
  (15 - e.v2) * 6931 - e.v3 * 10987 - e.v5 * 16095 - e.v7 * 19460 - e.v11 * 23979

private def s27720HiW (e : SmoothTerm) : ℕ :=
  (15 - e.v2) * 6932 - e.v3 * 10986 - e.v5 * 16094 - e.v7 * 19459 - e.v11 * 23978

private def smoothWeightSafe (e : SmoothTerm) : Bool :=
  Nat.ble (e.v3 * 10987 + e.v5 * 16095 + e.v7 * 19460 + e.v11 * 23979) ((15 - e.v2) * 6931) &&
  Nat.ble (e.v3 * 10986 + e.v5 * 16094 + e.v7 * 19459 + e.v11 * 23978) ((15 - e.v2) * 6932)

private theorem smooth27720PosData_wsafe : smooth27720PosData.all smoothWeightSafe = true := rfl
private theorem smooth27720NegData_wsafe : smooth27720NegData.all smoothWeightSafe = true := rfl

private theorem smoothTerm_15log2_sub_log_bounds {e : SmoothTerm}
    (hv : smoothTermValid e = true) (hw : smoothWeightSafe e = true) :
    ((s27720LoW e : ℝ) / 10000) ≤ 15 * Real.log 2 - Real.log (e.d : ℝ) ∧
    15 * Real.log 2 - Real.log (e.d : ℝ) ≤ ((s27720HiW e : ℝ) / 10000) := by
  have hspec := smoothTermValid_spec hv
  have hlog := smoothTerm_log_d hv
  unfold smoothWeightSafe at hw
  simp only [Bool.and_eq_true, Nat.ble_eq] at hw
  have h2lo : (6931 / 10000 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h2hi : Real.log 2 < (6932 / 10000 : ℝ) := by linarith [Real.log_two_lt_d9]
  have h3lo : (10986 / 10000 : ℝ) < Real.log 3 := by linarith [log_three_tight.1]
  have h3hi : Real.log 3 < (10987 / 10000 : ℝ) := by linarith [log_three_tight.2]
  have h5lo : (16094 / 10000 : ℝ) < Real.log 5 := by linarith [log_five_tight.1]
  have h5hi : Real.log 5 < (16095 / 10000 : ℝ) := by linarith [log_five_tight.2]
  have h7lo : (19459 / 10000 : ℝ) < Real.log 7 := by linarith [log_seven_tight.1]
  have h7hi : Real.log 7 < (19460 / 10000 : ℝ) := by linarith [log_seven_tight.2]
  have h11lo : (23978 / 10000 : ℝ) < Real.log 11 := by linarith [log_eleven_tight.1]
  have h11hi : Real.log 11 < (23979 / 10000 : ℝ) := by linarith [log_eleven_tight.2]
  have hv2_le : e.v2 ≤ 15 := by omega
  have hsub2 : ((15 - e.v2 : ℕ) : ℝ) = 15 - (e.v2 : ℝ) := by rw [Nat.cast_sub hv2_le]; norm_num
  have hlo_cast : (s27720LoW e : ℝ) =
      (15 - (e.v2 : ℝ)) * 6931 - (e.v3 : ℝ) * 10987 - (e.v5 : ℝ) * 16095 -
        (e.v7 : ℝ) * 19460 - (e.v11 : ℝ) * 23979 := by
    have hnat : s27720LoW e + e.v3 * 10987 + e.v5 * 16095 + e.v7 * 19460 + e.v11 * 23979 =
        (15 - e.v2) * 6931 := by
      unfold s27720LoW; omega
    have hR : (s27720LoW e : ℝ) + (e.v3 : ℝ) * 10987 + (e.v5 : ℝ) * 16095 +
        (e.v7 : ℝ) * 19460 + (e.v11 : ℝ) * 23979 = ((15 - e.v2 : ℕ) : ℝ) * 6931 := by
      exact_mod_cast hnat
    rw [hsub2] at hR; linarith
  have hhi_cast : (s27720HiW e : ℝ) =
      (15 - (e.v2 : ℝ)) * 6932 - (e.v3 : ℝ) * 10986 - (e.v5 : ℝ) * 16094 -
        (e.v7 : ℝ) * 19459 - (e.v11 : ℝ) * 23978 := by
    have hnat : s27720HiW e + e.v3 * 10986 + e.v5 * 16094 + e.v7 * 19459 + e.v11 * 23978 =
        (15 - e.v2) * 6932 := by
      unfold s27720HiW; omega
    have hR : (s27720HiW e : ℝ) + (e.v3 : ℝ) * 10986 + (e.v5 : ℝ) * 16094 +
        (e.v7 : ℝ) * 19459 + (e.v11 : ℝ) * 23978 = ((15 - e.v2 : ℕ) : ℝ) * 6932 := by
      exact_mod_cast hnat
    rw [hsub2] at hR; linarith
  have h15m_nn : 0 ≤ (15 : ℝ) - (e.v2 : ℝ) := by
    have : (e.v2 : ℝ) ≤ 15 := by exact_mod_cast hv2_le
    linarith
  have hv3_nn : (0 : ℝ) ≤ (e.v3 : ℝ) := Nat.cast_nonneg _
  have hv5_nn : (0 : ℝ) ≤ (e.v5 : ℝ) := Nat.cast_nonneg _
  have hv7_nn : (0 : ℝ) ≤ (e.v7 : ℝ) := Nat.cast_nonneg _
  have hv11_nn : (0 : ℝ) ≤ (e.v11 : ℝ) := Nat.cast_nonneg _
  rw [hlog, hlo_cast, hhi_cast]
  constructor
  · nlinarith only [h2lo, h3hi, h5hi, h7hi, h11hi, h15m_nn, hv3_nn, hv5_nn, hv7_nn, hv11_nn]
  · nlinarith only [h2hi, h3lo, h5lo, h7lo, h11lo, h15m_nn, hv3_nn, hv5_nn, hv7_nn, hv11_nn]

-- Zero-MVT Stirling shift lemmas.
private theorem log_factorial_upper_shift {n : ℕ} {t : ℝ} (hn : 1 ≤ n)
    (hnt : (n : ℝ) ≤ t) (htn : t - (n : ℝ) ≤ 1) :
    Real.log (n.factorial : ℝ) ≤
      (n : ℝ) * Real.log t - t + Real.log t / 2 + Real.log (2 * Real.pi) / 2 +
        13 / (12 * (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have ht_pos : 0 < t := lt_of_lt_of_le hn_pos hnt
  have hst := log_factorial_le_stirling (n := n) (by omega)
  have hlog_ratio : Real.log ((n : ℝ) / t) ≤ (n : ℝ) / t - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hn_pos ht_pos)
  rw [Real.log_div (ne_of_gt hn_pos) (ne_of_gt ht_pos)] at hlog_ratio
  have hshift1 : (n : ℝ) * (Real.log (n : ℝ) - Real.log t) + (t - (n : ℝ)) ≤ 1 / (n : ℝ) := by
    have h1 : (n : ℝ) * (Real.log (n : ℝ) - Real.log t) ≤ (n : ℝ) * ((n : ℝ) / t - 1) :=
      mul_le_mul_of_nonneg_left hlog_ratio (le_of_lt hn_pos)
    have h2 : (n : ℝ) * ((n : ℝ) / t - 1) + (t - (n : ℝ)) = (t - (n : ℝ)) ^ 2 / t := by
      field_simp [ne_of_gt ht_pos]; ring
    have h3 : (t - (n : ℝ)) ^ 2 / t ≤ 1 / t := by
      apply div_le_div_of_nonneg_right _ (le_of_lt ht_pos)
      have hnn : 0 ≤ t - (n : ℝ) := by linarith
      nlinarith
    have h4 : 1 / t ≤ 1 / (n : ℝ) := one_div_le_one_div_of_le hn_pos hnt
    linarith
  have hlog_mono : Real.log (n : ℝ) / 2 ≤ Real.log t / 2 :=
    div_le_div_of_nonneg_right (Real.log_le_log hn_pos hnt) (by norm_num)
  have h13 : 1 / (n : ℝ) + 1 / (12 * (n : ℝ)) = 13 / (12 * (n : ℝ)) := by
    field_simp [ne_of_gt hn_pos]; ring
  linarith

private theorem neg_log_factorial_upper_shift {n : ℕ} {t : ℝ} (hn : 1 ≤ n)
    (hnt : (n : ℝ) ≤ t) (htn : t - (n : ℝ) ≤ 1) :
    -Real.log (n.factorial : ℝ) ≤
      -((n : ℝ) * Real.log t - t + Real.log t / 2 + Real.log (2 * Real.pi) / 2) +
        1 / (2 * (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have ht_pos : 0 < t := lt_of_lt_of_le hn_pos hnt
  have hst := Stirling.le_log_factorial_stirling (n := n) (by omega)
  have hlog_ratio : Real.log (t / (n : ℝ)) ≤ t / (n : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos ht_pos hn_pos)
  rw [Real.log_div (ne_of_gt ht_pos) (ne_of_gt hn_pos)] at hlog_ratio
  have hshift1 : (n : ℝ) * (Real.log t - Real.log (n : ℝ)) - (t - (n : ℝ)) ≤ 0 := by
    have h1 : (n : ℝ) * (Real.log t - Real.log (n : ℝ)) ≤ (n : ℝ) * (t / (n : ℝ) - 1) :=
      mul_le_mul_of_nonneg_left hlog_ratio (le_of_lt hn_pos)
    have h2 : (n : ℝ) * (t / (n : ℝ) - 1) = t - (n : ℝ) := by
      field_simp [ne_of_gt hn_pos]
    linarith
  have hshift2 : (Real.log t - Real.log (n : ℝ)) / 2 ≤ 1 / (2 * (n : ℝ)) := by
    have h1 : (t / (n : ℝ) - 1) / 2 = (t - (n : ℝ)) / (2 * (n : ℝ)) := by
      field_simp [ne_of_gt hn_pos]
    have h2 : (t - (n : ℝ)) / (2 * (n : ℝ)) ≤ 1 / (2 * (n : ℝ)) :=
      div_le_div_of_nonneg_right htn (by positivity)
    linarith
  linarith

-- Generic list-sum Stirling upper/lower bounds.
private theorem log_list_factorial_prod_eq (L : List SmoothTerm) (N : ℕ) :
    Real.log (((L.map fun e => (N / e.d).factorial ^ e.c).prod : ℕ) : ℝ) =
      (L.map fun e => (e.c : ℝ) * Real.log ((N / e.d).factorial : ℝ)).sum := by
  induction L with
  | nil => simp
  | cons e L ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, Nat.cast_mul, Nat.cast_pow]
    rw [Real.log_mul (by positivity) (Nat.cast_ne_zero.mpr (list_factorial_prod_ne_zero L N)),
        Real.log_pow, ih]

private theorem list_pos_stirling_sum {L : List SmoothTerm} {N : ℕ} (hN : 32768 ≤ N)
    (hL : ∀ e ∈ L, 1 ≤ e.d ∧ e.d ∣ 27720) :
    (L.map fun e => (e.c : ℝ) * Real.log ((N / e.d).factorial : ℝ)).sum ≤
      (L.map fun e => (e.c : ℝ) * (((N / e.d : ℕ) : ℝ) * Real.log ((N : ℝ) / (e.d : ℝ)) -
        (N : ℝ) / (e.d : ℝ) + Real.log ((N : ℝ) / (e.d : ℝ)) / 2 +
        Real.log (2 * Real.pi) / 2)).sum +
      (L.map fun e => ((13 * e.c * 10000 / (12 * (32768 / e.d)) + 1 : ℕ) : ℝ) / 10000).sum := by
  induction L with
  | nil => simp
  | cons e L ih =>
    have he := hL e (List.mem_cons_self ..)
    have hrec := ih fun x hx => hL x (List.mem_cons_of_mem _ hx)
    have hed_le : e.d ≤ 27720 := Nat.le_of_dvd (by decide) he.2
    have hnd_ge : 32768 / e.d ≤ N / e.d := Nat.div_le_div_right hN
    have h32_pos : 1 ≤ 32768 / e.d := Nat.div_pos (by omega) he.1
    have hnd_pos : 1 ≤ N / e.d := le_trans h32_pos hnd_ge
    have hdm : e.d * (N / e.d) + N % e.d = N := Nat.div_add_mod N e.d
    have hmod_lt : N % e.d < e.d := Nat.mod_lt N he.1
    have hd_posR : (0 : ℝ) < (e.d : ℝ) := Nat.cast_pos.mpr he.1
    have hnt : ((N / e.d : ℕ) : ℝ) ≤ (N : ℝ) / (e.d : ℝ) := by
      rw [le_div_iff₀ hd_posR]; exact_mod_cast Nat.div_mul_le_self N e.d
    have htn : (N : ℝ) / (e.d : ℝ) - ((N / e.d : ℕ) : ℝ) ≤ 1 := by
      have hlt : N < e.d * (N / e.d) + e.d := by omega
      have hltR : (N : ℝ) < (e.d : ℝ) * ((N / e.d : ℕ) : ℝ) + (e.d : ℝ) := by exact_mod_cast hlt
      rw [sub_le_iff_le_add, div_le_iff₀ hd_posR]; linarith
    have hstep := log_factorial_upper_shift hnd_pos hnt htn
    have htail : (e.c : ℝ) * (13 / (12 * ((N / e.d : ℕ) : ℝ))) ≤
        ((13 * e.c * 10000 / (12 * (32768 / e.d)) + 1 : ℕ) : ℝ) / 10000 := by
      have hden_pos_N : 0 < 12 * (32768 / e.d) := by omega
      have h1 : (e.c : ℝ) * (13 / (12 * ((N / e.d : ℕ) : ℝ))) ≤
          (13 * (e.c : ℝ)) / (12 * ((32768 / e.d : ℕ) : ℝ)) := by
        rw [show (e.c : ℝ) * (13 / (12 * ((N / e.d : ℕ) : ℝ))) =
            (13 * (e.c : ℝ)) / (12 * ((N / e.d : ℕ) : ℝ)) by ring]
        exact div_le_div_of_nonneg_left (by positivity)
          (by exact_mod_cast hden_pos_N) (by exact_mod_cast Nat.mul_le_mul_left 12 hnd_ge)
      have hnat : 13 * e.c * 10000 <
          (13 * e.c * 10000 / (12 * (32768 / e.d)) + 1) * (12 * (32768 / e.d)) := by
        have hdm2 := Nat.div_add_mod (13 * e.c * 10000) (12 * (32768 / e.d))
        have hlt2 := Nat.mod_lt (13 * e.c * 10000) hden_pos_N
        nlinarith
      have h2 : (13 * (e.c : ℝ)) / (12 * ((32768 / e.d : ℕ) : ℝ)) ≤
          ((13 * e.c * 10000 / (12 * (32768 / e.d)) + 1 : ℕ) : ℝ) / 10000 := by
        rw [div_le_div_iff₀ (by exact_mod_cast hden_pos_N) (by norm_num)]
        have hcast : ((13 * e.c * 10000 : ℕ) : ℝ) <
            (((13 * e.c * 10000 / (12 * (32768 / e.d)) + 1 : ℕ) : ℝ)) *
              ((12 * (32768 / e.d) : ℕ) : ℝ) := by exact_mod_cast hnat
        push_cast at hcast ⊢
        linarith
      exact le_trans h1 h2
    simp only [List.map_cons, List.sum_cons]
    have hmul := mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg e.c)
    linarith

private theorem list_neg_stirling_sum {L : List SmoothTerm} {N : ℕ} (hN : 32768 ≤ N)
    (hL : ∀ e ∈ L, 1 ≤ e.d ∧ e.d ∣ 27720) :
    -(L.map fun e => (e.c : ℝ) * Real.log ((N / e.d).factorial : ℝ)).sum ≤
      -(L.map fun e => (e.c : ℝ) * (((N / e.d : ℕ) : ℝ) * Real.log ((N : ℝ) / (e.d : ℝ)) -
        (N : ℝ) / (e.d : ℝ) + Real.log ((N : ℝ) / (e.d : ℝ)) / 2 +
        Real.log (2 * Real.pi) / 2)).sum +
      (L.map fun e => ((e.c * 10000 / (2 * (32768 / e.d)) + 1 : ℕ) : ℝ) / 10000).sum := by
  induction L with
  | nil => simp
  | cons e L ih =>
    have he := hL e (List.mem_cons_self ..)
    have hrec := ih fun x hx => hL x (List.mem_cons_of_mem _ hx)
    have hed_le : e.d ≤ 27720 := Nat.le_of_dvd (by decide) he.2
    have hnd_ge : 32768 / e.d ≤ N / e.d := Nat.div_le_div_right hN
    have h32_pos : 1 ≤ 32768 / e.d := Nat.div_pos (by omega) he.1
    have hnd_pos : 1 ≤ N / e.d := le_trans h32_pos hnd_ge
    have hdm : e.d * (N / e.d) + N % e.d = N := Nat.div_add_mod N e.d
    have hmod_lt : N % e.d < e.d := Nat.mod_lt N he.1
    have hd_posR : (0 : ℝ) < (e.d : ℝ) := Nat.cast_pos.mpr he.1
    have hnt : ((N / e.d : ℕ) : ℝ) ≤ (N : ℝ) / (e.d : ℝ) := by
      rw [le_div_iff₀ hd_posR]; exact_mod_cast Nat.div_mul_le_self N e.d
    have htn : (N : ℝ) / (e.d : ℝ) - ((N / e.d : ℕ) : ℝ) ≤ 1 := by
      have hlt : N < e.d * (N / e.d) + e.d := by omega
      have hltR : (N : ℝ) < (e.d : ℝ) * ((N / e.d : ℕ) : ℝ) + (e.d : ℝ) := by exact_mod_cast hlt
      rw [sub_le_iff_le_add, div_le_iff₀ hd_posR]; linarith
    have hstep := neg_log_factorial_upper_shift hnd_pos hnt htn
    have htail : (e.c : ℝ) * (1 / (2 * ((N / e.d : ℕ) : ℝ))) ≤
        ((e.c * 10000 / (2 * (32768 / e.d)) + 1 : ℕ) : ℝ) / 10000 := by
      have hden_pos_N : 0 < 2 * (32768 / e.d) := by omega
      have h1 : (e.c : ℝ) * (1 / (2 * ((N / e.d : ℕ) : ℝ))) ≤
          (e.c : ℝ) / (2 * ((32768 / e.d : ℕ) : ℝ)) := by
        rw [show (e.c : ℝ) * (1 / (2 * ((N / e.d : ℕ) : ℝ))) =
            (e.c : ℝ) / (2 * ((N / e.d : ℕ) : ℝ)) by ring]
        exact div_le_div_of_nonneg_left (by positivity)
          (by exact_mod_cast hden_pos_N) (by exact_mod_cast Nat.mul_le_mul_left 2 hnd_ge)
      have hnat : e.c * 10000 <
          (e.c * 10000 / (2 * (32768 / e.d)) + 1) * (2 * (32768 / e.d)) := by
        have hdm2 := Nat.div_add_mod (e.c * 10000) (2 * (32768 / e.d))
        have hlt2 := Nat.mod_lt (e.c * 10000) hden_pos_N
        nlinarith
      have h2 : (e.c : ℝ) / (2 * ((32768 / e.d : ℕ) : ℝ)) ≤
          ((e.c * 10000 / (2 * (32768 / e.d)) + 1 : ℕ) : ℝ) / 10000 := by
        rw [div_le_div_iff₀ (by exact_mod_cast hden_pos_N) (by norm_num)]
        have hcast : ((e.c * 10000 : ℕ) : ℝ) <
            (((e.c * 10000 / (2 * (32768 / e.d)) + 1 : ℕ) : ℝ)) *
              ((2 * (32768 / e.d) : ℕ) : ℝ) := by exact_mod_cast hnat
        push_cast at hcast ⊢
        linarith
      exact le_trans h1 h2
    simp only [List.map_cons, List.sum_cons]
    have hmul := mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg e.c)
    linarith

private theorem smooth27720_tail_nat_sum :
    (smooth27720PosData.map fun e => 13 * e.c * 10000 / (12 * (32768 / e.d)) + 1).sum +
    (smooth27720NegData.map fun e => e.c * 10000 / (2 * (32768 / e.d)) + 1).sum = 35834 := rfl

private theorem list_map_div_10000_sum (L : List ℕ) :
    (L.map fun x : ℕ => ((x : ℝ) / 10000)).sum = (L.sum : ℝ) / 10000 := by
  induction L with
  | nil => simp
  | cons x L ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, ih, add_div]

-- Expand the exact Stirling main sum for any list `L`.
private theorem list_stirling_main_expand (L : List SmoothTerm) {N : ℕ} (hN : 1 ≤ N)
    (hL : ∀ e ∈ L, smoothTermValid e = true) :
    (L.map fun e => (e.c : ℝ) * (((N / e.d : ℕ) : ℝ) * Real.log ((N : ℝ) / (e.d : ℝ)) -
        (N : ℝ) / (e.d : ℝ) + Real.log ((N : ℝ) / (e.d : ℝ)) / 2 +
        Real.log (2 * Real.pi) / 2)).sum =
      (((L.map fun e => e.c * (27720 / e.d)).sum : ℕ) : ℝ) * ((N : ℝ) / 27720) * (Real.log (N : ℝ) - 1) -
      (N : ℝ) / 27720 *
        ((((L.map fun e => e.c * (27720 / e.d) * e.v2).sum : ℕ) : ℝ) * Real.log 2 +
         (((L.map fun e => e.c * (27720 / e.d) * e.v3).sum : ℕ) : ℝ) * Real.log 3 +
         (((L.map fun e => e.c * (27720 / e.d) * e.v5).sum : ℕ) : ℝ) * Real.log 5 +
         (((L.map fun e => e.c * (27720 / e.d) * e.v7).sum : ℕ) : ℝ) * Real.log 7 +
         (((L.map fun e => e.c * (27720 / e.d) * e.v11).sum : ℕ) : ℝ) * Real.log 11) +
      (((L.map fun e => e.c).sum : ℕ) : ℝ) * (Real.log (N : ℝ) / 2 + Real.log (2 * Real.pi) / 2) -
      (1 / 2 : ℝ) *
        ((((L.map fun e => e.c * e.v2).sum : ℕ) : ℝ) * Real.log 2 +
         (((L.map fun e => e.c * e.v3).sum : ℕ) : ℝ) * Real.log 3 +
         (((L.map fun e => e.c * e.v5).sum : ℕ) : ℝ) * Real.log 5 +
         (((L.map fun e => e.c * e.v7).sum : ℕ) : ℝ) * Real.log 7 +
         (((L.map fun e => e.c * e.v11).sum : ℕ) : ℝ) * Real.log 11) +
      (L.map fun e => (e.c : ℝ) * (((N % e.d : ℕ) : ℝ) / (e.d : ℝ)) *
        (Real.log (e.d : ℝ) - 15 * Real.log 2)).sum +
      ((((L.map fun e => e.c * (N / e.d)).sum : ℕ) : ℝ) -
        (((L.map fun e => e.c * (27720 / e.d)).sum : ℕ) : ℝ) * ((N : ℝ) / 27720)) *
        (Real.log (N : ℝ) - 15 * Real.log 2) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  induction L with
  | nil => simp
  | cons e L ih =>
    have hev := hL e (List.mem_cons_self ..)
    have hspec := smoothTermValid_spec hev
    have hrec := ih fun x hx => hL x (List.mem_cons_of_mem _ hx)
    have hd_pos : (0 : ℝ) < (e.d : ℝ) := Nat.cast_pos.mpr hspec.1
    have hlogd := smoothTerm_log_d hev
    have hdiv27720 : ((27720 / e.d : ℕ) : ℝ) / 27720 = 1 / (e.d : ℝ) := by
      have hmul : e.d * (27720 / e.d) = 27720 := Nat.mul_div_cancel' hspec.2.1
      have hmulR : (e.d : ℝ) * ((27720 / e.d : ℕ) : ℝ) = 27720 := by exact_mod_cast hmul
      field_simp [ne_of_gt hd_pos]; linarith
    have hrem : ((N / e.d : ℕ) : ℝ) = (N : ℝ) / (e.d : ℝ) - ((N % e.d : ℕ) : ℝ) / (e.d : ℝ) := by
      have hdm : e.d * (N / e.d) + N % e.d = N := Nat.div_add_mod N e.d
      have hdmR : (e.d : ℝ) * ((N / e.d : ℕ) : ℝ) + ((N % e.d : ℕ) : ℝ) = (N : ℝ) := by
        exact_mod_cast hdm
      field_simp [ne_of_gt hd_pos]; linarith
    have hterm :
        (e.c : ℝ) * (((N / e.d : ℕ) : ℝ) * Real.log ((N : ℝ) / (e.d : ℝ)) -
          (N : ℝ) / (e.d : ℝ) + Real.log ((N : ℝ) / (e.d : ℝ)) / 2 +
          Real.log (2 * Real.pi) / 2) =
        ((e.c * (27720 / e.d) : ℕ) : ℝ) * ((N : ℝ) / 27720) * (Real.log (N : ℝ) - 1) -
        (N : ℝ) / 27720 *
          (((e.c * (27720 / e.d) * e.v2 : ℕ) : ℝ) * Real.log 2 +
           ((e.c * (27720 / e.d) * e.v3 : ℕ) : ℝ) * Real.log 3 +
           ((e.c * (27720 / e.d) * e.v5 : ℕ) : ℝ) * Real.log 5 +
           ((e.c * (27720 / e.d) * e.v7 : ℕ) : ℝ) * Real.log 7 +
           ((e.c * (27720 / e.d) * e.v11 : ℕ) : ℝ) * Real.log 11) +
        (e.c : ℝ) * (Real.log (N : ℝ) / 2 + Real.log (2 * Real.pi) / 2) -
        (1 / 2 : ℝ) *
          (((e.c * e.v2 : ℕ) : ℝ) * Real.log 2 +
           ((e.c * e.v3 : ℕ) : ℝ) * Real.log 3 +
           ((e.c * e.v5 : ℕ) : ℝ) * Real.log 5 +
           ((e.c * e.v7 : ℕ) : ℝ) * Real.log 7 +
           ((e.c * e.v11 : ℕ) : ℝ) * Real.log 11) +
        (e.c : ℝ) * (((N % e.d : ℕ) : ℝ) / (e.d : ℝ)) * (Real.log (e.d : ℝ) - 15 * Real.log 2) +
        (((e.c * (N / e.d) : ℕ) : ℝ) - ((e.c * (27720 / e.d) : ℕ) : ℝ) * ((N : ℝ) / 27720)) *
          (Real.log (N : ℝ) - 15 * Real.log 2) := by
      rw [Real.log_div (ne_of_gt hN_pos) (ne_of_gt hd_pos)]
      push_cast
      have hmul27 : ((27720 / e.d : ℕ) : ℝ) * ((N : ℝ) / 27720) = (N : ℝ) / (e.d : ℝ) := by
        calc
          ((27720 / e.d : ℕ) : ℝ) * ((N : ℝ) / 27720)
              = (N : ℝ) * (((27720 / e.d : ℕ) : ℝ) / 27720) := by ring
          _ = (N : ℝ) * (1 / (e.d : ℝ)) := by rw [hdiv27720]
          _ = (N : ℝ) / (e.d : ℝ) := by ring
      have hN_logd :
          (N : ℝ) / 27720 *
            ((e.c : ℝ) * ((27720 / e.d : ℕ) : ℝ) * (e.v2 : ℝ) * Real.log 2 +
             (e.c : ℝ) * ((27720 / e.d : ℕ) : ℝ) * (e.v3 : ℝ) * Real.log 3 +
             (e.c : ℝ) * ((27720 / e.d : ℕ) : ℝ) * (e.v5 : ℝ) * Real.log 5 +
             (e.c : ℝ) * ((27720 / e.d : ℕ) : ℝ) * (e.v7 : ℝ) * Real.log 7 +
             (e.c : ℝ) * ((27720 / e.d : ℕ) : ℝ) * (e.v11 : ℝ) * Real.log 11) =
          (e.c : ℝ) * ((N : ℝ) / (e.d : ℝ)) * Real.log (e.d : ℝ) := by
        rw [hlogd]
        calc
          (N : ℝ) / 27720 *
              ((e.c : ℝ) * ((27720 / e.d : ℕ) : ℝ) * (e.v2 : ℝ) * Real.log 2 +
               (e.c : ℝ) * ((27720 / e.d : ℕ) : ℝ) * (e.v3 : ℝ) * Real.log 3 +
               (e.c : ℝ) * ((27720 / e.d : ℕ) : ℝ) * (e.v5 : ℝ) * Real.log 5 +
               (e.c : ℝ) * ((27720 / e.d : ℕ) : ℝ) * (e.v7 : ℝ) * Real.log 7 +
               (e.c : ℝ) * ((27720 / e.d : ℕ) : ℝ) * (e.v11 : ℝ) * Real.log 11)
              = (e.c : ℝ) * (((27720 / e.d : ℕ) : ℝ) * ((N : ℝ) / 27720)) *
                  ((e.v2 : ℝ) * Real.log 2 + (e.v3 : ℝ) * Real.log 3 + (e.v5 : ℝ) * Real.log 5 +
                   (e.v7 : ℝ) * Real.log 7 + (e.v11 : ℝ) * Real.log 11) := by ring
          _ = (e.c : ℝ) * ((N : ℝ) / (e.d : ℝ)) *
                ((e.v2 : ℝ) * Real.log 2 + (e.v3 : ℝ) * Real.log 3 + (e.v5 : ℝ) * Real.log 5 +
                 (e.v7 : ℝ) * Real.log 7 + (e.v11 : ℝ) * Real.log 11) := by rw [hmul27]
      have hhalf_logd :
          (1 / 2 : ℝ) *
            ((e.c : ℝ) * (e.v2 : ℝ) * Real.log 2 + (e.c : ℝ) * (e.v3 : ℝ) * Real.log 3 +
             (e.c : ℝ) * (e.v5 : ℝ) * Real.log 5 + (e.c : ℝ) * (e.v7 : ℝ) * Real.log 7 +
             (e.c : ℝ) * (e.v11 : ℝ) * Real.log 11) =
          (e.c : ℝ) * (Real.log (e.d : ℝ) / 2) := by
        rw [hlogd]; ring
      rw [hN_logd, hhalf_logd]
      calc
        (e.c : ℝ) * (((N / e.d : ℕ) : ℝ) * (Real.log (N : ℝ) - Real.log (e.d : ℝ)) -
            (N : ℝ) / (e.d : ℝ) + (Real.log (N : ℝ) - Real.log (e.d : ℝ)) / 2 +
            Real.log (2 * Real.pi) / 2)
            = (e.c : ℝ) * ((N : ℝ) / (e.d : ℝ)) * (Real.log (N : ℝ) - 1) -
              (e.c : ℝ) * ((N : ℝ) / (e.d : ℝ)) * Real.log (e.d : ℝ) +
              (e.c : ℝ) * (Real.log (N : ℝ) / 2 + Real.log (2 * Real.pi) / 2) -
              (e.c : ℝ) * (Real.log (e.d : ℝ) / 2) +
              (e.c : ℝ) * (((N % e.d : ℕ) : ℝ) / (e.d : ℝ)) * (Real.log (e.d : ℝ) - 15 * Real.log 2) +
              ((e.c : ℝ) * ((N / e.d : ℕ) : ℝ) - (e.c : ℝ) * ((N : ℝ) / (e.d : ℝ))) *
                (Real.log (N : ℝ) - 15 * Real.log 2) := by rw [hrem]; ring
        _ = (e.c : ℝ) * ((27720 / e.d : ℕ) : ℝ) * ((N : ℝ) / 27720) * (Real.log (N : ℝ) - 1) -
              (e.c : ℝ) * ((N : ℝ) / (e.d : ℝ)) * Real.log (e.d : ℝ) +
              (e.c : ℝ) * (Real.log (N : ℝ) / 2 + Real.log (2 * Real.pi) / 2) -
              (e.c : ℝ) * (Real.log (e.d : ℝ) / 2) +
              (e.c : ℝ) * (((N % e.d : ℕ) : ℝ) / (e.d : ℝ)) * (Real.log (e.d : ℝ) - 15 * Real.log 2) +
              ((e.c : ℝ) * ((N / e.d : ℕ) : ℝ) -
                (e.c : ℝ) * ((27720 / e.d : ℕ) : ℝ) * ((N : ℝ) / 27720)) *
                (Real.log (N : ℝ) - 15 * Real.log 2) := by
              rw [show (e.c : ℝ) * ((27720 / e.d : ℕ) : ℝ) * ((N : ℝ) / 27720) =
                  (e.c : ℝ) * (((27720 / e.d : ℕ) : ℝ) * ((N : ℝ) / 27720)) by ring, hmul27]
    simp only [List.map_cons, List.sum_cons, Nat.cast_add]
    linarith [hterm, hrec]

-- Two 2520-point pure-kernel `rfl` remainder checkers (`11 ∤ d` and `11 ∣ d`).
private def s27720No11NegSum (r : ℕ) : ℕ :=
  366841440 * (r % 2) + 234344880 * (r % 3) + 132883632 * (r % 5) + 91282680 * (r % 7) +
  31531920 * (r % 18) + 18653544 * (r % 20) + 22742370 * (r % 24) + 35263872 * (r % 30) +
  4226670 * (r % 40) + 7992360 * (r % 42) + 3691184 * (r % 45) + 5003920 * (r % 63) +
  6641460 * (r % 70) + 1790130 * (r % 84) + 11028672 * (r % 105) + 2914800 * (r % 180) +
  1460550 * (r % 252) + 315826 * (r % 360) + 522924 * (r % 420) + 316184 * (r % 630)

private def s27720No11PosSum (r : ℕ) : ℕ :=
  108419220 * (r % 6) + 61189884 * (r % 10) + 38749032 * (r % 15) + 17644320 * (r % 21) +
  19073610 * (r % 28) + 14776560 * (r % 35) + 14307090 * (r % 36) + 5293764 * (r % 60) +
  11557140 * (r % 90) + 4448000 * (r % 126) + 790875 * (r % 168) + 4847232 * (r % 210) +
  208690 * (r % 504)

private def s27720Has11NegSum (r : ℕ) : ℕ :=
  83333880 * (r % 4) + 14357952 * (r % 10) + 34745760 * (r % 12) + 26672688 * (r % 15) +
  35768600 * (r % 18) + 16804440 * (r % 28) + 3200328 * (r % 35) + 5432112 * (r % 40) +
  2940336 * (r % 90) + 318372 * (r % 210) + 114003 * (r % 840) + 103356 * (r % 1260) +
  3362 * (r % 2520)

private def s27720Has11PosSum (r : ℕ) : ℕ :=
  276147900 * (r % 2) + 96603192 * (r % 5) + 81216800 * (r % 9) + 28941300 * (r % 14) +
  12607308 * (r % 20) + 7723464 * (r % 30) + 3210930 * (r % 84) + 802656 * (r % 105)

private def s27720ChkNo11 (r : ℕ) : Bool :=
  if Nat.ble 2520 r then true
  else Nat.ble (s27720No11NegSum r) (2810677833 + s27720No11PosSum r)

private def s27720ChkHas11 (r : ℕ) : Bool :=
  if Nat.ble 2520 r then true
  else Nat.ble (s27720Has11NegSum r) (1308119090 + s27720Has11PosSum r)

private def s27720TreeNo11 : ℕ → ℕ → Bool
  | 0, r => s27720ChkNo11 r
  | d + 1, r => s27720TreeNo11 d r && s27720TreeNo11 d (r + 2 ^ d)

private def s27720TreeHas11 : ℕ → ℕ → Bool
  | 0, r => s27720ChkHas11 r
  | d + 1, r => s27720TreeHas11 d r && s27720TreeHas11 d (r + 2 ^ d)

private theorem s27720TreeNo11_sound :
    ∀ (d lo : ℕ), s27720TreeNo11 d lo = true → ∀ k < 2 ^ d, s27720ChkNo11 (lo + k) = true := by
  intro d
  induction d with
  | zero =>
    intro lo h k hk
    have hk0 : k = 0 := by omega
    subst hk0
    simpa [s27720TreeNo11] using h
  | succ d ih =>
    intro lo h k hk
    unfold s27720TreeNo11 at h; rw [Bool.and_eq_true] at h
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; omega
    by_cases hkl : k < 2 ^ d
    · exact ih lo h.1 k hkl
    · have hk' : k - 2 ^ d < 2 ^ d := by omega
      rw [show lo + k = lo + 2 ^ d + (k - 2 ^ d) by omega]
      exact ih (lo + 2 ^ d) h.2 (k - 2 ^ d) hk'

private theorem s27720TreeHas11_sound :
    ∀ (d lo : ℕ), s27720TreeHas11 d lo = true → ∀ k < 2 ^ d, s27720ChkHas11 (lo + k) = true := by
  intro d
  induction d with
  | zero =>
    intro lo h k hk
    have hk0 : k = 0 := by omega
    subst hk0
    simpa [s27720TreeHas11] using h
  | succ d ih =>
    intro lo h k hk
    unfold s27720TreeHas11 at h; rw [Bool.and_eq_true] at h
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; omega
    by_cases hkl : k < 2 ^ d
    · exact ih lo h.1 k hkl
    · have hk' : k - 2 ^ d < 2 ^ d := by omega
      rw [show lo + k = lo + 2 ^ d + (k - 2 ^ d) by omega]
      exact ih (lo + 2 ^ d) h.2 (k - 2 ^ d) hk'

private theorem s27720_no11_slice0 : s27720TreeNo11 11 0 = true := rfl
private theorem s27720_no11_slice1 : s27720TreeNo11 9 2048 = true := rfl
private theorem s27720_has11_slice0 : s27720TreeHas11 11 0 = true := rfl
private theorem s27720_has11_slice1 : s27720TreeHas11 9 2048 = true := rfl

private theorem s27720_no11_le {r : ℕ} (hr : r < 2520) :
    s27720No11NegSum r ≤ 2810677833 + s27720No11PosSum r := by
  have hchk : s27720ChkNo11 r = true := by
    by_cases h0 : r < 2048
    · simpa using s27720TreeNo11_sound 11 0 s27720_no11_slice0 r h0
    · have := s27720TreeNo11_sound 9 2048 s27720_no11_slice1 (r - 2048) (by omega)
      rwa [show 2048 + (r - 2048) = r by omega] at this
  unfold s27720ChkNo11 at hchk
  have hble : Nat.ble 2520 r = false := by
    cases hb : Nat.ble 2520 r with
    | false => rfl
    | true => exfalso; have := Nat.ble_eq.mp hb; omega
  simp only [hble, Bool.false_eq_true, ↓reduceIte, Nat.ble_eq] at hchk
  exact hchk

private theorem s27720_has11_le {r : ℕ} (hr : r < 2520) :
    s27720Has11NegSum r ≤ 1308119090 + s27720Has11PosSum r := by
  have hchk : s27720ChkHas11 r = true := by
    by_cases h0 : r < 2048
    · simpa using s27720TreeHas11_sound 11 0 s27720_has11_slice0 r h0
    · have := s27720TreeHas11_sound 9 2048 s27720_has11_slice1 (r - 2048) (by omega)
      rwa [show 2048 + (r - 2048) = r by omega] at this
  unfold s27720ChkHas11 at hchk
  have hble : Nat.ble 2520 r = false := by
    cases hb : Nat.ble 2520 r with
    | false => rfl
    | true => exfalso; have := Nat.ble_eq.mp hb; omega
  simp only [hble, Bool.false_eq_true, ↓reduceIte, Nat.ble_eq] at hchk
  exact hchk

-- Bridge the real remainder sum `∑ c_d * ((N % d)/d) * (log d - 15 log 2)` to the two 2520-point checks.
private theorem mod_term_split_no11 {e : SmoothTerm} (he : smoothTermValid e = true) (hv11 : e.v11 = 0) (N : ℕ) :
    e.d ∣ 2520 ∧ N % e.d = (N % 2520) % e.d := by
  have hspec := smoothTermValid_spec he
  have hdvd : e.d ∣ 2520 := by
    have h11 : 11 ^ e.v11 = 1 := by rw [hv11, pow_zero]
    have hcop : Nat.Coprime e.d 11 := by
      rw [hspec.2.2.1, h11, mul_one]
      refine Nat.Coprime.mul_left ?_ ((by decide : Nat.Coprime 7 11).pow_left _)
      refine Nat.Coprime.mul_left ?_ ((by decide : Nat.Coprime 5 11).pow_left _)
      refine Nat.Coprime.mul_left ((by decide : Nat.Coprime 2 11).pow_left _)
        ((by decide : Nat.Coprime 3 11).pow_left _)
    have hmul : e.d ∣ 11 * 2520 := by simpa using hspec.2.1
    exact hcop.dvd_of_dvd_mul_left hmul
  exact ⟨hdvd, (Nat.mod_mod_of_dvd N hdvd).symm⟩

private theorem mod_term_split_has11 {e : SmoothTerm} (he : smoothTermValid e = true) (hv11 : e.v11 = 1) (N : ℕ) :
    11 ∣ e.d ∧ (e.d / 11) ∣ 2520 ∧
      N % e.d = 11 * (((N / 11) % 2520) % (e.d / 11)) + N % 11 := by
  have hspec := smoothTermValid_spec he
  have h11_dvd : 11 ∣ e.d := by
    rw [hspec.2.2.1, hv11, pow_one]; exact dvd_mul_left 11 _
  have hquot : 11 * (e.d / 11) = e.d := Nat.mul_div_cancel' h11_dvd
  have h2520 : (e.d / 11) ∣ 2520 := by
    have hmul : 11 * (e.d / 11) ∣ 11 * 2520 := by rw [hquot]; simpa using hspec.2.1
    exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 11)).mp hmul
  have hmod : N % e.d = 11 * ((N / 11) % (e.d / 11)) + N % 11 := by
    have h1 := Nat.div_add_mod N 11
    have h2 := Nat.div_add_mod (N / 11) (e.d / 11)
    have hlt1 : N % 11 < 11 := Nat.mod_lt N (by decide)
    have hlt2 : (N / 11) % (e.d / 11) < e.d / 11 :=
      Nat.mod_lt _ (Nat.div_pos (Nat.le_of_dvd hspec.1 h11_dvd) (by decide))
    have hN_eq : N = (11 * (e.d / 11)) * ((N / 11) / (e.d / 11)) + (11 * ((N / 11) % (e.d / 11)) + N % 11) := by
      linarith
    rw [hquot] at hN_eq
    have hrem_lt : 11 * ((N / 11) % (e.d / 11)) + N % 11 < e.d := by nlinarith
    conv_lhs => rw [hN_eq]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt]
  rw [Nat.mod_mod_of_dvd (N / 11) h2520]
  exact ⟨h11_dvd, h2520, hmod⟩

private theorem rem_list_pos_upper {L : List SmoothTerm} (N : ℕ)
    (hv : ∀ e ∈ L, smoothTermValid e = true)
    (hw : ∀ e ∈ L, smoothWeightSafe e = true) :
    (L.map fun e => (e.c : ℝ) * (((N % e.d : ℕ) : ℝ) / (e.d : ℝ)) *
        (Real.log (e.d : ℝ) - 15 * Real.log 2)).sum ≤
      -((L.map fun e =>
          if e.v11 = 0 then e.c * (2520 / e.d) * s27720LoW e * ((N % 2520) % e.d) else 0).sum : ℝ) /
        (2520 * 10000) -
      ((L.map fun e =>
          if e.v11 = 1 then e.c * (2520 / (e.d / 11)) * s27720LoW e * (((N / 11) % 2520) % (e.d / 11)) else 0).sum : ℝ) /
        (2520 * 10000) -
      (((N % 11 : ℕ) : ℝ) / 11) *
        ((L.map fun e =>
          if e.v11 = 1 then e.c * (2520 / (e.d / 11)) * s27720LoW e else 0).sum : ℝ) /
        (2520 * 10000) := by
  induction L with
  | nil => simp
  | cons e L ih =>
    have hev := hv e (List.mem_cons_self ..)
    have hew := hw e (List.mem_cons_self ..)
    have hrec := ih (fun x hx => hv x (List.mem_cons_of_mem _ hx))
      (fun x hx => hw x (List.mem_cons_of_mem _ hx))
    have hspec := smoothTermValid_spec hev
    have hwb := (smoothTerm_15log2_sub_log_bounds hev hew).1
    have hd_pos : (0 : ℝ) < (e.d : ℝ) := Nat.cast_pos.mpr hspec.1
    have hcoef_nn : 0 ≤ (e.c : ℝ) * (((N % e.d : ℕ) : ℝ) / (e.d : ℝ)) := by positivity
    have hstep1 :
        (e.c : ℝ) * (((N % e.d : ℕ) : ℝ) / (e.d : ℝ)) * (Real.log (e.d : ℝ) - 15 * Real.log 2) ≤
          -((e.c : ℝ) * (((N % e.d : ℕ) : ℝ) / (e.d : ℝ)) * ((s27720LoW e : ℝ) / 10000)) := by
      nlinarith only [hwb, hcoef_nn]
    have hv11_cases : e.v11 = 0 ∨ e.v11 = 1 := by have := hspec.2.2.2.2; omega
    simp only [List.map_cons, List.sum_cons, Nat.cast_add]
    rcases hv11_cases with h0 | h1
    · simp only [h0, ↓reduceIte, show ¬(0 = 1) by decide, Nat.cast_zero, zero_add]
      obtain ⟨hdvd, hmod⟩ := mod_term_split_no11 hev h0 N
      have hdiv2520 : ((2520 / e.d : ℕ) : ℝ) / 2520 = 1 / (e.d : ℝ) := by
        have hmul : e.d * (2520 / e.d) = 2520 := Nat.mul_div_cancel' hdvd
        have hmulR : (e.d : ℝ) * ((2520 / e.d : ℕ) : ℝ) = 2520 := by exact_mod_cast hmul
        field_simp [ne_of_gt hd_pos]; linarith
      have hterm_eq :
          (e.c : ℝ) * (((N % e.d : ℕ) : ℝ) / (e.d : ℝ)) * ((s27720LoW e : ℝ) / 10000) =
            ((e.c * (2520 / e.d) * s27720LoW e * ((N % 2520) % e.d) : ℕ) : ℝ) / (2520 * 10000) := by
        rw [hmod]; push_cast
        calc
          (e.c : ℝ) * ((((N % 2520) % e.d : ℕ) : ℝ) / (e.d : ℝ)) * ((s27720LoW e : ℝ) / 10000)
              = (e.c : ℝ) * (((N % 2520) % e.d : ℕ) : ℝ) * (s27720LoW e : ℝ) *
                  (1 / (e.d : ℝ)) / 10000 := by ring
          _ = (e.c : ℝ) * (((N % 2520) % e.d : ℕ) : ℝ) * (s27720LoW e : ℝ) *
                  (((2520 / e.d : ℕ) : ℝ) / 2520) / 10000 := by rw [← hdiv2520]
          _ = (e.c : ℝ) * ((2520 / e.d : ℕ) : ℝ) * (s27720LoW e : ℝ) *
                  (((N % 2520) % e.d : ℕ) : ℝ) / (2520 * 10000) := by ring
      rw [hterm_eq] at hstep1
      rw [neg_div, add_div]
      linarith
    · simp only [h1, ↓reduceIte, show ¬(1 = 0) by decide, Nat.cast_zero, zero_add]
      obtain ⟨h11d, hdvd, hmod⟩ := mod_term_split_has11 hev h1 N
      have hq_pos : 0 < e.d / 11 := Nat.div_pos (Nat.le_of_dvd hspec.1 h11d) (by decide)
      have hq_posR : (0 : ℝ) < ((e.d / 11 : ℕ) : ℝ) := Nat.cast_pos.mpr hq_pos
      have hd11_eq : (e.d : ℝ) = 11 * ((e.d / 11 : ℕ) : ℝ) := by
        exact_mod_cast (Nat.mul_div_cancel' h11d).symm
      have hdiv2520 : ((2520 / (e.d / 11) : ℕ) : ℝ) / 2520 = 1 / ((e.d / 11 : ℕ) : ℝ) := by
        have hmul : (e.d / 11) * (2520 / (e.d / 11)) = 2520 := Nat.mul_div_cancel' hdvd
        have hmulR : ((e.d / 11 : ℕ) : ℝ) * ((2520 / (e.d / 11) : ℕ) : ℝ) = 2520 := by
          exact_mod_cast hmul
        field_simp [ne_of_gt hq_posR]; linarith
      have hterm_eq :
          (e.c : ℝ) * (((N % e.d : ℕ) : ℝ) / (e.d : ℝ)) * ((s27720LoW e : ℝ) / 10000) =
            ((e.c * (2520 / (e.d / 11)) * s27720LoW e * (((N / 11) % 2520) % (e.d / 11)) : ℕ) : ℝ) /
              (2520 * 10000) +
            (((N % 11 : ℕ) : ℝ) / 11) *
              ((e.c * (2520 / (e.d / 11)) * s27720LoW e : ℕ) : ℝ) / (2520 * 10000) := by
        rw [hmod, hd11_eq]; push_cast
        have hsplit_div :
            (11 * ((((N / 11) % 2520) % (e.d / 11) : ℕ) : ℝ) + ((N % 11 : ℕ) : ℝ)) /
              (11 * ((e.d / 11 : ℕ) : ℝ)) =
            ((((N / 11) % 2520) % (e.d / 11) : ℕ) : ℝ) * (1 / ((e.d / 11 : ℕ) : ℝ)) +
            (((N % 11 : ℕ) : ℝ) / 11) * (1 / ((e.d / 11 : ℕ) : ℝ)) := by
          field_simp [ne_of_gt hq_posR]
        rw [hsplit_div, ← hdiv2520]
        ring
      rw [hterm_eq] at hstep1
      rw [add_div, mul_add, add_div]
      linarith

private theorem rem_list_neg_upper {L : List SmoothTerm} (N : ℕ)
    (hv : ∀ e ∈ L, smoothTermValid e = true)
    (hw : ∀ e ∈ L, smoothWeightSafe e = true) :
    -(L.map fun e => (e.c : ℝ) * (((N % e.d : ℕ) : ℝ) / (e.d : ℝ)) *
        (Real.log (e.d : ℝ) - 15 * Real.log 2)).sum ≤
      ((L.map fun e =>
          if e.v11 = 0 then e.c * (2520 / e.d) * s27720HiW e * ((N % 2520) % e.d) else 0).sum : ℝ) /
        (2520 * 10000) +
      ((L.map fun e =>
          if e.v11 = 1 then e.c * (2520 / (e.d / 11)) * s27720HiW e * (((N / 11) % 2520) % (e.d / 11)) else 0).sum : ℝ) /
        (2520 * 10000) +
      (((N % 11 : ℕ) : ℝ) / 11) *
        ((L.map fun e =>
          if e.v11 = 1 then e.c * (2520 / (e.d / 11)) * s27720HiW e else 0).sum : ℝ) /
        (2520 * 10000) := by
  induction L with
  | nil => simp
  | cons e L ih =>
    have hev := hv e (List.mem_cons_self ..)
    have hew := hw e (List.mem_cons_self ..)
    have hrec := ih (fun x hx => hv x (List.mem_cons_of_mem _ hx))
      (fun x hx => hw x (List.mem_cons_of_mem _ hx))
    have hspec := smoothTermValid_spec hev
    have hwb := (smoothTerm_15log2_sub_log_bounds hev hew).2
    have hd_pos : (0 : ℝ) < (e.d : ℝ) := Nat.cast_pos.mpr hspec.1
    have hcoef_nn : 0 ≤ (e.c : ℝ) * (((N % e.d : ℕ) : ℝ) / (e.d : ℝ)) := by positivity
    have hstep1 :
        -((e.c : ℝ) * (((N % e.d : ℕ) : ℝ) / (e.d : ℝ)) * (Real.log (e.d : ℝ) - 15 * Real.log 2)) ≤
          (e.c : ℝ) * (((N % e.d : ℕ) : ℝ) / (e.d : ℝ)) * ((s27720HiW e : ℝ) / 10000) := by
      nlinarith only [hwb, hcoef_nn]
    have hv11_cases : e.v11 = 0 ∨ e.v11 = 1 := by have := hspec.2.2.2.2; omega
    simp only [List.map_cons, List.sum_cons, Nat.cast_add]
    rcases hv11_cases with h0 | h1
    · simp only [h0, ↓reduceIte, show ¬(0 = 1) by decide, Nat.cast_zero, zero_add]
      obtain ⟨hdvd, hmod⟩ := mod_term_split_no11 hev h0 N
      have hdiv2520 : ((2520 / e.d : ℕ) : ℝ) / 2520 = 1 / (e.d : ℝ) := by
        have hmul : e.d * (2520 / e.d) = 2520 := Nat.mul_div_cancel' hdvd
        have hmulR : (e.d : ℝ) * ((2520 / e.d : ℕ) : ℝ) = 2520 := by exact_mod_cast hmul
        field_simp [ne_of_gt hd_pos]; linarith
      have hterm_eq :
          (e.c : ℝ) * (((N % e.d : ℕ) : ℝ) / (e.d : ℝ)) * ((s27720HiW e : ℝ) / 10000) =
            ((e.c * (2520 / e.d) * s27720HiW e * ((N % 2520) % e.d) : ℕ) : ℝ) / (2520 * 10000) := by
        rw [hmod]; push_cast
        calc
          (e.c : ℝ) * ((((N % 2520) % e.d : ℕ) : ℝ) / (e.d : ℝ)) * ((s27720HiW e : ℝ) / 10000)
              = (e.c : ℝ) * (((N % 2520) % e.d : ℕ) : ℝ) * (s27720HiW e : ℝ) *
                  (1 / (e.d : ℝ)) / 10000 := by ring
          _ = (e.c : ℝ) * (((N % 2520) % e.d : ℕ) : ℝ) * (s27720HiW e : ℝ) *
                  (((2520 / e.d : ℕ) : ℝ) / 2520) / 10000 := by rw [← hdiv2520]
          _ = (e.c : ℝ) * ((2520 / e.d : ℕ) : ℝ) * (s27720HiW e : ℝ) *
                  (((N % 2520) % e.d : ℕ) : ℝ) / (2520 * 10000) := by ring
      rw [hterm_eq] at hstep1
      rw [add_div]
      linarith
    · simp only [h1, ↓reduceIte, show ¬(1 = 0) by decide, Nat.cast_zero, zero_add]
      obtain ⟨h11d, hdvd, hmod⟩ := mod_term_split_has11 hev h1 N
      have hq_pos : 0 < e.d / 11 := Nat.div_pos (Nat.le_of_dvd hspec.1 h11d) (by decide)
      have hq_posR : (0 : ℝ) < ((e.d / 11 : ℕ) : ℝ) := Nat.cast_pos.mpr hq_pos
      have hd11_eq : (e.d : ℝ) = 11 * ((e.d / 11 : ℕ) : ℝ) := by
        exact_mod_cast (Nat.mul_div_cancel' h11d).symm
      have hdiv2520 : ((2520 / (e.d / 11) : ℕ) : ℝ) / 2520 = 1 / ((e.d / 11 : ℕ) : ℝ) := by
        have hmul : (e.d / 11) * (2520 / (e.d / 11)) = 2520 := Nat.mul_div_cancel' hdvd
        have hmulR : ((e.d / 11 : ℕ) : ℝ) * ((2520 / (e.d / 11) : ℕ) : ℝ) = 2520 := by
          exact_mod_cast hmul
        field_simp [ne_of_gt hq_posR]; linarith
      have hterm_eq :
          (e.c : ℝ) * (((N % e.d : ℕ) : ℝ) / (e.d : ℝ)) * ((s27720HiW e : ℝ) / 10000) =
            ((e.c * (2520 / (e.d / 11)) * s27720HiW e * (((N / 11) % 2520) % (e.d / 11)) : ℕ) : ℝ) /
              (2520 * 10000) +
            (((N % 11 : ℕ) : ℝ) / 11) *
              ((e.c * (2520 / (e.d / 11)) * s27720HiW e : ℕ) : ℝ) / (2520 * 10000) := by
        rw [hmod, hd11_eq]; push_cast
        have hsplit_div :
            (11 * ((((N / 11) % 2520) % (e.d / 11) : ℕ) : ℝ) + ((N % 11 : ℕ) : ℝ)) /
              (11 * ((e.d / 11 : ℕ) : ℝ)) =
            ((((N / 11) % 2520) % (e.d / 11) : ℕ) : ℝ) * (1 / ((e.d / 11 : ℕ) : ℝ)) +
            (((N % 11 : ℕ) : ℝ) / 11) * (1 / ((e.d / 11 : ℕ) : ℝ)) := by
          field_simp [ne_of_gt hq_posR]
        rw [hsplit_div, ← hdiv2520]
        ring
      rw [hterm_eq] at hstep1
      rw [add_div, mul_add, add_div]
      linarith

-- Identify the list sums with the fast flat expressions.
private theorem no11_neg_list_eq (r : ℕ) :
    (smooth27720NegData.map fun e =>
      if e.v11 = 0 then e.c * (2520 / e.d) * s27720HiW e * (r % e.d) else 0).sum =
    s27720No11NegSum r := by
  unfold smooth27720NegData s27720No11NegSum s27720HiW
  simp only [List.map, List.sum_cons, List.sum_nil]
  norm_num only
  simp only [↓reduceIte]
  ring

private theorem no11_pos_list_eq (r : ℕ) :
    (smooth27720PosData.map fun e =>
      if e.v11 = 0 then e.c * (2520 / e.d) * s27720LoW e * (r % e.d) else 0).sum =
    s27720No11PosSum r := by
  unfold smooth27720PosData s27720No11PosSum s27720LoW
  simp only [List.map, List.sum_cons, List.sum_nil, Nat.mod_one]
  norm_num only
  simp only [↓reduceIte]
  ring

private theorem has11_neg_list_eq (r : ℕ) :
    (smooth27720NegData.map fun e =>
      if e.v11 = 1 then e.c * (2520 / (e.d / 11)) * s27720HiW e * (r % (e.d / 11)) else 0).sum =
    s27720Has11NegSum r := by
  unfold smooth27720NegData s27720Has11NegSum s27720HiW
  simp only [List.map, List.sum_cons, List.sum_nil]
  norm_num only
  simp only [↓reduceIte, Nat.mod_one]
  ring

private theorem has11_pos_list_eq (r : ℕ) :
    (smooth27720PosData.map fun e =>
      if e.v11 = 1 then e.c * (2520 / (e.d / 11)) * s27720LoW e * (r % (e.d / 11)) else 0).sum =
    s27720Has11PosSum r := by
  unfold smooth27720PosData s27720Has11PosSum s27720LoW
  simp only [List.map, List.sum_cons, List.sum_nil]
  norm_num only
  simp only [↓reduceIte]
  ring

private theorem c11_neg_const :
    (smooth27720NegData.map fun e =>
      if e.v11 = 1 then e.c * (2520 / (e.d / 11)) * s27720HiW e else 0).sum = 828610309 := rfl

private theorem c11_pos_const :
    (smooth27720PosData.map fun e =>
      if e.v11 = 1 then e.c * (2520 / (e.d / 11)) * s27720LoW e else 0).sum = 507253550 := rfl

-- Exact integer identities for `A_3` and `H` prime coefficients.
private theorem a3_v2_pos : (smooth27720PosData.map fun e => e.c * (27720 / e.d) * e.v2).sum = 44508 := rfl
private theorem a3_v2_neg : (smooth27720NegData.map fun e => e.c * (27720 / e.d) * e.v2).sum = 81388 := rfl
private theorem a3_v3_pos : (smooth27720PosData.map fun e => e.c * (27720 / e.d) * e.v3).sum = 38073 := rfl
private theorem a3_v3_neg : (smooth27720NegData.map fun e => e.c * (27720 / e.d) * e.v3).sum = 57828 := rfl
private theorem a3_v5_pos : (smooth27720PosData.map fun e => e.c * (27720 / e.d) * e.v5).sum = 22328 := rfl
private theorem a3_v5_neg : (smooth27720NegData.map fun e => e.c * (27720 / e.d) * e.v5).sum = 31543 := rfl
private theorem a3_v7_pos : (smooth27720PosData.map fun e => e.c * (27720 / e.d) * e.v7).sum = 10796 := rfl
private theorem a3_v7_neg : (smooth27720NegData.map fun e => e.c * (27720 / e.d) * e.v7).sum = 18727 := rfl
private theorem a3_v11_pos : (smooth27720PosData.map fun e => e.c * (27720 / e.d) * e.v11).sum = 7766 := rfl
private theorem a3_v11_neg : (smooth27720NegData.map fun e => e.c * (27720 / e.d) * e.v11).sum = 11583 := rfl

private theorem h_v2_pos : (smooth27720PosData.map fun e => e.c * e.v2).sum = 65 := rfl
private theorem h_v2_neg : (smooth27720NegData.map fun e => e.c * e.v2).sum = 119 := rfl
private theorem h_v3_pos : (smooth27720PosData.map fun e => e.c * e.v3).sum = 65 := rfl
private theorem h_v3_neg : (smooth27720NegData.map fun e => e.c * e.v3).sum = 99 := rfl
private theorem h_v5_pos : (smooth27720PosData.map fun e => e.c * e.v5).sum = 34 := rfl
private theorem h_v5_neg : (smooth27720NegData.map fun e => e.c * e.v5).sum = 55 := rfl
private theorem h_v7_pos : (smooth27720PosData.map fun e => e.c * e.v7).sum = 29 := rfl
private theorem h_v7_neg : (smooth27720NegData.map fun e => e.c * e.v7).sum = 43 := rfl
private theorem h_v11_pos : (smooth27720PosData.map fun e => e.c * e.v11).sum = 22 := rfl
private theorem h_v11_neg : (smooth27720NegData.map fun e => e.c * e.v11).sum = 39 := rfl

/-- **Key Analytic Induction Step (`N ≥ 32768`)**:
`Real.log (smooth27720PosProd N) - Real.log (smooth27720NegProd N) ≤ 3 * (1046 / 1000) * (419 / 420) * N`. -/
theorem smooth27720_analytic_step {N : ℕ} (hN : 32768 ≤ N) :
    Real.log (smooth27720PosProd N : ℝ) - Real.log (smooth27720NegProd N : ℝ) ≤
      3 * (1046 / 1000 : ℝ) * (419 / 420 : ℝ) * (N : ℝ) := by
  have hN1 : 1 ≤ N := by omega
  have hN_R : (32768 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  -- Step 1: Unfold factorial product logs and apply the zero-MVT Stirling bounds.
  have hlogP : Real.log (smooth27720PosProd N : ℝ) =
      (smooth27720PosData.map fun e => (e.c : ℝ) * Real.log ((N / e.d).factorial : ℝ)).sum :=
    log_list_factorial_prod_eq smooth27720PosData N
  have hlogN : Real.log (smooth27720NegProd N : ℝ) =
      (smooth27720NegData.map fun e => (e.c : ℝ) * Real.log ((N / e.d).factorial : ℝ)).sum :=
    log_list_factorial_prod_eq smooth27720NegData N
  have hstP := list_pos_stirling_sum (L := smooth27720PosData) hN
    (fun e he => ⟨(smooth27720PosData_mem_spec he).1, (smooth27720PosData_mem_spec he).2.1⟩)
  have hstN := list_neg_stirling_sum (L := smooth27720NegData) hN
    (fun e he => ⟨(smooth27720NegData_mem_spec he).1, (smooth27720NegData_mem_spec he).2.1⟩)
  have htail_le :
      (smooth27720PosData.map fun e => ((13 * e.c * 10000 / (12 * (32768 / e.d)) + 1 : ℕ) : ℝ) / 10000).sum +
      (smooth27720NegData.map fun e => ((e.c * 10000 / (2 * (32768 / e.d)) + 1 : ℕ) : ℝ) / 10000).sum ≤
        (36 / 10 : ℝ) := by
    have h1 : (smooth27720PosData.map fun e => ((13 * e.c * 10000 / (12 * (32768 / e.d)) + 1 : ℕ) : ℝ) / 10000).sum =
        (((smooth27720PosData.map fun e => 13 * e.c * 10000 / (12 * (32768 / e.d)) + 1).sum : ℕ) : ℝ) / 10000 := by
      rw [← list_map_div_10000_sum, List.map_map]; rfl
    have h2 : (smooth27720NegData.map fun e => ((e.c * 10000 / (2 * (32768 / e.d)) + 1 : ℕ) : ℝ) / 10000).sum =
        (((smooth27720NegData.map fun e => e.c * 10000 / (2 * (32768 / e.d)) + 1).sum : ℕ) : ℝ) / 10000 := by
      rw [← list_map_div_10000_sum, List.map_map]; rfl
    rw [h1, h2, ← add_div, ← Nat.cast_add, smooth27720_tail_nat_sum]
    norm_num
  -- Step 2: Expand the exact Stirling main sums for pos and neg.
  have hexpP := list_stirling_main_expand smooth27720PosData hN1
    (fun e he => List.all_eq_true.mp smooth27720PosData_valid e he)
  have hexpN := list_stirling_main_expand smooth27720NegData hN1
    (fun e he => List.all_eq_true.mp smooth27720NegData_valid e he)
  rw [smooth27720Pos_sum_c_div, smooth27720Pos_sum_c,
      a3_v2_pos, a3_v3_pos, a3_v5_pos, a3_v7_pos, a3_v11_pos,
      h_v2_pos, h_v3_pos, h_v5_pos, h_v7_pos, h_v11_pos] at hexpP
  rw [smooth27720Neg_sum_c_div, smooth27720Neg_sum_c,
      a3_v2_neg, a3_v3_neg, a3_v5_neg, a3_v7_neg, a3_v11_neg,
      h_v2_neg, h_v3_neg, h_v5_neg, h_v7_neg, h_v11_neg] at hexpN
  -- Step 3: Bound the combined remainder sum via the two 2520-point `rfl` checks.
  have hremP := rem_list_pos_upper (L := smooth27720PosData) N
    (fun e he => List.all_eq_true.mp smooth27720PosData_valid e he)
    (fun e he => List.all_eq_true.mp smooth27720PosData_wsafe e he)
  have hremN := rem_list_neg_upper (L := smooth27720NegData) N
    (fun e he => List.all_eq_true.mp smooth27720NegData_valid e he)
    (fun e he => List.all_eq_true.mp smooth27720NegData_wsafe e he)
  rw [no11_pos_list_eq, has11_pos_list_eq, c11_pos_const] at hremP
  rw [no11_neg_list_eq, has11_neg_list_eq, c11_neg_const] at hremN
  have hno11_R : (s27720No11NegSum (N % 2520) : ℝ) - (s27720No11PosSum (N % 2520) : ℝ) ≤
      (2810677833 : ℝ) := by
    have hnat := s27720_no11_le (Nat.mod_lt N (by decide))
    have hR : (s27720No11NegSum (N % 2520) : ℝ) ≤ (2810677833 : ℝ) + (s27720No11PosSum (N % 2520) : ℝ) := by
      exact_mod_cast hnat
    linarith
  have hhas11_R : (s27720Has11NegSum ((N / 11) % 2520) : ℝ) - (s27720Has11PosSum ((N / 11) % 2520) : ℝ) ≤
      (1308119090 : ℝ) := by
    have hnat := s27720_has11_le (Nat.mod_lt (N / 11) (by decide))
    have hR : (s27720Has11NegSum ((N / 11) % 2520) : ℝ) ≤
        (1308119090 : ℝ) + (s27720Has11PosSum ((N / 11) % 2520) : ℝ) := by
      exact_mod_cast hnat
    linarith
  have hmod11_le : ((N % 11 : ℕ) : ℝ) ≤ 10 := by
    have : N % 11 ≤ 10 := Nat.le_pred_of_lt (Nat.mod_lt N (by decide))
    exact_mod_cast this
  have hrem_tot :
      (smooth27720PosData.map fun e => (e.c : ℝ) * (((N % e.d : ℕ) : ℝ) / (e.d : ℝ)) *
          (Real.log (e.d : ℝ) - 15 * Real.log 2)).sum -
      (smooth27720NegData.map fun e => (e.c : ℝ) * (((N % e.d : ℕ) : ℝ) / (e.d : ℝ)) *
          (Real.log (e.d : ℝ) - 15 * Real.log 2)).sum ≤
        (1762 / 10 : ℝ) := by
    have h1 : ((s27720No11NegSum (N % 2520) : ℝ) - (s27720No11PosSum (N % 2520) : ℝ)) / (2520 * 10000) ≤
        2810677833 / (2520 * 10000 : ℝ) :=
      div_le_div_of_nonneg_right hno11_R (by norm_num)
    have h2 : ((s27720Has11NegSum ((N / 11) % 2520) : ℝ) - (s27720Has11PosSum ((N / 11) % 2520) : ℝ)) /
          (2520 * 10000) ≤
        1308119090 / (2520 * 10000 : ℝ) :=
      div_le_div_of_nonneg_right hhas11_R (by norm_num)
    have h3 : (((N % 11 : ℕ) : ℝ) / 11) * ((828610309 : ℝ) - (507253550 : ℝ)) / (2520 * 10000) ≤
        (10 / 11 : ℝ) * ((828610309 : ℝ) - (507253550 : ℝ)) / (2520 * 10000) := by
      have hpos : (0 : ℝ) ≤ ((828610309 : ℝ) - (507253550 : ℝ)) / (2520 * 10000) := by norm_num
      nlinarith only [hmod11_le, hpos]
    have hnum : 2810677833 / (2520 * 10000 : ℝ) + 1308119090 / (2520 * 10000 : ℝ) +
        (10 / 11 : ℝ) * ((828610309 : ℝ) - (507253550 : ℝ)) / (2520 * 10000) ≤ (1762 / 10 : ℝ) := by
      norm_num
    linarith only [hremP, hremN, h1, h2, h3, hnum]
  -- Step 4: Bound `(g(N) - 27/2) * (log N - 15 log 2) - (27/2) * (15 log 2)` and `-27 * L_0`.
  have hg_le : ((smooth27720PosFloorSum N : ℝ) - (smooth27720NegFloorSum N : ℝ)) ≤ 27 := by
    have hnat := (smooth27720_floor_bounds N).2.1
    have hR : (smooth27720PosFloorSum N : ℝ) ≤ (smooth27720NegFloorSum N : ℝ) + 27 := by
      exact_mod_cast hnat
    linarith
  have hlogN_ge : 0 ≤ Real.log (N : ℝ) - 15 * Real.log 2 := by
    have h15 : 15 * Real.log 2 = Real.log (32768 : ℝ) := by
      rw [show (32768 : ℝ) = (2 : ℝ) ^ 15 by norm_num, Real.log_pow]; push_cast; ring
    rw [h15]
    exact sub_nonneg.mpr (Real.log_le_log (by norm_num) hN_R)
  have hlogN_ub : Real.log (N : ℝ) - 15 * Real.log 2 ≤ (N : ℝ) / 32768 - 1 := by
    have h15 : 15 * Real.log 2 = Real.log (32768 : ℝ) := by
      rw [show (32768 : ℝ) = (2 : ℝ) ^ 15 by norm_num, Real.log_pow]; push_cast; ring
    rw [h15, ← Real.log_div (ne_of_gt hN_pos) (by norm_num)]
    exact Real.log_le_sub_one_of_pos (by positivity)
  have hg_term :
      (((smooth27720PosFloorSum N : ℝ) - (smooth27720NegFloorSum N : ℝ)) - 27 / 2) *
        (Real.log (N : ℝ) - 15 * Real.log 2) ≤ (27 / 2 : ℝ) * ((N : ℝ) / 32768 - 1) := by
    have h1 : (((smooth27720PosFloorSum N : ℝ) - (smooth27720NegFloorSum N : ℝ)) - 27 / 2) *
        (Real.log (N : ℝ) - 15 * Real.log 2) ≤ (27 / 2 : ℝ) * (Real.log (N : ℝ) - 15 * Real.log 2) :=
      mul_le_mul_of_nonneg_right (by linarith) hlogN_ge
    linarith
  have hL0_gt : (Real.log 2 + Real.log 3) / 2 ≤ Real.log (2 * Real.pi) / 2 := by
    have h6 : Real.log 2 + Real.log 3 = Real.log (6 : ℝ) := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    rw [h6]
    exact div_le_div_of_nonneg_right (Real.log_le_log (by norm_num) (by linarith [Real.pi_gt_three]))
      (by norm_num)
  -- Step 5: Assemble the exact linear combination and close by `linarith`!
  set A3 : ℝ := (36880 * Real.log 2 + 19755 * Real.log 3 + 9215 * Real.log 5 +
      7931 * Real.log 7 + 3817 * Real.log 11) / 27720
  set Hc : ℝ := (54 * Real.log 2 + 34 * Real.log 3 + 21 * Real.log 5 +
      14 * Real.log 7 + 17 * Real.log 11) / 2
  have hA3_le : A3 ≤ (312710 / 100000 : ℝ) := by
    dsimp only [A3]
    linarith [Real.log_two_lt_d9, log_three_tight.2, log_five_tight.2, log_seven_tight.2,
      log_eleven_tight.2]
  have hHc_le : Hc ≤ (883 / 10 : ℝ) := by
    dsimp only [Hc]
    linarith [Real.log_two_lt_d9, log_three_tight.2, log_five_tight.2, log_seven_tight.2,
      log_eleven_tight.2]
  have hL0_lb : (8958 / 10000 : ℝ) ≤ Real.log (2 * Real.pi) / 2 := by
    linarith [hL0_gt, Real.log_two_gt_d9, log_three_tight.1]
  have h15log2_lb : (10397 / 1000 : ℝ) ≤ 15 * Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  -- Algebraic identity combining `hexpP - hexpN`:
  have hdiff_exact :
      (smooth27720PosData.map fun e => (e.c : ℝ) * (((N / e.d : ℕ) : ℝ) * Real.log ((N : ℝ) / (e.d : ℝ)) -
          (N : ℝ) / (e.d : ℝ) + Real.log ((N : ℝ) / (e.d : ℝ)) / 2 +
          Real.log (2 * Real.pi) / 2)).sum -
      (smooth27720NegData.map fun e => (e.c : ℝ) * (((N / e.d : ℕ) : ℝ) * Real.log ((N : ℝ) / (e.d : ℝ)) -
          (N : ℝ) / (e.d : ℝ) + Real.log ((N : ℝ) / (e.d : ℝ)) / 2 +
          Real.log (2 * Real.pi) / 2)).sum =
      A3 * (N : ℝ) + Hc - 27 * (Real.log (2 * Real.pi) / 2) - (27 / 2 : ℝ) * (15 * Real.log 2) +
      ((smooth27720PosData.map fun e => (e.c : ℝ) * (((N % e.d : ℕ) : ℝ) / (e.d : ℝ)) *
          (Real.log (e.d : ℝ) - 15 * Real.log 2)).sum -
       (smooth27720NegData.map fun e => (e.c : ℝ) * (((N % e.d : ℕ) : ℝ) / (e.d : ℝ)) *
          (Real.log (e.d : ℝ) - 15 * Real.log 2)).sum) +
      (((smooth27720PosFloorSum N : ℝ) - (smooth27720NegFloorSum N : ℝ)) - 27 / 2) *
        (Real.log (N : ℝ) - 15 * Real.log 2) := by
    rw [hexpP, hexpN]
    dsimp only [A3, Hc, smooth27720PosFloorSum, smooth27720NegFloorSum]
    push_cast
    ring
  have hmain_le :
      Real.log (smooth27720PosProd N : ℝ) - Real.log (smooth27720NegProd N : ℝ) ≤
        A3 * (N : ℝ) + (27 / 2 : ℝ) * ((N : ℝ) / 32768) + (883 / 10 : ℝ) -
          27 * (8958 / 10000 : ℝ) - (27 / 2 : ℝ) * (10397 / 1000 : ℝ) +
          (1762 / 10 : ℝ) + (36 / 10 : ℝ) - (27 / 2 : ℝ) := by
    linarith only [hlogP, hlogN, hstP, hstN, htail_le, hdiff_exact, hrem_tot, hg_term,
      hHc_le, hL0_lb, h15log2_lb]
  have hA3N : A3 * (N : ℝ) ≤ (312710 / 100000 : ℝ) * (N : ℝ) :=
    mul_le_mul_of_nonneg_right hA3_le (le_of_lt hN_pos)
  linarith only [hmain_le, hA3N, hN_R]

end AnalyticSmooth27720

/-!
## 3. Pure-Kernel `rfl` Finite Base Verification on `[1, 32767]`
-/

section Smooth27720BaseCheck

private def s27720StripPow (d : ℕ) : ℕ → ℕ → ℕ
  | 0, r => r
  | fuel + 1, r => if r % d == 0 then s27720StripPow d fuel (r / d) else r

private def s27720FindSmallDiv (m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => m
  | fuel + 1, d =>
      if d * d > m then m
      else if m % d == 0 then d
      else
        let d4 := d + 4
        if d4 * d4 > m then m
        else if m % d4 == 0 then d4
        else s27720FindSmallDiv m fuel (d + 6)

private def s27720StepFactorWithDiv (m d : ℕ) : ℕ :=
  if d < 2 || m ≤ d || m % d != 0 then m
  else
    let r := s27720StripPow d 15 m
    if r == 1 then d
    else if Nat.gcd d r == 1 then 1
    else m

private def s27720StepFactor (m : ℕ) : ℕ :=
  if m ≤ 1 then 1
  else if m % 2 == 0 then s27720StepFactorWithDiv m 2
  else if m % 3 == 0 then s27720StepFactorWithDiv m 3
  else if m % 5 == 0 then s27720StepFactorWithDiv m 5
  else s27720StepFactorWithDiv m (s27720FindSmallDiv m 30 7)

private def s27720FloorLog2Aux : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, n => if n < 2 then 0 else 1 + s27720FloorLog2Aux fuel (n / 2)

private def s27720LogBoundScaled (p : ℕ) : ℕ :=
  if p ≤ 1 then 0
  else
    let b := s27720FloorLog2Aux 16 p
    let a := 2 ^ b
    if p < 2 * a then
      let num := p - a
      let den := p + a
      b * 6932 + (20000 * num) / den + (7500 * num * num * num) / (den * den * den) + 2
    else
      10000 * p

private def s27720StepAdd (n : ℕ) : ℕ :=
  let sf := s27720StepFactor n
  if sf ≤ 1 then 0 else s27720LogBoundScaled sf

private def s27720BaseTree : ℕ → ℕ → ℕ → Option ℕ
  | 0, n, acc =>
      let acc' := acc + s27720StepAdd n
      if Nat.ble acc' (10460 * n) then some acc' else none
  | d + 1, lo, acc =>
      match s27720BaseTree d lo acc with
      | none => none
      | some mid => s27720BaseTree d (lo + 2 ^ d) mid

private def s27720BaseCheck (d lo acc expected : ℕ) : Bool :=
  match s27720BaseTree d lo acc with
  | some out => Nat.beq out expected
  | none => false

private theorem s27720StripPow_spec (d : ℕ) (fuel r : ℕ) :
    ∃ k : ℕ, d ^ k * s27720StripPow d fuel r = r := by
  induction fuel generalizing r with
  | zero => exact ⟨0, by simp [s27720StripPow]⟩
  | succ fuel ih =>
    unfold s27720StripPow
    by_cases h : r % d == 0
    · simp only [h, ↓reduceIte]
      have hdvd : d ∣ r := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h)
      obtain ⟨k, hk⟩ := ih (r / d)
      refine ⟨k + 1, ?_⟩
      calc d ^ (k + 1) * s27720StripPow d fuel (r / d)
          = d * (d ^ k * s27720StripPow d fuel (r / d)) := by rw [pow_succ']; ring
        _ = d * (r / d) := by rw [hk]
        _ = r := Nat.mul_div_cancel' hdvd
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      exact ⟨0, by simp⟩

private theorem s27720StripPow_pos_exp {d fuel m : ℕ} (hfuel : 1 ≤ fuel) (hdvd : d ∣ m) :
    ∃ k : ℕ, 1 ≤ k ∧ d ^ k * s27720StripPow d fuel m = m := by
  cases fuel with
  | zero => omega
  | succ fuel =>
    unfold s27720StripPow
    have hbeq : (m % d == 0) = true := beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hdvd)
    simp only [hbeq, ↓reduceIte]
    obtain ⟨k, hk⟩ := s27720StripPow_spec d fuel (m / d)
    refine ⟨k + 1, by omega, ?_⟩
    calc d ^ (k + 1) * s27720StripPow d fuel (m / d)
        = d * (d ^ k * s27720StripPow d fuel (m / d)) := by rw [pow_succ']; ring
      _ = d * (m / d) := by rw [hk]
      _ = m := Nat.mul_div_cancel' hdvd

private theorem lcmUpTo_dvd_s27720StepFactorWithDiv {m d : ℕ} (hm : 2 ≤ m) :
    lcmUpTo m ∣ s27720StepFactorWithDiv m d * lcmUpTo (m - 1) := by
  have hm_succ : m = (m - 1) + 1 := by omega
  have hlcm_eq : lcmUpTo m = Nat.lcm (lcmUpTo (m - 1)) m := by
    conv_lhs => rw [hm_succ]
    rw [lcmUpTo_succ, ← hm_succ]
  have htriv : lcmUpTo m ∣ m * lcmUpTo (m - 1) := by
    rw [hlcm_eq]; exact Nat.lcm_dvd (dvd_mul_left _ _) (dvd_mul_right _ _)
  unfold s27720StepFactorWithDiv
  by_cases hcond : (d < 2 || m ≤ d || m % d != 0) = true
  · simp only [hcond, ↓reduceIte]; exact htriv
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, not_or, not_lt, not_le,
      not_not] at hcond
    have hd2 : 2 ≤ d := hcond.1.1
    have hdm : d < m := hcond.1.2
    have hdvd : d ∣ m := Nat.dvd_of_mod_eq_zero hcond.2
    set r := s27720StripPow d 15 m with hr_def
    obtain ⟨k, hk1, hkr⟩ := s27720StripPow_pos_exp (d := d) (fuel := 15) (m := m) (by decide) hdvd
    rw [← hr_def] at hkr
    by_cases hr1 : (r == 1) = true
    · simp only [hr1, ↓reduceIte]
      have hr_eq : r = 1 := beq_iff_eq.mp hr1
      rw [hr_eq, mul_one] at hkr
      have hpow_pos : 1 ≤ d ^ (k - 1) := Nat.one_le_pow _ _ (by omega)
      have hpow_mul : d * d ^ (k - 1) = m := by
        rw [← pow_succ', show k - 1 + 1 = k by omega, hkr]
      have hpow_le : d ^ (k - 1) ≤ m - 1 := by
        have : d ^ (k - 1) < m := by nlinarith
        omega
      have hm_dvd : m ∣ d * lcmUpTo (m - 1) := by
        conv_lhs => rw [← hpow_mul]
        exact Nat.mul_dvd_mul_left d (dvd_lcmUpTo hpow_pos hpow_le)
      rw [hlcm_eq]; exact Nat.lcm_dvd (dvd_mul_left _ _) hm_dvd
    · simp only [hr1, Bool.false_eq_true, ↓reduceIte]
      have hr_ne1 : r ≠ 1 := fun h => hr1 (beq_iff_eq.mpr h)
      have hr_ne0 : r ≠ 0 := by intro h0; rw [h0, mul_zero] at hkr; omega
      have hr2 : 2 ≤ r := by omega
      by_cases hgcd : (Nat.gcd d r == 1) = true
      · simp only [hgcd, ↓reduceIte, one_mul]
        have hcop : Nat.Coprime d r := beq_iff_eq.mp hgcd
        have hcop_pow : Nat.Coprime (d ^ k) r := hcop.pow_left k
        have hdk2 : 2 ≤ d ^ k := by
          calc 2 ≤ d := hd2
            _ = d ^ 1 := (pow_one d).symm
            _ ≤ d ^ k := Nat.pow_le_pow_right (by omega) hk1
        have hdk_lt : d ^ k < m := by nlinarith
        have hr_lt : r < m := by nlinarith
        have hm_dvd : m ∣ lcmUpTo (m - 1) := by
          conv_lhs => rw [← hkr]
          exact hcop_pow.mul_dvd_of_dvd_of_dvd (dvd_lcmUpTo (by omega) (by omega))
            (dvd_lcmUpTo (by omega) (by omega))
        rw [hlcm_eq]; exact Nat.lcm_dvd dvd_rfl hm_dvd
      · simp only [hgcd, Bool.false_eq_true, ↓reduceIte]; exact htriv

private theorem lcmUpTo_dvd_s27720StepFactor (m : ℕ) (hm : 1 ≤ m) :
    lcmUpTo m ∣ s27720StepFactor m * lcmUpTo (m - 1) := by
  unfold s27720StepFactor
  by_cases hm1 : m ≤ 1
  · simp only [hm1, ↓reduceIte, one_mul]
    have : m = 1 := by omega
    subst this; simp [lcmUpTo_one, lcmUpTo_zero]
  · simp only [hm1, ↓reduceIte]
    have hm2 : 2 ≤ m := by omega
    split_ifs <;> exact lcmUpTo_dvd_s27720StepFactorWithDiv hm2

private theorem s27720StepFactor_pos (m : ℕ) : 1 ≤ s27720StepFactor m := by
  have hwd : ∀ d, 2 ≤ m → 1 ≤ s27720StepFactorWithDiv m d := by
    intro d hm2
    dsimp only [s27720StepFactorWithDiv]
    split_ifs with h1
    · omega
    · simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, not_or, not_lt, not_le,
        not_not] at h1
      have hd2 : 2 ≤ d := h1.1.1
      omega
    · omega
    · omega
  unfold s27720StepFactor
  split_ifs with hm1
  · omega
  · exact hwd 2 (by omega)
  · exact hwd 3 (by omega)
  · exact hwd 5 (by omega)
  · exact hwd _ (by omega)

private theorem s27720FloorLog2Aux_pow_le (fuel n : ℕ) (hn : 1 ≤ n) :
    2 ^ s27720FloorLog2Aux fuel n ≤ n := by
  induction fuel generalizing n with
  | zero => simp [s27720FloorLog2Aux]; exact hn
  | succ fuel ih =>
    unfold s27720FloorLog2Aux
    split_ifs with hlt
    · simp; exact hn
    · have hrec := ih (n / 2) (by omega)
      rw [add_comm, pow_succ']; omega

private theorem scaled_log_le_s27720LogBoundScaled (p : ℕ) (hp : 1 ≤ p) :
    (10000 : ℝ) * Real.log (p : ℝ) ≤ (s27720LogBoundScaled p : ℝ) := by
  unfold s27720LogBoundScaled
  by_cases hp1 : p ≤ 1
  · simp only [hp1, ↓reduceIte]
    have : p = 1 := by omega
    subst this; simp
  · simp only [hp1, ↓reduceIte]
    set b := s27720FloorLog2Aux 16 p
    set a := 2 ^ b
    have ha_pos : 0 < a := pow_pos (by decide) b
    have ha_le : a ≤ p := s27720FloorLog2Aux_pow_le 16 p hp
    split_ifs with hlt
    · set num := p - a
      set den := p + a
      have ha_r : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha_pos
      have hp_r : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
      have hden_pos : (0 : ℝ) < (den : ℝ) := by dsimp only [den]; positivity
      have hnum_r : (num : ℝ) = (p : ℝ) - (a : ℝ) := Nat.cast_sub ha_le
      have hden_r : (den : ℝ) = (p : ℝ) + (a : ℝ) := Nat.cast_add p a
      set u : ℝ := (num : ℝ) / (den : ℝ)
      have hu0 : 0 ≤ u := by positivity
      have hu3 : u ≤ 1 / 3 := by
        dsimp only [u]; rw [div_le_div_iff₀ hden_pos (by norm_num), hnum_r, hden_r]
        have hlt_r : (p : ℝ) < 2 * (a : ℝ) := by exact_mod_cast hlt
        linarith
      have hrat : (1 + u) / (1 - u) = (p : ℝ) / (a : ℝ) := by
        dsimp only [u]; rw [hnum_r, hden_r]
        field_simp [show (p : ℝ) + (a : ℝ) ≠ 0 by linarith, ne_of_gt ha_r]; ring
      have hatanh := atanh_log_upper hu0 hu3
      rw [hrat, Real.log_div (ne_of_gt hp_r) (ne_of_gt ha_r)] at hatanh
      have hloga : Real.log (a : ℝ) = (b : ℝ) * Real.log 2 := by
        dsimp only [a]; push_cast; rw [Real.log_pow]
      have hlogp : Real.log (p : ℝ) ≤ (b : ℝ) * Real.log 2 + 2 * u + (3 / 4 : ℝ) * u ^ 3 := by
        linarith
      have h10000_log2 : (10000 : ℝ) * ((b : ℝ) * Real.log 2) ≤ ((b * 6932 : ℕ) : ℝ) := by
        push_cast; nlinarith [Real.log_two_lt_d9, Nat.cast_nonneg (α := ℝ) b]
      have h10000_u : (10000 : ℝ) * (2 * u) ≤ (((20000 * num) / den : ℕ) : ℝ) + 1 := by
        have hdiv := Nat.div_add_mod (20000 * num) den
        have hmod_lt : (20000 * num) % den < den := Nat.mod_lt _ (by omega)
        have hlt_nat : 20000 * num < ((20000 * num) / den + 1) * den := by nlinarith
        have hlt_r : (20000 : ℝ) * (num : ℝ) <
            ((((20000 * num) / den : ℕ) : ℝ) + 1) * (den : ℝ) := by exact_mod_cast hlt_nat
        dsimp only [u]
        rw [show (10000 : ℝ) * (2 * ((num : ℝ) / (den : ℝ))) = ((20000 : ℝ) * (num : ℝ)) / (den : ℝ) by ring,
          div_le_iff₀ hden_pos]
        linarith
      have h10000_u3 : (10000 : ℝ) * ((3 / 4 : ℝ) * u ^ 3) ≤
          (((7500 * num * num * num) / (den * den * den) : ℕ) : ℝ) + 1 := by
        have hden3_pos : 0 < den * den * den := by positivity
        have hdiv := Nat.div_add_mod (7500 * num * num * num) (den * den * den)
        have hmod_lt : (7500 * num * num * num) % (den * den * den) < den * den * den :=
          Nat.mod_lt _ hden3_pos
        have hlt_nat : 7500 * num * num * num <
            ((7500 * num * num * num) / (den * den * den) + 1) * (den * den * den) := by nlinarith
        have hlt_r : (7500 : ℝ) * (num : ℝ) ^ 3 <
            ((((7500 * num * num * num) / (den * den * den) : ℕ) : ℝ) + 1) * (den : ℝ) ^ 3 := by
          have hc : ((7500 * num * num * num : ℕ) : ℝ) <
              ((((7500 * num * num * num) / (den * den * den) : ℕ) : ℝ) + 1) *
                ((den * den * den : ℕ) : ℝ) := by exact_mod_cast hlt_nat
          push_cast at hc
          linarith [show (num : ℝ) * (num : ℝ) * (num : ℝ) = (num : ℝ) ^ 3 by ring,
                    show (den : ℝ) * (den : ℝ) * (den : ℝ) = (den : ℝ) ^ 3 by ring]
        dsimp only [u]
        rw [show (10000 : ℝ) * ((3 / 4 : ℝ) * ((num : ℝ) / (den : ℝ)) ^ 3) =
            ((7500 : ℝ) * (num : ℝ) ^ 3) / (den : ℝ) ^ 3 by ring,
          div_le_iff₀ (pow_pos hden_pos 3)]
        linarith
      push_cast at h10000_log2 ⊢
      linarith only [hlogp, h10000_log2, h10000_u, h10000_u3]
    · have hle : Real.log (p : ℝ) ≤ (p : ℝ) :=
        le_trans (Real.log_le_sub_one_of_pos (Nat.cast_pos.mpr (by omega))) (by linarith)
      push_cast; linarith only [hle]

private theorem scaled_log_lcmUpTo_le_sum_s27720StepAdd (N : ℕ) :
    (10000 : ℝ) * Real.log (lcmUpTo N : ℝ) ≤
      ((∑ k ∈ Finset.range (N + 1), s27720StepAdd k : ℕ) : ℝ) := by
  induction N with
  | zero => simp [lcmUpTo_zero]
  | succ N ih =>
    rw [Finset.sum_range_succ, Nat.cast_add]
    have hdvd := lcmUpTo_dvd_s27720StepFactor (N + 1) (by omega)
    have hle_nat : lcmUpTo (N + 1) ≤ s27720StepFactor (N + 1) * lcmUpTo N :=
      Nat.le_of_dvd (mul_pos (s27720StepFactor_pos _) (lcmUpTo_pos N)) hdvd
    have hle_r : (lcmUpTo (N + 1) : ℝ) ≤ (s27720StepFactor (N + 1) : ℝ) * (lcmUpTo N : ℝ) := by
      exact_mod_cast hle_nat
    have hlog := Real.log_le_log (Nat.cast_pos.mpr (lcmUpTo_pos (N + 1))) hle_r
    rw [Real.log_mul (ne_of_gt (Nat.cast_pos.mpr (s27720StepFactor_pos _)))
          (ne_of_gt (Nat.cast_pos.mpr (lcmUpTo_pos N)))] at hlog
    have hstep : (10000 : ℝ) * Real.log (s27720StepFactor (N + 1) : ℝ) ≤
        (s27720StepAdd (N + 1) : ℝ) := by
      unfold s27720StepAdd
      by_cases hsf1 : s27720StepFactor (N + 1) ≤ 1
      · simp only [hsf1, ↓reduceIte]
        have h1 : s27720StepFactor (N + 1) = 1 := le_antisymm hsf1 (s27720StepFactor_pos _)
        rw [h1]; simp
      · simp only [hsf1, ↓reduceIte]
        exact scaled_log_le_s27720LogBoundScaled _ (s27720StepFactor_pos _)
    linarith

private theorem s27720BaseTree_sound :
    ∀ (d lo acc out : ℕ), s27720BaseTree d lo acc = some out →
      out = acc + ∑ k ∈ Finset.range (2 ^ d), s27720StepAdd (lo + k) ∧
      ∀ k < 2 ^ d, acc + ∑ j ∈ Finset.range (k + 1), s27720StepAdd (lo + j) ≤ 10460 * (lo + k) := by
  intro d
  induction d with
  | zero =>
    intro lo acc out h
    dsimp only [s27720BaseTree] at h
    split_ifs at h with hle
    · injection h with hout
      refine ⟨by rw [← hout]; simp, fun k hk => ?_⟩
      have hk0 : k = 0 := by omega
      subst hk0
      simpa using Nat.ble_eq.mp hle
  | succ d ih =>
    intro lo acc out h
    unfold s27720BaseTree at h
    cases hleft : s27720BaseTree d lo acc with
    | none => rw [hleft] at h; cases h
    | some mid =>
      rw [hleft] at h
      obtain ⟨hmid_eq, hmid_le⟩ := ih lo acc mid hleft
      obtain ⟨hout_eq, hout_le⟩ := ih (lo + 2 ^ d) mid out h
      have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; omega
      constructor
      · rw [hout_eq, hmid_eq, add_assoc, hpow, Finset.sum_range_add]
        refine congrArg₂ (· + ·) rfl (congrArg₂ (· + ·) rfl ?_)
        exact Finset.sum_congr rfl fun k _ => by rw [add_assoc]
      · intro k hk
        by_cases hkl : k < 2 ^ d
        · exact hmid_le k hkl
        · set k' := k - 2 ^ d
          have hk' : k' < 2 ^ d := by omega
          have hk_eq : k + 1 = 2 ^ d + (k' + 1) := by omega
          have hlo_eq : lo + k = (lo + 2 ^ d) + k' := by omega
          rw [hk_eq, Finset.sum_range_add, ← add_assoc, ← hmid_eq, hlo_eq]
          have hcongr : ∑ j ∈ Finset.range (k' + 1), s27720StepAdd (lo + (2 ^ d + j)) =
              ∑ j ∈ Finset.range (k' + 1), s27720StepAdd (lo + 2 ^ d + j) :=
            Finset.sum_congr rfl fun j _ => by rw [add_assoc]
          rw [hcongr]
          exact hout_le k' hk'

private theorem s27720BaseCheck_sound {d lo acc expected : ℕ}
    (h : s27720BaseCheck d lo acc expected = true) :
    s27720BaseTree d lo acc = some expected := by
  unfold s27720BaseCheck at h
  cases htree : s27720BaseTree d lo acc with
  | none => rw [htree] at h; cases h
  | some out =>
    rw [htree] at h
    rw [Nat.beq_eq.mp h]

private theorem s27720_base_step {lo acc out : ℕ}
    (hprev : acc = ∑ k ∈ Finset.range lo, s27720StepAdd k ∧
      ∀ N < lo, ∑ j ∈ Finset.range (N + 1), s27720StepAdd j ≤ 10460 * N)
    (hchk : s27720BaseCheck 11 lo acc out = true) :
    out = ∑ k ∈ Finset.range (lo + 2048), s27720StepAdd k ∧
      ∀ N < lo + 2048, ∑ j ∈ Finset.range (N + 1), s27720StepAdd j ≤ 10460 * N := by
  obtain ⟨hout, hle⟩ := s27720BaseTree_sound 11 lo acc out (s27720BaseCheck_sound hchk)
  constructor
  · rw [Finset.sum_range_add, ← hprev.1]
    simpa using hout
  · intro N hN
    by_cases hlt : N < lo
    · exact hprev.2 N hlt
    · have hsplit : N + 1 = lo + (N - lo + 1) := by omega
      rw [hsplit, Finset.sum_range_add, ← hprev.1]
      simpa [show lo + (N - lo) = N by omega] using hle (N - lo) (by omega)

-- Sixteen depth-11 pure-kernel `rfl` slices covering `[0, 32768)`.
private theorem s27720_base_s0 : s27720BaseCheck 11 0 0 20404883 = true := rfl
private theorem s27720_base_s1 : s27720BaseCheck 11 2048 20404883 41066400 = true := rfl
private theorem s27720_base_s2 : s27720BaseCheck 11 4096 41066400 61458486 = true := rfl
private theorem s27720_base_s3 : s27720BaseCheck 11 6144 61458486 81775896 = true := rfl
private theorem s27720_base_s4 : s27720BaseCheck 11 8192 81775896 102500618 = true := rfl
private theorem s27720_base_s5 : s27720BaseCheck 11 10240 102500618 122729398 = true := rfl
private theorem s27720_base_s6 : s27720BaseCheck 11 12288 122729398 142904494 = true := rfl
private theorem s27720_base_s7 : s27720BaseCheck 11 14336 142904494 164103386 = true := rfl
private theorem s27720_base_s8 : s27720BaseCheck 11 16384 164103386 184687877 = true := rfl
private theorem s27720_base_s9 : s27720BaseCheck 11 18432 184687877 204751565 = true := rfl
private theorem s27720_base_s10 : s27720BaseCheck 11 20480 204751565 225254194 = true := rfl
private theorem s27720_base_s11 : s27720BaseCheck 11 22528 225254194 246277933 = true := rfl
private theorem s27720_base_s12 : s27720BaseCheck 11 24576 246277933 265973007 = true := rfl
private theorem s27720_base_s13 : s27720BaseCheck 11 26624 265973007 287121957 = true := rfl
private theorem s27720_base_s14 : s27720BaseCheck 11 28672 287121957 306778832 = true := rfl
private theorem s27720_base_s15 : s27720BaseCheck 11 30720 306778832 327410433 = true := rfl

/-- **Finite Base Case (`0 ≤ N < 32768`)**: verified by 16 depth-11 pure-kernel `rfl` slices. -/
theorem smooth27720_log_lcm_le_base {N : ℕ} (hN : N < 32768) :
    Real.log (lcmUpTo N : ℝ) ≤ (1046 / 1000 : ℝ) * (N : ℝ) := by
  have h0 : 0 = ∑ k ∈ Finset.range 0, s27720StepAdd k ∧
      ∀ n < 0, ∑ j ∈ Finset.range (n + 1), s27720StepAdd j ≤ 10460 * n :=
    ⟨by simp, fun _ hn => by omega⟩
  have h1 := s27720_base_step h0 s27720_base_s0
  have h2 := s27720_base_step h1 s27720_base_s1
  have h3 := s27720_base_step h2 s27720_base_s2
  have h4 := s27720_base_step h3 s27720_base_s3
  have h5 := s27720_base_step h4 s27720_base_s4
  have h6 := s27720_base_step h5 s27720_base_s5
  have h7 := s27720_base_step h6 s27720_base_s6
  have h8 := s27720_base_step h7 s27720_base_s7
  have h9 := s27720_base_step h8 s27720_base_s8
  have h10 := s27720_base_step h9 s27720_base_s9
  have h11 := s27720_base_step h10 s27720_base_s10
  have h12 := s27720_base_step h11 s27720_base_s11
  have h13 := s27720_base_step h12 s27720_base_s12
  have h14 := s27720_base_step h13 s27720_base_s13
  have h15 := s27720_base_step h14 s27720_base_s14
  have h16 := s27720_base_step h15 s27720_base_s15
  have hbound : ∑ j ∈ Finset.range (N + 1), s27720StepAdd j ≤ 10460 * N := h16.2 N hN
  have hlog := scaled_log_lcmUpTo_le_sum_s27720StepAdd N
  have hboundR : ((∑ j ∈ Finset.range (N + 1), s27720StepAdd j : ℕ) : ℝ) ≤ (10460 : ℝ) * (N : ℝ) := by
    exact_mod_cast hbound
  linarith

end Smooth27720BaseCheck

/-!
## 4. Main Unconditional Smooth-27720 Chebyshev Theorems (`α = 1046 / 1000`)
-/

section MainSmooth27720

/-- **Unconditional Zero-PNT Smooth-27720 Logarithmic LCM Bound**:
for every `N ≥ 1`, `Real.log (lcmUpTo N : ℝ) ≤ (1046 / 1000 : ℝ) * N`. -/
theorem smooth27720_log_lcm_le (N : ℕ) (hN : 1 ≤ N) :
    Real.log (lcmUpTo N : ℝ) ≤ (1046 / 1000 : ℝ) * (N : ℝ) := by
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    by_cases hsmall : N < 32768
    · exact smooth27720_log_lcm_le_base hsmall
    · push Not at hsmall
      have h420_pos : 1 ≤ N / 420 := by omega
      have h420_lt : N / 420 < N := Nat.div_lt_self (by omega) (by decide)
      have hih := ih (N / 420) h420_lt h420_pos
      have hdiv := three_mul_log_lcmUpTo_le_smooth27720 N
      have han := smooth27720_analytic_step hsmall
      have h420_le : ((N / 420 : ℕ) : ℝ) ≤ (N : ℝ) / 420 := by
        rw [le_div_iff₀ (by norm_num)]
        exact_mod_cast Nat.div_mul_le_self N 420
      linarith

/-- **Unconditional Zero-PNT Smooth-27720 Exponential LCM Bound**:
for every `N ≥ 1`, `(((Finset.Icc 1 N).lcm id : ℕ) : ℝ) ≤ Real.exp ((1046 / 1000 : ℝ) * N)`. -/
theorem smooth27720_lcm_le_exp (N : ℕ) (hN : 1 ≤ N) :
    (((Finset.Icc 1 N).lcm id : ℕ) : ℝ) ≤ Real.exp ((1046 / 1000 : ℝ) * (N : ℝ)) := by
  change (lcmUpTo N : ℝ) ≤ Real.exp ((1046 / 1000 : ℝ) * (N : ℝ))
  have hpos : (0 : ℝ) < (lcmUpTo N : ℝ) := Nat.cast_pos.mpr (lcmUpTo_pos N)
  rw [← Real.exp_log hpos]
  exact Real.exp_le_exp.mpr (smooth27720_log_lcm_le N hN)

end MainSmooth27720

end
