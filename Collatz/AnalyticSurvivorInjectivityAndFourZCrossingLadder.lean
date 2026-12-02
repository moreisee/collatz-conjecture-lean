module

public import Collatz.Core
public import Collatz.Terras
public import Collatz.Coalescence

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Analytic `S_K` Injectivity (`K ≤ 31`), `4ℤ` Crossing Ladder (`K ≤ 109`), & `d = +4..+16` Witnesses

This module proves the analytic survivor-injectivity, `Δo = 0` separation, and `4ℤ` crossing
ladder theorems across compressed Collatz orbits (`compStep`, `compIter`, `compOddCount`,
`compConst`) using strictly elementary `ℕ` arithmetic and standard Lean foundations
(`propext`, `Quot.sound`):

1. **§1 Analytic `Δo = 0` Separation Theorem (`[GM1]`) & `S_2 = {3 mod 4}` (`4 ∣ d`)**:
   - Exact forward recurrences for `compOddCount` and `compConst`, plus the linear Terras
     drift bound `2 * compConst t n ≤ compOddCount t n * 3 ^ compOddCount t n` and
     `2 * compConst t n < 2^t * 3^(compOddCount t n)` for all `IsCoeffSurv t n` (`t ≥ 1`).
   - Unconditional `Δo = 0` separation theorem (`surv_deltaO_eq_zero_of_ge_pow_two`):
     for ALL `t ≥ 1`, `off ≥ 2^t`, and `r₁, r₂ < 2^t` with `IsCoeffSurv t (off + r₂)`,
     `compOddCount t (off + r₂) < compOddCount t (off + r₁)` forces
     `compIter t (off + r₂) < compIter t (off + r₁)` (so equal outputs at step `t` force `Δo = 0`).
   - Unconditional characterization `IsCoeffSurv 2 r ↔ r % 4 = 3` (and `2 ≤ r` two-step non-drop
     characterization `r % 4 = 3`), forcing `4 ∣ (b - a)` (`b - a ≥ 4`) for any two distinct
     survivors `a < b` at depth `K ≥ 2`.

2. **§2 Analytic Envelope Proving Global `S_K` Injectivity (`1 ≤ K ≤ 31`) & `4ℤ` Crossing Ladder (`K ≤ 109`)**:
   - Elementary `ℕ` telescoping bounds `3^o - 2^o ≤ compConst K n ≤ upperConst K o` for any
     `IsCoeffSurv K n` (`K ≤ 128`), yielding `(b - a) * 3^o ≤ envNum K o` on every `Δo = 0` merger.
   - Monotonicity lift along fixed even-step budget `u = K - o`: checking the single top slice
     `K = Kmax` via `checkEnvTopSlice` unconditionally proves `envNum K o < D * 3^o` for ALL
     `2 ≤ K ≤ Kmax` and ALL surviving `o` (`2^K ≤ 3^o`), establishing:
     * `surv_global_injective_all_1_to_31`: unconditional global injectivity on `S_K` across ALL
       `1 ≤ K ≤ 31` (`2^{31}` residues) and ALL `off ≥ 2^K` (plus `2^K * q + r` corollary).
     * `surv_no_diff_ge_8_le_57`: `b - a = 4` (`d ≥ 8` impossible) for ALL `2 ≤ K ≤ 57`.
     * `surv_no_diff_ge_12_le_84`: `b - a ∈ {4, 8}` (`d ≥ 12` impossible) for ALL `2 ≤ K ≤ 84`.
     * `surv_no_diff_ge_16_le_109`: `b - a ∈ {4, 8, 12}` (`d ≥ 16` impossible) for ALL `2 ≤ K ≤ 109`
       (and `b - a < 18` for ALL `2 ≤ K ≤ 120`), alongside exact crossing threshold witnesses at
       `K = 32` (`d ≥ 4`), `K = 58` (`d ≥ 8`), `K = 85` (`d ≥ 12`), and `K = 110` (`d ≥ 16`).

3. **§3 Certified Explicit `d = +4, +8, +12, +16` `S_K` Self-Collision Witnesses**:
   - Linear `O(K)` kernel trajectory verifier certifying both `IsCoeffSurv K` and non-dropping
     (`∀ t ≤ K, n ≤ compIter t n`) for the full `{4, 8, 12, 16}` witness quartet:
     * `d = +4` (`K = 43, o = 28`): `(9534459, 9534463) ↦ 24797141`
     * `d = +8` (`K = 67, o = 43`): `(143295685806159055079, +8) ↦ 318740580149919550166`
     * `d = +12` (`K = 94, o = 61`): `(2395435434099759426724095835, +12) ↦ 15380179885913945669754937100`
     * `d = +16` (`K = 119, o = 76`): `(28902872408205883882443300800295215, +16)`.

4. **§4 Master Capstone**: `analytic_survivor_injectivity_and_four_z_crossing_ladder_master`.
-/

@[expose] public section

namespace AnalyticSurvivorInjectivityAndFourZCrossingLadder

open scoped BigOperators

/-!
## §1. Analytic `Δo = 0` Separation Theorem & `S_2 = {3 mod 4}` (`4 ∣ d`)
-/

section DeltaOZeroAndModFour

/-- Exact Terras coefficient survival predicate up to horizon `K`:
`2^t ≤ 3^(compOddCount t r)` for every `1 ≤ t ≤ K`. -/
def IsCoeffSurv (K r : ℕ) : Prop :=
  ∀ t : ℕ, 1 ≤ t → t ≤ K → 2 ^ t ≤ 3 ^ compOddCount t r

private theorem oddCount_step_even {k n : ℕ} (h : n % 2 = 0) :
    compOddCount (k + 1) n = compOddCount k (compStep n) := by
  simp [compOddCount, h]

private theorem oddCount_step_odd {k n : ℕ} (h : n % 2 ≠ 0) :
    compOddCount (k + 1) n = 1 + compOddCount k (compStep n) := by
  simp [compOddCount, h]

/-- Forward recurrence for `compOddCount` along a trajectory. -/
theorem compOddCount_succ_forward (k n : ℕ) :
    compOddCount (k + 1) n = compOddCount k n + (if compIter k n % 2 = 0 then 0 else 1) := by
  induction k generalizing n with
  | zero =>
      by_cases hn : n % 2 = 0
      · simp [compOddCount, compIter_zero, hn]
      · simp [compOddCount, compIter_zero, hn]
  | succ k ih =>
      by_cases hn : n % 2 = 0
      · rw [oddCount_step_even hn, oddCount_step_even hn, ih (compStep n), compIter_succ]
      · rw [oddCount_step_odd hn, oddCount_step_odd hn, ih (compStep n), compIter_succ]; omega

/-- Forward recurrence for `compConst` along a trajectory:
an even step leaves `compConst` unchanged, while an odd step maps `c ↦ 3 * c + 2^k`. -/
theorem compConst_succ_forward (k n : ℕ) :
    compConst (k + 1) n =
      if compIter k n % 2 = 0 then compConst k n else 3 * compConst k n + 2 ^ k := by
  induction k generalizing n with
  | zero =>
      by_cases hn : n % 2 = 0
      · simp [compConst, compIter_zero, hn]
      · simp [compConst, compOddCount, compIter_zero, hn]
  | succ k ih =>
      by_cases hn : n % 2 = 0
      · have hc1 : compConst (k + 2) n = 2 * compConst (k + 1) (compStep n) := by
          simp [compConst, hn]
        have hc0 : compConst (k + 1) n = 2 * compConst k (compStep n) := by
          simp [compConst, hn]
        rw [hc1, hc0, ih (compStep n), compIter_succ]
        split_ifs with he
        · rfl
        · rw [pow_succ']; ring
      · have hc1 : compConst (k + 2) n =
            3 ^ compOddCount (k + 1) (compStep n) + 2 * compConst (k + 1) (compStep n) := by
          simp [compConst, hn]
        have hc0 : compConst (k + 1) n =
            3 ^ compOddCount k (compStep n) + 2 * compConst k (compStep n) := by
          simp [compConst, hn]
        rw [hc1, hc0, ih (compStep n), compOddCount_succ_forward k (compStep n), compIter_succ]
        split_ifs with he
        · simp
        · rw [pow_add, pow_one, pow_succ']; ring

/-- Linear drift upper bound on surviving prefixes:
whenever `IsCoeffSurv K n`, `2 * compConst K n ≤ compOddCount K n * 3 ^ compOddCount K n`. -/
theorem coeffSurv_compConst_le_mul (K n : ℕ) (hs : IsCoeffSurv K n) :
    2 * compConst K n ≤ compOddCount K n * 3 ^ compOddCount K n := by
  induction K with
  | zero => simp [compConst, compOddCount]
  | succ k ih =>
      have hk : IsCoeffSurv k n := fun j hj1 hjle => hs j hj1 (by omega)
      have ihk := ih hk
      rw [compConst_succ_forward, compOddCount_succ_forward]
      by_cases he : compIter k n % 2 = 0
      · simp only [he, ↓reduceIte, add_zero]; exact ihk
      · simp only [he, ↓reduceIte]
        have hpow : 2 ^ k ≤ 3 ^ compOddCount k n := by
          cases k with
          | zero => simp [compOddCount]
          | succ k' => exact hs (k' + 1) (by omega) (by omega)
        have h3mul : 3 ^ (compOddCount k n + 1) = 3 * 3 ^ compOddCount k n := pow_succ' 3 _
        have hstep1 : 2 * (3 * compConst k n + 2 ^ k) =
            3 * (2 * compConst k n) + 2 * 2 ^ k := by ring
        have hstep2 : 3 * (2 * compConst k n) ≤
            compOddCount k n * 3 ^ (compOddCount k n + 1) := by
          rw [h3mul]
          calc 3 * (2 * compConst k n) ≤ 3 * (compOddCount k n * 3 ^ compOddCount k n) :=
                Nat.mul_le_mul_left 3 ihk
            _ = compOddCount k n * (3 * 3 ^ compOddCount k n) := by ring
        have hstep3 : 2 * 2 ^ k ≤ 3 ^ (compOddCount k n + 1) := by
          rw [h3mul]; omega
        rw [hstep1, add_mul, one_mul]
        omega

private theorem nat_lt_two_pow (t : ℕ) : t < 2 ^ t := by
  induction t with
  | zero => simp
  | succ t ih => rw [pow_succ']; omega

/-- Strict sub-half drift bound for any `t ≥ 1` survivor:
`2 * compConst t n < 2 ^ t * 3 ^ compOddCount t n`. -/
theorem coeffSurv_two_mul_compConst_lt_pow_mul {t n : ℕ} (_ht : 1 ≤ t) (hs : IsCoeffSurv t n) :
    2 * compConst t n < 2 ^ t * 3 ^ compOddCount t n := by
  have h1 := coeffSurv_compConst_le_mul t n hs
  have hle : compOddCount t n ≤ t := compOddCount_le t n
  have hlt : t < 2 ^ t := nat_lt_two_pow t
  have h3pos : 0 < 3 ^ compOddCount t n := by positivity
  have h2 : compOddCount t n * 3 ^ compOddCount t n < 2 ^ t * 3 ^ compOddCount t n :=
    Nat.mul_lt_mul_of_pos_right (lt_of_le_of_lt hle hlt) h3pos
  exact lt_of_le_of_lt h1 h2

/-- **Analytic `Δo = 0` Separation Theorem (`[GM1]`)**:
For ALL `t ≥ 1`, ALL `off ≥ 2^t`, and ALL `r₁, r₂ < 2^t` with `IsCoeffSurv t (off + r₂)`,
`compOddCount t (off + r₂) < compOddCount t (off + r₁)` unconditionally implies
`compIter t (off + r₂) < compIter t (off + r₁)`. -/
theorem surv_deltaO_eq_zero_of_ge_pow_two {t off r₁ r₂ : ℕ}
    (ht : 1 ≤ t) (hoff : 2 ^ t ≤ off) (_hr₁ : r₁ < 2 ^ t) (hr₂ : r₂ < 2 ^ t)
    (hs₂ : IsCoeffSurv t (off + r₂))
    (ho : compOddCount t (off + r₂) < compOddCount t (off + r₁)) :
    compIter t (off + r₂) < compIter t (off + r₁) := by
  set o₁ := compOddCount t (off + r₁)
  set o₂ := compOddCount t (off + r₂)
  have haff₁ := comp_affine t (off + r₁)
  have haff₂ := comp_affine t (off + r₂)
  change 2 ^ t * compIter t (off + r₁) = 3 ^ o₁ * (off + r₁) + compConst t (off + r₁) at haff₁
  change 2 ^ t * compIter t (off + r₂) = 3 ^ o₂ * (off + r₂) + compConst t (off + r₂) at haff₂
  have h3le : 3 * 3 ^ o₂ ≤ 3 ^ o₁ := by
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by decide) ho
  have hlhs : 6 * (3 ^ o₂ * off) ≤ 2 * (2 ^ t * compIter t (off + r₁)) := by
    have hmul : 6 * (3 ^ o₂ * off) = 2 * ((3 * 3 ^ o₂) * off) := by ring
    have hmul2 : (3 * 3 ^ o₂) * off ≤ 3 ^ o₁ * (off + r₁) :=
      Nat.mul_le_mul h3le (by omega)
    omega
  have hc₂ := coeffSurv_two_mul_compConst_lt_pow_mul ht hs₂
  change 2 * compConst t (off + r₂) < 2 ^ t * 3 ^ o₂ at hc₂
  have hr₂_mul : 2 * (3 ^ o₂ * r₂) < 2 * (3 ^ o₂ * 2 ^ t) :=
    Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left hr₂ (by positivity)) (by decide)
  have hrhs : 2 * (2 ^ t * compIter t (off + r₂)) < 3 ^ o₂ * (2 * off + 3 * 2 ^ t) := by
    have hdist : 2 * (3 ^ o₂ * (off + r₂) + compConst t (off + r₂)) =
        2 * (3 ^ o₂ * off) + 2 * (3 ^ o₂ * r₂) + 2 * compConst t (off + r₂) := by ring
    have hrhs_eq : 3 ^ o₂ * (2 * off + 3 * 2 ^ t) =
        2 * (3 ^ o₂ * off) + 2 * (3 ^ o₂ * 2 ^ t) + 2 ^ t * 3 ^ o₂ := by ring
    rw [haff₂, hdist, hrhs_eq]
    omega
  have hcmp : 3 ^ o₂ * (2 * off + 3 * 2 ^ t) < 6 * (3 ^ o₂ * off) := by
    have h4 : 2 * off + 3 * 2 ^ t < 6 * off := by omega
    have hpos : 0 < 3 ^ o₂ := by positivity
    have hmul := Nat.mul_lt_mul_of_pos_left h4 hpos
    have hrw : 3 ^ o₂ * (6 * off) = 6 * (3 ^ o₂ * off) := by ring
    rwa [hrw] at hmul
  have hstrict : 2 * (2 ^ t * compIter t (off + r₂)) < 2 * (2 ^ t * compIter t (off + r₁)) :=
    lt_of_lt_of_le (lt_trans hrhs hcmp) hlhs
  exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_mul_lt_mul_left hstrict)

/-- Equal compressed output at step `t` for `off ≥ 2^t` survivors forces `compOddCount` equality (`Δo = 0`). -/
theorem surv_compIter_eq_forces_deltaO_zero {t off r₁ r₂ : ℕ}
    (ht : 1 ≤ t) (hoff : 2 ^ t ≤ off) (hr₁ : r₁ < 2 ^ t) (hr₂ : r₂ < 2 ^ t)
    (hs₁ : IsCoeffSurv t (off + r₁)) (hs₂ : IsCoeffSurv t (off + r₂))
    (heq : compIter t (off + r₁) = compIter t (off + r₂)) :
    compOddCount t (off + r₁) = compOddCount t (off + r₂) := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := surv_deltaO_eq_zero_of_ge_pow_two ht hoff hr₂ hr₁ hs₁ hlt
    omega
  · have := surv_deltaO_eq_zero_of_ge_pow_two ht hoff hr₁ hr₂ hs₂ hgt
    omega

/-- Congruence specialization of `IsCoeffSurv`: adding any multiple of `2^K` preserves `IsCoeffSurv K`. -/
theorem isCoeffSurv_add_two_pow_mul (K r q : ℕ) :
    IsCoeffSurv K (2 ^ K * q + r) ↔ IsCoeffSurv K r := by
  have hmod : ∀ t : ℕ, 1 ≤ t → t ≤ K → compOddCount t (2 ^ K * q + r) = compOddCount t r := by
    intro t _ htK
    have hpow : 2 ^ K * q + r = 2 ^ t * (2 ^ (K - t) * q) + r := by
      conv_lhs => rw [show K = t + (K - t) by omega, pow_add]
      ring
    rw [hpow, compOddCount_add_two_pow_mul]
  constructor
  · intro h t ht1 htK
    rw [← hmod t ht1 htK]; exact h t ht1 htK
  · intro h t ht1 htK
    rw [hmod t ht1 htK]; exact h t ht1 htK

/-- **Universal `S_2 = {3 mod 4}` Theorem**: `IsCoeffSurv 2 r` holds if and only if `r % 4 = 3`. -/
theorem coeffSurv_two_iff_mod_four (r : ℕ) : IsCoeffSurv 2 r ↔ r % 4 = 3 := by
  have hc1 : compOddCount 1 r = compOddCount 1 (r % 4) := by
    have hpow : r = 4 * (r / 4) + r % 4 := by omega
    conv_lhs => rw [hpow]
    have h2 : 4 * (r / 4) + r % 4 = 2 ^ 1 * (2 * (r / 4)) + r % 4 := by ring
    rw [h2, compOddCount_add_two_pow_mul]
  have hc2 : compOddCount 2 r = compOddCount 2 (r % 4) := by
    have hpow : r = 2 ^ 2 * (r / 4) + r % 4 := by omega
    conv_lhs => rw [hpow]
    rw [compOddCount_add_two_pow_mul]
  have hm : r % 4 = 0 ∨ r % 4 = 1 ∨ r % 4 = 2 ∨ r % 4 = 3 := by omega
  rcases hm with h0 | h1 | h2 | h3
  · constructor
    · intro hs
      have hbad := hs 1 le_rfl (by omega)
      rw [hc1, h0] at hbad
      exact False.elim ((by decide : ¬ 2 ^ 1 ≤ 3 ^ compOddCount 1 0) hbad)
    · omega
  · constructor
    · intro hs
      have hbad := hs 2 (by omega) le_rfl
      rw [hc2, h1] at hbad
      exact False.elim ((by decide : ¬ 2 ^ 2 ≤ 3 ^ compOddCount 2 1) hbad)
    · omega
  · constructor
    · intro hs
      have hbad := hs 1 le_rfl (by omega)
      rw [hc1, h2] at hbad
      exact False.elim ((by decide : ¬ 2 ^ 1 ≤ 3 ^ compOddCount 1 2) hbad)
    · omega
  · constructor
    · intro _; exact h3
    · intro _ t ht1 ht2
      have ht : t = 1 ∨ t = 2 := by omega
      rcases ht with rfl | rfl
      · rw [hc1, h3]; decide
      · rw [hc2, h3]; decide

/-- Explicit two-step non-dropping characterization for `r ≥ 2`: `r ≤ compIter 1 r ∧ r ≤ compIter 2 r ↔ r % 4 = 3`. -/
theorem two_step_nonDrop_ge_two_iff_mod_four {r : ℕ} (hr : 2 ≤ r) :
    (r ≤ compIter 1 r ∧ r ≤ compIter 2 r) ↔ r % 4 = 3 := by
  have hone : ∀ n : ℕ, compIter 1 n = compStep n := fun n => by
    rw [compIter_succ, compIter_zero]
  have hm : r % 4 = 0 ∨ r % 4 = 1 ∨ r % 4 = 2 ∨ r % 4 = 3 := by omega
  rcases hm with h0 | h1 | h2 | h3
  · constructor
    · intro ⟨hc1, _⟩
      have hev : r % 2 = 0 := by omega
      rw [hone, compStep_even hev] at hc1
      omega
    · omega
  · constructor
    · intro ⟨_, hc2⟩
      have hodd : r % 2 = 1 := by omega
      have hs1 : compStep r = (3 * r + 1) / 2 := compStep_odd hodd
      have hev2 : ((3 * r + 1) / 2) % 2 = 0 := by omega
      have hs2 : compIter 2 r = ((3 * r + 1) / 2) / 2 := by
        rw [compIter_succ, hone, hs1, compStep_even hev2]
      rw [hs2] at hc2
      omega
    · omega
  · constructor
    · intro ⟨hc1, _⟩
      have hev : r % 2 = 0 := by omega
      rw [hone, compStep_even hev] at hc1
      omega
    · omega
  · refine ⟨fun _ => h3, fun _ => ?_⟩
    have hodd1 : r % 2 = 1 := by omega
    have hs1 : compStep r = (3 * r + 1) / 2 := compStep_odd hodd1
    have hodd2 : ((3 * r + 1) / 2) % 2 = 1 := by omega
    have hs2 : compIter 2 r = (3 * ((3 * r + 1) / 2) + 1) / 2 := by
      rw [compIter_succ, hone, hs1, compStep_odd hodd2]
    rw [hone, hs1, hs2]
    omega

/-- Any two distinct survivors `a < b` at horizon `K ≥ 2` satisfy `4 ≤ b - a` and `4 ∣ (b - a)`. -/
theorem coeffSurv_two_diff_four_dvd {K a b : ℕ} (hK : 2 ≤ K)
    (hsa : IsCoeffSurv K a) (hsb : IsCoeffSurv K b) (hab : a < b) :
    4 ≤ b - a ∧ (b - a) % 4 = 0 := by
  have ha2 : IsCoeffSurv 2 a := fun t ht1 ht2 => hsa t ht1 (by omega)
  have hb2 : IsCoeffSurv 2 b := fun t ht1 ht2 => hsb t ht1 (by omega)
  have hma : a % 4 = 3 := (coeffSurv_two_iff_mod_four a).mp ha2
  have hmb : b % 4 = 3 := (coeffSurv_two_iff_mod_four b).mp hb2
  omega

end DeltaOZeroAndModFour

/-!
## §2. Analytic Envelope (`1 ≤ K ≤ 31` Global `S_K` Injectivity & `4ℤ` Ladder Through `K = 109`)
-/

section AnalyticEnvelopeAndCrossingLadder

/-- Fast `8`-bit binary exponentiation matching `b ^ e` for all `e < 256` with recursion depth `8`. -/
def fastPowAux : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | d + 1, e, cur, acc =>
      let acc' := if e % 2 == 1 then acc * cur else acc
      fastPowAux d (e / 2) (cur * cur) acc'

/-- Fast `8`-bit binary power `b ^ e` (`e < 256`). -/
def fastPow (b e : ℕ) : ℕ := fastPowAux 8 e b 1

private theorem fastPowAux_spec (d e cur acc : ℕ) (he : e < 2 ^ d) :
    fastPowAux d e cur acc = acc * cur ^ e := by
  induction d generalizing e cur acc with
  | zero =>
      have he0 : e = 0 := by simpa using he
      subst he0; simp [fastPowAux]
  | succ d ih =>
      have hdiv : e / 2 < 2 ^ d := by rw [pow_succ'] at he; omega
      dsimp only [fastPowAux]
      by_cases hodd : e % 2 = 1
      · have hbo : (e % 2 == 1) = true := beq_iff_eq.mpr hodd
        simp only [hbo, ↓reduceIte]
        rw [ih (e / 2) (cur * cur) (acc * cur) hdiv]
        have heq : e = 2 * (e / 2) + 1 := by omega
        calc acc * cur * (cur * cur) ^ (e / 2)
            = acc * cur * (cur ^ 2) ^ (e / 2) := by ring
          _ = acc * cur * cur ^ (2 * (e / 2)) := by rw [← pow_mul]
          _ = acc * cur ^ (2 * (e / 2) + 1) := by rw [pow_succ']; ring
          _ = acc * cur ^ e := by rw [← heq]
      · have hbo : (e % 2 == 1) = false := beq_false_of_ne hodd
        simp only [hbo, Bool.false_eq_true, ↓reduceIte]
        rw [ih (e / 2) (cur * cur) acc hdiv]
        have heq : e = 2 * (e / 2) := by omega
        calc acc * (cur * cur) ^ (e / 2)
            = acc * (cur ^ 2) ^ (e / 2) := by ring
          _ = acc * cur ^ (2 * (e / 2)) := by rw [← pow_mul]
          _ = acc * cur ^ e := by rw [← heq]

private theorem fastPow_eq (b e : ℕ) (he : e < 256) : fastPow b e = b ^ e := by
  unfold fastPow
  rw [fastPowAux_spec 8 e b 1 he, one_mul]

/-- Binary-search `8`-bit evaluator returning `⌊log₂(3^m)⌋` for `m ≤ 128`. -/
def maxPow2Aux (p3 : ℕ) : ℕ → ℕ → ℕ
  | 0, lo => lo
  | d + 1, lo =>
      let mid := lo + 2 ^ d
      if Nat.ble (fastPow 2 mid) p3 then maxPow2Aux p3 d mid else maxPow2Aux p3 d lo

/-- Exact integer `⌊log₂(3^m)⌋` (`2^(maxPow2 m) ≤ 3^m < 2^(maxPow2 m + 1)` for `m ≤ 128`). -/
def maxPow2 (m : ℕ) : ℕ := maxPow2Aux (fastPow 3 m) 8 0

private theorem maxPow2Aux_spec (p3 d lo : ℕ)
    (hlo : 2 ^ lo ≤ p3) (hhi : p3 < 2 ^ (lo + 2 ^ d)) (hbound : lo + 2 ^ d ≤ 256) :
    2 ^ maxPow2Aux p3 d lo ≤ p3 ∧ p3 < 2 ^ (maxPow2Aux p3 d lo + 1) := by
  induction d generalizing lo with
  | zero =>
      simpa [maxPow2Aux, pow_zero] using ⟨hlo, hhi⟩
  | succ d ih =>
      have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; ring
      have hmid_lt : lo + 2 ^ d < 256 := by
        have hpos : 1 ≤ 2 ^ d := Nat.one_le_two_pow
        rw [hpow] at hbound; omega
      dsimp only [maxPow2Aux]
      rw [fastPow_eq 2 (lo + 2 ^ d) hmid_lt]
      by_cases hc : 2 ^ (lo + 2 ^ d) ≤ p3
      · have hb : Nat.ble (2 ^ (lo + 2 ^ d)) p3 = true := Nat.ble_eq.mpr hc
        simp only [hb, ↓reduceIte]
        exact ih (lo + 2 ^ d) hc (by rw [Nat.add_assoc, ← hpow]; exact hhi)
          (by rw [Nat.add_assoc, ← hpow]; exact hbound)
      · have hb : Nat.ble (2 ^ (lo + 2 ^ d)) p3 = false :=
          Bool.eq_false_iff.mpr fun ht => hc (Nat.ble_eq.mp ht)
        simp only [hb, Bool.false_eq_true, ↓reduceIte]
        exact ih lo hlo (lt_of_not_ge hc) (by omega)

private theorem maxPow2_spec_clean {m : ℕ} (hm : m ≤ 128) :
    2 ^ maxPow2 m ≤ 3 ^ m ∧ 3 ^ m < 2 ^ (maxPow2 m + 1) := by
  unfold maxPow2
  rw [fastPow_eq 3 m (by omega)]
  have h1 : 2 ^ 0 ≤ 3 ^ m := by simp; exact Nat.one_le_pow _ _ (by decide)
  have hhi : 3 ^ m < 2 ^ (0 + 2 ^ 8) := by
    have h1 : 3 ^ m ≤ 3 ^ 128 := Nat.pow_le_pow_right (by decide) hm
    have h2 : (3 : ℕ) ^ 128 < 2 ^ (0 + 2 ^ 8) := by norm_num
    exact lt_of_le_of_lt h1 h2
  exact maxPow2Aux_spec (3 ^ m) 8 0 h1 hhi (by norm_num)

private theorem le_maxPow2 {m : ℕ} (hm : m ≤ 128) : m ≤ maxPow2 m := by
  have h23 : 2 ^ m ≤ 3 ^ m := Nat.pow_le_pow_left (by decide) m
  have hlt : 2 ^ m < 2 ^ (maxPow2 m + 1) := lt_of_le_of_lt h23 (maxPow2_spec_clean hm).2
  have hmlt : m < maxPow2 m + 1 := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hlt
  omega

/-- Depth-`d` balanced binary-tree summation over `Finset.range (2 ^ d)`. -/
def sumTree : ℕ → ℕ → (ℕ → ℕ) → ℕ
  | 0, b, f => f b
  | d + 1, b, f => sumTree d b f + sumTree d (b + 2 ^ d) f

/-- Depth-`d` balanced binary-tree universal quantifier over `Finset.range (2 ^ d)`. -/
def allTree : ℕ → ℕ → (ℕ → Bool) → Bool
  | 0, b, p => p b
  | d + 1, b, p => allTree d b p && allTree d (b + 2 ^ d) p

private theorem sumTree_eq (d b : ℕ) (f : ℕ → ℕ) :
    sumTree d b f = ∑ i ∈ Finset.range (2 ^ d), f (b + i) := by
  induction d generalizing b with
  | zero => simp [sumTree]
  | succ d ih =>
      have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; ring
      rw [hpow, Finset.sum_range_add]
      dsimp only [sumTree]
      rw [ih b, ih (b + 2 ^ d)]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by rw [Nat.add_assoc]

private theorem allTree_eq (d b : ℕ) (p : ℕ → Bool) :
    allTree d b p = true ↔ ∀ i : ℕ, i < 2 ^ d → p (b + i) = true := by
  induction d generalizing b with
  | zero =>
      simp only [allTree, pow_zero, Nat.lt_one_iff]
      exact ⟨fun h i hi => by subst hi; simpa using h, fun h => by simpa using h 0 rfl⟩
  | succ d ih =>
      have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; ring
      dsimp only [allTree]
      rw [Bool.and_eq_true, ih b, ih (b + 2 ^ d)]
      constructor
      · rintro ⟨hl, hr⟩ i hi
        rw [hpow] at hi
        by_cases hlt : i < 2 ^ d
        · exact hl i hlt
        · have hsub := hr (i - 2 ^ d) (by omega)
          rwa [Nat.add_assoc, Nat.add_sub_cancel' (by omega)] at hsub
      · intro hall
        refine ⟨fun i hi => hall i (by rw [hpow]; omega), fun i hi => ?_⟩
        have := hall (2 ^ d + i) (by rw [hpow]; omega)
        rwa [Nat.add_assoc]

/-- Exact analytic upper-bound constant sum `∑_{m < o} 3^(o - 1 - m) * 2^min(a_m, K - o + m)`. -/
def upperConstSum (K o : ℕ) : ℕ :=
  ∑ m ∈ Finset.range o, 3 ^ (o - 1 - m) * 2 ^ min (maxPow2 m) (K - o + m)

/-- Exact analytic envelope numerator `∑_{m < o} 3^(o - 1 - m) * (2^min(a_m, K - o + m) - 2^m)`. -/
def envNum (K o : ℕ) : ℕ :=
  ∑ m ∈ Finset.range o, 3 ^ (o - 1 - m) * (2 ^ min (maxPow2 m) (K - o + m) - 2 ^ m)

/-- Balanced kernel checker testing `envNum K o < D * 3 ^ o` for a single `(K, o)`. -/
def checkEnvOne (K o D : ℕ) : Bool :=
  let hi := sumTree 7 0 (fun m =>
    if Nat.ble (m + 1) o then
      let cap := K - o + m
      let a := maxPow2 m
      let idx := if Nat.ble a cap then a else cap
      fastPow 3 (o - 1 - m) * fastPow 2 idx
    else 0)
  let lo := fastPow 3 o - fastPow 2 o
  Nat.ble (hi - lo + 1) (D * fastPow 3 o)

/-- Balanced kernel checker testing the top monotonicity slice `K = Kmax` for all surviving `o ≤ Kmax`. -/
def checkEnvTopSlice (Kmax D : ℕ) : Bool :=
  let p2K := fastPow 2 Kmax
  allTree 7 0 (fun o =>
    if Nat.ble o Kmax && Nat.ble p2K (fastPow 3 o) then
      checkEnvOne Kmax o D
    else true)

private theorem ite_ble_eq_min (a b : ℕ) : (if Nat.ble a b then a else b) = min a b := by
  by_cases h : a ≤ b
  · have hb : Nat.ble a b = true := Nat.ble_eq.mpr h
    simp [hb, min_eq_left h]
  · have hb : Nat.ble a b = false := Bool.eq_false_iff.mpr fun ht => h (Nat.ble_eq.mp ht)
    simp [hb, min_eq_right (le_of_not_ge h)]

private theorem lowerConst_le_compConst (j n : ℕ) :
    3 ^ compOddCount j n - 2 ^ compOddCount j n ≤ compConst j n := by
  induction j with
  | zero => simp [compOddCount, compConst]
  | succ j ih =>
      rw [compOddCount_succ_forward, compConst_succ_forward]
      by_cases he : compIter j n % 2 = 0
      · simp only [he, ↓reduceIte, add_zero]; exact ih
      · simp only [he, ↓reduceIte]
        have ho_le : compOddCount j n ≤ j := compOddCount_le j n
        have h2j : 2 ^ compOddCount j n ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) ho_le
        have h23 : 2 ^ compOddCount j n ≤ 3 ^ compOddCount j n :=
          Nat.pow_le_pow_left (by decide) _
        have hpow3 : 3 ^ (compOddCount j n + 1) = 3 * 3 ^ compOddCount j n := pow_succ' 3 _
        have hpow2 : 2 ^ (compOddCount j n + 1) = 2 * 2 ^ compOddCount j n := pow_succ' 2 _
        omega

private theorem lowerConst_eq_sum (o : ℕ) :
    ∑ m ∈ Finset.range o, 3 ^ (o - 1 - m) * 2 ^ m = 3 ^ o - 2 ^ o := by
  induction o with
  | zero => simp
  | succ o ih =>
      rw [Finset.sum_range_succ, show o + 1 - 1 - o = 0 by omega, pow_zero, one_mul]
      have hcongr : ∑ m ∈ Finset.range o, 3 ^ (o + 1 - 1 - m) * 2 ^ m =
          3 * ∑ m ∈ Finset.range o, 3 ^ (o - 1 - m) * 2 ^ m := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m hm => ?_
        have hmlt : m < o := Finset.mem_range.mp hm
        rw [show o + 1 - 1 - m = (o - 1 - m) + 1 by omega, pow_succ']
        ring
      rw [hcongr, ih]
      have h23 : 2 ^ o ≤ 3 ^ o := Nat.pow_le_pow_left (by decide) o
      have hp3 : 3 ^ (o + 1) = 3 * 3 ^ o := pow_succ' 3 o
      have hp2 : 2 ^ (o + 1) = 2 * 2 ^ o := pow_succ' 2 o
      omega

private theorem upperConstSum_sub_eq_envNum {K o : ℕ} (hoK : o ≤ K) (hK : K ≤ 128) :
    3 ^ o - 2 ^ o ≤ upperConstSum K o ∧ upperConstSum K o - (3 ^ o - 2 ^ o) = envNum K o := by
  have hterm : ∀ m ∈ Finset.range o,
      3 ^ (o - 1 - m) * 2 ^ m ≤ 3 ^ (o - 1 - m) * 2 ^ min (maxPow2 m) (K - o + m) := by
    intro m hm
    have hmlt : m < o := Finset.mem_range.mp hm
    have hma : m ≤ maxPow2 m := le_maxPow2 (by omega)
    have hmin : m ≤ min (maxPow2 m) (K - o + m) := le_min hma (by omega)
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hmin)
  have hadd : envNum K o + ∑ m ∈ Finset.range o, 3 ^ (o - 1 - m) * 2 ^ m = upperConstSum K o := by
    unfold envNum upperConstSum
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [← mul_add, Nat.sub_add_cancel (by
      have hmlt : m < o := Finset.mem_range.mp hm
      have hma : m ≤ maxPow2 m := le_maxPow2 (by omega)
      exact Nat.pow_le_pow_right (by decide) (le_min hma (by omega)))]
  rw [lowerConst_eq_sum o] at hadd
  omega

private theorem compOddCount_sub_le_sub (K j n : ℕ) (hj : j ≤ K) :
    compOddCount K n - compOddCount j n ≤ K - j := by
  have hsplit : K = j + (K - j) := by omega
  conv_lhs => rw [hsplit]
  rw [compOddCount_add_right]
  have hle := compOddCount_le (K - j) (compIter j n)
  omega

private theorem compConst_le_prefixUpper {K n : ℕ} (hK : K ≤ 128) (hs : IsCoeffSurv K n)
    {j : ℕ} (hj : j ≤ K) :
    compConst j n ≤
      ∑ m ∈ Finset.range (compOddCount j n),
        3 ^ (compOddCount j n - 1 - m) * 2 ^ min (maxPow2 m) (K - compOddCount K n + m) := by
  induction j with
  | zero => simp [compConst, compOddCount]
  | succ j ih =>
      have ihj := ih (by omega)
      rw [compConst_succ_forward, compOddCount_succ_forward]
      by_cases he : compIter j n % 2 = 0
      · simp only [he, ↓reduceIte, add_zero]; exact ihj
      · simp only [he, ↓reduceIte]
        rw [Finset.sum_range_succ, show compOddCount j n + 1 - 1 - compOddCount j n = 0 by omega,
          pow_zero, one_mul]
        have hcongr :
            ∑ m ∈ Finset.range (compOddCount j n),
              3 ^ (compOddCount j n + 1 - 1 - m) * 2 ^ min (maxPow2 m) (K - compOddCount K n + m) =
            3 * ∑ m ∈ Finset.range (compOddCount j n),
              3 ^ (compOddCount j n - 1 - m) * 2 ^ min (maxPow2 m) (K - compOddCount K n + m) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m hm => ?_
          have hmlt : m < compOddCount j n := Finset.mem_range.mp hm
          rw [show compOddCount j n + 1 - 1 - m = (compOddCount j n - 1 - m) + 1 by omega, pow_succ']
          ring
        rw [hcongr]
        have ho_le : compOddCount j n ≤ 128 := le_trans (compOddCount_le j n) (by omega)
        have hj_le_a : j ≤ maxPow2 (compOddCount j n) := by
          have h2j : 2 ^ j ≤ 3 ^ compOddCount j n := by
            cases j with
            | zero => simp [compOddCount]
            | succ j' => exact hs (j' + 1) (by omega) (by omega)
          have hlt := lt_of_le_of_lt h2j (maxPow2_spec_clean ho_le).2
          have := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hlt
          omega
        have hj_le_cap : j ≤ K - compOddCount K n + compOddCount j n := by
          have hdiff := compOddCount_sub_le_sub K j n (by omega)
          have hjk : compOddCount j n ≤ compOddCount K n := by
            conv_rhs => rw [show K = j + (K - j) by omega]
            rw [compOddCount_add_right]; omega
          omega
        have h2le : 2 ^ j ≤ 2 ^ min (maxPow2 (compOddCount j n)) (K - compOddCount K n + compOddCount j n) :=
          Nat.pow_le_pow_right (by decide) (le_min hj_le_a hj_le_cap)
        omega

/-- Every survivor `IsCoeffSurv K n` (`K ≤ 128`) satisfies
`3^o - 2^o ≤ compConst K n ≤ upperConstSum K o` (`o = compOddCount K n`). -/
theorem compConst_bounds_of_coeffSurv {K n : ℕ} (hK : K ≤ 128) (hs : IsCoeffSurv K n) :
    3 ^ compOddCount K n - 2 ^ compOddCount K n ≤ compConst K n ∧
      compConst K n ≤ upperConstSum K (compOddCount K n) :=
  ⟨lowerConst_le_compConst K n, compConst_le_prefixUpper hK hs le_rfl⟩

/-- Every `Δo = 0` collision `a < b` of `IsCoeffSurv K` (`K ≤ 128`) satisfies
`(b - a) * 3 ^ o ≤ envNum K o`. -/
theorem collision_diff_mul_pow3_le_envNum {K a b : ℕ} (hK : K ≤ 128)
    (hsa : IsCoeffSurv K a) (hsb : IsCoeffSurv K b) (hab : a < b)
    (hiter : compIter K a = compIter K b) (hodd : compOddCount K a = compOddCount K b) :
    (b - a) * 3 ^ compOddCount K a ≤ envNum K (compOddCount K a) := by
  set o := compOddCount K a
  have ha := comp_affine K a
  have hb := comp_affine K b
  change 2 ^ K * compIter K a = 3 ^ o * a + compConst K a at ha
  change 2 ^ K * compIter K b = 3 ^ compOddCount K b * b + compConst K b at hb
  rw [hiter] at ha
  rw [← hodd] at hb
  have hdiff : (b - a) * 3 ^ o = compConst K a - compConst K b := by
    have hmul : (b - a) * 3 ^ o + 3 ^ o * a = 3 ^ o * b := by
      have : b = (b - a) + a := (Nat.sub_add_cancel (le_of_lt hab)).symm
      conv_rhs => rw [this]
      ring
    have heq : 3 ^ o * a + compConst K a = 3 ^ o * b + compConst K b := ha.symm.trans hb
    omega
  have hba : compConst K a ≤ upperConstSum K o := (compConst_bounds_of_coeffSurv hK hsa).2
  have hbb : 3 ^ o - 2 ^ o ≤ compConst K b := by
    simpa [← hodd] using (compConst_bounds_of_coeffSurv hK hsb).1
  have hoK : o ≤ K := compOddCount_le K a
  have hsub := (upperConstSum_sub_eq_envNum hoK hK).2
  rw [hdiff, ← hsub]
  omega

private theorem sumTree_upperConstSum {K o : ℕ} (hK : K ≤ 127) (hoK : o ≤ K) :
    sumTree 7 0 (fun m =>
      if Nat.ble (m + 1) o then
        fastPow 3 (o - 1 - m) * fastPow 2 (if Nat.ble (maxPow2 m) (K - o + m) then maxPow2 m else K - o + m)
      else 0) = upperConstSum K o := by
  rw [sumTree_eq 7 0]
  simp only [Nat.zero_add]
  have hsub : o ≤ 2 ^ 7 := by norm_num; omega
  have heq :
      ∑ i ∈ Finset.range (2 ^ 7),
        (if Nat.ble (i + 1) o then
          fastPow 3 (o - 1 - i) * fastPow 2 (if Nat.ble (maxPow2 i) (K - o + i) then maxPow2 i else K - o + i)
        else 0) =
      ∑ i ∈ Finset.range o,
        fastPow 3 (o - 1 - i) * fastPow 2 (if Nat.ble (maxPow2 i) (K - o + i) then maxPow2 i else K - o + i) := by
    rw [← Nat.add_sub_cancel' hsub, Finset.sum_range_add]
    have hL :
        ∑ i ∈ Finset.range o,
          (if Nat.ble (i + 1) o then
            fastPow 3 (o - 1 - i) * fastPow 2 (if Nat.ble (maxPow2 i) (K - o + i) then maxPow2 i else K - o + i)
          else 0) =
        ∑ i ∈ Finset.range o,
          fastPow 3 (o - 1 - i) * fastPow 2 (if Nat.ble (maxPow2 i) (K - o + i) then maxPow2 i else K - o + i) :=
      Finset.sum_congr rfl fun i hi => by simp [Nat.ble_eq.mpr (Finset.mem_range.mp hi)]
    have hR :
        ∑ i ∈ Finset.range (2 ^ 7 - o),
          (if Nat.ble (o + i + 1) o then
            fastPow 3 (o - 1 - (o + i)) * fastPow 2 (if Nat.ble (maxPow2 (o + i)) (K - o + (o + i)) then maxPow2 (o + i) else K - o + (o + i))
          else 0) = 0 :=
      Finset.sum_eq_zero fun i _ => by
        have hfalse : Nat.ble (o + i + 1) o = false :=
          Bool.eq_false_iff.mpr fun ht => by have := Nat.ble_eq.mp ht; omega
        simp [hfalse]
    rw [hL, hR, add_zero]
  rw [heq]
  unfold upperConstSum
  refine Finset.sum_congr rfl fun m hm => ?_
  have hmlt : m < o := Finset.mem_range.mp hm
  rw [ite_ble_eq_min]
  have hmin_lt : min (maxPow2 m) (K - o + m) < 256 :=
    lt_of_le_of_lt (min_le_right _ _) (by omega)
  rw [fastPow_eq 3 (o - 1 - m) (by omega), fastPow_eq 2 _ hmin_lt]

private theorem checkEnvOne_sound {K o D : ℕ} (hK : K ≤ 127) (hoK : o ≤ K)
    (hchk : checkEnvOne K o D = true) : envNum K o < D * 3 ^ o := by
  dsimp only [checkEnvOne] at hchk
  have hhi :
      sumTree 7 0 (fun m =>
        if Nat.ble (m + 1) o then
          let cap := K - o + m
          let a := maxPow2 m
          let idx := if Nat.ble a cap then a else cap
          fastPow 3 (o - 1 - m) * fastPow 2 idx
        else 0) = upperConstSum K o := sumTree_upperConstSum hK hoK
  have hlo : fastPow 3 o - fastPow 2 o = 3 ^ o - 2 ^ o := by
    rw [fastPow_eq 3 o (by omega), fastPow_eq 2 o (by omega)]
  rw [hhi, hlo, fastPow_eq 3 o (by omega)] at hchk
  have hble := Nat.ble_eq.mp hchk
  have hsub := (upperConstSum_sub_eq_envNum hoK (by omega)).2
  omega

private theorem envNum_mono_top {K Kmax o : ℕ} (hKKmax : K ≤ Kmax) (hoK : o ≤ K) (_hKmax : Kmax ≤ 128) :
    let o' := Kmax - K + o
    o' ≤ Kmax ∧ Kmax - o' = K - o ∧ 3 ^ (o' - o) * envNum K o ≤ envNum Kmax o' := by
  intro o'
  have ho'le : o' ≤ Kmax := by dsimp only [o']; omega
  have hgap : Kmax - o' = K - o := by dsimp only [o']; omega
  refine ⟨ho'le, hgap, ?_⟩
  unfold envNum
  rw [Finset.mul_sum]
  have hsplit : o' = o + (o' - o) := by dsimp only [o']; omega
  conv_rhs => rw [hsplit, Finset.sum_range_add]
  refine le_trans ?_ (Nat.le_add_right _ _)
  refine Finset.sum_le_sum fun m hm => ?_
  have hmlt : m < o := Finset.mem_range.mp hm
  have hgap2 : Kmax - (o + (o' - o)) = K - o := by dsimp only [o']; omega
  have hexp : o + (o' - o) - 1 - m = (o' - o) + (o - 1 - m) := by dsimp only [o']; omega
  rw [hgap2, hexp, pow_add]
  ring_nf
  exact le_rfl

private theorem checkEnvTopSlice_sound {Kmax D : ℕ} (hKmax : Kmax ≤ 127)
    (hchk : checkEnvTopSlice Kmax D = true) :
    ∀ K o : ℕ, 2 ≤ K → K ≤ Kmax → o ≤ K → 2 ^ K ≤ 3 ^ o → envNum K o < D * 3 ^ o := by
  dsimp only [checkEnvTopSlice] at hchk
  rw [fastPow_eq 2 Kmax (by omega), allTree_eq 7 0] at hchk
  intro K o _ hKKmax hoK hsurv
  set o' := Kmax - K + o
  have ho'lt : o' < 2 ^ 7 := by dsimp only [o']; norm_num; omega
  have hslice := hchk o' ho'lt
  rw [Nat.zero_add] at hslice
  have ho'le : o' ≤ Kmax := by dsimp only [o']; omega
  have hpow23 : 2 ^ Kmax ≤ 3 ^ o' := by
    have hsplitK : Kmax = (Kmax - K) + K := by omega
    have hsplitO : o' = (Kmax - K) + o := rfl
    conv_lhs => rw [hsplitK, pow_add]
    conv_rhs => rw [hsplitO, pow_add]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) hsurv
  have hcond : (Nat.ble o' Kmax && Nat.ble (2 ^ Kmax) (3 ^ o')) = true := by
    rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq]
    exact ⟨ho'le, hpow23⟩
  rw [fastPow_eq 3 o' (by omega), hcond] at hslice
  simp only [↓reduceIte] at hslice
  have htop_lt : envNum Kmax o' < D * 3 ^ o' :=
    checkEnvOne_sound hKmax ho'le hslice
  have hmono := (envNum_mono_top hKKmax hoK (by omega)).2.2
  have hsplit3 : 3 ^ o' = 3 ^ (o' - o) * 3 ^ o := by
    conv_lhs => rw [show o' = (o' - o) + o by dsimp only [o']; omega, pow_add]
  have hmul : 3 ^ (o' - o) * envNum K o < 3 ^ (o' - o) * (D * 3 ^ o) := by
    have hlt := lt_of_le_of_lt hmono htop_lt
    dsimp only [o'] at hlt hsplit3 ⊢
    rw [hsplit3] at hlt
    linarith
  exact Nat.lt_of_mul_lt_mul_left hmul

private theorem env31_ok : checkEnvTopSlice 31 4 = true := rfl
private theorem env57_ok : checkEnvTopSlice 57 8 = true := rfl
private theorem env84_ok : checkEnvTopSlice 84 12 = true := rfl
private theorem env109_ok : checkEnvTopSlice 109 16 = true := rfl
private theorem env120_ok : checkEnvTopSlice 120 18 = true := rfl

private theorem cross32_ok : checkEnvOne 32 21 4 = false := rfl
private theorem cross58_ok : checkEnvOne 58 37 8 = false := rfl
private theorem cross85_ok : checkEnvOne 85 54 12 = false := rfl
private theorem cross110_ok : checkEnvOne 110 70 16 = false := rfl

/-- Shared parametric collision-gap bound from the analytic envelope. -/
private theorem surv_collision_diff_lt_of_bound {Kmax D : ℕ} (hKmax : Kmax ≤ 127)
    (hchk : checkEnvTopSlice Kmax D = true) {K off r₁ r₂ : ℕ}
    (hK2 : 2 ≤ K) (hKKmax : K ≤ Kmax) (hoff : 2 ^ K ≤ off)
    (hr₁ : r₁ < 2 ^ K) (hr₂ : r₂ < 2 ^ K) (hrlt : r₁ < r₂)
    (hs₁ : IsCoeffSurv K (off + r₁)) (hs₂ : IsCoeffSurv K (off + r₂))
    (heq : compIter K (off + r₁) = compIter K (off + r₂)) :
    r₂ - r₁ < D := by
  have hK1 : 1 ≤ K := by omega
  have hodd : compOddCount K (off + r₁) = compOddCount K (off + r₂) :=
    surv_compIter_eq_forces_deltaO_zero hK1 hoff hr₁ hr₂ hs₁ hs₂ heq
  have hsurvK : 2 ^ K ≤ 3 ^ compOddCount K (off + r₁) := hs₁ K hK1 le_rfl
  have hoK : compOddCount K (off + r₁) ≤ K := compOddCount_le K _
  have hdiff_le := collision_diff_mul_pow3_le_envNum (by omega) hs₁ hs₂ (by omega) heq hodd
  have henv_lt := checkEnvTopSlice_sound hKmax hchk K (compOddCount K (off + r₁)) hK2 hKKmax hoK hsurvK
  have hmul : (off + r₂ - (off + r₁)) * 3 ^ compOddCount K (off + r₁) <
      D * 3 ^ compOddCount K (off + r₁) := lt_of_le_of_lt hdiff_le henv_lt
  have hpos : 0 < 3 ^ compOddCount K (off + r₁) := by positivity
  have hlt := Nat.lt_of_mul_lt_mul_right hmul
  omega

/-- **Unconditional Global `S_K` Injectivity for ALL `1 ≤ K ≤ 31` (`2^{31}` Residues & Arbitrary `off ≥ 2^K`)**:
For EVERY horizon `1 ≤ K ≤ 31`, EVERY offset `off ≥ 2^K`, and ANY two surviving branches
`r₁, r₂ < 2^K` (`IsCoeffSurv K (off + rᵢ)`), `compIter K (off + r₁) = compIter K (off + r₂) → r₁ = r₂`. -/
theorem surv_global_injective_all_1_to_31 {K off r₁ r₂ : ℕ}
    (hK1 : 1 ≤ K) (hK31 : K ≤ 31) (hoff : 2 ^ K ≤ off)
    (hr₁ : r₁ < 2 ^ K) (hr₂ : r₂ < 2 ^ K)
    (hs₁ : IsCoeffSurv K (off + r₁)) (hs₂ : IsCoeffSurv K (off + r₂))
    (heq : compIter K (off + r₁) = compIter K (off + r₂)) :
    r₁ = r₂ := by
  by_cases hK1_eq : K = 1
  · subst hK1_eq
    have h1 := hs₁ 1 le_rfl le_rfl
    have h2 := hs₂ 1 le_rfl le_rfl
    have ho1 : compOddCount 1 (off + r₁) = 1 := by
      have := compOddCount_le 1 (off + r₁); by_contra hne
      have : compOddCount 1 (off + r₁) = 0 := by omega
      rw [this] at h1; norm_num at h1
    have ho2 : compOddCount 1 (off + r₂) = 1 := by
      have := compOddCount_le 1 (off + r₂); by_contra hne
      have : compOddCount 1 (off + r₂) = 0 := by omega
      rw [this] at h2; norm_num at h2
    have hm1 : (off + r₁) % 2 = 1 := by
      by_contra hev
      have : compOddCount 1 (off + r₁) = 0 := by simp [compOddCount, show (off + r₁) % 2 = 0 by omega]
      omega
    have hm2 : (off + r₂) % 2 = 1 := by
      by_contra hev
      have : compOddCount 1 (off + r₂) = 0 := by simp [compOddCount, show (off + r₂) % 2 = 0 by omega]
      omega
    omega
  · by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h4 := (coeffSurv_two_diff_four_dvd (by omega) hs₁ hs₂ (by omega)).1
      have hlt4 := surv_collision_diff_lt_of_bound (by norm_num) env31_ok
        (by omega) hK31 hoff hr₁ hr₂ hlt hs₁ hs₂ heq
      omega
    · have h4 := (coeffSurv_two_diff_four_dvd (by omega) hs₂ hs₁ (by omega)).1
      have hlt4 := surv_collision_diff_lt_of_bound (by norm_num) env31_ok
        (by omega) hK31 hoff hr₂ hr₁ hgt hs₂ hs₁ heq.symm
      omega

/-- Congruence specialization of `surv_global_injective_all_1_to_31` for `off = 2^K * q` (`q ≥ 1`). -/
theorem surv_global_injective_mul_1_to_31 {K q r₁ r₂ : ℕ}
    (hK1 : 1 ≤ K) (hK31 : K ≤ 31) (hq : 1 ≤ q)
    (hr₁ : r₁ < 2 ^ K) (hr₂ : r₂ < 2 ^ K)
    (hs₁ : IsCoeffSurv K r₁) (hs₂ : IsCoeffSurv K r₂)
    (heq : compIter K (2 ^ K * q + r₁) = compIter K (2 ^ K * q + r₂)) :
    r₁ = r₂ := by
  have hoff : 2 ^ K ≤ 2 ^ K * q := Nat.le_mul_of_pos_right _ hq
  exact surv_global_injective_all_1_to_31 hK1 hK31 hoff hr₁ hr₂
    ((isCoeffSurv_add_two_pow_mul K r₁ q).mpr hs₁)
    ((isCoeffSurv_add_two_pow_mul K r₂ q).mpr hs₂) heq

/-- **`d ≥ 8` Impossibility Theorem (`2 ≤ K ≤ 57`)**:
For ALL `2 ≤ K ≤ 57` and `off ≥ 2^K`, any distinct colliding `S_K` pair `r₁ < r₂ < 2^K` MUST satisfy `r₂ - r₁ = 4`. -/
theorem surv_no_diff_ge_8_le_57 {K off r₁ r₂ : ℕ}
    (hK2 : 2 ≤ K) (hK57 : K ≤ 57) (hoff : 2 ^ K ≤ off)
    (hr₁ : r₁ < 2 ^ K) (hr₂ : r₂ < 2 ^ K) (hrlt : r₁ < r₂)
    (hs₁ : IsCoeffSurv K (off + r₁)) (hs₂ : IsCoeffSurv K (off + r₂))
    (heq : compIter K (off + r₁) = compIter K (off + r₂)) :
    r₂ - r₁ = 4 := by
  have h4 := coeffSurv_two_diff_four_dvd hK2 hs₁ hs₂ (by omega)
  have hlt8 := surv_collision_diff_lt_of_bound (by norm_num) env57_ok
    hK2 hK57 hoff hr₁ hr₂ hrlt hs₁ hs₂ heq
  omega

/-- **`d ≥ 12` Impossibility Theorem (`2 ≤ K ≤ 84`)**:
For ALL `2 ≤ K ≤ 84` and `off ≥ 2^K`, any distinct colliding `S_K` pair `r₁ < r₂ < 2^K` MUST satisfy `r₂ - r₁ ∈ {4, 8}`. -/
theorem surv_no_diff_ge_12_le_84 {K off r₁ r₂ : ℕ}
    (hK2 : 2 ≤ K) (hK84 : K ≤ 84) (hoff : 2 ^ K ≤ off)
    (hr₁ : r₁ < 2 ^ K) (hr₂ : r₂ < 2 ^ K) (hrlt : r₁ < r₂)
    (hs₁ : IsCoeffSurv K (off + r₁)) (hs₂ : IsCoeffSurv K (off + r₂))
    (heq : compIter K (off + r₁) = compIter K (off + r₂)) :
    r₂ - r₁ < 12 ∧ (r₂ - r₁ = 4 ∨ r₂ - r₁ = 8) := by
  have h4 := coeffSurv_two_diff_four_dvd hK2 hs₁ hs₂ (by omega)
  have hlt12 := surv_collision_diff_lt_of_bound (by norm_num) env84_ok
    hK2 hK84 hoff hr₁ hr₂ hrlt hs₁ hs₂ heq
  omega

/-- **`d ≥ 16` Impossibility Theorem (`2 ≤ K ≤ 109`, `2^{109}` Scale!)**:
For ALL `2 ≤ K ≤ 109` and `off ≥ 2^K`, any distinct colliding `S_K` pair `r₁ < r₂ < 2^K` MUST satisfy `r₂ - r₁ ∈ {4, 8, 12}`. -/
theorem surv_no_diff_ge_16_le_109 {K off r₁ r₂ : ℕ}
    (hK2 : 2 ≤ K) (hK109 : K ≤ 109) (hoff : 2 ^ K ≤ off)
    (hr₁ : r₁ < 2 ^ K) (hr₂ : r₂ < 2 ^ K) (hrlt : r₁ < r₂)
    (hs₁ : IsCoeffSurv K (off + r₁)) (hs₂ : IsCoeffSurv K (off + r₂))
    (heq : compIter K (off + r₁) = compIter K (off + r₂)) :
    r₂ - r₁ < 16 ∧ (r₂ - r₁ = 4 ∨ r₂ - r₁ = 8 ∨ r₂ - r₁ = 12) := by
  have h4 := coeffSurv_two_diff_four_dvd hK2 hs₁ hs₂ (by omega)
  have hlt16 := surv_collision_diff_lt_of_bound (by norm_num) env109_ok
    hK2 hK109 hoff hr₁ hr₂ hrlt hs₁ hs₂ heq
  omega

/-- **`d ≥ 18` Impossibility Extension (`2 ≤ K ≤ 120`, `2^{120}` Scale!)**:
For ALL `2 ≤ K ≤ 120` and `off ≥ 2^K`, any distinct colliding `S_K` pair `r₁ < r₂ < 2^K` satisfies `r₂ - r₁ < 18` (`∈ {4, 8, 12, 16}`). -/
theorem surv_no_diff_ge_18_le_120 {K off r₁ r₂ : ℕ}
    (hK2 : 2 ≤ K) (hK120 : K ≤ 120) (hoff : 2 ^ K ≤ off)
    (hr₁ : r₁ < 2 ^ K) (hr₂ : r₂ < 2 ^ K) (hrlt : r₁ < r₂)
    (hs₁ : IsCoeffSurv K (off + r₁)) (hs₂ : IsCoeffSurv K (off + r₂))
    (heq : compIter K (off + r₁) = compIter K (off + r₂)) :
    r₂ - r₁ < 18 ∧ (r₂ - r₁ = 4 ∨ r₂ - r₁ = 8 ∨ r₂ - r₁ = 12 ∨ r₂ - r₁ = 16) := by
  have h4 := coeffSurv_two_diff_four_dvd hK2 hs₁ hs₂ (by omega)
  have hlt18 := surv_collision_diff_lt_of_bound (by norm_num) env120_ok
    hK2 hK120 hoff hr₁ hr₂ hrlt hs₁ hs₂ heq
  omega

private theorem checkEnvOne_false_ge {K o D : ℕ} (hK : K ≤ 127) (hoK : o ≤ K)
    (hchk : checkEnvOne K o D = false) : D * 3 ^ o ≤ envNum K o := by
  dsimp only [checkEnvOne] at hchk
  have hhi := sumTree_upperConstSum hK hoK
  have hlo : fastPow 3 o - fastPow 2 o = 3 ^ o - 2 ^ o := by
    rw [fastPow_eq 3 o (by omega), fastPow_eq 2 o (by omega)]
  rw [hhi, hlo, fastPow_eq 3 o (by omega)] at hchk
  have hnot : ¬ (upperConstSum K o - (3 ^ o - 2 ^ o) + 1 ≤ D * 3 ^ o) := fun h => by
    have : Nat.ble (upperConstSum K o - (3 ^ o - 2 ^ o) + 1) (D * 3 ^ o) = true := Nat.ble_eq.mpr h
    rw [hchk] at this; contradiction
  have hsub := (upperConstSum_sub_eq_envNum hoK (by omega)).2
  omega

/-- **Exact `4ℤ` Crossing Ladder Thresholds**:
`envNum K o` first exceeds `4 * 3^o` at `(K = 32, o = 21)`, `8 * 3^o` at `(K = 58, o = 37)`,
`12 * 3^o` at `(K = 85, o = 54)`, and `16 * 3^o` at `(K = 110, o = 70)`. -/
theorem crossing_ladder_thresholds :
    4 * 3 ^ 21 ≤ envNum 32 21 ∧
    8 * 3 ^ 37 ≤ envNum 58 37 ∧
    12 * 3 ^ 54 ≤ envNum 85 54 ∧
    16 * 3 ^ 70 ≤ envNum 110 70 :=
  ⟨checkEnvOne_false_ge (by norm_num) (by norm_num) cross32_ok,
   checkEnvOne_false_ge (by norm_num) (by norm_num) cross58_ok,
   checkEnvOne_false_ge (by norm_num) (by norm_num) cross85_ok,
   checkEnvOne_false_ge (by norm_num) (by norm_num) cross110_ok⟩

end AnalyticEnvelopeAndCrossingLadder

/-!
## §3. Certified Explicit `d = +4, +8, +12, +16` `S_K` Self-Collision Witnesses
-/

section CollisionWitnessQuartet

private def trajCheckLoop : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool × Bool × ℕ × ℕ
  | 0, _, _, _, cur, o => (true, true, cur, o)
  | rem + 1, t, r0, p2t, cur, o =>
      let odd := cur % 2 == 1
      let cur' := if odd then (3 * cur + 1) / 2 else cur / 2
      let o' := if odd then o + 1 else o
      let p2' := 2 * p2t
      let survHere := Nat.ble p2' (3 ^ o')
      let nonDropHere := Nat.ble r0 cur'
      let (sRest, ndRest, vEnd, oEnd) := trajCheckLoop rem (t + 1) r0 p2' cur' o'
      (survHere && sRest, nonDropHere && ndRest, vEnd, oEnd)

private theorem trajCheckLoop_sound (rem t r₀ cur o : ℕ) :
    let res := trajCheckLoop rem t r₀ (2 ^ t) cur o
    res.2.2.1 = compIter rem cur ∧
    res.2.2.2 = o + compOddCount rem cur ∧
    (res.1 = true ↔ ∀ j : ℕ, 1 ≤ j → j ≤ rem → 2 ^ (t + j) ≤ 3 ^ (o + compOddCount j cur)) ∧
    (res.2.1 = true ↔ ∀ j : ℕ, 1 ≤ j → j ≤ rem → r₀ ≤ compIter j cur) := by
  induction rem generalizing t cur o with
  | zero =>
      simp only [trajCheckLoop, compIter_zero, compOddCount, Nat.add_zero, true_iff, true_and]
      exact ⟨fun _ h1 h0 => by omega, fun _ h1 h0 => by omega⟩
  | succ rem ih =>
      have hpow : 2 * 2 ^ t = 2 ^ (t + 1) := by rw [pow_succ']
      have ih_spec := ih (t + 1) (compStep cur)
      by_cases hodd : cur % 2 = 1
      · have hbo : (cur % 2 == 1) = true := beq_iff_eq.mpr hodd
        have hstep : (3 * cur + 1) / 2 = compStep cur := (compStep_odd hodd).symm
        have ih' := ih_spec (o + 1)
        dsimp only at ih'
        simp only [trajCheckLoop, hbo, ↓reduceIte, hstep, hpow]
        rw [ih'.1, ih'.2.1, compIter_succ]
        have hodd_step : o + compOddCount (rem + 1) cur = o + 1 + compOddCount rem (compStep cur) := by
          simp only [compOddCount, show ¬ cur % 2 = 0 by omega, ↓reduceIte]; omega
        refine ⟨rfl, hodd_step.symm, ?_, ?_⟩
        · constructor
          · intro h j hj1 hjle
            simp only [Bool.and_eq_true, Nat.ble_eq] at h
            rcases Nat.eq_or_lt_of_le hj1 with rfl | hjgt
            · simp only [compOddCount, show ¬ cur % 2 = 0 by omega, ↓reduceIte]
              simpa [Nat.add_comm 1 (compOddCount _ _)] using h.1
            · have hsub := ih'.2.2.1.mp h.2 (j - 1) (by omega) (by omega)
              rw [show t + 1 + (j - 1) = t + j by omega] at hsub
              have hjo : compOddCount j cur = 1 + compOddCount (j - 1) (compStep cur) := by
                rw [show j = (j - 1) + 1 by omega]; simp [compOddCount, show ¬ cur % 2 = 0 by omega]
              rwa [hjo, ← Nat.add_assoc]
          · intro h
            simp only [Bool.and_eq_true, Nat.ble_eq]
            refine ⟨?_, ih'.2.2.1.mpr fun j hj1 hjle => ?_⟩
            · have h1 := h 1 le_rfl (by omega)
              simpa [compOddCount, show ¬ cur % 2 = 0 by omega] using h1
            · have h1 := h (j + 1) (by omega) (by omega)
              rw [show t + (j + 1) = t + 1 + j by omega] at h1
              have hjo : compOddCount (j + 1) cur = 1 + compOddCount j (compStep cur) := by
                simp [compOddCount, show ¬ cur % 2 = 0 by omega]
              rwa [hjo, ← Nat.add_assoc] at h1
        · constructor
          · intro h j hj1 hjle
            simp only [Bool.and_eq_true, Nat.ble_eq] at h
            rcases Nat.eq_or_lt_of_le hj1 with rfl | hjgt
            · simpa [compIter_succ] using h.1
            · have hsub := ih'.2.2.2.mp h.2 (j - 1) (by omega) (by omega)
              rwa [← compIter_succ, show j - 1 + 1 = j by omega] at hsub
          · intro h
            simp only [Bool.and_eq_true, Nat.ble_eq]
            refine ⟨by simpa [compIter_succ] using h 1 le_rfl (by omega),
              ih'.2.2.2.mpr fun j hj1 hjle => ?_⟩
            have h1 := h (j + 1) (by omega) (by omega)
            rwa [compIter_succ] at h1
      · have hev : cur % 2 = 0 := by omega
        have hbo : (cur % 2 == 1) = false := beq_false_of_ne hodd
        have hstep : cur / 2 = compStep cur := (compStep_even hev).symm
        have ih' := ih_spec o
        dsimp only at ih'
        simp only [trajCheckLoop, hbo, Bool.false_eq_true, ↓reduceIte, hstep, hpow]
        rw [ih'.1, ih'.2.1, compIter_succ]
        have hev_step : o + compOddCount (rem + 1) cur = o + compOddCount rem (compStep cur) := by
          simp only [compOddCount, hev, ↓reduceIte, zero_add]
        refine ⟨rfl, hev_step.symm, ?_, ?_⟩
        · constructor
          · intro h j hj1 hjle
            simp only [Bool.and_eq_true, Nat.ble_eq] at h
            rcases Nat.eq_or_lt_of_le hj1 with rfl | hjgt
            · simpa [compOddCount, hev] using h.1
            · have hsub := ih'.2.2.1.mp h.2 (j - 1) (by omega) (by omega)
              rw [show t + 1 + (j - 1) = t + j by omega] at hsub
              have hjo : compOddCount j cur = compOddCount (j - 1) (compStep cur) := by
                rw [show j = (j - 1) + 1 by omega]; simp [compOddCount, hev]
              rwa [hjo]
          · intro h
            simp only [Bool.and_eq_true, Nat.ble_eq]
            refine ⟨?_, ih'.2.2.1.mpr fun j hj1 hjle => ?_⟩
            · have h1 := h 1 le_rfl (by omega)
              simpa [compOddCount, hev] using h1
            · have h1 := h (j + 1) (by omega) (by omega)
              rw [show t + (j + 1) = t + 1 + j by omega] at h1
              have hjo : compOddCount (j + 1) cur = compOddCount j (compStep cur) := by
                simp [compOddCount, hev]
              rwa [hjo] at h1
        · constructor
          · intro h j hj1 hjle
            simp only [Bool.and_eq_true, Nat.ble_eq] at h
            rcases Nat.eq_or_lt_of_le hj1 with rfl | hjgt
            · simpa [compIter_succ] using h.1
            · have hsub := ih'.2.2.2.mp h.2 (j - 1) (by omega) (by omega)
              rwa [← compIter_succ, show j - 1 + 1 = j by omega] at hsub
          · intro h
            simp only [Bool.and_eq_true, Nat.ble_eq]
            refine ⟨by simpa [compIter_succ] using h 1 le_rfl (by omega),
              ih'.2.2.2.mpr fun j hj1 hjle => ?_⟩
            have h1 := h (j + 1) (by omega) (by omega)
            rwa [compIter_succ] at h1

private theorem trajCheckLoop_coeffSurv {K r : ℕ}
    (h : (trajCheckLoop K 0 r 1 r 0).1 = true) : IsCoeffSurv K r := by
  have hs := (trajCheckLoop_sound K 0 r r 0).2.2.1
  intro j hj1 hjle
  simpa using hs.mp h j hj1 hjle

private theorem trajCheckLoop_nonDrop {K r : ℕ}
    (h : (trajCheckLoop K 0 r 1 r 0).2.1 = true) : ∀ t ≤ K, r ≤ compIter t r := by
  have hs := (trajCheckLoop_sound K 0 r r 0).2.2.2
  intro t ht
  by_cases ht0 : t = 0
  · subst ht0; simp [compIter_zero]
  · exact hs.mp h t (by omega) ht

private theorem trajCheckLoop_val {K r : ℕ} :
    (trajCheckLoop K 0 r 1 r 0).2.2.1 = compIter K r :=
  (trajCheckLoop_sound K 0 r r 0).1

private theorem trajCheckLoop_odd {K r : ℕ} :
    (trajCheckLoop K 0 r 1 r 0).2.2.2 = compOddCount K r := by
  simpa using (trajCheckLoop_sound K 0 r r 0).2.1

/-- Shared extractor deriving the full collision + non-drop + `2^K * q` lift certificate from two `trajCheckLoop` equalities. -/
private theorem witness_pair_of_checks {K a b target o : ℕ}
    (ha : trajCheckLoop K 0 a 1 a 0 = (true, true, target, o))
    (hb : trajCheckLoop K 0 b 1 b 0 = (true, true, target, o)) :
    IsCoeffSurv K a ∧ IsCoeffSurv K b ∧
      (∀ t ≤ K, a ≤ compIter t a ∧ b ≤ compIter t b) ∧
      compOddCount K a = o ∧ compOddCount K b = o ∧
      compIter K a = target ∧ compIter K b = target ∧
      (∀ q : ℕ, compIter K (2 ^ K * q + a) = compIter K (2 ^ K * q + b)) := by
  have hsa : IsCoeffSurv K a := trajCheckLoop_coeffSurv (by rw [ha])
  have hsb : IsCoeffSurv K b := trajCheckLoop_coeffSurv (by rw [hb])
  have hnda : ∀ t ≤ K, a ≤ compIter t a := trajCheckLoop_nonDrop (by rw [ha])
  have hndb : ∀ t ≤ K, b ≤ compIter t b := trajCheckLoop_nonDrop (by rw [hb])
  have hca : compIter K a = target := by rw [← trajCheckLoop_val, ha]
  have hcb : compIter K b = target := by rw [← trajCheckLoop_val, hb]
  have hoa : compOddCount K a = o := by rw [← trajCheckLoop_odd, ha]
  have hob : compOddCount K b = o := by rw [← trajCheckLoop_odd, hb]
  refine ⟨hsa, hsb, fun t ht => ⟨hnda t ht, hndb t ht⟩, hoa, hob, hca, hcb, fun q => ?_⟩
  rw [compIter_add_two_pow_mul, compIter_add_two_pow_mul, hoa, hob, hca, hcb]

private theorem w4_a_val :
    trajCheckLoop 43 0 9534459 1 9534459 0 = (true, true, 24797141, 28) := rfl
private theorem w4_b_val :
    trajCheckLoop 43 0 9534463 1 9534463 0 = (true, true, 24797141, 28) := rfl

private theorem w8_a_val :
    trajCheckLoop 67 0 143295685806159055079 1 143295685806159055079 0 =
      (true, true, 318740580149919550166, 43) := rfl
private theorem w8_b_val :
    trajCheckLoop 67 0 143295685806159055087 1 143295685806159055087 0 =
      (true, true, 318740580149919550166, 43) := rfl

private theorem w12_a_val :
    trajCheckLoop 94 0 2395435434099759426724095835 1 2395435434099759426724095835 0 =
      (true, true, 15380179885913945669754937100, 61) := rfl
private theorem w12_b_val :
    trajCheckLoop 94 0 2395435434099759426724095847 1 2395435434099759426724095847 0 =
      (true, true, 15380179885913945669754937100, 61) := rfl

private def w16R1 : ℕ := 28902872408205883882443300800295215
private def w16Check : Bool :=
  let a := trajCheckLoop 119 0 w16R1 1 w16R1 0
  let b := trajCheckLoop 119 0 (w16R1 + 16) 1 (w16R1 + 16) 0
  a.1 && a.2.1 && b.1 && b.2.1 && (a.2.2.1 == b.2.2.1) && (a.2.2.2 == 76) && (b.2.2.2 == 76)
private theorem w16_val : w16Check = true := rfl

/-- **Certified `d = +4` Witness (`K = 43, o = 28`, `[GO1]`)**: `(9534459, 9534463) ↦ 24797141`. -/
theorem witness_d4_9534459 :
    let a := 9534459
    let b := 9534463
    b = a + 4 ∧
      IsCoeffSurv 43 a ∧ IsCoeffSurv 43 b ∧
      (∀ t ≤ 43, a ≤ compIter t a ∧ b ≤ compIter t b) ∧
      compOddCount 43 a = 28 ∧ compOddCount 43 b = 28 ∧
      compIter 43 a = 24797141 ∧ compIter 43 b = 24797141 ∧
      (∀ q : ℕ, compIter 43 (2 ^ 43 * q + a) = compIter 43 (2 ^ 43 * q + b)) :=
  ⟨rfl, witness_pair_of_checks w4_a_val w4_b_val⟩

/-- **Certified First Explicit `d = +8` `S_{67}` Witness (`K = 67, o = 43`, `[GO1]`)**:
`r₁ = 143,295,685,806,159,055,079`, `r₂ = r₁ + 8` both remain `≥ start` through `t ≤ 67` and
merge onto `318,740,580,149,919,550,166` (with `2^{67} * q` lift). -/
theorem witness_d8_s67 :
    let r₁ := 143295685806159055079
    let r₂ := 143295685806159055087
    r₂ = r₁ + 8 ∧ r₁ < 2 ^ 67 ∧ r₁ % 64 = 39 ∧ r₁ % 128 = 103 ∧
      IsCoeffSurv 67 r₁ ∧ IsCoeffSurv 67 r₂ ∧
      (∀ t ≤ 67, r₁ ≤ compIter t r₁ ∧ r₂ ≤ compIter t r₂) ∧
      compOddCount 67 r₁ = 43 ∧ compOddCount 67 r₂ = 43 ∧
      compIter 67 r₁ = 318740580149919550166 ∧ compIter 67 r₂ = 318740580149919550166 ∧
      (∀ q : ℕ, compIter 67 (2 ^ 67 * q + r₁) = compIter 67 (2 ^ 67 * q + r₂)) :=
  ⟨rfl, by norm_num, by norm_num, by norm_num, witness_pair_of_checks w8_a_val w8_b_val⟩

/-- **Certified First Explicit `d = +12` `S_{94}` Witness (`K = 94, o = 61`, `[GP2]`)**:
`r₁ = 2,395,435,434,099,759,426,724,095,835`, `r₂ = r₁ + 12` both remain `≥ start` through `t ≤ 94`
and merge onto `15,380,179,885,913,945,669,754,937,100` (with `2^{94} * q` lift). -/
theorem witness_d12_s94 :
    let r₁ := 2395435434099759426724095835
    let r₂ := 2395435434099759426724095847
    r₂ = r₁ + 12 ∧ r₁ < 2 ^ 94 ∧ r₁ % 64 = 27 ∧ r₁ % 128 = 91 ∧
      IsCoeffSurv 94 r₁ ∧ IsCoeffSurv 94 r₂ ∧
      (∀ t ≤ 94, r₁ ≤ compIter t r₁ ∧ r₂ ≤ compIter t r₂) ∧
      compOddCount 94 r₁ = 61 ∧ compOddCount 94 r₂ = 61 ∧
      compIter 94 r₁ = 15380179885913945669754937100 ∧
      compIter 94 r₂ = 15380179885913945669754937100 ∧
      (∀ q : ℕ, compIter 94 (2 ^ 94 * q + r₁) = compIter 94 (2 ^ 94 * q + r₂)) :=
  ⟨rfl, by norm_num, by norm_num, by norm_num, witness_pair_of_checks w12_a_val w12_b_val⟩

/-- **Certified First Explicit `d = +16` `S_{119}` Witness (`K = 119, o = 76`, `[GQ2]`)**:
`r₁ = 28,902,872,408,205,883,882,443,300,800,295,215`, `r₂ = r₁ + 16` both remain `≥ start`
through `t ≤ 119` and merge with `o = 76` (with `2^{119} * q` lift), completing `{4, 8, 12, 16}`. -/
theorem witness_d16_s119 :
    let r₁ := 28902872408205883882443300800295215
    let r₂ := 28902872408205883882443300800295231
    r₂ = r₁ + 16 ∧ r₁ < 2 ^ 119 ∧ r₁ % 128 = 47 ∧
      IsCoeffSurv 119 r₁ ∧ IsCoeffSurv 119 r₂ ∧
      (∀ t ≤ 119, r₁ ≤ compIter t r₁ ∧ r₂ ≤ compIter t r₂) ∧
      compOddCount 119 r₁ = 76 ∧ compOddCount 119 r₂ = 76 ∧
      compIter 119 r₁ = compIter 119 r₂ ∧
      (∀ q : ℕ, compIter 119 (2 ^ 119 * q + r₁) = compIter 119 (2 ^ 119 * q + r₂)) := by
  have hc := w16_val
  unfold w16Check at hc
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  rcases hc with ⟨⟨⟨⟨⟨⟨ha1, ha2⟩, hb1⟩, hb2⟩, hv⟩, ho1⟩, ho2⟩
  have hsub : w16R1 + 16 = 28902872408205883882443300800295231 := rfl
  have hsa : IsCoeffSurv 119 w16R1 := trajCheckLoop_coeffSurv ha1
  have hsb : IsCoeffSurv 119 (w16R1 + 16) := trajCheckLoop_coeffSurv hb1
  have hnda : ∀ t ≤ 119, w16R1 ≤ compIter t w16R1 := trajCheckLoop_nonDrop ha2
  have hndb : ∀ t ≤ 119, w16R1 + 16 ≤ compIter t (w16R1 + 16) := trajCheckLoop_nonDrop hb2
  have hoa : compOddCount 119 w16R1 = 76 := by rw [← trajCheckLoop_odd, ho1]
  have hob : compOddCount 119 (w16R1 + 16) = 76 := by rw [← trajCheckLoop_odd, ho2]
  have heq : compIter 119 w16R1 = compIter 119 (w16R1 + 16) := by
    rw [← trajCheckLoop_val, ← trajCheckLoop_val]; exact hv
  have hq : ∀ q : ℕ, compIter 119 (2 ^ 119 * q + w16R1) = compIter 119 (2 ^ 119 * q + (w16R1 + 16)) := by
    intro q; rw [compIter_add_two_pow_mul, compIter_add_two_pow_mul, hoa, hob, heq]
  exact ⟨rfl, by norm_num [w16R1], by norm_num [w16R1], hsa, hsb,
    fun t ht => ⟨hnda t ht, hndb t ht⟩, hoa, hob, heq, hq⟩

end CollisionWitnessQuartet

/-!
## §4. Master Capstone Theorem
-/

/-- **Master Capstone (`analytic_survivor_injectivity_and_four_z_crossing_ladder_master`)**:
Combines unconditional `Δo = 0` separation (`[GM1]`), `S_2 = {3 mod 4}` (`4 ∣ d`), unconditional
global `S_K` injectivity across ALL `1 ≤ K ≤ 31` (`2^{31}` residues), the unconditional `4ℤ`
crossing ladder bounds through `K = 109` (`2^{109}`: `d = 4` for `K ≤ 57`, `d ∈ {4, 8}` for
`K ≤ 84`, `d ∈ {4, 8, 12}` for `K ≤ 109`) + exact crossing thresholds (`32, 58, 85, 110`), and
the certified `{4, 8, 12, 16}` collision quartet (`K = 43, 67, 94, 119`). -/
theorem analytic_survivor_injectivity_and_four_z_crossing_ladder_master :
    (∀ t off r₁ r₂ : ℕ, 1 ≤ t → 2 ^ t ≤ off → r₁ < 2 ^ t → r₂ < 2 ^ t →
      IsCoeffSurv t (off + r₂) → compOddCount t (off + r₂) < compOddCount t (off + r₁) →
      compIter t (off + r₂) < compIter t (off + r₁)) ∧
    (∀ r : ℕ, IsCoeffSurv 2 r ↔ r % 4 = 3) ∧
    (∀ K off r₁ r₂ : ℕ, 1 ≤ K → K ≤ 31 → 2 ^ K ≤ off → r₁ < 2 ^ K → r₂ < 2 ^ K →
      IsCoeffSurv K (off + r₁) → IsCoeffSurv K (off + r₂) →
      compIter K (off + r₁) = compIter K (off + r₂) → r₁ = r₂) ∧
    (∀ K off r₁ r₂ : ℕ, 2 ≤ K → K ≤ 57 → 2 ^ K ≤ off → r₁ < 2 ^ K → r₂ < 2 ^ K → r₁ < r₂ →
      IsCoeffSurv K (off + r₁) → IsCoeffSurv K (off + r₂) →
      compIter K (off + r₁) = compIter K (off + r₂) → r₂ - r₁ = 4) ∧
    (∀ K off r₁ r₂ : ℕ, 2 ≤ K → K ≤ 84 → 2 ^ K ≤ off → r₁ < 2 ^ K → r₂ < 2 ^ K → r₁ < r₂ →
      IsCoeffSurv K (off + r₁) → IsCoeffSurv K (off + r₂) →
      compIter K (off + r₁) = compIter K (off + r₂) → r₂ - r₁ = 4 ∨ r₂ - r₁ = 8) ∧
    (∀ K off r₁ r₂ : ℕ, 2 ≤ K → K ≤ 109 → 2 ^ K ≤ off → r₁ < 2 ^ K → r₂ < 2 ^ K → r₁ < r₂ →
      IsCoeffSurv K (off + r₁) → IsCoeffSurv K (off + r₂) →
      compIter K (off + r₁) = compIter K (off + r₂) →
      r₂ - r₁ = 4 ∨ r₂ - r₁ = 8 ∨ r₂ - r₁ = 12) ∧
    (4 * 3 ^ 21 ≤ envNum 32 21 ∧ 8 * 3 ^ 37 ≤ envNum 58 37 ∧
      12 * 3 ^ 54 ≤ envNum 85 54 ∧ 16 * 3 ^ 70 ≤ envNum 110 70) ∧
    (IsCoeffSurv 43 9534459 ∧ IsCoeffSurv 43 9534463 ∧ compIter 43 9534459 = compIter 43 9534463 ∧
      IsCoeffSurv 67 143295685806159055079 ∧ IsCoeffSurv 67 143295685806159055087 ∧
      compIter 67 143295685806159055079 = compIter 67 143295685806159055087 ∧
      IsCoeffSurv 94 2395435434099759426724095835 ∧
      IsCoeffSurv 94 2395435434099759426724095847 ∧
      compIter 94 2395435434099759426724095835 = compIter 94 2395435434099759426724095847 ∧
      IsCoeffSurv 119 28902872408205883882443300800295215 ∧
      IsCoeffSurv 119 28902872408205883882443300800295231 ∧
      compIter 119 28902872408205883882443300800295215 =
        compIter 119 28902872408205883882443300800295231) := by
  refine ⟨fun t off r₁ r₂ ht hoff hr₁ hr₂ hs₂ ho =>
      surv_deltaO_eq_zero_of_ge_pow_two ht hoff hr₁ hr₂ hs₂ ho,
    coeffSurv_two_iff_mod_four,
    fun K off r₁ r₂ hK1 hK31 hoff hr₁ hr₂ hs₁ hs₂ heq =>
      surv_global_injective_all_1_to_31 hK1 hK31 hoff hr₁ hr₂ hs₁ hs₂ heq,
    fun K off r₁ r₂ hK2 hK57 hoff hr₁ hr₂ hrlt hs₁ hs₂ heq =>
      surv_no_diff_ge_8_le_57 hK2 hK57 hoff hr₁ hr₂ hrlt hs₁ hs₂ heq,
    fun K off r₁ r₂ hK2 hK84 hoff hr₁ hr₂ hrlt hs₁ hs₂ heq =>
      (surv_no_diff_ge_12_le_84 hK2 hK84 hoff hr₁ hr₂ hrlt hs₁ hs₂ heq).2,
    fun K off r₁ r₂ hK2 hK109 hoff hr₁ hr₂ hrlt hs₁ hs₂ heq =>
      (surv_no_diff_ge_16_le_109 hK2 hK109 hoff hr₁ hr₂ hrlt hs₁ hs₂ heq).2,
    crossing_ladder_thresholds, ?_⟩
  obtain ⟨_, ha1, ha2, _, _, _, ha3, ha4, _⟩ := witness_d4_9534459
  obtain ⟨_, _, _, _, hb1, hb2, _, _, _, hb3, hb4, _⟩ := witness_d8_s67
  obtain ⟨_, _, _, _, hc1, hc2, _, _, _, hc3, hc4, _⟩ := witness_d12_s94
  obtain ⟨_, _, _, hd1, hd2, _, _, _, hd3, _⟩ := witness_d16_s119
  exact ⟨ha1, ha2, ha3.trans ha4.symm, hb1, hb2, hb3.trans hb4.symm,
    hc1, hc2, hc3.trans hc4.symm, hd1, hd2, hd3⟩

end AnalyticSurvivorInjectivityAndFourZCrossingLadder

end
