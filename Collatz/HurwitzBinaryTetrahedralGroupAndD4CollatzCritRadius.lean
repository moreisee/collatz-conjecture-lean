module

public import Collatz.HurwitzHalfIntFixedPointsAndElementaryUnboundedCycles
public import Collatz.HurwitzQuaternionCollatz
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Binary Tetrahedral Group `2T`, Chiral `(1 + i)` Conjugation, and Exact `D₄` Critical Radius

This module establishes unconditionally (using zero unverified postulates and elementary
integer / quaternion algebra):

1. **Part 1 — Complete `24`-Element Binary Tetrahedral Group `2T = SL₂(𝔽₃) ⊂ ℋ^×` (`D₄` Lattice Units)**:
   - Exact doubled `D₄` coordinate representation `d4Coords q = (2a + d, 2b + d, 2c + d, d)` with
     uniform coordinate parity and `4 * q.normZ = x₀² + x₁² + x₂² + x₃²`;
   - Exact `8 + 16 = 24` dichotomy: `q.norm = 1` iff either `q` is one of the `8` Lipschitz units
     `(±2, 0, 0, 0)`-permutations (`±1, ±i, ±j, ±k`) or `q` is one of the `16` half-integer units
     `(±1, ±1, ±1, ±1) = (±1 ± i ± j ± k) / 2`;
   - Exact group laws on `hurwitzUnits24List` (identity, multiplication closure, negation, inverse =
     conjugate), non-commutativity `i * j ≠ j * i`, and tetrahedral `3`-cycle conjugation
     `ω i ω̄ = j`, `ω j ω̄ = k`, `ω k ω̄ = i`;
   - Exact **element-order partition `1 + 1 + 6 + 8 + 8 = 24`** (order `1`: `1`; order `2`: `-1`;
     order `4`: `6` purely imaginary Lipschitz units `±i, ±j, ±k`; order `3`: `8` half-integers
     with `2a + d = -1`; order `6`: `8` half-integers with `2a + d = +1`), with `u ↦ -u` bisecting
     orders `3 ↔ 6`.

2. **Part 2 — Chiral Norm-`2` (`π = 1 + i` vs `π̄ = 1 - i`) Conjugation & Order-Class Cycles**:
   - Exact conjugate-prime right division `hurwitzDivConjR z := (hurwitzDivL z.conj).conj` solving
     `hurwitzDivConjR z * (1 - i) = z`, and exact **Chiral Conjugation Equivalence**
     `(hurwitzStepL u q).conj = hurwitzStepConjR u.conj q.conj` for ALL `u, q : Hurwitz`,
     contrasted with non-conjugacy at fixed `π = 1 + i` (`hurwitzStepL_j_not_conjugate_R`);
   - Universal unit contraction (`hurwitzStepConjR` for `6 ≤ q.norm`) and global infinite-ring
     order-class cycle classification on `hurwitzBox5List`:
     `u ∈ {-1, ω², -ω, -ω²}` collapse every `q ∈ ℋ` to `0`, `u = i` attracts every `q` to `10`
     periodic points (`4` fixed + `3` exact `2`-cycles), and `u = k` attracts every `q` to `9`
     periodic points (`0` + `2` exact `4`-cycles).

3. **Part 3 — Exact `D₄` Quaternionic Critical Radius `N(m) < 4` vs `N(m) = 4` vs `N(m) > 4` (`mod 2`)**:
   - **Hurwitz `N = 4` `2`-Divisibility Dichotomy**: EVERY `m : Hurwitz` with `m.norm = 4` satisfies
     `2 ∣ m.a ∧ 2 ∣ m.b ∧ 2 ∣ m.c ∧ 2 ∣ m.d` (`m = 2 * hurwitzHalf m` with unit `hurwitzHalf m`);
     consequently ZERO `2`-indivisible Hurwitz multipliers of norm `4` exist, and `hurwitz2StepL m`
     acts on every `2`-indivisible `q` as an exact norm-preserving isometry `q ↦ (m / 2) * q`
     yielding infinite families of periodic orbits (`1`-cycles for `m = 2`, `6`-cycles for
     `m = 1 + i + j + k`);
   - **Lipschitz `N = 4` Sharp Contrast**: in `ℤ[i, j, k]`, `m₄ = 1 + i + j + k` IS `2`-indivisible
     with `m₄.norm = 4`, and sends every odd integer `2k + 1` up strictly by `4k + 3`:
     `(lipschitz2StepL m₄ (2k + 1)).norm = (2k + 2)² = (2k + 1)² + (4k + 3)`;
   - **Subcritical `N = 3` (`1 + i + j`) vs Supercritical `N = 5`**: contrast `N = 3` contraction
     (`28 ≤ q.norm → drop`) against universal `N = 5` odd-step expansion (`∀ m, m.norm = 5 →`
     every `2`-indivisible `q` with `41 ≤ q.norm` strictly grows under `hurwitz2StepL m` and
     `hurwitz2StepR m`), plus an explicit `2 + i` climbing orbit `17 → 101`.

4. **Part 4 — Master Capstone Theorem**: `hurwitz_binary_tetrahedral_and_d4_crit_radius_master`.
-/

@[expose] public section

namespace Collatz.HurwitzBinaryTetrahedralGroupAndD4CollatzCritRadius

open Hurwitz HurwitzHalfIntFixedPointsAndElementaryUnboundedCycles

/-!
===============================================================================
PART 1: COMPLETE 24-ELEMENT BINARY TETRAHEDRAL GROUP `2T ⊂ ℋ^×` (`D₄` UNITS)
===============================================================================
-/

/-- Exact doubled `D₄` coordinate map `q ↦ (2a + d, 2b + d, 2c + d, d)` (`2q ∈ ℤ⁴`). -/
def d4Coords (q : Hurwitz) : ℤ × ℤ × ℤ × ℤ :=
  (2 * q.a + q.d, 2 * q.b + q.d, 2 * q.c + q.d, q.d)

theorem d4Coords_norm_and_parity (q : Hurwitz) :
    4 * q.normZ =
      (d4Coords q).1 ^ 2 + (d4Coords q).2.1 ^ 2 + (d4Coords q).2.2.1 ^ 2 + (d4Coords q).2.2.2 ^ 2 ∧
    ((d4Coords q).1 % 2 = (d4Coords q).2.2.2 % 2 ∧
      (d4Coords q).2.1 % 2 = (d4Coords q).2.2.2 % 2 ∧
      (d4Coords q).2.2.1 % 2 = (d4Coords q).2.2.2 % 2) := by
  refine ⟨four_mul_normZ q, ?_⟩
  dsimp only [d4Coords]
  refine ⟨by omega, by omega, by omega⟩

/-- Complete list of the `16` non-Lipschitz half-integer Hurwitz units `(±1 ± i ± j ± k) / 2`. -/
def halfIntUnits16List : List Hurwitz :=
  hurwitzUnits24List.filter (fun u => decide (u.d % 2 ≠ 0))

theorem halfIntUnits16List_nodup_and_length :
    halfIntUnits16List.Nodup ∧ halfIntUnits16List.length = 16 := by
  decide

theorem mem_halfIntUnits16List (q : Hurwitz) :
    q ∈ halfIntUnits16List ↔ ¬ q.IsLipschitz ∧ q.norm = 1 := by
  constructor
  · intro h
    have hf := List.mem_filter.mp h
    have h24 : q.norm = 1 := (mem_hurwitzUnits24List q).mp hf.1
    have hd : q.d % 2 ≠ 0 := by simpa using hf.2
    refine ⟨?_, h24⟩
    rintro ⟨k, hk⟩
    omega
  · rintro ⟨hnolip, h1⟩
    apply List.mem_filter.mpr
    refine ⟨(mem_hurwitzUnits24List q).mpr h1, ?_⟩
    have hd : q.d % 2 ≠ 0 := by
      intro h0
      exact hnolip ⟨q.d / 2, by omega⟩
    exact decide_eq_true hd

/-- Complete `8 + 16 = 24` `D₄` lattice unit classification. -/
theorem d4_unit_dichotomy (q : Hurwitz) :
    q.norm = 1 ↔ (q.IsLipschitz ∧ q ∈ lipschitzUnits8List) ∨
      (¬ q.IsLipschitz ∧ q ∈ halfIntUnits16List) := by
  constructor
  · intro h1
    by_cases hlip : q.IsLipschitz
    · exact Or.inl ⟨hlip, (mem_lipschitzUnits8List q).mpr ⟨hlip, h1⟩⟩
    · exact Or.inr ⟨hlip, (mem_halfIntUnits16List q).mpr ⟨hlip, h1⟩⟩
  · rintro (⟨_, h8⟩ | ⟨_, h16⟩)
    · exact ((mem_lipschitzUnits8List q).mp h8).2
    · exact ((mem_halfIntUnits16List q).mp h16).2

/-- Doubled `D₄` coordinate signature on the `8` Lipschitz vs `16` half-integer units. -/
theorem d4_unit_doubled_signatures :
    (∀ u ∈ lipschitzUnits8List,
      ((d4Coords u).1 ^ 2 = 4 ∧ (d4Coords u).2.1 = 0 ∧ (d4Coords u).2.2.1 = 0 ∧ (d4Coords u).2.2.2 = 0) ∨
      ((d4Coords u).1 = 0 ∧ (d4Coords u).2.1 ^ 2 = 4 ∧ (d4Coords u).2.2.1 = 0 ∧ (d4Coords u).2.2.2 = 0) ∨
      ((d4Coords u).1 = 0 ∧ (d4Coords u).2.1 = 0 ∧ (d4Coords u).2.2.1 ^ 2 = 4 ∧ (d4Coords u).2.2.2 = 0) ∨
      ((d4Coords u).1 = 0 ∧ (d4Coords u).2.1 = 0 ∧ (d4Coords u).2.2.1 = 0 ∧ (d4Coords u).2.2.2 ^ 2 = 4)) ∧
    (∀ u ∈ halfIntUnits16List,
      (d4Coords u).1 ^ 2 = 1 ∧ (d4Coords u).2.1 ^ 2 = 1 ∧
      (d4Coords u).2.2.1 ^ 2 = 1 ∧ (d4Coords u).2.2.2 ^ 2 = 1) := by
  decide

/-- Group laws for `2T ⊂ ℋ^×`: identity, product closure, negation, inverse = conjugate,
non-commutativity, and tetrahedral `3`-cycle triality under `ω`. -/
theorem hurwitzUnits_group_closure_and_inv :
    (1 : Hurwitz) ∈ hurwitzUnits24List ∧
    (∀ u ∈ hurwitzUnits24List, ∀ v ∈ hurwitzUnits24List, u * v ∈ hurwitzUnits24List) ∧
    (∀ u ∈ hurwitzUnits24List, -u ∈ hurwitzUnits24List) ∧
    (∀ u ∈ hurwitzUnits24List, u.conj ∈ hurwitzUnits24List ∧ u * u.conj = 1 ∧ u.conj * u = 1) ∧
    (hI * hJ = hK ∧ hJ * hI = -hK ∧ hI * hJ ≠ hJ * hI) ∧
    (hOmega * hI * hOmega.conj = hJ ∧
      hOmega * hJ * hOmega.conj = hK ∧
      hOmega * hK * hOmega.conj = hI) := by
  refine ⟨(mem_hurwitzUnits24List 1).mpr norm_one, ?_, ?_, ?_, by decide, by decide⟩
  · intro u hu v hv
    rw [mem_hurwitzUnits24List, norm_mul,
      (mem_hurwitzUnits24List u).mp hu, (mem_hurwitzUnits24List v).mp hv, one_mul]
  · intro u hu
    rw [mem_hurwitzUnits24List, norm_neg]
    exact (mem_hurwitzUnits24List u).mp hu
  · intro u hu
    have h1 := (mem_hurwitzUnits24List u).mp hu
    have hconj1 : u.conj.norm = 1 := by rw [norm_conj, h1]
    have hz : u.normZ = 1 := by rw [← norm_cast, h1]; rfl
    refine ⟨(mem_hurwitzUnits24List _).mpr hconj1, ?_, ?_⟩
    · rw [mul_conj, hz]; rfl
    · rw [conj_mul_self, hz]; rfl

/-- Exact minimal multiplicative order on `2T` (`0` outside `{1, 2, 3, 4, 6}`). -/
def hurwitzUnitOrder (u : Hurwitz) : ℕ :=
  if u = 1 then 1
  else if u ^ 2 = 1 then 2
  else if u ^ 3 = 1 then 3
  else if u ^ 4 = 1 then 4
  else if u ^ 6 = 1 then 6
  else 0

theorem hurwitzUnitOrder_exact {u : Hurwitz} (hu : u ∈ hurwitzUnits24List) :
    hurwitzUnitOrder u ∈ [1, 2, 3, 4, 6] ∧
    u ^ hurwitzUnitOrder u = 1 ∧
    (∀ k : ℕ, 1 ≤ k → k < hurwitzUnitOrder u → u ^ k ≠ 1) := by
  have hdec : ∀ x ∈ hurwitzUnits24List,
      (hurwitzUnitOrder x == 1 || hurwitzUnitOrder x == 2 || hurwitzUnitOrder x == 3 ||
       hurwitzUnitOrder x == 4 || hurwitzUnitOrder x == 6) = true ∧
      x ^ hurwitzUnitOrder x = 1 ∧
      (∀ k ∈ List.range (hurwitzUnitOrder x), 1 ≤ k → x ^ k ≠ 1) := by
    decide
  rcases hdec u hu with ⟨hmem, hpow, hmin⟩
  refine ⟨?_, hpow, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Bool.or_eq_true, beq_iff_eq,
      or_assoc] at hmem ⊢
    exact hmem
  · intro k hk1 hklt
    exact hmin k (List.mem_range.mpr hklt) hk1

/-- Exact **`1 + 1 + 6 + 8 + 8 = 24`** order-class partition of the binary tetrahedral group `2T`! -/
theorem binary_tetrahedral_order_partition :
    (hurwitzUnits24List.filter (fun u => hurwitzUnitOrder u == 1)).length = 1 ∧
    (hurwitzUnits24List.filter (fun u => hurwitzUnitOrder u == 2)).length = 1 ∧
    (hurwitzUnits24List.filter (fun u => hurwitzUnitOrder u == 4)).length = 6 ∧
    (hurwitzUnits24List.filter (fun u => hurwitzUnitOrder u == 3)).length = 8 ∧
    (hurwitzUnits24List.filter (fun u => hurwitzUnitOrder u == 6)).length = 8 ∧
    (1 : ℕ) + 1 + 6 + 8 + 8 = hurwitzUnits24List.length ∧
    (∀ u ∈ hurwitzUnits24List, hurwitzUnitOrder u = 4 ↔ u ∈ [hI, -hI, hJ, -hJ, hK, -hK]) ∧
    (∀ u ∈ hurwitzUnits24List, hurwitzUnitOrder u = 3 →
      u ∈ halfIntUnits16List ∧ (d4Coords u).1 = -1 ∧ hurwitzUnitOrder (-u) = 6 ∧ (d4Coords (-u)).1 = 1) ∧
    (∀ u ∈ hurwitzUnits24List, hurwitzUnitOrder u = 6 →
      u ∈ halfIntUnits16List ∧ (d4Coords u).1 = 1 ∧ hurwitzUnitOrder (-u) = 3 ∧ (d4Coords (-u)).1 = -1) := by
  decide

/-!
===============================================================================
PART 2: CHIRAL `π = 1 + i` VS `π̄ = 1 - i` CONJUGATION & ORDER-CLASS CYCLES
===============================================================================
-/

/-- Exact right quotient by `π̄ = 1 - i = hPiConj` on even-norm Hurwitz quaternions,
defined directly via anti-involution conjugation: `hurwitzDivConjR z = (hurwitzDivL z.conj).conj`. -/
def hurwitzDivConjR (z : Hurwitz) : Hurwitz :=
  (hurwitzDivL z.conj).conj

theorem hurwitzDivConjR_mul_hPiConj {z : Hurwitz} (he : Even z.norm) :
    hurwitzDivConjR z * hPiConj = z ∧ 2 * (hurwitzDivConjR z).norm = z.norm := by
  have hcz : Even z.conj.norm := by rwa [norm_conj]
  have hpi : hPi.conj = hPiConj := by decide
  constructor
  · calc hurwitzDivConjR z * hPiConj
        = (hurwitzDivL z.conj).conj * hPi.conj := by rw [hurwitzDivConjR, hpi]
      _ = (hPi * hurwitzDivL z.conj).conj := by rw [← conj_mul]
      _ = z.conj.conj := by rw [hPi_mul_hurwitzDivL hcz]
      _ = z := conj_conj z
  · rw [hurwitzDivConjR, norm_conj, norm_hurwitzDivL hcz, norm_conj]

theorem hurwitzModPi_conj_zero_iff (q : Hurwitz) :
    hurwitzModPi q.conj = 0 ↔ hurwitzModPi q = 0 := by
  rw [hurwitzModPi_eq_zero_iff, hurwitzModPi_eq_zero_iff, norm_conj]

/-- Frobenius action of quaternionic conjugation on `𝔽₄ = ℋ / (1 + i)ℋ` (`0 ↦ 0, 1 ↦ 1, ω ↔ ω²`). -/
theorem hurwitzModPi_conj_frobenius (q : Hurwitz) :
    (hurwitzModPi q = 0 → hurwitzModPi q.conj = 0) ∧
    (hurwitzModPi q = 1 → hurwitzModPi q.conj = 1) ∧
    (hurwitzModPi q = 2 → hurwitzModPi q.conj = 3) ∧
    (hurwitzModPi q = 3 → hurwitzModPi q.conj = 2) := by
  unfold hurwitzModPi conj
  have hm_neg : (-q.d) % 2 = q.d % 2 := by omega
  have hs : (q.a + q.d + -q.b + -q.c) % 2 = ((q.a + q.b + q.c) + q.d) % 2 := by omega
  rw [hm_neg, hs]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro hq <;>
    rcases Int.emod_two_eq_zero_or_one q.d with hd | hd <;>
    rcases Int.emod_two_eq_zero_or_one (q.a + q.b + q.c) with hsum | hsum <;>
    simp [hd, hsum, Int.add_emod] at hq ⊢

/-- Conjugate-prime right Hurwitz Collatz map `T_{v, R}^{(π̄)}` dividing by `π̄ = 1 - i` on the right
with conjugated canonical residue `(hurwitzCanonRep ...).conj`. -/
def hurwitzStepConjR (v z : Hurwitz) : Hurwitz :=
  if hurwitzModPi z = 0 then hurwitzDivConjR z
  else
    let zv := z * v
    hurwitzDivConjR (zv + (hurwitzCanonRep (hurwitzModPi zv.conj)).conj)

/-- **Exact Chiral Conjugation Equivalence**:
`(hurwitzStepL u q).conj = hurwitzStepConjR u.conj q.conj` identically for ALL `u, q : Hurwitz`! -/
theorem hurwitzStepL_conj_eq_stepConjR (u q : Hurwitz) :
    (hurwitzStepL u q).conj = hurwitzStepConjR u.conj q.conj := by
  unfold hurwitzStepL hurwitzStepConjR
  by_cases h0 : hurwitzModPi q = 0
  · have hc0 : hurwitzModPi q.conj = 0 := (hurwitzModPi_conj_zero_iff q).mpr h0
    simp only [h0, hc0, ↓reduceIte, hurwitzDivConjR, conj_conj]
  · have hc0 : hurwitzModPi q.conj ≠ 0 := by
      intro h; exact h0 ((hurwitzModPi_conj_zero_iff q).mp h)
    simp only [h0, hc0, ↓reduceIte, hurwitzDivConjR]
    have hp : q.conj * u.conj = (u * q).conj := (conj_mul u q).symm
    rw [hp, conj_conj, ← conj_add, conj_conj]

theorem hurwitzStepL_iter_conj (u q : Hurwitz) (k : ℕ) :
    ((hurwitzStepL u)^[k] q).conj = (hurwitzStepConjR u.conj)^[k] q.conj := by
  induction k generalizing q with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ', Function.iterate_succ']
    dsimp only [Function.comp_apply]
    rw [hurwitzStepL_conj_eq_stepConjR, ih]

/-- Universal unit contraction & non-conjugacy dichotomy (`π̄ = 1 - i` conjugates `T_{u, L}`,
whereas fixed-prime `π = 1 + i` breaks conjugacy at `u = j`). -/
theorem hurwitz_chiral_unit_duality_and_non_conjugacy :
    (∀ {u q : Hurwitz}, u.norm = 1 → 6 ≤ q.norm → (hurwitzStepConjR u q).norm < q.norm) ∧
    (∀ {u : Hurwitz}, u.norm = 1 → ∀ q : Hurwitz, ∃ k : ℕ, ((hurwitzStepConjR u)^[k] q).norm ≤ 5) ∧
    (¬ ∃ φ : Hurwitz ≃ Hurwitz, ∀ q : Hurwitz, φ (hurwitzStepL hJ q) = hurwitzStepR hJ (φ q)) := by
  refine ⟨?_, ?_, hurwitzStepL_j_not_conjugate_R⟩
  · intro u q hu hq
    have huc : u.conj.norm = 1 := by rw [norm_conj, hu]
    have hqc : 6 ≤ q.conj.norm := by rw [norm_conj]; exact hq
    have hstep : hurwitzStepConjR u q = (hurwitzStepL u.conj q.conj).conj := by
      have h := (hurwitzStepL_conj_eq_stepConjR u.conj q.conj).symm
      simpa [conj_conj] using h
    rw [hstep, norm_conj]
    have hlt := (hurwitzStep_unit_norm_lt huc hqc).1
    rwa [norm_conj] at hlt
  · intro u hu q
    have huc : u.conj.norm = 1 := by rw [norm_conj, hu]
    obtain ⟨k, hk⟩ := (hurwitzStep_unit_eventually_box5 huc q.conj).1
    refine ⟨k, ?_⟩
    have hiter : (hurwitzStepConjR u)^[k] q = ((hurwitzStepL u.conj)^[k] q.conj).conj := by
      have h := (hurwitzStepL_iter_conj u.conj q.conj k).symm
      simpa [conj_conj] using h
    rwa [hiter, norm_conj]

private lemma d4Box5_all_of_slices (P : Hurwitz → Bool)
    (hm4 : (hurwitzBox5ForD (-4)).all P = true)
    (hm3 : (hurwitzBox5ForD (-3)).all P = true)
    (hm2 : (hurwitzBox5ForD (-2)).all P = true)
    (hm1 : (hurwitzBox5ForD (-1)).all P = true)
    (h0 : (hurwitzBox5ForD 0).all P = true)
    (hp1 : (hurwitzBox5ForD 1).all P = true)
    (hp2 : (hurwitzBox5ForD 2).all P = true)
    (hp3 : (hurwitzBox5ForD 3).all P = true)
    (hp4 : (hurwitzBox5ForD 4).all P = true) :
    ∀ q ∈ hurwitzBox5List, P q = true := by
  intro q hq
  unfold hurwitzBox5List hurwitzBox5Ds at hq
  simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with ⟨d, rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl, hqd⟩
  · exact List.all_eq_true.mp hm4 q hqd
  · exact List.all_eq_true.mp hm3 q hqd
  · exact List.all_eq_true.mp hm2 q hqd
  · exact List.all_eq_true.mp hm1 q hqd
  · exact List.all_eq_true.mp h0 q hqd
  · exact List.all_eq_true.mp hp1 q hqd
  · exact List.all_eq_true.mp hp2 q hqd
  · exact List.all_eq_true.mp hp3 q hqd
  · exact List.all_eq_true.mp hp4 q hqd

/-- Exact `10`-element periodic attractor for `T_{i, L}` (`4` fixed points + `3` exact `2`-cycles). -/
def iLPeriodic10 : List Hurwitz :=
  [⟨-1, 0, 0, 1⟩, ⟨0, -1, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 1⟩, ⟨0, 1, 1, 0⟩,
   ⟨1, -1, 0, 0⟩, ⟨1, 0, 0, 0⟩, ⟨1, 0, 1, -1⟩, ⟨1, 0, 1, 0⟩, ⟨1, 1, 1, -1⟩]

/-- Exact `9`-element periodic attractor for `T_{k, L}` (`0` + `2` exact `4`-cycles). -/
def kLPeriodic9 : List Hurwitz :=
  [⟨-1, 0, 0, 1⟩, ⟨0, -1, -1, 1⟩, ⟨0, -1, 0, 0⟩, ⟨0, -1, 0, 1⟩, ⟨0, 0, 0, 0⟩,
   ⟨0, 0, 0, 1⟩, ⟨0, 0, 1, 0⟩, ⟨0, 1, 1, -1⟩, ⟨1, 0, 1, -1⟩]

private lemma d4_m1_box5_zero_lo :
    (hurwitzBox5ForD (-4)).all (reachesIn (hurwitzStepL (-1)) (fun z => decide (z = 0)) 8) = true ∧
    (hurwitzBox5ForD (-3)).all (reachesIn (hurwitzStepL (-1)) (fun z => decide (z = 0)) 8) = true ∧
    (hurwitzBox5ForD (-2)).all (reachesIn (hurwitzStepL (-1)) (fun z => decide (z = 0)) 8) = true := by decide
private lemma d4_m1_box5_zero_mid :
    (hurwitzBox5ForD (-1)).all (reachesIn (hurwitzStepL (-1)) (fun z => decide (z = 0)) 8) = true ∧
    (hurwitzBox5ForD 0).all (reachesIn (hurwitzStepL (-1)) (fun z => decide (z = 0)) 8) = true ∧
    (hurwitzBox5ForD 1).all (reachesIn (hurwitzStepL (-1)) (fun z => decide (z = 0)) 8) = true := by decide
private lemma d4_m1_box5_zero_hi :
    (hurwitzBox5ForD 2).all (reachesIn (hurwitzStepL (-1)) (fun z => decide (z = 0)) 8) = true ∧
    (hurwitzBox5ForD 3).all (reachesIn (hurwitzStepL (-1)) (fun z => decide (z = 0)) 8) = true ∧
    (hurwitzBox5ForD 4).all (reachesIn (hurwitzStepL (-1)) (fun z => decide (z = 0)) 8) = true := by decide

private lemma d4_w2_box5_zero_lo :
    (hurwitzBox5ForD (-4)).all (reachesIn (hurwitzStepL hOmegaSq) (fun z => decide (z = 0)) 10) = true ∧
    (hurwitzBox5ForD (-3)).all (reachesIn (hurwitzStepL hOmegaSq) (fun z => decide (z = 0)) 10) = true ∧
    (hurwitzBox5ForD (-2)).all (reachesIn (hurwitzStepL hOmegaSq) (fun z => decide (z = 0)) 10) = true := by decide
private lemma d4_w2_box5_zero_mid :
    (hurwitzBox5ForD (-1)).all (reachesIn (hurwitzStepL hOmegaSq) (fun z => decide (z = 0)) 10) = true ∧
    (hurwitzBox5ForD 0).all (reachesIn (hurwitzStepL hOmegaSq) (fun z => decide (z = 0)) 10) = true ∧
    (hurwitzBox5ForD 1).all (reachesIn (hurwitzStepL hOmegaSq) (fun z => decide (z = 0)) 10) = true := by decide
private lemma d4_w2_box5_zero_hi :
    (hurwitzBox5ForD 2).all (reachesIn (hurwitzStepL hOmegaSq) (fun z => decide (z = 0)) 10) = true ∧
    (hurwitzBox5ForD 3).all (reachesIn (hurwitzStepL hOmegaSq) (fun z => decide (z = 0)) 10) = true ∧
    (hurwitzBox5ForD 4).all (reachesIn (hurwitzStepL hOmegaSq) (fun z => decide (z = 0)) 10) = true := by decide

private lemma d4_mw_box5_zero_lo :
    (hurwitzBox5ForD (-4)).all (reachesIn (hurwitzStepL (-hOmega)) (fun z => decide (z = 0)) 12) = true ∧
    (hurwitzBox5ForD (-3)).all (reachesIn (hurwitzStepL (-hOmega)) (fun z => decide (z = 0)) 12) = true ∧
    (hurwitzBox5ForD (-2)).all (reachesIn (hurwitzStepL (-hOmega)) (fun z => decide (z = 0)) 12) = true := by decide
private lemma d4_mw_box5_zero_mid :
    (hurwitzBox5ForD (-1)).all (reachesIn (hurwitzStepL (-hOmega)) (fun z => decide (z = 0)) 12) = true ∧
    (hurwitzBox5ForD 0).all (reachesIn (hurwitzStepL (-hOmega)) (fun z => decide (z = 0)) 12) = true ∧
    (hurwitzBox5ForD 1).all (reachesIn (hurwitzStepL (-hOmega)) (fun z => decide (z = 0)) 12) = true := by decide
private lemma d4_mw_box5_zero_hi :
    (hurwitzBox5ForD 2).all (reachesIn (hurwitzStepL (-hOmega)) (fun z => decide (z = 0)) 12) = true ∧
    (hurwitzBox5ForD 3).all (reachesIn (hurwitzStepL (-hOmega)) (fun z => decide (z = 0)) 12) = true ∧
    (hurwitzBox5ForD 4).all (reachesIn (hurwitzStepL (-hOmega)) (fun z => decide (z = 0)) 12) = true := by decide

private lemma d4_mw2_box5_zero_lo :
    (hurwitzBox5ForD (-4)).all (reachesIn (hurwitzStepL (-hOmegaSq)) (fun z => decide (z = 0)) 10) = true ∧
    (hurwitzBox5ForD (-3)).all (reachesIn (hurwitzStepL (-hOmegaSq)) (fun z => decide (z = 0)) 10) = true ∧
    (hurwitzBox5ForD (-2)).all (reachesIn (hurwitzStepL (-hOmegaSq)) (fun z => decide (z = 0)) 10) = true := by decide
private lemma d4_mw2_box5_zero_mid :
    (hurwitzBox5ForD (-1)).all (reachesIn (hurwitzStepL (-hOmegaSq)) (fun z => decide (z = 0)) 10) = true ∧
    (hurwitzBox5ForD 0).all (reachesIn (hurwitzStepL (-hOmegaSq)) (fun z => decide (z = 0)) 10) = true ∧
    (hurwitzBox5ForD 1).all (reachesIn (hurwitzStepL (-hOmegaSq)) (fun z => decide (z = 0)) 10) = true := by decide
private lemma d4_mw2_box5_zero_hi :
    (hurwitzBox5ForD 2).all (reachesIn (hurwitzStepL (-hOmegaSq)) (fun z => decide (z = 0)) 10) = true ∧
    (hurwitzBox5ForD 3).all (reachesIn (hurwitzStepL (-hOmegaSq)) (fun z => decide (z = 0)) 10) = true ∧
    (hurwitzBox5ForD 4).all (reachesIn (hurwitzStepL (-hOmegaSq)) (fun z => decide (z = 0)) 10) = true := by decide

private lemma d4_hi_box5_lo :
    (hurwitzBox5ForD (-4)).all (reachesIn (hurwitzStepL hI) (fun z => decide (z ∈ iLPeriodic10)) 7) = true ∧
    (hurwitzBox5ForD (-3)).all (reachesIn (hurwitzStepL hI) (fun z => decide (z ∈ iLPeriodic10)) 7) = true ∧
    (hurwitzBox5ForD (-2)).all (reachesIn (hurwitzStepL hI) (fun z => decide (z ∈ iLPeriodic10)) 7) = true := by decide
private lemma d4_hi_box5_mid :
    (hurwitzBox5ForD (-1)).all (reachesIn (hurwitzStepL hI) (fun z => decide (z ∈ iLPeriodic10)) 7) = true ∧
    (hurwitzBox5ForD 0).all (reachesIn (hurwitzStepL hI) (fun z => decide (z ∈ iLPeriodic10)) 7) = true ∧
    (hurwitzBox5ForD 1).all (reachesIn (hurwitzStepL hI) (fun z => decide (z ∈ iLPeriodic10)) 7) = true := by decide
private lemma d4_hi_box5_hi :
    (hurwitzBox5ForD 2).all (reachesIn (hurwitzStepL hI) (fun z => decide (z ∈ iLPeriodic10)) 7) = true ∧
    (hurwitzBox5ForD 3).all (reachesIn (hurwitzStepL hI) (fun z => decide (z ∈ iLPeriodic10)) 7) = true ∧
    (hurwitzBox5ForD 4).all (reachesIn (hurwitzStepL hI) (fun z => decide (z ∈ iLPeriodic10)) 7) = true := by decide

private lemma d4_hk_box5_lo :
    (hurwitzBox5ForD (-4)).all (reachesIn (hurwitzStepL hK) (fun z => decide (z ∈ kLPeriodic9)) 7) = true ∧
    (hurwitzBox5ForD (-3)).all (reachesIn (hurwitzStepL hK) (fun z => decide (z ∈ kLPeriodic9)) 7) = true ∧
    (hurwitzBox5ForD (-2)).all (reachesIn (hurwitzStepL hK) (fun z => decide (z ∈ kLPeriodic9)) 7) = true := by decide
private lemma d4_hk_box5_mid :
    (hurwitzBox5ForD (-1)).all (reachesIn (hurwitzStepL hK) (fun z => decide (z ∈ kLPeriodic9)) 7) = true ∧
    (hurwitzBox5ForD 0).all (reachesIn (hurwitzStepL hK) (fun z => decide (z ∈ kLPeriodic9)) 7) = true ∧
    (hurwitzBox5ForD 1).all (reachesIn (hurwitzStepL hK) (fun z => decide (z ∈ kLPeriodic9)) 7) = true := by decide
private lemma d4_hk_box5_hi :
    (hurwitzBox5ForD 2).all (reachesIn (hurwitzStepL hK) (fun z => decide (z ∈ kLPeriodic9)) 7) = true ∧
    (hurwitzBox5ForD 3).all (reachesIn (hurwitzStepL hK) (fun z => decide (z ∈ kLPeriodic9)) 7) = true ∧
    (hurwitzBox5ForD 4).all (reachesIn (hurwitzStepL hK) (fun z => decide (z ∈ kLPeriodic9)) 7) = true := by decide

private lemma box5_reach_compose {u : Hurwitz} (hu : u.norm = 1) {P : Hurwitz → Bool} {n : ℕ}
    (hstep : ∀ z ∈ hurwitzBox5List, reachesIn (hurwitzStepL u) P n z = true) (q : Hurwitz) :
    ∃ k : ℕ, P ((hurwitzStepL u)^[k] q) = true := by
  obtain ⟨k₁, hk₁⟩ := (hurwitzStep_unit_eventually_box5 hu q).1
  obtain ⟨k₂, _, hk₂⟩ := exists_of_reachesIn (hstep _ ((mem_hurwitzBox5List _).mpr hk₁))
  refine ⟨k₂ + k₁, ?_⟩
  rw [Function.iterate_add_apply]
  exact hk₂

/-- Global infinite-ring convergence & exact periodic attractors across representative units of
orders `2`, `3`, `4`, and `6` under `hurwitzStepL`:
- `-1` (order `2`), `ω²` (order `3`), `-ω` (order `3`), `-ω²` (order `6`): ALL converge globally to `0`;
- `i` (order `4`, commuting with `1 + i`): ALL converge to `iLPeriodic10` (`4` fixed + `3` `2`-cycles);
- `k` (order `4`, chiral non-commuting partner): ALL converge to `kLPeriodic9` (`0` + `2` `4`-cycles). -/
theorem hurwitzStepL_order_class_global_classification :
    (∀ q : Hurwitz, ∃ k : ℕ, (hurwitzStepL (-1))^[k] q = 0) ∧
    (∀ q : Hurwitz, ∃ k : ℕ, (hurwitzStepL hOmegaSq)^[k] q = 0) ∧
    (∀ q : Hurwitz, ∃ k : ℕ, (hurwitzStepL (-hOmega))^[k] q = 0) ∧
    (∀ q : Hurwitz, ∃ k : ℕ, (hurwitzStepL (-hOmegaSq))^[k] q = 0) ∧
    (∀ q : Hurwitz, ∃ k : ℕ, (hurwitzStepL hI)^[k] q ∈ iLPeriodic10) ∧
    (∀ q : Hurwitz, ∃ k : ℕ, (hurwitzStepL hK)^[k] q ∈ kLPeriodic9) ∧
    (iLPeriodic10.Nodup ∧ iLPeriodic10.length = 10 ∧
      (∀ z ∈ iLPeriodic10, (hurwitzStepL hI)^[2] z = z)) ∧
    (kLPeriodic9.Nodup ∧ kLPeriodic9.length = 9 ∧
      (∀ z ∈ kLPeriodic9, (hurwitzStepL hK)^[4] z = z)) := by
  have hm1_norm : (-1 : Hurwitz).norm = 1 := by rw [norm_neg, norm_one]
  have hmw_norm : (-hOmega).norm = 1 := by rw [norm_neg, norm_hOmega]
  have hmw2_norm : (-hOmegaSq).norm = 1 := by rw [norm_neg, norm_hOmegaSq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide⟩
  · intro q
    obtain ⟨k, hk⟩ := box5_reach_compose hm1_norm
      (d4Box5_all_of_slices _ d4_m1_box5_zero_lo.1 d4_m1_box5_zero_lo.2.1 d4_m1_box5_zero_lo.2.2
        d4_m1_box5_zero_mid.1 d4_m1_box5_zero_mid.2.1 d4_m1_box5_zero_mid.2.2
        d4_m1_box5_zero_hi.1 d4_m1_box5_zero_hi.2.1 d4_m1_box5_zero_hi.2.2) q
    exact ⟨k, decide_eq_true_eq.mp hk⟩
  · intro q
    obtain ⟨k, hk⟩ := box5_reach_compose norm_hOmegaSq
      (d4Box5_all_of_slices _ d4_w2_box5_zero_lo.1 d4_w2_box5_zero_lo.2.1 d4_w2_box5_zero_lo.2.2
        d4_w2_box5_zero_mid.1 d4_w2_box5_zero_mid.2.1 d4_w2_box5_zero_mid.2.2
        d4_w2_box5_zero_hi.1 d4_w2_box5_zero_hi.2.1 d4_w2_box5_zero_hi.2.2) q
    exact ⟨k, decide_eq_true_eq.mp hk⟩
  · intro q
    obtain ⟨k, hk⟩ := box5_reach_compose hmw_norm
      (d4Box5_all_of_slices _ d4_mw_box5_zero_lo.1 d4_mw_box5_zero_lo.2.1 d4_mw_box5_zero_lo.2.2
        d4_mw_box5_zero_mid.1 d4_mw_box5_zero_mid.2.1 d4_mw_box5_zero_mid.2.2
        d4_mw_box5_zero_hi.1 d4_mw_box5_zero_hi.2.1 d4_mw_box5_zero_hi.2.2) q
    exact ⟨k, decide_eq_true_eq.mp hk⟩
  · intro q
    obtain ⟨k, hk⟩ := box5_reach_compose hmw2_norm
      (d4Box5_all_of_slices _ d4_mw2_box5_zero_lo.1 d4_mw2_box5_zero_lo.2.1 d4_mw2_box5_zero_lo.2.2
        d4_mw2_box5_zero_mid.1 d4_mw2_box5_zero_mid.2.1 d4_mw2_box5_zero_mid.2.2
        d4_mw2_box5_zero_hi.1 d4_mw2_box5_zero_hi.2.1 d4_mw2_box5_zero_hi.2.2) q
    exact ⟨k, decide_eq_true_eq.mp hk⟩
  · intro q
    obtain ⟨k, hk⟩ := box5_reach_compose norm_hI
      (d4Box5_all_of_slices _ d4_hi_box5_lo.1 d4_hi_box5_lo.2.1 d4_hi_box5_lo.2.2
        d4_hi_box5_mid.1 d4_hi_box5_mid.2.1 d4_hi_box5_mid.2.2
        d4_hi_box5_hi.1 d4_hi_box5_hi.2.1 d4_hi_box5_hi.2.2) q
    exact ⟨k, decide_eq_true_eq.mp hk⟩
  · intro q
    obtain ⟨k, hk⟩ := box5_reach_compose norm_hK
      (d4Box5_all_of_slices _ d4_hk_box5_lo.1 d4_hk_box5_lo.2.1 d4_hk_box5_lo.2.2
        d4_hk_box5_mid.1 d4_hk_box5_mid.2.1 d4_hk_box5_mid.2.2
        d4_hk_box5_hi.1 d4_hk_box5_hi.2.1 d4_hk_box5_hi.2.2) q
    exact ⟨k, decide_eq_true_eq.mp hk⟩

/-!
===============================================================================
PART 3: EXACT `D₄` CRITICAL RADIUS `N(m) < 4` VS `N(m) = 4` VS `N(m) > 4`
===============================================================================
-/

private lemma sq_emod_eight_of_odd {x : ℤ} (hx : x % 2 = 1) : x ^ 2 % 8 = 1 := by
  have hx' : x = 2 * (x / 2) + 1 := by omega
  set k := x / 2
  have hk2 : k * (k + 1) % 2 = 0 := by
    rcases Int.emod_two_eq_zero_or_one k with hk | hk <;>
      simp [Int.mul_emod, Int.add_emod, hk]
  obtain ⟨t, ht⟩ := Int.dvd_iff_emod_eq_zero.mpr hk2
  have hsq : x ^ 2 = 8 * t + 1 := by
    calc x ^ 2 = (2 * k + 1) ^ 2 := by rw [hx']
      _ = 4 * (k * (k + 1)) + 1 := by ring
      _ = 4 * (2 * t) + 1 := by rw [ht]
      _ = 8 * t + 1 := by ring
  omega

private lemma two_mul_dvd (z : Hurwitz) :
    2 ∣ ((2 : Hurwitz) * z).a ∧ 2 ∣ ((2 : Hurwitz) * z).b ∧
    2 ∣ ((2 : Hurwitz) * z).c ∧ 2 ∣ ((2 : Hurwitz) * z).d := by
  simp only [two_mul, add_a, add_b, add_c, add_d]
  exact ⟨⟨z.a, by ring⟩, ⟨z.b, by ring⟩, ⟨z.c, by ring⟩, ⟨z.d, by ring⟩⟩

private lemma hurwitz_two_mul_inj {x y : Hurwitz} (h : (2 : Hurwitz) * x = (2 : Hurwitz) * y) :
    x = y := by
  have ha := congrArg Hurwitz.a h
  have hb := congrArg Hurwitz.b h
  have hc := congrArg Hurwitz.c h
  have hd := congrArg Hurwitz.d h
  simp only [two_mul, add_a, add_b, add_c, add_d] at ha hb hc hd
  ext <;> omega

/-- **Hurwitz `N = 4` `2`-Divisibility Dichotomy (`hurwitz_norm_four_dvd_two`)**:
Every Hurwitz quaternion `m` of norm `4` is divisible by `2` in `ℋ_H` (`m = 2 * hurwitzHalf m`).
Consequently ZERO `2`-indivisible Hurwitz multipliers of norm `4` exist! -/
theorem hurwitz_norm_four_dvd_two {m : Hurwitz} (hm : m.norm = 4) :
    2 ∣ m.a ∧ 2 ∣ m.b ∧ 2 ∣ m.c ∧ 2 ∣ m.d := by
  have h4 := four_mul_normZ m
  have hmz : m.normZ = 4 := by rw [← norm_cast, hm]; rfl
  rw [hmz] at h4
  have hd_even : m.d % 2 = 0 := by
    by_contra hne
    have hdo : m.d % 2 = 1 := by omega
    have hx0 := sq_emod_eight_of_odd (x := 2 * m.a + m.d) (by omega)
    have hx1 := sq_emod_eight_of_odd (x := 2 * m.b + m.d) (by omega)
    have hx2 := sq_emod_eight_of_odd (x := 2 * m.c + m.d) (by omega)
    have hx3 := sq_emod_eight_of_odd (x := m.d) hdo
    omega
  obtain ⟨k3, hk3⟩ := Int.dvd_iff_emod_eq_zero.mpr hd_even
  set y0 : ℤ := m.a + k3
  set y1 : ℤ := m.b + k3
  set y2 : ℤ := m.c + k3
  set y3 : ℤ := k3
  have hy_sum : y0 ^ 2 + y1 ^ 2 + y2 ^ 2 + y3 ^ 2 = 4 := by
    have h4' : 4 * (y0 ^ 2 + y1 ^ 2 + y2 ^ 2 + y3 ^ 2) = 16 := by
      calc 4 * (y0 ^ 2 + y1 ^ 2 + y2 ^ 2 + y3 ^ 2)
          = (2 * m.a + m.d) ^ 2 + (2 * m.b + m.d) ^ 2 + (2 * m.c + m.d) ^ 2 + m.d ^ 2 := by
              rw [hk3]; simp only [y0, y1, y2, y3]; ring
        _ = 16 := by linarith
    omega
  have hmod4 : ∀ z : ℤ, z ^ 2 % 4 = z % 2 := by
    intro z
    set q := z / 2
    rcases Int.emod_two_eq_zero_or_one z with h | h
    · have hz : z = 2 * q := by omega
      have hsq : z ^ 2 = 4 * q ^ 2 := by rw [hz]; ring
      omega
    · have hz : z = 2 * q + 1 := by omega
      have hsq : z ^ 2 = 4 * (q ^ 2 + q) + 1 := by rw [hz]; ring
      omega
  have hp : (y0 % 2 + y1 % 2 + y2 % 2 + y3 % 2) % 4 = 0 := by
    have hadd : (y0 ^ 2 + y1 ^ 2 + y2 ^ 2 + y3 ^ 2) % 4 =
        (y0 ^ 2 % 4 + y1 ^ 2 % 4 + y2 ^ 2 % 4 + y3 ^ 2 % 4) % 4 := by
      simp [Int.add_emod]
    rw [hy_sum, hmod4, hmod4, hmod4, hmod4] at hadd
    omega
  have hp0 := Int.emod_two_eq_zero_or_one y0
  have hp1 := Int.emod_two_eq_zero_or_one y1
  have hp2 := Int.emod_two_eq_zero_or_one y2
  have hp3 := Int.emod_two_eq_zero_or_one y3
  have hma : m.a = y0 - y3 := by dsimp only [y0, y3]; ring
  have hmb : m.b = y1 - y3 := by dsimp only [y1, y3]; ring
  have hmc : m.c = y2 - y3 := by dsimp only [y2, y3]; ring
  exact ⟨Int.dvd_of_emod_eq_zero (by omega), Int.dvd_of_emod_eq_zero (by omega),
    Int.dvd_of_emod_eq_zero (by omega), ⟨k3, hk3⟩⟩

/-- **Exact `N = 4` Hurwitz Zero-Drift Isometry Theorem (`hurwitz2Step_norm4_isometry`)**:
Because every norm-`4` Hurwitz multiplier `m` is `2 * u` for a unit `u = hurwitzHalf m ∈ 2T`,
on EVERY `2`-indivisible `q : Hurwitz` `hurwitz2StepL m q = u * q` preserves `q.norm` identically!
In particular `m = 2` fixes every `2`-indivisible `q` and `m = 1 + i + j + k = 2ω` induces exact
norm-preserving `6`-cycles at arbitrarily large norm `(2k + 1)²`! -/
theorem hurwitz2Step_norm4_isometry {m : Hurwitz} (hm : m.norm = 4) :
    (hurwitzHalf m).norm = 1 ∧
    m = 2 * hurwitzHalf m ∧
    (∀ q : Hurwitz, ¬(2 ∣ q.a ∧ 2 ∣ q.b ∧ 2 ∣ q.c ∧ 2 ∣ q.d) →
      hurwitz2StepL m q = hurwitzHalf m * q ∧ (hurwitz2StepL m q).norm = q.norm) ∧
    (∀ k : ℕ,
      let qk : Hurwitz := ⟨2 * (k : ℤ) + 1, 0, 0, 0⟩
      qk.norm = (2 * k + 1) ^ 2 ∧
      hurwitz2StepL (2 : Hurwitz) qk = qk ∧
      ((hurwitz2StepL ⟨0, 0, 0, 2⟩)^[6] qk = qk ∧
        ∀ j : ℕ, ((hurwitz2StepL ⟨0, 0, 0, 2⟩)^[j] qk).norm = qk.norm)) := by
  have one_isom : ∀ {n0 : Hurwitz}, n0.norm = 4 →
      (hurwitzHalf n0).norm = 1 ∧
      n0 = 2 * hurwitzHalf n0 ∧
      (∀ q : Hurwitz, ¬(2 ∣ q.a ∧ 2 ∣ q.b ∧ 2 ∣ q.c ∧ 2 ∣ q.d) →
        hurwitz2StepL n0 q = hurwitzHalf n0 * q ∧ (hurwitz2StepL n0 q).norm = q.norm) := by
    intro n0 hn0
    have hdvd := hurwitz_norm_four_dvd_two hn0
    have hn_eq : n0 = 2 * hurwitzHalf n0 := (two_mul_hurwitzHalf hdvd).symm
    have hu_norm : (hurwitzHalf n0).norm = 1 := by
      have h4 := four_mul_norm_hurwitzHalf hdvd
      rw [hn0] at h4
      omega
    refine ⟨hu_norm, hn_eq, fun q hq => ?_⟩
    have hmul_eq : n0 * q = 2 * (hurwitzHalf n0 * q) := by conv_lhs => rw [hn_eq, mul_assoc]
    have hev_prod : 2 ∣ (n0 * q).a ∧ 2 ∣ (n0 * q).b ∧ 2 ∣ (n0 * q).c ∧ 2 ∣ (n0 * q).d := by
      rw [hmul_eq]; exact two_mul_dvd _
    have hrep0 : hurwitzMod2Rep (n0 * q) = 0 := by
      apply hurwitzMod2Rep_unique (r := 0) (by decide)
      simpa using hev_prod
    have hstep : hurwitz2StepL n0 q = hurwitzHalf (n0 * q) := by
      unfold hurwitz2StepL; simp only [hq, ↓reduceIte, hrep0, add_zero]
    have hhalf : hurwitzHalf (n0 * q) = hurwitzHalf n0 * q := by
      apply hurwitz_two_mul_inj
      rw [two_mul_hurwitzHalf hev_prod, hmul_eq]
    have hval : hurwitz2StepL n0 q = hurwitzHalf n0 * q := hstep.trans hhalf
    refine ⟨hval, ?_⟩
    rw [hval, Hurwitz.norm_mul, hu_norm, one_mul]
  obtain ⟨hu_norm, hm_eq, hm_isom⟩ := one_isom hm
  refine ⟨hu_norm, hm_eq, hm_isom, ?_⟩
  intro k
  set qk : Hurwitz := ⟨2 * (k : ℤ) + 1, 0, 0, 0⟩
  have hqk_norm : qk.norm = (2 * k + 1) ^ 2 := by
    zify; rw [norm_cast]; unfold normZ qk; ring
  have hqk_odd : ¬(2 ∣ qk.a ∧ 2 ∣ qk.b ∧ 2 ∣ qk.c ∧ 2 ∣ qk.d) := by
    rintro ⟨⟨t, ht⟩, _⟩; dsimp only [qk] at ht; omega
  have m2_norm : (2 : Hurwitz).norm = 4 := by decide
  have m2_half : hurwitzHalf 2 = 1 := by decide
  have mw_norm : (⟨0, 0, 0, 2⟩ : Hurwitz).norm = 4 := by decide
  have mw_half : hurwitzHalf ⟨0, 0, 0, 2⟩ = hOmega := by decide
  have unit_mul_odd : ∀ u : Hurwitz, u.norm = 1 →
      ¬(2 ∣ (u * qk).a ∧ 2 ∣ (u * qk).b ∧ 2 ∣ (u * qk).c ∧ 2 ∣ (u * qk).d) := by
    intro u hu ⟨⟨a', ha'⟩, ⟨b', hb'⟩, ⟨c', hc'⟩, ⟨d', hd'⟩⟩
    have hev_norm : Even (u * qk).norm := by
      have h2d : 2 ∣ (u * qk).d := ⟨d', hd'⟩
      have h2s : 2 ∣ (u * qk).a + (u * qk).b + (u * qk).c := ⟨a' + b' + c', by omega⟩
      exact (even_norm_iff (u * qk)).mpr
        ⟨Int.even_iff.mpr (Int.emod_eq_zero_of_dvd h2d),
         Int.even_iff.mpr (Int.emod_eq_zero_of_dvd h2s)⟩
    rw [Hurwitz.norm_mul, hu, one_mul, hqk_norm] at hev_norm
    exact (Nat.not_even_iff_odd.mpr (Odd.pow ⟨k, rfl⟩)) hev_norm
  have step_pow : ∀ j : ℕ, (hurwitz2StepL ⟨0, 0, 0, 2⟩)^[j] qk = hOmega ^ j * qk := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ', Function.comp_apply, ih]
      have huj : (hOmega ^ j).norm = 1 := by rw [Hurwitz.norm_pow, norm_hOmega, one_pow]
      have hj_odd := unit_mul_odd (hOmega ^ j) huj
      have hsub := (one_isom mw_norm).2.2 (hOmega ^ j * qk) hj_odd |>.1
      rw [hsub, mw_half, ← mul_assoc, ← pow_succ']
  have hstep2 : hurwitz2StepL (2 : Hurwitz) qk = qk := by
    have hsub := (one_isom m2_norm).2.2 qk hqk_odd |>.1
    rwa [m2_half, one_mul] at hsub
  have hw6 : hOmega ^ 6 = 1 := by decide
  refine ⟨hqk_norm, hstep2, ?_, ?_⟩
  · rw [step_pow 6, hw6, one_mul]
  · intro j
    rw [step_pow j, Hurwitz.norm_mul, Hurwitz.norm_pow, norm_hOmega, one_pow, one_mul]

/-- **Lipschitz `N = 4` Unbounded Odd-Step Growth (`lipschitz2Step_norm4_unbounded_growth`)**:
In the Lipschitz subring `ℤ[i, j, k]`, `m₄ = 1 + i + j + k = ⟨0, 0, 0, 2⟩` is `2`-indivisible in
`ℤ[i, j, k]` (`m₄.norm = 4`, `(lipCoords m₄).1 % 2 = 1`) despite being divisible by `2` in `ℋ_H`!
Consequently, unlike `N = 2` Lipschitz (`box11`) or `N = 3` Hurwitz (`box27`), `lipschitz2StepL m₄`
grows EVERY odd integer `2k + 1` strictly by `+(4k + 3)`:
`(lipschitz2StepL m₄ (2k + 1)).norm = (2k + 2)² > (2k + 1)²`. -/
theorem lipschitz2Step_norm4_unbounded_growth :
    let m4 := Hurwitz.ofLipschitz 1 1 1 1
    m4 = ⟨0, 0, 0, 2⟩ ∧
    m4.IsLipschitz ∧
    m4.norm = 4 ∧
    ((lipCoords m4).1 % 2 = 1 ∧ 2 ∣ m4.a ∧ 2 ∣ m4.b ∧ 2 ∣ m4.c ∧ 2 ∣ m4.d) ∧
    (∀ k : ℕ,
      let qk := Hurwitz.ofLipschitz (2 * (k : ℤ) + 1) 0 0 0
      qk.IsLipschitz ∧
      qk.norm = (2 * k + 1) ^ 2 ∧
      lipschitz2StepL m4 qk = Hurwitz.ofLipschitz (k + 1) (k + 1) (k + 1) (k + 1) ∧
      (lipschitz2StepL m4 qk).norm = (2 * k + 2) ^ 2 ∧
      (lipschitz2StepL m4 qk).norm = qk.norm + (4 * k + 3) ∧
      qk.norm < (lipschitz2StepL m4 qk).norm) := by
  refine ⟨by decide, ofLipschitz_isLipschitz 1 1 1 1, by decide,
    ⟨by decide, hurwitz_norm_four_dvd_two (by decide)⟩, ?_⟩
  intro k
  set m4 : Hurwitz := Hurwitz.ofLipschitz 1 1 1 1
  set qk : Hurwitz := Hurwitz.ofLipschitz (2 * (k : ℤ) + 1) 0 0 0
  have hm4_raw : m4 = ⟨0, 0, 0, 2⟩ := rfl
  have hqk_raw : qk = ⟨2 * (k : ℤ) + 1, 0, 0, 0⟩ := by
    ext <;> simp [qk, Hurwitz.ofLipschitz]
  have hqk_norm : qk.norm = (2 * k + 1) ^ 2 := by
    zify; rw [norm_cast, hqk_raw]; unfold normZ; ring
  have hprod : m4 * qk = ⟨0, 0, 0, 4 * (k : ℤ) + 2⟩ := by
    rw [hm4_raw, hqk_raw]; (ext <;> simp); ring
  have hlip_qk : (lipCoords qk).1 % 2 = 1 := by
    rw [hqk_raw]; unfold lipCoords; dsimp only; omega
  have hlip_prod : lipCoords (m4 * qk) = (2 * (k : ℤ) + 1, 2 * (k : ℤ) + 1,
      2 * (k : ℤ) + 1, 2 * (k : ℤ) + 1) := by
    rw [hprod]
    simp only [lipCoords, Prod.mk.injEq]
    refine ⟨by omega, by omega, by omega, by omega⟩
  have hrep : lipschitzMod2Rep (m4 * qk) = m4 := by
    have ho : (2 * (k : ℤ) + 1) % 2 = 1 := by omega
    simp only [lipschitzMod2Rep, hlip_prod, ho]; rfl
  have hstep : lipschitz2StepL m4 qk = Hurwitz.ofLipschitz (k + 1) (k + 1) (k + 1) (k + 1) := by
    have hnot : ¬((lipCoords qk).1 % 2 = 0 ∧ (lipCoords qk).2.1 % 2 = 0 ∧
        (lipCoords qk).2.2.1 % 2 = 0 ∧ (lipCoords qk).2.2.2 % 2 = 0) := by
      intro ⟨h1, _⟩; omega
    dsimp only [lipschitz2StepL]
    simp only [hnot, ↓reduceIte]
    rw [hrep, hprod, hm4_raw]
    (ext <;> simp [hurwitzHalf, Hurwitz.ofLipschitz]); omega
  have hnext_norm : (lipschitz2StepL m4 qk).norm = (2 * k + 2) ^ 2 := by
    rw [hstep]
    zify; rw [norm_cast]; unfold normZ Hurwitz.ofLipschitz; ring
  have hdiff_nat : (2 * k + 2) ^ 2 = (2 * k + 1) ^ 2 + (4 * k + 3) := by ring
  refine ⟨ofLipschitz_isLipschitz _ _ _ _, hqk_norm, hstep, hnext_norm, ?_, ?_⟩
  · rw [hnext_norm, hqk_norm, hdiff_nat]
  · rw [hnext_norm, hqk_norm, hdiff_nat]; omega

/-- **Universal Supercritical `N = 5` Odd-Step Expansion Theorem (`hurwitz2Step_norm5_expansion`)**:
For EVERY norm-`5` Hurwitz multiplier `m` (all `144` multipliers, e.g. `m = 2 + i = ⟨2, 1, 0, 0⟩`)
and EVERY `2`-indivisible `q : Hurwitz` with `41 ≤ q.norm`:
BOTH `q.norm < (hurwitz2StepL m q).norm` AND `q.norm < (hurwitz2StepR m q).norm` strictly! -/
theorem hurwitz2Step_norm5_expansion {m q : Hurwitz} (hm : m.norm = 5)
    (hq41 : 41 ≤ q.norm) (hq_odd : ¬(2 ∣ q.a ∧ 2 ∣ q.b ∧ 2 ∣ q.c ∧ 2 ∣ q.d)) :
    q.norm < (hurwitz2StepL m q).norm ∧ q.norm < (hurwitz2StepR m q).norm := by
  have one_side : ∀ (p s : Hurwitz), p.norm = 5 * q.norm →
      s = hurwitzHalf (p + hurwitzMod2Rep p) → q.norm < s.norm := by
    intro p s hp_norm hs
    have h4s : 4 * s.norm = (p + hurwitzMod2Rep p).norm := by
      rw [hs]; exact four_mul_norm_hurwitzHalf (hurwitzMod2Rep_add_even p)
    have hcs := normZ_add_cauchy_schwarz p (hurwitzMod2Rep p)
    have hr2 : (hurwitzMod2Rep p).norm ≤ 2 := hurwitzMod2Rep_norm_le_two p
    have hpr_cast : ((p + hurwitzMod2Rep p).norm : ℤ) = (p + hurwitzMod2Rep p).normZ := norm_cast _
    have hp_cast : (p.norm : ℤ) = p.normZ := norm_cast _
    have hr_cast : ((hurwitzMod2Rep p).norm : ℤ) = (hurwitzMod2Rep p).normZ := norm_cast _
    have hq_cast : (q.norm : ℤ) = q.normZ := norm_cast _
    have hpZ : p.normZ = 5 * q.normZ := by omega
    have hrZ : (hurwitzMod2Rep p).normZ ≤ 2 := by omega
    have hr0 : 0 ≤ (hurwitzMod2Rep p).normZ := normZ_nonneg _
    have hq0 : 0 ≤ q.normZ := normZ_nonneg _
    have hqZ41 : 41 ≤ q.normZ := by omega
    have h4sZ : 4 * (s.norm : ℤ) = (p + hurwitzMod2Rep p).normZ := by omega
    by_contra hle
    have hleZ : (p + hurwitzMod2Rep p).normZ ≤ 4 * q.normZ := by omega
    have hgap : q.normZ + (hurwitzMod2Rep p).normZ ≤
        -( (p + hurwitzMod2Rep p).normZ - p.normZ - (hurwitzMod2Rep p).normZ ) := by
      linarith only [hpZ, hleZ]
    have hnn : 0 ≤ q.normZ + (hurwitzMod2Rep p).normZ := by linarith only [hq0, hr0]
    have hsq1 : q.normZ ^ 2 ≤
        ((p + hurwitzMod2Rep p).normZ - p.normZ - (hurwitzMod2Rep p).normZ) ^ 2 := by
      nlinarith only [hgap, hnn, hq0, hr0]
    have hbound : 4 * p.normZ * (hurwitzMod2Rep p).normZ ≤ 40 * q.normZ := by
      rw [hpZ]; nlinarith only [hrZ, hq0]
    nlinarith only [hsq1, hcs, hbound, hqZ41]
  have hpL : (m * q).norm = 5 * q.norm := by rw [norm_mul, hm]
  have hpR : (q * m).norm = 5 * q.norm := by rw [norm_mul, hm, mul_comm]
  constructor
  · have hL : hurwitz2StepL m q = hurwitzHalf (m * q + hurwitzMod2Rep (m * q)) := by
      unfold hurwitz2StepL; simp only [hq_odd, ↓reduceIte]
    exact one_side (m * q) (hurwitz2StepL m q) hpL hL
  · have hR : hurwitz2StepR m q = hurwitzHalf (q * m + hurwitzMod2Rep (q * m)) := by
      unfold hurwitz2StepR; simp only [hq_odd, ↓reduceIte]
    exact one_side (q * m) (hurwitz2StepR m q) hpR hR

/-- **Exact `D₄` Critical Radius Trichotomy (`N = 3 < 4` vs `N = 4` vs `N = 5 > 4`)**:
1. Subcritical `N = 3` (`m₃ = 1 + i + j = ⟨1, 1, 1, 0⟩`): universal contraction for `28 ≤ q.norm`
   and `{N ≤ 27}` forward-invariance (`hurwitz2Step_norm3_contraction_box27`);
2. Critical `N = 4` (`m₄ = 1 + i + j + k = ⟨0, 0, 0, 2⟩`): ZERO `2`-indivisible Hurwitz multipliers
   exist (`m` even → norm-preserving isometry in `ℋ_H`), while Lipschitz `ℤ[i, j, k]` realizes
   unbounded `+(4k + 3)` odd-step norm growth on `(2k + 1)`;
3. Supercritical `N = 5` (`m₅ = 2 + i = ⟨2, 1, 0, 0⟩`): universal strict expansion on every
   `2`-indivisible `q` with `41 ≤ q.norm`, witnessed by an explicit monotone climb from `3 + 2i + 2j`
   (`17 → 25 → 33 → 39 → 53 → 67 → 83 → 101`). -/
theorem d4_quaternionic_critical_radius_trichotomy :
    let m3 : Hurwitz := ⟨1, 1, 1, 0⟩
    let m4 : Hurwitz := ⟨0, 0, 0, 2⟩
    let m5 : Hurwitz := ⟨2, 1, 0, 0⟩
    (m3.norm = 3 ∧
      ∀ q : Hurwitz, (28 ≤ q.norm → (hurwitz2StepL m3 q).norm < q.norm) ∧
        (q.norm ≤ 27 → (hurwitz2StepL m3 q).norm ≤ 27)) ∧
    (m4.norm = 4 ∧
      (∀ m : Hurwitz, m.norm = 4 → 2 ∣ m.a ∧ 2 ∣ m.b ∧ 2 ∣ m.c ∧ 2 ∣ m.d) ∧
      (∀ k : ℕ, ((hurwitz2StepL m4)^[6] ⟨2 * (k : ℤ) + 1, 0, 0, 0⟩ = ⟨2 * (k : ℤ) + 1, 0, 0, 0⟩)) ∧
      (∀ k : ℕ,
        let qk := Hurwitz.ofLipschitz (2 * (k : ℤ) + 1) 0 0 0
        (lipschitz2StepL m4 qk).norm = qk.norm + (4 * k + 3) ∧
        qk.norm < (lipschitz2StepL m4 qk).norm)) ∧
    (m5.norm = 5 ∧
      (∀ q : Hurwitz, 41 ≤ q.norm → ¬(2 ∣ q.a ∧ 2 ∣ q.b ∧ 2 ∣ q.c ∧ 2 ∣ q.d) →
        q.norm < (hurwitz2StepL m5 q).norm ∧ q.norm < (hurwitz2StepR m5 q).norm) ∧
      (((⟨3, 2, 2, 0⟩ : Hurwitz)).norm = 17 ∧
        ((hurwitz2StepL m5)^[1] ⟨3, 2, 2, 0⟩).norm = 25 ∧
        ((hurwitz2StepL m5)^[2] ⟨3, 2, 2, 0⟩).norm = 33 ∧
        ((hurwitz2StepL m5)^[3] ⟨3, 2, 2, 0⟩).norm = 39 ∧
        ((hurwitz2StepL m5)^[4] ⟨3, 2, 2, 0⟩).norm = 53 ∧
        ((hurwitz2StepL m5)^[5] ⟨3, 2, 2, 0⟩).norm = 67 ∧
        ((hurwitz2StepL m5)^[6] ⟨3, 2, 2, 0⟩).norm = 83 ∧
        ((hurwitz2StepL m5)^[7] ⟨3, 2, 2, 0⟩).norm = 101)) := by
  refine ⟨⟨by decide, fun q => ⟨fun h28 => ((hurwitz2Step_norm3_contraction_box27 (u := ⟨1, 1, 1, 0⟩)
      (q := q) (by decide)).1 h28).1, fun h27 => ((hurwitz2Step_norm3_contraction_box27 (u := ⟨1, 1, 1, 0⟩)
      (q := q) (by decide)).2 h27).1⟩⟩, ?_, ?_⟩
  · refine ⟨by decide, fun _ hm => hurwitz_norm_four_dvd_two hm, ?_, ?_⟩
    · intro k; exact (hurwitz2Step_norm4_isometry (m := ⟨0, 0, 0, 2⟩) (by decide)).2.2.2 k |>.2.2.1
    · intro k
      have h := lipschitz2Step_norm4_unbounded_growth.2.2.2.2 k
      exact ⟨h.2.2.2.2.1, h.2.2.2.2.2⟩
  · refine ⟨by decide, fun q hq41 hq_odd =>
      hurwitz2Step_norm5_expansion (m := ⟨2, 1, 0, 0⟩) (by decide) hq41 hq_odd, by decide⟩

/-!
===============================================================================
PART 4: MASTER CAPSTONE THEOREM
===============================================================================
-/

/-- **Master Capstone (`hurwitz_binary_tetrahedral_and_d4_crit_radius_master`)**:
Unifies the complete `24`-element `D₄` Binary Tetrahedral Group `2T`, chiral `(1 + i)` vs `(1 - i)`
conjugation with global order-class convergence/cycles, and the exact `N = 3 < 4` vs `N = 4` vs
`N = 5 > 4` quaternionic Collatz critical radius transition. -/
theorem hurwitz_binary_tetrahedral_and_d4_crit_radius_master :
    -- 1. Binary tetrahedral group `2T` (`8 + 16 = 24`, closure, inverse = conj, `1+1+6+8+8=24`)
    (hurwitzUnits24List.Nodup ∧ hurwitzUnits24List.length = 24 ∧
      halfIntUnits16List.Nodup ∧ halfIntUnits16List.length = 16 ∧
      (∀ q : Hurwitz, q.norm = 1 ↔ (q.IsLipschitz ∧ q ∈ lipschitzUnits8List) ∨
        (¬ q.IsLipschitz ∧ q ∈ halfIntUnits16List)) ∧
      (∀ u ∈ hurwitzUnits24List, ∀ v ∈ hurwitzUnits24List, u * v ∈ hurwitzUnits24List) ∧
      (∀ u ∈ hurwitzUnits24List, u.conj ∈ hurwitzUnits24List ∧ u * u.conj = 1 ∧ u.conj * u = 1) ∧
      (hI * hJ ≠ hJ * hI) ∧
      (hurwitzUnits24List.filter (fun u => hurwitzUnitOrder u == 1)).length = 1 ∧
      (hurwitzUnits24List.filter (fun u => hurwitzUnitOrder u == 2)).length = 1 ∧
      (hurwitzUnits24List.filter (fun u => hurwitzUnitOrder u == 4)).length = 6 ∧
      (hurwitzUnits24List.filter (fun u => hurwitzUnitOrder u == 3)).length = 8 ∧
      (hurwitzUnits24List.filter (fun u => hurwitzUnitOrder u == 6)).length = 8) ∧
    -- 2. Chiral `π = 1 + i` vs `π̄ = 1 - i` conjugation, non-conjugacy at `j`, & order-class cycles
    ((∀ u q : Hurwitz, (hurwitzStepL u q).conj = hurwitzStepConjR u.conj q.conj) ∧
      (¬ ∃ φ : Hurwitz ≃ Hurwitz, ∀ q : Hurwitz, φ (hurwitzStepL hJ q) = hurwitzStepR hJ (φ q)) ∧
      (∀ {u q : Hurwitz}, u.norm = 1 → 6 ≤ q.norm → (hurwitzStepConjR u q).norm < q.norm) ∧
      (∀ q : Hurwitz, ∃ k : ℕ, (hurwitzStepL (-1))^[k] q = 0) ∧
      (∀ q : Hurwitz, ∃ k : ℕ, (hurwitzStepL hOmegaSq)^[k] q = 0) ∧
      (∀ q : Hurwitz, ∃ k : ℕ, (hurwitzStepL (-hOmega))^[k] q = 0) ∧
      (∀ q : Hurwitz, ∃ k : ℕ, (hurwitzStepL (-hOmegaSq))^[k] q = 0) ∧
      (∀ q : Hurwitz, ∃ k : ℕ, (hurwitzStepL hI)^[k] q ∈ iLPeriodic10) ∧
      (∀ q : Hurwitz, ∃ k : ℕ, (hurwitzStepL hK)^[k] q ∈ kLPeriodic9)) ∧
    -- 3. Exact `D₄` critical radius `N = 3 < 4` vs `N = 4` vs `N = 5 > 4`
    ((∀ m : Hurwitz, m.norm = 4 → 2 ∣ m.a ∧ 2 ∣ m.b ∧ 2 ∣ m.c ∧ 2 ∣ m.d) ∧
      (∀ {m : Hurwitz}, m.norm = 4 → ∀ q : Hurwitz, ¬(2 ∣ q.a ∧ 2 ∣ q.b ∧ 2 ∣ q.c ∧ 2 ∣ q.d) →
        (hurwitz2StepL m q).norm = q.norm) ∧
      (∀ k : ℕ,
        let qk := Hurwitz.ofLipschitz (2 * (k : ℤ) + 1) 0 0 0
        qk.norm < (lipschitz2StepL (Hurwitz.ofLipschitz 1 1 1 1) qk).norm) ∧
      (∀ {m q : Hurwitz}, m.norm = 3 → 28 ≤ q.norm → (hurwitz2StepL m q).norm < q.norm) ∧
      (∀ {m q : Hurwitz}, m.norm = 5 → 41 ≤ q.norm → ¬(2 ∣ q.a ∧ 2 ∣ q.b ∧ 2 ∣ q.c ∧ 2 ∣ q.d) →
        q.norm < (hurwitz2StepL m q).norm ∧ q.norm < (hurwitz2StepR m q).norm)) := by
  have hg := hurwitzUnits_group_closure_and_inv
  have hp := binary_tetrahedral_order_partition
  have hc := hurwitz_chiral_unit_duality_and_non_conjugacy
  have ho := hurwitzStepL_order_class_global_classification
  refine ⟨⟨hurwitzUnits24List_nodup_and_length.1, hurwitzUnits24List_nodup_and_length.2,
    halfIntUnits16List_nodup_and_length.1, halfIntUnits16List_nodup_and_length.2,
    d4_unit_dichotomy, hg.2.1, hg.2.2.2.1, hg.2.2.2.2.1.2.2,
    hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1⟩,
    ⟨hurwitzStepL_conj_eq_stepConjR, hc.2.2, hc.1, ho.1, ho.2.1, ho.2.2.1, ho.2.2.2.1,
      ho.2.2.2.2.1, ho.2.2.2.2.2.1⟩,
    ⟨fun _ hm => hurwitz_norm_four_dvd_two hm,
     fun hm q hq => (hurwitz2Step_norm4_isometry hm).2.2.1 q hq |>.2,
     fun k => (lipschitz2Step_norm4_unbounded_growth.2.2.2.2 k).2.2.2.2.2,
     fun hm h28 => (hurwitz2Step_norm3_contraction_box27 hm).1 h28 |>.1,
     fun hm h41 hodd => hurwitz2Step_norm5_expansion hm h41 hodd⟩⟩

end Collatz.HurwitzBinaryTetrahedralGroupAndD4CollatzCritRadius

end

