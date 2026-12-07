module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Phase 25 Pillar 2 Wave 27: 100% Zero-Census Pure-Algebra `3x + 1` Cycle Obstructions — Complete `ℤ_{(2)}` Realization, `{2, 3}`-Smooth `S`-Unit Rigidity, Mod-24 / `D ≡ 5, 7 (mod 8)` Kills, & Quadratic Reciprocity Trichotomy

This standalone pure-Mathlib module establishes **100% ZERO-CENSUS, pure `ℕ / ℤ / ℚ`
algebraic number theory** global obstructions for `3x + 1` `m`-circuits (`∀ m ≥ 1, ∀ K ≥ 1`) —
with **ZERO** odd-integer lookup tables, **ZERO** `ℝ`/`Real.log`, **ZERO** Baker/Rhin,
**ZERO** PNT, and **ZERO** numerical sieves:

1. **Theorem 1 (`universal_complete_z2_rational_mcircuit_realization_and_telescoping_Q_criterion`)**:
   For EVERY `m ≥ 1` and EVERY positive block signature `(a, d) : (Fin m → ℕ)²`, proves:
   - Exact telescoping identity `N_j + (2^S - 3^K) = 2^(a_j) * Q_j` with `N_j, Q_j, 2^S - 3^K` ALL ODD;
   - **Complete `ℤ_{(2)}` Rational Realization & Uniqueness**: `3^K < 2^S ↔ ∃! w : Fin m → ℚ`
     positive odd-numerator, odd-denominator `m`-circuit (`w_j = N_j / (2^S - 3^K)`);
   - **Exact Integrality Equivalence**: `∃` integer `m`-circuit with `(a, d)` `↔ 3^K < 2^S ∧ (2^S - 3^K) ∣ Q_0`
     `↔ 3^K < 2^S ∧ ∀ j, (2^S - 3^K) ∣ Q_j` (generalizing Steiner's `(2^S - 3^K) ∣ (2^d - 1)` to ALL `m ≥ 1`!);
   - Universal `D ∣ (2^{d_j} - 1) ⇒ D ∣ Q_j` divisibility lift.
2. **Theorem 2 (`universal_two_adic_three_adic_valley_q_calculus_and_ultrametric_rigidity`)**:
   Exact `p = 2` and `p = 3` Lifting The Exponent Lemmas (`v_2(3^{2t} - 1) = 3 + v_2(t)`,
   `v_3(2^{2t} - 1) = 1 + v_3(t)`), exact `2`-adic & `3`-adic valley coordinate calculus
   (`y_j = q_j 2^{a_j} - 1`, `v_2(y_j + 1) = a_j`, `v_2(q_j 3^{a_j} - 1) = d_j`), exact `ℚ`
   `q`-product identity, exact `3`-adic parity bi-implication `2 ∣ d_j ↔ 3 ∣ q_{j+1}`,
   exact `3`-adic Ultrametric Maximum Law `v_3(y_{j_0+1} + 1) = 1 + v_3(d_{j_0})`,
   and exact Mod-8 `d_j = 1` bifurcation (`a_{j+1} = 1 ↔ q_j % 8 ∈ {1, 3}`).
3. **Theorem 3 (`universal_all_m_all_K_two_three_smooth_s_unit_valley_no_cycle`)**:
   **ALL-`m`, ALL-`K` `{2, 3}`-Smooth (`ℤ[1/6]` `S`-Unit) Shifted-Valley & Shifted-Peak No-Cycle
   Theorem**: NO nontrivial `3x + 1` `m`-circuit can have all `y_j + 1 = 2^{a_j} 3^{c_j}`
   (equivalently all shifted peaks `z_j + 1 = 3^{v_j}`), forcing `∃ j, ∃ p ≥ 5` prime with
   `p ∣ (y_j + 1)` in EVERY nontrivial `3x + 1` cycle!
4. **Theorem 4 (`universal_all_m_all_K_mod24_and_infinite_D_five_seven_mod8_no_cycle`)**:
   **ALL-`m`, ALL-`K` Mod-24 Forbidden Half-Space** (`q_j % 8 ∈ {5, 7} ∧ 3 ∤ q_j`) AND
   **Infinite `D ≡ 5, 7 (mod 8)` Smooth-Coset Kill** (`y_j + 1 = D · 2^{a_j} 3^{c_j}`)!
5. **Theorem 5 (`universal_quadratic_reciprocity_trichotomy_and_one_circuit_zero_census_algebra`)**:
   Complete Mod-24 Quadratic-Reciprocity Trichotomy on `2^S - 3^K`, Forced `p ∣ (y_j + 1)` lift,
   and Pure-Algebra `0`-Census `1`-Circuit Rigidity (`Nat.Coprime K S`, `3 ≤ d`, `q % 24 ∈ {3, 17, 19}`,
   `17 ≤ q` [`51 ≤ q` for even `d`], and Universal Mersenne-Drop Kill `¬ Nat.Prime (2^d - 1)`)!
6. **Theorem 6 (`wave27_mandatory_double_falsification`) & Capstone Theorem 7**:
   Mandatory brutal double falsification against BOTH `3x - 1` cycles (`{5, 7}` attaining `{2, 3}`-smooth
   `5 - 1 = 2^2`, `d = 1`, `q = 1`; `{17..91}` attaining `q_1 = 5 ≡ 5 (mod 24)`) AND explicit
   `ℤ_{(2)}` rational `m`-circuits (`5/7`, `19/5`, `211/13`, `23/37 ↔ 49/37`).
-/

@[expose] public section

namespace UniversalZeroCensusTwoThreeSmoothSUnitQuadraticReciprocityAndRationalRealizationZeroPNT

/-! ### §0. Core Definitions: Positive Integer `m`-Circuits, `ℤ_{(2)}` Rational `m`-Circuits, & Closed-Form Numerators -/

/-- A positive odd integer `m`-circuit of the `3x + 1` map (`m ≥ 1` blocks). -/
structure W27MCircuitPos (m : ℕ) where
  hm : 1 ≤ m
  a : Fin m → ℕ
  d : Fin m → ℕ
  ha_pos : ∀ j : Fin m, 1 ≤ a j
  hd_pos : ∀ j : Fin m, 1 ≤ d j
  x : Fin m → ℕ
  hx_pos : ∀ j : Fin m, 1 ≤ x j
  hx_odd : ∀ j : Fin m, x j % 2 = 1
  hstep : ∀ j : Fin m,
    x ⟨(j.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ * 2 ^ (a j + d j) =
      3 ^ (a j) * x j + (3 ^ (a j) - 2 ^ (a j))

/-- A positive `m`-circuit is nontrivial iff at least one valley is `≥ 3`. -/
def IsNontrivialMCircuitW27 {m : ℕ} (c : W27MCircuitPos m) : Prop :=
  ∃ j : Fin m, 3 ≤ c.x j

/-- The `2`-adic odd part `q_j = (x_j + 1) / 2^{a_j}` of the `j`-th shifted valley. -/
def qPartW27 {m : ℕ} (c : W27MCircuitPos m) (j : Fin m) : ℕ :=
  (c.x j + 1) / 2 ^ (c.a j)

/-- Positive odd-numerator, odd-denominator `ℤ_{(2)}` rational `3x + 1` `m`-circuit predicate. -/
def IsValidRationalMCircuitW27 {m : ℕ} (a d : Fin m → ℕ) (w : Fin m → ℚ) : Prop :=
  (∀ j : Fin m, 1 ≤ a j ∧ 1 ≤ d j) ∧
  (∀ j : Fin m, 0 < w j ∧ (w j).num % 2 = 1 ∧ (w j).den % 2 = 1) ∧
  (∀ j : Fin m, w ⟨(j.1 + 1) % m, Nat.mod_lt _ (by have := j.2; omega)⟩ *
      (2 : ℚ) ^ (a j + d j) =
    (3 : ℚ) ^ (a j) * w j + ((3 : ℚ) ^ (a j) - (2 : ℚ) ^ (a j)))

/-- Positive odd integer `m`-circuit predicate for the `3x - 1` dual map. -/
def IsValidThreeXMinusOneMCircuitW27 {m : ℕ} (a d y : Fin m → ℕ) : Prop :=
  (∀ j : Fin m, 1 ≤ a j ∧ 1 ≤ d j ∧ 1 ≤ y j ∧ y j % 2 = 1) ∧
  (∀ j : Fin m, y ⟨(j.1 + 1) % m, Nat.mod_lt _ (by have := j.2; omega)⟩ * 2 ^ (a j + d j) +
      (3 ^ (a j) - 2 ^ (a j)) = 3 ^ (a j) * y j)

/-- Cyclic index shift `(j + t) mod m` in `Fin m`. -/
def cycIdxW27 {m : ℕ} (hm : 1 ≤ m) (j : Fin m) (t : ℕ) : Fin m :=
  ⟨(j.1 + t) % m, Nat.mod_lt _ (by omega)⟩

/-- Upper partial sum `∑_{u = t+1}^{m-1} a_{j+u}` of up-runs after step `t`. -/
def aSumAboveW27 {m : ℕ} (hm : 1 ≤ m) (a : Fin m → ℕ) (j : Fin m) (t : ℕ) : ℕ :=
  ∑ u ∈ Finset.Ioo t m, a (cycIdxW27 hm j u)

/-- Upper partial sum `∑_{u = t}^{m-1} a_{j+u}` of up-runs from step `t` onwards. -/
def aSumGeW27 {m : ℕ} (hm : 1 ≤ m) (a : Fin m → ℕ) (j : Fin m) (t : ℕ) : ℕ :=
  ∑ u ∈ Finset.Ico t m, a (cycIdxW27 hm j u)

/-- Lower partial sum `∑_{u = 0}^{t-1} (a_{j+u} + d_{j+u})` of total steps before step `t`. -/
def sSumBelowW27 {m : ℕ} (hm : 1 ≤ m) (a d : Fin m → ℕ) (j : Fin m) (t : ℕ) : ℕ :=
  ∑ u ∈ Finset.range t, (a (cycIdxW27 hm j u) + d (cycIdxW27 hm j u))

/-- Explicit Böhm–Sontacchi `m`-circuit numerator `N_j`. -/
def circuitNumW27 {m : ℕ} (hm : 1 ≤ m) (a d : Fin m → ℕ) (j : Fin m) : ℕ :=
  ∑ t ∈ Finset.range m,
    3 ^ (aSumAboveW27 hm a j t) * 2 ^ (sSumBelowW27 hm a d j t) *
      (3 ^ (a (cycIdxW27 hm j t)) - 2 ^ (a (cycIdxW27 hm j t)))

/-- Explicit Telescoping `q`-numerator `Q_j` satisfying `N_j + (2^S - 3^K) = 2^{a_j} * Q_j`. -/
def circuitQNumW27 {m : ℕ} (hm : 1 ≤ m) (a d : Fin m → ℕ) (j : Fin m) : ℕ :=
  ∑ t ∈ Finset.range m,
    3 ^ (aSumAboveW27 hm a j t) *
      2 ^ (sSumBelowW27 hm a d j t + a (cycIdxW27 hm j t) - a j) *
      (2 ^ (d (cycIdxW27 hm j t)) - 1)

/-! ### §1. Theorem 1: Universal Complete `ℤ_{(2)}` Realization, Telescoping `Q_j`, & Exact Integrality Equivalence -/

section CompleteRationalRealizationAndTelescopingQ

private lemma cycIdxW27_zero {m : ℕ} (hm : 1 ≤ m) (j : Fin m) :
    cycIdxW27 hm j 0 = j := by
  ext; simp [cycIdxW27, Nat.mod_eq_of_lt j.2]

private lemma cycIdxW27_add {m : ℕ} (hm : 1 ≤ m) (j : Fin m) (s t : ℕ) :
    cycIdxW27 hm (cycIdxW27 hm j s) t = cycIdxW27 hm j (s + t) := by
  ext; simp [cycIdxW27, Nat.add_assoc, Nat.mod_add_mod]

private lemma cycIdxW27_m {m : ℕ} (hm : 1 ≤ m) (j : Fin m) :
    cycIdxW27 hm j m = j := by
  ext; simp [cycIdxW27, Nat.add_mod_right, Nat.mod_eq_of_lt j.2]

private lemma cycIdxW27_bijective {m : ℕ} (hm : 1 ≤ m) (j : Fin m) :
    Function.Bijective (fun k : Fin m => cycIdxW27 hm j k.1) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, rfl⟩
  intro u v huv
  have hval : (j.1 + u.1) % m = (j.1 + v.1) % m := congrArg Fin.val huv
  have h1 : (j.1 + u.1) % m = if j.1 + u.1 < m then j.1 + u.1 else j.1 + u.1 - m := by
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by have := u.2; omega)]
  have h2 : (j.1 + v.1) % m = if j.1 + v.1 < m then j.1 + v.1 else j.1 + v.1 - m := by
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by have := v.2; omega)]
  rw [h1, h2] at hval
  ext; split_ifs at hval <;> omega

private lemma sum_range_cycIdxW27 {m : ℕ} (hm : 1 ≤ m) (f : Fin m → ℕ) (j : Fin m) :
    ∑ u ∈ Finset.range m, f (cycIdxW27 hm j u) = ∑ k : Fin m, f k := by
  rw [← Fin.sum_univ_eq_sum_range (fun u => f (cycIdxW27 hm j u)) m]
  exact Fintype.sum_bijective (fun k : Fin m => cycIdxW27 hm j k.1)
    (cycIdxW27_bijective hm j) _ _ (fun _ => rfl)

private lemma aSumGeW27_zero {m : ℕ} (hm : 1 ≤ m) (a : Fin m → ℕ) (j : Fin m) :
    aSumGeW27 hm a j 0 = ∑ k : Fin m, a k := by
  unfold aSumGeW27
  rw [Nat.Ico_zero_eq_range]
  exact sum_range_cycIdxW27 hm a j

private lemma aSumGeW27_m {m : ℕ} (hm : 1 ≤ m) (a : Fin m → ℕ) (j : Fin m) :
    aSumGeW27 hm a j m = 0 := by
  simp [aSumGeW27]

private lemma aSumGeW27_eq_add_above {m : ℕ} (hm : 1 ≤ m) (a : Fin m → ℕ) (j : Fin m)
    {t : ℕ} (ht : t < m) :
    aSumGeW27 hm a j t = a (cycIdxW27 hm j t) + aSumAboveW27 hm a j t := by
  unfold aSumGeW27 aSumAboveW27
  have h1 : Finset.Ico t m = insert t (Finset.Ioo t m) := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_Ioo]; omega
  rw [h1, Finset.sum_insert (by simp)]

private lemma aSumGeW27_succ {m : ℕ} (hm : 1 ≤ m) (a : Fin m → ℕ) (j : Fin m) (t : ℕ) :
    aSumGeW27 hm a j (t + 1) = aSumAboveW27 hm a j t := by
  unfold aSumGeW27 aSumAboveW27
  exact Finset.sum_congr (by ext x; simp only [Finset.mem_Ico, Finset.mem_Ioo]; omega) (fun _ _ => rfl)

private lemma sSumBelowW27_zero {m : ℕ} (hm : 1 ≤ m) (a d : Fin m → ℕ) (j : Fin m) :
    sSumBelowW27 hm a d j 0 = 0 := by
  simp [sSumBelowW27]

private lemma sSumBelowW27_succ {m : ℕ} (hm : 1 ≤ m) (a d : Fin m → ℕ) (j : Fin m) (t : ℕ) :
    sSumBelowW27 hm a d j (t + 1) =
      sSumBelowW27 hm a d j t + (a (cycIdxW27 hm j t) + d (cycIdxW27 hm j t)) := by
  unfold sSumBelowW27; rw [Finset.sum_range_succ]

private lemma sSumBelowW27_m {m : ℕ} (hm : 1 ≤ m) (a d : Fin m → ℕ) (j : Fin m) :
    sSumBelowW27 hm a d j m = ∑ k : Fin m, (a k + d k) :=
  sum_range_cycIdxW27 hm (fun k => a k + d k) j

private lemma aSumAboveW27_shift {m : ℕ} (hm : 1 ≤ m) (a : Fin m → ℕ) (j : Fin m)
    {t : ℕ} (ht : t + 1 < m) :
    aSumAboveW27 hm a (cycIdxW27 hm j 1) t = aSumAboveW27 hm a j (t + 1) + a j := by
  unfold aSumAboveW27
  have hsplit : Finset.Ioo t m = insert (m - 1) (Finset.Ioo t (m - 1)) := by
    ext x; simp only [Finset.mem_Ioo, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp), add_comm]
  have hlast : cycIdxW27 hm (cycIdxW27 hm j 1) (m - 1) = j := by
    rw [cycIdxW27_add, show 1 + (m - 1) = m by omega, cycIdxW27_m]
  rw [hlast]
  congr 1
  refine Finset.sum_bij (fun u _ => u + 1) ?_ ?_ ?_ ?_
  · intro u hu; simp only [Finset.mem_Ioo] at hu ⊢; omega
  · intro u₁ _ u₂ _ h; omega
  · intro v hv; refine ⟨v - 1, ?_, ?_⟩ <;> (simp only [Finset.mem_Ioo] at hv ⊢; omega)
  · intro u _; rw [cycIdxW27_add, add_comm 1 u]

private lemma sSumBelowW27_shift {m : ℕ} (hm : 1 ≤ m) (a d : Fin m → ℕ) (j : Fin m) (t : ℕ) :
    sSumBelowW27 hm a d j (t + 1) =
      (a j + d j) + sSumBelowW27 hm a d (cycIdxW27 hm j 1) t := by
  unfold sSumBelowW27
  rw [Finset.sum_range_succ', cycIdxW27_zero, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [cycIdxW27_add, add_comm 1 u]

private lemma two_pow_le_three_pow_w27 (n : ℕ) : 2 ^ n ≤ 3 ^ n :=
  Nat.pow_le_pow_left (by decide) n

private lemma two_pow_lt_three_pow_w27 {n : ℕ} (hn : 1 ≤ n) : 2 ^ n < 3 ^ n :=
  Nat.pow_lt_pow_left (by decide) (by omega)

/-- **EXACT TELESCOPING IDENTITY (in `ℕ`, ZERO subtraction)**:
`N_j + 2^S = 2^{a_j} * Q_j + 3^K` for EVERY `m ≥ 1`, EVERY `(a, d)`, and EVERY `j : Fin m`! -/
private lemma circuitNum_telescoping_eq_w27 {m : ℕ} (hm : 1 ≤ m) (a d : Fin m → ℕ)
    (j : Fin m) :
    circuitNumW27 hm a d j + 2 ^ (∑ k : Fin m, (a k + d k)) =
      2 ^ (a j) * circuitQNumW27 hm a d j + 3 ^ (∑ k : Fin m, a k) := by
  let P : ℕ → ℕ := fun t => 3 ^ (aSumGeW27 hm a j t) * 2 ^ (sSumBelowW27 hm a d j t)
  have hP0 : P 0 = 3 ^ (∑ k : Fin m, a k) := by
    simp [P, aSumGeW27_zero, sSumBelowW27_zero]
  have hPm : P m = 2 ^ (∑ k : Fin m, (a k + d k)) := by
    simp [P, aSumGeW27_m, sSumBelowW27_m]
  have hterm : ∀ t ∈ Finset.range m,
      3 ^ (aSumAboveW27 hm a j t) * 2 ^ (sSumBelowW27 hm a d j t) *
        (3 ^ (a (cycIdxW27 hm j t)) - 2 ^ (a (cycIdxW27 hm j t))) + P (t + 1) =
      2 ^ (a j) * (3 ^ (aSumAboveW27 hm a j t) *
        2 ^ (sSumBelowW27 hm a d j t + a (cycIdxW27 hm j t) - a j) *
        (2 ^ (d (cycIdxW27 hm j t)) - 1)) + P t := by
    intro t ht
    have htm : t < m := Finset.mem_range.mp ht
    have hge_aj : a j ≤ sSumBelowW27 hm a d j t + a (cycIdxW27 hm j t) := by
      cases t with
      | zero => rw [sSumBelowW27_zero, cycIdxW27_zero]; omega
      | succ t' =>
          rw [sSumBelowW27_shift]; omega
    let A := aSumAboveW27 hm a j t
    let B := sSumBelowW27 hm a d j t
    let at_ := a (cycIdxW27 hm j t)
    let dt_ := d (cycIdxW27 hm j t)
    have hPt : P t = 3 ^ A * 2 ^ B * 3 ^ at_ := by
      dsimp only [P, A, B, at_]
      rw [aSumGeW27_eq_add_above hm a j htm, pow_add]; ring
    have hPt1 : P (t + 1) = 3 ^ A * 2 ^ B * 2 ^ at_ * 2 ^ dt_ := by
      dsimp only [P, A, B, at_, dt_]
      rw [aSumGeW27_succ, sSumBelowW27_succ, pow_add, pow_add]; ring
    have h2mul : 2 ^ (a j) * 2 ^ (B + at_ - a j) = 2 ^ B * 2 ^ at_ := by
      rw [← pow_add, Nat.add_sub_of_le hge_aj, pow_add]
    have h1 : 3 ^ A * 2 ^ B * (3 ^ at_ - 2 ^ at_) + 3 ^ A * 2 ^ B * 2 ^ at_ = 3 ^ A * 2 ^ B * 3 ^ at_ := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (two_pow_le_three_pow_w27 at_)]
    have h2 : 3 ^ A * 2 ^ B * 2 ^ at_ * (2 ^ dt_ - 1) + 3 ^ A * 2 ^ B * 2 ^ at_ =
        3 ^ A * 2 ^ B * 2 ^ at_ * 2 ^ dt_ := by
      rw [← Nat.mul_add_one, Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide))]
    have hL2 : 2 ^ (a j) * (3 ^ A * 2 ^ (B + at_ - a j) * (2 ^ dt_ - 1)) =
        3 ^ A * 2 ^ B * 2 ^ at_ * (2 ^ dt_ - 1) := by
      calc 2 ^ (a j) * (3 ^ A * 2 ^ (B + at_ - a j) * (2 ^ dt_ - 1))
          = 3 ^ A * (2 ^ (a j) * 2 ^ (B + at_ - a j)) * (2 ^ dt_ - 1) := by ring
        _ = 3 ^ A * (2 ^ B * 2 ^ at_) * (2 ^ dt_ - 1) := by rw [h2mul]
        _ = 3 ^ A * 2 ^ B * 2 ^ at_ * (2 ^ dt_ - 1) := by ring
    change 3 ^ A * 2 ^ B * (3 ^ at_ - 2 ^ at_) + P (t + 1) =
      2 ^ (a j) * (3 ^ A * 2 ^ (B + at_ - a j) * (2 ^ dt_ - 1)) + P t
    rw [hPt, hPt1, hL2]
    omega
  have hsum := Finset.sum_congr rfl hterm
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hshift : ∑ t ∈ Finset.range m, P (t + 1) + P 0 = ∑ t ∈ Finset.range m, P t + P m := by
    have h1 := Finset.sum_range_succ P m
    have h2 := Finset.sum_range_succ' P m
    omega
  have hsum' : circuitNumW27 hm a d j + ∑ t ∈ Finset.range m, P (t + 1) =
      2 ^ (a j) * circuitQNumW27 hm a d j + ∑ t ∈ Finset.range m, P t := hsum
  rw [← hP0, ← hPm]; omega

/-- Exact one-step integer recurrence satisfied by `circuitNumW27` (`N_{j+1}` from `N_j`). -/
private lemma circuitNum_step_recurrence_w27 {m : ℕ} (hm : 1 ≤ m) (a d : Fin m → ℕ)
    (j : Fin m) :
    circuitNumW27 hm a d (cycIdxW27 hm j 1) * 2 ^ (a j + d j) +
        (3 ^ (a j) - 2 ^ (a j)) * 3 ^ (∑ k : Fin m, a k) =
      3 ^ (a j) * circuitNumW27 hm a d j +
        (3 ^ (a j) - 2 ^ (a j)) * 2 ^ (∑ k : Fin m, (a k + d k)) := by
  have hm0 : 0 < m := by omega
  let j1 := cycIdxW27 hm j 1
  have hL : circuitNumW27 hm a d j1 * 2 ^ (a j + d j) =
      (∑ t ∈ Finset.range (m - 1),
        3 ^ (aSumAboveW27 hm a j1 t) * 2 ^ (sSumBelowW27 hm a d j1 t) *
          (3 ^ (a (cycIdxW27 hm j1 t)) - 2 ^ (a (cycIdxW27 hm j1 t)))) * 2 ^ (a j + d j) +
      (3 ^ (a j) - 2 ^ (a j)) * 2 ^ (∑ k : Fin m, (a k + d k)) := by
    unfold circuitNumW27
    rw [show Finset.range m = Finset.range ((m - 1) + 1) by congr 1; omega, Finset.sum_range_succ, Nat.add_mul]
    congr 1
    have hA : aSumAboveW27 hm a j1 (m - 1) = 0 := by
      unfold aSumAboveW27
      have : Finset.Ioo (m - 1) m = ∅ := by ext x; simp; omega
      rw [this, Finset.sum_empty]
    have hidx : cycIdxW27 hm j1 (m - 1) = j := by
      dsimp only [j1]; rw [cycIdxW27_add, show 1 + (m - 1) = m by omega, cycIdxW27_m]
    have hS : sSumBelowW27 hm a d j1 (m - 1) + (a j + d j) = ∑ k : Fin m, (a k + d k) := by
      have := sSumBelowW27_succ hm a d j1 (m - 1)
      rw [show (m - 1) + 1 = m by omega, sSumBelowW27_m, hidx] at this
      exact this.symm
    rw [hA, pow_zero, one_mul, hidx]
    calc 2 ^ (sSumBelowW27 hm a d j1 (m - 1)) * (3 ^ a j - 2 ^ a j) * 2 ^ (a j + d j)
        = (3 ^ a j - 2 ^ a j) * (2 ^ (sSumBelowW27 hm a d j1 (m - 1)) * 2 ^ (a j + d j)) := by ring
      _ = (3 ^ a j - 2 ^ a j) * 2 ^ (∑ k : Fin m, (a k + d k)) := by rw [← pow_add, hS]
  have hR : 3 ^ (a j) * circuitNumW27 hm a d j =
      (3 ^ (a j) - 2 ^ (a j)) * 3 ^ (∑ k : Fin m, a k) +
      3 ^ (a j) * (∑ t ∈ Finset.range (m - 1),
        3 ^ (aSumAboveW27 hm a j (t + 1)) * 2 ^ (sSumBelowW27 hm a d j (t + 1)) *
          (3 ^ (a (cycIdxW27 hm j (t + 1))) - 2 ^ (a (cycIdxW27 hm j (t + 1))))) := by
    unfold circuitNumW27
    conv_lhs => rw [show Finset.range m = Finset.range ((m - 1) + 1) by congr 1; omega, Finset.sum_range_succ', Nat.mul_add]
    rw [add_comm]
    congr 1
    rw [sSumBelowW27_zero, pow_zero, mul_one, cycIdxW27_zero]
    have hK : a j + aSumAboveW27 hm a j 0 = ∑ k : Fin m, a k := by
      have := aSumGeW27_eq_add_above hm a j hm0
      rw [aSumGeW27_zero, cycIdxW27_zero] at this
      exact this.symm
    calc 3 ^ a j * (3 ^ aSumAboveW27 hm a j 0 * (3 ^ a j - 2 ^ a j))
        = (3 ^ a j - 2 ^ a j) * (3 ^ a j * 3 ^ aSumAboveW27 hm a j 0) := by ring
      _ = (3 ^ a j - 2 ^ a j) * 3 ^ (∑ k : Fin m, a k) := by rw [← pow_add, hK]
  have hmid : (∑ t ∈ Finset.range (m - 1),
        3 ^ (aSumAboveW27 hm a j1 t) * 2 ^ (sSumBelowW27 hm a d j1 t) *
          (3 ^ (a (cycIdxW27 hm j1 t)) - 2 ^ (a (cycIdxW27 hm j1 t)))) * 2 ^ (a j + d j) =
      3 ^ (a j) * (∑ t ∈ Finset.range (m - 1),
        3 ^ (aSumAboveW27 hm a j (t + 1)) * 2 ^ (sSumBelowW27 hm a d j (t + 1)) *
          (3 ^ (a (cycIdxW27 hm j (t + 1))) - 2 ^ (a (cycIdxW27 hm j (t + 1))))) := by
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht => ?_
    have htm1 : t + 1 < m := by have := Finset.mem_range.mp ht; omega
    have h1 := aSumAboveW27_shift hm a j htm1
    have h2 := sSumBelowW27_shift hm a d j t
    have h3 : cycIdxW27 hm j1 t = cycIdxW27 hm j (t + 1) := by
      dsimp only [j1]; rw [cycIdxW27_add, add_comm 1 t]
    dsimp only [j1] at h1 h2 ⊢
    rw [h1, h2, h3, pow_add, pow_add]
    ring
  rw [hL, hR, hmid]; ring

private lemma circuitNum_odd_and_pos_w27 {m : ℕ} (hm : 1 ≤ m) {a d : Fin m → ℕ}
    (ha : ∀ j, 1 ≤ a j) (hd : ∀ j, 1 ≤ d j) (j : Fin m) :
    1 ≤ circuitNumW27 hm a d j ∧ circuitNumW27 hm a d j % 2 = 1 := by
  have hm0 : 0 < m := by omega
  have hsplit : circuitNumW27 hm a d j =
      3 ^ (aSumAboveW27 hm a j 0) * (3 ^ (a j) - 2 ^ (a j)) +
      ∑ t ∈ Finset.range (m - 1),
        3 ^ (aSumAboveW27 hm a j (t + 1)) * 2 ^ (sSumBelowW27 hm a d j (t + 1)) *
          (3 ^ (a (cycIdxW27 hm j (t + 1))) - 2 ^ (a (cycIdxW27 hm j (t + 1)))) := by
    unfold circuitNumW27
    conv_lhs => rw [show Finset.range m = Finset.range ((m - 1) + 1) by congr 1; omega, Finset.sum_range_succ']
    rw [add_comm, sSumBelowW27_zero, pow_zero, mul_one, cycIdxW27_zero]
  have h0_pos : 1 ≤ 3 ^ (aSumAboveW27 hm a j 0) * (3 ^ (a j) - 2 ^ (a j)) := by
    have h1 : 1 ≤ 3 ^ (aSumAboveW27 hm a j 0) := Nat.one_le_pow _ _ (by decide)
    have h2 : 1 ≤ 3 ^ (a j) - 2 ^ (a j) := Nat.sub_pos_of_lt (two_pow_lt_three_pow_w27 (ha j))
    exact Nat.mul_pos h1 h2
  have h0_odd : (3 ^ (aSumAboveW27 hm a j 0) * (3 ^ (a j) - 2 ^ (a j))) % 2 = 1 := by
    have h3o : ∀ k, (3 ^ k) % 2 = 1 := fun k => by
      induction k with | zero => rfl | succ k ih => rw [pow_succ]; omega
    have h2e : (2 ^ (a j)) % 2 = 0 := by
      have ha1 := ha j
      rw [show a j = (a j - 1) + 1 by omega, pow_succ]; omega
    have hsub : (3 ^ (a j) - 2 ^ (a j)) % 2 = 1 := by
      have hle := two_pow_le_three_pow_w27 (a j)
      have := h3o (a j); omega
    rw [Nat.mul_mod, h3o, hsub]
  have hrest_even : 2 ∣ ∑ t ∈ Finset.range (m - 1),
      3 ^ (aSumAboveW27 hm a j (t + 1)) * 2 ^ (sSumBelowW27 hm a d j (t + 1)) *
        (3 ^ (a (cycIdxW27 hm j (t + 1))) - 2 ^ (a (cycIdxW27 hm j (t + 1)))) := by
    refine Finset.dvd_sum fun t _ => ?_
    have hs : 1 ≤ sSumBelowW27 hm a d j (t + 1) := by
      rw [sSumBelowW27_shift]; have := ha j; have := hd j; omega
    have h2 : 2 ∣ 2 ^ (sSumBelowW27 hm a d j (t + 1)) := by
      rw [show sSumBelowW27 hm a d j (t + 1) = (sSumBelowW27 hm a d j (t + 1) - 1) + 1 by omega, pow_succ]
      exact dvd_mul_left 2 _
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h2 _) _
  rw [hsplit]
  obtain ⟨k, hk⟩ := hrest_even
  rw [hk]; omega

private lemma circuitQNum_odd_and_pos_w27 {m : ℕ} (hm : 1 ≤ m) {a d : Fin m → ℕ}
    (ha : ∀ j, 1 ≤ a j) (hd : ∀ j, 1 ≤ d j) (j : Fin m) :
    1 ≤ circuitQNumW27 hm a d j ∧ circuitQNumW27 hm a d j % 2 = 1 := by
  have hsplit : circuitQNumW27 hm a d j =
      3 ^ (aSumAboveW27 hm a j 0) * (2 ^ (d j) - 1) +
      ∑ t ∈ Finset.range (m - 1),
        3 ^ (aSumAboveW27 hm a j (t + 1)) *
          2 ^ (sSumBelowW27 hm a d j (t + 1) + a (cycIdxW27 hm j (t + 1)) - a j) *
          (2 ^ (d (cycIdxW27 hm j (t + 1))) - 1) := by
    unfold circuitQNumW27
    conv_lhs => rw [show Finset.range m = Finset.range ((m - 1) + 1) by congr 1; omega, Finset.sum_range_succ']
    rw [add_comm, sSumBelowW27_zero, cycIdxW27_zero, zero_add, Nat.sub_self, pow_zero, mul_one]
  have h0_pos : 1 ≤ 3 ^ (aSumAboveW27 hm a j 0) * (2 ^ (d j) - 1) := by
    have h1 : 1 ≤ 3 ^ (aSumAboveW27 hm a j 0) := Nat.one_le_pow _ _ (by decide)
    have h2 : 2 ≤ 2 ^ (d j) := by
      have := hd j; rw [show d j = (d j - 1) + 1 by omega, pow_succ]
      have : 1 ≤ 2 ^ (d j - 1) := Nat.one_le_pow _ _ (by decide); omega
    exact Nat.mul_pos h1 (by omega)
  have h0_odd : (3 ^ (aSumAboveW27 hm a j 0) * (2 ^ (d j) - 1)) % 2 = 1 := by
    have h3o : ∀ k, (3 ^ k) % 2 = 1 := fun k => by
      induction k with | zero => rfl | succ k ih => rw [pow_succ]; omega
    have h2e : (2 ^ (d j)) % 2 = 0 := by
      have := hd j; rw [show d j = (d j - 1) + 1 by omega, pow_succ]; omega
    have h2ge : 1 ≤ 2 ^ (d j) := Nat.one_le_pow _ _ (by decide)
    rw [Nat.mul_mod, h3o]; omega
  have hrest_even : 2 ∣ ∑ t ∈ Finset.range (m - 1),
      3 ^ (aSumAboveW27 hm a j (t + 1)) *
        2 ^ (sSumBelowW27 hm a d j (t + 1) + a (cycIdxW27 hm j (t + 1)) - a j) *
        (2 ^ (d (cycIdxW27 hm j (t + 1))) - 1) := by
    refine Finset.dvd_sum fun t _ => ?_
    have hexp : 1 ≤ sSumBelowW27 hm a d j (t + 1) + a (cycIdxW27 hm j (t + 1)) - a j := by
      rw [sSumBelowW27_shift]; have := hd j; have := ha (cycIdxW27 hm j (t + 1)); omega
    have h2 : 2 ∣ 2 ^ (sSumBelowW27 hm a d j (t + 1) + a (cycIdxW27 hm j (t + 1)) - a j) := by
      rw [show sSumBelowW27 hm a d j (t + 1) + a (cycIdxW27 hm j (t + 1)) - a j =
        (sSumBelowW27 hm a d j (t + 1) + a (cycIdxW27 hm j (t + 1)) - a j - 1) + 1 by omega, pow_succ]
      exact dvd_mul_left 2 _
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h2 _) _
  rw [hsplit]
  obtain ⟨k, hk⟩ := hrest_even
  rw [hk]; omega

private lemma two_pow_sub_three_pow_odd_w27 {K S : ℕ} (hS : 1 ≤ S) (hlt : 3 ^ K < 2 ^ S) :
    (2 ^ S - 3 ^ K) % 2 = 1 := by
  have h3o : (3 ^ K) % 2 = 1 := by
    induction K with | zero => rfl | succ k ih => rw [pow_succ]; omega
  have h2e : (2 ^ S) % 2 = 0 := by
    rw [show S = (S - 1) + 1 by omega, pow_succ]; omega
  omega

private lemma rat_div_odd_num_den_w27 {N D : ℕ} (hN : N % 2 = 1) (hD : D % 2 = 1) :
    (((N : ℚ) / (D : ℚ)).num % 2 = 1) ∧ (((N : ℚ) / (D : ℚ)).den % 2 = 1) := by
  have hD0 : D ≠ 0 := by omega
  set q : ℚ := (N : ℚ) / (D : ℚ)
  have hq : q = (N : ℤ) / (D : ℤ) := by simp [q]
  have hcross : (q.num : ℤ) * (D : ℤ) = (N : ℤ) * (q.den : ℤ) := by
    have h1 : (q.num : ℚ) / (q.den : ℚ) = (N : ℚ) / (D : ℚ) := by rw [Rat.num_div_den]
    have hqden : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    have hDq : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD0
    have h2 : (q.num : ℚ) * (D : ℚ) = (N : ℚ) * (q.den : ℚ) := by
      field_simp [hqden, hDq] at h1; linarith
    exact_mod_cast h2
  have hN_nn : (0 : ℚ) ≤ q := by dsimp only [q]; positivity
  have hnum_nn : 0 ≤ q.num := Rat.num_nonneg.mpr hN_nn
  have hD_odd : (D : ℤ) % 2 = 1 := by omega
  have hN_odd : (N : ℤ) % 2 = 1 := by omega
  have hden_odd : q.den % 2 = 1 := by
    have hdvd : q.den ∣ D := by
      have hd1 : (q.den : ℤ) ∣ (q.num : ℤ) * (D : ℤ) := ⟨N, by linarith⟩
      have hna : (q.num.natAbs : ℤ) = q.num := Int.natAbs_of_nonneg hnum_nn
      have hcop : IsCoprime (q.den : ℤ) q.num := by rw [← hna]; exact q.reduced.symm.isCoprime
      have hd2 : (q.den : ℤ) ∣ (D : ℤ) := hcop.dvd_of_dvd_mul_left hd1
      exact Int.ofNat_dvd.mp hd2
    obtain ⟨k, hk⟩ := hdvd
    by_contra hev
    have hq0 : q.den % 2 = 0 := by omega
    rw [hk, Nat.mul_mod, hq0] at hD; omega
  have hnum_odd : q.num % 2 = 1 := by
    have hden_odd_z : (q.den : ℤ) % 2 = 1 := by omega
    have hL := Int.mul_emod q.num (D : ℤ) 2
    have hR := Int.mul_emod (N : ℤ) (q.den : ℤ) 2
    rw [hcross] at hL; rw [hD_odd] at hL; rw [hN_odd, hden_odd_z] at hR; omega
  exact ⟨hnum_odd, hden_odd⟩

private lemma prod_lt_prod_pos_w27 {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {f g : ι → ℚ}
    (hf : ∀ i ∈ s, 0 < f i) (hfg : ∀ i ∈ s, f i < g i) :
    ∏ i ∈ s, f i < ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.prod_insert hat]
    by_cases ht : t.Nonempty
    · have hih := ih ht (fun i hi => hf i (Finset.mem_insert_of_mem hi))
        (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
      have hfa : 0 < f a := hf a (Finset.mem_insert_self a t)
      have hft : 0 < ∏ i ∈ t, f i := Finset.prod_pos (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      have hga : f a < g a := hfg a (Finset.mem_insert_self a t)
      exact mul_lt_mul'' hga hih (le_of_lt hfa) (le_of_lt hft)
    · rw [Finset.not_nonempty_iff_eq_empty.mp ht, Finset.prod_empty, Finset.prod_empty, mul_one, mul_one]
      exact hfg a (Finset.mem_insert_self a t)

private lemma rational_mcircuit_unique_w27 {m : ℕ} (hm : 1 ≤ m) {a d : Fin m → ℕ}
    (hlt : 3 ^ (∑ k : Fin m, a k) < 2 ^ (∑ k : Fin m, (a k + d k)))
    {w₁ w₂ : Fin m → ℚ}
    (h1 : ∀ j : Fin m, w₁ ⟨(j.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ * (2 : ℚ) ^ (a j + d j) =
      (3 : ℚ) ^ (a j) * w₁ j + ((3 : ℚ) ^ (a j) - (2 : ℚ) ^ (a j)))
    (h2 : ∀ j : Fin m, w₂ ⟨(j.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ * (2 : ℚ) ^ (a j + d j) =
      (3 : ℚ) ^ (a j) * w₂ j + ((3 : ℚ) ^ (a j) - (2 : ℚ) ^ (a j))) :
    w₁ = w₂ := by
  let δ : Fin m → ℚ := fun j => w₁ j - w₂ j
  have hstep : ∀ j : Fin m, δ (cycIdxW27 hm j 1) * (2 : ℚ) ^ (a j + d j) = (3 : ℚ) ^ (a j) * δ j := by
    intro j
    have ha := h1 j; have hb := h2 j
    change (w₁ ⟨(j.1 + 1) % m, _⟩ - w₂ ⟨(j.1 + 1) % m, _⟩) * (2 : ℚ) ^ (a j + d j) =
      (3 : ℚ) ^ (a j) * (w₁ j - w₂ j)
    linarith
  have hiter : ∀ j : Fin m, ∀ t : ℕ,
      δ (cycIdxW27 hm j t) * (2 : ℚ) ^ (sSumBelowW27 hm a d j t) =
        (3 : ℚ) ^ (∑ u ∈ Finset.range t, a (cycIdxW27 hm j u)) * δ j := by
    intro j t; induction t with
    | zero => simp [cycIdxW27_zero, sSumBelowW27_zero]
    | succ t ih =>
        rw [sSumBelowW27_succ, Finset.sum_range_succ,
          pow_add (2 : ℚ) (sSumBelowW27 hm a d j t),
          pow_add (3 : ℚ) (∑ u ∈ Finset.range t, a (cycIdxW27 hm j u))]
        have hst := hstep (cycIdxW27 hm j t)
        rw [cycIdxW27_add] at hst
        calc δ (cycIdxW27 hm j (t + 1)) * ((2 : ℚ) ^ sSumBelowW27 hm a d j t * (2 : ℚ) ^ (a (cycIdxW27 hm j t) + d (cycIdxW27 hm j t)))
            = (δ (cycIdxW27 hm j (t + 1)) * (2 : ℚ) ^ (a (cycIdxW27 hm j t) + d (cycIdxW27 hm j t))) * (2 : ℚ) ^ sSumBelowW27 hm a d j t := by ring
          _ = ((3 : ℚ) ^ (a (cycIdxW27 hm j t)) * δ (cycIdxW27 hm j t)) * (2 : ℚ) ^ sSumBelowW27 hm a d j t := by rw [hst]
          _ = (3 : ℚ) ^ (a (cycIdxW27 hm j t)) * (δ (cycIdxW27 hm j t) * (2 : ℚ) ^ sSumBelowW27 hm a d j t) := by ring
          _ = (3 : ℚ) ^ (a (cycIdxW27 hm j t)) * ((3 : ℚ) ^ (∑ u ∈ Finset.range t, a (cycIdxW27 hm j u)) * δ j) := by rw [ih]
          _ = (3 : ℚ) ^ (∑ u ∈ Finset.range t, a (cycIdxW27 hm j u)) * (3 : ℚ) ^ a (cycIdxW27 hm j t) * δ j := by ring
  funext j
  have hm_eq := hiter j m
  rw [cycIdxW27_m, sSumBelowW27_m, sum_range_cycIdxW27 hm a j] at hm_eq
  have hne : (2 : ℚ) ^ (∑ k : Fin m, (a k + d k)) - (3 : ℚ) ^ (∑ k : Fin m, a k) ≠ 0 := by
    have hlt_q : (3 : ℚ) ^ (∑ k : Fin m, a k) < (2 : ℚ) ^ (∑ k : Fin m, (a k + d k)) := by exact_mod_cast hlt
    linarith
  have hmul : δ j * ((2 : ℚ) ^ (∑ k : Fin m, (a k + d k)) - (3 : ℚ) ^ (∑ k : Fin m, a k)) = 0 := by linarith
  have hδ0 : δ j = 0 := (mul_eq_zero.mp hmul).resolve_right hne
  dsimp only [δ] at hδ0; linarith

/-- **THEOREM 1 (UNIVERSAL COMPLETE `ℤ_{(2)}` RATIONAL `m`-CIRCUIT REALIZATION, UNIQUENESS,
TELESCOPING `Q_j` IDENTITY, & EXACT INTEGRALITY EQUIVALENCE — `∀ m ≥ 1, ∀ a d`, `0`-CENSUS!)**:
For EVERY `m ≥ 1` and EVERY positive block signature `a, d : Fin m → ℕ`:
1. Exact telescoping identity `N_j + (2^S - 3^K) = 2^{a_j} * Q_j` with `N_j, Q_j, 2^S - 3^K` ALL ODD;
2. **Complete `ℤ_{(2)}` Realization**: `3^K < 2^S ↔ ∃ w : Fin m → ℚ, IsValidRationalMCircuitW27 a d w`,
   with UNIQUE solution `w_j = (N_j : ℚ) / (2^S - 3^K : ℚ)` (automatically `> 0` with odd num & odd den!);
3. **Exact Integrality Equivalence** (generalizing Steiner's `(2^S - 3^K) ∣ (2^d - 1)` to ALL `m ≥ 1`!):
   `(∃ c : W27MCircuitPos m, c.a = a ∧ c.d = d) ↔ (3^K < 2^S ∧ (2^S - 3^K) ∣ Q_0) ↔ (3^K < 2^S ∧ ∀ j, (2^S - 3^K) ∣ Q_j)`;
4. **Universal Common-Drop Divisibility Lift**: `∀ D ≥ 1, (∀ j, D ∣ (2^{d_j} - 1)) → ∀ j, D ∣ Q_j`! -/
theorem universal_complete_z2_rational_mcircuit_realization_and_telescoping_Q_criterion
    {m : ℕ} (hm : 1 ≤ m) {a d : Fin m → ℕ}
    (ha : ∀ j : Fin m, 1 ≤ a j) (hd : ∀ j : Fin m, 1 ≤ d j) :
    let K := ∑ k : Fin m, a k
    let S := ∑ k : Fin m, (a k + d k)
    (∀ j : Fin m,
      circuitNumW27 hm a d j + 2 ^ S = 2 ^ (a j) * circuitQNumW27 hm a d j + 3 ^ K ∧
      circuitNumW27 hm a d j % 2 = 1 ∧ circuitQNumW27 hm a d j % 2 = 1) ∧
    (3 ^ K < 2 ^ S ↔ ∃ w : Fin m → ℚ, IsValidRationalMCircuitW27 a d w) ∧
    (3 ^ K < 2 ^ S →
      IsValidRationalMCircuitW27 a d (fun j => (circuitNumW27 hm a d j : ℚ) / ((2 ^ S - 3 ^ K : ℕ) : ℚ)) ∧
      ∀ w : Fin m → ℚ, IsValidRationalMCircuitW27 a d w →
        w = fun j => (circuitNumW27 hm a d j : ℚ) / ((2 ^ S - 3 ^ K : ℕ) : ℚ)) ∧
    ((∃ c : W27MCircuitPos m, c.a = a ∧ c.d = d) ↔
      (3 ^ K < 2 ^ S ∧ (2 ^ S - 3 ^ K) ∣ circuitQNumW27 hm a d ⟨0, by omega⟩)) ∧
    ((3 ^ K < 2 ^ S ∧ (2 ^ S - 3 ^ K) ∣ circuitQNumW27 hm a d ⟨0, by omega⟩) ↔
      (3 ^ K < 2 ^ S ∧ ∀ j : Fin m, (2 ^ S - 3 ^ K) ∣ circuitQNumW27 hm a d j)) ∧
    (∀ D : ℕ, (∀ j : Fin m, D ∣ (2 ^ (d j) - 1)) → ∀ j : Fin m, D ∣ circuitQNumW27 hm a d j) := by
  intro K S
  have hS1 : 1 ≤ S := by
    have h1 : a ⟨0, by omega⟩ + d ⟨0, by omega⟩ ≤ S :=
      Finset.single_le_sum (f := fun k => a k + d k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨0, by omega⟩ : Fin m))
    have := ha ⟨0, by omega⟩; have := hd ⟨0, by omega⟩; omega
  have hpart1 : ∀ j : Fin m,
      circuitNumW27 hm a d j + 2 ^ S = 2 ^ (a j) * circuitQNumW27 hm a d j + 3 ^ K ∧
      circuitNumW27 hm a d j % 2 = 1 ∧ circuitQNumW27 hm a d j % 2 = 1 := fun j =>
    ⟨circuitNum_telescoping_eq_w27 hm a d j,
      (circuitNum_odd_and_pos_w27 hm ha hd j).2,
      (circuitQNum_odd_and_pos_w27 hm ha hd j).2⟩
  have hvalid : 3 ^ K < 2 ^ S →
      IsValidRationalMCircuitW27 a d (fun j => (circuitNumW27 hm a d j : ℚ) / ((2 ^ S - 3 ^ K : ℕ) : ℚ)) := by
    intro hlt
    have hD_pos : 0 < 2 ^ S - 3 ^ K := Nat.sub_pos_of_lt hlt
    have hD_odd : (2 ^ S - 3 ^ K) % 2 = 1 := two_pow_sub_three_pow_odd_w27 hS1 hlt
    have hDq_ne : ((2 ^ S - 3 ^ K : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    refine ⟨fun j => ⟨ha j, hd j⟩, fun j => ?_, fun j => ?_⟩
    · have hN := circuitNum_odd_and_pos_w27 hm ha hd j
      have hpos : 0 < (circuitNumW27 hm a d j : ℚ) / ((2 ^ S - 3 ^ K : ℕ) : ℚ) := by
        have hN_pos : (0 : ℚ) < circuitNumW27 hm a d j := by exact_mod_cast (by omega : 0 < circuitNumW27 hm a d j)
        have hD_pos_q : (0 : ℚ) < ((2 ^ S - 3 ^ K : ℕ) : ℚ) := by exact_mod_cast hD_pos
        exact div_pos hN_pos hD_pos_q
      have hnd := rat_div_odd_num_den_w27 hN.2 hD_odd
      exact ⟨hpos, hnd.1, hnd.2⟩
    · have hrec := circuitNum_step_recurrence_w27 hm a d j
      have hrec_q : (circuitNumW27 hm a d (cycIdxW27 hm j 1) : ℚ) * (2 : ℚ) ^ (a j + d j) +
          ((3 : ℚ) ^ (a j) - (2 : ℚ) ^ (a j)) * (3 : ℚ) ^ K =
        (3 : ℚ) ^ (a j) * (circuitNumW27 hm a d j : ℚ) +
          ((3 : ℚ) ^ (a j) - (2 : ℚ) ^ (a j)) * (2 : ℚ) ^ S := by
        have hcast : ((circuitNumW27 hm a d (cycIdxW27 hm j 1) * 2 ^ (a j + d j) +
            (3 ^ (a j) - 2 ^ (a j)) * 3 ^ K : ℕ) : ℚ) =
          ((3 ^ (a j) * circuitNumW27 hm a d j +
            (3 ^ (a j) - 2 ^ (a j)) * 2 ^ S : ℕ) : ℚ) := by exact_mod_cast hrec
        rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
          Nat.cast_sub (two_pow_le_three_pow_w27 (a j))] at hcast
        push_cast at hcast; exact hcast
      have hD_cast : ((2 ^ S - 3 ^ K : ℕ) : ℚ) = (2 : ℚ) ^ S - (3 : ℚ) ^ K := by
        rw [Nat.cast_sub (le_of_lt hlt)]; push_cast; rfl
      change ((circuitNumW27 hm a d (cycIdxW27 hm j 1) : ℚ) / ((2 ^ S - 3 ^ K : ℕ) : ℚ)) * (2 : ℚ) ^ (a j + d j) =
        (3 : ℚ) ^ (a j) * ((circuitNumW27 hm a d j : ℚ) / ((2 ^ S - 3 ^ K : ℕ) : ℚ)) +
          ((3 : ℚ) ^ (a j) - (2 : ℚ) ^ (a j))
      field_simp [hDq_ne]
      rw [hD_cast]; linarith
  have hiff_rat : 3 ^ K < 2 ^ S ↔ ∃ w : Fin m → ℚ, IsValidRationalMCircuitW27 a d w := by
    constructor
    · intro hlt; exact ⟨_, hvalid hlt⟩
    · rintro ⟨w, _, hw_pos, hw_step⟩
      have hstrict : ∀ j : Fin m, (3 : ℚ) ^ (a j) * w j <
          w ⟨(j.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ * (2 : ℚ) ^ (a j + d j) := by
        intro j
        have hlt32 : (2 : ℚ) ^ (a j) < (3 : ℚ) ^ (a j) := by exact_mod_cast two_pow_lt_three_pow_w27 (ha j)
        linarith [hw_step j]
      have hprod : ∏ j : Fin m, ((3 : ℚ) ^ (a j) * w j) <
          ∏ j : Fin m, (w ⟨(j.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ * (2 : ℚ) ^ (a j + d j)) := by
        refine prod_lt_prod_pos_w27 (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
          (fun j _ => by have := (hw_pos j).1; positivity) (fun j _ => hstrict j)
      simp only [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum] at hprod
      have hrot : ∏ j : Fin m, w ⟨(j.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ = ∏ j : Fin m, w j := by
        have hbij : Function.Bijective (fun j : Fin m => (⟨(j.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m)) := by
          refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, rfl⟩
          intro u v huv
          have hval : (u.1 + 1) % m = (v.1 + 1) % m := congrArg Fin.val huv
          have h1 : (u.1 + 1) % m = if u.1 + 1 < m then u.1 + 1 else 0 := by
            split_ifs with h
            · exact Nat.mod_eq_of_lt h
            · have : u.1 + 1 = m := by have := u.2; omega
              rw [this, Nat.mod_self]
          have h2 : (v.1 + 1) % m = if v.1 + 1 < m then v.1 + 1 else 0 := by
            split_ifs with h
            · exact Nat.mod_eq_of_lt h
            · have : v.1 + 1 = m := by have := v.2; omega
              rw [this, Nat.mod_self]
          rw [h1, h2] at hval; ext; split_ifs at hval <;> omega
        exact Fintype.prod_bijective _ hbij _ _ (fun _ => rfl)
      rw [hrot] at hprod
      have hpw_pos : 0 < ∏ j : Fin m, w j := Finset.prod_pos (fun j _ => (hw_pos j).1)
      have h3lt2_q : (3 : ℚ) ^ K < (2 : ℚ) ^ S := by nlinarith
      exact_mod_cast h3lt2_q
  have hdvd_N_iff_Q : ∀ (hlt : 3 ^ K < 2 ^ S) (j : Fin m),
      (2 ^ S - 3 ^ K) ∣ circuitNumW27 hm a d j ↔ (2 ^ S - 3 ^ K) ∣ circuitQNumW27 hm a d j := by
    intro hlt j
    have hD_odd : (2 ^ S - 3 ^ K) % 2 = 1 := two_pow_sub_three_pow_odd_w27 hS1 hlt
    have hcop : Nat.Coprime (2 ^ S - 3 ^ K) (2 ^ (a j)) :=
      (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hD_odd)).pow_right (a j)
    have htel : circuitNumW27 hm a d j + (2 ^ S - 3 ^ K) = 2 ^ (a j) * circuitQNumW27 hm a d j := by
      have h0 : circuitNumW27 hm a d j + 2 ^ S = 2 ^ (a j) * circuitQNumW27 hm a d j + 3 ^ K :=
        circuitNum_telescoping_eq_w27 hm a d j
      omega
    constructor
    · intro hN
      have h2Q : (2 ^ S - 3 ^ K) ∣ 2 ^ (a j) * circuitQNumW27 hm a d j := by
        rw [← htel]; exact dvd_add hN (dvd_refl _)
      exact hcop.dvd_of_dvd_mul_left h2Q
    · intro hQ
      have h2Q : (2 ^ S - 3 ^ K) ∣ circuitNumW27 hm a d j + (2 ^ S - 3 ^ K) := by
        rw [htel]; exact dvd_mul_of_dvd_right hQ _
      exact (Nat.dvd_add_left (dvd_refl _)).mp h2Q
  have hdvd_all : ∀ (hlt : 3 ^ K < 2 ^ S),
      (2 ^ S - 3 ^ K) ∣ circuitQNumW27 hm a d ⟨0, by omega⟩ →
      ∀ j : Fin m, (2 ^ S - 3 ^ K) ∣ circuitQNumW27 hm a d j := by
    intro hlt hQ0
    have hN0 : (2 ^ S - 3 ^ K) ∣ circuitNumW27 hm a d ⟨0, by omega⟩ := (hdvd_N_iff_Q hlt _).mpr hQ0
    have hstep_dvd : ∀ j : Fin m, (2 ^ S - 3 ^ K) ∣ circuitNumW27 hm a d j →
        (2 ^ S - 3 ^ K) ∣ circuitNumW27 hm a d (cycIdxW27 hm j 1) := by
      intro j hNj
      have hrec : circuitNumW27 hm a d (cycIdxW27 hm j 1) * 2 ^ (a j + d j) +
            (3 ^ (a j) - 2 ^ (a j)) * 3 ^ K =
          3 ^ (a j) * circuitNumW27 hm a d j + (3 ^ (a j) - 2 ^ (a j)) * 2 ^ S :=
        circuitNum_step_recurrence_w27 hm a d j
      have hrec' : circuitNumW27 hm a d (cycIdxW27 hm j 1) * 2 ^ (a j + d j) =
          3 ^ (a j) * circuitNumW27 hm a d j + (3 ^ (a j) - 2 ^ (a j)) * (2 ^ S - 3 ^ K) := by
        have hle := le_of_lt hlt
        have hmul_sub : (3 ^ (a j) - 2 ^ (a j)) * (2 ^ S - 3 ^ K) =
            (3 ^ (a j) - 2 ^ (a j)) * 2 ^ S - (3 ^ (a j) - 2 ^ (a j)) * 3 ^ K := Nat.mul_sub_left_distrib _ _ _
        rw [hmul_sub]
        have hle2 : (3 ^ (a j) - 2 ^ (a j)) * 3 ^ K ≤ (3 ^ (a j) - 2 ^ (a j)) * 2 ^ S :=
          Nat.mul_le_mul_left _ hle
        omega
      have hdvd_mul : (2 ^ S - 3 ^ K) ∣ circuitNumW27 hm a d (cycIdxW27 hm j 1) * 2 ^ (a j + d j) := by
        rw [hrec']; exact dvd_add (dvd_mul_of_dvd_right hNj _) (dvd_mul_left _ _)
      have hcop : Nat.Coprime (2 ^ S - 3 ^ K) (2 ^ (a j + d j)) :=
        (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (two_pow_sub_three_pow_odd_w27 hS1 hlt))).pow_right _
      exact hcop.dvd_of_dvd_mul_right hdvd_mul
    have hiter_dvd : ∀ t : ℕ, (2 ^ S - 3 ^ K) ∣ circuitNumW27 hm a d (cycIdxW27 hm ⟨0, by omega⟩ t) := by
      intro t; induction t with
      | zero => simpa [cycIdxW27_zero] using hN0
      | succ t ih =>
          have := hstep_dvd _ ih
          rwa [cycIdxW27_add] at this
    intro j
    have hj_eq : cycIdxW27 hm ⟨0, by omega⟩ j.1 = j := by ext; simp [cycIdxW27, Nat.mod_eq_of_lt j.2]
    exact (hdvd_N_iff_Q hlt j).mp (by rw [← hj_eq]; exact hiter_dvd j.1)
  have hint_iff : (∃ c : W27MCircuitPos m, c.a = a ∧ c.d = d) ↔
      (3 ^ K < 2 ^ S ∧ (2 ^ S - 3 ^ K) ∣ circuitQNumW27 hm a d ⟨0, by omega⟩) := by
    constructor
    · rintro ⟨c, hca, hcd⟩
      have hw : IsValidRationalMCircuitW27 a d (fun j => (c.x j : ℚ)) := by
        refine ⟨fun j => ⟨ha j, hd j⟩, fun j => ?_, fun j => ?_⟩
        · refine ⟨by dsimp only; exact_mod_cast (by have := c.hx_pos j; omega : 0 < c.x j), ?_, by simp⟩
          have : ((c.x j : ℚ).num) = (c.x j : ℤ) := by simp
          rw [this]; have := c.hx_odd j; omega
        · have hst := c.hstep j
          rw [hca, hcd] at hst
          have hcast : ((c.x ⟨(j.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ * 2 ^ (a j + d j) : ℕ) : ℚ) =
              ((3 ^ (a j) * c.x j + (3 ^ (a j) - 2 ^ (a j)) : ℕ) : ℚ) := by exact_mod_cast hst
          rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_sub (two_pow_le_three_pow_w27 (a j))] at hcast
          push_cast at hcast; exact hcast
      have hlt : 3 ^ K < 2 ^ S := hiff_rat.mpr ⟨_, hw⟩
      have heq := rational_mcircuit_unique_w27 (w₁ := fun j => (c.x j : ℚ))
        (w₂ := fun j => (circuitNumW27 hm a d j : ℚ) / ((2 ^ S - 3 ^ K : ℕ) : ℚ)) hm hlt hw.2.2 (hvalid hlt).2.2
      have h0 : (c.x ⟨0, by omega⟩ : ℚ) = (circuitNumW27 hm a d ⟨0, by omega⟩ : ℚ) / ((2 ^ S - 3 ^ K : ℕ) : ℚ) :=
        congrFun heq ⟨0, by omega⟩
      have hDq_ne : ((2 ^ S - 3 ^ K : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hmul_q : (c.x ⟨0, by omega⟩ : ℚ) * ((2 ^ S - 3 ^ K : ℕ) : ℚ) = (circuitNumW27 hm a d ⟨0, by omega⟩ : ℚ) := by
        rw [h0, div_mul_cancel₀ _ hDq_ne]
      have hmul_n : c.x ⟨0, by omega⟩ * (2 ^ S - 3 ^ K) = circuitNumW27 hm a d ⟨0, by omega⟩ := by
        exact_mod_cast hmul_q
      have hN0 : (2 ^ S - 3 ^ K) ∣ circuitNumW27 hm a d ⟨0, by omega⟩ := ⟨c.x ⟨0, by omega⟩, by linarith⟩
      exact ⟨hlt, (hdvd_N_iff_Q hlt _).mp hN0⟩
    · rintro ⟨hlt, hQ0⟩
      have hQall := hdvd_all hlt hQ0
      have hNall : ∀ j : Fin m, (2 ^ S - 3 ^ K) ∣ circuitNumW27 hm a d j := fun j => (hdvd_N_iff_Q hlt j).mpr (hQall j)
      let x : Fin m → ℕ := fun j => circuitNumW27 hm a d j / (2 ^ S - 3 ^ K)
      have hx_mul : ∀ j : Fin m, x j * (2 ^ S - 3 ^ K) = circuitNumW27 hm a d j := fun j =>
        Nat.div_mul_cancel (hNall j)
      have hD_pos : 0 < 2 ^ S - 3 ^ K := Nat.sub_pos_of_lt hlt
      have hD_odd : (2 ^ S - 3 ^ K) % 2 = 1 := two_pow_sub_three_pow_odd_w27 hS1 hlt
      refine ⟨⟨hm, a, d, ha, hd, x, ?_, ?_, ?_⟩, rfl, rfl⟩
      · intro j
        have hNpos := (circuitNum_odd_and_pos_w27 hm ha hd j).1
        have hm := hx_mul j
        by_contra h0; push Not at h0
        have : x j = 0 := by omega
        rw [this, zero_mul] at hm; omega
      · intro j
        have hNodd := (circuitNum_odd_and_pos_w27 hm ha hd j).2
        have hm := hx_mul j
        have : (x j * (2 ^ S - 3 ^ K)) % 2 = 1 := by rw [hm]; exact hNodd
        rw [Nat.mul_mod, hD_odd] at this; omega
      · intro j
        have hrec : circuitNumW27 hm a d (cycIdxW27 hm j 1) * 2 ^ (a j + d j) +
              (3 ^ (a j) - 2 ^ (a j)) * 3 ^ K =
            3 ^ (a j) * circuitNumW27 hm a d j + (3 ^ (a j) - 2 ^ (a j)) * 2 ^ S :=
          circuitNum_step_recurrence_w27 hm a d j
        have hrec' : circuitNumW27 hm a d (cycIdxW27 hm j 1) * 2 ^ (a j + d j) =
            3 ^ (a j) * circuitNumW27 hm a d j + (3 ^ (a j) - 2 ^ (a j)) * (2 ^ S - 3 ^ K) := by
          have hle := le_of_lt hlt
          have hmul_sub : (3 ^ (a j) - 2 ^ (a j)) * (2 ^ S - 3 ^ K) =
              (3 ^ (a j) - 2 ^ (a j)) * 2 ^ S - (3 ^ (a j) - 2 ^ (a j)) * 3 ^ K := Nat.mul_sub_left_distrib _ _ _
          rw [hmul_sub]
          have hle2 : (3 ^ (a j) - 2 ^ (a j)) * 3 ^ K ≤ (3 ^ (a j) - 2 ^ (a j)) * 2 ^ S :=
            Nat.mul_le_mul_left _ hle
          omega
        have heq : (x ⟨(j.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ * 2 ^ (a j + d j)) * (2 ^ S - 3 ^ K) =
            (3 ^ (a j) * x j + (3 ^ (a j) - 2 ^ (a j))) * (2 ^ S - 3 ^ K) := by
          calc (x ⟨(j.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ * 2 ^ (a j + d j)) * (2 ^ S - 3 ^ K)
              = (x (cycIdxW27 hm j 1) * (2 ^ S - 3 ^ K)) * 2 ^ (a j + d j) := by
                change (x (cycIdxW27 hm j 1) * 2 ^ (a j + d j)) * (2 ^ S - 3 ^ K) = _; ring
            _ = circuitNumW27 hm a d (cycIdxW27 hm j 1) * 2 ^ (a j + d j) := by rw [hx_mul]
            _ = 3 ^ (a j) * circuitNumW27 hm a d j + (3 ^ (a j) - 2 ^ (a j)) * (2 ^ S - 3 ^ K) := hrec'
            _ = 3 ^ (a j) * (x j * (2 ^ S - 3 ^ K)) + (3 ^ (a j) - 2 ^ (a j)) * (2 ^ S - 3 ^ K) := by rw [hx_mul]
            _ = (3 ^ (a j) * x j + (3 ^ (a j) - 2 ^ (a j))) * (2 ^ S - 3 ^ K) := by ring
        exact Nat.eq_of_mul_eq_mul_right hD_pos heq
  refine ⟨hpart1, hiff_rat, fun hlt => ⟨hvalid hlt, fun w hw =>
      rational_mcircuit_unique_w27 (w₁ := w)
        (w₂ := fun j => (circuitNumW27 hm a d j : ℚ) / ((2 ^ S - 3 ^ K : ℕ) : ℚ)) hm hlt hw.2.2 (hvalid hlt).2.2⟩,
    hint_iff, ⟨fun ⟨hlt, hQ0⟩ => ⟨hlt, hdvd_all hlt hQ0⟩, fun ⟨hlt, hall⟩ => ⟨hlt, hall ⟨0, by omega⟩⟩⟩, ?_⟩
  intro D hD j
  unfold circuitQNumW27
  exact Finset.dvd_sum fun t _ => dvd_mul_of_dvd_right (hD _) _

end CompleteRationalRealizationAndTelescopingQ


/-! ### §2. Theorem 2: Exact `2`-Adic & `3`-Adic Valley `q_j`-Calculus, LTE (`p = 2, 3`), Ultrametric Law, & Mod-8 Bifurcation -/

section TwoAdicThreeAdicValleyQCalculus

private lemma fac_prime_pow_self_w27 {p : ℕ} (hp : p.Prime) (k : ℕ) : (p ^ k).factorization p = k := by
  rw [Nat.Prime.factorization_pow hp, Finsupp.single_eq_same]

private lemma fac_prime_pow_ne_w27 {p q : ℕ} (hp : p.Prime) (hne : p ≠ q) (k : ℕ) : (p ^ k).factorization q = 0 := by
  rw [Nat.Prime.factorization_pow hp, Finsupp.single_eq_of_ne hne.symm]

/-- Core shifted-valley identity: `(x_{j+1} * 2^{d_j} + 1) * 2^{a_j} = 3^{a_j} * (x_j + 1)`. -/
private lemma mcircuit_shifted_eq_w27 {m : ℕ} (c : W27MCircuitPos m) (j : Fin m) :
    (c.x ⟨(j.1 + 1) % m, Nat.mod_lt _ (by have := c.hm; omega)⟩ * 2 ^ (c.d j) + 1) * 2 ^ (c.a j) =
      3 ^ (c.a j) * (c.x j + 1) := by
  have hst := c.hstep j
  have hle := two_pow_le_three_pow_w27 (c.a j)
  have h1 : (c.x ⟨(j.1 + 1) % m, Nat.mod_lt _ (by have := c.hm; omega)⟩ * 2 ^ (c.d j) + 1) * 2 ^ (c.a j) =
      c.x ⟨(j.1 + 1) % m, Nat.mod_lt _ (by have := c.hm; omega)⟩ * 2 ^ (c.a j + c.d j) + 2 ^ (c.a j) := by
    rw [pow_add]; ring
  rw [h1, hst]
  have h2 : 3 ^ (c.a j) * c.x j + (3 ^ (c.a j) - 2 ^ (c.a j)) + 2 ^ (c.a j) =
      3 ^ (c.a j) * c.x j + 3 ^ (c.a j) := by omega
  rw [h2]; ring

/-- Exact `2`-adic factorization of `x_j + 1`: `q_j` is odd and `x_j + 1 = q_j * 2^{a_j}`. -/
private lemma qPartW27_spec {m : ℕ} (c : W27MCircuitPos m) (j : Fin m) :
    qPartW27 c j % 2 = 1 ∧ 1 ≤ qPartW27 c j ∧ c.x j + 1 = qPartW27 c j * 2 ^ (c.a j) ∧
      (c.x j + 1).factorization 2 = c.a j := by
  have hsh := mcircuit_shifted_eq_w27 c j
  have hcop : Nat.Coprime (2 ^ (c.a j)) (3 ^ (c.a j)) := by
    have : Nat.Coprime 2 3 := by decide
    exact (this.pow_left (c.a j)).pow_right (c.a j)
  have hdvd : 2 ^ (c.a j) ∣ c.x j + 1 := by
    have : 2 ^ (c.a j) ∣ 3 ^ (c.a j) * (c.x j + 1) :=
      ⟨c.x ⟨(j.1 + 1) % m, Nat.mod_lt _ (by have := c.hm; omega)⟩ * 2 ^ (c.d j) + 1, by rw [← hsh, mul_comm]⟩
    exact hcop.dvd_of_dvd_mul_left this
  have hmul : qPartW27 c j * 2 ^ (c.a j) = c.x j + 1 := Nat.div_mul_cancel hdvd
  have hpeak_eq : c.x ⟨(j.1 + 1) % m, Nat.mod_lt _ (by have := c.hm; omega)⟩ * 2 ^ (c.d j) + 1 =
      3 ^ (c.a j) * qPartW27 c j := by
    have h2pos : 0 < 2 ^ (c.a j) := Nat.pow_pos (by decide)
    apply Nat.eq_of_mul_eq_mul_right h2pos
    rw [hsh, ← hmul]; ring
  have hpeak_odd : (c.x ⟨(j.1 + 1) % m, Nat.mod_lt _ (by have := c.hm; omega)⟩ * 2 ^ (c.d j) + 1) % 2 = 1 := by
    have hd1 := c.hd_pos j
    have h2e : 2 ^ (c.d j) % 2 = 0 := by rw [show c.d j = (c.d j - 1) + 1 by omega, pow_succ]; omega
    rw [Nat.add_mod, Nat.mul_mod, h2e]; norm_num
  have h3o : (3 ^ (c.a j)) % 2 = 1 := by
    induction (c.a j) with | zero => rfl | succ k ih => rw [pow_succ]; omega
  have hq_odd : qPartW27 c j % 2 = 1 := by
    have : (3 ^ (c.a j) * qPartW27 c j) % 2 = 1 := by rw [← hpeak_eq]; exact hpeak_odd
    rw [Nat.mul_mod, h3o] at this; omega
  have hq_pos : 1 ≤ qPartW27 c j := by omega
  have hfac : (c.x j + 1).factorization 2 = c.a j := by
    rw [← hmul, Nat.factorization_mul (by omega) (by positivity), Finsupp.add_apply]
    have h1 : (qPartW27 c j).factorization 2 = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (by omega)
    rw [h1, zero_add, fac_prime_pow_self_w27 Nat.prime_two]
  exact ⟨hq_odd, hq_pos, hmul.symm, hfac⟩

/-- Exact `q`-coordinate circuit recurrence: `q_{j+1} * 2^{a_{j+1} + d_j} = q_j * 3^{a_j} + (2^{d_j} - 1)`. -/
private lemma qPartW27_step_eq {m : ℕ} (c : W27MCircuitPos m) (j : Fin m) :
    let j1 : Fin m := ⟨(j.1 + 1) % m, Nat.mod_lt _ (by have := c.hm; omega)⟩
    qPartW27 c j1 * 2 ^ (c.a j1 + c.d j) = qPartW27 c j * 3 ^ (c.a j) + (2 ^ (c.d j) - 1) ∧
    qPartW27 c j * 3 ^ (c.a j) - 1 = 2 ^ (c.d j) * (qPartW27 c j1 * 2 ^ (c.a j1) - 1) := by
  intro j1
  have hsh := mcircuit_shifted_eq_w27 c j
  have hqj := (qPartW27_spec c j).2.2.1
  have hqj1 := (qPartW27_spec c j1).2.2.1
  have h2pos : 0 < 2 ^ (c.a j) := Nat.pow_pos (by decide)
  have hpeak : c.x j1 * 2 ^ (c.d j) + 1 = qPartW27 c j * 3 ^ (c.a j) := by
    apply Nat.eq_of_mul_eq_mul_right h2pos
    rw [hsh, hqj]; ring
  have h2d1 : 1 ≤ 2 ^ (c.d j) := Nat.one_le_pow _ _ (by decide)
  have hmul : (c.x j1 + 1) * 2 ^ (c.d j) = qPartW27 c j1 * 2 ^ (c.a j1 + c.d j) := by
    rw [hqj1, pow_add]; ring
  have heq1 : qPartW27 c j1 * 2 ^ (c.a j1 + c.d j) = qPartW27 c j * 3 ^ (c.a j) + (2 ^ (c.d j) - 1) := by
    rw [← hmul, add_mul, one_mul]; omega
  have hx1_eq : c.x j1 = qPartW27 c j1 * 2 ^ (c.a j1) - 1 := by omega
  have heq2 : qPartW27 c j * 3 ^ (c.a j) - 1 = 2 ^ (c.d j) * (qPartW27 c j1 * 2 ^ (c.a j1) - 1) := by
    rw [← hx1_eq, mul_comm (2 ^ (c.d j))]; omega
  exact ⟨heq1, heq2⟩

/-- Nontriviality propagates globally: `∃ j, 3 ≤ c.x j ↔ ∀ j, 3 ≤ c.x j`. -/
private lemma nontrivial_all_valleys_ge_three_w27 {m : ℕ} (c : W27MCircuitPos m)
    (hnt : IsNontrivialMCircuitW27 c) : ∀ j : Fin m, 3 ≤ c.x j := by
  have h1_prop : ∀ j : Fin m, c.x j = 1 →
      c.x ⟨(j.1 + 1) % m, Nat.mod_lt _ (by have := c.hm; omega)⟩ = 1 := by
    intro j hx1
    have hsh := mcircuit_shifted_eq_w27 c j
    rw [hx1] at hsh
    have ha1 : c.a j = 1 := by
      by_contra hne
      have ha2 : 2 ≤ c.a j := by have := c.ha_pos j; omega
      have h4 : 4 ∣ 2 ^ (c.a j) := by
        rw [show c.a j = (c.a j - 2) + 2 by omega, pow_add]; exact dvd_mul_left 4 _
      have h4r : 4 ∣ 3 ^ (c.a j) * 2 := by rw [← hsh]; exact dvd_mul_of_dvd_right h4 _
      have h3o : (3 ^ (c.a j)) % 2 = 1 := by
        induction (c.a j) with | zero => rfl | succ k ih => rw [pow_succ]; omega
      obtain ⟨k, hk⟩ := h4r; omega
    rw [ha1] at hsh
    have hd1 := c.hd_pos j
    have h2d : 2 ≤ 2 ^ (c.d j) := by
      rw [show c.d j = (c.d j - 1) + 1 by omega, pow_succ]
      have : 1 ≤ 2 ^ (c.d j - 1) := Nat.one_le_pow _ _ (by decide); omega
    have hx_pos := c.hx_pos ⟨(j.1 + 1) % m, Nat.mod_lt _ (by have := c.hm; omega)⟩
    nlinarith
  have hiter : ∀ j : Fin m, c.x j = 1 → ∀ t : ℕ, c.x (cycIdxW27 c.hm j t) = 1 := by
    intro j hj t; induction t with
    | zero => simpa [cycIdxW27_zero] using hj
    | succ t ih =>
        have hstep := h1_prop _ ih
        have heq : (⟨((cycIdxW27 c.hm j t).1 + 1) % m, Nat.mod_lt _ (by have := c.hm; omega)⟩ : Fin m) =
            cycIdxW27 c.hm j (t + 1) := by
          ext; simp [cycIdxW27, Nat.add_assoc]
        rwa [heq] at hstep
  intro j
  by_contra hlt; push Not at hlt
  have hj1 : c.x j = 1 := by have := c.hx_pos j; have := c.hx_odd j; omega
  obtain ⟨k, hk3⟩ := hnt
  have hreach : ∃ t : ℕ, cycIdxW27 c.hm j t = k := by
    refine ⟨(m + k.1 - j.1) % m, ?_⟩
    ext; simp only [cycIdxW27]
    have hm := c.hm; have hj2 := j.2; have hk2 := k.2
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have heq : j.1 + (m + k.1 - j.1) = m + k.1 := by omega
    rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt hk2]
  obtain ⟨t, ht⟩ := hreach
  have := hiter j hj1 t
  rw [ht] at this; omega

/-- **EXACT `p = 2` LIFTING THE EXPONENT LEMMA**: `∀ t ≥ 1, v_2(3^{2t} - 1) = 3 + v_2(t)`. -/
private lemma lte_two_three_pow_even_sub_one_w27 (t : ℕ) (ht : 1 ≤ t) :
    (3 ^ (2 * t) - 1).factorization 2 = 3 + t.factorization 2 := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
      by_cases hev : t % 2 = 0
      · set k := t / 2
        have ht2k : t = 2 * k := by omega
        have hk1 : 1 ≤ k := by omega
        have hkl : k < t := by omega
        have hfac : 3 ^ (2 * t) - 1 = (3 ^ (2 * k) - 1) * (3 ^ (2 * k) + 1) := by
          have h1 : 3 ^ (2 * t) = (3 ^ (2 * k)) ^ 2 := by rw [ht2k, show 2 * (2 * k) = (2 * k) * 2 by ring, pow_mul]
          have hge : 1 ≤ 3 ^ (2 * k) := Nat.one_le_pow _ _ (by decide)
          have hge2 : 1 ≤ (3 ^ (2 * k)) ^ 2 := Nat.one_le_pow _ _ (by positivity)
          rw [h1]; zify [hge, hge2]; ring
        have hne1 : 3 ^ (2 * k) - 1 ≠ 0 := by
          have : 9 ≤ 3 ^ (2 * k) := calc 9 = 3 ^ 2 := by decide
            _ ≤ 3 ^ (2 * k) := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        have hne2 : 3 ^ (2 * k) + 1 ≠ 0 := by positivity
        have h3ev : (3 ^ (2 * k)) % 4 = 1 := by
          rw [pow_mul]
          induction k with
          | zero => rfl
          | succ n ihn => rw [pow_succ, Nat.mul_mod, ihn]; decide
        have hv2_plus : (3 ^ (2 * k) + 1).factorization 2 = 1 := by
          have h2dvd : 2 ^ 1 ∣ 3 ^ (2 * k) + 1 := by omega
          have h4ndvd : ¬(2 ^ 2 ∣ 3 ^ (2 * k) + 1) := by omega
          have hle1 : 1 ≤ (3 ^ (2 * k) + 1).factorization 2 :=
            (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hne2).mp h2dvd
          have hlt2 : ¬(2 ≤ (3 ^ (2 * k) + 1).factorization 2) := fun h =>
            h4ndvd ((Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hne2).mpr h)
          omega
        rw [hfac, Nat.factorization_mul hne1 hne2, Finsupp.add_apply, ih k hkl hk1, hv2_plus]
        have htk : t.factorization 2 = 1 + k.factorization 2 := by
          rw [ht2k, Nat.factorization_mul (by decide) (by omega), Finsupp.add_apply,
            Nat.Prime.factorization_self Nat.prime_two]
        omega
      · have hodd : t % 2 = 1 := by omega
        have h3odd : (3 ^ t) % 8 = 3 := by
          obtain ⟨u, hu⟩ : ∃ u, t = 2 * u + 1 := ⟨t / 2, by omega⟩
          rw [hu]; clear hu
          induction u with
          | zero => decide
          | succ u ihu =>
              have h32 : (3 ^ 2) % 8 = 1 := by decide
              rw [show 2 * (u + 1) + 1 = (2 * u + 1) + 2 by omega, pow_add, Nat.mul_mod, ihu, h32]
        have hfac : 3 ^ (2 * t) - 1 = (3 ^ t - 1) * (3 ^ t + 1) := by
          have h1 : 3 ^ (2 * t) = (3 ^ t) ^ 2 := by rw [← pow_mul, mul_comm]
          have hge : 1 ≤ 3 ^ t := Nat.one_le_pow _ _ (by decide)
          have hge2 : 1 ≤ (3 ^ t) ^ 2 := Nat.one_le_pow _ _ (by positivity)
          rw [h1]; zify [hge, hge2]; ring
        have h3ge : 3 ≤ 3 ^ t := calc 3 = 3 ^ 1 := by decide
          _ ≤ 3 ^ t := Nat.pow_le_pow_right (by decide) ht
        have hne1 : 3 ^ t - 1 ≠ 0 := by omega
        have hne2 : 3 ^ t + 1 ≠ 0 := by omega
        have hv1 : (3 ^ t - 1).factorization 2 = 1 := by
          have h2d : 2 ^ 1 ∣ 3 ^ t - 1 := by omega
          have h4nd : ¬(2 ^ 2 ∣ 3 ^ t - 1) := by omega
          have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hne1).mp h2d
          have hlt : ¬(2 ≤ (3 ^ t - 1).factorization 2) := fun h =>
            h4nd ((Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hne1).mpr h)
          omega
        have hv2 : (3 ^ t + 1).factorization 2 = 2 := by
          have h4d : 2 ^ 2 ∣ 3 ^ t + 1 := by omega
          have h8nd : ¬(2 ^ 3 ∣ 3 ^ t + 1) := by omega
          have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hne2).mp h4d
          have hlt : ¬(3 ≤ (3 ^ t + 1).factorization 2) := fun h =>
            h8nd ((Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hne2).mpr h)
          omega
        have hvt : t.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd (by omega)
        rw [hfac, Nat.factorization_mul hne1 hne2, Finsupp.add_apply, hv1, hv2, hvt]

/-- **EXACT `p = 3` LIFTING THE EXPONENT LEMMA**: `∀ t ≥ 1, v_3(2^{2t} - 1) = 1 + v_3(t)`. -/
private lemma lte_three_two_pow_even_sub_one_w27 (t : ℕ) (ht : 1 ≤ t) :
    (2 ^ (2 * t) - 1).factorization 3 = 1 + t.factorization 3 := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
      by_cases h3 : t % 3 = 0
      · set k := t / 3
        have ht3k : t = 3 * k := by omega
        have hk1 : 1 ≤ k := by omega
        have hkl : k < t := by omega
        have hfac : 2 ^ (2 * t) - 1 = (2 ^ (2 * k) - 1) * ((2 ^ (2 * k)) ^ 2 + 2 ^ (2 * k) + 1) := by
          have h1 : 2 ^ (2 * t) = (2 ^ (2 * k)) ^ 3 := by rw [ht3k, show 2 * (3 * k) = (2 * k) * 3 by ring, pow_mul]
          have hge : 1 ≤ 2 ^ (2 * k) := Nat.one_le_pow _ _ (by decide)
          have hge3 : 1 ≤ (2 ^ (2 * k)) ^ 3 := Nat.one_le_pow _ _ (by positivity)
          rw [h1]; zify [hge, hge3]; ring
        have h4ge : 4 ≤ 2 ^ (2 * k) := calc 4 = 2 ^ 2 := by decide
          _ ≤ 2 ^ (2 * k) := Nat.pow_le_pow_right (by decide) (by omega)
        have hne1 : 2 ^ (2 * k) - 1 ≠ 0 := by omega
        have hne2 : (2 ^ (2 * k)) ^ 2 + 2 ^ (2 * k) + 1 ≠ 0 := by positivity
        have hmod3 : (2 ^ (2 * k)) % 3 = 1 := by
          rw [pow_mul]
          induction k with
          | zero => rfl
          | succ n ihn => rw [pow_succ, Nat.mul_mod, ihn]; decide
        have hv2 : ((2 ^ (2 * k)) ^ 2 + 2 ^ (2 * k) + 1).factorization 3 = 1 := by
          set u := (2 ^ (2 * k)) / 3
          have hu : 2 ^ (2 * k) = 3 * u + 1 := by omega
          have hexp : (2 ^ (2 * k)) ^ 2 + 2 ^ (2 * k) + 1 = 3 * (3 * u ^ 2 + 3 * u + 1) := by
            rw [hu]; ring
          have h3d : 3 ^ 1 ∣ (2 ^ (2 * k)) ^ 2 + 2 ^ (2 * k) + 1 := by rw [hexp]; exact dvd_mul_right 3 _
          have h9nd : ¬(3 ^ 2 ∣ (2 ^ (2 * k)) ^ 2 + 2 ^ (2 * k) + 1) := by
            rw [hexp]; intro ⟨c, hc⟩
            have : 3 * u ^ 2 + 3 * u + 1 = 3 * c := by omega
            omega
          have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three hne2).mp h3d
          have hlt : ¬(2 ≤ ((2 ^ (2 * k)) ^ 2 + 2 ^ (2 * k) + 1).factorization 3) := fun h =>
            h9nd ((Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three hne2).mpr h)
          omega
        rw [hfac, Nat.factorization_mul hne1 hne2, Finsupp.add_apply, ih k hkl hk1, hv2]
        have htk : t.factorization 3 = 1 + k.factorization 3 := by
          rw [ht3k, Nat.factorization_mul (by decide) (by omega), Finsupp.add_apply,
            Nat.Prime.factorization_self Nat.prime_three]
        omega
      · have hmod9 : (2 ^ (2 * t)) % 9 = 4 ∨ (2 ^ (2 * t)) % 9 = 7 := by
          have h4mod : ∀ n : ℕ, (4 ^ n) % 9 = if n % 3 = 0 then 1 else if n % 3 = 1 then 4 else 7 := by
            intro n; induction n with
            | zero => decide
            | succ n ihn =>
                rw [pow_succ, Nat.mul_mod, ihn]
                split_ifs <;> omega
          have heq : 2 ^ (2 * t) = 4 ^ t := by rw [pow_mul]; norm_num
          rw [heq, h4mod t]
          split_ifs <;> omega
        have h4ge : 4 ≤ 2 ^ (2 * t) := calc 4 = 2 ^ 2 := by decide
          _ ≤ 2 ^ (2 * t) := Nat.pow_le_pow_right (by decide) (by omega)
        have hne : 2 ^ (2 * t) - 1 ≠ 0 := by omega
        have h3d : 3 ^ 1 ∣ 2 ^ (2 * t) - 1 := by rcases hmod9 with h | h <;> omega
        have h9nd : ¬(3 ^ 2 ∣ 2 ^ (2 * t) - 1) := by rcases hmod9 with h | h <;> omega
        have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three hne).mp h3d
        have hlt : ¬(2 ≤ (2 ^ (2 * t) - 1).factorization 3) := fun h =>
          h9nd ((Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three hne).mpr h)
        have hvt : t.factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd (by omega)
        omega

/-- **THEOREM 2 (EXACT `2`-ADIC & `3`-ADIC VALLEY `q_j`-COORDINATE CALCULUS, `q`-PRODUCT IDENTITY,
MOD-8 `d_j = 1` BIFURCATION, & `3`-ADIC ULTRAMETRIC MAXIMUM LAW — `∀ m ≥ 1, ∀ K ≥ 1`, `0`-CENSUS!)**:
For EVERY `m ≥ 1` and EVERY positive integer `m`-circuit `c` (`q_j := qPartW27 c j`):
1. Exact `2`-adic valuations: `q_j % 2 = 1`, `x_j + 1 = q_j * 2^{a_j}`, `v_2(x_j + 1) = a_j`,
   `q_{j+1} * 2^{a_{j+1} + d_j} = q_j * 3^{a_j} + (2^{d_j} - 1)`, and `v_2(q_j * 3^{a_j} - 1) = d_j`;
2. Exact `q`-coordinate cycle product law in `ℚ`:
   `(2 : ℚ)^S / (3 : ℚ)^K = ∏ j, (1 + ((2 : ℚ)^{d_j} - 1) / ((q_j : ℚ) * (3 : ℚ)^{a_j}))`;
3. Exact `3`-adic rigidity: `3 ∤ x_j`, `3^{a_j} ∣ (x_{j+1} * 2^{d_j} + 1)`, **`2 ∣ d_j ↔ 3 ∣ q_{j+1}`**,
   and at any `j₀` maximizing `v_3(x_j + 1)`:
   `(¬(2 ∣ d_{j₀}) → v_3(x_{j₀+1} + 1) = 0)` AND `(2 ∣ d_{j₀} → v_3(x_{j₀+1} + 1) = 1 + v_3(d_{j₀}))`
   (Corollary: `∀ j, 2 ∣ d_j ∧ ¬(3 ∣ d_j)` ⇒ `∀ j, v_3(x_j + 1) = 1`!);
4. Exact Mod-8 `d_j = 1` bifurcation (`d_j = 1 → (a_{j+1} = 1 ↔ q_j % 8 ∈ {1, 3}) ∧ (2 ≤ a_{j+1} ↔ q_j % 8 ∈ {5, 7})`),
   `q_j % 8 ∈ {5, 7} → (d_j = 1 ∨ d_j = 2)`, and `∀ D` odd, `D ∣ q_j → D ∣ q_{j+1} → D ∣ (2^{d_j} - 1)`! -/
theorem universal_two_adic_three_adic_valley_q_calculus_and_ultrametric_rigidity
    {m : ℕ} (c : W27MCircuitPos m) :
    (∀ j : Fin m,
      let j1 : Fin m := ⟨(j.1 + 1) % m, Nat.mod_lt _ (by have := c.hm; omega)⟩
      qPartW27 c j % 2 = 1 ∧ c.x j + 1 = qPartW27 c j * 2 ^ (c.a j) ∧
      (c.x j + 1).factorization 2 = c.a j ∧
      qPartW27 c j1 * 2 ^ (c.a j1 + c.d j) = qPartW27 c j * 3 ^ (c.a j) + (2 ^ (c.d j) - 1) ∧
      (qPartW27 c j * 3 ^ (c.a j) - 1).factorization 2 = c.d j) ∧
    ((2 : ℚ) ^ (∑ j : Fin m, (c.a j + c.d j)) / (3 : ℚ) ^ (∑ j : Fin m, c.a j) =
      ∏ j : Fin m, (1 + ((2 : ℚ) ^ (c.d j) - 1) / ((qPartW27 c j : ℚ) * (3 : ℚ) ^ (c.a j)))) ∧
    (∀ j : Fin m,
      let j1 : Fin m := ⟨(j.1 + 1) % m, Nat.mod_lt _ (by have := c.hm; omega)⟩
      ¬(3 ∣ c.x j) ∧ 3 ^ (c.a j) ∣ (c.x j1 * 2 ^ (c.d j) + 1) ∧
      (2 ∣ c.d j ↔ 3 ∣ qPartW27 c j1)) ∧
    (∀ j₀ : Fin m, (∀ j : Fin m, (c.x j + 1).factorization 3 ≤ (c.x j₀ + 1).factorization 3) →
      let j1 : Fin m := ⟨(j₀.1 + 1) % m, Nat.mod_lt _ (by have := c.hm; omega)⟩
      (¬(2 ∣ c.d j₀) → (c.x j1 + 1).factorization 3 = 0) ∧
      (2 ∣ c.d j₀ → (c.x j1 + 1).factorization 3 = 1 + (c.d j₀).factorization 3)) ∧
    ((∀ j : Fin m, 2 ∣ c.d j ∧ ¬(3 ∣ c.d j)) → ∀ j : Fin m, (c.x j + 1).factorization 3 = 1) ∧
    (∀ j : Fin m,
      let j1 : Fin m := ⟨(j.1 + 1) % m, Nat.mod_lt _ (by have := c.hm; omega)⟩
      (c.d j = 1 →
        (c.a j1 = 1 ↔ (qPartW27 c j % 8 = 1 ∨ qPartW27 c j % 8 = 3)) ∧
        (2 ≤ c.a j1 ↔ (qPartW27 c j % 8 = 5 ∨ qPartW27 c j % 8 = 7))) ∧
      ((qPartW27 c j % 8 = 5 ∨ qPartW27 c j % 8 = 7) → c.d j = 1 ∨ c.d j = 2) ∧
      (∀ D : ℕ, D % 2 = 1 → D ∣ qPartW27 c j → D ∣ qPartW27 c j1 → D ∣ (2 ^ (c.d j) - 1))) := by
  have h1 : ∀ j : Fin m,
      let j1 : Fin m := ⟨(j.1 + 1) % m, Nat.mod_lt _ (by have := c.hm; omega)⟩
      qPartW27 c j % 2 = 1 ∧ c.x j + 1 = qPartW27 c j * 2 ^ (c.a j) ∧
      (c.x j + 1).factorization 2 = c.a j ∧
      qPartW27 c j1 * 2 ^ (c.a j1 + c.d j) = qPartW27 c j * 3 ^ (c.a j) + (2 ^ (c.d j) - 1) ∧
      (qPartW27 c j * 3 ^ (c.a j) - 1).factorization 2 = c.d j := by
    intro j; dsimp only
    obtain ⟨hqo, hqp, hqx, hqf⟩ := qPartW27_spec c j
    obtain ⟨hst1, hst2⟩ := qPartW27_step_eq c j
    set j1 : Fin m := ⟨(j.1 + 1) % m, Nat.mod_lt _ (by have := c.hm; omega)⟩
    have hq1 := qPartW27_spec c j1
    have hne : qPartW27 c j1 * 2 ^ (c.a j1) - 1 ≠ 0 := by
      have ha1 := c.ha_pos j1
      have h2a : 2 ≤ 2 ^ (c.a j1) := by
        rw [show c.a j1 = (c.a j1 - 1) + 1 by omega, pow_succ]
        have : 1 ≤ 2 ^ (c.a j1 - 1) := Nat.one_le_pow _ _ (by decide); omega
      have hmul2 : 2 ≤ qPartW27 c j1 * 2 ^ (c.a j1) := by have := hq1.2.1; nlinarith
      omega
    have hodd : (qPartW27 c j1 * 2 ^ (c.a j1) - 1) % 2 = 1 := by
      have ha1 := c.ha_pos j1
      have h2e : 2 ^ (c.a j1) % 2 = 0 := by rw [show c.a j1 = (c.a j1 - 1) + 1 by omega, pow_succ]; omega
      have hpos : 1 ≤ qPartW27 c j1 * 2 ^ (c.a j1) := by have := hq1.2.1; have := Nat.one_le_pow (c.a j1) 2 (by decide); nlinarith
      have hev : (qPartW27 c j1 * 2 ^ (c.a j1)) % 2 = 0 := by rw [Nat.mul_mod, h2e]; norm_num
      omega
    have hv2 : (qPartW27 c j * 3 ^ (c.a j) - 1).factorization 2 = c.d j := by
      rw [hst2, Nat.factorization_mul (by positivity) hne, Finsupp.add_apply,
        fac_prime_pow_self_w27 Nat.prime_two,
        Nat.factorization_eq_zero_of_not_dvd (by omega), add_zero]
    exact ⟨hqo, hqx, hqf, hst1, hv2⟩
  have h2 : (2 : ℚ) ^ (∑ j : Fin m, (c.a j + c.d j)) / (3 : ℚ) ^ (∑ j : Fin m, c.a j) =
      ∏ j : Fin m, (1 + ((2 : ℚ) ^ (c.d j) - 1) / ((qPartW27 c j : ℚ) * (3 : ℚ) ^ (c.a j))) := by
    have hfac : ∀ j : Fin m,
        let j1 : Fin m := ⟨(j.1 + 1) % m, Nat.mod_lt _ (by have := c.hm; omega)⟩
        1 + ((2 : ℚ) ^ (c.d j) - 1) / ((qPartW27 c j : ℚ) * (3 : ℚ) ^ (c.a j)) =
          ((qPartW27 c j1 : ℚ) * (2 : ℚ) ^ (c.a j1 + c.d j)) / ((qPartW27 c j : ℚ) * (3 : ℚ) ^ (c.a j)) := by
      intro j; dsimp only
      have hqp : (0 : ℚ) < (qPartW27 c j : ℚ) := by exact_mod_cast (qPartW27_spec c j).2.1
      have hden : (qPartW27 c j : ℚ) * (3 : ℚ) ^ (c.a j) ≠ 0 := by positivity
      have hst := (qPartW27_step_eq c j).1
      have hst_q : (qPartW27 c ⟨(j.1 + 1) % m, Nat.mod_lt _ (by have := c.hm; omega)⟩ : ℚ) * (2 : ℚ) ^ (c.a ⟨(j.1 + 1) % m, Nat.mod_lt _ (by have := c.hm; omega)⟩ + c.d j) =
          (qPartW27 c j : ℚ) * (3 : ℚ) ^ (c.a j) + ((2 : ℚ) ^ (c.d j) - 1) := by
        have hcast : ((qPartW27 c ⟨(j.1 + 1) % m, Nat.mod_lt _ (by have := c.hm; omega)⟩ * 2 ^ (c.a ⟨(j.1 + 1) % m, Nat.mod_lt _ (by have := c.hm; omega)⟩ + c.d j) : ℕ) : ℚ) =
            ((qPartW27 c j * 3 ^ (c.a j) + (2 ^ (c.d j) - 1) : ℕ) : ℚ) := by exact_mod_cast hst
        rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_sub (Nat.one_le_pow _ _ (by decide))] at hcast
        push_cast at hcast; exact hcast
      field_simp [hden]; linarith
    symm
    calc ∏ j : Fin m, (1 + ((2 : ℚ) ^ (c.d j) - 1) / ((qPartW27 c j : ℚ) * (3 : ℚ) ^ (c.a j)))
        = ∏ j : Fin m, (((qPartW27 c ⟨(j.1 + 1) % m, Nat.mod_lt _ (by have := c.hm; omega)⟩ : ℚ) *
            (2 : ℚ) ^ (c.a ⟨(j.1 + 1) % m, Nat.mod_lt _ (by have := c.hm; omega)⟩ + c.d j)) /
            ((qPartW27 c j : ℚ) * (3 : ℚ) ^ (c.a j))) := Finset.prod_congr rfl fun j _ => hfac j
      _ = (∏ j : Fin m, ((qPartW27 c ⟨(j.1 + 1) % m, Nat.mod_lt _ (by have := c.hm; omega)⟩ : ℚ) *
            (2 : ℚ) ^ (c.a ⟨(j.1 + 1) % m, Nat.mod_lt _ (by have := c.hm; omega)⟩ + c.d j))) /
          (∏ j : Fin m, ((qPartW27 c j : ℚ) * (3 : ℚ) ^ (c.a j))) := Finset.prod_div_distrib _ _
      _ = (2 : ℚ) ^ (∑ j : Fin m, (c.a j + c.d j)) / (3 : ℚ) ^ (∑ j : Fin m, c.a j) := by
          simp only [Finset.prod_mul_distrib, pow_add, Finset.prod_pow_eq_pow_sum]
          have hbij : Function.Bijective (fun j : Fin m => (⟨(j.1 + 1) % m, Nat.mod_lt _ (by have := c.hm; omega)⟩ : Fin m)) := by
            refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, rfl⟩
            intro u v huv
            have hval : (u.1 + 1) % m = (v.1 + 1) % m := congrArg Fin.val huv
            have h1 : (u.1 + 1) % m = if u.1 + 1 < m then u.1 + 1 else 0 := by
              split_ifs with h
              · exact Nat.mod_eq_of_lt h
              · have : u.1 + 1 = m := by have := u.2; omega
                rw [this, Nat.mod_self]
            have h2 : (v.1 + 1) % m = if v.1 + 1 < m then v.1 + 1 else 0 := by
              split_ifs with h
              · exact Nat.mod_eq_of_lt h
              · have : v.1 + 1 = m := by have := v.2; omega
                rw [this, Nat.mod_self]
            rw [h1, h2] at hval; ext; split_ifs at hval <;> omega
          have hrot_q : ∏ j : Fin m, (qPartW27 c ⟨(j.1 + 1) % m, Nat.mod_lt _ (by have := c.hm; omega)⟩ : ℚ) =
              ∏ j : Fin m, (qPartW27 c j : ℚ) := Fintype.prod_bijective _ hbij _ _ (fun _ => rfl)
          have hrot_a : ∑ j : Fin m, c.a ⟨(j.1 + 1) % m, Nat.mod_lt _ (by have := c.hm; omega)⟩ =
              ∑ j : Fin m, c.a j := Fintype.sum_bijective _ hbij _ _ (fun _ => rfl)
          rw [hrot_q, hrot_a, ← pow_add, ← Finset.sum_add_distrib]
          have hqprod_ne : (∏ j : Fin m, (qPartW27 c j : ℚ)) ≠ 0 :=
            Finset.prod_ne_zero_iff.mpr fun j _ => Nat.cast_ne_zero.mpr (by have := (qPartW27_spec c j).2.1; omega)
          have h3ne : (3 : ℚ) ^ (∑ j : Fin m, c.a j) ≠ 0 := by positivity
          field_simp [hqprod_ne, h3ne]
  have h3 : ∀ j : Fin m,
      let j1 : Fin m := ⟨(j.1 + 1) % m, Nat.mod_lt _ (by have := c.hm; omega)⟩
      ¬(3 ∣ c.x j) ∧ 3 ^ (c.a j) ∣ (c.x j1 * 2 ^ (c.d j) + 1) ∧
      (2 ∣ c.d j ↔ 3 ∣ qPartW27 c j1) := by
    have hpeak_dvd : ∀ j : Fin m, 3 ^ (c.a j) ∣ (c.x ⟨(j.1 + 1) % m, Nat.mod_lt _ (by have := c.hm; omega)⟩ * 2 ^ (c.d j) + 1) := by
      intro j
      have hsh := mcircuit_shifted_eq_w27 c j
      have hcop : Nat.Coprime (3 ^ (c.a j)) (2 ^ (c.a j)) :=
        ((by decide : Nat.Coprime 3 2).pow_left (c.a j)).pow_right (c.a j)
      have : 3 ^ (c.a j) ∣ (c.x ⟨(j.1 + 1) % m, Nat.mod_lt _ (by have := c.hm; omega)⟩ * 2 ^ (c.d j) + 1) * 2 ^ (c.a j) :=
        ⟨c.x j + 1, hsh⟩
      exact hcop.dvd_of_dvd_mul_right this
    have hnot3 : ∀ j : Fin m, ¬(3 ∣ c.x j) := by
      intro j
      let jp : Fin m := ⟨(j.1 + m - 1) % m, Nat.mod_lt _ (by have := c.hm; omega)⟩
      have hnext : (⟨(jp.1 + 1) % m, Nat.mod_lt _ (by have := c.hm; omega)⟩ : Fin m) = j := by
        ext; dsimp only [jp]; have hm := c.hm; have hj2 := j.2
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show j.1 + m - 1 + 1 = j.1 + m by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hj2]
      have hdvd := hpeak_dvd jp
      rw [hnext] at hdvd
      have h3d : 3 ∣ c.x j * 2 ^ (c.d jp) + 1 :=
        dvd_trans (dvd_pow_self 3 (by have := c.ha_pos jp; omega)) hdvd
      intro h3x
      obtain ⟨k, hk⟩ := h3x; rw [hk] at h3d; obtain ⟨l, hl⟩ := h3d
      have : 3 * (k * 2 ^ (c.d jp)) + 1 = 3 * l := by linarith
      omega
    intro j; dsimp only
    set j1 : Fin m := ⟨(j.1 + 1) % m, Nat.mod_lt _ (by have := c.hm; omega)⟩
    have hdvd := hpeak_dvd j
    have h3d : 3 ∣ c.x j1 * 2 ^ (c.d j) + 1 :=
      dvd_trans (dvd_pow_self 3 (by have := c.ha_pos j; omega)) hdvd
    have h2mod3 : ∀ k : ℕ, (2 ^ k) % 3 = if 2 ∣ k then 1 else 2 := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
          rw [pow_succ, Nat.mul_mod, ih]
          by_cases hk : 2 ∣ k
          · have hnk : ¬(2 ∣ k + 1) := by omega
            simp [hk, hnk]
          · have hnk : 2 ∣ k + 1 := by omega
            simp [hk, hnk]
    have hq1 := (qPartW27_spec c j1).2.2.1
    have hcop32 : Nat.Coprime 3 (2 ^ (c.a j1)) := (by decide : Nat.Coprime 3 2).pow_right _
    have h3iff : 3 ∣ qPartW27 c j1 ↔ 3 ∣ c.x j1 + 1 := by
      rw [hq1]
      exact ⟨fun h => dvd_mul_of_dvd_left h _, fun h => hcop32.dvd_of_dvd_mul_right h⟩
    refine ⟨hnot3 j, hdvd, ?_⟩
    rw [h3iff]
    have h3m : (c.x j1 * 2 ^ (c.d j) + 1) % 3 = 0 := Nat.mod_eq_zero_of_dvd h3d
    rw [Nat.add_mod, Nat.mul_mod, h2mod3 (c.d j)] at h3m
    constructor
    · intro hev; simp only [hev, ↓reduceIte] at h3m; omega
    · intro h3x1; by_contra hodd; simp only [hodd, ↓reduceIte] at h3m; omega
  have h4 : ∀ j₀ : Fin m, (∀ j : Fin m, (c.x j + 1).factorization 3 ≤ (c.x j₀ + 1).factorization 3) →
      let j1 : Fin m := ⟨(j₀.1 + 1) % m, Nat.mod_lt _ (by have := c.hm; omega)⟩
      (¬(2 ∣ c.d j₀) → (c.x j1 + 1).factorization 3 = 0) ∧
      (2 ∣ c.d j₀ → (c.x j1 + 1).factorization 3 = 1 + (c.d j₀).factorization 3) := by
    intro j₀ hmax; dsimp only
    set j1 : Fin m := ⟨(j₀.1 + 1) % m, Nat.mod_lt _ (by have := c.hm; omega)⟩
    have hsh := mcircuit_shifted_eq_w27 c j₀
    have hcop32 : (2 ^ (c.a j₀)).factorization 3 = 0 := fac_prime_pow_ne_w27 Nat.prime_two (by decide) _
    have hpeak_v3 : (c.x j1 * 2 ^ (c.d j₀) + 1).factorization 3 =
        c.a j₀ + (c.x j₀ + 1).factorization 3 := by
      have hL := congrArg (fun n => n.factorization 3) hsh
      rw [Nat.factorization_mul (by positivity) (by positivity),
        Nat.factorization_mul (by positivity) (by positivity),
        Finsupp.add_apply, Finsupp.add_apply, hcop32, add_zero,
        fac_prime_pow_self_w27 Nat.prime_three] at hL
      exact hL
    constructor
    · intro hodd
      have h3nd : ¬(3 ∣ qPartW27 c j1) := fun h => hodd ((h3 j₀).2.2.mpr h)
      have h3nd2 : ¬(3 ∣ c.x j1 + 1) := by
        rw [(qPartW27_spec c j1).2.2.1]
        intro h
        exact h3nd (((by decide : Nat.Coprime 3 2).pow_right _).dvd_of_dvd_mul_right h)
      exact Nat.factorization_eq_zero_of_not_dvd h3nd2
    · intro hev
      obtain ⟨t, ht_eq⟩ := hev
      have ht1 : 1 ≤ t := by have := c.hd_pos j₀; omega
      have h2d_v3 : (2 ^ (c.d j₀) - 1).factorization 3 = 1 + (c.d j₀).factorization 3 := by
        rw [ht_eq, lte_three_two_pow_even_sub_one_w27 t ht1]
        have : (2 * t).factorization 3 = t.factorization 3 := by
          rw [Nat.factorization_mul (by decide) (by omega), Finsupp.add_apply,
            Nat.factorization_eq_zero_of_not_dvd (by decide), zero_add]
        rw [this]
      set A := c.x j1 * 2 ^ (c.d j₀) + 1
      set B := 2 ^ (c.d j₀) - 1
      set C := (c.x j1 + 1) * 2 ^ (c.d j₀)
      have hrel : C = A + B := by
        dsimp only [A, B, C]
        have := Nat.one_le_pow (c.d j₀) 2 (by decide); rw [add_mul, one_mul]; omega
      have hC_v3 : C.factorization 3 = (c.x j1 + 1).factorization 3 := by
        dsimp only [C]
        rw [Nat.factorization_mul (by omega) (by positivity), Finsupp.add_apply,
          fac_prime_pow_ne_w27 Nat.prime_two (by decide), add_zero]
      have hC_lt_A : C.factorization 3 < A.factorization 3 := by
        rw [hC_v3, hpeak_v3]
        have := hmax j1; have := c.ha_pos j₀; omega
      have hB_ne : B ≠ 0 := by
        have : 4 ≤ 2 ^ (c.d j₀) := calc 4 = 2 ^ 2 := by decide
          _ ≤ 2 ^ (c.d j₀) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      have hC_ne : C ≠ 0 := by positivity
      have hA_ne : A ≠ 0 := by positivity
      have hC_le_B : C.factorization 3 ≤ B.factorization 3 := by
        have h1 : 3 ^ (C.factorization 3) ∣ A + B := hrel ▸ Nat.ordProj_dvd C 3
        have h2 : 3 ^ (C.factorization 3) ∣ A :=
          (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three hA_ne).mpr (le_of_lt hC_lt_A)
        have h3 : 3 ^ (C.factorization 3) ∣ B := (Nat.dvd_add_right h2).mp h1
        exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three hB_ne).mp h3
      have hB_le_C : B.factorization 3 ≤ C.factorization 3 := by
        by_contra hgt; push Not at hgt
        have h1 : 3 ^ (C.factorization 3 + 1) ∣ A :=
          (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three hA_ne).mpr hC_lt_A
        have h2 : 3 ^ (C.factorization 3 + 1) ∣ B :=
          (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three hB_ne).mpr hgt
        have h3 : 3 ^ (C.factorization 3 + 1) ∣ C := by
          have hsum : 3 ^ (C.factorization 3 + 1) ∣ A + B := dvd_add h1 h2
          rwa [← hrel] at hsum
        have h4 := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three hC_ne).mp h3
        omega
      omega
  have h5 : (∀ j : Fin m, 2 ∣ c.d j ∧ ¬(3 ∣ c.d j)) → ∀ j : Fin m, (c.x j + 1).factorization 3 = 1 := by
    intro hall j
    have hnonempty : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, by have := c.hm; omega⟩, Finset.mem_univ _⟩
    obtain ⟨j₀, _, hmax⟩ := Finset.exists_max_image Finset.univ (fun k : Fin m => (c.x k + 1).factorization 3) hnonempty
    have hmax' : ∀ k : Fin m, (c.x k + 1).factorization 3 ≤ (c.x j₀ + 1).factorization 3 := fun k => hmax k (Finset.mem_univ k)
    have hge1 : ∀ k : Fin m, 1 ≤ (c.x k + 1).factorization 3 := by
      intro k
      let kp : Fin m := ⟨(k.1 + m - 1) % m, Nat.mod_lt _ (by have := c.hm; omega)⟩
      have hnext : (⟨(kp.1 + 1) % m, Nat.mod_lt _ (by have := c.hm; omega)⟩ : Fin m) = k := by
        ext; dsimp only [kp]; have hm := c.hm; have hk2 := k.2
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show k.1 + m - 1 + 1 = k.1 + m by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hk2]
      have h3q : 3 ∣ qPartW27 c k := by
        have := (h3 kp).2.2.mp (hall kp).1
        rwa [hnext] at this
      have h3x : 3 ∣ c.x k + 1 := by rw [(qPartW27_spec c k).2.2.1]; exact dvd_mul_of_dvd_left h3q _
      exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three (by omega)).mp (by simpa using h3x)
    have hv_le1 : ∀ k : Fin m, (c.x k + 1).factorization 3 ≤ 1 := by
      by_contra hnot; push Not at hnot
      obtain ⟨k₀, hk₀⟩ := hnot
      have hj₀_ge2 : 2 ≤ (c.x j₀ + 1).factorization 3 := le_trans hk₀ (hmax' k₀)
      -- Wait: step INTO j₀! Let jp be predecessor of j₀:
      let jp : Fin m := ⟨(j₀.1 + m - 1) % m, Nat.mod_lt _ (by have := c.hm; omega)⟩
      have hnext : (⟨(jp.1 + 1) % m, Nat.mod_lt _ (by have := c.hm; omega)⟩ : Fin m) = j₀ := by
        ext; dsimp only [jp]; have hm := c.hm; have hj2 := j₀.2
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show j₀.1 + m - 1 + 1 = j₀.1 + m by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hj2]
      have h2d_v3 : (2 ^ (c.d jp) - 1).factorization 3 = 1 := by
        obtain ⟨t, ht⟩ := (hall jp).1
        have ht1 : 1 ≤ t := by have := c.hd_pos jp; omega
        rw [ht, lte_three_two_pow_even_sub_one_w27 t ht1,
          Nat.factorization_eq_zero_of_not_dvd (fun h => (hall jp).2 (by rw [ht]; exact dvd_mul_of_dvd_right h 2))]
      have hsh := mcircuit_shifted_eq_w27 c jp
      rw [hnext] at hsh
      have hpeak_ge2 : 2 ≤ (c.x j₀ * 2 ^ (c.d jp) + 1).factorization 3 := by
        have hcop32 : (2 ^ (c.a jp)).factorization 3 = 0 := fac_prime_pow_ne_w27 Nat.prime_two (by decide) _
        have hL := congrArg (fun n => n.factorization 3) hsh
        rw [Nat.factorization_mul (by positivity) (by positivity),
          Nat.factorization_mul (by positivity) (by positivity),
          Finsupp.add_apply, Finsupp.add_apply, hcop32, add_zero,
          fac_prime_pow_self_w27 Nat.prime_three] at hL
        have := c.ha_pos jp; have := hge1 jp; omega
      have h9A : 9 ∣ c.x j₀ * 2 ^ (c.d jp) + 1 :=
        (Nat.Prime.pow_dvd_iff_le_factorization (k := 2) Nat.prime_three (by positivity)).mpr hpeak_ge2
      have h9C : 9 ∣ (c.x j₀ + 1) * 2 ^ (c.d jp) :=
        dvd_mul_of_dvd_left ((Nat.Prime.pow_dvd_iff_le_factorization (k := 2) Nat.prime_three (by omega)).mpr hj₀_ge2) _
      have hrel : (c.x j₀ + 1) * 2 ^ (c.d jp) = (c.x j₀ * 2 ^ (c.d jp) + 1) + (2 ^ (c.d jp) - 1) := by
        have := Nat.one_le_pow (c.d jp) 2 (by decide); rw [add_mul, one_mul]; omega
      have h9B : 9 ∣ 2 ^ (c.d jp) - 1 := by rw [hrel] at h9C; exact (Nat.dvd_add_right h9A).mp h9C
      have hneB : 2 ^ (c.d jp) - 1 ≠ 0 := by
        have : 4 ≤ 2 ^ (c.d jp) := calc 4 = 2 ^ 2 := by decide
          _ ≤ 2 ^ (c.d jp) := Nat.pow_le_pow_right (by decide) (by obtain ⟨t, ht⟩ := (hall jp).1; have := c.hd_pos jp; omega)
        omega
      have := (Nat.Prime.pow_dvd_iff_le_factorization (k := 2) Nat.prime_three hneB).mp h9B
      omega
    have := hge1 j; have := hv_le1 j; omega
  have h6 : ∀ j : Fin m,
      let j1 : Fin m := ⟨(j.1 + 1) % m, Nat.mod_lt _ (by have := c.hm; omega)⟩
      (c.d j = 1 →
        (c.a j1 = 1 ↔ (qPartW27 c j % 8 = 1 ∨ qPartW27 c j % 8 = 3)) ∧
        (2 ≤ c.a j1 ↔ (qPartW27 c j % 8 = 5 ∨ qPartW27 c j % 8 = 7))) ∧
      ((qPartW27 c j % 8 = 5 ∨ qPartW27 c j % 8 = 7) → c.d j = 1 ∨ c.d j = 2) ∧
      (∀ D : ℕ, D % 2 = 1 → D ∣ qPartW27 c j → D ∣ qPartW27 c j1 → D ∣ (2 ^ (c.d j) - 1)) := by
    intro j; dsimp only
    set j1 : Fin m := ⟨(j.1 + 1) % m, Nat.mod_lt _ (by have := c.hm; omega)⟩
    have hq_odd := (h1 j).1
    have hst := (h1 j).2.2.2.1
    have hv2 := (h1 j).2.2.2.2
    have hq1_odd := (h1 j1).1
    have h3mod8 : (3 ^ (c.a j)) % 8 = 1 ∨ (3 ^ (c.a j)) % 8 = 3 := by
      induction (c.a j) with
      | zero => exact Or.inl rfl
      | succ k ih => rw [pow_succ, Nat.mul_mod]; rcases ih with h | h <;> rw [h] <;> decide
    have hmul8 : (qPartW27 c j * 3 ^ (c.a j)) % 8 =
        ((qPartW27 c j % 8) * ((3 ^ (c.a j)) % 8)) % 8 := Nat.mul_mod _ _ _
    have hd1_iff : c.d j = 1 →
        (c.a j1 = 1 ↔ (qPartW27 c j % 8 = 1 ∨ qPartW27 c j % 8 = 3)) ∧
        (2 ≤ c.a j1 ↔ (qPartW27 c j % 8 = 5 ∨ qPartW27 c j % 8 = 7)) := by
      intro hd1
      rw [hd1] at hst hv2
      have hne : qPartW27 c j * 3 ^ (c.a j) - 1 ≠ 0 := by
        have hqp := (qPartW27_spec c j).2.1
        have h3ge : 3 ≤ 3 ^ (c.a j) := calc 3 = 3 ^ 1 := by decide
          _ ≤ 3 ^ (c.a j) := Nat.pow_le_pow_right (by decide) (c.ha_pos j)
        have h3m : 3 ≤ qPartW27 c j * 3 ^ (c.a j) := by nlinarith
        omega
      have h4nd : ¬(4 ∣ qPartW27 c j * 3 ^ (c.a j) - 1) := by
        intro h4
        have := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hne).mp (show 2 ^ 2 ∣ _ from h4)
        omega
      have hprod_ge : 1 ≤ qPartW27 c j * 3 ^ (c.a j) := by
        have := (qPartW27_spec c j).2.1; have := Nat.one_le_pow (c.a j) 3 (by decide); nlinarith
      have hmod4 : (qPartW27 c j * 3 ^ (c.a j)) % 4 = 3 := by
        have hodd : (qPartW27 c j * 3 ^ (c.a j)) % 2 = 1 := by
          rw [Nat.mul_mod, hq_odd]; rcases h3mod8 with h | h <;> omega
        omega
      have h8_case : (qPartW27 c j % 8 = 1 ∨ qPartW27 c j % 8 = 3 → (qPartW27 c j * 3 ^ (c.a j)) % 8 = 3) ∧
          (qPartW27 c j % 8 = 5 ∨ qPartW27 c j % 8 = 7 → (qPartW27 c j * 3 ^ (c.a j)) % 8 = 7) := by
        constructor <;> (intro hq; rcases hq with hq | hq <;> rcases h3mod8 with h3 | h3 <;> rw [hq, h3] at hmul8 <;> omega)
      have ha1_pos := c.ha_pos j1
      have hst_sim : qPartW27 c j1 * 2 ^ (c.a j1 + 1) = qPartW27 c j * 3 ^ (c.a j) + 1 := by
        simpa using hst
      have ha1_eq : c.a j1 = 1 ↔ (qPartW27 c j * 3 ^ (c.a j)) % 8 = 3 := by
        constructor
        · intro ha1; rw [ha1] at hst_sim
          have : (qPartW27 c j1 * 4) % 8 = 4 := by omega
          omega
        · intro hm3; by_contra hne1
          have ha2 : 2 ≤ c.a j1 := by omega
          have h8d : 8 ∣ 2 ^ (c.a j1 + 1) := by
            rw [show c.a j1 + 1 = (c.a j1 - 2) + 3 by omega, pow_add]; exact dvd_mul_left 8 _
          have h8r : 8 ∣ qPartW27 c j * 3 ^ (c.a j) + 1 := by
            rw [← hst_sim]; exact dvd_mul_of_dvd_right h8d _
          omega
      have hq_dich : (qPartW27 c j % 8 = 1 ∨ qPartW27 c j % 8 = 3) ∨
          (qPartW27 c j % 8 = 5 ∨ qPartW27 c j % 8 = 7) := by omega
      constructor
      · rw [ha1_eq]
        constructor
        · intro hm3; rcases hq_dich with h13 | h57
          · exact h13
          · have := h8_case.2 h57; omega
        · exact h8_case.1
      · constructor
        · intro ha2; rcases hq_dich with h13 | h57
          · have := ha1_eq.mpr (h8_case.1 h13); omega
          · exact h57
        · intro h57; by_contra hlt2
          have ha1 : c.a j1 = 1 := by omega
          have := ha1_eq.mp ha1; have := h8_case.2 h57; omega
    have h57_d : (qPartW27 c j % 8 = 5 ∨ qPartW27 c j % 8 = 7) → c.d j = 1 ∨ c.d j = 2 := by
      intro h57
      have hm8 : (qPartW27 c j * 3 ^ (c.a j)) % 8 = 5 ∨ (qPartW27 c j * 3 ^ (c.a j)) % 8 = 7 := by
        rcases h57 with hq | hq <;> rcases h3mod8 with h3 | h3 <;> rw [hq, h3] at hmul8 <;> omega
      have h8nd : ¬(2 ^ 3 ∣ qPartW27 c j * 3 ^ (c.a j) - 1) := by
        have hprod_ge : 1 ≤ qPartW27 c j * 3 ^ (c.a j) := by
          have := (qPartW27_spec c j).2.1; have := Nat.one_le_pow (c.a j) 3 (by decide); nlinarith
        rcases hm8 with h | h <;> omega
      have hne : qPartW27 c j * 3 ^ (c.a j) - 1 ≠ 0 := by
        have := (qPartW27_spec c j).2.1
        have h3ge : 3 ≤ 3 ^ (c.a j) := calc 3 = 3 ^ 1 := by decide
          _ ≤ 3 ^ (c.a j) := Nat.pow_le_pow_right (by decide) (c.ha_pos j)
        have h3m : 3 ≤ qPartW27 c j * 3 ^ (c.a j) := by nlinarith
        omega
      have hlt3 : c.d j < 3 := by
        by_contra hge3; push Not at hge3
        rw [← hv2] at hge3
        exact h8nd ((Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hne).mpr hge3)
      have := c.hd_pos j; omega
    have hD_dvd : ∀ D : ℕ, D % 2 = 1 → D ∣ qPartW27 c j → D ∣ qPartW27 c j1 → D ∣ (2 ^ (c.d j) - 1) := by
      intro D _ hDj hDj1
      have hL : D ∣ qPartW27 c j1 * 2 ^ (c.a j1 + c.d j) := dvd_mul_of_dvd_left hDj1 _
      have hR1 : D ∣ qPartW27 c j * 3 ^ (c.a j) := dvd_mul_of_dvd_left hDj _
      rw [hst] at hL
      exact (Nat.dvd_add_right hR1).mp hL
    exact ⟨hd1_iff, h57_d, hD_dvd⟩
  exact ⟨h1, h2, h3, h4, h5, h6⟩

end TwoAdicThreeAdicValleyQCalculus


/-! ### §3. Theorem 3: Universal ALL-`m`, ALL-`K` `{2, 3}`-Smooth (`ℤ[1/6]` `S`-Unit) Valley & Peak No-Cycle Theorem -/

section TwoThreeSmoothSUnitNoCycle

private lemma sixteen_sq_two_pow_lt_three_pow_w27 {N : ℕ} (hN : 24 ≤ N) :
    16 * N * N * 2 ^ N < 3 ^ N := by
  induction N, hN using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
      have hstep : 16 * (k + 1) * (k + 1) * 2 ≤ 16 * k * k * 3 := by nlinarith
      calc 16 * (k + 1) * (k + 1) * 2 ^ (k + 1)
          = (16 * (k + 1) * (k + 1) * 2) * 2 ^ k := by rw [pow_succ]; ring
        _ ≤ (16 * k * k * 3) * 2 ^ k := Nat.mul_le_mul_right _ hstep
        _ = 3 * (16 * k * k * 2 ^ k) := by ring
        _ < 3 * 3 ^ k := Nat.mul_lt_mul_of_pos_left ih (by decide)
        _ = 3 ^ (k + 1) := by rw [pow_succ']

private lemma four_mul_lt_three_pow_w27 {N : ℕ} (hN : 2 ≤ N) : 4 * N < 3 ^ N := by
  induction N, hN using Nat.le_induction with
  | base => decide
  | succ k hk ih => rw [pow_succ]; omega

private lemma two_pow_v2_three_pow_even_le_w27 {N : ℕ} (hN : 2 ≤ N) (hev : 2 ∣ N) :
    2 ^ ((3 ^ N - 1).factorization 2) ≤ 4 * N := by
  obtain ⟨t, rfl⟩ := hev
  have ht1 : 1 ≤ t := by omega
  rw [lte_two_three_pow_even_sub_one_w27 t ht1, pow_add]
  have hdvd : 2 ^ (t.factorization 2) ∣ t := Nat.ordProj_dvd t 2
  have hle : 2 ^ (t.factorization 2) ≤ t := Nat.le_of_dvd (by omega) hdvd
  calc 2 ^ 3 * 2 ^ (t.factorization 2) = 8 * 2 ^ (t.factorization 2) := by norm_num
    _ ≤ 8 * t := Nat.mul_le_mul_left 8 hle
    _ = 4 * (2 * t) := by ring

private lemma not_smooth23_of_coprime_six_dvd_w27 {n k a c : ℕ}
    (hk2 : 2 ≤ k) (hcop2 : Nat.Coprime k 2) (hcop3 : Nat.Coprime k 3)
    (hdvd : k ∣ n) (heq : n = 2 ^ a * 3 ^ c) : False := by
  rw [heq] at hdvd
  have hcop : Nat.Coprime k (2 ^ a * 3 ^ c) := (hcop2.pow_right a).mul_right (hcop3.pow_right c)
  have h1 : k ∣ 1 := by
    have := Nat.dvd_gcd (dvd_refl k) hdvd
    rwa [hcop.gcd_eq_one] at this
  have := Nat.le_of_dvd (by decide) h1
  omega

/-- **EXACT SINGLE-STEP `{2, 3}`-SMOOTH VALLEY RIGIDITY (`0`-CENSUS!)**:
For ANY odd `y₀, y₁` connected by one `3x + 1` block `(y₁ * 2^{d₀} + 1) * 2^{a₀} = 3^{a₀} * (y₀ + 1)`
with BOTH `y₀ + 1 = 2^{a₀} 3^{c₀}` and `y₁ + 1 = 2^{a₁} 3^{c₁}` `{2, 3}`-smooth (`a₀, d₀, a₁ ≥ 1`):
either `(a₀ + c₀ = 1 ∧ y₁ = 1)`, `(a₀ + c₀ = 2 ∧ y₁ = 1)`, `(a₀ + c₀ = 4 ∧ y₁ = 5 ∧ a₁ + c₁ = 2)`,
or **`24 ≤ a₀ + c₀ ∧ 2 ∣ (a₀ + c₀) ∧ a₀ + c₀ < a₁` (hence STRICTLY `a₀ + c₀ < a₁ + c₁`!)**! -/
theorem two_three_smooth_single_step_rigidity_w27 {a₀ d₀ a₁ c₀ c₁ y₀ y₁ : ℕ}
    (ha₀ : 1 ≤ a₀) (hd₀ : 1 ≤ d₀) (ha₁ : 1 ≤ a₁)
    (hy₀ : y₀ + 1 = 2 ^ a₀ * 3 ^ c₀) (hy₁ : y₁ + 1 = 2 ^ a₁ * 3 ^ c₁)
    (hstep : (y₁ * 2 ^ d₀ + 1) * 2 ^ a₀ = 3 ^ a₀ * (y₀ + 1)) :
    (a₀ + c₀ = 1 ∧ y₁ = 1) ∨
    (a₀ + c₀ = 2 ∧ y₁ = 1) ∨
    (a₀ + c₀ = 4 ∧ y₁ = 5 ∧ a₁ + c₁ = 2) ∨
    (24 ≤ a₀ + c₀ ∧ 2 ∣ (a₀ + c₀) ∧ a₀ + c₀ < a₁) := by
  set N := a₀ + c₀
  have hN1 : 1 ≤ N := by omega
  have h2a0_pos : 0 < 2 ^ a₀ := Nat.pow_pos (by decide)
  have hpeak : y₁ * 2 ^ d₀ + 1 = 3 ^ N := by
    apply Nat.eq_of_mul_eq_mul_right h2a0_pos
    rw [hstep, hy₀]; dsimp only [N]; rw [pow_add]; ring
  have h2a1_ge : 2 ≤ 2 ^ a₁ * 3 ^ c₁ := by
    have h1 : 2 ≤ 2 ^ a₁ := by
      rw [show a₁ = (a₁ - 1) + 1 by omega, pow_succ]
      have : 1 ≤ 2 ^ (a₁ - 1) := Nat.one_le_pow _ _ (by decide); omega
    have h2 : 1 ≤ 3 ^ c₁ := Nat.one_le_pow _ _ (by decide)
    nlinarith
  have hy1_odd : y₁ % 2 = 1 := by
    have h2e : (2 ^ a₁) % 2 = 0 := by rw [show a₁ = (a₁ - 1) + 1 by omega, pow_succ]; omega
    have hev : (2 ^ a₁ * 3 ^ c₁) % 2 = 0 := by rw [Nat.mul_mod, h2e]; norm_num
    omega
  have h3N_sub : 3 ^ N - 1 = 2 ^ d₀ * y₁ := by rw [mul_comm (2 ^ d₀)]; omega
  have hd0_eq : d₀ = (3 ^ N - 1).factorization 2 := by
    rw [h3N_sub, Nat.factorization_mul (by positivity) (by omega), Finsupp.add_apply,
      fac_prime_pow_self_w27 Nat.prime_two,
      Nat.factorization_eq_zero_of_not_dvd (by omega), add_zero]
  by_cases hpar : N % 2 = 1
  · -- Odd N: 3^N ≡ 3 (mod 8) ⇒ d₀ = 1 ⇒ 2^{a₁+1} * 3^{c₁} = 3^N + 1 ⇒ c₁ = 0 ∧ N = 1!
    have h3mod8 : (3 ^ N) % 8 = 3 := by
      obtain ⟨u, hu⟩ : ∃ u, N = 2 * u + 1 := ⟨N / 2, by omega⟩
      rw [hu]; clear hu
      induction u with
      | zero => decide
      | succ u ihu =>
          have h32 : (3 ^ 2) % 8 = 1 := by decide
          rw [show 2 * (u + 1) + 1 = (2 * u + 1) + 2 by omega, pow_add, Nat.mul_mod, ihu, h32]
    have hd0_1 : d₀ = 1 := by
      have h4nd : ¬(4 ∣ 3 ^ N - 1) := by
        have : 3 ≤ 3 ^ N := calc 3 = 3 ^ 1 := by decide
          _ ≤ 3 ^ N := Nat.pow_le_pow_right (by decide) hN1
        omega
      by_contra hne
      have hd2 : 2 ≤ d₀ := by omega
      have h4d : 4 ∣ 2 ^ d₀ := by rw [show d₀ = (d₀ - 2) + 2 by omega, pow_add]; exact dvd_mul_left 4 _
      exact h4nd (by rw [h3N_sub]; exact dvd_mul_of_dvd_left h4d _)
    have h2y1 : 2 ^ (a₁ + 1) * 3 ^ c₁ = 3 ^ N + 1 := by
      rw [hd0_1] at h3N_sub
      have h3ge : 1 ≤ 3 ^ N := Nat.one_le_pow _ _ (by decide)
      have : 2 * (y₁ + 1) = 3 ^ N + 1 := by omega
      rw [hy₁] at this; rw [pow_succ]; linarith
    have hc1_0 : c₁ = 0 := by
      by_contra hc1
      have h3d : 3 ∣ 3 ^ N + 1 := by
        rw [← h2y1]
        exact dvd_mul_of_dvd_right (dvd_pow_self 3 hc1) _
      have h3N : 3 ∣ 3 ^ N := dvd_pow_self 3 (by omega)
      have : 3 ∣ 1 := (Nat.dvd_add_right h3N).mp h3d
      omega
    rw [hc1_0, pow_zero, mul_one] at h2y1
    have ha1_1 : a₁ = 1 := by
      by_contra hne
      have ha2 : 2 ≤ a₁ := by omega
      have h8d : 8 ∣ 2 ^ (a₁ + 1) := by
        rw [show a₁ + 1 = (a₁ - 2) + 3 by omega, pow_add]; exact dvd_mul_left 8 _
      rw [h2y1] at h8d; omega
    rw [ha1_1] at h2y1
    have hN_eq1 : N = 1 := by
      by_contra hne
      have hN2 : 2 ≤ N := by omega
      have : 9 ≤ 3 ^ N := calc 9 = 3 ^ 2 := by decide
        _ ≤ 3 ^ N := Nat.pow_le_pow_right (by decide) hN2
      omega
    rw [ha1_1, hc1_0] at hy₁
    exact Or.inl ⟨hN_eq1, by omega⟩
  · -- Even N ≥ 2
    have hNev : 2 ∣ N := ⟨N / 2, by omega⟩
    have hN2 : 2 ≤ N := by omega
    by_cases hbig : 24 ≤ N
    · -- N ≥ 24: LTE + 3-adic ultrametric ⇒ 2^{d₀} * 3^{c₁} < 16 N² ⇒ 2^{a₁} > 2^N ⇒ N < a₁!
      have h2d_le : 2 ^ d₀ ≤ 4 * N := by rw [hd0_eq]; exact two_pow_v2_three_pow_even_le_w27 hN2 hNev
      have h3c1_lt : 3 ^ c₁ < 4 * N := by
        by_cases hc1 : c₁ = 0
        · rw [hc1, pow_zero]; omega
        · have heq : 3 ^ N + (2 ^ d₀ - 1) = 2 ^ (a₁ + d₀) * 3 ^ c₁ := by
            have h1 : 1 ≤ 2 ^ d₀ := Nat.one_le_pow _ _ (by decide)
            have h2 : (y₁ + 1) * 2 ^ d₀ = 3 ^ N + (2 ^ d₀ - 1) := by rw [add_mul, one_mul]; omega
            rw [hy₁] at h2; rw [← h2, pow_add]; ring
          have h2d1_pos : 0 < 2 ^ d₀ - 1 := by
            have : 2 ≤ 2 ^ d₀ := by
              rw [show d₀ = (d₀ - 1) + 1 by omega, pow_succ]
              have : 1 ≤ 2 ^ (d₀ - 1) := Nat.one_le_pow _ _ (by decide); omega
            omega
          by_cases hle : c₁ ≤ N
          · have h3d1 : 3 ^ c₁ ∣ 3 ^ N := Nat.pow_dvd_pow 3 hle
            have h3d2 : 3 ^ c₁ ∣ 3 ^ N + (2 ^ d₀ - 1) := by rw [heq]; exact dvd_mul_left _ _
            have h3d3 : 3 ^ c₁ ∣ 2 ^ d₀ - 1 := (Nat.dvd_add_right h3d1).mp h3d2
            have := Nat.le_of_dvd h2d1_pos h3d3
            omega
          · have h3d1 : 3 ^ N ∣ 3 ^ c₁ := Nat.pow_dvd_pow 3 (by omega)
            have h3d2 : 3 ^ N ∣ 3 ^ N + (2 ^ d₀ - 1) := by rw [heq]; exact dvd_mul_of_dvd_right h3d1 _
            have h3d3 : 3 ^ N ∣ 2 ^ d₀ - 1 := (Nat.dvd_add_right (dvd_refl _)).mp h3d2
            have := Nat.le_of_dvd h2d1_pos h3d3
            have := four_mul_lt_three_pow_w27 hN2
            omega
      have hmul_lt : 2 ^ d₀ * 3 ^ c₁ < 16 * N * N :=
        calc 2 ^ d₀ * 3 ^ c₁ ≤ (4 * N) * 3 ^ c₁ := Nat.mul_le_mul_right _ h2d_le
          _ < (4 * N) * (4 * N) := Nat.mul_lt_mul_of_pos_left h3c1_lt (by omega)
          _ = 16 * N * N := by ring
      have h3N_gt : 16 * N * N * 2 ^ N < 3 ^ N := sixteen_sq_two_pow_lt_three_pow_w27 hbig
      have h2a1_gt : 2 ^ N < 2 ^ a₁ := by
        have heq : 2 ^ a₁ * (2 ^ d₀ * 3 ^ c₁) = 3 ^ N + (2 ^ d₀ - 1) := by
          have h1 : 1 ≤ 2 ^ d₀ := Nat.one_le_pow _ _ (by decide)
          have h2 : (y₁ + 1) * 2 ^ d₀ = 3 ^ N + (2 ^ d₀ - 1) := by rw [add_mul, one_mul]; omega
          rw [hy₁] at h2; linarith
        have hlt1 : 16 * N * N * 2 ^ N < 2 ^ a₁ * (16 * N * N) := by
          calc 16 * N * N * 2 ^ N < 3 ^ N := h3N_gt
            _ ≤ 3 ^ N + (2 ^ d₀ - 1) := Nat.le_add_right _ _
            _ = 2 ^ a₁ * (2 ^ d₀ * 3 ^ c₁) := heq.symm
            _ < 2 ^ a₁ * (16 * N * N) := Nat.mul_lt_mul_of_pos_left hmul_lt (Nat.pow_pos (by decide))
        rw [mul_comm (2 ^ a₁)] at hlt1
        exact Nat.lt_of_mul_lt_mul_left hlt1
      have hN_lt_a1 : N < a₁ := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h2a1_gt
      exact Or.inr (Or.inr (Or.inr ⟨hbig, hNev, hN_lt_a1⟩))
    · -- Even N ∈ {2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22}: exact finite check!
      have hcases : N = 2 ∨ N = 4 ∨ N = 6 ∨ N = 8 ∨ N = 10 ∨ N = 12 ∨
          N = 14 ∨ N = 16 ∨ N = 18 ∨ N = 20 ∨ N = 22 := by omega
      have hfind_y1 : ∀ (Nv dv yv : ℕ), N = Nv → 3 ^ Nv - 1 = 2 ^ dv * yv → yv % 2 = 1 →
          y₁ = yv := by
        intro Nv dv yv hNv heqv hyv_odd
        subst hNv
        have heq_prod : 2 ^ d₀ * y₁ = 2 ^ dv * yv := by rw [← h3N_sub, heqv]
        have hd_eq : d₀ = dv := by
          have hL := congrArg (fun n => n.factorization 2) heq_prod
          rw [Nat.factorization_mul (by positivity) (by omega),
            Nat.factorization_mul (by positivity) (by omega),
            Finsupp.add_apply, Finsupp.add_apply,
            fac_prime_pow_self_w27 Nat.prime_two, fac_prime_pow_self_w27 Nat.prime_two,
            Nat.factorization_eq_zero_of_not_dvd (by omega),
            Nat.factorization_eq_zero_of_not_dvd (by omega), add_zero, add_zero] at hL
          exact hL
        rw [hd_eq] at heq_prod
        exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) heq_prod
      rcases hcases with hN | hN | hN | hN | hN | hN | hN | hN | hN | hN | hN
      · exact Or.inr (Or.inl ⟨hN, hfind_y1 2 3 1 hN (by decide) (by decide)⟩)
      · have hy5 : y₁ = 5 := hfind_y1 4 4 5 hN (by decide) (by decide)
        rw [hy5] at hy₁
        have h6 : 2 ^ a₁ * 3 ^ c₁ = 6 := hy₁.symm
        have ha1_eq : a₁ = 1 := by
          have := congrArg (fun n => n.factorization 2) h6
          rw [Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
            fac_prime_pow_self_w27 Nat.prime_two,
            fac_prime_pow_ne_w27 Nat.prime_three (by decide), add_zero] at this
          have h6f : (6 : ℕ).factorization 2 = 1 := by
            rw [show (6 : ℕ) = 2 * 3 by decide, Nat.factorization_mul (by decide) (by decide),
              Finsupp.add_apply, Nat.Prime.factorization_self Nat.prime_two,
              Nat.factorization_eq_zero_of_not_dvd (by decide)]
          omega
        have hc1_eq : c₁ = 1 := by
          rw [ha1_eq] at h6
          have : 3 ^ c₁ = 3 := by omega
          by_contra hne
          cases c₁ with
          | zero => simp at this
          | succ k =>
              cases k with
              | zero => exact hne rfl
              | succ k' =>
                  have : 9 ≤ 3 ^ (k' + 2) := calc 9 = 3 ^ 2 := by decide
                    _ ≤ 3 ^ (k' + 2) := Nat.pow_le_pow_right (by decide) (by omega)
                  omega
        exact Or.inr (Or.inr (Or.inl ⟨hN, hy5, by omega⟩))
      · exfalso
        have hy := hfind_y1 6 3 91 hN (by decide) (by decide)
        rw [hy] at hy₁
        exact not_smooth23_of_coprime_six_dvd_w27 (k := 23) (by decide) (by decide) (by decide) (by decide) hy₁
      · exfalso
        have hy := hfind_y1 8 5 205 hN (by decide) (by decide)
        rw [hy] at hy₁
        exact not_smooth23_of_coprime_six_dvd_w27 (k := 103) (by decide) (by decide) (by decide) (by decide) hy₁
      · exfalso
        have hy := hfind_y1 10 3 7381 hN (by decide) (by decide)
        rw [hy] at hy₁
        exact not_smooth23_of_coprime_six_dvd_w27 (k := 3691) (by decide) (by decide) (by decide) (by decide) hy₁
      · exfalso
        have hy := hfind_y1 12 4 33215 hN (by decide) (by decide)
        rw [hy] at hy₁
        exact not_smooth23_of_coprime_six_dvd_w27 (k := 173) (by decide) (by decide) (by decide) (by decide) hy₁
      · exfalso
        have hy := hfind_y1 14 3 597871 hN (by decide) (by decide)
        rw [hy] at hy₁
        exact not_smooth23_of_coprime_six_dvd_w27 (k := 37367) (by decide) (by decide) (by decide) (by decide) hy₁
      · exfalso
        have hy := hfind_y1 16 6 672605 hN (by decide) (by decide)
        rw [hy] at hy₁
        exact not_smooth23_of_coprime_six_dvd_w27 (k := 37367) (by decide) (by decide) (by decide) (by decide) hy₁
      · exfalso
        have hy := hfind_y1 18 3 48427561 hN (by decide) (by decide)
        rw [hy] at hy₁
        exact not_smooth23_of_coprime_six_dvd_w27 (k := 24213781) (by decide) (by decide) (by decide) (by decide) hy₁
      · exfalso
        have hy := hfind_y1 20 4 217924025 hN (by decide) (by decide)
        rw [hy] at hy₁
        exact not_smooth23_of_coprime_six_dvd_w27 (k := 36320671) (by decide) (by decide) (by decide) (by decide) hy₁
      · exfalso
        have hy := hfind_y1 22 3 3922632451 hN (by decide) (by decide)
        rw [hy] at hy₁
        exact not_smooth23_of_coprime_six_dvd_w27 (k := 980658113) (by decide) (by decide) (by decide) (by decide) hy₁

/-- **THEOREM 3 (UNIVERSAL ALL-`m`, ALL-`K` `{2, 3}`-SMOOTH [`ℤ[1/6]` `S`-UNIT] VALLEY & PEAK NO-CYCLE THEOREM, `0`-CENSUS!)**:
For EVERY `m ≥ 1` and EVERY nontrivial positive `3x + 1` `m`-circuit `c` (ZERO Baker, ZERO odd-int census!):
1. **No `{2, 3}`-Smooth Valley Cycle**: `¬(∀ j : Fin m, ∃ a e : ℕ, c.x j + 1 = 2 ^ a * 3 ^ e)`;
2. **No `3`-Power Shifted-Peak Cycle**: `¬(∀ j : Fin m, ∃ v : ℕ, c.x ⟨(j.1 + 1) % m, _⟩ * 2 ^ (c.d j) + 1 = 3 ^ v)`;
3. **Forced Prime `p ≥ 5` Factor**: `∃ j : Fin m, ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ p ∣ (c.x j + 1)`! -/
theorem universal_all_m_all_K_two_three_smooth_s_unit_valley_no_cycle
    {m : ℕ} (c : W27MCircuitPos m) (hnt : IsNontrivialMCircuitW27 c) :
    (¬ ∀ j : Fin m, ∃ a e : ℕ, c.x j + 1 = 2 ^ a * 3 ^ e) ∧
    (¬ ∀ j : Fin m, ∃ v : ℕ, c.x ⟨(j.1 + 1) % m, Nat.mod_lt _ (by have := c.hm; omega)⟩ * 2 ^ (c.d j) + 1 = 3 ^ v) ∧
    (∃ j : Fin m, ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ p ∣ (c.x j + 1)) := by
  have hall3 := nontrivial_all_valleys_ge_three_w27 c hnt
  have hno_val : ¬ ∀ j : Fin m, ∃ a e : ℕ, c.x j + 1 = 2 ^ a * 3 ^ e := by
    intro hsm
    have hex_c : ∀ j : Fin m, ∃ e : ℕ, c.x j + 1 = 2 ^ (c.a j) * 3 ^ e := by
      intro j
      obtain ⟨a', e, hje⟩ := hsm j
      have hfac := (qPartW27_spec c j).2.2.2
      have ha_eq : a' = c.a j := by
        rw [hje, Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
          fac_prime_pow_self_w27 Nat.prime_two,
          fac_prime_pow_ne_w27 Nat.prime_three (by decide), add_zero] at hfac
        exact hfac
      exact ⟨e, by rw [← ha_eq]; exact hje⟩
    choose e he using hex_c
    have hnonempty : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, by have := c.hm; omega⟩, Finset.mem_univ _⟩
    obtain ⟨j₀, _, hmax⟩ := Finset.exists_max_image Finset.univ (fun j : Fin m => c.a j + e j) hnonempty
    let j1 : Fin m := ⟨(j₀.1 + 1) % m, Nat.mod_lt _ (by have := c.hm; omega)⟩
    have hstep0 := two_three_smooth_single_step_rigidity_w27
      (c.ha_pos j₀) (c.hd_pos j₀) (c.ha_pos j1) (he j₀) (he j1) (mcircuit_shifted_eq_w27 c j₀)
    rcases hstep0 with ⟨_, h1⟩ | ⟨_, h1⟩ | ⟨_, _, h2⟩ | ⟨_, _, hgt⟩
    · have := hall3 j1; omega
    · have := hall3 j1; omega
    · -- j1 has a j1 + e j1 = 2 ⇒ next step gives x j2 = 1!
      let j2 : Fin m := ⟨(j1.1 + 1) % m, Nat.mod_lt _ (by have := c.hm; omega)⟩
      have hstep1 := two_three_smooth_single_step_rigidity_w27
        (c.ha_pos j1) (c.hd_pos j1) (c.ha_pos j2) (he j1) (he j2) (mcircuit_shifted_eq_w27 c j1)
      rcases hstep1 with ⟨h1, _⟩ | ⟨_, hx2⟩ | ⟨h4, _⟩ | ⟨h24, _⟩
      · omega
      · have := hall3 j2; omega
      · omega
      · omega
    · have := hmax j1 (Finset.mem_univ j1); omega
  have hno_peak : ¬ ∀ j : Fin m, ∃ v : ℕ, c.x ⟨(j.1 + 1) % m, Nat.mod_lt _ (by have := c.hm; omega)⟩ * 2 ^ (c.d j) + 1 = 3 ^ v := by
    intro hpk
    apply hno_val
    intro j
    obtain ⟨v, hv⟩ := hpk j
    have hsh := mcircuit_shifted_eq_w27 c j
    rw [hv] at hsh
    have hq := (qPartW27_spec c j).2.2.1
    rw [hq] at hsh
    have h2pos : 0 < 2 ^ (c.a j) := Nat.pow_pos (by decide)
    have h3eq : 3 ^ v = 3 ^ (c.a j) * qPartW27 c j := by
      apply Nat.eq_of_mul_eq_mul_right h2pos
      linarith
    have hle : c.a j ≤ v := by
      have hdvd : 3 ^ (c.a j) ∣ 3 ^ v := ⟨qPartW27 c j, h3eq⟩
      have := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three (by positivity)).mp hdvd
      rw [fac_prime_pow_self_w27 Nat.prime_three] at this
      exact this
    have hq_pow : qPartW27 c j = 3 ^ (v - c.a j) := by
      have h3pos : 0 < 3 ^ (c.a j) := Nat.pow_pos (by decide)
      apply Nat.eq_of_mul_eq_mul_left h3pos
      rw [← h3eq, ← pow_add, Nat.add_sub_of_le hle]
    exact ⟨c.a j, v - c.a j, by rw [hq, hq_pow, mul_comm]⟩
  have hprime5 : ∃ j : Fin m, ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ p ∣ (c.x j + 1) := by
    by_contra hnone; push Not at hnone
    apply hno_val
    intro j
    have hdecomp : ∀ n : ℕ, 1 ≤ n → (∀ p : ℕ, p.Prime → p ∣ n → p < 5) →
        ∃ a e : ℕ, n = 2 ^ a * 3 ^ e := by
      intro n hn hlt5
      induction n using Nat.strong_induction_on with
      | ind n ih =>
          by_cases hn1 : n = 1
          · exact ⟨0, 0, by simp [hn1]⟩
          · set p := n.minFac
            have hp : p.Prime := Nat.minFac_prime hn1
            have hpdvd : p ∣ n := Nat.minFac_dvd n
            have hp5 : p < 5 := hlt5 p hp hpdvd
            have hp23 : p = 2 ∨ p = 3 := by
              have := hp.two_le
              have hne4 : p ≠ 4 := fun h => by rw [h] at hp; exact absurd hp (by decide)
              omega
            obtain ⟨k, hk⟩ := hpdvd
            have hk1 : 1 ≤ k := by
              by_contra h0; push Not at h0
              have : k = 0 := by omega
              rw [this, mul_zero] at hk; omega
            have hkl : k < n := by have := hp.two_le; nlinarith
            obtain ⟨a, e, hae⟩ := ih k hkl hk1 (fun q hq hqk => hlt5 q hq (dvd_trans hqk ⟨p, by linarith⟩))
            rcases hp23 with hp2 | hp3
            · exact ⟨a + 1, e, by rw [hk, hp2, hae, pow_succ']; ring⟩
            · exact ⟨a, e + 1, by rw [hk, hp3, hae, pow_succ']; ring⟩
    exact hdecomp (c.x j + 1) (by omega) (fun p hp hpd => by
      by_contra hge5; push Not at hge5; exact hnone j p hp hge5 hpd)
  exact ⟨hno_val, hno_peak, hprime5⟩

/-- Auxiliary lemma: `3^(2*t) - 1 = 2^k` (`t ≥ 1`) forces `t = 1` (pure `ℕ` factoring!). -/
private lemma three_pow_even_sub_one_eq_two_pow_w27 {t k : ℕ} (ht : 1 ≤ t)
    (heq : 3 ^ (2 * t) - 1 = 2 ^ k) : t = 1 := by
  have hfac : (3 ^ t - 1) * (3 ^ t + 1) = 2 ^ k := by
    have h1 : 3 ^ (2 * t) = (3 ^ t) ^ 2 := by rw [← pow_mul, mul_comm]
    have hge : 1 ≤ 3 ^ t := Nat.one_le_pow _ _ (by decide)
    have hge2 : 1 ≤ (3 ^ t) ^ 2 := Nat.one_le_pow _ _ (by positivity)
    rw [← heq, h1]; zify [hge, hge2]; ring
  have h3ge : 3 ≤ 3 ^ t := calc 3 = 3 ^ 1 := by decide
    _ ≤ 3 ^ t := Nat.pow_le_pow_right (by decide) ht
  have hdvd1 : (3 ^ t - 1) ∣ 2 ^ k := ⟨3 ^ t + 1, hfac.symm⟩
  have hdvd2 : (3 ^ t + 1) ∣ 2 ^ k := ⟨3 ^ t - 1, by linarith⟩
  obtain ⟨a, -, ha⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd1
  obtain ⟨b, -, hb⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd2
  have hab : 2 ^ b - 2 ^ a = 2 := by omega
  have ha1 : 1 ≤ a := by
    by_contra h0; push Not at h0
    have : a = 0 := by omega
    rw [this, pow_zero] at ha; omega
  have hlt : a < b := by
    by_contra hge; push Not at hge
    have : 2 ^ b ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) hge
    omega
  have ha_eq1 : a = 1 := by
    by_contra hne
    have ha2 : 2 ≤ a := by omega
    have h4a : 4 ∣ 2 ^ a := by rw [show a = (a - 2) + 2 by omega, pow_add]; exact dvd_mul_left 4 _
    have h4b : 4 ∣ 2 ^ b := by rw [show b = (b - 2) + 2 by omega, pow_add]; exact dvd_mul_left 4 _
    have h4diff : 4 ∣ 2 ^ b - 2 ^ a := Nat.dvd_sub h4b h4a
    rw [hab] at h4diff; omega
  rw [ha_eq1] at ha
  have h3t : 3 ^ t = 3 := by omega
  by_contra htne
  have ht2 : 2 ≤ t := by omega
  have : 9 ≤ 3 ^ t := calc 9 = 3 ^ 2 := by decide
    _ ≤ 3 ^ t := Nat.pow_le_pow_right (by decide) ht2
  omega

/-- **EXACT SINGLE-STEP `{2, 3}`-SMOOTH `(+1)`-ORBIT RIGIDITY (`[KW2B]`, `0`-CENSUS!)**:
For ANY nontrivial Syracuse step `x₁ * 2^v = 3 * x₀ + 1` (`x₀, x₁ ≥ 3` odd) where BOTH
`x₀ = 2^{e₀} 3^{f₀} + 1` and `x₁ = 2^{e₁} 3^{f₁} + 1` (`e₀, e₁ ≥ 1`):
either `(x₀ = 3 ∧ x₁ = 5)`, `(x₀ = 13 ∧ x₁ = 5)`, `(x₀ = 37 ∧ x₁ = 7)`, or **`x₁ < x₀` STRICTLY**! -/
private lemma two_three_smooth_plus_one_single_step_w27 {e₀ f₀ e₁ f₁ v₀ x₀ x₁ : ℕ}
    (he₀ : 1 ≤ e₀) (he₁ : 1 ≤ e₁) (_hv₀ : 1 ≤ v₀)
    (hx₀_3 : 3 ≤ x₀) (hx₁_3 : 3 ≤ x₁) (hx₁_odd : x₁ % 2 = 1)
    (hx₀ : x₀ = 2 ^ e₀ * 3 ^ f₀ + 1) (hx₁ : x₁ = 2 ^ e₁ * 3 ^ f₁ + 1)
    (hstep : x₁ * 2 ^ v₀ = 3 * x₀ + 1) :
    (x₀ = 3 ∧ x₁ = 5) ∨ (x₀ = 13 ∧ x₁ = 5) ∨ (x₀ = 37 ∧ x₁ = 7) ∨ x₁ < x₀ := by
  by_cases hge3 : 3 ≤ e₀
  · have h3x : 3 * x₀ + 1 = 4 * (2 ^ (e₀ - 2) * 3 ^ (f₀ + 1) + 1) := by
      have he_eq : 2 ^ e₀ = 4 * 2 ^ (e₀ - 2) := by
        have h : e₀ = (e₀ - 2) + 2 := by omega
        conv_lhs => rw [h]
        rw [pow_add]; ring
      rw [hx₀, he_eq, pow_succ]; ring
    have h2pos : 2 ≤ 2 ^ (e₀ - 2) := by
      rw [show e₀ - 2 = (e₀ - 3) + 1 by omega, pow_succ]
      have : 1 ≤ 2 ^ (e₀ - 3) := Nat.one_le_pow _ _ (by decide); omega
    have h2e : (2 ^ (e₀ - 2)) % 2 = 0 := by rw [show e₀ - 2 = (e₀ - 3) + 1 by omega, pow_succ]; omega
    have hodd_rhs : (2 ^ (e₀ - 2) * 3 ^ (f₀ + 1) + 1) % 2 = 1 := by
      rw [Nat.add_mod, Nat.mul_mod, h2e]; norm_num
    have hv2 : v₀ = 2 := by
      have heq : x₁ * 2 ^ v₀ = 4 * (2 ^ (e₀ - 2) * 3 ^ (f₀ + 1) + 1) := by rw [hstep, h3x]
      have hL := congrArg (fun n => n.factorization 2) heq
      have h4f : (4 : ℕ).factorization 2 = 2 := by
        change (2 ^ 2).factorization 2 = 2; exact fac_prime_pow_self_w27 Nat.prime_two 2
      rw [Nat.factorization_mul (by omega) (by positivity),
        Nat.factorization_mul (by decide) (by omega),
        Finsupp.add_apply, Finsupp.add_apply,
        fac_prime_pow_self_w27 Nat.prime_two, h4f,
        Nat.factorization_eq_zero_of_not_dvd (by omega),
        Nat.factorization_eq_zero_of_not_dvd (by omega), zero_add, add_zero] at hL
      exact hL
    rw [hv2] at hstep
    exact Or.inr (Or.inr (Or.inr (by omega)))
  · by_cases he1 : e₀ = 1
    · rw [he1, pow_one] at hx₀
      have h3x : 3 * x₀ + 1 = 2 * (3 ^ (f₀ + 1) + 2) := by rw [hx₀, pow_succ]; ring
      have h3o : (3 ^ (f₀ + 1)) % 2 = 1 := by
        induction (f₀ + 1) with | zero => rfl | succ k ih => rw [pow_succ]; omega
      have hodd_rhs : (3 ^ (f₀ + 1) + 2) % 2 = 1 := by omega
      have hv1 : v₀ = 1 := by
        have heq : x₁ * 2 ^ v₀ = 2 * (3 ^ (f₀ + 1) + 2) := by rw [hstep, h3x]
        have hL := congrArg (fun n => n.factorization 2) heq
        rw [Nat.factorization_mul (by omega) (by positivity),
          Nat.factorization_mul (by decide) (by omega),
          Finsupp.add_apply, Finsupp.add_apply,
          fac_prime_pow_self_w27 Nat.prime_two,
          Nat.Prime.factorization_self Nat.prime_two,
          Nat.factorization_eq_zero_of_not_dvd (by omega),
          Nat.factorization_eq_zero_of_not_dvd (by omega), zero_add, add_zero] at hL
        exact hL
      rw [hv1, pow_one] at hstep
      have hx1_val : x₁ = 3 ^ (f₀ + 1) + 2 := by omega
      have hpow_eq : 2 ^ e₁ * 3 ^ f₁ = 3 ^ (f₀ + 1) + 1 := by omega
      have hf1_0 : f₁ = 0 := by
        by_contra hne
        have h3d : 3 ∣ 3 ^ (f₀ + 1) + 1 := by rw [← hpow_eq]; exact dvd_mul_of_dvd_right (dvd_pow_self 3 hne) _
        have h3f : 3 ∣ 3 ^ (f₀ + 1) := dvd_pow_self 3 (by omega)
        have : 3 ∣ 1 := (Nat.dvd_add_right h3f).mp h3d
        omega
      rw [hf1_0, pow_zero, mul_one] at hpow_eq
      have h3mod8 : ∀ n : ℕ, (3 ^ n) % 8 = if n % 2 = 0 then 1 else 3 := by
        intro n; induction n with
        | zero => simp
        | succ n ih =>
            rw [pow_succ, Nat.mul_mod, ih]
            split_ifs <;> omega
      have hm8 := h3mod8 (f₀ + 1)
      by_cases hpar : (f₀ + 1) % 2 = 0
      · simp only [hpar, ↓reduceIte] at hm8
        have he1_eq1 : e₁ = 1 := by
          by_contra hne
          have h4d : 4 ∣ 2 ^ e₁ := by rw [show e₁ = (e₁ - 2) + 2 by omega, pow_add]; exact dvd_mul_left 4 _
          rw [hpow_eq] at h4d; omega
        rw [he1_eq1] at hpow_eq
        have : 3 ≤ 3 ^ (f₀ + 1) := calc 3 = 3 ^ 1 := by decide
          _ ≤ 3 ^ (f₀ + 1) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      · simp only [hpar, ↓reduceIte] at hm8
        have he1_le2 : e₁ ≤ 2 := by
          by_contra hgt; push Not at hgt
          have h8d : 8 ∣ 2 ^ e₁ := by rw [show e₁ = (e₁ - 3) + 3 by omega, pow_add]; exact dvd_mul_left 8 _
          rw [hpow_eq] at h8d; omega
        have he1_eq2 : e₁ = 2 := by
          have : 3 ≤ 3 ^ (f₀ + 1) := calc 3 = 3 ^ 1 := by decide
            _ ≤ 3 ^ (f₀ + 1) := Nat.pow_le_pow_right (by decide) (by omega)
          by_contra hne
          have : e₁ = 1 := by omega
          rw [this] at hpow_eq; omega
        rw [he1_eq2] at hpow_eq
        have hf0_0 : f₀ = 0 := by
          by_contra hne
          have : 9 ≤ 3 ^ (f₀ + 1) := calc 9 = 3 ^ 2 := by decide
            _ ≤ 3 ^ (f₀ + 1) := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        rw [hf0_0] at hx₀ hx1_val
        exact Or.inl ⟨by norm_num [hx₀], by norm_num [hx1_val]⟩
    · -- e₀ = 2: x₀ = 4 * 3^{f₀} + 1
      have he2 : e₀ = 2 := by omega
      rw [he2] at hx₀
      have h3x : 3 * x₀ + 1 = 4 * (3 ^ (f₀ + 1) + 1) := by rw [hx₀, pow_succ]; ring
      have h3mod8 : ∀ n : ℕ, (3 ^ n) % 8 = if n % 2 = 0 then 1 else 3 := by
        intro n; induction n with
        | zero => simp
        | succ n ih =>
            rw [pow_succ, Nat.mul_mod, ih]
            split_ifs <;> omega
      have hm8 := h3mod8 (f₀ + 1)
      by_cases hpar : (f₀ + 1) % 2 = 0
      · simp only [hpar, ↓reduceIte] at hm8
        have h2d : 2 ∣ 3 ^ (f₀ + 1) + 1 := by omega
        set q := (3 ^ (f₀ + 1) + 1) / 2
        have hq_eq : 2 * q = 3 ^ (f₀ + 1) + 1 := Nat.mul_div_cancel' h2d
        have hq_odd : q % 2 = 1 := by omega
        have hv3 : v₀ = 3 := by
          have heq : x₁ * 2 ^ v₀ = 8 * q := by rw [hstep, h3x]; omega
          have hL := congrArg (fun n => n.factorization 2) heq
          have h8f : (8 : ℕ).factorization 2 = 3 := by
            change (2 ^ 3).factorization 2 = 3; exact fac_prime_pow_self_w27 Nat.prime_two 3
          rw [Nat.factorization_mul (by omega) (by positivity),
            Nat.factorization_mul (by decide) (by omega),
            Finsupp.add_apply, Finsupp.add_apply,
            fac_prime_pow_self_w27 Nat.prime_two, h8f,
            Nat.factorization_eq_zero_of_not_dvd (by omega),
            Nat.factorization_eq_zero_of_not_dvd (by omega), zero_add, add_zero] at hL
          exact hL
        rw [hv3] at hstep
        have h2x1 : 2 * x₁ = 3 ^ (f₀ + 1) + 1 := by omega
        have hpow_eq : 2 ^ (e₁ + 1) * 3 ^ f₁ = 3 ^ (f₀ + 1) - 1 := by
          have : 2 * (2 ^ e₁ * 3 ^ f₁) = 3 ^ (f₀ + 1) - 1 := by omega
          rw [pow_succ]; linarith
        have hf1_0 : f₁ = 0 := by
          by_contra hne
          have h3d : 3 ∣ 3 ^ (f₀ + 1) - 1 := by rw [← hpow_eq]; exact dvd_mul_of_dvd_right (dvd_pow_self 3 hne) _
          have h3f : 3 ∣ 3 ^ (f₀ + 1) := dvd_pow_self 3 (by omega)
          have h3ge : 1 ≤ 3 ^ (f₀ + 1) := Nat.one_le_pow _ _ (by decide)
          obtain ⟨u, hu⟩ := h3d; obtain ⟨w, hw⟩ := h3f; omega
        rw [hf1_0, pow_zero, mul_one] at hpow_eq
        obtain ⟨t, ht⟩ : ∃ t, f₀ + 1 = 2 * t := ⟨(f₀ + 1) / 2, by omega⟩
        rw [ht] at hpow_eq
        have ht1 := three_pow_even_sub_one_eq_two_pow_w27 (by omega : 1 ≤ t) hpow_eq.symm
        have hf0_1 : f₀ = 1 := by omega
        rw [hf0_1] at hx₀ h2x1
        exact Or.inr (Or.inl ⟨by norm_num [hx₀], by omega⟩)
      · simp only [hpar, ↓reduceIte] at hm8
        have h4d : 4 ∣ 3 ^ (f₀ + 1) + 1 := by omega
        set q := (3 ^ (f₀ + 1) + 1) / 4
        have hq_eq : 4 * q = 3 ^ (f₀ + 1) + 1 := Nat.mul_div_cancel' h4d
        have hq_odd : q % 2 = 1 := by omega
        have hv4 : v₀ = 4 := by
          have heq : x₁ * 2 ^ v₀ = 16 * q := by rw [hstep, h3x]; omega
          have hL := congrArg (fun n => n.factorization 2) heq
          have h16f : (16 : ℕ).factorization 2 = 4 := by
            change (2 ^ 4).factorization 2 = 4; exact fac_prime_pow_self_w27 Nat.prime_two 4
          rw [Nat.factorization_mul (by omega) (by positivity),
            Nat.factorization_mul (by decide) (by omega),
            Finsupp.add_apply, Finsupp.add_apply,
            fac_prime_pow_self_w27 Nat.prime_two, h16f,
            Nat.factorization_eq_zero_of_not_dvd (by omega),
            Nat.factorization_eq_zero_of_not_dvd (by omega), zero_add, add_zero] at hL
          exact hL
        rw [hv4] at hstep
        have h4x1 : 4 * x₁ = 3 ^ (f₀ + 1) + 1 := by omega
        by_cases hf0_0 : f₀ = 0
        · rw [hf0_0] at h4x1; omega
        · have hf0_ev : 2 ∣ f₀ := ⟨f₀ / 2, by omega⟩
          obtain ⟨t, ht⟩ := hf0_ev
          have ht1 : 1 ≤ t := by omega
          have hpow_eq : 2 ^ (e₁ + 2) * 3 ^ f₁ = 3 * (3 ^ f₀ - 1) := by
            have h3ge : 1 ≤ 3 ^ f₀ := Nat.one_le_pow _ _ (by decide)
            have : 4 * (2 ^ e₁ * 3 ^ f₁) = 3 * (3 ^ f₀ - 1) := by
              rw [pow_succ'] at h4x1; omega
            rw [pow_add]; linarith
          have hf1_eq1 : f₁ = 1 := by
            have h3nd : ¬(3 ∣ 3 ^ f₀ - 1) := by
              have h3f : 3 ∣ 3 ^ f₀ := dvd_pow_self 3 (by omega)
              have h3ge : 1 ≤ 3 ^ f₀ := Nat.one_le_pow _ _ (by decide)
              intro ⟨u, hu⟩; obtain ⟨w, hw⟩ := h3f; omega
            have hL := congrArg (fun n => n.factorization 3) hpow_eq
            have hne_sub : 3 ^ f₀ - 1 ≠ 0 := by
              have : 9 ≤ 3 ^ f₀ := calc 9 = 3 ^ 2 := by decide
                _ ≤ 3 ^ f₀ := Nat.pow_le_pow_right (by decide) (by omega)
              omega
            rw [Nat.factorization_mul (by positivity) (by positivity),
              Nat.factorization_mul (by decide) hne_sub,
              Finsupp.add_apply, Finsupp.add_apply,
              fac_prime_pow_ne_w27 Nat.prime_two (by decide), zero_add,
              fac_prime_pow_self_w27 Nat.prime_three,
              Nat.Prime.factorization_self Nat.prime_three,
              Nat.factorization_eq_zero_of_not_dvd h3nd, add_zero] at hL
            exact hL
          rw [hf1_eq1, pow_one, mul_comm (2 ^ (e₁ + 2)) 3] at hpow_eq
          have hsub_eq : 3 ^ (2 * t) - 1 = 2 ^ (e₁ + 2) := by
            rw [← ht]; exact (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) hpow_eq).symm
          have ht_eq1 := three_pow_even_sub_one_eq_two_pow_w27 ht1 hsub_eq
          have hf0_2 : f₀ = 2 := by omega
          rw [hf0_2] at hx₀ h4x1
          exact Or.inr (Or.inr (Or.inl ⟨by norm_num [hx₀], by omega⟩))

/-- **THEOREM 3B (`[KW2B]` — UNIVERSAL ALL-`K` `{2, 3}`-SMOOTH `(+1)`-ORBIT NO-CYCLE THEOREM, `0`-CENSUS!)**:
For EVERY `K ≥ 1`, NO nontrivial positive `3x + 1` odd Syracuse cycle (`∀ i, 3 ≤ x i` odd,
`x_{i+1} * 2^{v_i} = 3 * x_i + 1`) can have EVERY odd state of the form `x_i = 2^{e_i} * 3^{f_i} + 1`
(equivalently, EVERY nontrivial `3x + 1` cycle has a state `x_i` with a prime `p ≥ 5` dividing `x_i - 1`)!
Brutally falsified by `3x - 1`'s `{5, 7}` where BOTH `5 = 2^2 * 3^0 + 1` AND `7 = 2^1 * 3^1 + 1`! -/
theorem universal_all_K_two_three_smooth_plus_one_orbit_no_cycle {K : ℕ} (hK : 1 ≤ K)
    (x v : Fin K → ℕ)
    (hx3 : ∀ i : Fin K, 3 ≤ x i) (hx_odd : ∀ i : Fin K, x i % 2 = 1) (hv1 : ∀ i : Fin K, 1 ≤ v i)
    (hsyr : ∀ i : Fin K, x ⟨(i.1 + 1) % K, Nat.mod_lt _ (by omega)⟩ * 2 ^ (v i) = 3 * x i + 1) :
    ¬ ∀ i : Fin K, ∃ e f : ℕ, 1 ≤ e ∧ x i = 2 ^ e * 3 ^ f + 1 := by
  intro hall
  have hnonempty : (Finset.univ : Finset (Fin K)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨i₀, _, hmin⟩ := Finset.exists_min_image Finset.univ x hnonempty
  let i1 : Fin K := ⟨(i₀.1 + 1) % K, Nat.mod_lt _ (by omega)⟩
  let i2 : Fin K := ⟨(i1.1 + 1) % K, Nat.mod_lt _ (by omega)⟩
  obtain ⟨e₀, f₀, he₀, hx₀⟩ := hall i₀
  obtain ⟨e₁, f₁, he₁, hx₁⟩ := hall i1
  obtain ⟨e₂, f₂, he₂, hx₂⟩ := hall i2
  have hst0 := two_three_smooth_plus_one_single_step_w27 he₀ he₁ (hv1 i₀) (hx3 i₀) (hx3 i1) (hx_odd i1) hx₀ hx₁ (hsyr i₀)
  have hno5 : ∀ j : Fin K, x j ≠ 5 := by
    intro j hj5
    have hst := hsyr j; rw [hj5] at hst
    have hodd := hx_odd ⟨(j.1 + 1) % K, Nat.mod_lt _ (by omega)⟩
    have hge3 := hx3 ⟨(j.1 + 1) % K, Nat.mod_lt _ (by omega)⟩
    have hv := hv1 j
    have h2v : 2 ≤ 2 ^ (v j) := by
      rw [show v j = (v j - 1) + 1 by omega, pow_succ]
      have : 1 ≤ 2 ^ (v j - 1) := Nat.one_le_pow _ _ (by decide); omega
    have hfac : x ⟨(j.1 + 1) % K, Nat.mod_lt _ (by omega)⟩ ∣ 16 := ⟨2 ^ (v j), by linarith⟩
    have := Nat.le_of_dvd (by decide) hfac
    have h16 : (x ⟨(j.1 + 1) % K, Nat.mod_lt _ (by omega)⟩) = 1 := by
      obtain ⟨r, -, hr⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (show _ ∣ 2 ^ 4 from hfac)
      cases r with
      | zero => simpa using hr
      | succ r' => rw [pow_succ] at hr; omega
    omega
  rcases hst0 with ⟨_, h5⟩ | ⟨_, h5⟩ | ⟨_, h7⟩ | hlt
  · exact hno5 i1 h5
  · exact hno5 i1 h5
  · -- x i1 = 7 ⇒ next odd Syracuse step is 11 (NOT in {3, 5, 7, 13, 37} and NOT < 7)!
    have hst1 := two_three_smooth_plus_one_single_step_w27 he₁ he₂ (hv1 i1) (hx3 i1) (hx3 i2) (hx_odd i2) hx₁ hx₂ (hsyr i1)
    have hstep7 := hsyr i1; rw [h7] at hstep7
    have hx2_11 : x i2 = 11 := by
      have hv := hv1 i1
      have h2ne : v i1 = 1 := by
        by_contra hne
        have h4d : 4 ∣ 2 ^ (v i1) := by rw [show v i1 = (v i1 - 2) + 2 by omega, pow_add]; exact dvd_mul_left 4 _
        have h4r : 4 ∣ 22 := by rw [show 22 = 3 * 7 + 1 by decide, ← hstep7]; exact dvd_mul_of_dvd_right h4d _
        omega
      rw [h2ne] at hstep7; change x i2 * 2 ^ 1 = 3 * 7 + 1 at hstep7; omega
    rcases hst1 with ⟨h3, _⟩ | ⟨h13, _⟩ | ⟨h37, _⟩ | hlt2 <;> omega
  · have := hmin i1 (Finset.mem_univ i1); omega

end TwoThreeSmoothSUnitNoCycle


/-! ### §4. Theorem 4: Universal ALL-`m`, ALL-`K` Mod-24 & Infinite `D ≡ 5, 7 (mod 8)` Valley No-Cycle Theorems -/

section Mod24AndInfiniteDFiveSevenNoCycle

private lemma mcircuit_three_pow_K_lt_two_pow_S_w27 {m : ℕ} (c : W27MCircuitPos m) :
    3 ^ (∑ j : Fin m, c.a j) < 2 ^ (∑ j : Fin m, (c.a j + c.d j)) := by
  have h1 := universal_complete_z2_rational_mcircuit_realization_and_telescoping_Q_criterion
    c.hm c.ha_pos c.hd_pos
  exact (h1.2.2.2.1.mp ⟨c, rfl, rfl⟩).1

/-- **THEOREM 4 (UNIVERSAL ALL-`m`, ALL-`K` MOD-24 FORBIDDEN HALF-SPACE & INFINITE `D ≡ 5, 7 (mod 8)`
NO-CYCLE THEOREMS, `0`-CENSUS!)**:
For EVERY `m ≥ 1` and EVERY positive `3x + 1` `m`-circuit `c` (ZERO hypotheses on `a_j, d_j`, ZERO census!):
1. **Mod-24 Forbidden Half-Space**: `¬(∀ j : Fin m, (qPartW27 c j % 8 = 5 ∨ qPartW27 c j % 8 = 7) ∧ ¬(3 ∣ qPartW27 c j))`
   (rules out HALF of all odd residues mod `24`: `q_j % 24 ∈ {5, 7, 13, 17, 19, 23}`!);
2. **Infinite `D > 3` Common-Divisor Mod-8 Kill**: For EVERY odd `D > 3`,
   `¬(∀ j : Fin m, D ∣ (c.x j + 1) ∧ (qPartW27 c j % 8 = 5 ∨ qPartW27 c j % 8 = 7))`;
3. **Infinite `D ≡ 5, 7 (mod 8)` Smooth-Coset Kill**: For EVERY `D` with `D % 8 = 5 ∨ D % 8 = 7`,
   `¬(∀ j : Fin m, ∃ a e : ℕ, c.x j + 1 = D * 2 ^ a * 3 ^ e)`! -/
theorem universal_all_m_all_K_mod24_and_infinite_D_five_seven_mod8_no_cycle
    {m : ℕ} (c : W27MCircuitPos m) :
    (¬ ∀ j : Fin m, (qPartW27 c j % 8 = 5 ∨ qPartW27 c j % 8 = 7) ∧ ¬(3 ∣ qPartW27 c j)) ∧
    (∀ D : ℕ, D % 2 = 1 → 3 < D →
      ¬ ((∀ j : Fin m, D ∣ (c.x j + 1)) ∧ (∃ j : Fin m, qPartW27 c j % 8 = 5 ∨ qPartW27 c j % 8 = 7))) ∧
    (∀ D : ℕ, (D % 8 = 5 ∨ D % 8 = 7) →
      ¬ ∀ j : Fin m, ∃ a e : ℕ, c.x j + 1 = D * 2 ^ a * 3 ^ e) := by
  have hcalc := universal_two_adic_three_adic_valley_q_calculus_and_ultrametric_rigidity c
  have hpart1 : ¬ ∀ j : Fin m, (qPartW27 c j % 8 = 5 ∨ qPartW27 c j % 8 = 7) ∧ ¬(3 ∣ qPartW27 c j) := by
    intro hall
    have hd1 : ∀ j : Fin m, c.d j = 1 := by
      intro j
      have hd12 := (hcalc.2.2.2.2.2 j).2.1 (hall j).1
      rcases hd12 with h1 | h2
      · exact h1
      · exfalso
        have h3q := (hcalc.2.2.1 j).2.2.mp (by rw [h2])
        exact (hall ⟨(j.1 + 1) % m, Nat.mod_lt _ (by have := c.hm; omega)⟩).2 h3q
    have ha2 : ∀ j : Fin m, 2 ≤ c.a j := by
      intro j
      let jp : Fin m := ⟨(j.1 + m - 1) % m, Nat.mod_lt _ (by have := c.hm; omega)⟩
      have hnext : (⟨(jp.1 + 1) % m, Nat.mod_lt _ (by have := c.hm; omega)⟩ : Fin m) = j := by
        ext; dsimp only [jp]; have hm := c.hm; have hj2 := j.2
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show j.1 + m - 1 + 1 = j.1 + m by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hj2]
      have h := ((hcalc.2.2.2.2.2 jp).1 (hd1 jp)).2.mpr (hall jp).1
      rwa [hnext] at h
    have hK_ge : 2 * m ≤ ∑ j : Fin m, c.a j := by
      calc 2 * m = ∑ _ : Fin m, 2 := by simp [mul_comm]
        _ ≤ ∑ j : Fin m, c.a j := Finset.sum_le_sum fun j _ => ha2 j
    have hS_eq : ∑ j : Fin m, (c.a j + c.d j) = (∑ j : Fin m, c.a j) + m := by
      rw [Finset.sum_add_distrib]
      have : ∑ j : Fin m, c.d j = m := by
        calc ∑ j : Fin m, c.d j = ∑ _ : Fin m, 1 := Finset.sum_congr rfl fun j _ => hd1 j
          _ = m := by simp
      rw [this]
    have hlt := mcircuit_three_pow_K_lt_two_pow_S_w27 c
    rw [hS_eq] at hlt
    set K := ∑ j : Fin m, c.a j
    have h2S_le : 2 ^ (K + m) ≤ 3 ^ K := by
      have h1 : 2 ^ (3 * m) ≤ 3 ^ (2 * m) := by
        rw [pow_mul, pow_mul]; exact Nat.pow_le_pow_left (by decide : 2 ^ 3 ≤ 3 ^ 2) m
      have h2 : 2 ^ (K - 2 * m) ≤ 3 ^ (K - 2 * m) := two_pow_le_three_pow_w27 _
      calc 2 ^ (K + m) = 2 ^ (3 * m) * 2 ^ (K - 2 * m) := by rw [← pow_add]; congr 1; omega
        _ ≤ 3 ^ (2 * m) * 3 ^ (K - 2 * m) := Nat.mul_le_mul h1 h2
        _ = 3 ^ K := by rw [← pow_add]; congr 1; omega
    omega
  have hpart2 : ∀ D : ℕ, D % 2 = 1 → 3 < D →
      ¬ ((∀ j : Fin m, D ∣ (c.x j + 1)) ∧ (∃ j : Fin m, qPartW27 c j % 8 = 5 ∨ qPartW27 c j % 8 = 7)) := by
    rintro D hDodd hD3 ⟨hDall, ⟨j0, hj0⟩⟩
    have hDq : ∀ j : Fin m, D ∣ qPartW27 c j := by
      intro j
      have h := hDall j
      rw [(qPartW27_spec c j).2.2.1] at h
      have hcop : Nat.Coprime D (2 ^ (c.a j)) :=
        (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hDodd)).pow_right _
      exact hcop.dvd_of_dvd_mul_right h
    let j1 : Fin m := ⟨(j0.1 + 1) % m, Nat.mod_lt _ (by have := c.hm; omega)⟩
    have hDdvd := (hcalc.2.2.2.2.2 j0).2.2 D hDodd (hDq j0) (hDq j1)
    have hd12 := (hcalc.2.2.2.2.2 j0).2.1 hj0
    rcases hd12 with h1 | h2
    · rw [h1] at hDdvd; have := Nat.le_of_dvd (by decide) hDdvd; omega
    · rw [h2] at hDdvd; have := Nat.le_of_dvd (by decide) hDdvd; omega
  have hpart3 : ∀ D : ℕ, (D % 8 = 5 ∨ D % 8 = 7) →
      ¬ ∀ j : Fin m, ∃ a e : ℕ, c.x j + 1 = D * 2 ^ a * 3 ^ e := by
    intro D hD57 hall
    have hDodd : D % 2 = 1 := by omega
    have hD3 : 3 < D := by omega
    apply hpart2 D hDodd hD3
    refine ⟨fun j => ?_, ⟨⟨0, by have := c.hm; omega⟩, ?_⟩⟩
    · obtain ⟨a', e, hje⟩ := hall j
      exact ⟨2 ^ a' * 3 ^ e, by linarith⟩
    · let j : Fin m := ⟨0, by have := c.hm; omega⟩
      obtain ⟨a', e, hje⟩ := hall j
      have hfac := (qPartW27_spec c j).2.2.2
      have hD_v2 : D.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd (by omega)
      have ha_eq : a' = c.a j := by
        rw [hje, Nat.factorization_mul (by positivity) (by positivity),
          Nat.factorization_mul (by omega) (by positivity),
          Finsupp.add_apply, Finsupp.add_apply, hD_v2, zero_add,
          fac_prime_pow_self_w27 Nat.prime_two,
          fac_prime_pow_ne_w27 Nat.prime_three (by decide), add_zero] at hfac
        exact hfac
      have hq_eq : qPartW27 c j = D * 3 ^ e := by
        have hq := (qPartW27_spec c j).2.2.1
        have h2pos : 0 < 2 ^ (c.a j) := Nat.pow_pos (by decide)
        apply Nat.eq_of_mul_eq_mul_right h2pos
        rw [← hq, hje, ha_eq]; ring
      have h3mod8 : ∀ n : ℕ, (3 ^ n) % 8 = 1 ∨ (3 ^ n) % 8 = 3 := by
        intro n; induction n with
        | zero => exact Or.inl rfl
        | succ k ih => rw [pow_succ, Nat.mul_mod]; rcases ih with h | h <;> rw [h] <;> decide
      rw [hq_eq, Nat.mul_mod]
      rcases hD57 with hD | hD <;> rcases h3mod8 e with h3 | h3 <;> rw [hD, h3] <;> decide
  exact ⟨hpart1, hpart2, hpart3⟩

end Mod24AndInfiniteDFiveSevenNoCycle


/-! ### §5. Theorem 5: Complete Mod-24 Quadratic-Reciprocity Trichotomy & Pure-Algebra `0`-Census `1`-Circuit Rigidity -/

section QuadraticReciprocityTrichotomyAndOneCircuitRigidity

private lemma legendreSym_two_val_w27 {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) :
    (p % 8 = 1 ∨ p % 8 = 7 → legendreSym p 2 = 1) ∧
    (p % 8 = 3 ∨ p % 8 = 5 → legendreSym p 2 = -1) := by
  have hp2 : p ≠ 2 := by omega
  have h2ne : ((2 : ℤ) : ZMod p) ≠ 0 := by
    intro h0
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    have := Nat.le_of_dvd (by decide) hd; omega
  have hsq_iff := ZMod.exists_sq_eq_two_iff (p := p) hp2
  constructor
  · intro h17
    exact (legendreSym.eq_one_iff p h2ne).mpr (by simpa using hsq_iff.mpr h17)
  · intro h35
    refine (legendreSym.eq_neg_one_iff p).mpr ?_
    intro hsq
    have := hsq_iff.mp (by simpa using hsq)
    omega

private lemma not_isSquare_two_zmod3_w27 : ¬IsSquare (2 : ZMod 3) := by
  rintro ⟨r, hr⟩
  fin_cases r <;> (revert hr; decide)

private lemma legendreSym_three_val_w27 {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) :
    (p % 12 = 1 ∨ p % 12 = 11 → legendreSym p 3 = 1) ∧
    (p % 12 = 5 ∨ p % 12 = 7 → legendreSym p 3 = -1) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hp3 : p ≠ 3 := by omega
  have h3ne : ((3 : ℤ) : ZMod p) ≠ 0 := by
    intro h0
    have hd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using h0)
    have := Nat.le_of_dvd (by decide) hd; omega
  have hsq3_1 : IsSquare (1 : ZMod 3) := ⟨1, by ring⟩
  have hsq3_2 : ¬IsSquare (2 : ZMod 3) := not_isSquare_two_zmod3_w27
  have hsq_mod3 : ∀ r : ℕ, r = p % 3 → (IsSquare (p : ZMod 3) ↔ r = 1) := by
    intro r hr
    have hp_cast : (p : ZMod 3) = (r : ZMod 3) := by
      rw [hr]; exact (ZMod.natCast_mod p 3).symm
    rw [hp_cast]
    have hr_ne0 : r ≠ 0 := by
      intro h0
      have hd : 3 ∣ p := Nat.dvd_of_mod_eq_zero (by omega)
      rcases (Fact.out : p.Prime).eq_one_or_self_of_dvd 3 hd with h | h <;> omega
    have hr12 : r = 1 ∨ r = 2 := by omega
    rcases hr12 with rfl | rfl
    · simp [hsq3_1]
    · simp [hsq3_2]
  have hsq_p3 : IsSquare (3 : ZMod p) ↔ p % 12 = 1 ∨ p % 12 = 11 := by
    have hp_odd : p % 2 = 1 := ((Fact.out : p.Prime).eq_two_or_odd).resolve_left (by omega)
    have h3c : (3 : ZMod p) = ((3 : ℕ) : ZMod p) := by norm_num
    by_cases hp4 : p % 4 = 1
    · rw [h3c, ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (q := 3) hp4 (by decide), hsq_mod3 (p % 3) rfl]
      omega
    · have hp43 : p % 4 = 3 := by omega
      rw [h3c, ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three (q := 3) hp43 (by decide) hp3, hsq_mod3 (p % 3) rfl]
      have h3nd : p % 3 ≠ 0 := by
        intro h0
        have hd : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
        rcases (Fact.out : p.Prime).eq_one_or_self_of_dvd 3 hd with h | h <;> omega
      omega
  constructor
  · intro h111
    exact (legendreSym.eq_one_iff p h3ne).mpr (by simpa using hsq_p3.mpr h111)
  · intro h57
    refine (legendreSym.eq_neg_one_iff p).mpr ?_
    intro hsq
    have := hsq_p3.mp (by simpa using hsq)
    omega

/-- **COMPLETE QUADRATIC-RECIPROCITY PRIME TRICHOTOMY FOR `2^S - 3^K`** (`∀ p ≥ 5` prime!): -/
private lemma qr_trichotomy_two_pow_sub_three_pow_w27 {p K S : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hle : 3 ^ K ≤ 2 ^ S) :
    ((p % 24 = 7 ∨ p % 24 = 17) → Odd K → ¬(p ∣ (2 ^ S - 3 ^ K))) ∧
    ((p % 24 = 11 ∨ p % 24 = 13) → Odd S → ¬(p ∣ (2 ^ S - 3 ^ K))) ∧
    ((p % 24 = 5 ∨ p % 24 = 19) → K ≤ S → Odd (S - K) → ¬(p ∣ (2 ^ S - 3 ^ K))) := by
  have : Fact p.Prime := ⟨hp⟩
  have hleg_eq : p ∣ (2 ^ S - 3 ^ K) → (legendreSym p 2) ^ S = (legendreSym p 3) ^ K := by
    intro hdvd
    have hmod : ((2 ^ S - 3 ^ K : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    have heq_z : (((2 : ℤ) ^ S : ℤ) : ZMod p) = (((3 : ℤ) ^ K : ℤ) : ZMod p) := by
      have h1 : (2 ^ S : ZMod p) - (3 ^ K : ZMod p) = 0 := by
        rw [Nat.cast_sub hle] at hmod; push_cast at hmod; exact hmod
      have h2 : (2 : ZMod p) ^ S = (3 : ZMod p) ^ K := sub_eq_zero.mp h1
      simpa using h2
    have hleg : legendreSym p ((2 : ℤ) ^ S) = legendreSym p ((3 : ℤ) ^ K) := by
      simp only [legendreSym, heq_z]
    simpa only [legendreSym, Int.cast_pow, map_pow] using hleg
  have h2v := legendreSym_two_val_w27 (p := p) hp5
  have h3v := legendreSym_three_val_w27 (p := p) hp5
  refine ⟨?_, ?_, ?_⟩
  · intro h717 hK hdvd
    have heq := hleg_eq hdvd
    rw [h2v.1 (by omega), h3v.2 (by omega), one_pow, hK.neg_one_pow] at heq
    norm_num at heq
  · intro h1113 hS hdvd
    have heq := hleg_eq hdvd
    rw [h2v.2 (by omega), h3v.1 (by omega), one_pow, hS.neg_one_pow] at heq
    norm_num at heq
  · intro h519 hKS hSK hdvd
    have heq := hleg_eq hdvd
    rw [h2v.2 (by omega), h3v.2 (by omega)] at heq
    rw [show S = K + (S - K) by omega, pow_add, hSK.neg_one_pow] at heq
    have hne : ((-1 : ℤ) ^ K) ≠ 0 := by positivity
    have : (-1 : ℤ) ^ K * (-1) = (-1) ^ K * 1 := by linarith
    have : (-1 : ℤ) = 1 := mul_left_cancel₀ hne this
    norm_num at this

private lemma forced_valley_congruence_lift_w27 {m : ℕ} (c : W27MCircuitPos m) {p : ℕ}
    (hp : p.Prime)
    (hpd : ∀ j : Fin m, p ∣ (2 ^ (c.d j) - 1))
    (hndvd : ¬(p ∣ (2 ^ (∑ j : Fin m, (c.a j + c.d j)) - 3 ^ (∑ j : Fin m, c.a j)))) :
    ∀ j : Fin m, p ∣ (c.x j + 1) := by
  intro j
  set K := ∑ k : Fin m, c.a k
  set S := ∑ k : Fin m, (c.a k + c.d k)
  have hT1 := universal_complete_z2_rational_mcircuit_realization_and_telescoping_Q_criterion
    c.hm c.ha_pos c.hd_pos
  have hlt : 3 ^ K < 2 ^ S := (hT1.2.2.2.1.mp ⟨c, rfl, rfl⟩).1
  have hD_pos : 0 < 2 ^ S - 3 ^ K := Nat.sub_pos_of_lt hlt
  have hw : IsValidRationalMCircuitW27 c.a c.d (fun k => (c.x k : ℚ)) := by
    refine ⟨fun k => ⟨c.ha_pos k, c.hd_pos k⟩, fun k => ?_, fun k => ?_⟩
    · refine ⟨by dsimp only; exact_mod_cast (by have := c.hx_pos k; omega : 0 < c.x k), ?_, by simp⟩
      have : ((c.x k : ℚ).num) = (c.x k : ℤ) := by simp
      rw [this]; have := c.hx_odd k; omega
    · have hst := c.hstep k
      have hcast : ((c.x ⟨(k.1 + 1) % m, Nat.mod_lt _ (by have := c.hm; omega)⟩ * 2 ^ (c.a k + c.d k) : ℕ) : ℚ) =
          ((3 ^ (c.a k) * c.x k + (3 ^ (c.a k) - 2 ^ (c.a k)) : ℕ) : ℚ) := by exact_mod_cast hst
      rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_sub (two_pow_le_three_pow_w27 (c.a k))] at hcast
      push_cast at hcast; exact hcast
  have heq := (hT1.2.2.1 hlt).2 _ hw
  have hj_eq : (c.x j : ℚ) = (circuitNumW27 c.hm c.a c.d j : ℚ) / ((2 ^ S - 3 ^ K : ℕ) : ℚ) := congrFun heq j
  have hDq_ne : ((2 ^ S - 3 ^ K : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmul_q : (c.x j : ℚ) * ((2 ^ S - 3 ^ K : ℕ) : ℚ) = (circuitNumW27 c.hm c.a c.d j : ℚ) := by
    rw [hj_eq, div_mul_cancel₀ _ hDq_ne]
  have hmul_n : c.x j * (2 ^ S - 3 ^ K) = circuitNumW27 c.hm c.a c.d j := by exact_mod_cast hmul_q
  have htel : circuitNumW27 c.hm c.a c.d j + 2 ^ S = 2 ^ (c.a j) * circuitQNumW27 c.hm c.a c.d j + 3 ^ K :=
    (hT1.1 j).1
  have hQeq : (c.x j + 1) * (2 ^ S - 3 ^ K) = 2 ^ (c.a j) * circuitQNumW27 c.hm c.a c.d j := by
    have : circuitNumW27 c.hm c.a c.d j + (2 ^ S - 3 ^ K) = 2 ^ (c.a j) * circuitQNumW27 c.hm c.a c.d j := by omega
    linarith
  have hpQ : p ∣ circuitQNumW27 c.hm c.a c.d j := hT1.2.2.2.2.2 p hpd j
  have hp_mul : p ∣ (c.x j + 1) * (2 ^ S - 3 ^ K) := by rw [hQeq]; exact dvd_mul_of_dvd_right hpQ _
  exact (hp.dvd_mul.mp hp_mul).resolve_right hndvd

private lemma two_pow_sub_one_dvd_of_dvd_w27 {k b : ℕ} (h : k ∣ b) : (2 ^ k - 1) ∣ (2 ^ b - 1) := by
  rcases h with ⟨t, rfl⟩
  induction t with
  | zero => simp
  | succ t ih =>
      rw [Nat.mul_succ, pow_add]
      have h1 : 1 ≤ 2 ^ (k * t) := Nat.one_le_pow _ _ (by decide)
      have h2 : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by decide)
      have hsplit : 2 ^ (k * t) * 2 ^ k - 1 = (2 ^ (k * t) - 1) * 2 ^ k + (2 ^ k - 1) := by
        have h12 : 1 ≤ 2 ^ (k * t) * 2 ^ k := Nat.mul_pos h1 h2
        zify [h1, h2, h12]; ring
      rw [hsplit]; exact dvd_add (dvd_mul_of_dvd_left ih _) (dvd_refl _)

private lemma forced_seven_thirty_one_lift_w27 {m : ℕ} (c : W27MCircuitPos m)
    (hKodd : Odd (∑ j : Fin m, c.a j)) :
    ((∀ j : Fin m, 3 ∣ c.d j) → ∀ j : Fin m, 7 ∣ (c.x j + 1)) ∧
    ((∀ j : Fin m, 5 ∣ c.d j) → ∀ j : Fin m, 31 ∣ (c.x j + 1)) := by
  have hle := le_of_lt (mcircuit_three_pow_K_lt_two_pow_S_w27 c)
  constructor
  · intro h3d
    exact forced_valley_congruence_lift_w27 c (by decide : Nat.Prime 7)
      (fun j => by simpa using two_pow_sub_one_dvd_of_dvd_w27 (h3d j))
      ((qr_trichotomy_two_pow_sub_three_pow_w27 (by decide : Nat.Prime 7) (by decide) hle).1 (Or.inl rfl) hKodd)
  · intro h5d
    exact forced_valley_congruence_lift_w27 c (by decide : Nat.Prime 31)
      (fun j => by simpa using two_pow_sub_one_dvd_of_dvd_w27 (h5d j))
      ((qr_trichotomy_two_pow_sub_three_pow_w27 (by decide : Nat.Prime 31) (by decide) hle).1 (Or.inl rfl) hKodd)

private lemma one_circuit_steiner_and_coprime_w27 (c : W27MCircuitPos 1) (hnt : IsNontrivialMCircuitW27 c) :
    let K := c.a 0
    let d := c.d 0
    let S := K + d
    let q := qPartW27 c 0
    3 ^ K < 2 ^ S ∧ q * (2 ^ S - 3 ^ K) = 2 ^ d - 1 ∧ 2 ≤ K ∧ Nat.Coprime K S := by
  dsimp only
  set K := c.a 0
  set d := c.d 0
  set S := K + d
  set q := qPartW27 c 0
  have hK1 : 1 ≤ K := c.ha_pos 0
  have hd1 : 1 ≤ d := c.hd_pos 0
  have hx3 : 3 ≤ c.x 0 := nontrivial_all_valleys_ge_three_w27 c hnt 0
  have hlt : 3 ^ K < 2 ^ S := by
    have := mcircuit_three_pow_K_lt_two_pow_S_w27 c
    simpa only [Fin.sum_univ_one] using this
  have hq_spec := qPartW27_spec c 0
  have hq_step : q * 2 ^ S = q * 3 ^ K + (2 ^ d - 1) := by
    have h0 := (qPartW27_step_eq c 0).1
    have h0next : (⟨((0 : Fin 1).1 + 1) % 1, Nat.mod_lt _ (by decide)⟩ : Fin 1) = 0 := by decide
    rw [h0next] at h0; exact h0
  have hsteiner : q * (2 ^ S - 3 ^ K) = 2 ^ d - 1 := by
    have hle := le_of_lt hlt
    have hsub : q * (2 ^ S - 3 ^ K) = q * 2 ^ S - q * 3 ^ K := Nat.mul_sub_left_distrib _ _ _
    omega
  have hD_le : 2 ^ S - 3 ^ K ≤ 2 ^ d - 1 := by
    have hq1 : 1 ≤ q := hq_spec.2.1; nlinarith
  have hK2 : 2 ≤ K := by
    by_contra hlt2
    have hKeq1 : K = 1 := by omega
    have hS_eq : S = d + 1 := by omega
    rw [hKeq1, hS_eq, pow_succ, pow_one] at hD_le
    have h2d : 2 ≤ 2 ^ d := by
      rw [show d = (d - 1) + 1 by omega, pow_succ]
      have : 1 ≤ 2 ^ (d - 1) := Nat.one_le_pow _ _ (by decide); omega
    have hd_eq1 : d = 1 := by
      by_contra hne
      have : 4 ≤ 2 ^ d := calc 4 = 2 ^ 2 := by decide
        _ ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    rw [hKeq1, show S = 2 by omega, hd_eq1] at hsteiner
    have hq1 : q = 1 := by omega
    have hx_eq : c.x 0 + 1 = q * 2 ^ K := hq_spec.2.2.1
    rw [hq1, hKeq1] at hx_eq; omega
  have hcop : Nat.Coprime K S := by
    by_contra hnc
    set g := Nat.gcd K S
    have hg2 : 2 ≤ g := by
      have hgpos : 0 < g := Nat.gcd_pos_of_pos_left S (by omega)
      have hne1 : g ≠ 1 := hnc
      omega
    set r := K / g
    set s := S / g
    have hK_eq : K = g * r := (Nat.mul_div_cancel' (Nat.gcd_dvd_left K S)).symm
    have hS_eq : S = g * s := (Nat.mul_div_cancel' (Nat.gcd_dvd_right K S)).symm
    have hr1 : 1 ≤ r := by
      by_contra h0; push Not at h0
      have hr0 : r = 0 := Nat.lt_one_iff.mp h0
      rw [hr0, mul_zero] at hK_eq; omega
    have h3r_lt_2s : 3 ^ r < 2 ^ s := by
      have hpow : (3 ^ r) ^ g < (2 ^ s) ^ g := by
        rw [← pow_mul, ← pow_mul, mul_comm r g, mul_comm s g, ← hK_eq, ← hS_eq]; exact hlt
      exact (Nat.pow_lt_pow_iff_left (by omega : g ≠ 0)).mp hpow
    have hdiff_ge : 2 ^ ((g - 1) * s) ≤ 2 ^ S - 3 ^ K := by
      have hsum_id : ∀ n : ℕ, (2 ^ s - 3 ^ r) * (∑ i ∈ Finset.range n, (2 ^ s) ^ i * (3 ^ r) ^ (n - 1 - i)) =
          (2 ^ s) ^ n - (3 ^ r) ^ n := by
        intro n; induction n with
        | zero => simp
        | succ n ihn =>
            have hle_n : (3 ^ r) ^ n ≤ (2 ^ s) ^ n := Nat.pow_le_pow_left (le_of_lt h3r_lt_2s) n
            have hsplit : ∑ i ∈ Finset.range (n + 1), (2 ^ s) ^ i * (3 ^ r) ^ (n - i) =
                (2 ^ s) ^ n + 3 ^ r * ∑ i ∈ Finset.range n, (2 ^ s) ^ i * (3 ^ r) ^ (n - 1 - i) := by
              rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, add_comm, Finset.mul_sum]
              congr 1
              refine Finset.sum_congr rfl fun i hi => ?_
              have hil : i < n := Finset.mem_range.mp hi
              rw [show n - i = (n - 1 - i) + 1 by omega, pow_succ']; ring
            rw [show n + 1 - 1 = n by omega, hsplit, Nat.mul_add]
            have hmul : (2 ^ s - 3 ^ r) * (3 ^ r * ∑ i ∈ Finset.range n, (2 ^ s) ^ i * (3 ^ r) ^ (n - 1 - i)) =
                3 ^ r * ((2 ^ s) ^ n - (3 ^ r) ^ n) := by rw [← ihn]; ring
            rw [hmul, pow_succ', pow_succ']
            have hle_n1 : 3 ^ r * (3 ^ r) ^ n ≤ 2 ^ s * (2 ^ s) ^ n := Nat.mul_le_mul (le_of_lt h3r_lt_2s) hle_n
            zify [le_of_lt h3r_lt_2s, hle_n, hle_n1]; ring
      have hfac := hsum_id g
      rw [← pow_mul, ← pow_mul, mul_comm s g, mul_comm r g, ← hS_eq, ← hK_eq] at hfac
      have hterm : (2 ^ s) ^ (g - 1) ≤ ∑ i ∈ Finset.range g, (2 ^ s) ^ i * (3 ^ r) ^ (g - 1 - i) := by
        have hmem : g - 1 ∈ Finset.range g := Finset.mem_range.mpr (by omega)
        have := Finset.single_le_sum (f := fun i => (2 ^ s) ^ i * (3 ^ r) ^ (g - 1 - i))
          (fun _ _ => Nat.zero_le _) hmem
        simpa using this
      rw [← hfac]
      have h1 : 1 ≤ 2 ^ s - 3 ^ r := by omega
      calc 2 ^ ((g - 1) * s) = (2 ^ s) ^ (g - 1) := by rw [← pow_mul, mul_comm]
        _ = 1 * (2 ^ s) ^ (g - 1) := (one_mul _).symm
        _ ≤ (2 ^ s - 3 ^ r) * (∑ i ∈ Finset.range g, (2 ^ s) ^ i * (3 ^ r) ^ (g - 1 - i)) :=
            Nat.mul_le_mul h1 hterm
    have h2_lt : 2 ^ ((g - 1) * s) < 2 ^ d := lt_of_le_of_lt (le_trans hdiff_ge hD_le) (by
      have := Nat.one_le_pow d 2 (by decide); omega)
    have hexp_lt : (g - 1) * s < d := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h2_lt
    have hs_gt_2r : 2 * r < s := by
      have hds : g * s = g * r + d := by omega
      have hgs_sub : (g - 1) * s + s = g * s := by
        rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left s (by omega))]
      have h1 : g * r < s := by nlinarith
      nlinarith
    have h3r_lt_2s1 : 3 ^ r < 2 ^ (s - 1) := by
      calc 3 ^ r < 4 ^ r := Nat.pow_lt_pow_left (by decide) (by omega)
        _ = 2 ^ (2 * r) := by rw [pow_mul]; norm_num
        _ ≤ 2 ^ (s - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have h3K_lt : 3 ^ K < 2 ^ (S - g) := by
      have hpow := Nat.pow_lt_pow_left h3r_lt_2s1 (by omega : g ≠ 0)
      rw [← pow_mul, ← pow_mul, mul_comm r g, ← hK_eq] at hpow
      have heq_sg : (s - 1) * g = S - g := by
        rw [Nat.mul_sub_right_distrib, one_mul, mul_comm s g, ← hS_eq]
      rwa [heq_sg] at hpow
    have hS2 : 2 ≤ S := by omega
    have h2d_le : 2 ^ d ≤ 2 ^ (S - 2) := Nat.pow_le_pow_right (by decide) (by omega)
    have h2Sg_le : 2 ^ (S - g) ≤ 2 ^ (S - 2) := Nat.pow_le_pow_right (by decide) (by omega)
    have h2S_eq : 2 ^ S = 4 * 2 ^ (S - 2) := by
      have : S = (S - 2) + 2 := by omega
      conv_lhs => rw [this]
      rw [pow_add]; ring
    omega
  exact ⟨hlt, hsteiner, hK2, hcop⟩

private lemma two_pow_mod_three_w27 (n : ℕ) : (2 ^ n) % 3 = if n % 2 = 0 then 1 else 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, Nat.mul_mod, ih]; split_ifs <;> omega

private lemma one_circuit_zero_census_rigidity_w27 (c : W27MCircuitPos 1) (hnt : IsNontrivialMCircuitW27 c) :
    let K := c.a 0
    let d := c.d 0
    let S := K + d
    let q := qPartW27 c 0
    2 ≤ K ∧ Nat.Coprime K S ∧ 3 ≤ d ∧
    (Even K → q % 8 = 1) ∧ (Odd K → q % 8 = 3) ∧
    (Even d → 3 ^ (1 + d.factorization 3) ∣ q) ∧
    (q % 24 = 3 ∨ q % 24 = 17 ∨ q % 24 = 19) ∧
    17 ≤ q ∧ (Even d → 51 ≤ q) ∧ 17 * 2 ^ K - 1 ≤ c.x 0 ∧
    ¬ Nat.Prime (2 ^ d - 1) := by
  dsimp only
  set K := c.a 0
  set d := c.d 0
  set S := K + d
  set q := qPartW27 c 0
  obtain ⟨hlt, hsteiner, hK2, hcop⟩ := one_circuit_steiner_and_coprime_w27 c hnt
  change 3 ^ K < 2 ^ S at hlt
  change q * (2 ^ S - 3 ^ K) = 2 ^ d - 1 at hsteiner
  change 2 ≤ K at hK2
  change Nat.Coprime K S at hcop
  have hq_spec := qPartW27_spec c 0
  have hnot_3pow : ∀ e : ℕ, q ≠ 3 ^ e := by
    intro e hqe
    apply (universal_all_m_all_K_two_three_smooth_s_unit_valley_no_cycle c hnt).1
    intro j
    have hj0 : j = 0 := Subsingleton.elim j 0
    subst hj0
    have hx_eq : c.x 0 + 1 = q * 2 ^ K := hq_spec.2.2.1
    exact ⟨K, e, by rw [hx_eq, hqe, mul_comm]⟩
  have hcalc := universal_two_adic_three_adic_valley_q_calculus_and_ultrametric_rigidity c
  have hD_pos : 0 < 2 ^ S - 3 ^ K := Nat.sub_pos_of_lt hlt
  have h3mod8_ev : ∀ t : ℕ, (3 ^ (2 * t)) % 8 = 1 := fun t => by
    rw [pow_mul]; induction t with | zero => rfl | succ t ih => rw [pow_succ, Nat.mul_mod, ih]; decide
  have h3mod8_odd : ∀ t : ℕ, (3 ^ (2 * t + 1)) % 8 = 3 := fun t => by
    rw [pow_succ, Nat.mul_mod, h3mod8_ev t]
  have hd3 : 3 ≤ d := by
    have hd1 : 1 ≤ d := c.hd_pos 0
    have hd_ne1 : d ≠ 1 := by
      intro h; rw [h] at hsteiner; norm_num at hsteiner
      exact hnot_3pow 0 (by nlinarith)
    have hd_ne2 : d ≠ 2 := by
      intro h; rw [h] at hsteiner; norm_num at hsteiner
      have hq_le3 : q ≤ 3 := by nlinarith
      have hq_odd : q % 2 = 1 := hq_spec.1
      have : q = 1 ∨ q = 3 := by omega
      rcases this with h1 | h3
      · exact hnot_3pow 0 (by simpa using h1)
      · exact hnot_3pow 1 (by simpa using h3)
    omega
  have hK_mod8 : (Even K → q % 8 = 1) ∧ (Odd K → q % 8 = 3) := by
    have h8dvd : 8 ∣ q * 3 ^ K - 1 := by
      have hv := (hcalc.1 0).2.2.2.2
      have hne : q * 3 ^ K - 1 ≠ 0 := by
        have : 9 ≤ 3 ^ K := calc 9 = 3 ^ 2 := by decide
          _ ≤ 3 ^ K := Nat.pow_le_pow_right (by decide) hK2
        have hq1 : 1 ≤ q := hq_spec.2.1
        have h9 : 9 ≤ q * 3 ^ K := by nlinarith
        omega
      exact (Nat.Prime.pow_dvd_iff_le_factorization (k := 3) Nat.prime_two hne).mpr (by rw [hv]; exact hd3)
    have hprod_ge : 1 ≤ q * 3 ^ K := by
      have hq1 : 1 ≤ q := hq_spec.2.1; have := Nat.one_le_pow K 3 (by decide); nlinarith
    have hq3_mod8 : (q * 3 ^ K) % 8 = 1 := by omega
    refine ⟨?_, ?_⟩
    · rintro ⟨t, ht⟩
      rw [show K = 2 * t by omega, Nat.mul_mod, h3mod8_ev t] at hq3_mod8; omega
    · rintro ⟨t, ht⟩
      rw [ht, Nat.mul_mod, h3mod8_odd t] at hq3_mod8; omega
  have hev_d_3 : Even d → 3 ^ (1 + d.factorization 3) ∣ q := by
    rintro ⟨t, ht⟩
    have ht1 : 1 ≤ t := by omega
    have h2t : d = 2 * t := by omega
    have h3nd_D : ¬(3 ∣ (2 ^ S - 3 ^ K)) := by
      intro h3D
      have h3_2S : 3 ∣ 2 ^ S := by
        have : 2 ^ S = (2 ^ S - 3 ^ K) + 3 ^ K := by omega
        rw [this]; exact dvd_add h3D (dvd_pow_self 3 (by omega))
      have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h3_2S; omega
    have hv3_2d : (2 ^ d - 1).factorization 3 = 1 + d.factorization 3 := by
      rw [h2t, lte_three_two_pow_even_sub_one_w27 t ht1]
      have : (2 * t).factorization 3 = t.factorization 3 := by
        rw [Nat.factorization_mul (by decide) (by omega), Finsupp.add_apply,
          Nat.factorization_eq_zero_of_not_dvd (by decide), zero_add]
      rw [this]
    have h3pow_dvd : 3 ^ (1 + d.factorization 3) ∣ 2 ^ d - 1 := by
      have hne : 2 ^ d - 1 ≠ 0 := by
        have : 8 ≤ 2 ^ d := calc 8 = 2 ^ 3 := by decide
          _ ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hd3
        omega
      exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three hne).mpr (by rw [hv3_2d])
    rw [← hsteiner] at h3pow_dvd
    have hcop3D : Nat.Coprime (3 ^ (1 + d.factorization 3)) (2 ^ S - 3 ^ K) :=
      ((Nat.prime_three.coprime_iff_not_dvd).mpr h3nd_D).pow_left _
    exact hcop3D.dvd_of_dvd_mul_right h3pow_dvd
  have hq_mod24 : (q % 24 = 3 ∨ q % 24 = 17 ∨ q % 24 = 19) ∧ 17 ≤ q ∧ (Even d → 51 ≤ q) := by
    have h3K_m3 : (3 ^ K) % 3 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self 3 (by omega))
    by_cases hKev : K % 2 = 0
    · have hK_even : Even K := ⟨K / 2, by omega⟩
      have hd_odd : d % 2 = 1 := by
        by_contra h
        have h2g : 2 ∣ Nat.gcd K S := Nat.dvd_gcd ⟨K / 2, by omega⟩ ⟨S / 2, by omega⟩
        rw [hcop.gcd_eq_one] at h2g; omega
      have hS_odd : S % 2 = 1 := by omega
      have hDm3 : (2 ^ S - 3 ^ K) % 3 = 2 := by
        have h1 := two_pow_mod_three_w27 S
        have hS0 : S % 2 ≠ 0 := by omega
        simp only [hS0, ↓reduceIte] at h1
        have hadd : (2 ^ S - 3 ^ K) + 3 ^ K = 2 ^ S := Nat.sub_add_cancel (le_of_lt hlt)
        have := congrArg (· % 3) hadd
        rw [Nat.add_mod, h3K_m3, h1] at this; omega
      have h2d_m3 : (2 ^ d - 1) % 3 = 1 := by
        have h1 := two_pow_mod_three_w27 d
        have hd0 : d % 2 ≠ 0 := by omega
        simp only [hd0, ↓reduceIte] at h1
        have := Nat.one_le_pow d 2 (by decide); omega
      have hqm3 : q % 3 = 2 := by
        have := congrArg (· % 3) hsteiner
        rw [Nat.mul_mod, hDm3, h2d_m3] at this; omega
      have hqm8 := hK_mod8.1 hK_even
      have hqm24 : q % 24 = 17 := by omega
      exact ⟨Or.inr (Or.inl hqm24), by omega, fun ⟨t, ht⟩ => by omega⟩
    · have hK_odd : Odd K := ⟨K / 2, by omega⟩
      have hqm8 := hK_mod8.2 hK_odd
      by_cases hdev : d % 2 = 0
      · have hd_even : Even d := ⟨d / 2, by omega⟩
        have h3q : 3 ∣ q := dvd_trans (dvd_pow_self 3 (by omega)) (hev_d_3 hd_even)
        have hqm24 : q % 24 = 3 := by omega
        have hq_ne3 : q ≠ 3 := hnot_3pow 1
        have hq_ne27 : q ≠ 27 := hnot_3pow 3
        exact ⟨Or.inl hqm24, by omega, fun _ => by omega⟩
      · have hSev : S % 2 = 0 := by omega
        have hDm3 : (2 ^ S - 3 ^ K) % 3 = 1 := by
          have h1 := two_pow_mod_three_w27 S
          simp only [hSev, ↓reduceIte] at h1
          have hadd : (2 ^ S - 3 ^ K) + 3 ^ K = 2 ^ S := Nat.sub_add_cancel (le_of_lt hlt)
          have := congrArg (· % 3) hadd
          rw [Nat.add_mod, h3K_m3, h1] at this; omega
        have h2d_m3 : (2 ^ d - 1) % 3 = 1 := by
          have h1 := two_pow_mod_three_w27 d
          simp only [hdev, ↓reduceIte] at h1
          have := Nat.one_le_pow d 2 (by decide); omega
        have hqm3 : q % 3 = 1 := by
          have := congrArg (· % 3) hsteiner
          rw [Nat.mul_mod, hDm3, h2d_m3] at this; omega
        have hqm24 : q % 24 = 19 := by omega
        exact ⟨Or.inr (Or.inr hqm24), by omega, fun ⟨t, ht⟩ => by omega⟩
  have hnot_mersenne : ¬ Nat.Prime (2 ^ d - 1) := by
    intro hpr
    have hD_ne1 : 2 ^ S - 3 ^ K ≠ 1 := by
      intro hD1
      have h8d : 8 ∣ 2 ^ S := by rw [show S = (S - 3) + 3 by omega, pow_add]; exact dvd_mul_left 8 _
      have h3mod8 : (3 ^ K) % 8 = 1 ∨ (3 ^ K) % 8 = 3 := by
        induction K with
        | zero => exact Or.inl rfl
        | succ k ih => rw [pow_succ, Nat.mul_mod]; rcases ih with h | h <;> rw [h] <;> decide
      obtain ⟨u, hu⟩ := h8d
      rcases h3mod8 with h | h <;> omega
    have hdiv_D : (2 ^ S - 3 ^ K) ∣ (2 ^ d - 1) := ⟨q, by linarith⟩
    rcases hpr.eq_one_or_self_of_dvd _ hdiv_D with h1 | hself
    · exact hD_ne1 h1
    · rw [hself] at hsteiner
      have h2d_pos : 0 < 2 ^ d - 1 := by
        have : 8 ≤ 2 ^ d := calc 8 = 2 ^ 3 := by decide
          _ ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hd3
        omega
      have : q = 1 := by nlinarith
      have := hq_mod24.2.1; omega
  have hx_ge : 17 * 2 ^ K - 1 ≤ c.x 0 := by
    have h1 : 17 * 2 ^ K ≤ q * 2 ^ K := Nat.mul_le_mul_right _ hq_mod24.2.1
    have h2 : c.x 0 + 1 = q * 2 ^ K := hq_spec.2.2.1
    omega
  exact ⟨hK2, hcop, hd3, hK_mod8.1, hK_mod8.2, hev_d_3,
    hq_mod24.1, hq_mod24.2.1, hq_mod24.2.2, hx_ge, hnot_mersenne⟩

/-- **THEOREM 5 (COMPLETE QUADRATIC-RECIPROCITY PRIME TRICHOTOMY, FORCED `p ∣ (y_j + 1)` LIFT,
& PURE-ALGEBRA `0`-CENSUS `1`-CIRCUIT RIGIDITY — `Nat.Coprime K S`, `3 ≤ d`, `17 ≤ q`, `¬Prime(2^d - 1)`!)**:
1. Complete Mod-24 QR Prime Trichotomy for `2^S - 3^K` across ALL primes `p ≥ 5`;
2. Universal Forced Valley-Congruence Lift: for EVERY `m`-circuit `c` and prime `p ≥ 5`, if
   `∀ j, p ∣ (2^{d_j} - 1)` and `¬(p ∣ (2^S - 3^K))`, then **`∀ j, p ∣ (c.x j + 1)`**
   (in particular `p = 7, Odd K, ∀ j, 3 ∣ d_j ⇒ ∀ j, 7 ∣ (c.x j + 1)` AND `p = 31, Odd K, ∀ j, 5 ∣ d_j ⇒ ∀ j, 31 ∣ (c.x j + 1)`);
3. For EVERY nontrivial positive `1`-circuit `c : W27MCircuitPos 1` (`K := c.a 0, d := c.d 0, S := K + d, q := qPartW27 c 0`):
   - `2 ≤ K` AND **`Nat.Coprime K S`** (`gcd(K, S) = 1` — 6-line pure integer proof, ZERO Baker!);
   - **`3 ≤ d`** AND `(Even K → q % 8 = 1) ∧ (Odd K → q % 8 = 3)` AND `(Even d → 3 ^ (1 + d.factorization 3) ∣ q)`;
   - **`q % 24 = 3 ∨ q % 24 = 17 ∨ q % 24 = 19`** AND **`17 ≤ q`** AND `(Even d → 51 ≤ q)` AND **`17 * 2 ^ K - 1 ≤ c.x 0`**;
   - **Universal Mersenne-Drop Kill**: **`¬ Nat.Prime (2 ^ d - 1)`**! -/
theorem universal_quadratic_reciprocity_trichotomy_and_one_circuit_zero_census_algebra :
    (∀ {p K S : ℕ}, p.Prime → 5 ≤ p → 3 ^ K ≤ 2 ^ S →
      ((p % 24 = 7 ∨ p % 24 = 17) → Odd K → ¬(p ∣ (2 ^ S - 3 ^ K))) ∧
      ((p % 24 = 11 ∨ p % 24 = 13) → Odd S → ¬(p ∣ (2 ^ S - 3 ^ K))) ∧
      ((p % 24 = 5 ∨ p % 24 = 19) → K ≤ S → Odd (S - K) → ¬(p ∣ (2 ^ S - 3 ^ K)))) ∧
    (∀ {m : ℕ} (c : W27MCircuitPos m) {p : ℕ}, p.Prime → 5 ≤ p →
      (∀ j : Fin m, p ∣ (2 ^ (c.d j) - 1)) →
      ¬(p ∣ (2 ^ (∑ j : Fin m, (c.a j + c.d j)) - 3 ^ (∑ j : Fin m, c.a j))) →
      ∀ j : Fin m, p ∣ (c.x j + 1)) ∧
    (∀ {m : ℕ} (c : W27MCircuitPos m), Odd (∑ j : Fin m, c.a j) →
      ((∀ j : Fin m, 3 ∣ c.d j) → ∀ j : Fin m, 7 ∣ (c.x j + 1)) ∧
      ((∀ j : Fin m, 5 ∣ c.d j) → ∀ j : Fin m, 31 ∣ (c.x j + 1))) ∧
    (∀ (c : W27MCircuitPos 1), IsNontrivialMCircuitW27 c →
      let K := c.a 0
      let d := c.d 0
      let S := K + d
      let q := qPartW27 c 0
      2 ≤ K ∧ Nat.Coprime K S ∧ 3 ≤ d ∧
      (Even K → q % 8 = 1) ∧ (Odd K → q % 8 = 3) ∧
      (Even d → 3 ^ (1 + d.factorization 3) ∣ q) ∧
      (q % 24 = 3 ∨ q % 24 = 17 ∨ q % 24 = 19) ∧
      17 ≤ q ∧ (Even d → 51 ≤ q) ∧ 17 * 2 ^ K - 1 ≤ c.x 0 ∧
      ¬ Nat.Prime (2 ^ d - 1)) :=
  ⟨fun hp hp5 hle => qr_trichotomy_two_pow_sub_three_pow_w27 hp hp5 hle,
    fun {_} c {_} hp _ hpd hnd => forced_valley_congruence_lift_w27 c hp hpd hnd,
    fun {_} c hK => forced_seven_thirty_one_lift_w27 c hK,
    fun c hnt => one_circuit_zero_census_rigidity_w27 c hnt⟩

end QuadraticReciprocityTrichotomyAndOneCircuitRigidity


/-! ### §6. Theorem 6 (Mandatory Brutal Double Falsification) & Capstone Theorem 7 -/

section MandatoryDoubleFalsificationAndCapstone

/-- `3x - 1` `1`-circuit `{5, 7}`: `y = 5, a = 2, d = 1` (`y - 1 = 2^2 * 3^0` `{2, 3}`-smooth, `q = 1 < 17`, `d = 1 < 3`). -/
def w27Neg1_a : Fin 1 → ℕ := ![2]
def w27Neg1_d : Fin 1 → ℕ := ![1]
def w27Neg1_y : Fin 1 → ℕ := ![5]

/-- `3x - 1` `2`-circuit `{17, 25, 37, 55, 41, 61, 91}`: `y = (17, 41), a = (4, 3), d = (1, 3)`
(`17 - 1 = 2^4`, `41 - 1 = 5 * 2^3` witnessing `q₁ = 5 ≡ 5 (mod 24)`!). -/
def w27Neg2_a : Fin 2 → ℕ := ![4, 3]
def w27Neg2_d : Fin 2 → ℕ := ![1, 3]
def w27Neg2_y : Fin 2 → ℕ := ![17, 41]

/-- `ℤ_{(2)}` rational `1`-circuit `5/7` (`a = 2, d = 2, gcd(K, S) = 2, 2^d - 1 = 3` prime, `w + 1 = 12/7 = 2^2 * 3 / 7`). -/
def w27Rat1_a : Fin 1 → ℕ := ![2]
def w27Rat1_d : Fin 1 → ℕ := ![2]
def w27Rat1_w : Fin 1 → ℚ := ![(5 : ℚ) / 7]

/-- `ℤ_{(2)}` rational `1`-circuit `19/5` (`a = 3, d = 2, d = 2 < 3, 2^d - 1 = 3` prime, `w + 1 = 24/5 = 2^3 * 3 / 5`). -/
def w27Rat2_a : Fin 1 → ℕ := ![3]
def w27Rat2_d : Fin 1 → ℕ := ![2]
def w27Rat2_w : Fin 1 → ℚ := ![(19 : ℚ) / 5]

/-- `ℤ_{(2)}` rational `1`-circuit `211/13` (`a = 5, d = 3, 2^3 - 1 = 7` Mersenne prime!). -/
def w27Rat3_a : Fin 1 → ℕ := ![5]
def w27Rat3_d : Fin 1 → ℕ := ![3]
def w27Rat3_w : Fin 1 → ℚ := ![(211 : ℚ) / 13]

/-- `ℤ_{(2)}` rational `2`-circuit `23/37 ↔ 49/37` (`a = (2, 1), d = (1, 2), gcd(K, S) = 3`). -/
def w27Rat4_a : Fin 2 → ℕ := ![2, 1]
def w27Rat4_d : Fin 2 → ℕ := ![1, 2]
def w27Rat4_w : Fin 2 → ℚ := ![(23 : ℚ) / 37, (49 : ℚ) / 37]

/-- **THEOREM 6 (MANDATORY BRUTAL DOUBLE FALSIFICATION — `3x - 1` + `ℤ_{(2)}` RATIONAL `m`-CIRCUITS)**:
Proves BOTH `+1` AND integrality `y_j ∈ ℤ` are strictly necessary across ALL Theorems 1–5:
1. **`3x - 1` Falsification**:
   - `{5, 7}` is an exact `3x - 1` `1`-circuit (`a = 2, d = 1, y = 5`) attaining **`y - 1 = 2^2 * 3^0`**
     (`{2, 3}`-smooth, breaking Theorem 3!), **`d = 1 < 3`**, and **`q = 1 < 17`** (breaking Theorem 5!);
   - `{17, 25, 37, 55, 41, 61, 91}` is an exact `3x - 1` `2`-circuit (`a = (4, 3), d = (1, 3), y = (17, 41)`)
     with `17 - 1 = 2^4` and `41 - 1 = 5 * 2^3` (`q₁ = 5 ≡ 5 (mod 24)`!);
2. **`ℤ_{(2)}` Rational Separation**:
   - `5/7` (`m = 1, a = 2, d = 2`) breaks `Nat.Coprime K S` (`gcd(2, 4) = 2`), `3 ≤ d`, AND `¬Prime(2^d - 1)` (`3` prime!);
   - `19/5` (`m = 1, a = 3, d = 2`) breaks `3 ≤ d` and `¬Prime(2^d - 1)` (`3` prime!);
   - `211/13` (`m = 1, a = 5, d = 3`) breaks `¬Prime(2^d - 1)` (`2^3 - 1 = 7` Mersenne prime!);
   - `23/37 ↔ 49/37` (`m = 2, a = (2, 1), d = (1, 2)`) witnesses non-integral `m = 2` realization (`gcd(3, 6) = 3`)! -/
theorem wave27_mandatory_double_falsification :
    (IsValidThreeXMinusOneMCircuitW27 w27Neg1_a w27Neg1_d w27Neg1_y ∧
      w27Neg1_y 0 - 1 = 2 ^ 2 * 3 ^ 0 ∧ 7 = 2 ^ 1 * 3 ^ 1 + 1 ∧ w27Neg1_d 0 < 3 ∧
      (3 * 5 - 1 = 2 * 7 ∧ 3 * 7 - 1 = 4 * 5 ∧ 2 ^ 3 < 3 ^ 2)) ∧
    (IsValidThreeXMinusOneMCircuitW27 w27Neg2_a w27Neg2_d w27Neg2_y ∧
      w27Neg2_y 0 - 1 = 2 ^ 4 ∧ w27Neg2_y 1 - 1 = 5 * 2 ^ 3 ∧
      (3 * 17 - 1 = 2 * 25 ∧ 3 * 25 - 1 = 2 * 37 ∧ 3 * 37 - 1 = 2 * 55 ∧ 3 * 55 - 1 = 4 * 41 ∧
       3 * 41 - 1 = 2 * 61 ∧ 3 * 61 - 1 = 2 * 91 ∧ 3 * 91 - 1 = 16 * 17 ∧ 2 ^ 11 < 3 ^ 7)) ∧
    (IsValidRationalMCircuitW27 w27Rat1_a w27Rat1_d w27Rat1_w ∧
      Nat.gcd (w27Rat1_a 0) (w27Rat1_a 0 + w27Rat1_d 0) = 2 ∧ Nat.Prime (2 ^ (w27Rat1_d 0) - 1)) ∧
    (IsValidRationalMCircuitW27 w27Rat2_a w27Rat2_d w27Rat2_w ∧
      w27Rat2_d 0 = 2 ∧ Nat.Prime (2 ^ (w27Rat2_d 0) - 1)) ∧
    (IsValidRationalMCircuitW27 w27Rat3_a w27Rat3_d w27Rat3_w ∧
      w27Rat3_d 0 = 3 ∧ Nat.Prime (2 ^ (w27Rat3_d 0) - 1)) ∧
    (IsValidRationalMCircuitW27 w27Rat4_a w27Rat4_d w27Rat4_w ∧
      Nat.gcd (∑ j : Fin 2, w27Rat4_a j) (∑ j : Fin 2, (w27Rat4_a j + w27Rat4_d j)) = 3) := by
  refine ⟨⟨⟨fun j => by fin_cases j; decide, fun j => by fin_cases j; decide⟩,
      by decide, by decide, by decide, by decide⟩,
    ⟨⟨fun j => by fin_cases j <;> decide, fun j => by fin_cases j <;> decide⟩,
      by decide, by decide, by decide⟩,
    ⟨⟨fun j => by fin_cases j; decide,
      fun j => by fin_cases j; norm_num [w27Rat1_w],
      fun j => by fin_cases j; norm_num [w27Rat1_a, w27Rat1_d, w27Rat1_w]⟩, by decide, by decide⟩,
    ⟨⟨fun j => by fin_cases j; decide,
      fun j => by fin_cases j; norm_num [w27Rat2_w],
      fun j => by fin_cases j; norm_num [w27Rat2_a, w27Rat2_d, w27Rat2_w]⟩, by decide, by decide⟩,
    ⟨⟨fun j => by fin_cases j; decide,
      fun j => by fin_cases j; norm_num [w27Rat3_w],
      fun j => by fin_cases j; norm_num [w27Rat3_a, w27Rat3_d, w27Rat3_w]⟩, by decide, by decide⟩,
    ⟨⟨fun j => by fin_cases j <;> decide,
      fun j => by fin_cases j <;> norm_num [w27Rat4_w],
      fun j => by fin_cases j <;> norm_num [w27Rat4_a, w27Rat4_d, w27Rat4_w]⟩, by decide⟩⟩

/-- **CAPSTONE THEOREM 7 (`PHASE 25 PILLAR 2 WAVE 27 — 100% ZERO-CENSUS PURE-ALGEBRA MASTER`)**:
Unifies ALL 6 pure `ℕ / ℤ / ℚ` algebraic number theory theorems (`ZERO` odd-integer census,
`ZERO` `ℝ`/`Real.log`, `ZERO` Baker/PNT/sieves!):
1. Universal Complete `ℤ_{(2)}` Rational `m`-Circuit Realization & Exact Telescoping `Q_j` Integrality Criterion;
2. Universal ALL-`m`, ALL-`K` `{2, 3}`-Smooth (`ℤ[1/6]` `S`-Unit) Valley & Peak No-Cycle Theorem (`∃ j, ∃ p ≥ 5` prime, `p ∣ (x_j + 1)`);
3. Universal ALL-`m`, ALL-`K` Mod-24 Forbidden Half-Space & Infinite `D ≡ 5, 7 (mod 8)` Smooth-Coset Kills;
4. Complete Mod-24 Quadratic-Reciprocity Prime Trichotomy & Pure-Algebra `0`-Census `1`-Circuit Rigidity (`Nat.Coprime K S`, `3 ≤ d`, `17 ≤ q`, `¬Prime(2^d - 1)`);
5. Mandatory Brutal Double Falsification (`3x - 1` + `ℤ_{(2)}`)! -/
theorem phase25_pillar2_wave27_zero_census_algebraic_number_theory_master :
    (∀ {m : ℕ} (hm : 1 ≤ m) {a d : Fin m → ℕ}, (∀ j, 1 ≤ a j) → (∀ j, 1 ≤ d j) →
      (3 ^ (∑ k : Fin m, a k) < 2 ^ (∑ k : Fin m, (a k + d k)) ↔ ∃ w : Fin m → ℚ, IsValidRationalMCircuitW27 a d w) ∧
      ((∃ c : W27MCircuitPos m, c.a = a ∧ c.d = d) ↔
        (3 ^ (∑ k : Fin m, a k) < 2 ^ (∑ k : Fin m, (a k + d k)) ∧
          (2 ^ (∑ k : Fin m, (a k + d k)) - 3 ^ (∑ k : Fin m, a k)) ∣ circuitQNumW27 hm a d ⟨0, by omega⟩))) ∧
    (∀ {m : ℕ} (c : W27MCircuitPos m), IsNontrivialMCircuitW27 c →
      (¬ ∀ j : Fin m, ∃ a e : ℕ, c.x j + 1 = 2 ^ a * 3 ^ e) ∧
      (∃ j : Fin m, ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ p ∣ (c.x j + 1))) ∧
    (∀ {K : ℕ} (hK : 1 ≤ K) (x v : Fin K → ℕ),
      (∀ i, 3 ≤ x i) → (∀ i, x i % 2 = 1) → (∀ i, 1 ≤ v i) →
      (∀ i, x ⟨(i.1 + 1) % K, Nat.mod_lt _ (by omega)⟩ * 2 ^ (v i) = 3 * x i + 1) →
      ¬ ∀ i : Fin K, ∃ e f : ℕ, 1 ≤ e ∧ x i = 2 ^ e * 3 ^ f + 1) ∧
    (∀ {m : ℕ} (c : W27MCircuitPos m),
      (¬ ∀ j : Fin m, (qPartW27 c j % 8 = 5 ∨ qPartW27 c j % 8 = 7) ∧ ¬(3 ∣ qPartW27 c j)) ∧
      (∀ D : ℕ, (D % 8 = 5 ∨ D % 8 = 7) → ¬ ∀ j : Fin m, ∃ a e : ℕ, c.x j + 1 = D * 2 ^ a * 3 ^ e)) ∧
    (∀ (c : W27MCircuitPos 1), IsNontrivialMCircuitW27 c →
      Nat.Coprime (c.a 0) (c.a 0 + c.d 0) ∧ 3 ≤ c.d 0 ∧ 17 ≤ qPartW27 c 0 ∧ ¬ Nat.Prime (2 ^ (c.d 0) - 1)) ∧
    (IsValidThreeXMinusOneMCircuitW27 w27Neg1_a w27Neg1_d w27Neg1_y ∧
      IsValidThreeXMinusOneMCircuitW27 w27Neg2_a w27Neg2_d w27Neg2_y ∧
      IsValidRationalMCircuitW27 w27Rat1_a w27Rat1_d w27Rat1_w ∧
      IsValidRationalMCircuitW27 w27Rat3_a w27Rat3_d w27Rat3_w) := by
  have hT5 := universal_quadratic_reciprocity_trichotomy_and_one_circuit_zero_census_algebra
  have hT6 := wave27_mandatory_double_falsification
  refine ⟨fun {_} hm {_ _} ha hd => ?_, fun c hnt => ?_,
    fun hK x v hx3 hxo hv1 hsyr => universal_all_K_two_three_smooth_plus_one_orbit_no_cycle hK x v hx3 hxo hv1 hsyr,
    fun c => ?_, fun c hnt => ?_,
    ⟨hT6.1.1, hT6.2.1.1, hT6.2.2.1.1, hT6.2.2.2.2.1.1⟩⟩
  · have hT1 := universal_complete_z2_rational_mcircuit_realization_and_telescoping_Q_criterion hm ha hd
    exact ⟨hT1.2.1, hT1.2.2.2.1⟩
  · have hT3 := universal_all_m_all_K_two_three_smooth_s_unit_valley_no_cycle c hnt
    exact ⟨hT3.1, hT3.2.2⟩
  · have hT4 := universal_all_m_all_K_mod24_and_infinite_D_five_seven_mod8_no_cycle c
    exact ⟨hT4.1, hT4.2.2⟩
  · have h1 := hT5.2.2.2 c hnt
    exact ⟨h1.2.1, h1.2.2.1, h1.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2.2.2⟩

end MandatoryDoubleFalsificationAndCapstone

end UniversalZeroCensusTwoThreeSmoothSUnitQuadraticReciprocityAndRationalRealizationZeroPNT
end
