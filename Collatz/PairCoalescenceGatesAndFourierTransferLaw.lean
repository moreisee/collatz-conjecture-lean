module

public import Collatz.Core
public import Collatz.TaoNaturalDensityCore
public import Collatz.Coalescence
public import Collatz.ConsecutiveCoalescenceAndPhiIntegrality
public import Collatz.LogDensity
public import Collatz.TaoFourier

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Universal `2`-Adic Coalescence Gates, Exact `ℤ[1/3]/ℤ` Fourier Transfer Law,
# `3x - 1` Unitary Reflection (`K₂^{(-)} = R K₂ R`), and `ℤ₃`-Dilation Conjugacy (`3x + d`)

This standalone module formalizes four clean structural bridges between `2`-adic trajectory
coalescence and `3`-adic transfer operators, using strictly standard Lean foundations
(`{propext, Classical.choice, Quot.sound}`), purely finite sums, and default compiler limits:

1. **§1 — Exact One-Step Coalescence Gate Theorem & Preimage Hierarchy (`[DG3]` + `[DH2]`)**:
   - Parity-restricted injectivity of `compStep` (`compStep_eq_imp_eq_of_mod_eq`) and the exact
     characterization `one_step_collision_iff_gate`: for distinct `u ≠ v`,
     `compStep u = compStep v ↔ GateMinus u v ∨ GatePlus u v`, where `GateMinus x y := x % 2 = 1 ∧ y = 3*x + 1`.
   - Universal gate-passage theorem (`coalesce_passes_through_gate`): EVERY equal-time collision
     `compIter n u = compIter n v` (`u ≠ v`) has a unique first collision step `r < n` passing
     through `{x, 3*x + 1}` with `x % 2 = 1`.
   - Exact `1`-step preimage feeders `F_±` (`(x, 3*x + 2)` for `x % 4 = 2`), five disjoint
     infinite `2^k`-congruence families including the first `G_+` family `(512m + 368, 512m + 369)`,
     a direct `≥ 1/4` congruence-family lower density bound (`k = 5`), and a `> 3/8` universal
     gate-passage lower density bound bridged with `ConsecutiveCoalescenceAndPhiIntegrality`.
2. **§2 — Exact `ℤ[1/3]/ℤ` Functional Equation & Iterated `×2` Telescoping Law (`[DE1]` + `[DG2]`)**:
   - Level-transfer recurrence `cSyr (m+1) (2*ξ) - (1/2) cSyr (m+1) ξ = (1/2) e(-ξ) cSyr m (projThree m ξ)`,
     exact `L`-step telescoping convolution `cSyr_two_pow_mul_telescope`, full-order explicit
     level-`m` recovery `cSyr_full_period_recovery`, and peak-ray recurrence compatibility on `±2^j / 3^m`.
3. **§3 — `3x - 1` Unitary Reflection `K₂^{(-)} = R K₂ R` & `ℤ₃`-Dilation Conjugacy (`[DC3]` + `[DE4]`)**:
   - Exact finite-order Neumann solutions `K2 d m` and `K3Syr d m` on `ZMod (3^(m+1)) → ℝ`,
     exact reflection `K2 (-1) m = R (m+1) ∘ K2 1 m ∘ R m` (`k2_minus_eq_conj_k2_plus`), exact
     dilation conjugacy `K3Syr d m = dilate (m+1) d ∘ K3Syr 1 m ∘ dilateInv m d` (`k3_dilation_conjugacy`)
     for all `Nat.Coprime d 3`, and `L^2` isometry / density invariance `h_m^{(d)}(d*x) = h_m^{(1)}(x)`.
4. **§4 — Master Capstone**: `pair_coalescence_gates_and_fourier_transfer_master`.
-/

@[expose] public section

namespace PairCoalescenceGatesAndFourierTransferLaw

open scoped BigOperators Classical

/-!
===============================================================================
SECTION 1: EXACT ONE-STEP COALESCENCE GATE THEOREM & PREIMAGE HIERARCHY
===============================================================================
-/

section CoalescenceGates

/-- Left-odd `1`-step coalescence gate `G_-`: `u` is odd and `v = 3 * u + 1`. -/
def GateMinus (u v : ℕ) : Prop :=
  u % 2 = 1 ∧ v = 3 * u + 1

/-- Right-odd `1`-step coalescence gate `G_+`: `v` is odd and `u = 3 * v + 1`. -/
def GatePlus (u v : ℕ) : Prop :=
  v % 2 = 1 ∧ u = 3 * v + 1

/-- Symmetric `1`-step coalescence gate `G_±`: `{u, v} = {x, 3 * x + 1}` with `x` odd. -/
def IsCoalescenceGate (u v : ℕ) : Prop :=
  GateMinus u v ∨ GatePlus u v

/-- **Parity-Restricted Injectivity of `compStep`**:
two numbers of the same parity have equal `compStep` outputs iff they are equal. -/
theorem compStep_eq_imp_eq_of_mod_eq {u v : ℕ}
    (hstep : compStep u = compStep v) (hmod : u % 2 = v % 2) : u = v := by
  unfold compStep at hstep
  split_ifs at hstep <;> omega

/-- **Exact One-Step Collision Characterization (`[DG3]` Gate Lemma)**:
for distinct `u ≠ v : ℕ`, `compStep u = compStep v` holds IF AND ONLY IF `(u, v)` sits in
one of the two algebraic gates `(x, 3*x + 1)` or `(3*x + 1, x)` with `x % 2 = 1`. -/
theorem one_step_collision_iff_gate {u v : ℕ} (hne : u ≠ v) :
    compStep u = compStep v ↔ IsCoalescenceGate u v := by
  unfold IsCoalescenceGate GateMinus GatePlus compStep
  constructor
  · intro hstep
    by_cases hu : u % 2 = 0 <;> by_cases hv : v % 2 = 0
    · simp only [hu, hv, ↓reduceIte] at hstep; omega
    · simp only [hu, hv, ↓reduceIte] at hstep; right; omega
    · simp only [hu, hv, ↓reduceIte] at hstep; left; omega
    · simp only [hu, hv, ↓reduceIte] at hstep; omega
  · rintro (⟨hu, rfl⟩ | ⟨hv, rfl⟩)
    · have hev : (3 * u + 1) % 2 = 0 := by omega
      have hne0 : u % 2 ≠ 0 := by omega
      simp only [hne0, hev, ↓reduceIte]
    · have hev : (3 * v + 1) % 2 = 0 := by omega
      have hne0 : v % 2 ≠ 0 := by omega
      simp only [hne0, hev, ↓reduceIte]

/-- **Universal `100%` Gate-Passage Theorem (`[DG3]`)**:
whenever two distinct starting values `u ≠ v` collide at compressed step `n`
(`compIter n u = compIter n v`), there exists a unique first collision step `r < n` at which
`(compIter r u, compIter r v)` lies strictly in `GateMinus ∨ GatePlus`, and no strictly earlier
iterate `j ≤ r` has collided. -/
theorem coalesce_passes_through_gate {n u v : ℕ} (hne : u ≠ v)
    (hcol : compIter n u = compIter n v) :
    ∃ r : ℕ, r < n ∧
      IsCoalescenceGate (compIter r u) (compIter r v) ∧
      compIter (r + 1) u = compIter (r + 1) v ∧
      (∀ j : ℕ, j ≤ r → compIter j u ≠ compIter j v) := by
  induction n generalizing u v with
  | zero =>
    simp only [compIter_zero] at hcol
    exact absurd hcol hne
  | succ n ih =>
    by_cases h1 : compStep u = compStep v
    · refine ⟨0, Nat.zero_lt_succ n, (one_step_collision_iff_gate hne).mp h1, ?_, fun j hj => ?_⟩
      · simpa [compIter] using h1
      · have hj0 : j = 0 := by omega
        subst hj0; exact hne
    · have hcol' : compIter n (compStep u) = compIter n (compStep v) := by
        simpa [compIter_succ] using hcol
      rcases ih h1 hcol' with ⟨r, hrn, hgate, hstep, hfirst⟩
      refine ⟨r + 1, Nat.succ_lt_succ hrn, ?_, ?_, fun j hj => ?_⟩
      · simpa [compIter_succ] using hgate
      · simpa [compIter_succ] using hstep
      · cases j with
        | zero => exact hne
        | succ j' => simpa [compIter_succ] using hfirst j' (by omega)

/-- **Exact `1`-Step Preimage Feeder `F_- → G_-` (`[DH2]`)**:
if `x % 4 = 2`, then `(x, 3 * x + 2)` enters `GateMinus` after `1` compressed step and
coalesces identically at step `2` (`compIter 2 x = compIter 2 (3 * x + 2)`). -/
theorem feeder_minus_to_gate_minus {x : ℕ} (hx : x % 4 = 2) :
    GateMinus (compStep x) (compStep (3 * x + 2)) ∧
      compIter 2 x = compIter 2 (3 * x + 2) := by
  have hx_even : x % 2 = 0 := by omega
  have hy_even : (3 * x + 2) % 2 = 0 := by omega
  have hsx : compStep x = x / 2 := compStep_even hx_even
  have hsy : compStep (3 * x + 2) = (3 * x + 2) / 2 := compStep_even hy_even
  have hgate : GateMinus (compStep x) (compStep (3 * x + 2)) := by
    rw [hsx, hsy]; constructor <;> omega
  have hcol : compStep (compStep x) = compStep (compStep (3 * x + 2)) := by
    have hne : compStep x ≠ compStep (3 * x + 2) := by rw [hsx, hsy]; omega
    exact (one_step_collision_iff_gate hne).mpr (Or.inl hgate)
  exact ⟨hgate, by simpa [compIter] using hcol⟩

/-- **Exact `1`-Step Preimage Feeder `F_+ → G_+` (`[DH2]`)**:
symmetrically, if `x % 4 = 2`, then `(3 * x + 2, x)` enters `GatePlus` after `1` step and
coalesces at step `2`. -/
theorem feeder_plus_to_gate_plus {x : ℕ} (hx : x % 4 = 2) :
    GatePlus (compStep (3 * x + 2)) (compStep x) ∧
      compIter 2 (3 * x + 2) = compIter 2 x := by
  rcases feeder_minus_to_gate_minus hx with ⟨⟨h1, h2⟩, hcol⟩
  exact ⟨⟨h1, h2⟩, hcol.symm⟩

/-- Distinctness of any gate pair (`GateMinus`). -/
theorem gateMinus_ne {u v : ℕ} (h : GateMinus u v) : u ≠ v := by
  rcases h with ⟨_, rfl⟩; omega

/-- Distinctness of any gate pair (`GatePlus`). -/
theorem gatePlus_ne {u v : ℕ} (h : GatePlus u v) : u ≠ v := by
  rcases h with ⟨_, rfl⟩; omega

/-- Any `IsCoalescenceGate u v` implies `compStep u = compStep v`. -/
theorem compStep_eq_of_gate {u v : ℕ} (h : IsCoalescenceGate u v) :
    compStep u = compStep v := by
  unfold IsCoalescenceGate GateMinus GatePlus compStep at *
  rcases h with ⟨hu, rfl⟩ | ⟨hv, rfl⟩
  · have hev : (3 * u + 1) % 2 = 0 := by omega
    have hne0 : u % 2 ≠ 0 := by omega
    simp only [hne0, hev, ↓reduceIte]
  · have hev : (3 * v + 1) % 2 = 0 := by omega
    have hne0 : v % 2 ≠ 0 := by omega
    simp only [hne0, hev, ↓reduceIte]

/-- General `2^(t + 1)`-AP `GateMinus` lift: if `(r, r + 1)` reaches `(x, 3*x + 1)` (`x` odd) at
step `t` with `compOddCount t (r + 1) = compOddCount t r + 1`, then EVERY `(2^(t+1)*m + r, ... + 1)`
enters `GateMinus` at step `t` and collides at step `t + 1`. -/
theorem ap_pair_gateMinus_lift {t r : ℕ}
    (hodd_cnt : compOddCount t (r + 1) = compOddCount t r + 1)
    (hodd_r : compIter t r % 2 = 1)
    (hline : compIter t (r + 1) = 3 * compIter t r + 1) (m : ℕ) :
    GateMinus (compIter t (2 ^ (t + 1) * m + r)) (compIter t (2 ^ (t + 1) * m + r + 1)) ∧
      compIter (t + 1) (2 ^ (t + 1) * m + r) = compIter (t + 1) (2 ^ (t + 1) * m + r + 1) := by
  have hpow2 : 2 ^ (t + 1) * m = 2 ^ t * (2 * m) := by rw [pow_succ']; ring
  have ha : compIter t (2 ^ (t + 1) * m + r) = 3 ^ compOddCount t r * (2 * m) + compIter t r := by
    rw [hpow2]; exact compIter_add_two_pow_mul t r (2 * m)
  have hb : compIter t (2 ^ (t + 1) * m + r + 1) =
      3 ^ compOddCount t (r + 1) * (2 * m) + compIter t (r + 1) := by
    rw [add_assoc, hpow2]; exact compIter_add_two_pow_mul t (r + 1) (2 * m)
  have hgate : GateMinus (compIter t (2 ^ (t + 1) * m + r))
      (compIter t (2 ^ (t + 1) * m + r + 1)) := by
    rw [ha, hb, hodd_cnt, hline, pow_succ']
    constructor
    · rw [show 3 ^ compOddCount t r * (2 * m) = 2 * (3 ^ compOddCount t r * m) by ring]; omega
    · ring
  have hcol : compIter (t + 1) (2 ^ (t + 1) * m + r) =
      compIter (t + 1) (2 ^ (t + 1) * m + r + 1) := by
    rw [compIter_succ', compIter_succ']
    exact compStep_eq_of_gate (Or.inl hgate)
  exact ⟨hgate, hcol⟩

/-- General `2^(t + 1)`-AP `GatePlus` lift (`(3*x + 1, x)` with `x` odd). -/
theorem ap_pair_gatePlus_lift {t r : ℕ}
    (hodd_cnt : compOddCount t r = compOddCount t (r + 1) + 1)
    (hodd_r : compIter t (r + 1) % 2 = 1)
    (hline : compIter t r = 3 * compIter t (r + 1) + 1) (m : ℕ) :
    GatePlus (compIter t (2 ^ (t + 1) * m + r)) (compIter t (2 ^ (t + 1) * m + r + 1)) ∧
      compIter (t + 1) (2 ^ (t + 1) * m + r) = compIter (t + 1) (2 ^ (t + 1) * m + r + 1) := by
  have hpow2 : 2 ^ (t + 1) * m = 2 ^ t * (2 * m) := by rw [pow_succ']; ring
  have ha : compIter t (2 ^ (t + 1) * m + r) = 3 ^ compOddCount t r * (2 * m) + compIter t r := by
    rw [hpow2]; exact compIter_add_two_pow_mul t r (2 * m)
  have hb : compIter t (2 ^ (t + 1) * m + r + 1) =
      3 ^ compOddCount t (r + 1) * (2 * m) + compIter t (r + 1) := by
    rw [add_assoc, hpow2]; exact compIter_add_two_pow_mul t (r + 1) (2 * m)
  have hgate : GatePlus (compIter t (2 ^ (t + 1) * m + r))
      (compIter t (2 ^ (t + 1) * m + r + 1)) := by
    rw [ha, hb, hodd_cnt, hline, pow_succ']
    constructor
    · rw [show 3 ^ compOddCount t (r + 1) * (2 * m) = 2 * (3 ^ compOddCount t (r + 1) * m) by ring]; omega
    · ring
  have hcol : compIter (t + 1) (2 ^ (t + 1) * m + r) =
      compIter (t + 1) (2 ^ (t + 1) * m + r + 1) := by
    rw [compIter_succ', compIter_succ']
    exact compStep_eq_of_gate (Or.inr hgate)
  exact ⟨hgate, hcol⟩

/-- **Disjoint Congruence Family 1 (`8m + 4`, `k = 3`, `G_-` at `r = 2`)**:
for EVERY `m : ℕ`, `(8m + 4, 8m + 5)` enters `GateMinus` `(2m + 1, 6m + 4)` at step `2` and
coalesces at step `3` (`compIter 3 = 3m + 2`). -/
theorem pair_8m_4_gateMinus (m : ℕ) :
    GateMinus (compIter 2 (8 * m + 4)) (compIter 2 (8 * m + 5)) ∧
      compIter 3 (8 * m + 4) = 3 * m + 2 ∧
      compIter 3 (8 * m + 5) = 3 * m + 2 := by
  have h := ap_pair_gateMinus_lift (t := 2) (r := 4) (by decide) (by decide) (by decide) m
  have h4 : 8 * m + 4 + 1 = 8 * m + 5 := by ring
  rw [show (2 ^ (2 + 1) : ℕ) = 8 from rfl] at h
  have hc : compIter 3 (8 * m + 4) = 3 * m + 2 := by
    have ha := compIter_add_two_pow_mul 3 4 m
    have ho : compOddCount 3 4 = 1 := by decide
    have hv : compIter 3 4 = 2 := by decide
    simpa [ho, hv] using ha
  rw [h4] at h
  exact ⟨h.1, hc, h.2.symm.trans hc⟩

/-- **Disjoint Congruence Family 2 (`16m + 2`, `k = 4`, `G_-` at `r = 3`)**:
disjoint from `8m + 4`; for EVERY `m : ℕ`, `(16m + 2, 16m + 3)` enters `GateMinus` at step `3`
and coalesces at step `4` (`compIter 4 = 9m + 2`). -/
theorem pair_16m_2_gateMinus (m : ℕ) :
    GateMinus (compIter 3 (16 * m + 2)) (compIter 3 (16 * m + 3)) ∧
      compIter 4 (16 * m + 2) = 9 * m + 2 ∧
      compIter 4 (16 * m + 3) = 9 * m + 2 := by
  have h := ap_pair_gateMinus_lift (t := 3) (r := 2) (by decide) (by decide) (by decide) m
  have h3 : 16 * m + 2 + 1 = 16 * m + 3 := by ring
  rw [show (2 ^ (3 + 1) : ℕ) = 16 from rfl] at h
  have hc : compIter 4 (16 * m + 2) = 9 * m + 2 := by
    have ha := compIter_add_two_pow_mul 4 2 m
    have ho : compOddCount 4 2 = 2 := by decide
    have hv : compIter 4 2 = 2 := by decide
    simpa [ho, hv] using ha
  rw [h3] at h
  exact ⟨h.1, hc, h.2.symm.trans hc⟩

/-- **Disjoint Congruence Family 3 (`32m + 5`, `k = 5`, `G_-` at `r = 4`)**:
disjoint from `8m + 4` and `16m + 2`; enters `GateMinus` at step `4` and coalesces at step `5`. -/
theorem pair_32m_5_gateMinus (m : ℕ) :
    GateMinus (compIter 4 (32 * m + 5)) (compIter 4 (32 * m + 6)) ∧
      compIter 5 (32 * m + 5) = compIter 5 (32 * m + 6) := by
  simpa [show (2 ^ (4 + 1) : ℕ) = 32 from rfl, add_assoc] using
    ap_pair_gateMinus_lift (t := 4) (r := 5) (by decide) (by decide) (by decide) m

/-- **Disjoint Congruence Family 4 (`32m + 22`, `k = 5`, `G_-` at `r = 4`)**:
disjoint from the previous families; enters `GateMinus` at step `4` and coalesces at step `5`. -/
theorem pair_32m_22_gateMinus (m : ℕ) :
    GateMinus (compIter 4 (32 * m + 22)) (compIter 4 (32 * m + 23)) ∧
      compIter 5 (32 * m + 22) = compIter 5 (32 * m + 23) := by
  simpa [show (2 ^ (4 + 1) : ℕ) = 32 from rfl, add_assoc] using
    ap_pair_gateMinus_lift (t := 4) (r := 22) (by decide) (by decide) (by decide) m

/-- **First `G_+` Infinite Congruence Family (`512m + 368`, `k = 9`, `G_+` at `r = 8`)**:
the minimal-level `G_+` family (`[DG3]`): for EVERY `m : ℕ`, `(512m + 368, 512m + 369)` hits
`GatePlus` `(3 * x + 1, x)` (`x` odd) at step `8` and coalesces identically at step `9`! -/
theorem pair_512m_368_gatePlus (m : ℕ) :
    GatePlus (compIter 8 (512 * m + 368)) (compIter 8 (512 * m + 369)) ∧
      compIter 9 (512 * m + 368) = compIter 9 (512 * m + 369) := by
  simpa [show (2 ^ (8 + 1) : ℕ) = 512 from rfl, add_assoc] using
    ap_pair_gatePlus_lift (t := 8) (r := 368) (by decide) (by decide) (by decide) m

/-- Finite `k = 5` (`mod 32`) residue-set lower density: the `8` explicit classes
`{2, 4, 5, 12, 18, 20, 22, 28}` mod `32` establish `lowerNatDensity ≥ 1 / 4` for consecutive
pairs passing through `GateMinus` in `< 5` steps and coalescing by step `5`. -/
theorem lowerNatDensity_explicit_gate_pairs_ge_one_fourth :
    (1 / 4 : ℝ) ≤
      lowerNatDensity (fun n : ℕ =>
        ∃ r : ℕ, r < 5 ∧ GateMinus (compIter r n) (compIter r (n + 1)) ∧
          compIter (r + 1) n = compIter (r + 1) (n + 1)) := by
  let L32 : List ℕ := [2, 4, 5, 12, 18, 20, 22, 28]
  let R32 : Finset ℕ := L32.toFinset
  have hR_lt : ∀ r ∈ R32, r < 32 := by decide
  have hR_card : R32.card = 8 := by decide
  let okRes : ℕ → ℕ → Bool := fun t r =>
    decide (compOddCount t (r + 1) = compOddCount t r + 1 ∧
      compIter t r % 2 = 1 ∧ compIter t (r + 1) = 3 * compIter t r + 1)
  have hcheck : (L32.all fun r => (List.range 5).any fun t => okRes t r) = true := by decide
  have hmem : ∀ r ∈ R32, ∃ t < 5, okRes t r = true := by
    intro r hr
    have hL : r ∈ L32 := List.mem_toFinset.mp hr
    have h1 := List.all_eq_true.mp hcheck r hL
    rcases List.any_eq_true.mp h1 with ⟨t, ht, hok⟩
    exact ⟨t, List.mem_range.mp ht, hok⟩
  let P : ℕ → Prop := fun n : ℕ =>
    ∃ r : ℕ, r < 5 ∧ GateMinus (compIter r n) (compIter r (n + 1)) ∧
      compIter (r + 1) n = compIter (r + 1) (n + 1)
  have hAP : ∀ k : ℕ, 0 ≤ k → ∀ r ∈ R32, P (32 * k + r) := by
    intro k _ r hr
    rcases hmem r hr with ⟨t, ht, hok⟩
    simp only [okRes, decide_eq_true_eq] at hok
    have heq : 32 * k + r = 2 ^ (t + 1) * (2 ^ (4 - t) * k) + r := by
      have hpow : 32 = 2 ^ (t + 1) * 2 ^ (4 - t) := by
        rw [← pow_add, show t + 1 + (4 - t) = 5 by omega]; norm_num
      rw [hpow, mul_assoc]
    have hlift := ap_pair_gateMinus_lift hok.1 hok.2.1 hok.2.2 (2 ^ (4 - t) * k)
    rw [← heq, add_assoc] at hlift
    exact ⟨t, ht, hlift⟩
  have hdens := lowerNatDensity_ge_of_mod_set (P := P) (by decide : 1 ≤ 32) R32 hR_lt 0 hAP
  rw [hR_card] at hdens
  norm_num at hdens
  exact hdens

/-- **Universal `> 3/8` Gate-Passage Lower Natural Density (`[DG3]` + `[CF2]`)**:
combining `coalesce_passes_through_gate` with `ConsecutiveCoalescenceAndPhiIntegrality`,
strictly more than `3 / 8` of all consecutive integer pairs `(n, n + 1)` pass through an explicit
first coalescence gate `IsCoalescenceGate` (`(x, 3x + 1)` or `(3x + 1, x)`, `x` odd) in `< 15`
compressed steps! -/
theorem lowerNatDensity_gate_passage_gt_three_eighths :
    (3 / 8 : ℝ) <
      lowerNatDensity (fun n : ℕ =>
        ∃ r : ℕ, r < 15 ∧ IsCoalescenceGate (compIter r n) (compIter r (n + 1)) ∧
          compIter (r + 1) n = compIter (r + 1) (n + 1) ∧
          (∀ j : ℕ, j ≤ r → compIter j n ≠ compIter j (n + 1))) := by
  have hgt := ConsecutiveCoalescenceAndPhiIntegrality.lowerNatDensity_coalescingPair_gt_three_eighths.1
  have hmono :
      lowerNatDensity (fun n : ℕ => ConsecutiveCoalescenceAndPhiIntegrality.IsCoalescingTuple 15 2 n) ≤
      lowerNatDensity (fun n : ℕ =>
        ∃ r : ℕ, r < 15 ∧ IsCoalescenceGate (compIter r n) (compIter r (n + 1)) ∧
          compIter (r + 1) n = compIter (r + 1) (n + 1) ∧
          (∀ j : ℕ, j ≤ r → compIter j n ≠ compIter j (n + 1))) := by
    apply lowerNatDensity_mono_imp
    intro n hn
    exact coalesce_passes_through_gate (by omega : n ≠ n + 1) (hn 1 (by omega)).2.symm
  exact lt_of_lt_of_le hgt hmono

end CoalescenceGates

/-!
===============================================================================
SECTION 2: EXACT `ℤ[1/3]/ℤ` FOURIER FUNCTIONAL EQUATION & ITERATED `×2` LAW
===============================================================================
-/

section FourierTransferLaw

/-- Finite-level Syracuse Fourier coefficient `c_m(ξ) := ∑ x, syrMeasure m x * e(-ξ x / 3^m)`,
matching the exact `[DE1]`/`[DG2]` sign convention via `syrCharFun m (-ξ)`. -/
noncomputable def cSyr (m : ℕ) (ξ : ZMod (3 ^ m)) : ℂ :=
  syrCharFun m (-ξ)

@[simp] theorem cSyr_zero (m : ℕ) : cSyr m 0 = 1 := by
  simp [cSyr, syrCharFun_zero]

theorem norm_cSyr_le_one (m : ℕ) (ξ : ZMod (3 ^ m)) : ‖cSyr m ξ‖ ≤ 1 :=
  norm_syrCharFun_le_one m (-ξ)

/-- **Exact Level-Transfer Functional Equation (`[DE1]`)**:
`c_{m+1}(2q) - (1/2) c_{m+1}(q) = (1/2) e(-q) c_m(3q)` at `q = ξ / 3^(m+1)`. -/
theorem cSyr_two_mul_level (m : ℕ) (ξ : ZMod (3 ^ (m + 1))) :
    cSyr (m + 1) (2 * ξ) - (1 / 2 : ℂ) * cSyr (m + 1) ξ =
      (1 / 2 : ℂ) * e3 (m + 1) (-ξ) * cSyr m (projThree m ξ) := by
  unfold cSyr
  have hneg2 : -(2 * ξ) = 2 * (-ξ) := by ring
  have hneg3 : (3 : ZMod (3 ^ (m + 1))) * (-ξ) = -(3 * ξ) := by ring
  rw [hneg2, syrCharFun_two_mul (m + 1) (-ξ), syrCharFun_three_mul m (-ξ), map_neg]
  ring

/-- Two-fold cleared form of the `ℤ[1/3]/ℤ` functional equation:
`2 * c_{m+1}(2ξ) - c_{m+1}(ξ) = e(-ξ) * c_m(projThree m ξ)`. -/
theorem cSyr_two_mul_step (m : ℕ) (ξ : ZMod (3 ^ (m + 1))) :
    (2 : ℂ) * cSyr (m + 1) (2 * ξ) - cSyr (m + 1) ξ =
      e3 (m + 1) (-ξ) * cSyr m (projThree m ξ) := by
  have h := congrArg ((2 : ℂ) * ·) (cSyr_two_mul_level m ξ)
  linear_combination h

/-- **Exact `L`-Step `×2` Telescoping Law (`[DG2]`, Cleared Form)**:
`2^L * c_{m+1}(2^L ξ) - c_{m+1}(ξ) = ∑_{j < L} 2^j * e(-2^j ξ) * c_m(projThree m (2^j ξ))`
for ALL `m, L : ℕ` and `ξ : ZMod (3^(m+1))`. -/
theorem cSyr_two_pow_mul_telescope (m L : ℕ) (ξ : ZMod (3 ^ (m + 1))) :
    (2 : ℂ) ^ L * cSyr (m + 1) ((2 : ZMod (3 ^ (m + 1))) ^ L * ξ) - cSyr (m + 1) ξ =
      ∑ j ∈ Finset.range L,
        (2 : ℂ) ^ j * e3 (m + 1) (-((2 : ZMod (3 ^ (m + 1))) ^ j * ξ)) *
          cSyr m (projThree m ((2 : ZMod (3 ^ (m + 1))) ^ j * ξ)) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ, ← ih]
    have hstep := cSyr_two_mul_step m ((2 : ZMod (3 ^ (m + 1))) ^ L * ξ)
    have hpowZ : (2 : ZMod (3 ^ (m + 1))) ^ (L + 1) * ξ =
        2 * ((2 : ZMod (3 ^ (m + 1))) ^ L * ξ) := by
      rw [pow_succ' (2 : ZMod (3 ^ (m + 1))) L, mul_assoc]
    rw [hpowZ]
    have hmul := congrArg ((2 : ℂ) ^ L * ·) hstep
    rw [pow_succ' (2 : ℂ) L]
    linear_combination hmul

/-- **Exact `L`-Step `×2` Normalized Convolution Law (`[DG2]`)**:
`c_{m+1}(2^L q) - (1/2)^L c_{m+1}(q) = ∑_{j < L} (1/2)^(L - j) e(-2^j q) c_m(3 · 2^j q)`. -/
theorem cSyr_two_pow_mul_sub (m L : ℕ) (ξ : ZMod (3 ^ (m + 1))) :
    cSyr (m + 1) ((2 : ZMod (3 ^ (m + 1))) ^ L * ξ) - (1 / 2 : ℂ) ^ L * cSyr (m + 1) ξ =
      ∑ j ∈ Finset.range L,
        (1 / 2 : ℂ) ^ (L - j) * e3 (m + 1) (-((2 : ZMod (3 ^ (m + 1))) ^ j * ξ)) *
          cSyr m (projThree m ((2 : ZMod (3 ^ (m + 1))) ^ j * ξ)) := by
  have h2ne : (2 : ℂ) ^ L ≠ 0 := pow_ne_zero L (by norm_num)
  apply mul_left_cancel₀ h2ne
  have htel := cSyr_two_pow_mul_telescope m L ξ
  have hL : (2 : ℂ) ^ L *
      (cSyr (m + 1) ((2 : ZMod (3 ^ (m + 1))) ^ L * ξ) - (1 / 2 : ℂ) ^ L * cSyr (m + 1) ξ) =
      (2 : ℂ) ^ L * cSyr (m + 1) ((2 : ZMod (3 ^ (m + 1))) ^ L * ξ) - cSyr (m + 1) ξ := by
    have h12 : (2 : ℂ) ^ L * (1 / 2 : ℂ) ^ L = 1 := by
      rw [← mul_pow]; norm_num
    calc (2 : ℂ) ^ L *
          (cSyr (m + 1) ((2 : ZMod (3 ^ (m + 1))) ^ L * ξ) - (1 / 2 : ℂ) ^ L * cSyr (m + 1) ξ)
        = (2 : ℂ) ^ L * cSyr (m + 1) ((2 : ZMod (3 ^ (m + 1))) ^ L * ξ) -
            ((2 : ℂ) ^ L * (1 / 2 : ℂ) ^ L) * cSyr (m + 1) ξ := by ring
      _ = (2 : ℂ) ^ L * cSyr (m + 1) ((2 : ZMod (3 ^ (m + 1))) ^ L * ξ) - cSyr (m + 1) ξ := by
            rw [h12, one_mul]
  rw [hL, htel, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjL : j ≤ L := (Finset.mem_range.mp hj).le
  have hpow : (2 : ℂ) ^ L * (1 / 2 : ℂ) ^ (L - j) = (2 : ℂ) ^ j := by
    calc (2 : ℂ) ^ L * (1 / 2 : ℂ) ^ (L - j)
        = (2 : ℂ) ^ (j + (L - j)) * (1 / 2 : ℂ) ^ (L - j) := by
            rw [Nat.add_sub_of_le hjL]
      _ = (2 : ℂ) ^ j * ((2 : ℂ) ^ (L - j) * (1 / 2 : ℂ) ^ (L - j)) := by
            rw [pow_add, mul_assoc]
      _ = (2 : ℂ) ^ j := by
            rw [← mul_pow, show (2 : ℂ) * (1 / 2 : ℂ) = 1 by norm_num, one_pow, mul_one]
  calc (2 : ℂ) ^ j * e3 (m + 1) (-((2 : ZMod (3 ^ (m + 1))) ^ j * ξ)) *
        cSyr m (projThree m ((2 : ZMod (3 ^ (m + 1))) ^ j * ξ))
      = ((2 : ℂ) ^ L * (1 / 2 : ℂ) ^ (L - j)) * e3 (m + 1) (-((2 : ZMod (3 ^ (m + 1))) ^ j * ξ)) *
          cSyr m (projThree m ((2 : ZMod (3 ^ (m + 1))) ^ j * ξ)) := by rw [hpow]
    _ = (2 : ℂ) ^ L * ((1 / 2 : ℂ) ^ (L - j) * e3 (m + 1) (-((2 : ZMod (3 ^ (m + 1))) ^ j * ξ)) *
          cSyr m (projThree m ((2 : ZMod (3 ^ (m + 1))) ^ j * ξ))) := by ring

/-- **Full-Order `syrPeriod` Explicit Level-`m` Recovery (`[DG2]`)**:
setting `L = syrPeriod (m + 1) = 2 * 3^m` collapses `2^L = 1` in `ZMod (3^(m+1))`, explicitly
recovering `(2^P - 1) * c_{m+1}(ξ)` purely from level-`m` coefficients `c_m` with zero error. -/
theorem cSyr_full_period_recovery (m : ℕ) (ξ : ZMod (3 ^ (m + 1))) :
    ((2 : ℂ) ^ syrPeriod (m + 1) - 1) * cSyr (m + 1) ξ =
      ∑ j ∈ Finset.range (syrPeriod (m + 1)),
        (2 : ℂ) ^ j * e3 (m + 1) (-((2 : ZMod (3 ^ (m + 1))) ^ j * ξ)) *
          cSyr m (projThree m ((2 : ZMod (3 ^ (m + 1))) ^ j * ξ)) := by
  have htel := cSyr_two_pow_mul_telescope m (syrPeriod (m + 1)) ξ
  rw [two_pow_syrPeriod (m + 1), one_mul] at htel
  rw [← htel]
  ring

/-- Positive dyadic frequency ray `+2^k / 3^m` in `ZMod (3^m)`. -/
def dyadRayPos (m k : ℕ) : ZMod (3 ^ m) :=
  (2 : ZMod (3 ^ m)) ^ k

/-- Negative dyadic frequency ray `-2^k / 3^m` in `ZMod (3^m)`. -/
def dyadRayNeg (m k : ℕ) : ZMod (3 ^ m) :=
  -((2 : ZMod (3 ^ m)) ^ k)

theorem projThree_dyadRayPos (m k : ℕ) :
    projThree m (dyadRayPos (m + 1) k) = dyadRayPos m k := by
  unfold dyadRayPos
  rw [map_pow, map_ofNat]

theorem projThree_dyadRayNeg (m k : ℕ) :
    projThree m (dyadRayNeg (m + 1) k) = dyadRayNeg m k := by
  unfold dyadRayNeg
  rw [map_neg, map_pow, map_ofNat]

/-- **Peak-Ray Recurrence Compatibility Along `q = ±2^k / 3^m` (`[DG2]` + `[DI1]`)**:
shifting along the positive `+2^k / 3^{m+1}` or negative `-2^k / 3^{m+1}` dyadic spine closes
strictly within the level-`m` dyadic rays `±2^{k+j} / 3^m` under `projThree`. -/
theorem cSyr_dyadRay_recurrence (m k L : ℕ) :
    ((2 : ℂ) ^ L * cSyr (m + 1) (dyadRayPos (m + 1) (k + L)) -
        cSyr (m + 1) (dyadRayPos (m + 1) k) =
      ∑ j ∈ Finset.range L,
        (2 : ℂ) ^ j * e3 (m + 1) (-(dyadRayPos (m + 1) (k + j))) *
          cSyr m (dyadRayPos m (k + j))) ∧
    ((2 : ℂ) ^ L * cSyr (m + 1) (dyadRayNeg (m + 1) (k + L)) -
        cSyr (m + 1) (dyadRayNeg (m + 1) k) =
      ∑ j ∈ Finset.range L,
        (2 : ℂ) ^ j * e3 (m + 1) (-(dyadRayNeg (m + 1) (k + j))) *
          cSyr m (dyadRayNeg m (k + j))) := by
  constructor
  · have h := cSyr_two_pow_mul_telescope m L (dyadRayPos (m + 1) k)
    have hL : (2 : ZMod (3 ^ (m + 1))) ^ L * dyadRayPos (m + 1) k = dyadRayPos (m + 1) (k + L) := by
      unfold dyadRayPos; rw [← pow_add, Nat.add_comm L k]
    rw [hL] at h
    rw [h]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj : (2 : ZMod (3 ^ (m + 1))) ^ j * dyadRayPos (m + 1) k = dyadRayPos (m + 1) (k + j) := by
      unfold dyadRayPos; rw [← pow_add, Nat.add_comm j k]
    rw [hj, projThree_dyadRayPos]
  · have h := cSyr_two_pow_mul_telescope m L (dyadRayNeg (m + 1) k)
    have hL : (2 : ZMod (3 ^ (m + 1))) ^ L * dyadRayNeg (m + 1) k = dyadRayNeg (m + 1) (k + L) := by
      unfold dyadRayNeg; rw [mul_neg, ← pow_add, Nat.add_comm L k]
    rw [hL] at h
    rw [h]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj : (2 : ZMod (3 ^ (m + 1))) ^ j * dyadRayNeg (m + 1) k = dyadRayNeg (m + 1) (k + j) := by
      unfold dyadRayNeg; rw [mul_neg, ← pow_add, Nat.add_comm j k]
    rw [hj, projThree_dyadRayNeg]

end FourierTransferLaw

/-!
===============================================================================
SECTION 3: `3x - 1` UNITARY REFLECTION (`K₂^{(-)} = R K₂ R`) AND `ℤ₃`-DILATION CONJUGACY
===============================================================================
-/

section TransferConjugacy

/-- Discrete `L²` inner product over `ZMod (3^m)`. -/
noncomputable def l2Inner (m : ℕ) (f g : ZMod (3 ^ m) → ℝ) : ℝ :=
  ∑ x : ZMod (3 ^ m), f x * g x

/-- Discrete `L²` squared norm over `ZMod (3^m)`. -/
noncomputable def l2NormSq (m : ℕ) (f : ZMod (3 ^ m) → ℝ) : ℝ :=
  ∑ x : ZMod (3 ^ m), (f x) ^ 2

theorem l2NormSq_eq_l2Inner (m : ℕ) (f : ZMod (3 ^ m) → ℝ) :
    l2NormSq m f = l2Inner m f f := by
  refine Finset.sum_congr rfl fun x _ => ?_
  ring

/-- Exact `3`-adic reflection operator `(R f) x = f (-x)` on `ZMod (3^m) → ℝ`. -/
def R (m : ℕ) (f : ZMod (3 ^ m) → ℝ) : ZMod (3 ^ m) → ℝ :=
  fun x => f (-x)

/-- Exact `ℤ₃`-dilation operator `(D_d f) y = f (d⁻¹ * y)` on `ZMod (3^m) → ℝ`. -/
def dilate (m : ℕ) (d : ℤ) (f : ZMod (3 ^ m) → ℝ) : ZMod (3 ^ m) → ℝ :=
  fun y => f ((d : ZMod (3 ^ m))⁻¹ * y)

/-- Inverse `ℤ₃`-dilation operator `(D_d⁻¹ f) y = f (d * y)` on `ZMod (3^m) → ℝ`. -/
def dilateInv (m : ℕ) (d : ℤ) (f : ZMod (3 ^ m) → ℝ) : ZMod (3 ^ m) → ℝ :=
  fun y => f ((d : ZMod (3 ^ m)) * y)

/-- Explicit affine permutation `y ↦ a * y + c` in `ZMod n` given `a * b = 1`. -/
def affineMulEquiv {n : ℕ} (a b c : ZMod n) (hab : a * b = 1) : Equiv.Perm (ZMod n) where
  toFun y := a * y + c
  invFun z := b * (z - c)
  left_inv y := by
    calc b * (a * y + c - c) = (a * b) * y := by ring
      _ = y := by rw [hab, one_mul]
  right_inv z := by
    calc a * (b * (z - c)) + c = (a * b) * (z - c) + c := by ring
      _ = z := by rw [hab, one_mul]; ring

/-- Any integer `d` not divisible by `3` is a unit in `ZMod (3^m)`. -/
theorem zmod_isUnit_of_not_dvd_three (m : ℕ) {d : ℤ} (hd : d % 3 ≠ 0) :
    IsUnit (d : ZMod (3 ^ m)) := by
  have hc3 : Nat.Coprime d.natAbs 3 := by
    refine Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr ?_)
    rintro ⟨k, hk⟩
    omega
  have hc : Nat.Coprime d.natAbs (3 ^ m) := hc3.pow_right m
  rcases Int.natAbs_eq d with hpos | hneg
  · have hcast : (d : ZMod (3 ^ m)) = (d.natAbs : ZMod (3 ^ m)) := by
      have hc' := congrArg (Int.cast : ℤ → ZMod (3 ^ m)) hpos
      simpa only [Int.cast_natCast] using hc'
    rw [hcast]
    exact (ZMod.isUnit_iff_coprime d.natAbs (3 ^ m)).mpr hc
  · rw [hneg, Int.cast_neg, Int.cast_natCast]
    exact ((ZMod.isUnit_iff_coprime d.natAbs (3 ^ m)).mpr hc).neg

theorem zmod_mul_inv_of_not_dvd_three (m : ℕ) {d : ℤ} (hd : d % 3 ≠ 0) :
    (d : ZMod (3 ^ m)) * (d : ZMod (3 ^ m))⁻¹ = 1 :=
  ZMod.mul_inv_of_unit _ (zmod_isUnit_of_not_dvd_three m hd)

theorem zmod_inv_mul_of_not_dvd_three (m : ℕ) {d : ℤ} (hd : d % 3 ≠ 0) :
    (d : ZMod (3 ^ m))⁻¹ * (d : ZMod (3 ^ m)) = 1 := by
  rw [mul_comm]
  exact zmod_mul_inv_of_not_dvd_three m hd

theorem zmod_neg_one_inv (m : ℕ) : (-1 : ZMod (3 ^ m))⁻¹ = -1 := by
  have h := zmod_mul_inv_of_not_dvd_three m (d := -1) (by decide)
  have h' : ((-1 : ℤ) : ZMod (3 ^ m)) = -1 := by norm_num
  rw [h'] at h
  calc (-1 : ZMod (3 ^ m))⁻¹
      = (-1) * ((-1 : ZMod (3 ^ m)) * (-1 : ZMod (3 ^ m))⁻¹) := by ring
    _ = -1 := by rw [h, mul_one]

@[simp]
theorem R_involutive (m : ℕ) (f : ZMod (3 ^ m) → ℝ) : R m (R m f) = f := by
  funext x
  simp [R]

theorem R_eq_dilate_neg_one (m : ℕ) (f : ZMod (3 ^ m) → ℝ) :
    R m f = dilate m (-1) f := by
  funext x
  unfold R dilate
  have hcast : ((-1 : ℤ) : ZMod (3 ^ m)) = -1 := by norm_num
  rw [hcast, zmod_neg_one_inv]
  simp

theorem R_eq_dilateInv_neg_one (m : ℕ) (f : ZMod (3 ^ m) → ℝ) :
    R m f = dilateInv m (-1) f := by
  funext x
  unfold R dilateInv
  have hcast : ((-1 : ℤ) : ZMod (3 ^ m)) = -1 := by norm_num
  rw [hcast]
  simp

@[simp]
theorem dilate_dilateInv (m : ℕ) {d : ℤ} (hd : d % 3 ≠ 0) (f : ZMod (3 ^ m) → ℝ) :
    dilate m d (dilateInv m d f) = f := by
  funext y
  unfold dilate dilateInv
  rw [← mul_assoc, zmod_mul_inv_of_not_dvd_three m hd, one_mul]

@[simp]
theorem dilateInv_dilate (m : ℕ) {d : ℤ} (hd : d % 3 ≠ 0) (f : ZMod (3 ^ m) → ℝ) :
    dilateInv m d (dilate m d f) = f := by
  funext y
  unfold dilate dilateInv
  dsimp only
  rw [← mul_assoc, zmod_inv_mul_of_not_dvd_three m hd, one_mul]

/-- Reflection `R` is an exact `L²` orthogonal/unitary isometry and is self-adjoint. -/
theorem R_l2Inner (m : ℕ) (f g : ZMod (3 ^ m) → ℝ) :
    l2Inner m (R m f) (R m g) = l2Inner m f g := by
  unfold l2Inner R
  exact Fintype.sum_equiv (Equiv.neg (ZMod (3 ^ m)))
    (fun x => f (-x) * g (-x)) (fun x => f x * g x) (fun _ => rfl)

theorem R_l2NormSq (m : ℕ) (f : ZMod (3 ^ m) → ℝ) :
    l2NormSq m (R m f) = l2NormSq m f := by
  rw [l2NormSq_eq_l2Inner, l2NormSq_eq_l2Inner, R_l2Inner]

theorem R_selfAdjoint (m : ℕ) (f g : ZMod (3 ^ m) → ℝ) :
    l2Inner m (R m f) g = l2Inner m f (R m g) := by
  rw [← R_l2Inner m (R m f) g, R_involutive]

/-- Every `ℤ₃`-dilation `D_d` (`3 ∤ d`) is an exact `L²` unitary isometry, with adjoint `D_d⁻¹`. -/
theorem dilate_l2Inner (m : ℕ) {d : ℤ} (hd : d % 3 ≠ 0) (f g : ZMod (3 ^ m) → ℝ) :
    l2Inner m (dilate m d f) (dilate m d g) = l2Inner m f g := by
  unfold l2Inner dilate
  exact Fintype.sum_equiv
    (affineMulEquiv ((d : ZMod (3 ^ m))⁻¹) (d : ZMod (3 ^ m)) 0
      (zmod_inv_mul_of_not_dvd_three m hd))
    (fun y => f ((d : ZMod (3 ^ m))⁻¹ * y) * g ((d : ZMod (3 ^ m))⁻¹ * y))
    (fun x => f x * g x)
    (fun y => by simp [affineMulEquiv])

theorem dilate_l2NormSq (m : ℕ) {d : ℤ} (hd : d % 3 ≠ 0) (f : ZMod (3 ^ m) → ℝ) :
    l2NormSq m (dilate m d f) = l2NormSq m f := by
  rw [l2NormSq_eq_l2Inner, l2NormSq_eq_l2Inner, dilate_l2Inner m hd]

theorem dilate_adjoint (m : ℕ) {d : ℤ} (hd : d % 3 ≠ 0) (f g : ZMod (3 ^ m) → ℝ) :
    l2Inner m (dilate m d f) g = l2Inner m f (dilateInv m d g) := by
  rw [← dilate_l2Inner m hd f (dilateInv m d g), dilate_dilateInv m hd]

/-- Canonical `3`-adic restriction of multiples of `3` from `ZMod (3^(m+1))` to `ZMod (3^m)`. -/
def div3Mod (m : ℕ) (z : ZMod (3 ^ (m + 1))) : ZMod (3 ^ m) :=
  ((z.val / 3 : ℕ) : ZMod (3 ^ m))

/-- Canonical Euclidean equivalence `ZMod (3^(m+1)) ≃ ZMod (3^m) × Fin 3`. -/
def modThreeSplitEquiv (m : ℕ) : ZMod (3 ^ (m + 1)) ≃ ZMod (3 ^ m) × Fin 3 where
  toFun z := (div3Mod m z, ⟨z.val % 3, Nat.mod_lt _ (by decide)⟩)
  invFun p := ((3 * p.1.val + p.2.1 : ℕ) : ZMod (3 ^ (m + 1)))
  left_inv z := by
    have h1 : NeZero (3 ^ m) := ⟨pow_ne_zero m (by decide)⟩
    have h2 : NeZero (3 ^ (m + 1)) := ⟨pow_ne_zero (m + 1) (by decide)⟩
    have hzlt : z.val < 3 * 3 ^ m := by
      simpa [show (3 : ℕ) ^ (m + 1) = 3 * 3 ^ m by ring] using
        @ZMod.val_lt (3 ^ (m + 1)) h2 z
    have hdivlt : z.val / 3 < 3 ^ m := Nat.div_lt_of_lt_mul hzlt
    have hcast : ((z.val / 3 : ℕ) : ZMod (3 ^ m)).val = z.val / 3 := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hdivlt]
    dsimp [div3Mod]
    rw [hcast, Nat.div_add_mod]
    exact @ZMod.natCast_zmod_val (3 ^ (m + 1)) h2 z
  right_inv p := by
    rcases p with ⟨x, r⟩
    have h1 : NeZero (3 ^ m) := ⟨pow_ne_zero m (by decide)⟩
    have h2 : NeZero (3 ^ (m + 1)) := ⟨pow_ne_zero (m + 1) (by decide)⟩
    have hxlt : x.val < 3 ^ m := @ZMod.val_lt (3 ^ m) h1 x
    have hrlt : r.1 < 3 := r.2
    have hlt : 3 * x.val + r.1 < 3 ^ (m + 1) := by
      have : 3 ^ (m + 1) = 3 * 3 ^ m := by ring
      omega
    have hval : ((3 * x.val + r.1 : ℕ) : ZMod (3 ^ (m + 1))).val = 3 * x.val + r.1 := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    ext
    · dsimp [div3Mod]
      rw [hval]
      have hdiv : (3 * x.val + r.1) / 3 = x.val := by omega
      rw [hdiv]
      exact @ZMod.natCast_zmod_val (3 ^ m) h1 x
    · dsimp
      rw [hval]
      omega

theorem sum_modThree_filter (m : ℕ) (g : ZMod (3 ^ m) → ℝ) :
    ∑ z : ZMod (3 ^ (m + 1)), (if z.val % 3 = 0 then g (div3Mod m z) else 0) =
      ∑ x : ZMod (3 ^ m), g x := by
  have h := Fintype.sum_equiv (modThreeSplitEquiv m)
    (fun z => if z.val % 3 = 0 then g (div3Mod m z) else 0)
    (fun p => if p.2.1 = 0 then g p.1 else 0)
    (fun _ => rfl)
  rw [h, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fin.sum_univ_three]
  simp

/-- Multiplying a multiple of `3` in `ZMod (3^(m+1))` by any `u` preserves `3 ∣ val` and
commutes with `div3Mod` via `projThree m`. -/
theorem div3Mod_mul_left (m : ℕ) (u z : ZMod (3 ^ (m + 1))) (hz : z.val % 3 = 0) :
    (u * z).val % 3 = 0 ∧ div3Mod m (u * z) = projThree m u * div3Mod m z := by
  have h3pow : 3 ^ (m + 1) = 3 * 3 ^ m := by ring
  have hval : (u * z).val = (u.val * z.val) % (3 * 3 ^ m) := by
    rw [← h3pow]
    exact ZMod.val_mul u z
  have hz3 : z.val = 3 * (z.val / 3) := by omega
  have hmul3 : u.val * z.val = 3 * (u.val * (z.val / 3)) := by
    calc u.val * z.val = u.val * (3 * (z.val / 3)) := by rw [← hz3]
      _ = 3 * (u.val * (z.val / 3)) := by ring
  have hval' : (u * z).val = 3 * ((u.val * (z.val / 3)) % 3 ^ m) := by
    rw [hval, hmul3, Nat.mul_mod_mul_left]
  constructor
  · rw [hval']
    omega
  · unfold div3Mod
    have hdiv : (u * z).val / 3 = (u.val * (z.val / 3)) % 3 ^ m := by
      rw [hval', Nat.mul_div_right _ (by decide : 0 < 3)]
    rw [hdiv, ZMod.natCast_mod, Nat.cast_mul]
    have hproj : ((u.val : ℕ) : ZMod (3 ^ m)) = projThree m u := by
      have h2 : NeZero (3 ^ (m + 1)) := ⟨pow_ne_zero (m + 1) (by decide)⟩
      calc ((u.val : ℕ) : ZMod (3 ^ m))
          = projThree m ((u.val : ℕ) : ZMod (3 ^ (m + 1))) := by rw [map_natCast]
        _ = projThree m u := by rw [@ZMod.natCast_zmod_val (3 ^ (m + 1)) h2 u]
    rw [hproj]

theorem div3Mod_unit_mul_iff (m : ℕ) (a b : ZMod (3 ^ (m + 1))) (hab : a * b = 1)
    (z : ZMod (3 ^ (m + 1))) :
    (a * z).val % 3 = 0 ↔ z.val % 3 = 0 := by
  constructor
  · intro haz
    have hz := (div3Mod_mul_left m b (a * z) haz).1
    have hba : b * (a * z) = z := by
      calc b * (a * z) = (a * b) * z := by ring
        _ = z := by rw [hab, one_mul]
    rwa [hba] at hz
  · intro hz
    exact (div3Mod_mul_left m a z hz).1

private lemma nat_three_mul_geom_four (n : ℕ) :
    3 * (∑ j ∈ Finset.range n, 4 ^ j) + 1 = 4 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    linarith

/-- One level up, `4^(3^(m+1)) = 1` in `ZMod (3^(m+2))` by `two_pow_syrPeriod (m + 2)`. -/
theorem four_pow_three_pow_eq_one_succ (m : ℕ) :
    (4 : ZMod (3 ^ (m + 2))) ^ (3 ^ (m + 1)) = 1 := by
  have h2p := two_pow_syrPeriod (m + 2)
  have hper : syrPeriod (m + 2) = 2 * 3 ^ (m + 1) := rfl
  rw [hper, pow_mul] at h2p
  simpa [show (2 : ZMod (3 ^ (m + 2))) ^ 2 = 4 by norm_num] using h2p

/-- Exact `3^(m+1)`-periodicity of `×4` in `ZMod (3^(m+1))`. -/
theorem four_pow_three_pow_eq_one (m : ℕ) :
    (4 : ZMod (3 ^ (m + 1))) ^ (3 ^ (m + 1)) = 1 := by
  have hp := congrArg (projThree (m + 1)) (four_pow_three_pow_eq_one_succ m)
  simpa [map_pow, map_ofNat, map_one] using hp

/-- Exact vanishing of `∑_{j < 3^(m+1)} 4^j` in `ZMod (3^(m+1))` (with zero division by `3`). -/
theorem sum_four_pow_three_pow_eq_zero (m : ℕ) :
    ∑ j ∈ Finset.range (3 ^ (m + 1)), (4 : ZMod (3 ^ (m + 1))) ^ j = 0 := by
  have h1 := four_pow_three_pow_eq_one_succ m
  have hnat : ((4 ^ (3 ^ (m + 1)) : ℕ) : ZMod (3 ^ (m + 2))) = (1 : ZMod (3 ^ (m + 2))) := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using h1
  have hid := congrArg (Nat.cast : ℕ → ZMod (3 ^ (m + 2))) (nat_three_mul_geom_four (3 ^ (m + 1)))
  rw [Nat.cast_add, Nat.cast_one, hnat] at hid
  have hzero : ((3 * ∑ j ∈ Finset.range (3 ^ (m + 1)), 4 ^ j : ℕ) : ZMod (3 ^ (m + 2))) = 0 := by
    calc ((3 * ∑ j ∈ Finset.range (3 ^ (m + 1)), 4 ^ j : ℕ) : ZMod (3 ^ (m + 2)))
        = ((3 * ∑ j ∈ Finset.range (3 ^ (m + 1)), 4 ^ j : ℕ) : ZMod (3 ^ (m + 2))) + 1 - 1 := by ring
      _ = 1 - 1 := by rw [hid]
      _ = 0 := sub_self 1
  have hdvd : 3 ^ (m + 2) ∣ 3 * ∑ j ∈ Finset.range (3 ^ (m + 1)), 4 ^ j :=
    (ZMod.natCast_eq_zero_iff _ _).mp hzero
  have hdvd' : 3 * 3 ^ (m + 1) ∣ 3 * ∑ j ∈ Finset.range (3 ^ (m + 1)), 4 ^ j := by
    rwa [show 3 * 3 ^ (m + 1) = 3 ^ (m + 2) by ring]
  have hdvd_m1 : 3 ^ (m + 1) ∣ ∑ j ∈ Finset.range (3 ^ (m + 1)), 4 ^ j :=
    Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 3) hdvd'
  have hcast0 : ((∑ j ∈ Finset.range (3 ^ (m + 1)), 4 ^ j : ℕ) : ZMod (3 ^ (m + 1))) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr hdvd_m1
  simpa only [Nat.cast_sum, Nat.cast_pow, Nat.cast_ofNat] using hcast0

/-- Exact finite-orbit Neumann inverse of `g y = (1 / 4) * g (σ y) + b y` whenever `σ^[P] = id`. -/
noncomputable def orbitNeumann {α : Type*} (σ : α → α) (P : ℕ) (b : α → ℝ) (y : α) : ℝ :=
  (1 - (1 / 4 : ℝ) ^ P)⁻¹ * ∑ t ∈ Finset.range P, (1 / 4 : ℝ) ^ t * b (σ^[t] y)

private lemma orbitNeumann_denom_pos {P : ℕ} (hP : 0 < P) :
    0 < 1 - (1 / 4 : ℝ) ^ P := by
  have hlt : (1 / 4 : ℝ) ^ P < 1 :=
    pow_lt_one₀ (by positivity) (by norm_num) (Nat.ne_of_gt hP)
  linarith

theorem orbitNeumann_fixedPoint {α : Type*} (σ : α → α) {P : ℕ} (hP : 0 < P)
    (hσ : ∀ y, σ^[P] y = y) (b : α → ℝ) (y : α) :
    orbitNeumann σ P b y = (1 / 4 : ℝ) * orbitNeumann σ P b (σ y) + b y := by
  have hstep :
      ∑ t ∈ Finset.range (P + 1), (1 / 4 : ℝ) ^ t * b (σ^[t] y) =
        b y + (1 / 4 : ℝ) * ∑ t ∈ Finset.range P, (1 / 4 : ℝ) ^ t * b (σ^[t] (σ y)) := by
    rw [Finset.sum_range_succ']
    simp only [Function.iterate_zero, id_eq, pow_zero, one_mul, Function.iterate_succ_apply,
      pow_succ', mul_assoc]
    rw [Finset.mul_sum, add_comm]
  have hstep2 :
      ∑ t ∈ Finset.range (P + 1), (1 / 4 : ℝ) ^ t * b (σ^[t] y) =
        (∑ t ∈ Finset.range P, (1 / 4 : ℝ) ^ t * b (σ^[t] y)) + (1 / 4 : ℝ) ^ P * b y := by
    rw [Finset.sum_range_succ, hσ y]
  have hS :
      ∑ t ∈ Finset.range P, (1 / 4 : ℝ) ^ t * b (σ^[t] y) =
        (1 - (1 / 4 : ℝ) ^ P) * b y +
          (1 / 4 : ℝ) * ∑ t ∈ Finset.range P, (1 / 4 : ℝ) ^ t * b (σ^[t] (σ y)) := by
    linarith [hstep, hstep2]
  have hne : 1 - (1 / 4 : ℝ) ^ P ≠ 0 := ne_of_gt (orbitNeumann_denom_pos hP)
  unfold orbitNeumann
  rw [hS]
  field_simp [hne]
  ring

theorem orbitNeumann_unique {α : Type*} (σ : α → α) {P : ℕ} (hP : 0 < P)
    (hσ : ∀ y, σ^[P] y = y) (b g : α → ℝ)
    (hg : ∀ y, g y = (1 / 4 : ℝ) * g (σ y) + b y) (y : α) :
    g y = orbitNeumann σ P b y := by
  have hiter : ∀ k : ℕ, ∀ z : α,
      g z = (1 / 4 : ℝ) ^ k * g (σ^[k] z) +
        ∑ t ∈ Finset.range k, (1 / 4 : ℝ) ^ t * b (σ^[t] z) := by
    intro k
    induction k with
    | zero => intro z; simp
    | succ k ih =>
      intro z
      rw [Finset.sum_range_succ, pow_succ]
      have ih_step := ih z
      have hg_iter := hg (σ^[k] z)
      rw [← Function.iterate_succ_apply' σ k z] at hg_iter
      calc g z
          = (1 / 4 : ℝ) ^ k * g (σ^[k] z) +
              ∑ t ∈ Finset.range k, (1 / 4 : ℝ) ^ t * b (σ^[t] z) := ih_step
        _ = (1 / 4 : ℝ) ^ k * ((1 / 4 : ℝ) * g (σ^[k + 1] z) + b (σ^[k] z)) +
              ∑ t ∈ Finset.range k, (1 / 4 : ℝ) ^ t * b (σ^[t] z) := by rw [hg_iter]
        _ = (1 / 4 : ℝ) ^ k * (1 / 4 : ℝ) * g (σ^[k + 1] z) +
              ((∑ t ∈ Finset.range k, (1 / 4 : ℝ) ^ t * b (σ^[t] z)) +
                (1 / 4 : ℝ) ^ k * b (σ^[k] z)) := by ring
  have hPeq := hiter P y
  rw [hσ y] at hPeq
  have hne : 1 - (1 / 4 : ℝ) ^ P ≠ 0 := ne_of_gt (orbitNeumann_denom_pos hP)
  have hmul : (1 - (1 / 4 : ℝ) ^ P) * g y =
      ∑ t ∈ Finset.range P, (1 / 4 : ℝ) ^ t * b (σ^[t] y) := by
    linarith [hPeq]
  unfold orbitNeumann
  rw [← hmul, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]

theorem orbitNeumann_nonneg {α : Type*} (σ : α → α) {P : ℕ} (hP : 0 < P)
    (b : α → ℝ) (hb : ∀ y, 0 ≤ b y) (y : α) :
    0 ≤ orbitNeumann σ P b y := by
  unfold orbitNeumann
  refine mul_nonneg (inv_nonneg.mpr (le_of_lt (orbitNeumann_denom_pos hP))) ?_
  exact Finset.sum_nonneg fun t _ => mul_nonneg (by positivity) (hb _)

theorem orbitNeumann_comp {α : Type*} (σ' σ e : α → α) (P : ℕ) (b' b : α → ℝ)
    (heσ : ∀ y, e (σ' y) = σ (e y)) (heb : ∀ y, b' y = b (e y)) (y : α) :
    orbitNeumann σ' P b' y = orbitNeumann σ P b (e y) := by
  have he_iter : ∀ t : ℕ, ∀ z : α, e (σ'^[t] z) = σ^[t] (e z) := by
    intro t
    induction t with
    | zero => intro z; rfl
    | succ t ih =>
      intro z
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', heσ, ih]
  unfold orbitNeumann
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [heb, he_iter]

theorem orbitNeumann_sum {α : Type*} [Fintype α] [DecidableEq α]
    (σ : α → α) {P : ℕ} (hP : 0 < P) (hσ : ∀ y, σ^[P] y = y) (b : α → ℝ) :
    ∑ y : α, orbitNeumann σ P b y = (4 / 3 : ℝ) * ∑ y : α, b y := by
  let eσ : Equiv.Perm α :=
    { toFun := σ
      invFun := σ^[P - 1]
      left_inv := fun y => by
        have h := Function.iterate_add_apply σ (P - 1) 1 y
        rw [Function.iterate_one, Nat.sub_add_cancel hP] at h
        rw [← h, hσ y]
      right_inv := fun y => by
        have h := Function.iterate_add_apply σ 1 (P - 1) y
        rw [Function.iterate_one, Nat.add_sub_cancel' hP] at h
        rw [← h, hσ y] }
  have hsum_shift : ∑ y : α, orbitNeumann σ P b (σ y) = ∑ y : α, orbitNeumann σ P b y :=
    Fintype.sum_equiv eσ (fun y => orbitNeumann σ P b (σ y)) (fun y => orbitNeumann σ P b y)
      (fun _ => rfl)
  have hfix : ∀ y : α, orbitNeumann σ P b y = (1 / 4 : ℝ) * orbitNeumann σ P b (σ y) + b y :=
    orbitNeumann_fixedPoint σ hP hσ b
  have hsum :
      ∑ y : α, orbitNeumann σ P b y =
        (1 / 4 : ℝ) * ∑ y : α, orbitNeumann σ P b (σ y) + ∑ y : α, b y := by
    calc ∑ y : α, orbitNeumann σ P b y
        = ∑ y : α, ((1 / 4 : ℝ) * orbitNeumann σ P b (σ y) + b y) :=
            Finset.sum_congr rfl fun y _ => hfix y
      _ = ∑ y : α, (1 / 4 : ℝ) * orbitNeumann σ P b (σ y) + ∑ y : α, b y :=
            Finset.sum_add_distrib
      _ = (1 / 4 : ℝ) * ∑ y : α, orbitNeumann σ P b (σ y) + ∑ y : α, b y := by
            rw [Finset.mul_sum]
  rw [hsum_shift] at hsum
  linarith

/-- Affine `×4 + 2d` shift on `ZMod (3^(m+1))` governing `K₂^{(d)}`. -/
def sigma2 (d : ℤ) (m : ℕ) (y : ZMod (3 ^ (m + 1))) : ZMod (3 ^ (m + 1)) :=
  4 * y + 2 * (d : ZMod (3 ^ (m + 1)))

theorem sigma2_iterate_formula (d : ℤ) (m t : ℕ) (y : ZMod (3 ^ (m + 1))) :
    (sigma2 d m)^[t] y =
      (4 : ZMod (3 ^ (m + 1))) ^ t * y +
        2 * (d : ZMod (3 ^ (m + 1))) *
          ∑ j ∈ Finset.range t, (4 : ZMod (3 ^ (m + 1))) ^ j := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih, Finset.sum_range_succ', sigma2,
      pow_succ' (4 : ZMod (3 ^ (m + 1))) t]
    simp_rw [pow_zero, pow_succ' (4 : ZMod (3 ^ (m + 1)))]
    rw [← Finset.mul_sum]
    ring

theorem sigma2_iterate_period (d : ℤ) (m : ℕ) (y : ZMod (3 ^ (m + 1))) :
    (sigma2 d m)^[3 ^ (m + 1)] y = y := by
  rw [sigma2_iterate_formula, four_pow_three_pow_eq_one, sum_four_pow_three_pow_eq_zero]
  ring

/-- Source term `B₂^{(d)}` at level `m + 1` in `K₂^{(d)}`:
`y ≡ 0 mod 3` receives `(3/4) f(div3Mod (4y))` and `2y - d ≡ 0 mod 3` receives `(3/2) f(div3Mod (2y - d))`. -/
noncomputable def B2 (d : ℤ) (m : ℕ) (f : ZMod (3 ^ m) → ℝ) (y : ZMod (3 ^ (m + 1))) : ℝ :=
  (if y.val % 3 = 0 then (3 / 4 : ℝ) * f (div3Mod m (4 * y)) else 0) +
    (if (2 * y - (d : ZMod (3 ^ (m + 1)))).val % 3 = 0
      then (3 / 2 : ℝ) * f (div3Mod m (2 * y - (d : ZMod (3 ^ (m + 1))))) else 0)

/-- Exact `3x + d` pair-shift transfer operator `K₂^{(d)}` from level `m` to level `m + 1`. -/
noncomputable def K2 (d : ℤ) (m : ℕ) (f : ZMod (3 ^ m) → ℝ) : ZMod (3 ^ (m + 1)) → ℝ :=
  orbitNeumann (sigma2 d m) (3 ^ (m + 1)) (B2 d m f)

/-- `3x + 1` pair-shift transfer operator `K₂^{(+)}`. -/
noncomputable abbrev K2Plus := K2 1

/-- `3x - 1` pair-shift transfer operator `K₂^{(-)}`. -/
noncomputable abbrev K2Minus := K2 (-1)

theorem K2_fixedPoint (d : ℤ) (m : ℕ) (f : ZMod (3 ^ m) → ℝ) (y : ZMod (3 ^ (m + 1))) :
    K2 d m f y = (1 / 4 : ℝ) * K2 d m f (sigma2 d m y) + B2 d m f y :=
  orbitNeumann_fixedPoint (sigma2 d m) (pow_pos (by decide) _) (sigma2_iterate_period d m)
    (B2 d m f) y

theorem K2_unique_of_fixedPoint (d : ℤ) (m : ℕ) (f : ZMod (3 ^ m) → ℝ)
    (g : ZMod (3 ^ (m + 1)) → ℝ)
    (hg : ∀ y, g y = (1 / 4 : ℝ) * g (sigma2 d m y) + B2 d m f y) :
    g = K2 d m f :=
  funext fun y =>
    orbitNeumann_unique (sigma2 d m) (pow_pos (by decide) _) (sigma2_iterate_period d m)
      (B2 d m f) g hg y

theorem K2_nonneg (d : ℤ) (m : ℕ) (f : ZMod (3 ^ m) → ℝ) (hf : ∀ x, 0 ≤ f x)
    (y : ZMod (3 ^ (m + 1))) : 0 ≤ K2 d m f y := by
  refine orbitNeumann_nonneg (sigma2 d m) (pow_pos (by decide) _) (B2 d m f) (fun z => ?_) y
  unfold B2
  refine add_nonneg ?_ ?_ <;> split_ifs <;> try exact le_refl 0
  · exact mul_nonneg (by positivity) (hf _)
  · exact mul_nonneg (by positivity) (hf _)

/-- Pure `×4` shift on `ZMod (3^(m+1))` governing the Syracuse transfer operator `K₃^{(d)}`. -/
def sigma3 (m : ℕ) (y : ZMod (3 ^ (m + 1))) : ZMod (3 ^ (m + 1)) :=
  4 * y

theorem sigma3_iterate_formula (m t : ℕ) (y : ZMod (3 ^ (m + 1))) :
    (sigma3 m)^[t] y = (4 : ZMod (3 ^ (m + 1))) ^ t * y := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih, sigma3, pow_succ' (4 : ZMod (3 ^ (m + 1))) t]
    ring

theorem sigma3_iterate_period (m : ℕ) (y : ZMod (3 ^ (m + 1))) :
    (sigma3 m)^[3 ^ (m + 1)] y = y := by
  rw [sigma3_iterate_formula, four_pow_three_pow_eq_one, one_mul]

/-- Source term `B₃^{(d)}` at level `m + 1` in the `3x + d` Syracuse operator `K₃^{(d)}`:
`2y - d ≡ 0 mod 3` receives `(3/2) f(div3Mod (2y - d))` and `4y - d ≡ 0 mod 3` receives `(3/4) f(div3Mod (4y - d))`. -/
noncomputable def B3Syr (d : ℤ) (m : ℕ) (f : ZMod (3 ^ m) → ℝ) (y : ZMod (3 ^ (m + 1))) : ℝ :=
  (if (2 * y - (d : ZMod (3 ^ (m + 1)))).val % 3 = 0
      then (3 / 2 : ℝ) * f (div3Mod m (2 * y - (d : ZMod (3 ^ (m + 1))))) else 0) +
    (if (4 * y - (d : ZMod (3 ^ (m + 1)))).val % 3 = 0
      then (3 / 4 : ℝ) * f (div3Mod m (4 * y - (d : ZMod (3 ^ (m + 1))))) else 0)

/-- Exact `3x + d` Syracuse transfer operator `K₃^{(d)}` from level `m` to level `m + 1`. -/
noncomputable def K3Syr (d : ℤ) (m : ℕ) (f : ZMod (3 ^ m) → ℝ) : ZMod (3 ^ (m + 1)) → ℝ :=
  orbitNeumann (sigma3 m) (3 ^ (m + 1)) (B3Syr d m f)

theorem K3Syr_fixedPoint (d : ℤ) (m : ℕ) (f : ZMod (3 ^ m) → ℝ) (y : ZMod (3 ^ (m + 1))) :
    K3Syr d m f y = (1 / 4 : ℝ) * K3Syr d m f (sigma3 m y) + B3Syr d m f y :=
  orbitNeumann_fixedPoint (sigma3 m) (pow_pos (by decide) _) (sigma3_iterate_period m)
    (B3Syr d m f) y

theorem K3Syr_unique_of_fixedPoint (d : ℤ) (m : ℕ) (f : ZMod (3 ^ m) → ℝ)
    (g : ZMod (3 ^ (m + 1)) → ℝ)
    (hg : ∀ y, g y = (1 / 4 : ℝ) * g (sigma3 m y) + B3Syr d m f y) :
    g = K3Syr d m f :=
  funext fun y =>
    orbitNeumann_unique (sigma3 m) (pow_pos (by decide) _) (sigma3_iterate_period m)
      (B3Syr d m f) g hg y

theorem K3Syr_nonneg (d : ℤ) (m : ℕ) (f : ZMod (3 ^ m) → ℝ) (hf : ∀ x, 0 ≤ f x)
    (y : ZMod (3 ^ (m + 1))) : 0 ≤ K3Syr d m f y := by
  refine orbitNeumann_nonneg (sigma3 m) (pow_pos (by decide) _) (B3Syr d m f) (fun z => ?_) y
  unfold B3Syr
  refine add_nonneg ?_ ?_ <;> split_ifs <;> try exact le_refl 0
  · exact mul_nonneg (by positivity) (hf _)
  · exact mul_nonneg (by positivity) (hf _)

private lemma sum_B2_eq (d : ℤ) (m : ℕ) (f : ZMod (3 ^ m) → ℝ) :
    ∑ y : ZMod (3 ^ (m + 1)), B2 d m f y = (9 / 4 : ℝ) * ∑ x : ZMod (3 ^ m), f x := by
  have h4 := zmod_mul_inv_of_not_dvd_three (m + 1) (d := 4) (by decide)
  have h2 := zmod_mul_inv_of_not_dvd_three (m + 1) (d := 2) (by decide)
  have h4c : ((4 : ℤ) : ZMod (3 ^ (m + 1))) = 4 := by norm_num
  have h2c : ((2 : ℤ) : ZMod (3 ^ (m + 1))) = 2 := by norm_num
  rw [h4c] at h4
  rw [h2c] at h2
  have hsum1 :
      ∑ y : ZMod (3 ^ (m + 1)),
          (if y.val % 3 = 0 then (3 / 4 : ℝ) * f (div3Mod m (4 * y)) else 0) =
        (3 / 4 : ℝ) * ∑ x : ZMod (3 ^ m), f x := by
    have hif :
        ∀ y : ZMod (3 ^ (m + 1)),
          (if y.val % 3 = 0 then (3 / 4 : ℝ) * f (div3Mod m (4 * y)) else 0) =
            (if (4 * y).val % 3 = 0 then (3 / 4 : ℝ) * f (div3Mod m (4 * y)) else 0) := by
      intro y
      simp only [div3Mod_unit_mul_iff m 4 ((4 : ZMod (3 ^ (m + 1)))⁻¹) h4 y]
    simp_rw [hif]
    rw [Fintype.sum_equiv (affineMulEquiv 4 ((4 : ZMod (3 ^ (m + 1)))⁻¹) 0 h4)
      (fun y => if (4 * y).val % 3 = 0 then (3 / 4 : ℝ) * f (div3Mod m (4 * y)) else 0)
      (fun z => if z.val % 3 = 0 then (3 / 4 : ℝ) * f (div3Mod m z) else 0)
      (fun y => by simp [affineMulEquiv])]
    have hpull :
        ∑ z : ZMod (3 ^ (m + 1)),
            (if z.val % 3 = 0 then (3 / 4 : ℝ) * f (div3Mod m z) else 0) =
          (3 / 4 : ℝ) *
            ∑ z : ZMod (3 ^ (m + 1)), (if z.val % 3 = 0 then f (div3Mod m z) else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      split_ifs <;> ring
    rw [hpull, sum_modThree_filter]
  have hsum2 :
      ∑ y : ZMod (3 ^ (m + 1)),
          (if (2 * y - (d : ZMod (3 ^ (m + 1)))).val % 3 = 0
            then (3 / 2 : ℝ) * f (div3Mod m (2 * y - (d : ZMod (3 ^ (m + 1))))) else 0) =
        (3 / 2 : ℝ) * ∑ x : ZMod (3 ^ m), f x := by
    rw [Fintype.sum_equiv (affineMulEquiv 2 ((2 : ZMod (3 ^ (m + 1)))⁻¹)
        (-(d : ZMod (3 ^ (m + 1)))) h2)
      (fun y => if (2 * y - (d : ZMod (3 ^ (m + 1)))).val % 3 = 0
        then (3 / 2 : ℝ) * f (div3Mod m (2 * y - (d : ZMod (3 ^ (m + 1))))) else 0)
      (fun z => if z.val % 3 = 0 then (3 / 2 : ℝ) * f (div3Mod m z) else 0)
      (fun y => by simp [affineMulEquiv, sub_eq_add_neg])]
    have hpull :
        ∑ z : ZMod (3 ^ (m + 1)),
            (if z.val % 3 = 0 then (3 / 2 : ℝ) * f (div3Mod m z) else 0) =
          (3 / 2 : ℝ) *
            ∑ z : ZMod (3 ^ (m + 1)), (if z.val % 3 = 0 then f (div3Mod m z) else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      split_ifs <;> ring
    rw [hpull, sum_modThree_filter]
  calc ∑ y : ZMod (3 ^ (m + 1)), B2 d m f y
      = ∑ y : ZMod (3 ^ (m + 1)),
          (if y.val % 3 = 0 then (3 / 4 : ℝ) * f (div3Mod m (4 * y)) else 0) +
        ∑ y : ZMod (3 ^ (m + 1)),
          (if (2 * y - (d : ZMod (3 ^ (m + 1)))).val % 3 = 0
            then (3 / 2 : ℝ) * f (div3Mod m (2 * y - (d : ZMod (3 ^ (m + 1))))) else 0) :=
          Finset.sum_add_distrib
    _ = (9 / 4 : ℝ) * ∑ x : ZMod (3 ^ m), f x := by
          rw [hsum1, hsum2]; ring

private lemma sum_B3Syr_eq (d : ℤ) (m : ℕ) (f : ZMod (3 ^ m) → ℝ) :
    ∑ y : ZMod (3 ^ (m + 1)), B3Syr d m f y = (9 / 4 : ℝ) * ∑ x : ZMod (3 ^ m), f x := by
  have h4 := zmod_mul_inv_of_not_dvd_three (m + 1) (d := 4) (by decide)
  have h2 := zmod_mul_inv_of_not_dvd_three (m + 1) (d := 2) (by decide)
  have h4c : ((4 : ℤ) : ZMod (3 ^ (m + 1))) = 4 := by norm_num
  have h2c : ((2 : ℤ) : ZMod (3 ^ (m + 1))) = 2 := by norm_num
  rw [h4c] at h4
  rw [h2c] at h2
  have hsum1 :
      ∑ y : ZMod (3 ^ (m + 1)),
          (if (2 * y - (d : ZMod (3 ^ (m + 1)))).val % 3 = 0
            then (3 / 2 : ℝ) * f (div3Mod m (2 * y - (d : ZMod (3 ^ (m + 1))))) else 0) =
        (3 / 2 : ℝ) * ∑ x : ZMod (3 ^ m), f x := by
    rw [Fintype.sum_equiv (affineMulEquiv 2 ((2 : ZMod (3 ^ (m + 1)))⁻¹)
        (-(d : ZMod (3 ^ (m + 1)))) h2)
      (fun y => if (2 * y - (d : ZMod (3 ^ (m + 1)))).val % 3 = 0
        then (3 / 2 : ℝ) * f (div3Mod m (2 * y - (d : ZMod (3 ^ (m + 1))))) else 0)
      (fun z => if z.val % 3 = 0 then (3 / 2 : ℝ) * f (div3Mod m z) else 0)
      (fun y => by simp [affineMulEquiv, sub_eq_add_neg])]
    have hpull :
        ∑ z : ZMod (3 ^ (m + 1)),
            (if z.val % 3 = 0 then (3 / 2 : ℝ) * f (div3Mod m z) else 0) =
          (3 / 2 : ℝ) *
            ∑ z : ZMod (3 ^ (m + 1)), (if z.val % 3 = 0 then f (div3Mod m z) else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      split_ifs <;> ring
    rw [hpull, sum_modThree_filter]
  have hsum2 :
      ∑ y : ZMod (3 ^ (m + 1)),
          (if (4 * y - (d : ZMod (3 ^ (m + 1)))).val % 3 = 0
            then (3 / 4 : ℝ) * f (div3Mod m (4 * y - (d : ZMod (3 ^ (m + 1))))) else 0) =
        (3 / 4 : ℝ) * ∑ x : ZMod (3 ^ m), f x := by
    rw [Fintype.sum_equiv (affineMulEquiv 4 ((4 : ZMod (3 ^ (m + 1)))⁻¹)
        (-(d : ZMod (3 ^ (m + 1)))) h4)
      (fun y => if (4 * y - (d : ZMod (3 ^ (m + 1)))).val % 3 = 0
        then (3 / 4 : ℝ) * f (div3Mod m (4 * y - (d : ZMod (3 ^ (m + 1))))) else 0)
      (fun z => if z.val % 3 = 0 then (3 / 4 : ℝ) * f (div3Mod m z) else 0)
      (fun y => by simp [affineMulEquiv, sub_eq_add_neg])]
    have hpull :
        ∑ z : ZMod (3 ^ (m + 1)),
            (if z.val % 3 = 0 then (3 / 4 : ℝ) * f (div3Mod m z) else 0) =
          (3 / 4 : ℝ) *
            ∑ z : ZMod (3 ^ (m + 1)), (if z.val % 3 = 0 then f (div3Mod m z) else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      split_ifs <;> ring
    rw [hpull, sum_modThree_filter]
  calc ∑ y : ZMod (3 ^ (m + 1)), B3Syr d m f y
      = ∑ y : ZMod (3 ^ (m + 1)),
          (if (2 * y - (d : ZMod (3 ^ (m + 1)))).val % 3 = 0
            then (3 / 2 : ℝ) * f (div3Mod m (2 * y - (d : ZMod (3 ^ (m + 1))))) else 0) +
        ∑ y : ZMod (3 ^ (m + 1)),
          (if (4 * y - (d : ZMod (3 ^ (m + 1)))).val % 3 = 0
            then (3 / 4 : ℝ) * f (div3Mod m (4 * y - (d : ZMod (3 ^ (m + 1))))) else 0) :=
          Finset.sum_add_distrib
    _ = (9 / 4 : ℝ) * ∑ x : ZMod (3 ^ m), f x := by
          rw [hsum1, hsum2]; ring

/-- Both `K₂^{(d)}` and `K₃^{(d)}` preserve unit average (`∑_{ZMod 3^(m+1)} = 3 ∑_{ZMod 3^m}`). -/
theorem K2_sum (d : ℤ) (m : ℕ) (f : ZMod (3 ^ m) → ℝ) :
    ∑ y : ZMod (3 ^ (m + 1)), K2 d m f y = 3 * ∑ x : ZMod (3 ^ m), f x := by
  unfold K2
  rw [orbitNeumann_sum (sigma2 d m) (pow_pos (by decide) _) (sigma2_iterate_period d m), sum_B2_eq]
  ring

theorem K3Syr_sum (d : ℤ) (m : ℕ) (f : ZMod (3 ^ m) → ℝ) :
    ∑ y : ZMod (3 ^ (m + 1)), K3Syr d m f y = 3 * ∑ x : ZMod (3 ^ m), f x := by
  unfold K3Syr
  rw [orbitNeumann_sum (sigma3 m) (pow_pos (by decide) _) (sigma3_iterate_period m), sum_B3Syr_eq]
  ring

private lemma B2_dilation_eq (m : ℕ) {d : ℤ} (hd : d % 3 ≠ 0) (f : ZMod (3 ^ m) → ℝ)
    (y : ZMod (3 ^ (m + 1))) :
    B2 d m f y = B2 1 m (dilateInv m d f) ((d : ZMod (3 ^ (m + 1)))⁻¹ * y) := by
  set u₁ : ZMod (3 ^ (m + 1)) := (d : ZMod (3 ^ (m + 1)))
  set u₀ : ZMod (3 ^ m) := (d : ZMod (3 ^ m))
  have hu1 : u₁⁻¹ * u₁ = 1 := zmod_inv_mul_of_not_dvd_three (m + 1) hd
  have hu0 : u₀ * u₀⁻¹ = 1 := zmod_mul_inv_of_not_dvd_three m hd
  have hproj : projThree m u₁⁻¹ = u₀⁻¹ := by
    have hp := congrArg (· * u₀⁻¹) (show projThree m u₁⁻¹ * u₀ = 1 by
      calc projThree m u₁⁻¹ * u₀
          = projThree m u₁⁻¹ * projThree m u₁ := by simp [u₁, u₀]
        _ = projThree m (u₁⁻¹ * u₁) := by rw [← map_mul]
        _ = 1 := by rw [hu1, map_one])
    calc projThree m u₁⁻¹
        = projThree m u₁⁻¹ * (u₀ * u₀⁻¹) := by rw [hu0, mul_one]
      _ = (projThree m u₁⁻¹ * u₀) * u₀⁻¹ := by ring
      _ = u₀⁻¹ := by rw [show projThree m u₁⁻¹ * u₀ = 1 by
        calc projThree m u₁⁻¹ * u₀
            = projThree m u₁⁻¹ * projThree m u₁ := by simp [u₁, u₀]
          _ = projThree m (u₁⁻¹ * u₁) := by rw [← map_mul]
          _ = 1 := by rw [hu1, map_one], one_mul]
  have hconj1 : ∀ z : ZMod (3 ^ (m + 1)),
      (u₁⁻¹ * z).val % 3 = 0 ↔ z.val % 3 = 0 :=
    div3Mod_unit_mul_iff m u₁⁻¹ u₁ hu1
  have hconj2 : ∀ z : ZMod (3 ^ (m + 1)), z.val % 3 = 0 →
      dilateInv m d f (div3Mod m (u₁⁻¹ * z)) = f (div3Mod m z) := by
    intro z hz
    have hm := (div3Mod_mul_left m u₁⁻¹ z hz).2
    unfold dilateInv
    rw [hm, hproj, ← mul_assoc]
    change f ((u₀ * u₀⁻¹) * div3Mod m z) = f (div3Mod m z)
    rw [hu0, one_mul]
  have h4eq : 4 * (u₁⁻¹ * y) = u₁⁻¹ * (4 * y) := by ring
  have h2eq : 2 * (u₁⁻¹ * y) - ((1 : ℤ) : ZMod (3 ^ (m + 1))) = u₁⁻¹ * (2 * y - u₁) := by
    calc 2 * (u₁⁻¹ * y) - ((1 : ℤ) : ZMod (3 ^ (m + 1)))
        = 2 * (u₁⁻¹ * y) - u₁⁻¹ * u₁ := by simp [hu1]
      _ = u₁⁻¹ * (2 * y - u₁) := by ring
  unfold B2
  congr 1
  · simp_rw [hconj1 y]
    split_ifs with hy
    · have h4z : (4 * y).val % 3 = 0 := (div3Mod_mul_left m 4 y hy).1
      rw [h4eq, hconj2 (4 * y) h4z]
    · rfl
  · rw [h2eq]
    simp_rw [hconj1 (2 * y - u₁)]
    split_ifs with h2y
    · rw [hconj2 (2 * y - u₁) h2y]
    · rfl

private lemma B3Syr_dilation_eq (m : ℕ) {d : ℤ} (hd : d % 3 ≠ 0) (f : ZMod (3 ^ m) → ℝ)
    (y : ZMod (3 ^ (m + 1))) :
    B3Syr d m f y = B3Syr 1 m (dilateInv m d f) ((d : ZMod (3 ^ (m + 1)))⁻¹ * y) := by
  set u₁ : ZMod (3 ^ (m + 1)) := (d : ZMod (3 ^ (m + 1)))
  set u₀ : ZMod (3 ^ m) := (d : ZMod (3 ^ m))
  have hu1 : u₁⁻¹ * u₁ = 1 := zmod_inv_mul_of_not_dvd_three (m + 1) hd
  have hu0 : u₀ * u₀⁻¹ = 1 := zmod_mul_inv_of_not_dvd_three m hd
  have hproj : projThree m u₁⁻¹ = u₀⁻¹ := by
    have hmul : projThree m u₁⁻¹ * u₀ = 1 := by
      calc projThree m u₁⁻¹ * u₀
          = projThree m u₁⁻¹ * projThree m u₁ := by simp [u₁, u₀]
        _ = projThree m (u₁⁻¹ * u₁) := by rw [← map_mul]
        _ = 1 := by rw [hu1, map_one]
    calc projThree m u₁⁻¹
        = projThree m u₁⁻¹ * (u₀ * u₀⁻¹) := by rw [hu0, mul_one]
      _ = (projThree m u₁⁻¹ * u₀) * u₀⁻¹ := by ring
      _ = u₀⁻¹ := by rw [hmul, one_mul]
  have hconj1 : ∀ z : ZMod (3 ^ (m + 1)),
      (u₁⁻¹ * z).val % 3 = 0 ↔ z.val % 3 = 0 :=
    div3Mod_unit_mul_iff m u₁⁻¹ u₁ hu1
  have hconj2 : ∀ z : ZMod (3 ^ (m + 1)), z.val % 3 = 0 →
      dilateInv m d f (div3Mod m (u₁⁻¹ * z)) = f (div3Mod m z) := by
    intro z hz
    have hm := (div3Mod_mul_left m u₁⁻¹ z hz).2
    unfold dilateInv
    rw [hm, hproj, ← mul_assoc]
    change f ((u₀ * u₀⁻¹) * div3Mod m z) = f (div3Mod m z)
    rw [hu0, one_mul]
  have h2eq : 2 * (u₁⁻¹ * y) - ((1 : ℤ) : ZMod (3 ^ (m + 1))) = u₁⁻¹ * (2 * y - u₁) := by
    calc 2 * (u₁⁻¹ * y) - ((1 : ℤ) : ZMod (3 ^ (m + 1)))
        = 2 * (u₁⁻¹ * y) - u₁⁻¹ * u₁ := by simp [hu1]
      _ = u₁⁻¹ * (2 * y - u₁) := by ring
  have h4eq : 4 * (u₁⁻¹ * y) - ((1 : ℤ) : ZMod (3 ^ (m + 1))) = u₁⁻¹ * (4 * y - u₁) := by
    calc 4 * (u₁⁻¹ * y) - ((1 : ℤ) : ZMod (3 ^ (m + 1)))
        = 4 * (u₁⁻¹ * y) - u₁⁻¹ * u₁ := by simp [hu1]
      _ = u₁⁻¹ * (4 * y - u₁) := by ring
  unfold B3Syr
  congr 1
  · rw [h2eq]
    simp_rw [hconj1 (2 * y - u₁)]
    split_ifs with h2y
    · rw [hconj2 (2 * y - u₁) h2y]
    · rfl
  · rw [h4eq]
    simp_rw [hconj1 (4 * y - u₁)]
    split_ifs with h4y
    · rw [hconj2 (4 * y - u₁) h4y]
    · rfl

/-- **Exact `ℤ₃`-Dilation Conjugacy for `K₂^{(d)}` (`[DE3]` / `[DE4]`)**:
for any `3 ∤ d`, `K₂^{(d)} = D_d ∘ K₂^{(+)} ∘ D_d⁻¹` identically on `ZMod (3^m) → ℝ`. -/
theorem k2_dilation_conjugacy (m : ℕ) {d : ℤ} (hd : d % 3 ≠ 0) (f : ZMod (3 ^ m) → ℝ) :
    K2 d m f = dilate (m + 1) d (K2 1 m (dilateInv m d f)) := by
  funext y
  unfold K2 dilate
  refine orbitNeumann_comp (sigma2 d m) (sigma2 1 m) (fun z => (d : ZMod (3 ^ (m + 1)))⁻¹ * z)
    (3 ^ (m + 1)) (B2 d m f) (B2 1 m (dilateInv m d f)) (fun z => ?_) (B2_dilation_eq m hd f) y
  have hu := zmod_inv_mul_of_not_dvd_three (m + 1) hd
  calc (d : ZMod (3 ^ (m + 1)))⁻¹ * sigma2 d m z
      = (d : ZMod (3 ^ (m + 1)))⁻¹ * (4 * z + 2 * (d : ZMod (3 ^ (m + 1)))) := rfl
    _ = 4 * ((d : ZMod (3 ^ (m + 1)))⁻¹ * z) +
          2 * ((d : ZMod (3 ^ (m + 1)))⁻¹ * (d : ZMod (3 ^ (m + 1)))) := by ring
    _ = 4 * ((d : ZMod (3 ^ (m + 1)))⁻¹ * z) + 2 * ((1 : ℤ) : ZMod (3 ^ (m + 1))) := by
          rw [hu]; simp
    _ = sigma2 1 m ((d : ZMod (3 ^ (m + 1)))⁻¹ * z) := rfl

/-- **Exact `3x - 1` Unitary Reflection Theorem (`K₂^{(-)} = R K₂ R`, `[DC3]`)**:
`K₂^{(-)} f = R_{m+1} (K₂^{(+)} (R_m f))` identically at every `3`-adic level `m`. -/
theorem k2_minus_eq_conj_k2_plus (m : ℕ) (f : ZMod (3 ^ m) → ℝ) :
    K2Minus m f = R (m + 1) (K2Plus m (R m f)) := by
  unfold K2Minus K2Plus
  rw [R_eq_dilate_neg_one (m + 1), R_eq_dilateInv_neg_one m]
  exact k2_dilation_conjugacy m (d := -1) (by decide) f

theorem k2_minus_apply_neg (m : ℕ) (f : ZMod (3 ^ m) → ℝ) (y : ZMod (3 ^ (m + 1))) :
    K2Minus m (R m f) (-y) = K2Plus m f y := by
  rw [k2_minus_eq_conj_k2_plus m (R m f), R_involutive]
  simp [R]

/-- **Exact `ℤ₃`-Dilation Conjugacy for `K₃^{(d)}` (`K_{3,d} = D_d K_{3,1} D_d⁻¹`, `[DE4]`)**:
for every `3 ∤ d`, the `3x + d` Syracuse operator `K₃^{(d)}` is unitarily conjugate to `K₃^{(1)}`
via exact `ℤ₃`-dilation `D_d`. -/
theorem k3_dilation_conjugacy (m : ℕ) {d : ℤ} (hd : d % 3 ≠ 0) (f : ZMod (3 ^ m) → ℝ) :
    K3Syr d m f = dilate (m + 1) d (K3Syr 1 m (dilateInv m d f)) := by
  funext y
  unfold K3Syr dilate
  refine orbitNeumann_comp (sigma3 m) (sigma3 m) (fun z => (d : ZMod (3 ^ (m + 1)))⁻¹ * z)
    (3 ^ (m + 1)) (B3Syr d m f) (B3Syr 1 m (dilateInv m d f)) (fun z => ?_)
    (B3Syr_dilation_eq m hd f) y
  unfold sigma3
  ring

theorem k3_dilation_conjugacy_nat (m : ℕ) {d : ℕ} (hd : Nat.Coprime d 3) (f : ZMod (3 ^ m) → ℝ) :
    K3Syr (d : ℤ) m f = dilate (m + 1) d (K3Syr 1 m (dilateInv m d f)) := by
  refine k3_dilation_conjugacy m (d := (d : ℤ)) ?_ f
  intro h
  have hdvd3 : 3 ∣ d := by omega
  have hgcd : 3 ∣ Nat.gcd d 3 := Nat.dvd_gcd hdvd3 (dvd_refl 3)
  rw [hd] at hgcd
  omega

/-- Iterated level-`m` `3x + d` pair-shift conditional density `h_m^{(2, d)}` initialized at `h₀ ≡ 1`. -/
noncomputable def h2Seq (d : ℤ) : (m : ℕ) → ZMod (3 ^ m) → ℝ
  | 0 => fun _ => 1
  | m + 1 => K2 d m (h2Seq d m)

/-- Iterated level-`m` `3x + 1` pair-shift conditional density `h_m^{(+)}`. -/
noncomputable abbrev h2PlusSeq := h2Seq 1

/-- Iterated level-`m` `3x - 1` pair-shift conditional density `h_m^{(-)}`. -/
noncomputable abbrev h2MinusSeq := h2Seq (-1)

/-- Iterated level-`m` `3x + d` Syracuse conditional density `h_m^{(3, d)}` initialized at `h₀ ≡ 1`. -/
noncomputable def h3Seq (d : ℤ) : (m : ℕ) → ZMod (3 ^ m) → ℝ
  | 0 => fun _ => 1
  | m + 1 => K3Syr d m (h3Seq d m)

theorem h2Seq_dilation (d : ℤ) (hd : d % 3 ≠ 0) (m : ℕ) :
    h2Seq d m = dilate m d (h2Seq 1 m) := by
  induction m with
  | zero =>
    funext x
    simp [h2Seq, dilate]
  | succ m ih =>
    change K2 d m (h2Seq d m) = dilate (m + 1) d (K2 1 m (h2Seq 1 m))
    rw [k2_dilation_conjugacy m hd, ih, dilateInv_dilate m hd]

theorem h2MinusSeq_eq_reflect (m : ℕ) :
    h2MinusSeq m = R m (h2PlusSeq m) := by
  unfold h2MinusSeq h2PlusSeq
  rw [h2Seq_dilation (-1) (by decide) m, R_eq_dilate_neg_one]

theorem h2MinusSeq_apply_neg (m : ℕ) (x : ZMod (3 ^ m)) :
    h2MinusSeq m (-x) = h2PlusSeq m x := by
  rw [h2MinusSeq_eq_reflect m]
  simp [R]

theorem h3Seq_dilation (d : ℤ) (hd : d % 3 ≠ 0) (m : ℕ) :
    h3Seq d m = dilate m d (h3Seq 1 m) := by
  induction m with
  | zero =>
    funext x
    simp [h3Seq, dilate]
  | succ m ih =>
    change K3Syr d m (h3Seq d m) = dilate (m + 1) d (K3Syr 1 m (h3Seq 1 m))
    rw [k3_dilation_conjugacy m hd, ih, dilateInv_dilate m hd]

theorem h3Seq_apply_mul (d : ℤ) (hd : d % 3 ≠ 0) (m : ℕ) (x : ZMod (3 ^ m)) :
    h3Seq d m ((d : ZMod (3 ^ m)) * x) = h3Seq 1 m x := by
  rw [h3Seq_dilation d hd m]
  unfold dilate
  rw [← mul_assoc, zmod_inv_mul_of_not_dvd_three m hd, one_mul]

theorem h2MinusSeq_l2NormSq_eq (m : ℕ) :
    l2NormSq m (h2MinusSeq m) = l2NormSq m (h2PlusSeq m) := by
  rw [h2MinusSeq_eq_reflect, R_l2NormSq]

theorem h3Seq_l2NormSq_eq (d : ℤ) (hd : d % 3 ≠ 0) (m : ℕ) :
    l2NormSq m (h3Seq d m) = l2NormSq m (h3Seq 1 m) := by
  rw [h3Seq_dilation d hd m, dilate_l2NormSq m hd]

theorem h2Seq_nonneg (d : ℤ) (m : ℕ) (x : ZMod (3 ^ m)) :
    0 ≤ h2Seq d m x := by
  induction m with
  | zero => simp [h2Seq]
  | succ m ih => exact K2_nonneg d m (h2Seq d m) ih x

theorem h3Seq_nonneg (d : ℤ) (m : ℕ) (x : ZMod (3 ^ m)) :
    0 ≤ h3Seq d m x := by
  induction m with
  | zero => simp [h3Seq]
  | succ m ih => exact K3Syr_nonneg d m (h3Seq d m) ih x

theorem h2Seq_sum_eq (d : ℤ) (m : ℕ) :
    ∑ x : ZMod (3 ^ m), h2Seq d m x = (3 : ℝ) ^ m := by
  induction m with
  | zero => simp [h2Seq]
  | succ m ih =>
    change ∑ y : ZMod (3 ^ (m + 1)), K2 d m (h2Seq d m) y = (3 : ℝ) ^ (m + 1)
    rw [K2_sum, ih, pow_succ']

theorem h3Seq_sum_eq (d : ℤ) (m : ℕ) :
    ∑ x : ZMod (3 ^ m), h3Seq d m x = (3 : ℝ) ^ m := by
  induction m with
  | zero => simp [h3Seq]
  | succ m ih =>
    change ∑ y : ZMod (3 ^ (m + 1)), K3Syr d m (h3Seq d m) y = (3 : ℝ) ^ (m + 1)
    rw [K3Syr_sum, ih, pow_succ']

theorem h2Seq_mean_one (d : ℤ) (m : ℕ) :
    (1 / (3 : ℝ) ^ m) * ∑ x : ZMod (3 ^ m), h2Seq d m x = 1 := by
  rw [h2Seq_sum_eq]
  have hne : (3 : ℝ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
  field_simp [hne]

theorem h3Seq_mean_one (d : ℤ) (m : ℕ) :
    (1 / (3 : ℝ) ^ m) * ∑ x : ZMod (3 ^ m), h3Seq d m x = 1 := by
  rw [h3Seq_sum_eq]
  have hne : (3 : ℝ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
  field_simp [hne]

end TransferConjugacy

/-!
===============================================================================
SECTION 4: MASTER CAPSTONE THEOREM
===============================================================================
-/

section MasterTheorem

/-- **Master Capstone (`[DG3]` + `[DH2]` + `[DE1]` + `[DG2]` + `[DC3]` + `[DE4]`)**:
1. Exact one-step collision characterization (`compStep u = compStep v ↔ GateMinus u v ∨ GatePlus u v`)
   and universal first-gate passage (`coalesce_passes_through_gate`).
2. Direct `1`-step feeders `F_- → G_-`, `F_+ → G_+`, minimal `G_+` family `512m + 368`, and
   asymptotic pair-coalescence lower natural densities `≥ 1/4` (`< 5` steps) and `> 3/8` (`< 15` steps).
3. Exact `ℤ[1/3]/ℤ` functional equation `c_{m+1}(2q) - (1/2)c_{m+1}(q) = (1/2)e(-q)c_m(3q)`,
   `L`-step telescoping convolution law, `syrPeriod` exact recovery, and peak-ray recurrence.
4. Exact `3x - 1` unitary reflection `K₂^{(-)} = R K₂ R` and exact `ℤ₃`-dilation conjugacy
   `K_{3,d} = D_d K_{3,1} D_d⁻¹` (`3 ∤ d`) with `L²` norm and unit-mean invariance across all
   levels `m`. -/
theorem pair_coalescence_gates_and_fourier_transfer_master :
    (∀ {u v : ℕ}, u ≠ v → (compStep u = compStep v ↔ IsCoalescenceGate u v)) ∧
    (∀ {n u v : ℕ}, u ≠ v → compIter n u = compIter n v →
      ∃ r : ℕ, r < n ∧ IsCoalescenceGate (compIter r u) (compIter r v) ∧
        compIter (r + 1) u = compIter (r + 1) v ∧
        (∀ j : ℕ, j ≤ r → compIter j u ≠ compIter j v)) ∧
    (∀ {x : ℕ}, x % 4 = 2 →
      GateMinus (compStep x) (compStep (3 * x + 2)) ∧
        compIter 2 x = compIter 2 (3 * x + 2)) ∧
    (∀ m : ℕ,
      GatePlus (compIter 8 (512 * m + 368)) (compIter 8 (512 * m + 369)) ∧
        compIter 9 (512 * m + 368) = compIter 9 (512 * m + 369)) ∧
    ((1 / 4 : ℝ) ≤
      lowerNatDensity (fun n : ℕ =>
        ∃ r : ℕ, r < 5 ∧ GateMinus (compIter r n) (compIter r (n + 1)) ∧
          compIter (r + 1) n = compIter (r + 1) (n + 1))) ∧
    ((3 / 8 : ℝ) <
      lowerNatDensity (fun n : ℕ =>
        ∃ r : ℕ, r < 15 ∧ IsCoalescenceGate (compIter r n) (compIter r (n + 1)) ∧
          compIter (r + 1) n = compIter (r + 1) (n + 1) ∧
          (∀ j : ℕ, j ≤ r → compIter j n ≠ compIter j (n + 1)))) ∧
    (∀ (m : ℕ) (ξ : ZMod (3 ^ (m + 1))),
      cSyr (m + 1) (2 * ξ) - (1 / 2 : ℂ) * cSyr (m + 1) ξ =
        (1 / 2 : ℂ) * e3 (m + 1) (-ξ) * cSyr m (projThree m ξ)) ∧
    (∀ (m L : ℕ) (ξ : ZMod (3 ^ (m + 1))),
      (2 : ℂ) ^ L * cSyr (m + 1) ((2 : ZMod (3 ^ (m + 1))) ^ L * ξ) - cSyr (m + 1) ξ =
        ∑ j ∈ Finset.range L,
          (2 : ℂ) ^ j * e3 (m + 1) (-((2 : ZMod (3 ^ (m + 1))) ^ j * ξ)) *
            cSyr m (projThree m ((2 : ZMod (3 ^ (m + 1))) ^ j * ξ))) ∧
    (∀ (m : ℕ) (ξ : ZMod (3 ^ (m + 1))),
      ((2 : ℂ) ^ syrPeriod (m + 1) - 1) * cSyr (m + 1) ξ =
        ∑ j ∈ Finset.range (syrPeriod (m + 1)),
          (2 : ℂ) ^ j * e3 (m + 1) (-((2 : ZMod (3 ^ (m + 1))) ^ j * ξ)) *
            cSyr m (projThree m ((2 : ZMod (3 ^ (m + 1))) ^ j * ξ))) ∧
    (∀ (m : ℕ) (f : ZMod (3 ^ m) → ℝ),
      K2Minus m f = R (m + 1) (K2Plus m (R m f))) ∧
    (∀ (m : ℕ) {d : ℤ}, d % 3 ≠ 0 → ∀ (f : ZMod (3 ^ m) → ℝ),
      K3Syr d m f = dilate (m + 1) d (K3Syr 1 m (dilateInv m d f))) ∧
    (∀ (m : ℕ),
      h2MinusSeq m = R m (h2PlusSeq m) ∧
        l2NormSq m (h2MinusSeq m) = l2NormSq m (h2PlusSeq m)) ∧
    (∀ (m : ℕ) {d : ℤ}, d % 3 ≠ 0 →
      h3Seq d m = dilate m d (h3Seq 1 m) ∧
        l2NormSq m (h3Seq d m) = l2NormSq m (h3Seq 1 m) ∧
        (1 / (3 : ℝ) ^ m) * ∑ x : ZMod (3 ^ m), h3Seq d m x = 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u v hne; exact one_step_collision_iff_gate hne
  · intro n u v hne hcol; exact coalesce_passes_through_gate hne hcol
  · intro x hx; exact feeder_minus_to_gate_minus hx
  · exact pair_512m_368_gatePlus
  · exact lowerNatDensity_explicit_gate_pairs_ge_one_fourth
  · exact lowerNatDensity_gate_passage_gt_three_eighths
  · exact cSyr_two_mul_level
  · exact cSyr_two_pow_mul_telescope
  · exact cSyr_full_period_recovery
  · exact k2_minus_eq_conj_k2_plus
  · intro m d hd f; exact k3_dilation_conjugacy m hd f
  · intro m; exact ⟨h2MinusSeq_eq_reflect m, h2MinusSeq_l2NormSq_eq m⟩
  · intro m d hd; exact ⟨h3Seq_dilation d hd m, h3Seq_l2NormSq_eq d hd m, h3Seq_mean_one d m⟩

end MasterTheorem

end PairCoalescenceGatesAndFourierTransferLaw

end
