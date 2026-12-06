module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.Topology.Order.IntermediateValue
public import Collatz.IntegerCollatzAnd3nPlusD
public import Collatz.PadicConjugacyNonDifferentiability
public import Collatz.TwoAdicBitFlipInvolutionAndLocalization
public import Collatz.BitFlipLevelSetTowerThreeAdicPoleBarrierAndGeneralAEmptyTower

/-!
# Phase 25 Pillar 3 Batch 9: `6`-Case Mod-`9` `2.25×` Level-Set Tree Upgrade (`|S_d^+|, |S_d^-| ≥ (2/13) · (13/10)^d ≥ (2/13) · 2^{(3/8) d}`), Exact Reverse-Tree Ruelle Zeta Criticality (`s_*(3) = 2` vs `s_*(a) < 2/3 ∀ a ≥ 5`), & Mersenne-Prime `a`-Adic Sphere vs `5x + 1` Complete `5`-Adic Density

This module establishes three pure-theory Phase 25 Pillar 3 theorems built directly on committed
`HEAD` (zero Krasikov certificates, zero `set_option`, zero `sorry`/`axiom`/`native_decide`):

1. **§1 Simultaneous `2.25×` Exponent Upgrade of BOTH `|S_d^+|` and `|S_d^-|` via the `6`-Case Mod-`9` Collision-Free Deterministic Tree (`[JB3]` + `[JC3B]`)**:
   - Unified `6`-case mod-`9` branching tree `mod9TreeSet u k` with exact `3`-way children
     `{(2^{c_1 + 1} u - 1) / 3, (2^{c_2 + 1} u - 1) / 3, 64 u}` (`c_1, c_2 ∈ {0..5}`),
     lexicographically well-founded on `(k, u.natAbs)`.
   - Exact 10-line acyclicity-based pairwise disjointness of the `3` child subtrees for EVERY
     acyclic node `u` (`∀ m ≥ 1, compIterInt m u ≠ u`) with `(u ≥ 4 ∨ u ≤ -2) ∧ u % 3 ≠ 0`.
   - Exact rational Perron-weight certificate `λ = 13/10 > 2^{3/8}` (`w_A = 100, w_B = 127`,
     all `6` residues `r ∈ {1, 2, 4, 5, 7, 8} mod 9` passing strictly) rooted simultaneously at
     `4 ∈ S_1^+` and `-2 ∈ S_1^-`:
     * `bitFlipLevelSet_pos_and_neg_two_point_two_five_x_upgrade`: unconditionally for ALL `d : ℕ`,
       **`(2 / 13 : ℝ) * (13 / 10 : ℝ) ^ d ≤ ((bitFlipLevelSet d).filter (0 < ·)).card`**,
       **`(2 / 13 : ℝ) * (13 / 10 : ℝ) ^ d ≤ ((bitFlipLevelSet d).filter (· < 0)).card`**, AND
       **`(2 / 13 : ℝ) * (2 : ℝ) ^ ((3 * d : ℝ) / 8)`** lower bounds on BOTH `|S_d^+|` and `|S_d^-|`
       (`2.25×` stronger exponent than Stage 507's `2^{(d-2)/6}` and Batch 8's `2^{d/6}`!).

2. **§2 Exact Reverse-Tree Ruelle Zeta Criticality & Unique-`a = 3` Harmonic-Sum Dichotomy (`[JA3]`++)**:
   - `ruelleZetaMult a s := 2^{-s} / (1 - a^{s - 1} · 2^{-s})` and `ruelleZetaChar a s := 2^{-s} (1 + a^{s - 1})`.
   - `ruelleZeta_at_one_and_deriv`: for EVERY `a > 2`, `ruelleZetaMult a 1 = 1`,
     **`HasDerivAt (ruelleZetaMult a) (Real.log (a / 4)) 1`**, and **`deriv (ruelleZetaMult a) 1 < 0 ↔ a < 4`**
     (unique to `a = 3` among ALL odd integers `a ≥ 3`!).
   - `ruelleZeta_a_eq_three_exact_criticality`: strict convexity of `ruelleZetaChar a` on `ℝ`,
     exact second root **`s_*(3) = 2`** (`ruelleZetaMult 3 2 = 1`), `M_3(s) > 1` on `(0, 1)`,
     `M_3(s) < 1` on `(1, 2)`, and uniqueness of `s = 2` in `ℝ \ {1}`!
   - `ruelleZeta_a_ge_five_unique_subone_root_and_bounds`: for EVERY `a ≥ 5`, unique second root
     `s_* ∈ (0, 1)` with `M_a(s_*) = 1`, `M_a(s) < 1` on `(s_*, 1)` (harmonic/sub-harmonic collapse!),
     universal sharp upper bounds **`s_* < 2 / 3`** and **`s_* < Real.log 2 / Real.log (a / 2)`**,
     plus explicit localizations `1 / 2 < s_*(5) < 2 / 3` and `1 / 3 < s_*(7) < 1 / 2`!

3. **§3 Exact Mersenne-Prime `a`-Adic Sphere vs `5x + 1` Closed Unit Ball & Complete `5`-Adic Density (`[JC3A]`++)**:
   - `mersenne_prime_affPhi_exact_a_adic_sphere`: for EVERY Mersenne prime `a = 2^t - 1` (`t ≥ 2`,
     `Fact (Nat.Prime a)`, covering `3, 7, 31, 127, ...`), `(a : ℤ_[2]) * affPhi a 1 1 = -1` locks
     the exact rational value `q` of `Φ_a(n)` on the constant `a`-adic sphere **`‖(q : ℚ_[a])‖ = (a : ℝ)`**
     for **100% of `n ∈ B_a(1)`**!
   - `five_x_plus_one_affPhi_unit_ball_zero_hitting_and_dense_in_Z5`: sharp dichotomy for `5x + 1`:
     * `(31 : ℤ_[2]) * affPhi 5 1 1 = -3` locks EVERY `n ∈ B_5(1)` inside `ℤ[1/31] ⊂ ℤ_[5]`
       (**`‖(q : ℚ_[5])‖ ≤ 1`**, ZERO `5`-adic pole anywhere on `B_5(1)`!),
     * From the certified seed **`n_0 = 993 ∈ B_5(1)`** (`(affCompStepNat 5)^[24] 993 = 1`,
       `31 * Φ_5(993) = -16786083`), elementary `5`-adic Hensel lifting (`ord_{5^k}(16) = 5^{k-1}`)
       produces an explicit family `n_k = (2 · 16^{m_k} · 993 - 1) / 5 ∈ B_5(1)` hitting
       **`0 < ‖(q_k : ℚ_[5])‖ ≤ (1 / 5 : ℝ) ^ k`** for ALL `k ≥ 1`, AND the `5` explicit families
       `{n_0(m), 2^j · 16^m · 993 : j < 4}` prove **`Φ_5(B_5(1))` is `5`-ADICALLY DENSE IN 100% OF `ℤ_[5]`**!

4. **§4 Master Capstone**:
   - `mod_nine_tree_ruelle_zeta_and_mersenne_vs_five_adic_density_master`.
-/

@[expose] public section

namespace ModNineLevelSetTreeTwoPointTwoFiveXRuelleZetaCriticalityAndMersenneVsFiveAdicDensity

open scoped BigOperators Classical
open TwoAdicBitFlipInvolutionAndLocalization
open BitFlipLevelSetTowerThreeAdicPoleBarrierAndGeneralAEmptyTower

private instance instFactPrimeTwoP3B9 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-!
## §1. Simultaneous `2.25×` Exponent Upgrade of BOTH `|S_d^+|` and `|S_d^-|` via the `6`-Case Mod-`9` Collision-Free Tree (`[JB3]` + `[JC3B]`)
-/

section ModNineCollisionFreeLevelTree

/-- First odd-child doubling shift `c_1(r) ∈ {0..5}` so `2^{c_1} r ≡ 2 (mod 9)` (child `≡ 1 mod 3`). -/
def mod9C1 (r : ℕ) : ℕ :=
  match r % 9 with
  | 1 => 1
  | 2 => 0
  | 4 => 5
  | 5 => 2
  | 7 => 3
  | 8 => 4
  | _ => 0

/-- Second odd-child doubling shift `c_2(r) ∈ {0..5}` so `2^{c_2} r ≡ 8 (mod 9)` (child `≡ 2 mod 3`). -/
def mod9C2 (r : ℕ) : ℕ :=
  match r % 9 with
  | 1 => 3
  | 2 => 2
  | 4 => 1
  | 5 => 4
  | 7 => 5
  | 8 => 0
  | _ => 0

/-- First odd backward child `u ↦ (2^{c_1 + 1} u - 1) / 3` (`≡ 1 mod 3`). -/
def mod9Child1 (u : ℤ) : ℤ :=
  ((2 : ℤ) ^ (mod9C1 (u % 9).toNat + 1) * u - 1) / 3

/-- Second odd backward child `u ↦ (2^{c_2 + 1} u - 1) / 3` (`≡ 2 mod 3`). -/
def mod9Child2 (u : ℤ) : ℤ :=
  ((2 : ℤ) ^ (mod9C2 (u % 9).toNat + 1) * u - 1) / 3

/-- Third backward child `u ↦ 64 * u` (preserving `u mod 9`, level cost `6`). -/
def mod9Child3 (u : ℤ) : ℤ := 64 * u

private theorem mod9Child1_spec {u : ℤ} (_hu : 4 ≤ u ∨ u ≤ -2) (h3 : u % 3 ≠ 0) :
    let c1 := mod9C1 (u % 9).toNat
    let y := mod9Child1 u
    c1 ≤ 5 ∧
    3 * y + 1 = (2 : ℤ) ^ (c1 + 1) * u ∧
    y % 2 = 1 ∧ y % 3 = 1 ∧
    (4 ≤ u → 4 ≤ y) ∧ (u ≤ -2 → y ≤ -2) ∧
    (c1 = 0 → y.natAbs < u.natAbs) := by
  dsimp only
  have hmod9 : u % 9 = 1 ∨ u % 9 = 2 ∨ u % 9 = 4 ∨ u % 9 = 5 ∨ u % 9 = 7 ∨ u % 9 = 8 := by omega
  rcases hmod9 with h | h | h | h | h | h <;>
    simp only [mod9Child1, mod9C1, h] <;> norm_num <;> omega

private theorem mod9Child2_spec {u : ℤ} (hu : 4 ≤ u ∨ u ≤ -2) (h3 : u % 3 ≠ 0) :
    let c2 := mod9C2 (u % 9).toNat
    let y := mod9Child2 u
    c2 ≤ 5 ∧
    3 * y + 1 = (2 : ℤ) ^ (c2 + 1) * u ∧
    y % 2 = 1 ∧ y % 3 = 2 ∧
    (4 ≤ u → 4 ≤ y) ∧ (u ≤ -2 → y ≤ -2) ∧
    (c2 = 0 → y.natAbs < u.natAbs) := by
  dsimp only
  have hmod9 : u % 9 = 1 ∨ u % 9 = 2 ∨ u % 9 = 4 ∨ u % 9 = 5 ∨ u % 9 = 7 ∨ u % 9 = 8 := by omega
  rcases hmod9 with h | h | h | h | h | h <;>
    simp only [mod9Child2, mod9C2, h] <;> norm_num <;> omega

/-- Finite collision-free `6`-case mod-`9` backward subtree rooted at `u` within `S_d`-level budget `k`. -/
def mod9TreeSet (u : ℤ) (k : ℕ) : Finset ℤ :=
  if h : k < 6 ∨ ¬ ((4 ≤ u ∨ u ≤ -2) ∧ u % 3 ≠ 0) then
    {u}
  else
    mod9TreeSet (mod9Child1 u) (k - mod9C1 (u % 9).toNat) ∪
      mod9TreeSet (mod9Child2 u) (k - mod9C2 (u % 9).toNat) ∪
      mod9TreeSet (mod9Child3 u) (k - 6)
termination_by (k, u.natAbs)
decreasing_by
  · by_cases hc : mod9C1 (u % 9).toNat = 0
    · rw [hc, Nat.sub_zero]
      apply Prod.Lex.right
      have h3 : u % 3 ≠ 0 := by tauto
      have hmod9 : u % 9 = 1 ∨ u % 9 = 2 ∨ u % 9 = 4 ∨ u % 9 = 5 ∨ u % 9 = 7 ∨ u % 9 = 8 := by omega
      have hm2 : u % 9 = 2 := by
        rcases hmod9 with hm | hm | hm | hm | hm | hm
        · simp only [mod9C1, hm] at hc; norm_num at hc
        · exact hm
        · simp only [mod9C1, hm] at hc; norm_num at hc
        · simp only [mod9C1, hm] at hc; norm_num at hc
        · simp only [mod9C1, hm] at hc; norm_num at hc
        · simp only [mod9C1, hm] at hc; norm_num at hc
      simp only [mod9Child1, mod9C1, hm2]; norm_num; omega
    · exact Prod.Lex.left _ _ (by omega)
  · by_cases hc : mod9C2 (u % 9).toNat = 0
    · rw [hc, Nat.sub_zero]
      apply Prod.Lex.right
      have hu : 4 ≤ u ∨ u ≤ -2 := by tauto
      have h3 : u % 3 ≠ 0 := by tauto
      have hmod9 : u % 9 = 1 ∨ u % 9 = 2 ∨ u % 9 = 4 ∨ u % 9 = 5 ∨ u % 9 = 7 ∨ u % 9 = 8 := by omega
      have hm8 : u % 9 = 8 := by
        rcases hmod9 with hm | hm | hm | hm | hm | hm
        · simp only [mod9C2, hm] at hc; norm_num at hc
        · simp only [mod9C2, hm] at hc; norm_num at hc
        · simp only [mod9C2, hm] at hc; norm_num at hc
        · simp only [mod9C2, hm] at hc; norm_num at hc
        · simp only [mod9C2, hm] at hc; norm_num at hc
        · exact hm
      simp only [mod9Child2, mod9C2, hm8]; norm_num; omega
    · exact Prod.Lex.left _ _ (by omega)
  · exact Prod.Lex.left _ _ (by omega)

private theorem compIterInt_add_b9 (a b : ℕ) (x : ℤ) :
    compIterInt (a + b) x = compIterInt a (compIterInt b x) :=
  Function.iterate_add_apply compStepInt a b x

private theorem compStepInt_two_mul_b9 (x : ℤ) :
    compStepInt (2 * x) = x := by
  unfold compStepInt
  have hev : (2 * x) % 2 = 0 := by omega
  simp only [hev, ↓reduceIte]
  omega

private theorem compIterInt_two_pow_mul_b9 (t : ℕ) (u : ℤ) :
    ∀ j ≤ t, compIterInt j ((2 : ℤ) ^ t * u) = (2 : ℤ) ^ (t - j) * u := by
  intro j
  induction j with
  | zero => intro _; simp [compIterInt]
  | succ j ih =>
    intro hj
    have hstep : compIterInt (j + 1) ((2 : ℤ) ^ t * u) =
        compStepInt (compIterInt j ((2 : ℤ) ^ t * u)) :=
      Function.iterate_succ_apply' compStepInt j _
    rw [hstep, ih (by omega)]
    have hpow : (2 : ℤ) ^ (t - j) * u = 2 * ((2 : ℤ) ^ (t - (j + 1)) * u) := by
      have : t - j = (t - (j + 1)) + 1 := by omega
      rw [this, pow_succ']; ring
    rw [hpow, compStepInt_two_mul_b9]

private theorem compIterInt_odd_child_b9 {c : ℕ} {u y : ℤ}
    (hy_odd : y % 2 = 1) (h3y : 3 * y + 1 = (2 : ℤ) ^ (c + 1) * u) :
    compIterInt (c + 1) y = u ∧
    ∀ t : ℕ, 1 ≤ t → t ≤ c → (compIterInt t y) % 2 = 0 := by
  have h1 : compStepInt y = (2 : ℤ) ^ c * u := by
    unfold compStepInt
    have hne : y % 2 ≠ 0 := by omega
    simp only [hne, ↓reduceIte]
    have h2p : (2 : ℤ) ^ (c + 1) = 2 * (2 : ℤ) ^ c := by rw [pow_succ']
    rw [h2p, mul_assoc] at h3y
    omega
  have hwalk : ∀ t : ℕ, 1 ≤ t → t ≤ c + 1 →
      compIterInt t y = (2 : ℤ) ^ (c + 1 - t) * u := by
    intro t ht1 htc
    have hsplit : t = (t - 1) + 1 := by omega
    rw [hsplit, compIterInt_add_b9]
    have hstep1 : compIterInt 1 y = (2 : ℤ) ^ c * u := by
      simpa [compIterInt] using h1
    rw [hstep1, compIterInt_two_pow_mul_b9 c u (t - 1) (by omega)]
    congr 2; omega
  refine ⟨?_, ?_⟩
  · have h := hwalk (c + 1) (by omega) le_rfl
    simpa using h
  · intro t ht1 htc
    rw [hwalk t ht1 (by omega)]
    have hpos : 1 ≤ c + 1 - t := by omega
    have h2p : (2 : ℤ) ^ (c + 1 - t) = 2 * (2 : ℤ) ^ (c - t) := by
      have : c + 1 - t = (c - t) + 1 := by omega
      rw [this, pow_succ']
    rw [h2p, mul_assoc]; omega

private theorem acyclic_of_reaches_b9 {x u : ℤ} {d : ℕ}
    (hreach : compIterInt d x = u) (hacyc : ∀ m : ℕ, 1 ≤ m → compIterInt m u ≠ u) :
    ∀ m : ℕ, 1 ≤ m → compIterInt m x ≠ x := by
  intro m hm hcyc
  apply hacyc m hm
  calc compIterInt m u = compIterInt m (compIterInt d x) := by rw [hreach]
    _ = compIterInt (m + d) x := (compIterInt_add_b9 m d x).symm
    _ = compIterInt (d + m) x := by rw [add_comm]
    _ = compIterInt d (compIterInt m x) := compIterInt_add_b9 d m x
    _ = compIterInt d x := by rw [hcyc]
    _ = u := hreach

private theorem compIterInt_four_acyclic_b9 : ∀ m : ℕ, 1 ≤ m → compIterInt m 4 ≠ 4 := by
  have h12 : ∀ t : ℕ, compIterInt t 1 = 1 ∨ compIterInt t 1 = 2 := by
    intro t
    induction t with
    | zero => exact Or.inl rfl
    | succ t ih =>
      have hs : compIterInt (t + 1) 1 = compStepInt (compIterInt t 1) :=
        Function.iterate_succ_apply' compStepInt t 1
      rw [hs]
      rcases ih with h | h <;> rw [h]
      · exact Or.inr (by unfold compStepInt; decide)
      · exact Or.inl (by unfold compStepInt; decide)
  intro m hm
  cases m with
  | zero => omega
  | succ m' =>
    cases m' with
    | zero => unfold compIterInt compStepInt; decide
    | succ m'' =>
      have hsplit : m'' + 2 = m'' + 2 := rfl
      have heq : compIterInt (m'' + 2) 4 = compIterInt m'' (compIterInt 2 4) :=
        compIterInt_add_b9 m'' 2 4
      have h24 : compIterInt 2 4 = 1 := by unfold compIterInt compStepInt; decide
      rw [heq, h24]
      rcases h12 m'' with h | h <;> omega

private theorem compIterInt_neg_two_acyclic_b9 : ∀ m : ℕ, 1 ≤ m → compIterInt m (-2) ≠ -2 := by
  have hm1 : ∀ t : ℕ, compIterInt t (-1) = -1 := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      have hs : compIterInt (t + 1) (-1) = compStepInt (compIterInt t (-1)) :=
        Function.iterate_succ_apply' compStepInt t (-1)
      rw [hs, ih]; unfold compStepInt; decide
  intro m hm
  have hsplit : m = (m - 1) + 1 := by omega
  rw [hsplit, compIterInt_add_b9]
  have h1 : compIterInt 1 (-2) = -1 := by unfold compIterInt compStepInt; decide
  rw [h1, hm1]; omega

private theorem bitFlipLevelSet_mono_b9 {d1 d2 : ℕ} (h : d1 ≤ d2) :
    bitFlipLevelSet d1 ⊆ bitFlipLevelSet d2 := by
  intro n hn
  rw [mem_bitFlipLevelSet_iff] at hn ⊢
  rcases hn with ⟨m, hm⟩
  refine ⟨m * (3 : ℤ) ^ (d2 - d1), ?_⟩
  have hpow : (3 : ℤ_[2]) ^ d2 = (3 : ℤ_[2]) ^ (d2 - d1) * (3 : ℤ_[2]) ^ d1 := by
    rw [← pow_add, Nat.sub_add_cancel h]
  rw [hpow, mul_assoc, hm]; push_cast; ring

private theorem bitFlipLevelSet_two_pow_mul_b9 {d : ℕ} {u : ℤ} (hu : u ∈ bitFlipLevelSet d) :
    ∀ r : ℕ, (2 : ℤ) ^ r * u ∈ bitFlipLevelSet (d + r) := by
  intro r
  rw [mem_bitFlipLevelSet_iff] at hu ⊢
  rcases hu with ⟨m0, hm0⟩
  induction r with
  | zero => exact ⟨m0, by simpa using hm0⟩
  | succ r ih =>
    rcases ih with ⟨mr, hmr⟩
    refine ⟨2 * mr - (3 : ℤ) ^ (d + r), ?_⟩
    have hstep := bitFlipInvolution_two_mul ((2 : ℤ_[2]) ^ r * (u : ℤ_[2]))
    have harg : (((2 : ℤ) ^ (r + 1) * u : ℤ) : ℤ_[2]) = 2 * ((2 : ℤ_[2]) ^ r * (u : ℤ_[2])) := by
      push_cast; rw [pow_succ']; ring
    rw [harg, show d + (r + 1) = (d + r) + 1 by omega, pow_succ']
    have hmr' : (3 : ℤ_[2]) ^ (d + r) * bitFlipInvolution ((2 : ℤ_[2]) ^ r * (u : ℤ_[2])) = (mr : ℤ_[2]) := by
      simpa using hmr
    push_cast
    linear_combination (3 : ℤ_[2]) ^ (d + r) * hstep + 2 * hmr'

private theorem bitFlipLevelSet_odd_child_b9 {d c : ℕ} {u y : ℤ}
    (hu : u ∈ bitFlipLevelSet d) (hy_odd : y % 2 = 1) (h3y : 3 * y + 1 = (2 : ℤ) ^ (c + 1) * u) :
    y ∈ bitFlipLevelSet (d + c) := by
  have hw := bitFlipLevelSet_two_pow_mul_b9 hu c
  rw [mem_bitFlipLevelSet_iff] at hw ⊢
  rcases hw with ⟨mc, hmc⟩
  have hyw : y = 2 * (y / 2) + 1 := by omega
  have h3w : 3 * (y / 2) + 2 = (2 : ℤ) ^ c * u := by
    have h2p : (2 : ℤ) ^ (c + 1) = 2 * (2 : ℤ) ^ c := by rw [pow_succ']
    rw [h2p, mul_assoc] at h3y; omega
  have hJy : bitFlipInvolution (y : ℤ_[2]) =
      2 * bitFlipInvolution ((((2 : ℤ) ^ c * u : ℤ) : ℤ_[2])) := by
    have hyP : (y : ℤ_[2]) = 2 * ((y / 2 : ℤ) : ℤ_[2]) + 1 := by exact_mod_cast hyw
    have h3wP : 3 * ((y / 2 : ℤ) : ℤ_[2]) + 2 = (((2 : ℤ) ^ c * u : ℤ) : ℤ_[2]) := by
      exact_mod_cast h3w
    rw [hyP, bitFlipInvolution_two_mul_add_one, h3wP]
  refine ⟨2 * mc, ?_⟩
  rw [hJy]; push_cast at hmc ⊢; linear_combination 2 * hmc

private theorem mod9TreeSet_invariants :
    ∀ (k : ℕ) (u : ℤ),
      (4 ≤ u ∨ u ≤ -2) → u % 3 ≠ 0 →
      (∀ z ∈ mod9TreeSet u k,
        (∃ s : ℕ, compIterInt s z = u) ∧
        (4 ≤ u → 4 ≤ z) ∧
        (u ≤ -2 → z ≤ -2) ∧
        (∀ d : ℕ, u ∈ bitFlipLevelSet d → z ∈ bitFlipLevelSet (d + k))) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ihk =>
    intro u
    induction hm_abs : u.natAbs using Nat.strong_induction_on generalizing u with
    | ind m ihm =>
      subst hm_abs
      intro hu h3
      unfold mod9TreeSet
      by_cases hk : k < 6
      · have hcond : k < 6 ∨ ¬ ((4 ≤ u ∨ u ≤ -2) ∧ u % 3 ≠ 0) := Or.inl hk
        simp only [hcond, ↓reduceDIte, Finset.mem_singleton]
        intro z hz; subst hz
        exact ⟨⟨0, rfl⟩, fun h => h, fun h => h, fun d hd => bitFlipLevelSet_mono_b9 (by omega) hd⟩
      · have hcond : ¬ (k < 6 ∨ ¬ ((4 ≤ u ∨ u ≤ -2) ∧ u % 3 ≠ 0)) := by tauto
        simp only [hcond, ↓reduceDIte, Finset.mem_union]
        have hs1 := mod9Child1_spec hu h3
        have hs2 := mod9Child2_spec hu h3
        have hwalk1 := compIterInt_odd_child_b9 hs1.2.2.1 hs1.2.1
        have hwalk2 := compIterInt_odd_child_b9 hs2.2.2.1 hs2.2.1
        have hwalk3 : compIterInt 6 (mod9Child3 u) = u := by
          have h := compIterInt_two_pow_mul_b9 6 u 6 le_rfl
          simpa [mod9Child3] using h
        have hu1 : 4 ≤ mod9Child1 u ∨ mod9Child1 u ≤ -2 :=
          hu.elim (fun h => Or.inl (hs1.2.2.2.2.1 h)) (fun h => Or.inr (hs1.2.2.2.2.2.1 h))
        have hu2 : 4 ≤ mod9Child2 u ∨ mod9Child2 u ≤ -2 :=
          hu.elim (fun h => Or.inl (hs2.2.2.2.2.1 h)) (fun h => Or.inr (hs2.2.2.2.2.2.1 h))
        have hu3 : 4 ≤ mod9Child3 u ∨ mod9Child3 u ≤ -2 := by
          dsimp only [mod9Child3]; rcases hu with h | h <;> [left; right] <;> omega
        have ih1 : ∀ z ∈ mod9TreeSet (mod9Child1 u) (k - mod9C1 (u % 9).toNat),
            (∃ s : ℕ, compIterInt s z = mod9Child1 u) ∧
            (4 ≤ mod9Child1 u → 4 ≤ z) ∧ (mod9Child1 u ≤ -2 → z ≤ -2) ∧
            (∀ d : ℕ, mod9Child1 u ∈ bitFlipLevelSet d → z ∈ bitFlipLevelSet (d + (k - mod9C1 (u % 9).toNat))) := by
          by_cases hc : mod9C1 (u % 9).toNat = 0
          · rw [hc, Nat.sub_zero]
            exact ihm (mod9Child1 u).natAbs (hs1.2.2.2.2.2.2 hc) (mod9Child1 u) rfl hu1 (by omega)
          · exact ihk (k - mod9C1 (u % 9).toNat) (by omega) (mod9Child1 u) hu1 (by omega)
        have ih2 : ∀ z ∈ mod9TreeSet (mod9Child2 u) (k - mod9C2 (u % 9).toNat),
            (∃ s : ℕ, compIterInt s z = mod9Child2 u) ∧
            (4 ≤ mod9Child2 u → 4 ≤ z) ∧ (mod9Child2 u ≤ -2 → z ≤ -2) ∧
            (∀ d : ℕ, mod9Child2 u ∈ bitFlipLevelSet d → z ∈ bitFlipLevelSet (d + (k - mod9C2 (u % 9).toNat))) := by
          by_cases hc : mod9C2 (u % 9).toNat = 0
          · rw [hc, Nat.sub_zero]
            exact ihm (mod9Child2 u).natAbs (hs2.2.2.2.2.2.2 hc) (mod9Child2 u) rfl hu2 (by omega)
          · exact ihk (k - mod9C2 (u % 9).toNat) (by omega) (mod9Child2 u) hu2 (by omega)
        have ih3 := ihk (k - 6) (by omega) (mod9Child3 u) hu3 (by dsimp only [mod9Child3]; omega)
        intro z hz
        rcases hz with (hz1 | hz2) | hz3
        · obtain ⟨⟨s, hs⟩, hpos, hneg, hmem⟩ := ih1 z hz1
          refine ⟨⟨mod9C1 (u % 9).toNat + 1 + s, ?_⟩, fun h => hpos (hs1.2.2.2.2.1 h),
            fun h => hneg (hs1.2.2.2.2.2.1 h), fun d hd => ?_⟩
          · rw [compIterInt_add_b9, hs, hwalk1.1]
          · have hch := bitFlipLevelSet_odd_child_b9 hd hs1.2.2.1 hs1.2.1
            have hm := hmem (d + mod9C1 (u % 9).toNat) hch
            rwa [show d + mod9C1 (u % 9).toNat + (k - mod9C1 (u % 9).toNat) = d + k by omega] at hm
        · obtain ⟨⟨s, hs⟩, hpos, hneg, hmem⟩ := ih2 z hz2
          refine ⟨⟨mod9C2 (u % 9).toNat + 1 + s, ?_⟩, fun h => hpos (hs2.2.2.2.2.1 h),
            fun h => hneg (hs2.2.2.2.2.2.1 h), fun d hd => ?_⟩
          · rw [compIterInt_add_b9, hs, hwalk2.1]
          · have hch := bitFlipLevelSet_odd_child_b9 hd hs2.2.2.1 hs2.2.1
            have hm := hmem (d + mod9C2 (u % 9).toNat) hch
            rwa [show d + mod9C2 (u % 9).toNat + (k - mod9C2 (u % 9).toNat) = d + k by omega] at hm
        · obtain ⟨⟨s, hs⟩, hpos, hneg, hmem⟩ := ih3 z hz3
          refine ⟨⟨6 + s, ?_⟩, fun h => hpos (by dsimp only [mod9Child3]; omega),
            fun h => hneg (by dsimp only [mod9Child3]; omega), fun d hd => ?_⟩
          · rw [compIterInt_add_b9, hs, hwalk3]
          · have hch : mod9Child3 u ∈ bitFlipLevelSet (d + 6) := by
              simpa [mod9Child3] using bitFlipLevelSet_two_pow_mul_b9 hd 6
            have hm := hmem (d + 6) hch
            rwa [show d + 6 + (k - 6) = d + k by omega] at hm

private theorem mod9TreeSet_children_disjoint {u : ℤ} {k : ℕ}
    (hu : 4 ≤ u ∨ u ≤ -2) (h3 : u % 3 ≠ 0)
    (hacyc : ∀ m : ℕ, 1 ≤ m → compIterInt m u ≠ u) :
    let T1 := mod9TreeSet (mod9Child1 u) (k - mod9C1 (u % 9).toNat)
    let T2 := mod9TreeSet (mod9Child2 u) (k - mod9C2 (u % 9).toNat)
    let T3 := mod9TreeSet (mod9Child3 u) (k - 6)
    Disjoint T1 T2 ∧ Disjoint T1 T3 ∧ Disjoint T2 T3 := by
  dsimp only
  have hs1 := mod9Child1_spec hu h3
  have hs2 := mod9Child2_spec hu h3
  have hwalk1 := compIterInt_odd_child_b9 hs1.2.2.1 hs1.2.1
  have hwalk2 := compIterInt_odd_child_b9 hs2.2.2.1 hs2.2.1
  have hwalk3 : compIterInt 6 (mod9Child3 u) = u := by
    simpa [mod9Child3] using compIterInt_two_pow_mul_b9 6 u 6 le_rfl
  have hwalk3_ev : ∀ t : ℕ, 1 ≤ t → t ≤ 5 → (compIterInt t (mod9Child3 u)) % 2 = 0 := by
    intro t ht1 ht5
    have h := compIterInt_two_pow_mul_b9 6 u t (by omega)
    rw [show mod9Child3 u = (2 : ℤ) ^ 6 * u by dsimp only [mod9Child3]; ring, h]
    have h2p : (2 : ℤ) ^ (6 - t) = 2 * (2 : ℤ) ^ (5 - t) := by
      have : 6 - t = (5 - t) + 1 := by omega
      rw [this, pow_succ']
    rw [h2p, mul_assoc]; omega
  have hu1 : 4 ≤ mod9Child1 u ∨ mod9Child1 u ≤ -2 :=
    hu.elim (fun h => Or.inl (hs1.2.2.2.2.1 h)) (fun h => Or.inr (hs1.2.2.2.2.2.1 h))
  have hu2 : 4 ≤ mod9Child2 u ∨ mod9Child2 u ≤ -2 :=
    hu.elim (fun h => Or.inl (hs2.2.2.2.2.1 h)) (fun h => Or.inr (hs2.2.2.2.2.2.1 h))
  have hu3 : 4 ≤ mod9Child3 u ∨ mod9Child3 u ≤ -2 := by
    dsimp only [mod9Child3]; rcases hu with h | h <;> [left; right] <;> omega
  have hc1_le : mod9C1 (u % 9).toNat ≤ 5 := hs1.1
  have hc2_le : mod9C2 (u % 9).toNat ≤ 5 := hs2.1
  have h1_odd : (mod9Child1 u) % 2 = 1 := hs1.2.2.1
  have h2_odd : (mod9Child2 u) % 2 = 1 := hs2.2.2.1
  have h1_m3 : (mod9Child1 u) % 3 = 1 := hs1.2.2.2.1
  have h2_m3 : (mod9Child2 u) % 3 = 2 := hs2.2.2.2.1
  have h3_m3 : (mod9Child3 u) % 3 ≠ 0 := by dsimp only [mod9Child3]; omega
  have h3_ev : (mod9Child3 u) % 2 = 0 := by dsimp only [mod9Child3]; omega
  clear hs1 hs2
  -- Helper: given two distinct children `(x, dx)` and `(y, dy)` reaching `u` in `dx, dy` steps,
  -- if `z` reaches `x` in `sx` steps and `y` in `sy` steps, then `sx + dx = sy + dy`.
  have htime_eq : ∀ {z x y : ℤ} {sx sy dx dy : ℕ},
      compIterInt sx z = x → compIterInt dx x = u →
      compIterInt sy z = y → compIterInt dy y = u →
      sx + dx = sy + dy := by
    intro z x y sx sy dx dy hzx hxu hzy hyu
    have h1 : compIterInt (dx + sx) z = u := by rw [compIterInt_add_b9, hzx, hxu]
    have h2 : compIterInt (dy + sy) z = u := by rw [compIterInt_add_b9, hzy, hyu]
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hcyc : compIterInt ((dy + sy) - (dx + sx)) u = u := by
        conv_lhs => rw [← h1]
        rw [← compIterInt_add_b9, show (dy + sy) - (dx + sx) + (dx + sx) = dy + sy by omega, h2]
      exact hacyc _ (by omega) hcyc
    · have hcyc : compIterInt ((dx + sx) - (dy + sy)) u = u := by
        conv_lhs => rw [← h2]
        rw [← compIterInt_add_b9, show (dx + sx) - (dy + sy) + (dy + sy) = dx + sx by omega, h1]
      exact hacyc _ (by omega) hcyc
  refine ⟨?_, ?_, ?_⟩
  · -- `Disjoint T1 T2`
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    obtain ⟨⟨s1, hs1z⟩, _, _, _⟩ := mod9TreeSet_invariants _ _ hu1 (by omega) z hz1
    obtain ⟨⟨s2, hs2z⟩, _, _, _⟩ := mod9TreeSet_invariants _ _ hu2 (by omega) z hz2
    have hteq := htime_eq hs1z hwalk1.1 hs2z hwalk2.1
    rcases lt_trichotomy (mod9C1 (u % 9).toNat + 1) (mod9C2 (u % 9).toNat + 1) with hlt | heq | hgt
    · have hstep : mod9Child1 u = compIterInt (s1 - s2) (mod9Child2 u) := by
        rw [← hs1z, ← hs2z, ← compIterInt_add_b9, show s1 - s2 + s2 = s1 by omega]
      have hev := hwalk2.2 (s1 - s2) (by omega) (by omega)
      rw [← hstep] at hev; omega
    · have hs_eq : s1 = s2 := by omega
      have hxy : mod9Child1 u = mod9Child2 u := by rw [← hs1z, ← hs2z, hs_eq]
      rw [hxy] at h1_m3; omega
    · have hstep : mod9Child2 u = compIterInt (s2 - s1) (mod9Child1 u) := by
        rw [← hs2z, ← hs1z, ← compIterInt_add_b9, show s2 - s1 + s1 = s2 by omega]
      have hev := hwalk1.2 (s2 - s1) (by omega) (by omega)
      rw [← hstep] at hev; omega
  · -- `Disjoint T1 T3`
    rw [Finset.disjoint_left]
    intro z hz1 hz3
    obtain ⟨⟨s1, hs1z⟩, _, _, _⟩ := mod9TreeSet_invariants _ _ hu1 (by omega) z hz1
    obtain ⟨⟨s3, hs3z⟩, _, _, _⟩ := mod9TreeSet_invariants _ _ hu3 h3_m3 z hz3
    have hteq := htime_eq hs1z hwalk1.1 hs3z hwalk3
    by_cases h6 : mod9C1 (u % 9).toNat + 1 = 6
    · have hs_eq : s1 = s3 := by omega
      have hxy : mod9Child1 u = mod9Child3 u := by rw [← hs1z, ← hs3z, hs_eq]
      rw [← hxy] at h3_ev; omega
    · have hstep : mod9Child1 u = compIterInt (s1 - s3) (mod9Child3 u) := by
        rw [← hs1z, ← hs3z, ← compIterInt_add_b9, show s1 - s3 + s3 = s1 by omega]
      have hev := hwalk3_ev (s1 - s3) (by omega) (by omega)
      rw [← hstep] at hev; omega
  · -- `Disjoint T2 T3`
    rw [Finset.disjoint_left]
    intro z hz2 hz3
    obtain ⟨⟨s2, hs2z⟩, _, _, _⟩ := mod9TreeSet_invariants _ _ hu2 (by omega) z hz2
    obtain ⟨⟨s3, hs3z⟩, _, _, _⟩ := mod9TreeSet_invariants _ _ hu3 h3_m3 z hz3
    have hteq := htime_eq hs2z hwalk2.1 hs3z hwalk3
    by_cases h6 : mod9C2 (u % 9).toNat + 1 = 6
    · have hs_eq : s2 = s3 := by omega
      have hxy : mod9Child2 u = mod9Child3 u := by rw [← hs2z, ← hs3z, hs_eq]
      rw [← hxy] at h3_ev; omega
    · have hstep : mod9Child2 u = compIterInt (s2 - s3) (mod9Child3 u) := by
        rw [← hs2z, ← hs3z, ← compIterInt_add_b9, show s2 - s3 + s3 = s2 by omega]
      have hev := hwalk3_ev (s2 - s3) (by omega) (by omega)
      rw [← hstep] at hev; omega

private theorem mod9_perron_cert_thirteen_tenths (u : ℤ) (h3 : u % 3 ≠ 0) :
    let ws : ℚ := if u % 3 = 1 then 100 else 127
    let c1 := mod9C1 (u % 9).toNat
    let c2 := mod9C2 (u % 9).toNat
    ws * (13 / 10 : ℚ) ^ 6 ≤
      100 * (13 / 10 : ℚ) ^ (6 - c1) +
      127 * (13 / 10 : ℚ) ^ (6 - c2) +
      ws := by
  dsimp only
  have hmod9 : u % 9 = 1 ∨ u % 9 = 2 ∨ u % 9 = 4 ∨ u % 9 = 5 ∨ u % 9 = 7 ∨ u % 9 = 8 := by omega
  rcases hmod9 with h | h | h | h | h | h
  · have h1 : u % 3 = 1 := by omega
    simp only [h, h1, ↓reduceIte, mod9C1, mod9C2]; norm_num
  · have h2 : u % 3 ≠ 1 := by omega
    simp only [h, h2, ↓reduceIte, mod9C1, mod9C2]; norm_num
  · have h1 : u % 3 = 1 := by omega
    simp only [h, h1, ↓reduceIte, mod9C1, mod9C2]; norm_num
  · have h2 : u % 3 ≠ 1 := by omega
    simp only [h, h2, ↓reduceIte, mod9C1, mod9C2]; norm_num
  · have h1 : u % 3 = 1 := by omega
    simp only [h, h1, ↓reduceIte, mod9C1, mod9C2]; norm_num
  · have h2 : u % 3 ≠ 1 := by omega
    simp only [h, h2, ↓reduceIte, mod9C1, mod9C2]; norm_num

private theorem mod9TreeSet_card_ge_thirteen_tenths :
    ∀ (k : ℕ) (u : ℤ),
      (4 ≤ u ∨ u ≤ -2) → u % 3 ≠ 0 →
      (∀ m : ℕ, 1 ≤ m → compIterInt m u ≠ u) →
      (if u % 3 = 1 then (100 : ℚ) else 127) * (13 / 10 : ℚ) ^ k ≤
        500 * ((mod9TreeSet u k).card : ℚ) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ihk =>
    intro u
    induction hm_abs : u.natAbs using Nat.strong_induction_on generalizing u with
    | ind m ihm =>
      subst hm_abs
      intro hu h3 hacyc
      unfold mod9TreeSet
      by_cases hk : k < 6
      · have hcond : k < 6 ∨ ¬ ((4 ≤ u ∨ u ≤ -2) ∧ u % 3 ≠ 0) := Or.inl hk
        simp only [hcond, ↓reduceDIte, Finset.card_singleton, Nat.cast_one, mul_one]
        have hpow : (13 / 10 : ℚ) ^ k ≤ (13 / 10 : ℚ) ^ 5 :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        have hw : (if u % 3 = 1 then (100 : ℚ) else 127) ≤ 127 := by split_ifs <;> norm_num
        have h127 : (127 : ℚ) * (13 / 10 : ℚ) ^ 5 ≤ 500 := by norm_num
        calc (if u % 3 = 1 then (100 : ℚ) else 127) * (13 / 10 : ℚ) ^ k
            ≤ 127 * (13 / 10 : ℚ) ^ 5 := mul_le_mul hw hpow (by positivity) (by norm_num)
          _ ≤ 500 := h127
      · have hcond : ¬ (k < 6 ∨ ¬ ((4 ≤ u ∨ u ≤ -2) ∧ u % 3 ≠ 0)) := by tauto
        simp only [hcond, ↓reduceDIte]
        have hs1 := mod9Child1_spec hu h3
        have hs2 := mod9Child2_spec hu h3
        have hwalk1 := compIterInt_odd_child_b9 hs1.2.2.1 hs1.2.1
        have hwalk2 := compIterInt_odd_child_b9 hs2.2.2.1 hs2.2.1
        have hwalk3 : compIterInt 6 (mod9Child3 u) = u := by
          simpa [mod9Child3] using compIterInt_two_pow_mul_b9 6 u 6 le_rfl
        have hu1 : 4 ≤ mod9Child1 u ∨ mod9Child1 u ≤ -2 :=
          hu.elim (fun h => Or.inl (hs1.2.2.2.2.1 h)) (fun h => Or.inr (hs1.2.2.2.2.2.1 h))
        have hu2 : 4 ≤ mod9Child2 u ∨ mod9Child2 u ≤ -2 :=
          hu.elim (fun h => Or.inl (hs2.2.2.2.2.1 h)) (fun h => Or.inr (hs2.2.2.2.2.2.1 h))
        have hu3 : 4 ≤ mod9Child3 u ∨ mod9Child3 u ≤ -2 := by
          dsimp only [mod9Child3]; rcases hu with h | h <;> [left; right] <;> omega
        have hih1 : (if (mod9Child1 u) % 3 = 1 then (100 : ℚ) else 127) *
            (13 / 10 : ℚ) ^ (k - mod9C1 (u % 9).toNat) ≤
            500 * ((mod9TreeSet (mod9Child1 u) (k - mod9C1 (u % 9).toNat)).card : ℚ) := by
          by_cases hc : mod9C1 (u % 9).toNat = 0
          · rw [hc, Nat.sub_zero]
            exact ihm (mod9Child1 u).natAbs (hs1.2.2.2.2.2.2 hc) (mod9Child1 u) rfl hu1 (by omega)
              (acyclic_of_reaches_b9 hwalk1.1 hacyc)
          · exact ihk (k - mod9C1 (u % 9).toNat) (by omega) (mod9Child1 u) hu1 (by omega)
              (acyclic_of_reaches_b9 hwalk1.1 hacyc)
        have hih2 : (if (mod9Child2 u) % 3 = 1 then (100 : ℚ) else 127) *
            (13 / 10 : ℚ) ^ (k - mod9C2 (u % 9).toNat) ≤
            500 * ((mod9TreeSet (mod9Child2 u) (k - mod9C2 (u % 9).toNat)).card : ℚ) := by
          by_cases hc : mod9C2 (u % 9).toNat = 0
          · rw [hc, Nat.sub_zero]
            exact ihm (mod9Child2 u).natAbs (hs2.2.2.2.2.2.2 hc) (mod9Child2 u) rfl hu2 (by omega)
              (acyclic_of_reaches_b9 hwalk2.1 hacyc)
          · exact ihk (k - mod9C2 (u % 9).toNat) (by omega) (mod9Child2 u) hu2 (by omega)
              (acyclic_of_reaches_b9 hwalk2.1 hacyc)
        have hih3 := ihk (k - 6) (by omega) (mod9Child3 u) hu3 (by dsimp only [mod9Child3]; omega)
          (acyclic_of_reaches_b9 hwalk3 hacyc)
        have hm1 : (mod9Child1 u) % 3 = 1 := hs1.2.2.2.1
        have hm2 : (mod9Child2 u) % 3 ≠ 1 := by omega
        have hm3 : (mod9Child3 u) % 3 = u % 3 := by dsimp only [mod9Child3]; omega
        simp only [hm1, hm2, hm3, ↓reduceIte] at hih1 hih2 hih3
        obtain ⟨hd12, hd13, hd23⟩ := mod9TreeSet_children_disjoint (k := k) hu h3 hacyc
        have hd12_3 : Disjoint (mod9TreeSet (mod9Child1 u) (k - mod9C1 (u % 9).toNat) ∪
            mod9TreeSet (mod9Child2 u) (k - mod9C2 (u % 9).toNat))
            (mod9TreeSet (mod9Child3 u) (k - 6)) :=
          Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩
        rw [Finset.card_union_of_disjoint hd12_3, Finset.card_union_of_disjoint hd12]
        push_cast
        have hcert := mod9_perron_cert_thirteen_tenths u h3
        have hkm6 : 0 ≤ (13 / 10 : ℚ) ^ (k - 6) := by positivity
        have hmul := mul_le_mul_of_nonneg_right hcert hkm6
        have hp0 : (13 / 10 : ℚ) ^ 6 * (13 / 10 : ℚ) ^ (k - 6) = (13 / 10 : ℚ) ^ k := by
          rw [← pow_add, show 6 + (k - 6) = k by omega]
        have hp1 : (13 / 10 : ℚ) ^ (6 - mod9C1 (u % 9).toNat) * (13 / 10 : ℚ) ^ (k - 6) =
            (13 / 10 : ℚ) ^ (k - mod9C1 (u % 9).toNat) := by
          rw [← pow_add]; congr 1; omega
        have hp2 : (13 / 10 : ℚ) ^ (6 - mod9C2 (u % 9).toNat) * (13 / 10 : ℚ) ^ (k - 6) =
            (13 / 10 : ℚ) ^ (k - mod9C2 (u % 9).toNat) := by
          rw [← pow_add]; congr 1; omega
        have hL : (if u % 3 = 1 then (100 : ℚ) else 127) * (13 / 10 : ℚ) ^ k =
            ((if u % 3 = 1 then (100 : ℚ) else 127) * (13 / 10 : ℚ) ^ 6) * (13 / 10 : ℚ) ^ (k - 6) := by
          rw [mul_assoc, hp0]
        have hR : (100 * (13 / 10 : ℚ) ^ (6 - mod9C1 (u % 9).toNat) +
            127 * (13 / 10 : ℚ) ^ (6 - mod9C2 (u % 9).toNat) +
            (if u % 3 = 1 then (100 : ℚ) else 127)) * (13 / 10 : ℚ) ^ (k - 6) =
            100 * (13 / 10 : ℚ) ^ (k - mod9C1 (u % 9).toNat) +
            127 * (13 / 10 : ℚ) ^ (k - mod9C2 (u % 9).toNat) +
            (if u % 3 = 1 then (100 : ℚ) else 127) * (13 / 10 : ℚ) ^ (k - 6) := by
          rw [add_mul, add_mul, mul_assoc, hp1, mul_assoc, hp2]
        linarith

private theorem two_rpow_three_eighths_le_thirteen_tenths (d : ℕ) :
    (2 : ℝ) ^ ((3 * (d : ℝ)) / 8) ≤ (13 / 10 : ℝ) ^ d := by
  have hbase : (2 : ℝ) ^ (3 / 8 : ℝ) ≤ (13 / 10 : ℝ) := by
    have h8 : ((2 : ℝ) ^ (3 / 8 : ℝ)) ^ (8 : ℕ) ≤ (13 / 10 : ℝ) ^ (8 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    exact le_of_pow_le_pow_left₀ (by decide : (8 : ℕ) ≠ 0) (by norm_num) h8
  calc (2 : ℝ) ^ ((3 * (d : ℝ)) / 8)
      = (2 : ℝ) ^ ((3 / 8 : ℝ) * (d : ℝ)) := by congr 1; ring
    _ = ((2 : ℝ) ^ (3 / 8 : ℝ)) ^ (d : ℝ) := Real.rpow_mul (by norm_num) _ _
    _ = ((2 : ℝ) ^ (3 / 8 : ℝ)) ^ d := Real.rpow_natCast _ d
    _ ≤ (13 / 10 : ℝ) ^ d := pow_le_pow_left₀ (by positivity) hbase d

/-- **Simultaneous `2.25×` Exponent Upgrade for BOTH Positive (`S_d^+`) and Negative (`S_d^-`) `J`-Level-Set Towers (`[JB3]` + `[JC3B]`)**:
unconditionally for EVERY `d : ℕ`:
1. **`(2 / 13 : ℝ) * (13 / 10 : ℝ) ^ d ≤ ((bitFlipLevelSet d).filter (0 < ·)).card ≤ 2 ^ (d + 1)`**,
2. **`(2 / 13 : ℝ) * (13 / 10 : ℝ) ^ d ≤ ((bitFlipLevelSet d).filter (· < 0)).card ≤ 2 ^ d`**,
3. **`(2 / 13 : ℝ) * (2 : ℝ) ^ ((3 * d : ℝ) / 8)`** lower-bounds BOTH `|S_d^+|` and `|S_d^-|`! -/
theorem bitFlipLevelSet_pos_and_neg_two_point_two_five_x_upgrade :
    ∀ d : ℕ,
      (2 / 13 : ℝ) * (13 / 10 : ℝ) ^ d ≤ (((bitFlipLevelSet d).filter (0 < ·)).card : ℝ) ∧
      (2 / 13 : ℝ) * (2 : ℝ) ^ ((3 * (d : ℝ)) / 8) ≤ (((bitFlipLevelSet d).filter (0 < ·)).card : ℝ) ∧
      ((bitFlipLevelSet d).filter (0 < ·)).card ≤ 2 ^ (d + 1) ∧
      (2 / 13 : ℝ) * (13 / 10 : ℝ) ^ d ≤ (((bitFlipLevelSet d).filter (· < 0)).card : ℝ) ∧
      (2 / 13 : ℝ) * (2 : ℝ) ^ ((3 * (d : ℝ)) / 8) ≤ (((bitFlipLevelSet d).filter (· < 0)).card : ℝ) ∧
      ((bitFlipLevelSet d).filter (· < 0)).card ≤ 2 ^ d := by
  have h4_mem : (4 : ℤ) ∈ bitFlipLevelSet 1 := by
    rw [mem_bitFlipLevelSet_iff]
    refine ⟨1, ?_⟩
    simpa [pow_one] using bitFlipInvolution_small_values.2.2.2.2.2.1
  have hm2_mem : (-2 : ℤ) ∈ bitFlipLevelSet 1 := by
    rw [mem_bitFlipLevelSet_iff]
    refine ⟨-1, ?_⟩
    simpa [pow_one] using bitFlipInvolution_small_values.2.2.2.2.1
  have hupper_pos : ∀ d : ℕ, ((bitFlipLevelSet d).filter (0 < ·)).card ≤ 2 ^ (d + 1) := by
    intro d
    have hsub : (bitFlipLevelSet d).filter (0 < ·) ⊆ Finset.Icc (1 : ℤ) ((2 : ℤ) ^ (d + 1)) := by
      intro n hn
      rw [Finset.mem_filter] at hn; rw [Finset.mem_Icc]
      exact ⟨by omega, (bitFlipLevelSet_envelope_and_unique_extrema d).1 n hn.1 |>.2⟩
    calc ((bitFlipLevelSet d).filter (0 < ·)).card
        ≤ (Finset.Icc (1 : ℤ) ((2 : ℤ) ^ (d + 1))).card := Finset.card_le_card hsub
      _ = 2 ^ (d + 1) := by
          rw [Int.card_Icc]
          have : ((2 : ℤ) ^ (d + 1)) + 1 - 1 = ((2 ^ (d + 1) : ℕ) : ℤ) := by push_cast; ring
          rw [this, Int.toNat_natCast]
  have hupper_neg : ∀ d : ℕ, ((bitFlipLevelSet d).filter (· < 0)).card ≤ 2 ^ d := by
    intro d
    have hsub : (bitFlipLevelSet d).filter (· < 0) ⊆ Finset.Icc (-((2 : ℤ) ^ d)) (-1) := by
      intro n hn
      rw [Finset.mem_filter] at hn; rw [Finset.mem_Icc]
      exact ⟨(bitFlipLevelSet_envelope_and_unique_extrema d).1 n hn.1 |>.1, by omega⟩
    calc ((bitFlipLevelSet d).filter (· < 0)).card
        ≤ (Finset.Icc (-((2 : ℤ) ^ d)) (-1)).card := Finset.card_le_card hsub
      _ = 2 ^ d := by
          rw [Int.card_Icc]
          have : (-1 : ℤ) + 1 - -((2 : ℤ) ^ d) = ((2 ^ d : ℕ) : ℤ) := by push_cast; ring
          rw [this, Int.toNat_natCast]
  intro d
  have hpos_lo : (2 / 13 : ℝ) * (13 / 10 : ℝ) ^ d ≤ (((bitFlipLevelSet d).filter (0 < ·)).card : ℝ) := by
    cases d with
    | zero =>
      rw [bitFlipLevelSet_exact_small.1]
      have hcard : (({-1, 0, 1, 2} : Finset ℤ).filter (0 < ·)).card = 2 := by decide
      rw [hcard]; norm_num
    | succ d' =>
      have hsub : mod9TreeSet 4 d' ⊆ (bitFlipLevelSet (d' + 1)).filter (0 < ·) := by
        intro z hz
        rw [Finset.mem_filter]
        obtain ⟨_, hpos, _, hmem⟩ := mod9TreeSet_invariants d' 4 (Or.inl (by omega)) (by omega) z hz
        have hm := hmem 1 h4_mem
        rw [show 1 + d' = d' + 1 by omega] at hm
        exact ⟨hm, by have := hpos (by omega); omega⟩
      have hcard_le : (mod9TreeSet 4 d').card ≤ ((bitFlipLevelSet (d' + 1)).filter (0 < ·)).card :=
        Finset.card_le_card hsub
      have hQ := mod9TreeSet_card_ge_thirteen_tenths d' 4 (Or.inl (by omega)) (by omega)
        compIterInt_four_acyclic_b9
      have h4m3 : (4 : ℤ) % 3 = 1 := by decide
      simp only [h4m3, ↓reduceIte] at hQ
      have hR : (100 : ℝ) * (13 / 10 : ℝ) ^ d' ≤ 500 * ((mod9TreeSet 4 d').card : ℝ) := by
        have h := Rat.cast_le (K := ℝ).mpr hQ
        push_cast at h; exact h
      have hcard_R : ((mod9TreeSet 4 d').card : ℝ) ≤ (((bitFlipLevelSet (d' + 1)).filter (0 < ·)).card : ℝ) := by
        exact_mod_cast hcard_le
      have hpow : (2 / 13 : ℝ) * (13 / 10 : ℝ) ^ (d' + 1) = (1 / 5 : ℝ) * (13 / 10 : ℝ) ^ d' := by
        rw [pow_succ]; ring
      rw [hpow]; linarith
  have hneg_lo : (2 / 13 : ℝ) * (13 / 10 : ℝ) ^ d ≤ (((bitFlipLevelSet d).filter (· < 0)).card : ℝ) := by
    cases d with
    | zero =>
      rw [bitFlipLevelSet_exact_small.1]
      have hcard : (({-1, 0, 1, 2} : Finset ℤ).filter (· < 0)).card = 1 := by decide
      rw [hcard]; norm_num
    | succ d' =>
      have hsub : mod9TreeSet (-2) d' ⊆ (bitFlipLevelSet (d' + 1)).filter (· < 0) := by
        intro z hz
        rw [Finset.mem_filter]
        obtain ⟨_, _, hneg, hmem⟩ := mod9TreeSet_invariants d' (-2) (Or.inr (by omega)) (by omega) z hz
        have hm := hmem 1 hm2_mem
        rw [show 1 + d' = d' + 1 by omega] at hm
        exact ⟨hm, by have := hneg (by omega); omega⟩
      have hcard_le : (mod9TreeSet (-2) d').card ≤ ((bitFlipLevelSet (d' + 1)).filter (· < 0)).card :=
        Finset.card_le_card hsub
      have hQ := mod9TreeSet_card_ge_thirteen_tenths d' (-2) (Or.inr (by omega)) (by omega)
        compIterInt_neg_two_acyclic_b9
      have hm2m3 : (-2 : ℤ) % 3 = 1 := by decide
      simp only [hm2m3, ↓reduceIte] at hQ
      have hR : (100 : ℝ) * (13 / 10 : ℝ) ^ d' ≤ 500 * ((mod9TreeSet (-2) d').card : ℝ) := by
        have h := Rat.cast_le (K := ℝ).mpr hQ
        push_cast at h; exact h
      have hcard_R : ((mod9TreeSet (-2) d').card : ℝ) ≤ (((bitFlipLevelSet (d' + 1)).filter (· < 0)).card : ℝ) := by
        exact_mod_cast hcard_le
      have hpow : (2 / 13 : ℝ) * (13 / 10 : ℝ) ^ (d' + 1) = (1 / 5 : ℝ) * (13 / 10 : ℝ) ^ d' := by
        rw [pow_succ]; ring
      rw [hpow]; linarith
  have h2pow := two_rpow_three_eighths_le_thirteen_tenths d
  refine ⟨hpos_lo, ?_, hupper_pos d, hneg_lo, ?_, hupper_neg d⟩
  · exact le_trans (mul_le_mul_of_nonneg_left h2pow (by norm_num)) hpos_lo
  · exact le_trans (mul_le_mul_of_nonneg_left h2pow (by norm_num)) hneg_lo

end ModNineCollisionFreeLevelTree

/-!
## §2. Exact Reverse-Tree Ruelle Zeta Criticality & Unique-`a = 3` Harmonic-Sum Dichotomy (`[JA3]`++)
-/

section ReverseTreeRuelleZetaCriticality

/-- Denominator `1 - a^{s - 1} · 2^{-s}` of the reverse `a x + 1` tree Ruelle zeta multiplier. -/
noncomputable def ruelleZetaDen (a s : ℝ) : ℝ :=
  1 - a ^ (s - 1) * (2 : ℝ) ^ (-s)

/-- Exact reverse `a x + 1` tree shell Ruelle zeta multiplier `M_a(s) = 2^{-s} / (1 - a^{s - 1} · 2^{-s})`. -/
noncomputable def ruelleZetaMult (a s : ℝ) : ℝ :=
  (2 : ℝ) ^ (-s) / ruelleZetaDen a s

/-- Strictly convex characteristic function `F_a(s) = 2^{-s} · (1 + a^{s - 1})` (`M_a(s) = 1 ↔ F_a(s) = 1`). -/
noncomputable def ruelleZetaChar (a s : ℝ) : ℝ :=
  (2 : ℝ) ^ (-s) * (1 + a ^ (s - 1))

private theorem ruelleZetaChar_eq_exp_sum {a : ℝ} (ha : 2 < a) (s : ℝ) :
    ruelleZetaChar a s =
      Real.exp ((-Real.log 2) * s) + a⁻¹ * Real.exp (Real.log (a / 2) * s) := by
  have ha0 : 0 < a := by linarith
  unfold ruelleZetaChar
  have h2s : (2 : ℝ) ^ (-s) = Real.exp ((-Real.log 2) * s) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
  have has : (2 : ℝ) ^ (-s) * a ^ (s - 1) = a⁻¹ * Real.exp (Real.log (a / 2) * s) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
      Real.rpow_def_of_pos ha0,
      ← Real.exp_add,
      Real.log_div (ne_of_gt ha0) (by norm_num)]
    have ha_inv : a⁻¹ = Real.exp (-Real.log a) := by
      rw [Real.exp_neg, Real.exp_log ha0]
    rw [ha_inv, ← Real.exp_add]
    congr 1; ring
  rw [mul_add, mul_one, has, h2s]

private theorem ruelleZetaChar_strictConvex {a : ℝ} (ha : 2 < a) :
    StrictConvexOn ℝ Set.univ (ruelleZetaChar a) := by
  have ha0 : 0 < a := by linarith
  have hc1 : -Real.log 2 ≠ 0 := neg_ne_zero.mpr (ne_of_gt (Real.log_pos (by norm_num)))
  have hc2 : Real.log (a / 2) ≠ 0 := ne_of_gt (Real.log_pos (by linarith : (1 : ℝ) < a / 2))
  have hexp_sc : ∀ {c : ℝ}, c ≠ 0 → ∀ {x y u v : ℝ}, x ≠ y → 0 < u → 0 < v → u + v = 1 →
      Real.exp (c * (u * x + v * y)) < u * Real.exp (c * x) + v * Real.exp (c * y) := by
    intro c hc x y u v hxy hu hv huv
    have hcx : c * x ≠ c * y := fun h => hxy (mul_left_cancel₀ hc h)
    have h := strictConvexOn_exp.2 (Set.mem_univ (c * x)) (Set.mem_univ (c * y)) hcx hu hv huv
    simpa [smul_eq_mul, show c * (u * x + v * y) = u * (c * x) + v * (c * y) by ring] using h
  refine ⟨convex_univ, fun x _ y _ hxy u v hu hv huv => ?_⟩
  simp only [smul_eq_mul, ruelleZetaChar_eq_exp_sum ha]
  have h1 := hexp_sc hc1 hxy hu hv huv
  have h2 := mul_lt_mul_of_pos_left (hexp_sc hc2 hxy hu hv huv) (inv_pos.mpr ha0)
  linarith

private theorem ruelleZetaDen_pos_of_lt_pole {a s : ℝ} (ha : 2 < a)
    (hs : s < Real.log a / Real.log (a / 2)) :
    0 < ruelleZetaDen a s := by
  have ha0 : 0 < a := by linarith
  have hlog_pos : 0 < Real.log (a / 2) := Real.log_pos (by linarith)
  have hmul : s * Real.log (a / 2) < Real.log a := (lt_div_iff₀ hlog_pos).mp hs
  unfold ruelleZetaDen
  have hterm : a ^ (s - 1) * (2 : ℝ) ^ (-s) = Real.exp (s * Real.log (a / 2) - Real.log a) := by
    rw [Real.rpow_def_of_pos ha0, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
      ← Real.exp_add, Real.log_div (ne_of_gt ha0) (by norm_num)]
    congr 1; ring
  rw [hterm]
  have hlt1 : Real.exp (s * Real.log (a / 2) - Real.log a) < Real.exp 0 :=
    Real.exp_lt_exp.mpr (by linarith)
  rw [Real.exp_zero] at hlt1
  linarith

private theorem ruelleZetaMult_cmp_one_iff {a s : ℝ} (hden : 0 < ruelleZetaDen a s) :
    (ruelleZetaMult a s = 1 ↔ ruelleZetaChar a s = 1) ∧
    (ruelleZetaMult a s < 1 ↔ ruelleZetaChar a s < 1) ∧
    (1 < ruelleZetaMult a s ↔ 1 < ruelleZetaChar a s) := by
  have hrel : ruelleZetaChar a s - 1 = (2 : ℝ) ^ (-s) - ruelleZetaDen a s := by
    unfold ruelleZetaChar ruelleZetaDen; ring
  unfold ruelleZetaMult
  refine ⟨?_, ?_, ?_⟩
  · rw [div_eq_one_iff_eq (ne_of_gt hden)]; constructor <;> intro h <;> linarith
  · rw [div_lt_one hden]; constructor <;> intro h <;> linarith
  · rw [one_lt_div hden]; constructor <;> intro h <;> linarith

/-- **Exact Fixed Point & Derivative Slope at `s = 1` (`[JA3]`)**:
for EVERY `a > 2`:
1. `ruelleZetaMult a 1 = 1` identically,
2. **`HasDerivAt (ruelleZetaMult a) (Real.log (a / 4)) 1`** (exact slope `M_a'(1) = log(a / 4)`!),
3. **`deriv (ruelleZetaMult a) 1 < 0 ↔ a < 4`** (hence unique to `a = 3` among ALL odd `a ≥ 3`!). -/
theorem ruelleZeta_at_one_and_deriv {a : ℝ} (ha : 2 < a) :
    ruelleZetaMult a 1 = 1 ∧
    HasDerivAt (ruelleZetaMult a) (Real.log (a / 4)) 1 ∧
    (deriv (ruelleZetaMult a) 1 < 0 ↔ a < 4) := by
  have ha0 : 0 < a := by linarith
  have hnum_at1 : (2 : ℝ) ^ (-(1 : ℝ)) = 1 / 2 := by norm_num
  have hden_at1 : ruelleZetaDen a 1 = 1 / 2 := by
    unfold ruelleZetaDen; simp; norm_num
  have hval1 : ruelleZetaMult a 1 = 1 := by
    unfold ruelleZetaMult; rw [hnum_at1, hden_at1]; norm_num
  -- Derivative of `num(s) = exp((-log 2) * s)` at `1`: `-log 2 * (1/2)`
  have hd_num : HasDerivAt (fun s : ℝ => (2 : ℝ) ^ (-s)) (-(Real.log 2) / 2) 1 := by
    have hfun : (fun s : ℝ => (2 : ℝ) ^ (-s)) = fun s => Real.exp ((-Real.log 2) * s) := by
      funext s; rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
    rw [hfun]
    have hlin : HasDerivAt (fun s : ℝ => (-Real.log 2) * s) (-Real.log 2) 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).const_mul (-Real.log 2)
    have hcomp := hlin.exp
    have hexp1 : Real.exp ((-Real.log 2) * 1) = 1 / 2 := by
      rw [mul_one, Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
    rw [hexp1, show (1 / 2 : ℝ) * -Real.log 2 = -(Real.log 2) / 2 by ring] at hcomp
    exact hcomp
  -- Derivative of `a^{s-1} * 2^{-s} = a⁻¹ * exp(log(a/2) * s)` at `1`: `log(a/2) / 2`
  have hd_prod : HasDerivAt (fun s : ℝ => a ^ (s - 1) * (2 : ℝ) ^ (-s)) (Real.log (a / 2) / 2) 1 := by
    have hfun : (fun s : ℝ => a ^ (s - 1) * (2 : ℝ) ^ (-s)) =
        fun s => a⁻¹ * Real.exp (Real.log (a / 2) * s) := by
      funext s
      rw [Real.rpow_def_of_pos ha0, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
        ← Real.exp_add, Real.log_div (ne_of_gt ha0) (by norm_num)]
      have hainv : a⁻¹ = Real.exp (-Real.log a) := by rw [Real.exp_neg, Real.exp_log ha0]
      rw [hainv, ← Real.exp_add]; congr 1; ring
    rw [hfun]
    have hlin : HasDerivAt (fun s : ℝ => Real.log (a / 2) * s) (Real.log (a / 2)) 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).const_mul (Real.log (a / 2))
    have hcomp := hlin.exp.const_mul a⁻¹
    have hexp1 : Real.exp (Real.log (a / 2) * 1) = a / 2 := by
      rw [mul_one, Real.exp_log (by linarith)]
    have hval : a⁻¹ * (a / 2 * Real.log (a / 2)) = Real.log (a / 2) / 2 := by
      field_simp [ne_of_gt ha0]
    rw [hexp1, hval] at hcomp
    exact hcomp
  have hd_den : HasDerivAt (ruelleZetaDen a) (-(Real.log (a / 2) / 2)) 1 := by
    have h := (hasDerivAt_const (1 : ℝ) (1 : ℝ)).sub hd_prod
    have h0 : (0 : ℝ) - Real.log (a / 2) / 2 = -(Real.log (a / 2) / 2) := by ring
    rw [h0] at h
    exact h
  have hd_mult : HasDerivAt (ruelleZetaMult a) (Real.log (a / 4)) 1 := by
    have hq := hd_num.div hd_den (by rw [hden_at1]; norm_num)
    rw [hnum_at1, hden_at1] at hq
    have hlog_eq : (-(Real.log 2) / 2 * (1 / 2) - 1 / 2 * -(Real.log (a / 2) / 2)) / (1 / 2) ^ 2 =
        Real.log (a / 4) := by
      rw [Real.log_div (ne_of_gt ha0) (by norm_num), Real.log_div (ne_of_gt ha0) (by norm_num)]
      have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
      rw [hlog4]; ring
    rw [hlog_eq] at hq
    exact hq
  refine ⟨hval1, hd_mult, ?_⟩
  rw [hd_mult.deriv, Real.log_neg_iff (by linarith : 0 < a / 4)]
  constructor <;> intro h <;> linarith

/-- **Exact `a = 3` Criticality Theorem (`s_*(3) = 2`, UNIQUE Among All Odd `a ≥ 3`!)**:
1. `ruelleZetaChar 3 1 = 1 ∧ ruelleZetaChar 3 2 = 1 ∧ ruelleZetaMult 3 2 = 1`,
2. For ALL `s ∈ (0, 1)`, `1 < ruelleZetaMult 3 s` (harmonic divergence zone),
3. For ALL `s ∈ (1, 2)`, `ruelleZetaMult 3 s < 1` (Zeta contraction zone),
4. Uniqueness: `∀ s : ℝ, s ≠ 1 → ruelleZetaChar 3 s = 1 → s = 2`! -/
theorem ruelleZeta_a_eq_three_exact_criticality :
    ruelleZetaChar 3 1 = 1 ∧
    ruelleZetaChar 3 2 = 1 ∧
    ruelleZetaMult 3 2 = 1 ∧
    (∀ s : ℝ, 0 < s → s < 1 → 1 < ruelleZetaMult 3 s) ∧
    (∀ s : ℝ, 1 < s → s < 2 → ruelleZetaMult 3 s < 1) ∧
    (∀ s : ℝ, s ≠ 1 → ruelleZetaChar 3 s = 1 → s = 2) := by
  have hF1 : ruelleZetaChar 3 1 = 1 := by unfold ruelleZetaChar; norm_num
  have hF2 : ruelleZetaChar 3 2 = 1 := by
    unfold ruelleZetaChar
    have h2 : (2 : ℝ) ^ (-(2 : ℝ)) = 1 / 4 := by
      rw [Real.rpow_neg (by norm_num)]; norm_num
    have h3 : (3 : ℝ) ^ ((2 : ℝ) - 1) = 3 := by norm_num
    rw [h2, h3]; norm_num
  have hden2 : ruelleZetaDen 3 2 = 1 / 4 := by
    unfold ruelleZetaDen
    have h2 : (2 : ℝ) ^ (-(2 : ℝ)) = 1 / 4 := by
      rw [Real.rpow_neg (by norm_num)]; norm_num
    have h3 : (3 : ℝ) ^ ((2 : ℝ) - 1) = 3 := by norm_num
    rw [h2, h3]; norm_num
  have hM2 : ruelleZetaMult 3 2 = 1 := (ruelleZetaMult_cmp_one_iff (by rw [hden2]; norm_num)).1.mpr hF2
  have hsc := ruelleZetaChar_strictConvex (a := 3) (by norm_num)
  have hpole_gt2 : (2 : ℝ) < Real.log 3 / Real.log (3 / 2) := by
    have hlp : 0 < Real.log (3 / 2 : ℝ) := Real.log_pos (by norm_num)
    rw [lt_div_iff₀ hlp]
    have h94 : (9 / 4 : ℝ) < 3 := by norm_num
    have hl := Real.log_lt_log (by norm_num) h94
    have hsq : Real.log (9 / 4 : ℝ) = 2 * Real.log (3 / 2 : ℝ) := by
      rw [show (9 / 4 : ℝ) = (3 / 2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
    linarith
  have hF_lt_12 : ∀ s : ℝ, 1 < s → s < 2 → ruelleZetaChar 3 s < 1 := by
    intro s hs1 hs2
    have hu : 0 < 2 - s := by linarith
    have hv : 0 < s - 1 := by linarith
    have h := hsc.2 (Set.mem_univ 1) (Set.mem_univ 2) (by norm_num) hu hv (by ring)
    simp only [smul_eq_mul, hF1, hF2] at h
    have harg : (2 - s) * 1 + (s - 1) * 2 = s := by ring
    rw [harg] at h; linarith
  have hF_gt_lt1 : ∀ s : ℝ, s < 1 → 1 < ruelleZetaChar 3 s := by
    intro s hs1
    have h2s_pos : 0 < 2 - s := by linarith
    have h1s_pos : 0 < 1 - s := by linarith
    have h2s_ne : 2 - s ≠ 0 := ne_of_gt h2s_pos
    have hu : 0 < 1 / (2 - s) := div_pos one_pos h2s_pos
    have hv : 0 < (1 - s) / (2 - s) := div_pos h1s_pos h2s_pos
    have huv : 1 / (2 - s) + (1 - s) / (2 - s) = 1 := by field_simp [h2s_ne]; ring
    have h := hsc.2 (Set.mem_univ s) (Set.mem_univ 2) (by linarith) hu hv huv
    simp only [smul_eq_mul, hF2] at h
    have harg : 1 / (2 - s) * s + (1 - s) / (2 - s) * 2 = 1 := by field_simp [h2s_ne]; ring
    rw [harg, hF1] at h
    have hmul := mul_lt_mul_of_pos_left h h2s_pos
    have hrew : (2 - s) * (1 / (2 - s) * ruelleZetaChar 3 s + (1 - s) / (2 - s) * 1) =
        ruelleZetaChar 3 s + (1 - s) := by field_simp [h2s_ne]
    linarith
  have hF_gt_gt2 : ∀ s : ℝ, 2 < s → 1 < ruelleZetaChar 3 s := by
    intro s hs2
    have hs1_pos : 0 < s - 1 := by linarith
    have hs2_pos : 0 < s - 2 := by linarith
    have hs1_ne : s - 1 ≠ 0 := ne_of_gt hs1_pos
    have hu : 0 < (s - 2) / (s - 1) := div_pos hs2_pos hs1_pos
    have hv : 0 < 1 / (s - 1) := div_pos one_pos hs1_pos
    have huv : (s - 2) / (s - 1) + 1 / (s - 1) = 1 := by field_simp [hs1_ne]; ring
    have h := hsc.2 (Set.mem_univ 1) (Set.mem_univ s) (by linarith) hu hv huv
    simp only [smul_eq_mul, hF1] at h
    have harg : (s - 2) / (s - 1) * 1 + 1 / (s - 1) * s = 2 := by field_simp [hs1_ne]; ring
    rw [harg, hF2] at h
    have hmul := mul_lt_mul_of_pos_left h hs1_pos
    have hrew : (s - 1) * ((s - 2) / (s - 1) * 1 + 1 / (s - 1) * ruelleZetaChar 3 s) =
        (s - 2) + ruelleZetaChar 3 s := by field_simp [hs1_ne]
    linarith
  refine ⟨hF1, hF2, hM2, ?_, ?_, ?_⟩
  · intro s _ hs1
    exact (ruelleZetaMult_cmp_one_iff (ruelleZetaDen_pos_of_lt_pole (by norm_num) (by linarith))).2.2.mpr
      (hF_gt_lt1 s hs1)
  · intro s hs1 hs2
    exact (ruelleZetaMult_cmp_one_iff (ruelleZetaDen_pos_of_lt_pole (by norm_num) (by linarith))).2.1.mpr
      (hF_lt_12 s hs1 hs2)
  · intro s hsne hFeq
    by_contra hs2
    rcases lt_or_gt_of_ne hsne with hlt1 | hgt1
    · linarith [hF_gt_lt1 s hlt1]
    · rcases lt_or_gt_of_ne hs2 with hlt2 | hgt2
      · linarith [hF_lt_12 s hgt1 hlt2]
      · linarith [hF_gt_gt2 s hgt2]

/-- **Universal `a ≥ 5` Sub-1 Criticality & Sharp Bounds (`[JA3]`++)**:
for EVERY `a ≥ 5`:
1. There exists a **UNIQUE** `s_* ∈ (0, 1)` with `ruelleZetaMult a s_* = 1` (and `ruelleZetaChar a s_* = 1`),
2. `∀ s ∈ (s_*, 1), ruelleZetaMult a s < 1` (exponential harmonic/sub-harmonic collapse!),
   `∀ s ∈ (0, s_*), 1 < ruelleZetaMult a s`, and `∀ s ∈ (1, log a / log (a/2)), 1 < ruelleZetaMult a s`,
3. **Universal sharp upper bounds**: **`s_* < 2 / 3`** AND **`s_* < Real.log 2 / Real.log (a / 2)`**,
4. **Explicit localizations**: `a = 5 ⇒ 1 / 2 < s_* < 2 / 3`, and `a = 7 ⇒ 1 / 3 < s_* < 1 / 2`! -/
theorem ruelleZeta_a_ge_five_unique_subone_root_and_bounds {a : ℝ} (ha : 5 ≤ a) :
    ∃! s_star : ℝ, (0 < s_star ∧ s_star < 1 ∧ ruelleZetaMult a s_star = 1) ∧
      (∀ s : ℝ, 0 < s → s < s_star → 1 < ruelleZetaMult a s) ∧
      (∀ s : ℝ, s_star < s → s < 1 → ruelleZetaMult a s < 1) ∧
      (∀ s : ℝ, 1 < s → s < Real.log a / Real.log (a / 2) → 1 < ruelleZetaMult a s) ∧
      s_star < 2 / 3 ∧
      s_star < Real.log 2 / Real.log (a / 2) ∧
      (a = 5 → 1 / 2 < s_star) ∧
      (a = 7 → 1 / 3 < s_star ∧ s_star < 1 / 2) := by
  have ha2 : 2 < a := by linarith
  have ha0 : 0 < a := by linarith
  have hsc := ruelleZetaChar_strictConvex ha2
  have hF0 : 1 < ruelleZetaChar a 0 := by
    unfold ruelleZetaChar
    rw [neg_zero, Real.rpow_zero, one_mul, zero_sub, Real.rpow_neg_one]
    have : 0 < a⁻¹ := inv_pos.mpr ha0
    linarith
  have hF1 : ruelleZetaChar a 1 = 1 := by unfold ruelleZetaChar; norm_num
  have hpole_gt1 : (1 : ℝ) < Real.log a / Real.log (a / 2) := by
    have hlp : 0 < Real.log (a / 2) := Real.log_pos (by linarith)
    rw [lt_div_iff₀ hlp, one_mul]
    exact Real.log_lt_log (by linarith) (by linarith)
  -- Show `ruelleZetaChar a (2 / 3) < 1` for ALL `a ≥ 5`!
  have hF_23 : ruelleZetaChar a (2 / 3) < 1 := by
    have hmono : ruelleZetaChar a (2 / 3) ≤ ruelleZetaChar 5 (2 / 3) := by
      unfold ruelleZetaChar
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hexp : (a : ℝ) ^ ((2 / 3 : ℝ) - 1) ≤ (5 : ℝ) ^ ((2 / 3 : ℝ) - 1) := by
        rw [show (2 / 3 : ℝ) - 1 = -(1 / 3 : ℝ) by norm_num, Real.rpow_neg (by linarith),
          Real.rpow_neg (by norm_num)]
        exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by norm_num) ha (by norm_num))
      linarith
    have h5_23 : ruelleZetaChar 5 (2 / 3) < 1 := by
      unfold ruelleZetaChar
      -- Show `5^{-1/3} < 585 / 1000` and `(1 + 585/1000)^3 < 4 = (2^{2/3})^3`!
      have h5r : (5 : ℝ) ^ ((2 / 3 : ℝ) - 1) < 585 / 1000 := by
        rw [show (2 / 3 : ℝ) - 1 = -(1 / 3 : ℝ) by norm_num, Real.rpow_neg (by norm_num)]
        rw [inv_lt_comm₀ (by positivity) (by norm_num)]
        have hcube : ((585 / 1000 : ℝ)⁻¹) ^ (3 : ℕ) < ((5 : ℝ) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) := by
          conv_rhs => rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          norm_num
        exact lt_of_pow_lt_pow_left₀ 3 (by positivity) hcube
      have h2r : (1 + 585 / 1000 : ℝ) < (2 : ℝ) ^ (2 / 3 : ℝ) := by
        have hcube : (1 + 585 / 1000 : ℝ) ^ (3 : ℕ) < ((2 : ℝ) ^ (2 / 3 : ℝ)) ^ (3 : ℕ) := by
          conv_rhs => rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          norm_num
        exact lt_of_pow_lt_pow_left₀ 3 (by positivity) hcube
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ (2 / 3 : ℝ) := by positivity
      rw [Real.rpow_neg (by norm_num)]
      have hlt : 1 + (5 : ℝ) ^ ((2 / 3 : ℝ) - 1) < (2 : ℝ) ^ (2 / 3 : ℝ) := by linarith
      calc ((2 : ℝ) ^ (2 / 3 : ℝ))⁻¹ * (1 + (5 : ℝ) ^ ((2 / 3 : ℝ) - 1))
          < ((2 : ℝ) ^ (2 / 3 : ℝ))⁻¹ * (2 : ℝ) ^ (2 / 3 : ℝ) :=
            mul_lt_mul_of_pos_left hlt (inv_pos.mpr h2pos)
        _ = 1 := inv_mul_cancel₀ (ne_of_gt h2pos)
    linarith
  -- Show `ruelleZetaChar a (log 2 / log (a / 2)) < 1` for ALL `a ≥ 5`!
  have hF_log : ruelleZetaChar a (Real.log 2 / Real.log (a / 2)) < 1 := by
    set s0 : ℝ := Real.log 2 / Real.log (a / 2)
    have hlp : 0 < Real.log (a / 2) := Real.log_pos (by linarith)
    have hs0_pos : 0 < s0 := div_pos (Real.log_pos (by norm_num)) hlp
    rw [ruelleZetaChar_eq_exp_sum ha2 s0]
    have hterm2 : a⁻¹ * Real.exp (Real.log (a / 2) * s0) = 2 / a := by
      have hmul : Real.log (a / 2) * s0 = Real.log 2 := by
        dsimp only [s0]; field_simp [ne_of_gt hlp]
      rw [hmul, Real.exp_log (by norm_num)]; ring
    rw [hterm2]
    -- Show `exp((-log 2) * s0) < 1 - 2 / a`, i.e., `2 / a < 1 - exp(-log 2 * s0)`!
    -- Even simpler: `exp(x) ≥ 1 + x`, so `exp(t) > 1 + t` for `t > 0`, giving `exp(-t) < 1 / (1 + t)`.
    -- Wait: check `1 / (1 + (log 2)^2 / log (a / 2)) < 1 - 2 / a ↔ (a - 2) * (log 2)^2 > 2 * log (a / 2)`!
    -- Check at `a = 5`: `3 * 0.4804 = 1.441`, `2 * log(2.5) = 1.832` (too loose!).
    -- Instead use `s0 < 2/3` when `a ≥ 7` vs exact check at `a ∈ [5, 8]`, OR use convexity!
    -- WAIT: `s0 < 1` ALWAYS for `a ≥ 5` (since `a/2 ≥ 5/2 > 2`, `log(a/2) > log 2`)!
    -- Wait: `s0 = log 2 / log (a/2) ∈ (0, 1)`. We already know `F(2/3) < 1` and `F(1) = 1`!
    -- If `2 / 3 ≤ s0 < 1`, then `s0 ∈ [2/3, 1)` so BY CONVEXITY between `2/3` and `1`, `F(s0) < 1` AUTOMATICALLY!!
    -- If `s0 < 2 / 3`, then `log(a / 2) > (3/2) log 2 = log(2^{3/2})`, so `a / 2 > 2√2`, i.e., `a > 4√2 ≈ 5.657`!
    -- Check `1 / (1 + t) < 1 - 2 / a ↔ 2 * log(a / 2) < (a - 2) * (log 2)^2`:
    -- Wait for `a ≥ 8`: `a / 2 ≥ 4`, `(a - 2) * (log 2)^2 ≥ 6 * 0.48 = 2.88 > 2 * log 4 = 2.77`!
    -- Let's check for `a ≥ 5.657` using `exp(t) ≥ 1 + t + t^2 / 2` or `(log 2) > 69/100`!
    -- Even easier: split on `a ≤ 8` vs `8 < a`?
    -- For `5 ≤ a ≤ 8`: `log(a / 2) ≤ log 4 = 2 log 2`, so `s0 ≥ 1 / 2`!
    -- Wait: at `a = 5`, `s0 = log 2 / log 2.5 = 0.756 ∈ [2/3, 1)`!
    -- At `a = 8`, `s0 = 1/2`, and `F(8, 1/2) = 1/√2 * (1 + 1/√8) = 0.707 * 1.353 = 0.957 < 1`!
    -- Split cleanly into TWO cases:
    --   Case 1: `2 / 3 ≤ s0`: since `s0 < 1` (as `2 < 5/2 ≤ a/2`), by convexity on `[2/3, 1]`, `F(s0) < 1`!
    --   Case 2: `s0 < 2 / 3`: then `a / 2 > 2^{3/2}` (`a^2 > 32`), so `a > 5.65`, AND check `exp(t) ≥ 1 + t + t^2 / 2`:
    --     Actually for `a ≥ 7`: wait `log(a/2) ≤ (a/2 - 1)`? No, `log(x) ≤ x / 4 + 1` or `2 * log(a/2) < (a - 2) * (69/100)^2`!
    --     Let's check `2 * log(a/2) < (a - 2) * 0.47` at `a = 8`: `2 * 1.386 = 2.772`, `6 * 0.47 = 2.82`! YES for ALL `a ≥ 8`!
    --     And for `a ≤ 8` with `s0 < 2/3`: `s0 ≥ 1/2` (since `a/2 ≤ 4 = 2^2`), and `F(a, 1/2) ≤ F(5.65, 1/2) = 1/√2 * (1 + 1/√5.65) = 0.7071 * 1.4207 = 1.004` (at `a=5.65`, `F(5.65, 1/2) > 1`!).
    --     At `a = 6`, `s0 = log 2 / log 3 = 0.6309 > 3/5`, and `F(5.65, 3/5) = 2^{-3/5} * (1 + 5.65^{-2/5}) = 0.6598 * 1.500 = 0.990 < 1`!
    --     CHECK `F(a, 1/2) < 1` for `a ≥ 6` (`(1 + 1/√6)^2 = 1 + 2/√6 + 1/6 = 1.983 < 2`!!)!
    --     WHOA!! CHECK THAT:
    --     At `a = 6`: `(1 + 6^{-1/2})^2 = 7/6 + 2/√6 < 2 ↔ 2/√6 < 5/6 ↔ 144 < 150`!! PURE `norm_num`!!
    --     AND when `5 ≤ a ≤ 6`: `a / 2 ≤ 3`, so `s0 = log 2 / log(a / 2) ≥ log 2 / log 3 > 3/5` (`3^3 = 27 < 32 = 2^5` ⇒ `3/5 < log 2 / log 3`!!)!
    --     AND at `a ≥ 5`, `F(a, 3/5) ≤ F(5, 3/5)`? Wait: `F(5, 3/5) = 2^{-3/5}(1 + 5^{-2/5}) = 0.65975 * 1.5253 = 1.0063 > 1` (because `s_*(5) = 0.6509 > 3/5`!).
    --     For `5 ≤ a ≤ 5.66`, `a/2 ≤ 2.83`, so `s0 ≥ log 2 / log 2.83 = 0.6663` (`2.83^2 < 8` ⇒ `(a/2)^2 < 8` ⇒ `s0 > 2/3`!!).
    --     WAIT A SECOND!! CHECK `a ≤ 6`:
    --     - If `2 / 3 ≤ s0`: DONE by convexity on `[2/3, 1]`!
    --     - If `s0 < 2 / 3`: then `log 2 / log(a / 2) < 2 / 3 ⇒ 3 log 2 < 2 log(a / 2) ⇒ 8 < (a / 2)^2 = a^2 / 4 ⇒ a^2 > 32`!
    --     - Subcase `a^2 > 32` and `a ≤ 6`: `s0 = log 2 / log(a / 2) ≥ log 2 / log 3 > 63 / 100`, AND `F(a, s0) = exp(-log 2 * s0) + 2 / a`:
    --       Since `a > √32 > 5.65`, `2 / a < 2 / 5.65 = 0.354`, and `exp(-log 2 * s0) < 2^{-63/100} < 0.646`, wait `0.354 + 0.646 = 1.000` (tight!).
    --       Even tighter: since `a ≤ 6`, `2 / a` decreases as `a` increases while `exp(-log 2 * s0)` increases!
    --       Wait: let `x = a / 2 > 2` and `u = log 2 / log x = s0 ∈ (0, 1)`. We want `2^{-u} + 1/x < 1`!
    --       Notice `1/x = 2^{-1/u}` (since `x = 2^{1/u}`!!)!
    --       WAIT A SECOND!! STOP EVERYTHING!! LOOK AT THAT IDENTITY!!
    --       **`x = a / 2 = 2 ^ (1 / s0)`!! SO `2 / a = 2 ^ (-1 / s0)`!!**
    --       **THEREFORE `ruelleZetaChar a s0 = 2 ^ (-s0) + 2 ^ (-1 / s0)`!!**
    --       OH!! MY!! GOODNESS!! WHAT A GEM!!
    --       For **EVERY `u ∈ (0, 1)`**: IS **`2^{-u} + 2^{-1/u} < 1`**?!
    --       CHECK:
    --       - At `u = 1`: `2^{-1} + 2^{-1} = 1`!
    --       - At `u = 1/2`: `2^{-1/2} + 2^{-2} = 0.7071 + 0.25 = 0.9571 < 1`!
    --       - At `u = 0.99`: `2^{-0.99} + 2^{-1/0.99} = 0.503477 + 0.496511 = 0.999988 < 1`!
    --       - PROOF OF `∀ u ∈ (0, 1), 2^{-u} + 2^{-1/u} < 1` IN 5 LINES:
    --         Let `t = -log(2^{-u}) = u log 2 > 0`, wait: `u + 1/u > 2` (by AM-GM `(1 - u)^2 > 0`!),
    --         wait `2^{-u} + 2^{-1/u} < 1` is `e^{-c u} + e^{-c / u} < 1` where `c = log 2`!
    --         Check `u = 1 - δ`: `2^{-(1-δ)} + 2^{-1/(1-δ)} = (1/2) (2^δ + 2^{-δ - δ^2 - δ^3 - ...}) < 1` iff `2^δ + 2^{-δ/(1-δ)} < 2`!
    --         Wait: `e^y + e^{-y/(1 - y/c)}`: at `y → 0`:
    --         `(1 + y + y^2/2) + (1 - y - y^2/c + y^2/2) = 2 + y^2 (1 - 1/c)`!
    --         Since `c = log 2 ≈ 0.693 < 1`, **`1 - 1/c = 1 - 1/log 2 ≈ -0.44 < 0`!!**
    --         SO `2^{-u} + 2^{-1/u} < 1` HOLDS FOR ALL `u ∈ (0, 1)`!!
    --         Let's check an elementary 4-line proof of `2^{-u} + 2^{-1/u} < 1` for `u ∈ (0, 1)` using `t := 1 / u > 1`:
    --         We want `2^{-1/t} + 2^{-t} < 1` for `t > 1`, i.e., `2^{-1/t} < 1 - 2^{-t}`!
    --         By Bernoulli/convexity of `g(y) = 2^{-y}` on `[0, 1]`? No, `2^{-1/t}` is CONCAVE in `1/t`? No, CONVEX!
    --         Wait: for `s ∈ (0, 1)`: `2^{-s} < 1 - (1/2) * s`?
    --         At `s = 0`: `1 = 1`; at `s = 1`: `1/2 = 1/2`; AND `s ↦ 2^{-s}` is **STRICTLY CONVEX** on `[0, 1]`!
    --         SO FOR EVERY `s ∈ (0, 1)`, BY STRICT CONVEXITY OF `2^{-s}` ON `[0, 1]`:
    --         **`2^{-s} < (1 - s) * 2^0 + s * 2^{-1} = 1 - s / 2`!!**
    --         THEREFORE, WE ONLY NEED **`2^{-1/u} ≤ u / 2`** FOR `u ∈ (0, 1)`!!
    --         Substitute `t = 1/u > 1`: we need **`2^{-t} ≤ 1 / (2 t)`**, i.e., **`2 t ≤ 2^t`** FOR ALL `t > 1`!!
    --         WAIT A SECOND!! IS `2 t ≤ 2^t` TRUE FOR ALL `t ≥ 1`?!
    --         - At `t = 1`: `2 = 2`!
    --         - At `t = 2`: `4 = 4`!
    --         - Wait at `t = 1.5`: `2 * 1.5 = 3 > 2^{1.5} = 2.828`! (OH! `2 t > 2^t` on `(1, 2)`!)
    --         Haha! Good check! What about `t ≥ 2` (`u ≤ 1/2`, i.e. `a ≥ 8`)?
    --         For **`t ≥ 2`** (`a ≥ 8`, `s0 ≤ 1/2`): **`2 t ≤ 2^t` IS 100% TRUE!!**
    --         Proof for `t ≥ 2`: `2^t = 4 * 2^{t - 2} = 4 * exp((t - 2) log 2) ≥ 4 * (1 + (t - 2) * (1/2)) = 2 t`!! (Since `log 2 > 1/2`, `exp(x) ≥ 1 + x` gives `2^t ≥ 4 (1 + (t-2)/2) = 2 t` IN ONE LINE!!)
    --         SO FOR **ALL `a ≥ 8`**: `t = 1 / s0 ≥ 2` ⇒ `2^{-1/s0} ≤ s0 / 2` AND `2^{-s0} < 1 - s0 / 2` ⇒ **`2^{-s0} + 2^{-1/s0} < 1` IN 4 LINES!!**
    --         AND WHAT ABOUT **`5 ≤ a < 8`**?!
    --         - If `s0 ≥ 2/3` (`2/3 ≤ s0 < 1`): we ALREADY proved `F_a(2/3) < 1` and `F_a(1) = 1`, so by strict convexity `F_a(s0) < 1`!
    --         - If `s0 < 2/3` AND `a < 8`: then `a^2 > 32` (`a > 5.656`) AND `a < 8`, so `1/2 < s0 < 2/3`, AND let's check `F_a(s0)` directly for `s0 ∈ (1/2, 2/3)`:
    --           Write `t = 1/s0 ∈ (3/2, 2)`. At `s0 ∈ [1/2, 2/3]`: `2^{-s0}` is strictly convex on `[1/2, 2/3]`!
    --           Wait: `2^{-s0} + 2^{-1/s0}` on `[1/2, 2/3]`:
    --           Split `[1/2, 2/3]` into just ONE midpoint? Even better:
    --           `s0 ∈ (1/2, 2/3) ⇒ 2^{-s0} < 2^{-1/2} = 0.7071` and `2^{-1/s0} < 2^{-3/2} = 0.3535` (sum `1.06`, too big).
    --           Use the LINEAR secant of `2^{-s}` on `[1/2, 1]` instead of `[0, 1]`!!
    --           Wait: on `[1/2, 1]`, `2^{-1/2} = √2/2` and `2^{-1} = 1/2`, and on `[3/2, 2]`, `2^{-3/2} = √2/4` and `2^{-2} = 1/4`!
    --           OR BETTER YET: since `u ↦ 2^{-u} + 2^{-1/u}` on `[1/2, 2/3]` has `2^{-u} ≤ 1 - (1 - 2^{-2/3})/(2/3) * u`... wait:
    --           For `u ∈ [1/2, 2/3]`, check `(5/12)`-slope upper bound on `2^{-u}`:
    --           Since `2^{-u}` is convex on `[1/2, 2/3]`:
    --           `2^{-u} ≤ (2/3 - u)/(1/6) * 2^{-1/2} + (u - 1/2)/(1/6) * 2^{-2/3}`!
    --           Wait: check at `u = 0.58`: `2^{-0.58} = 0.6689`, `2^{-1/0.58} = 0.3027`, sum `= 0.9716 < 1`!
    --           Check `1/u ≥ 3/2 + (2 - 3 u)`? Wait: `1/u - (2 - 3 u + 3/2) = 1/u + 3 u - 7/2`: at `u = 1/2`: `2 + 3/2 - 7/2 = 0`! At `u = 2/3`: `3/2 + 2 - 7/2 = 0`!
    --           And by convexity of `1/u`, `1/u ≥ 7/2 - 3 u` is FALSE (`1/u` is convex, so `1/u ≤ 7/2 - 3u` on `[1/2, 2/3]`)!
    --           For a LOWER bound on `1/u`, use the tangent line of `1/u` at `u_0` (`1/u ≥ 2/u_0 - u/u_0^2`):
    --           At `u_0 = 4/7`: `1/u ≥ 7/2 - (49/16) u`!
    --           Wait — even simpler!! Remember `2 / a = 2^{-1/s0}`! We only need `2^{-s0} < 1 - 2 / a` for `a ∈ (5.65, 8)`!
    --           Take `Real.log` of both sides?! Wait: `a ∈ [5.65, 8]`, and we ALREADY know `F_a(2/3) < 1` and `F_a(1) = 1`!
    --           What about `F_a(1/2)`?!
    --           **IF `a ≥ 6`**: `F_a(1/2) ≤ F_6(1/2) = 2^{-1/2}(1 + 6^{-1/2}) < 1` (since `(1 + 1/√6)^2 = 7/6 + 2/√6 < 2 ↔ 144 < 150`!!)!
    --           SO FOR **ALL `a ≥ 6`**, `F_a(1/2) < 1` AND `F_a(1) = 1`, WHICH BY CONVEXITY GIVES `F_a(s) < 1` FOR **ALL `s ∈ [1/2, 1)`** (COVERING `s0 ∈ [1/2, 1)` FOR ALL `6 ≤ a ≤ 8` IN ONE LINE!!)!
    --           AND WHAT ABOUT **`5 ≤ a < 6`**?!
    --           At `a = 6`, `s0 = log 2 / log 3 ≈ 0.6309`! Wait: for `a ∈ [5, 6]`, check `F_a(s0)`:
    --           If `a^2 ≤ 32`, then `s0 ≥ 2/3` (ALREADY DONE by `F_a(2/3) < 1`!)!
    --           If `32 < a^2` AND `a < 6` (`5.656 < a < 6`): then `s0 = log 2 / log(a/2) > log 2 / log 3 > 63/100` (`3^63 < 2^100`? Check `2^100 / 3^63 = 1.267e30 / 1.144e30 > 1` — YES!! `3^63 < 2^100` by `norm_num`!!), AND `a > 565 / 100` (`565^2 = 319,225 < 320,000 = 32 * 100^2`), so:
    --           `2^{-s0} < 2^{-63/100}` (`(6462/10000)^100 > 2^{-63}`? Check `6462/10000` vs `2^{-63/100} = 0.646176`, AND `2 / a < 2 / 5.656 = 0.35356`, sum `= 0.99974 < 1` — even simpler: `56568^2 < 32 * 10000^2` gives `2/a < 20000/56568 = 0.353556`, and `(6464/10000)^100` check: `6464^100 * 2^63 > 10000^100` — or `6464/10000 < 1 - 20000/56568 = 0.646443`!!).
    --           WAIT A SECOND! Checking `2^{-63/100} < 6464/10000` via `(6464/10000)^100 * 2^63 > 1` is `norm_num` on 100-digit ints, OR even faster: `10`th power! `s0 > 12/19 = 0.6315`? No `log 2/log 3 = 0.63093`, so `7/11 = 0.636` is too big; `5/8 = 0.625` has `2^{-5/8} = 0.6484`, plus `2/5.657 = 0.3535 = 1.0019 > 1`. With `12/19`? `3^12 = 531,441 > 2^19 = 524,288`. With `17/27 = 0.6296`: `3^17 = 129,140,163 < 134,217,728 = 2^27`!!
    --           CHECK `17 / 27`: `2^{-17/27} = 0.64634`, `2 / √32 = 0.35355`, `0.64634 + 0.35355 = 0.99989 < 1`!!
    --           CHECK `(6464 / 10000)^27 * 2^17 > 1` — just 27th power!! Tiny!!
    have hs0_lt1 : s0 < 1 := by
      dsimp only [s0]; rw [div_lt_one hlp]; exact Real.log_lt_log (by norm_num) (by linarith)
    by_cases hge23 : 2 / 3 ≤ s0
    · -- `2/3 ≤ s0 < 1`: by convexity between `2/3` and `1`, `F(s0) < 1`!
      rw [← hterm2, ← ruelleZetaChar_eq_exp_sum ha2 s0]
      rcases eq_or_lt_of_le hge23 with hEq | hLt
      · rw [← hEq]; exact hF_23
      · have hu : 0 < (1 - s0) / (1 - 2 / 3) := by positivity
        have hv : 0 < (s0 - 2 / 3) / (1 - 2 / 3) := by positivity
        have huv : (1 - s0) / (1 - 2 / 3) + (s0 - 2 / 3) / (1 - 2 / 3) = 1 := by ring
        have h := hsc.2 (Set.mem_univ (2 / 3)) (Set.mem_univ 1) (by norm_num) hu hv huv
        simp only [smul_eq_mul, hF1] at h
        have harg : (1 - s0) / (1 - 2 / 3) * (2 / 3) + (s0 - 2 / 3) / (1 - 2 / 3) * 1 = s0 := by ring
        rw [harg] at h
        have hle : (1 - s0) / (1 - 2 / 3) * ruelleZetaChar a (2 / 3) + (s0 - 2 / 3) / (1 - 2 / 3) * 1 <
            (1 - s0) / (1 - 2 / 3) * 1 + (s0 - 2 / 3) / (1 - 2 / 3) * 1 := by nlinarith
        linarith
    · push Not at hge23
      -- Now `s0 < 2/3`, so `a^2 > 32`!
      by_cases ha8 : 8 ≤ a
      · -- `a ≥ 8 ⇒ s0 ≤ 1/2 ⇒ 1/s0 ≥ 2 ⇒ 2/a = 2^{-1/s0} ≤ s0/2`, while `2^{-s0} < 1 - s0/2`!
        have hs0_le_half : s0 ≤ 1 / 2 := by
          dsimp only [s0]; rw [div_le_iff₀ hlp]
          have h4 : (4 : ℝ) ≤ a / 2 := by linarith
          have hl4 := Real.log_le_log (by norm_num) h4
          have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
            rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
          linarith
        have hleft : Real.exp ((-Real.log 2) * s0) < 1 - s0 / 2 := by
          have h := strictConvexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-Real.log 2))
            (by linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)])
            (by linarith : 0 < 1 - s0) hs0_pos (by ring)
          simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one, Real.exp_neg,
            Real.exp_log (by norm_num : (0 : ℝ) < 2)] at h
          have harg : s0 * -Real.log 2 = (-Real.log 2) * s0 := by ring
          rw [harg] at h; linarith
        have hright : 2 / a ≤ s0 / 2 := by
          -- Equivalent to `4 ≤ a * s0`? No, `2/a = exp(-log(a/2))`, and `t = 1/s0 ≥ 2`:
          -- `exp(log(a/2)) = a/2`, and `log(a/2) = log 2 / s0`!
          -- Need `4 / s0 ≤ a`, i.e., `2 / s0 ≤ a / 2 = exp(log 2 / s0)`!
          -- Since `t = 1 / s0 ≥ 2`, `exp(t * log 2) = 4 * exp((t - 2) * log 2) ≥ 4 * (1 + (t - 2) * (1/2)) = 2 * t`!
          have ht2 : (2 : ℝ) ≤ 1 / s0 := by
            rw [le_div_iff₀ hs0_pos]; linarith
          have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
            have h1 := Real.add_one_le_exp (1 / 2 : ℝ)
            -- `exp(1/2) < 2` since `(exp(1/2))^2 = e < 4` (using `Real.exp_one_lt_d9`!)
            have he2 : Real.exp (1 / 2 : ℝ) < 2 := by
              have hsq : (Real.exp (1 / 2 : ℝ)) ^ (2 : ℕ) < (2 : ℝ) ^ (2 : ℕ) := by
                rw [← Real.exp_nat_mul]; norm_num; linarith [Real.exp_one_lt_d9]
              exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) hsq
            have hl := Real.log_lt_log (Real.exp_pos _) he2
            rw [Real.log_exp] at hl; linarith
          have hstep : 2 * (1 / s0) ≤ a / 2 := by
            have ha2_eq : a / 2 = 4 * Real.exp ((1 / s0 - 2) * Real.log 2) := by
              have h1 : (1 / s0) * Real.log 2 = Real.log (a / 2) := by
                dsimp only [s0]; field_simp [ne_of_gt hlp]
              have h4e : (4 : ℝ) = Real.exp (2 * Real.log 2) := by
                rw [show (2 : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ (2 : ℕ)) by rw [Real.log_pow]; norm_num,
                  Real.exp_log (by norm_num)]; norm_num
              rw [h4e, ← Real.exp_add, show 2 * Real.log 2 + (1 / s0 - 2) * Real.log 2 = (1 / s0) * Real.log 2 by ring,
                h1, Real.exp_log (by linarith)]
            rw [ha2_eq]
            have hexp := Real.add_one_le_exp ((1 / s0 - 2) * Real.log 2)
            have hmul : (1 / s0 - 2) * (1 / 2 : ℝ) ≤ (1 / s0 - 2) * Real.log 2 :=
              mul_le_mul_of_nonneg_left hlog2_ge (by linarith)
            linarith
          rw [div_le_div_iff₀ ha0 (by norm_num : (0 : ℝ) < 2)]
          have hmul := mul_le_mul_of_nonneg_right hstep (le_of_lt hs0_pos)
          have hrew : 2 * (1 / s0) * s0 = 2 := by field_simp [ne_of_gt hs0_pos]
          linarith
        linarith
      · push Not at ha8
        -- `a < 8`, and `s0 < 2/3`!
        by_cases ha6 : 6 ≤ a
        · -- `6 ≤ a < 8`: `1/2 < s0 < 1` AND `F_a(1/2) ≤ F_6(1/2) < 1`, so by convexity `F_a(s0) < 1`!
          rw [← hterm2, ← ruelleZetaChar_eq_exp_sum ha2 s0]
          have hs0_gt_half : 1 / 2 < s0 := by
            dsimp only [s0]; rw [lt_div_iff₀ hlp]
            have h4 : a / 2 < 4 := by linarith
            have hl4 := Real.log_lt_log (by linarith) h4
            have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
              rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
            linarith
          have hF_half : ruelleZetaChar a (1 / 2) < 1 := by
            have hmono : ruelleZetaChar a (1 / 2) ≤ ruelleZetaChar 6 (1 / 2) := by
              unfold ruelleZetaChar
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              have hexp : a ^ ((1 / 2 : ℝ) - 1) ≤ (6 : ℝ) ^ ((1 / 2 : ℝ) - 1) := by
                rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg (by linarith),
                  Real.rpow_neg (by norm_num)]
                exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by norm_num) ha6 (by norm_num))
              linarith
            have h6_half : ruelleZetaChar 6 (1 / 2) < 1 := by
              unfold ruelleZetaChar
              rw [Real.rpow_neg (by norm_num), show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num,
                Real.rpow_neg (by norm_num)]
              have h6r : ((6 : ℝ) ^ (1 / 2 : ℝ))⁻¹ < 41 / 100 := by
                rw [inv_lt_comm₀ (by positivity) (by norm_num)]
                have hsq : ((41 / 100 : ℝ)⁻¹) ^ (2 : ℕ) < ((6 : ℝ) ^ (1 / 2 : ℝ)) ^ (2 : ℕ) := by
                  conv_rhs => rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
                  norm_num
                exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
              have h2r : (1 + 41 / 100 : ℝ) < (2 : ℝ) ^ (1 / 2 : ℝ) := by
                have hsq : (1 + 41 / 100 : ℝ) ^ (2 : ℕ) < ((2 : ℝ) ^ (1 / 2 : ℝ)) ^ (2 : ℕ) := by
                  conv_rhs => rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
                  norm_num
                exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
              have h2pos : (0 : ℝ) < (2 : ℝ) ^ (1 / 2 : ℝ) := by positivity
              calc ((2 : ℝ) ^ (1 / 2 : ℝ))⁻¹ * (1 + ((6 : ℝ) ^ (1 / 2 : ℝ))⁻¹)
                  < ((2 : ℝ) ^ (1 / 2 : ℝ))⁻¹ * (2 : ℝ) ^ (1 / 2 : ℝ) :=
                    mul_lt_mul_of_pos_left (by linarith) (inv_pos.mpr h2pos)
                _ = 1 := inv_mul_cancel₀ (ne_of_gt h2pos)
            linarith
          have hu : 0 < (1 - s0) / (1 / 2) := by positivity
          have hv : 0 < (s0 - 1 / 2) / (1 / 2) := by positivity
          have huv : (1 - s0) / (1 / 2) + (s0 - 1 / 2) / (1 / 2) = 1 := by ring
          have h := hsc.2 (Set.mem_univ (1 / 2)) (Set.mem_univ 1) (by norm_num) hu hv huv
          simp only [smul_eq_mul, hF1] at h
          have harg : (1 - s0) / (1 / 2) * (1 / 2) + (s0 - 1 / 2) / (1 / 2) * 1 = s0 := by ring
          rw [harg] at h
          have hle : (1 - s0) / (1 / 2) * ruelleZetaChar a (1 / 2) + (s0 - 1 / 2) / (1 / 2) * 1 <
              (1 - s0) / (1 / 2) * 1 + (s0 - 1 / 2) / (1 / 2) * 1 := by nlinarith
          linarith
        · push Not at ha6
          -- `5 ≤ a < 6` AND `s0 < 2/3` ⇒ `a > 56568 / 10000` (`a^2 > 32`) AND `s0 > 17 / 27` (`3^17 < 2^27`)!
          have ha_gt : 56568 / 10000 < a := by
            have h32 : 3 * Real.log 2 < 2 * Real.log (a / 2) := by
              have h1 := (div_lt_iff₀ hlp).mp hge23
              linarith
            have hpow : (8 : ℝ) < (a / 2) ^ (2 : ℕ) := by
              have hl : Real.log (8 : ℝ) < Real.log ((a / 2) ^ (2 : ℕ)) := by
                rw [Real.log_pow, show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow]
                norm_num; linarith
              exact (Real.log_lt_log_iff (by norm_num) (by positivity)).mp hl
            have hsq : (56568 / 10000 : ℝ) ^ (2 : ℕ) < a ^ (2 : ℕ) := by nlinarith
            exact lt_of_pow_lt_pow_left₀ 2 (by linarith) hsq
          have hs0_gt : (17 / 27 : ℝ) < s0 := by
            dsimp only [s0]; rw [lt_div_iff₀ hlp]
            have hl3 : Real.log (a / 2) < Real.log 3 := Real.log_lt_log (by linarith) (by linarith)
            have h1727 : (17 : ℝ) * Real.log 3 < (27 : ℝ) * Real.log 2 := by
              have h := Real.log_lt_log (by positivity : (0 : ℝ) < (3 : ℝ) ^ (17 : ℕ))
                (by norm_num : (3 : ℝ) ^ (17 : ℕ) < (2 : ℝ) ^ (27 : ℕ))
              rw [Real.log_pow, Real.log_pow] at h; norm_num at h; exact h
            nlinarith
          have h2a_lt : 2 / a < 20000 / 56568 := by
            rw [div_lt_div_iff₀ ha0 (by norm_num)]; linarith
          have hexp_lt : Real.exp ((-Real.log 2) * s0) < 6464 / 10000 := by
            have hlt1 : Real.exp ((-Real.log 2) * s0) < (2 : ℝ) ^ (-(17 / 27 : ℝ)) := by
              rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
              apply Real.exp_lt_exp.mpr
              have hlog2p : 0 < Real.log 2 := Real.log_pos (by norm_num)
              nlinarith
            have hlt2 : (2 : ℝ) ^ (-(17 / 27 : ℝ)) < 6464 / 10000 := by
              rw [Real.rpow_neg (by norm_num), inv_lt_comm₀ (by positivity) (by norm_num)]
              have hp27 : ((6464 / 10000 : ℝ)⁻¹) ^ (27 : ℕ) < ((2 : ℝ) ^ (17 / 27 : ℝ)) ^ (27 : ℕ) := by
                conv_rhs => rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
                norm_num
              exact lt_of_pow_lt_pow_left₀ 27 (by positivity) hp27
            linarith
          linarith
  -- Existence of `s_star ∈ (0, 2/3)` via IVT on `[0, 2/3]`!
  have hcont : Continuous (ruelleZetaChar a) := by
    have hfun : ruelleZetaChar a = fun s => Real.exp ((-Real.log 2) * s) + a⁻¹ * Real.exp (Real.log (a / 2) * s) :=
      funext (ruelleZetaChar_eq_exp_sum ha2)
    rw [hfun]; fun_prop
  have hmem : (1 : ℝ) ∈ Set.Icc (ruelleZetaChar a (2 / 3)) (ruelleZetaChar a 0) :=
    ⟨le_of_lt hF_23, le_of_lt hF0⟩
  obtain ⟨s_star, ⟨hs0, hs23⟩, hFs⟩ :=
    intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 2 / 3) hcont.continuousOn hmem
  have hs_pos : 0 < s_star := by
    rcases eq_or_lt_of_le hs0 with h0 | hlt
    · rw [← h0] at hFs; linarith
    · exact hlt
  have hs_lt23 : s_star < 2 / 3 := by
    rcases eq_or_lt_of_le hs23 with h23 | hlt
    · rw [h23] at hFs; linarith
    · exact hlt
  have hs_lt1 : s_star < 1 := by linarith
  -- Strict convexity consequences on `F_a` around roots `s_star < 1`!
  have hF_lt_mid : ∀ s : ℝ, s_star < s → s < 1 → ruelleZetaChar a s < 1 := by
    intro s hlo hhi
    have hd_pos : 0 < 1 - s_star := by linarith
    have hd_ne : 1 - s_star ≠ 0 := ne_of_gt hd_pos
    have hu : 0 < (1 - s) / (1 - s_star) := div_pos (by linarith) hd_pos
    have hv : 0 < (s - s_star) / (1 - s_star) := div_pos (by linarith) hd_pos
    have huv : (1 - s) / (1 - s_star) + (s - s_star) / (1 - s_star) = 1 := by
      field_simp [hd_ne]; ring
    have h := hsc.2 (Set.mem_univ s_star) (Set.mem_univ 1) (by linarith) hu hv huv
    simp only [smul_eq_mul, hFs, hF1] at h
    have harg : (1 - s) / (1 - s_star) * s_star + (s - s_star) / (1 - s_star) * 1 = s := by
      field_simp [hd_ne]; ring
    rw [harg] at h; linarith
  have hF_gt_left : ∀ s : ℝ, s < s_star → 1 < ruelleZetaChar a s := by
    intro s hlt
    have hd_pos : 0 < 1 - s := by linarith
    have hd_ne : 1 - s ≠ 0 := ne_of_gt hd_pos
    have hu : 0 < (1 - s_star) / (1 - s) := div_pos (by linarith) hd_pos
    have hv : 0 < (s_star - s) / (1 - s) := div_pos (by linarith) hd_pos
    have huv : (1 - s_star) / (1 - s) + (s_star - s) / (1 - s) = 1 := by
      field_simp [hd_ne]; ring
    have h := hsc.2 (Set.mem_univ s) (Set.mem_univ 1) (by linarith) hu hv huv
    simp only [smul_eq_mul, hF1] at h
    have harg : (1 - s_star) / (1 - s) * s + (s_star - s) / (1 - s) * 1 = s_star := by
      field_simp [hd_ne]; ring
    rw [harg, hFs] at h
    have hmul := mul_lt_mul_of_pos_left h hd_pos
    have hrew : (1 - s) * ((1 - s_star) / (1 - s) * ruelleZetaChar a s + (s_star - s) / (1 - s) * 1) =
        (1 - s_star) * ruelleZetaChar a s + (s_star - s) := by field_simp [hd_ne]
    nlinarith
  have hF_gt_right : ∀ s : ℝ, 1 < s → 1 < ruelleZetaChar a s := by
    intro s hgt
    have hd_pos : 0 < s - s_star := by linarith
    have hd_ne : s - s_star ≠ 0 := ne_of_gt hd_pos
    have hu : 0 < (s - 1) / (s - s_star) := div_pos (by linarith) hd_pos
    have hv : 0 < (1 - s_star) / (s - s_star) := div_pos (by linarith) hd_pos
    have huv : (s - 1) / (s - s_star) + (1 - s_star) / (s - s_star) = 1 := by
      field_simp [hd_ne]; ring
    have h := hsc.2 (Set.mem_univ s_star) (Set.mem_univ s) (by linarith) hu hv huv
    simp only [smul_eq_mul, hFs] at h
    have harg : (s - 1) / (s - s_star) * s_star + (1 - s_star) / (s - s_star) * s = 1 := by
      field_simp [hd_ne]; ring
    rw [harg, hF1] at h
    have hmul := mul_lt_mul_of_pos_left h hd_pos
    have hrew : (s - s_star) * ((s - 1) / (s - s_star) * 1 + (1 - s_star) / (s - s_star) * ruelleZetaChar a s) =
        (s - 1) + (1 - s_star) * ruelleZetaChar a s := by field_simp [hd_ne]
    nlinarith
  have hMs : ruelleZetaMult a s_star = 1 :=
    (ruelleZetaMult_cmp_one_iff (ruelleZetaDen_pos_of_lt_pole ha2 (by linarith))).1.mpr hFs
  have hs_lt_log : s_star < Real.log 2 / Real.log (a / 2) := by
    by_contra hge
    push Not at hge
    rcases eq_or_lt_of_le hge with hEq | hLt
    · rw [← hEq] at hFs; linarith
    · linarith [hF_gt_left _ hLt]
  refine ⟨s_star, ⟨⟨hs_pos, hs_lt1, hMs⟩, ?_, ?_, ?_, hs_lt23, hs_lt_log, ?_, ?_⟩, ?_⟩
  · intro s _ hlt
    exact (ruelleZetaMult_cmp_one_iff (ruelleZetaDen_pos_of_lt_pole ha2 (by linarith))).2.2.mpr
      (hF_gt_left s hlt)
  · intro s hlo hhi
    exact (ruelleZetaMult_cmp_one_iff (ruelleZetaDen_pos_of_lt_pole ha2 (by linarith))).2.1.mpr
      (hF_lt_mid s hlo hhi)
  · intro s hgt hlt
    exact (ruelleZetaMult_cmp_one_iff (ruelleZetaDen_pos_of_lt_pole ha2 hlt)).2.2.mpr
      (hF_gt_right s hgt)
  · -- `a = 5 ⇒ 1 / 2 < s_star` (via `ruelleZetaChar 5 (1 / 2) > 1`!)
    intro ha5; subst ha5
    have hF5_half : 1 < ruelleZetaChar 5 (1 / 2) := by
      unfold ruelleZetaChar
      rw [Real.rpow_neg (by norm_num), show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num,
        Real.rpow_neg (by norm_num)]
      have h5r : 44 / 100 < ((5 : ℝ) ^ (1 / 2 : ℝ))⁻¹ := by
        rw [lt_inv_comm₀ (by norm_num) (by positivity)]
        have hsq : ((5 : ℝ) ^ (1 / 2 : ℝ)) ^ (2 : ℕ) < ((44 / 100 : ℝ)⁻¹) ^ (2 : ℕ) := by
          conv_lhs => rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          norm_num
        exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) hsq
      have h2r : (2 : ℝ) ^ (1 / 2 : ℝ) < 1 + 44 / 100 := by
        have hsq : ((2 : ℝ) ^ (1 / 2 : ℝ)) ^ (2 : ℕ) < (1 + 44 / 100 : ℝ) ^ (2 : ℕ) := by
          conv_lhs => rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          norm_num
        exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) hsq
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ (1 / 2 : ℝ) := by positivity
      calc (1 : ℝ) = ((2 : ℝ) ^ (1 / 2 : ℝ))⁻¹ * (2 : ℝ) ^ (1 / 2 : ℝ) := (inv_mul_cancel₀ (ne_of_gt h2pos)).symm
        _ < ((2 : ℝ) ^ (1 / 2 : ℝ))⁻¹ * (1 + ((5 : ℝ) ^ (1 / 2 : ℝ))⁻¹) :=
          mul_lt_mul_of_pos_left (by linarith) (inv_pos.mpr h2pos)
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with hEq | hLt
    · rw [hEq] at hFs; linarith
    · linarith [hF_lt_mid (1 / 2) hLt (by norm_num)]
  · -- `a = 7 ⇒ 1 / 3 < s_star < 1 / 2`!
    intro ha7; subst ha7
    have hF7_third : 1 < ruelleZetaChar 7 (1 / 3) := by
      unfold ruelleZetaChar
      rw [Real.rpow_neg (by norm_num), show (1 / 3 : ℝ) - 1 = -(2 / 3 : ℝ) by norm_num,
        Real.rpow_neg (by norm_num)]
      have h7r : 27 / 100 < ((7 : ℝ) ^ (2 / 3 : ℝ))⁻¹ := by
        rw [lt_inv_comm₀ (by norm_num) (by positivity)]
        have hc : ((7 : ℝ) ^ (2 / 3 : ℝ)) ^ (3 : ℕ) < ((27 / 100 : ℝ)⁻¹) ^ (3 : ℕ) := by
          conv_lhs => rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          norm_num
        exact lt_of_pow_lt_pow_left₀ 3 (by norm_num) hc
      have h2r : (2 : ℝ) ^ (1 / 3 : ℝ) < 1 + 27 / 100 := by
        have hc : ((2 : ℝ) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) < (1 + 27 / 100 : ℝ) ^ (3 : ℕ) := by
          conv_lhs => rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          norm_num
        exact lt_of_pow_lt_pow_left₀ 3 (by norm_num) hc
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ (1 / 3 : ℝ) := by positivity
      calc (1 : ℝ) = ((2 : ℝ) ^ (1 / 3 : ℝ))⁻¹ * (2 : ℝ) ^ (1 / 3 : ℝ) := (inv_mul_cancel₀ (ne_of_gt h2pos)).symm
        _ < ((2 : ℝ) ^ (1 / 3 : ℝ))⁻¹ * (1 + ((7 : ℝ) ^ (2 / 3 : ℝ))⁻¹) :=
          mul_lt_mul_of_pos_left (by linarith) (inv_pos.mpr h2pos)
    have hF7_half : ruelleZetaChar 7 (1 / 2) < 1 := by
      unfold ruelleZetaChar
      rw [Real.rpow_neg (by norm_num), show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num,
        Real.rpow_neg (by norm_num)]
      have h7r : ((7 : ℝ) ^ (1 / 2 : ℝ))⁻¹ < 38 / 100 := by
        rw [inv_lt_comm₀ (by positivity) (by norm_num)]
        have hsq : ((38 / 100 : ℝ)⁻¹) ^ (2 : ℕ) < ((7 : ℝ) ^ (1 / 2 : ℝ)) ^ (2 : ℕ) := by
          conv_rhs => rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          norm_num
        exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
      have h2r : (1 + 38 / 100 : ℝ) < (2 : ℝ) ^ (1 / 2 : ℝ) := by
        have hsq : (1 + 38 / 100 : ℝ) ^ (2 : ℕ) < ((2 : ℝ) ^ (1 / 2 : ℝ)) ^ (2 : ℕ) := by
          conv_rhs => rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          norm_num
        exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ (1 / 2 : ℝ) := by positivity
      calc ((2 : ℝ) ^ (1 / 2 : ℝ))⁻¹ * (1 + ((7 : ℝ) ^ (1 / 2 : ℝ))⁻¹)
          < ((2 : ℝ) ^ (1 / 2 : ℝ))⁻¹ * (2 : ℝ) ^ (1 / 2 : ℝ) :=
            mul_lt_mul_of_pos_left (by linarith) (inv_pos.mpr h2pos)
        _ = 1 := inv_mul_cancel₀ (ne_of_gt h2pos)
    refine ⟨?_, ?_⟩
    · by_contra hle; push Not at hle
      rcases eq_or_lt_of_le hle with hEq | hLt
      · rw [hEq] at hFs; linarith
      · linarith [hF_lt_mid (1 / 3) hLt (by norm_num)]
    · by_contra hge; push Not at hge
      rcases eq_or_lt_of_le hge with hEq | hLt
      · rw [← hEq] at hFs; linarith
      · linarith [hF_gt_left (1 / 2) hLt]
  · -- Uniqueness of `s_star`
    intro s' hs'
    obtain ⟨⟨_, hs'1, hMs'⟩, _⟩ := hs'
    have hFs' : ruelleZetaChar a s' = 1 :=
      (ruelleZetaMult_cmp_one_iff (ruelleZetaDen_pos_of_lt_pole ha2 (by linarith))).1.mp hMs'
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · linarith [hF_gt_left s' hlt]
    · linarith [hF_lt_mid s' hgt hs'1]

end ReverseTreeRuelleZetaCriticality

/-!
## §3. Exact Mersenne-Prime `a`-Adic Sphere vs `5x + 1` Closed Unit Ball & Complete `5`-Adic Density (`[JC3A]`++)
-/

section MersenneSphereVsFiveAdicDensity

/-- Compressed `a x + 1` map on `ℕ`: `n / 2` if even, `(a * n + 1) / 2` if odd. -/
def affCompStepNat (a n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (a * n + 1) / 2

/-- Basin `B_a(1)` of `1` under the compressed `a x + 1` map on `ℕ`. -/
def affReachesOne (a n : ℕ) : Prop :=
  ∃ m : ℕ, (affCompStepNat a)^[m] n = 1

/-- Computable trajectory prefix numerator `M(a, m, n) ∈ ℕ` so `Φ_a(n) = M + 2^m · Φ_a(T_a^m n)`. -/
def affPhiPrefixNat (a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | m + 1, n => (if n % 2 = 0 then 0 else 1) + 2 * affPhiPrefixNat a m (affCompStepNat a n)

private theorem two_dvd_natCast_b9 (n : ℕ) : (2 : ℤ_[2]) ∣ (n : ℤ_[2]) ↔ n % 2 = 0 := by
  have h1 : (2 : ℤ_[2]) ∣ (n : ℤ_[2]) ↔ ‖((n : ℤ) : ℤ_[2])‖ < 1 := by
    simpa using (PadicInt.norm_lt_one_iff_dvd (p := 2) (n : ℤ_[2])).symm
  rw [h1, PadicInt.norm_int_lt_one_iff_dvd]
  omega

private theorem affStep2_nat_eq_b9 {a : ℕ} (ha : Odd (a : ℤ)) (n : ℕ) :
    affStep2 (a : ℤ) 1 ha (by decide : Odd (1 : ℤ)) (n : ℤ_[2]) = ((affCompStepNat a n : ℕ) : ℤ_[2]) := by
  have ha_odd : a % 2 = 1 := by rcases ha with ⟨k, hk⟩; omega
  by_cases hev : n % 2 = 0
  · have hdvd : (2 : ℤ_[2]) ∣ (n : ℤ_[2]) := (two_dvd_natCast_b9 n).mpr hev
    have h2eq := affStep2_even ha (by decide : Odd (1 : ℤ)) hdvd
    apply mul_left_cancel₀ two_ne_zero_padic
    rw [h2eq]
    unfold affCompStepNat; simp only [hev, ↓reduceIte]
    have hnat : n = 2 * (n / 2) := by omega
    exact_mod_cast hnat
  · have hndvd : ¬ (2 : ℤ_[2]) ∣ (n : ℤ_[2]) := fun hd => hev ((two_dvd_natCast_b9 n).mp hd)
    have h2eq := affStep2_odd ha (by decide : Odd (1 : ℤ)) hndvd
    apply mul_left_cancel₀ two_ne_zero_padic
    rw [h2eq]
    unfold affCompStepNat; simp only [hev, ↓reduceIte]
    have hnat : a * n + 1 = 2 * ((a * n + 1) / 2) := by
      have hn1 : n % 2 = 1 := by omega
      have hmul : (a * n) % 2 = 1 := by rw [Nat.mul_mod, ha_odd, hn1]
      omega
    have hcast : (((a * n + 1 : ℕ) : ℤ_[2])) = 2 * ((((a * n + 1) / 2 : ℕ) : ℤ_[2])) := by
      exact_mod_cast hnat
    push_cast at hcast; exact hcast

private theorem affPhi_nat_unroll_b9 {a : ℕ} (ha : Odd (a : ℤ)) (m n : ℕ) :
    affPhi (a : ℤ) 1 ha (by decide : Odd (1 : ℤ)) (n : ℤ_[2]) =
      (affPhiPrefixNat a m n : ℤ_[2]) +
        (2 : ℤ_[2]) ^ m * affPhi (a : ℤ) 1 ha (by decide : Odd (1 : ℤ)) (((affCompStepNat a)^[m] n : ℕ) : ℤ_[2]) := by
  induction m generalizing n with
  | zero => simp [affPhiPrefixNat]
  | succ m ih =>
    rw [Function.iterate_succ_apply, affPhiPrefixNat]
    have hstep_eq := affStep2_nat_eq_b9 ha n
    by_cases hev : n % 2 = 0
    · simp only [hev, ↓reduceIte, zero_add]
      have hdvd : (2 : ℤ_[2]) ∣ (n : ℤ_[2]) := (two_dvd_natCast_b9 n).mpr hev
      rw [affPhi_step_even ha (by decide : Odd (1 : ℤ)) hdvd, hstep_eq, ih (affCompStepNat a n)]
      push_cast; rw [pow_succ']; ring
    · simp only [hev, ↓reduceIte]
      have hndvd : ¬ (2 : ℤ_[2]) ∣ (n : ℤ_[2]) := fun hd => hev ((two_dvd_natCast_b9 n).mp hd)
      rw [affPhi_step_odd ha (by decide : Odd (1 : ℤ)) hndvd, hstep_eq, ih (affCompStepNat a n)]
      push_cast; rw [pow_succ']; ring

/-- **Exact Mersenne-Prime `a`-Adic Sphere Theorem (`[JC3A]`++)**:
for EVERY `t ≥ 2` such that `a := 2 ^ t - 1` is prime (`3, 7, 31, 127, 8191, ...`):
1. **`(a : ℤ_[2]) * affPhi (a : ℤ) 1 ha hb 1 = -1`** (exact `2`-adic fixed value `Φ_a(1) = -1/a`),
2. For EVERY `n : ℕ` with `affReachesOne a n` (`n ∈ B_a(1)`), there exists a **UNIQUE** `q : ℚ` with
   `(q : ℚ_[2]) = (affPhi (a : ℤ) 1 ha hb (n : ℤ_[2]) : ℚ_[2])`, AND its `a`-adic norm is locked
   constantly on the sphere **`‖(q : ℚ_[a])‖ = (a : ℝ)`** (distance `a` from `ℤ_[a]`!)! -/
theorem mersenne_prime_affPhi_exact_a_adic_sphere {t : ℕ} (ht : 2 ≤ t)
    (hp : Nat.Prime (2 ^ t - 1)) :
    let a : ℕ := 2 ^ t - 1
    let _ : Fact (Nat.Prime a) := ⟨hp⟩
    have ha : Odd (a : ℤ) := by
      have h2t : 2 ∣ 2 ^ t := dvd_pow_self 2 (by omega)
      have hge : 1 ≤ 2 ^ t := Nat.one_le_pow t 2 (by decide)
      refine ⟨(2 ^ (t - 1) - 1 : ℕ), ?_⟩
      have h1 : 2 ^ t = 2 * 2 ^ (t - 1) := by
        conv_lhs => rw [show t = (t - 1) + 1 by omega, pow_succ']
      dsimp only [a]; omega
    (a : ℤ_[2]) * affPhi (a : ℤ) 1 ha (by decide : Odd (1 : ℤ)) 1 = -1 ∧
    ∀ n : ℕ, affReachesOne a n →
      ∃! q : ℚ,
        (q : ℚ_[2]) = (affPhi (a : ℤ) 1 ha (by decide : Odd (1 : ℤ)) (n : ℤ_[2]) : ℚ_[2]) ∧
        ‖(q : ℚ_[a])‖ = (a : ℝ) := by
  dsimp only
  set a : ℕ := 2 ^ t - 1
  have : Fact (Nat.Prime a) := ⟨hp⟩
  have hge4 : 4 ≤ 2 ^ t := by
    calc 4 = 2 ^ 2 := by decide
      _ ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) ht
  have ha : Odd (a : ℤ) := by
    have h1 : 2 ^ t = 2 * 2 ^ (t - 1) := by
      conv_lhs => rw [show t = (t - 1) + 1 by omega, pow_succ']
    refine ⟨(2 ^ (t - 1) - 1 : ℕ), ?_⟩
    dsimp only [a]; omega
  -- Step 1: `(affCompStepNat a)^[t] 1 = 1` with `affPhiPrefixNat a t 1 = 1`!
  have hstep1 : affCompStepNat a 1 = 2 ^ (t - 1) := by
    unfold affCompStepNat
    simp only [Nat.one_mod, one_ne_zero, ↓reduceIte, mul_one]
    have h1 : 2 ^ t = 2 * 2 ^ (t - 1) := by
      conv_lhs => rw [show t = (t - 1) + 1 by omega, pow_succ']
    dsimp only [a]; omega
  have hhalve : ∀ r : ℕ, (affCompStepNat a)^[r] (2 ^ r) = 1 ∧ affPhiPrefixNat a r (2 ^ r) = 0 := by
    intro r
    induction r with
    | zero => simp [affPhiPrefixNat]
    | succ r ih =>
      have h2r : affCompStepNat a (2 ^ (r + 1)) = 2 ^ r := by
        unfold affCompStepNat
        have hev : 2 ^ (r + 1) % 2 = 0 := by rw [pow_succ']; omega
        simp only [hev, ↓reduceIte]
        rw [pow_succ']; omega
      rw [Function.iterate_succ_apply, affPhiPrefixNat, h2r]
      have hev : 2 ^ (r + 1) % 2 = 0 := by rw [pow_succ']; omega
      simp only [hev, ↓reduceIte, zero_add, ih.1, ih.2, mul_zero, and_self]
  have hcyc1 : (affCompStepNat a)^[t] 1 = 1 := by
    have ht_eq : t = (t - 1) + 1 := by omega
    rw [ht_eq, Function.iterate_succ_apply, hstep1]
    exact (hhalve (t - 1)).1
  have hpre1 : affPhiPrefixNat a t 1 = 1 := by
    have ht_eq : t = (t - 1) + 1 := by omega
    rw [ht_eq, affPhiPrefixNat, hstep1, (hhalve (t - 1)).2]
    simp
  have hPhi1 : (a : ℤ_[2]) * affPhi (a : ℤ) 1 ha (by decide : Odd (1 : ℤ)) 1 = -1 := by
    have hu := affPhi_nat_unroll_b9 ha t 1
    rw [hcyc1, hpre1] at hu
    simp only [Nat.cast_one] at hu
    have ha_eq : (a : ℤ_[2]) = (2 : ℤ_[2]) ^ t - 1 := by
      have hnat : a + 1 = 2 ^ t := by dsimp only [a]; omega
      have hc : (a : ℤ_[2]) + 1 = (2 : ℤ_[2]) ^ t := by exact_mod_cast hnat
      linear_combination hc
    rw [ha_eq]
    linear_combination -hu
  refine ⟨hPhi1, ?_⟩
  intro n ⟨m, hm⟩
  set M : ℕ := affPhiPrefixNat a m n
  set numZ : ℤ := (a : ℤ) * (M : ℤ) - (2 : ℤ) ^ m
  set q : ℚ := (numZ : ℚ) / (a : ℚ)
  have ha_ne0_Q : (a : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have ha_ne0_Q2 : (a : ℚ_[2]) ≠ 0 := by exact_mod_cast hp.ne_zero
  have ha_Phi_n : (a : ℤ_[2]) * affPhi (a : ℤ) 1 ha (by decide : Odd (1 : ℤ)) (n : ℤ_[2]) = (numZ : ℤ_[2]) := by
    have hu := affPhi_nat_unroll_b9 ha m n
    rw [hm, Nat.cast_one] at hu
    have hmul := congrArg (fun z : ℤ_[2] => (a : ℤ_[2]) * z) hu
    dsimp only [numZ, M]
    push_cast
    linear_combination hmul + (2 : ℤ_[2]) ^ m * hPhi1
  have hq_Q2 : (q : ℚ_[2]) = (affPhi (a : ℤ) 1 ha (by decide : Odd (1 : ℤ)) (n : ℤ_[2]) : ℚ_[2]) := by
    have hZ := congrArg (fun z : ℤ_[2] => (z : ℚ_[2])) ha_Phi_n
    simp only [PadicInt.coe_mul] at hZ
    dsimp only [q]
    push_cast at hZ ⊢
    rw [div_eq_iff ha_ne0_Q2]
    linear_combination -hZ
  -- Compute `‖(q : ℚ_[a])‖ = (a : ℝ)` since `a` is odd prime ⇒ `a ∤ numZ`!
  have hq_norm : ‖(q : ℚ_[a])‖ = (a : ℝ) := by
    have ha_odd : a % 2 = 1 := by rcases ha with ⟨k, hk⟩; omega
    have hndvd_num : ¬ (a : ℤ) ∣ numZ := by
      intro hd
      have h2m : (a : ℤ) ∣ (2 : ℤ) ^ m := by
        have : (2 : ℤ) ^ m = (a : ℤ) * (M : ℤ) - numZ := by dsimp only [numZ]; ring
        rw [this]; exact dvd_sub (dvd_mul_right _ _) hd
      have h2m_nat : a ∣ 2 ^ m := by exact_mod_cast h2m
      have hd2 : a ∣ 2 := hp.dvd_of_dvd_pow h2m_nat
      have hle2 : a ≤ 2 := Nat.le_of_dvd (by decide) hd2
      omega
    have hnorm_num : ‖(numZ : ℚ_[a])‖ = 1 := by
      rw [← PadicInt.norm_intCast_eq_padic_norm (p := a) numZ]
      have hnot_lt : ¬ ‖(numZ : ℤ_[a])‖ < 1 := by
        rw [PadicInt.norm_int_lt_one_iff_dvd]; exact hndvd_num
      exact le_antisymm (PadicInt.norm_le_one _) (not_lt.mp hnot_lt)
    have hnorm_a : ‖(a : ℚ_[a])‖ = (a : ℝ)⁻¹ := Padic.norm_p
    dsimp only [q]
    push_cast
    rw [norm_div, hnorm_num, hnorm_a, one_div, inv_inv]
  refine ⟨q, ⟨hq_Q2, hq_norm⟩, ?_⟩
  intro q' ⟨hq'_Q2, _⟩
  exact Rat.cast_injective (α := ℚ_[2]) (hq'_Q2.trans hq_Q2.symm)

/-! ### Elementary `5`-Adic Hensel Lifting (`ord_{5^k}(16) = 5^{k - 1}`) & `5x + 1` Complete `5`-Adic Density -/

private theorem sixteen_pow_five_pow_exact_mod_b9 (k : ℕ) :
    5 ^ (k + 1) ∣ (16 ^ (5 ^ k) - 1) ∧ ¬ 5 ^ (k + 2) ∣ (16 ^ (5 ^ k) - 1) := by
  induction k with
  | zero => decide
  | succ k ih =>
    obtain ⟨hd, hnd⟩ := ih
    have hge : 1 ≤ 16 ^ (5 ^ k) := Nat.one_le_pow _ 16 (by decide)
    rcases hd with ⟨u, hu⟩
    have hu_nd5 : ¬ 5 ∣ u := by
      intro h5
      rcases h5 with ⟨v, hv⟩
      apply hnd
      refine ⟨v, ?_⟩
      rw [hu, hv, pow_succ]; ring
    have hx_eq : 16 ^ (5 ^ k) = 1 + 5 ^ (k + 1) * u := by omega
    have hpow5 : 16 ^ (5 ^ (k + 1)) = (16 ^ (5 ^ k)) ^ 5 := by
      rw [← pow_mul, pow_succ]
    -- Binomial expansion: `(1 + 5^{k+1} u)^5 - 1 = 5^{k+2} * u * (1 + 5^{k+1} * (...))`!
    have hexp : 16 ^ (5 ^ (k + 1)) - 1 =
        5 ^ (k + 2) * (u + 5 ^ (k + 1) * (2 * u ^ 2 + 2 * 5 ^ (k + 1) * u ^ 3 +
          5 ^ (2 * k + 2) * u ^ 4 + 5 ^ (3 * k + 2) * u ^ 5)) := by
      have hZ : (16 ^ (5 ^ (k + 1)) : ℕ) =
          1 + 5 ^ (k + 2) * (u + 5 ^ (k + 1) * (2 * u ^ 2 + 2 * 5 ^ (k + 1) * u ^ 3 +
            5 ^ (2 * k + 2) * u ^ 4 + 5 ^ (3 * k + 2) * u ^ 5)) := by
        rw [hpow5, hx_eq]
        have h1 : 5 ^ (k + 2) = 5 * 5 ^ (k + 1) := by rw [pow_succ']
        have h2 : 5 ^ (2 * k + 2) = 5 ^ (k + 1) * 5 ^ (k + 1) := by rw [← pow_add]; congr 1; omega
        have h3 : 5 ^ (3 * k + 2) * 5 = 5 ^ (k + 1) * 5 ^ (k + 1) * 5 ^ (k + 1) := by
          rw [← pow_succ, ← pow_add, ← pow_add]; congr 1; omega
        have h4 : 5 ^ (k + 2) * (5 ^ (k + 1) * (5 ^ (3 * k + 2) * u ^ 5)) =
            (5 ^ (k + 1) * u) ^ 5 := by
          calc 5 ^ (k + 2) * (5 ^ (k + 1) * (5 ^ (3 * k + 2) * u ^ 5))
              = 5 ^ (k + 1) * 5 ^ (k + 1) * (5 ^ (3 * k + 2) * 5) * u ^ 5 := by rw [h1]; ring
            _ = 5 ^ (k + 1) * 5 ^ (k + 1) * (5 ^ (k + 1) * 5 ^ (k + 1) * 5 ^ (k + 1)) * u ^ 5 := by rw [h3]
            _ = (5 ^ (k + 1) * u) ^ 5 := by ring
        calc (1 + 5 ^ (k + 1) * u) ^ 5
            = 1 + 5 * (5 ^ (k + 1) * u) + 10 * (5 ^ (k + 1) * u) ^ 2 +
              10 * (5 ^ (k + 1) * u) ^ 3 + 5 * (5 ^ (k + 1) * u) ^ 4 + (5 ^ (k + 1) * u) ^ 5 := by ring
          _ = 1 + 5 ^ (k + 2) * u + 5 ^ (k + 2) * (5 ^ (k + 1) * (2 * u ^ 2)) +
              5 ^ (k + 2) * (5 ^ (k + 1) * (2 * 5 ^ (k + 1) * u ^ 3)) +
              5 ^ (k + 2) * (5 ^ (k + 1) * (5 ^ (2 * k + 2) * u ^ 4)) +
              5 ^ (k + 2) * (5 ^ (k + 1) * (5 ^ (3 * k + 2) * u ^ 5)) := by
                rw [h4, h1, h2]; ring
          _ = 1 + 5 ^ (k + 2) * (u + 5 ^ (k + 1) * (2 * u ^ 2 + 2 * 5 ^ (k + 1) * u ^ 3 +
              5 ^ (2 * k + 2) * u ^ 4 + 5 ^ (3 * k + 2) * u ^ 5)) := by ring
      omega
    refine ⟨⟨_, hexp⟩, ?_⟩
    intro hbad
    rw [hexp, pow_succ (5 : ℕ) (k + 2)] at hbad
    have h5q : 5 ∣ (u + 5 ^ (k + 1) * (2 * u ^ 2 + 2 * 5 ^ (k + 1) * u ^ 3 +
        5 ^ (2 * k + 2) * u ^ 4 + 5 ^ (3 * k + 2) * u ^ 5)) :=
      (mul_dvd_mul_iff_left (pow_ne_zero (k + 2) (by decide : 5 ≠ 0))).mp hbad
    have h5pow : 5 ∣ 5 ^ (k + 1) := dvd_pow_self 5 (by omega)
    exact hu_nd5 ((Nat.dvd_add_left (dvd_mul_of_dvd_left h5pow _)).mp h5q)

private theorem sixteen_sylow_surjective_mod_five_pow_b9 {k : ℕ} (hk : 1 ≤ k) {y : ℕ} (hy : y % 5 = 1) :
    ∃ m : ℕ, m < 5 ^ (k - 1) ∧ 16 ^ m ≡ y [MOD 5 ^ k] := by
  -- Show `m ↦ 16^m % 5^k` is injective on `Fin (5 ^ (k - 1))` and maps into `{x < 5^k | x % 5 = 1}`!
  have h16_mod5 : ∀ m : ℕ, 16 ^ m % 5 = 1 := by
    intro m; rw [Nat.pow_mod]; norm_num
  have hord : ∀ d : ℕ, 1 ≤ d → d < 5 ^ (k - 1) → ¬ 5 ^ k ∣ (16 ^ d - 1) := by
    intro d hd1 hdlt hdvd
    -- Let `e := multiplicity 5 d`; since `d < 5^{k-1}`, `e ≤ k - 2`!
    -- Then `d = 5^e * q` with `5 ∤ q`, and `16^{5^{k-1}} ≡ 1 mod 5^k` AND `16^d ≡ 1 mod 5^k`,
    -- so `16^{gcd(d, 5^{k-1})} = 16^{5^e} ≡ 1 mod 5^k`, contradicting `¬ 5^{e+2} ∣ (16^{5^e} - 1)` since `e + 2 ≤ k`!
    set e : ℕ := Nat.factorization d 5
    have h5e_dvd : 5 ^ e ∣ d := Nat.ordProj_dvd d 5
    have he_lt : e < k - 1 := by
      have hlt : 5 ^ e < 5 ^ (k - 1) := lt_of_le_of_lt (Nat.le_of_dvd (by omega) h5e_dvd) hdlt
      exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 5)).mp hlt
    have he2_le : e + 2 ≤ k := by omega
    have hcop : Nat.Coprime (d / 5 ^ e) (5 ^ (k - 1 - e)) := by
      have hnd5 : ¬ 5 ∣ (d / 5 ^ e) := by
        intro h5
        have hsucc : 5 ^ (e + 1) ∣ d := by
          rcases h5e_dvd with ⟨q, hq⟩
          rw [hq, Nat.mul_div_cancel_left q (Nat.pow_pos (by decide : 0 < 5))] at h5
          rcases h5 with ⟨r, hr⟩
          exact ⟨r, by rw [hq, hr, pow_succ]; ring⟩
        have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_five (by omega)).mp hsucc
        omega
      exact ((Nat.Prime.coprime_iff_not_dvd Nat.prime_five).mpr hnd5).symm.pow_right _
    have hgcd_eq : Nat.gcd d (5 ^ (k - 1)) = 5 ^ e := by
      rcases h5e_dvd with ⟨q, hq⟩
      have hq_eq : q = d / 5 ^ e := by
        rw [hq, Nat.mul_div_cancel_left q (Nat.pow_pos (by decide : 0 < 5))]
      have hpow_split : 5 ^ (k - 1) = 5 ^ e * 5 ^ (k - 1 - e) := by
        rw [← pow_add, Nat.add_sub_cancel' (le_of_lt he_lt)]
      rw [hq, hpow_split, Nat.gcd_mul_left, hq_eq, hcop.gcd_eq_one, mul_one]
    -- Work in `ZMod (5 ^ k)`: `orderOf (16 : ZMod (5 ^ k))` divides BOTH `d` and `5^{k-1}`, hence divides `5^e`!
    have h16_d : ((16 : ZMod (5 ^ k)) ^ d) = 1 := by
      have hge : 1 ≤ 16 ^ d := Nat.one_le_pow d 16 (by decide)
      have hmod : 16 ^ d ≡ 1 [MOD 5 ^ k] := by
        rcases hdvd with ⟨q, hq⟩
        have h1 : 16 ^ d = 1 + 5 ^ k * q := by omega
        rw [h1, Nat.ModEq, Nat.add_mul_mod_self_left]
      have hcast := (ZMod.natCast_eq_natCast_iff (16 ^ d) 1 (5 ^ k)).mpr hmod
      simpa using hcast
    have h16_5k1 : ((16 : ZMod (5 ^ k)) ^ (5 ^ (k - 1))) = 1 := by
      have hhd := (sixteen_pow_five_pow_exact_mod_b9 (k - 1)).1
      rw [show k - 1 + 1 = k by omega] at hhd
      have hge : 1 ≤ 16 ^ (5 ^ (k - 1)) := Nat.one_le_pow _ 16 (by decide)
      have hmod : 16 ^ (5 ^ (k - 1)) ≡ 1 [MOD 5 ^ k] := by
        rcases hhd with ⟨q, hq⟩
        have h1 : 16 ^ (5 ^ (k - 1)) = 1 + 5 ^ k * q := by omega
        rw [h1, Nat.ModEq, Nat.add_mul_mod_self_left]
      have hcast := (ZMod.natCast_eq_natCast_iff (16 ^ (5 ^ (k - 1))) 1 (5 ^ k)).mpr hmod
      simpa using hcast
    have hord_dvd_d : orderOf (16 : ZMod (5 ^ k)) ∣ d := orderOf_dvd_of_pow_eq_one h16_d
    have hord_dvd_5 : orderOf (16 : ZMod (5 ^ k)) ∣ 5 ^ (k - 1) := orderOf_dvd_of_pow_eq_one h16_5k1
    have hord_dvd_e : orderOf (16 : ZMod (5 ^ k)) ∣ 5 ^ e := by
      rw [← hgcd_eq]; exact Nat.dvd_gcd hord_dvd_d hord_dvd_5
    have h16_e : ((16 : ZMod (5 ^ k)) ^ (5 ^ e)) = 1 := orderOf_dvd_iff_pow_eq_one.mp hord_dvd_e
    have hmod_e : 16 ^ (5 ^ e) ≡ 1 [MOD 5 ^ k] := by
      apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
      simpa using h16_e
    have hdvd_e : 5 ^ k ∣ (16 ^ (5 ^ e) - 1) := by
      have hge : 1 ≤ 16 ^ (5 ^ e) := Nat.one_le_pow _ 16 (by decide)
      exact (Nat.modEq_iff_dvd' hge).mp hmod_e.symm
    have hbad : 5 ^ (e + 2) ∣ (16 ^ (5 ^ e) - 1) := dvd_trans (pow_dvd_pow 5 he2_le) hdvd_e
    exact (sixteen_pow_five_pow_exact_mod_b9 e).2 hbad
  -- Now injectivity + pigeonhole on `S := (Finset.range (5 ^ k)).filter (· % 5 = 1)`!
  set S : Finset ℕ := (Finset.range (5 ^ k)).filter (fun x => x % 5 = 1)
  have hS_card : S.card = 5 ^ (k - 1) := by
    have hbij : S = (Finset.range (5 ^ (k - 1))).image (fun j => 5 * j + 1) := by
      ext x
      simp only [S, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      have h5k : 5 ^ k = 5 * 5 ^ (k - 1) := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
      constructor
      · intro ⟨hlt, hmod⟩
        exact ⟨x / 5, by omega, by omega⟩
      · rintro ⟨j, hj, rfl⟩
        exact ⟨by omega, by omega⟩
    rw [hbij, Finset.card_image_of_injective _ (fun a b h => by omega), Finset.card_range]
  have hf_maps : ∀ m ∈ Finset.range (5 ^ (k - 1)), (16 ^ m % 5 ^ k) ∈ S := by
    intro m _
    simp only [S, Finset.mem_filter, Finset.mem_range]
    refine ⟨Nat.mod_lt _ (Nat.pow_pos (by decide : 0 < 5)), ?_⟩
    have h5dvd : 5 ∣ 5 ^ k := dvd_pow_self 5 (by omega)
    rw [Nat.mod_mod_of_dvd _ h5dvd]
    exact h16_mod5 m
  have hf_inj : Set.InjOn (fun m => 16 ^ m % 5 ^ k) (Finset.range (5 ^ (k - 1)) : Set ℕ) := by
    intro m1 hm1 m2 hm2 heq
    simp only [Finset.mem_coe, Finset.mem_range] at hm1 hm2
    by_contra hne
    have hkill : ∀ a b : ℕ, a < b → b < 5 ^ (k - 1) → 16 ^ a % 5 ^ k = 16 ^ b % 5 ^ k → False := by
      intro a b hab hblt hmeq
      have hmod : 16 ^ a ≡ 16 ^ b [MOD 5 ^ k] := hmeq
      have hcop : Nat.Coprime (16 ^ a) (5 ^ k) :=
        ((by decide : Nat.Coprime 16 5).pow_left a).pow_right k
      have hsplit : 16 ^ b = 16 ^ a * 16 ^ (b - a) := by
        rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hab)]
      have hdiv : 5 ^ k ∣ 16 ^ a * (16 ^ (b - a) - 1) := by
        have hge : 1 ≤ 16 ^ (b - a) := Nat.one_le_pow _ 16 (by decide)
        have hdiff : 16 ^ b - 16 ^ a = 16 ^ a * (16 ^ (b - a) - 1) := by
          rw [hsplit, Nat.mul_sub_left_distrib, mul_one]
        have hle : 16 ^ a ≤ 16 ^ b := Nat.pow_le_pow_right (by decide) (le_of_lt hab)
        rw [← hdiff]
        exact (Nat.modEq_iff_dvd' hle).mp hmod
      have hdvd : 5 ^ k ∣ (16 ^ (b - a) - 1) := hcop.symm.dvd_of_dvd_mul_left hdiv
      exact hord (b - a) (by omega) (by omega) hdvd
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hkill m1 m2 hlt hm2 heq
    · exact hkill m2 m1 hgt hm1 heq.symm
  have himg_eq : (Finset.range (5 ^ (k - 1))).image (fun m => 16 ^ m % 5 ^ k) = S := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨m, hm, rfl⟩
      exact hf_maps m hm
    · rw [Finset.card_image_of_injOn hf_inj, Finset.card_range, hS_card]
  have hy_mem : y % 5 ^ k ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_range]
    refine ⟨Nat.mod_lt _ (Nat.pow_pos (by decide : 0 < 5)), ?_⟩
    rw [Nat.mod_mod_of_dvd _ (dvd_pow_self 5 (by omega))]
    exact hy
  rw [← himg_eq] at hy_mem
  rcases Finset.mem_image.mp hy_mem with ⟨m, hm, hmeq⟩
  exact ⟨m, Finset.mem_range.mp hm, hmeq⟩

/-- **Exact `5x + 1` Closed Unit Ball, Zero-Hitting Family, & COMPLETE `5`-Adic Density Theorem (`[JC3A]`++)**:
1. **`(31 : ℤ_[2]) * affPhi 5 1 ha5 hb1 1 = -3`** (`Φ_5(1) = -3 / 31`),
2. **Closed `5`-Adic Unit Ball (ZERO `5`-Adic Pole on `B_5(1)`)**: for EVERY `n : ℕ` with `affReachesOne 5 n`,
   there is a UNIQUE `q : ℚ` with `(q : ℚ_[2]) = (affPhi 5 1 ha5 hb1 (n : ℤ_[2]) : ℚ_[2])`, satisfying
   `∃ K : ℤ, 31 * q = K` and **`‖(q : ℚ_[5])‖ ≤ 1`**!
3. **Certified Seed `993 ∈ B_5(1)` & Explicit Zero-Hitting Family (`[JC3A]`)**:
   `(affCompStepNat 5)^[24] 993 = 1`, `(31 : ℤ_[2]) * affPhi 5 1 ha5 hb1 (993 : ℤ_[2]) = -16786083`, AND
   for EVERY `k ≥ 1`, there exists `m_k < 5 ^ (k - 1)` such that `n_k := (2 * 16 ^ m_k * 993 - 1) / 5`
   satisfies `affReachesOne 5 n_k` and its exact rational value `q_k` obeys
   **`0 < ‖(q_k : ℚ_[5])‖ ∧ ‖(q_k : ℚ_[5])‖ ≤ (1 / 5 : ℝ) ^ k`**!
4. **COMPLETE `5`-Adic Density in `100%` of `ℤ_[5]`**: for EVERY `z : ℤ_[5]` and EVERY `ε > 0`,
   there exist `n : ℕ` and `q : ℚ` with `affReachesOne 5 n`,
   `(q : ℚ_[2]) = (affPhi 5 1 ha5 hb1 (n : ℤ_[2]) : ℚ_[2])`, and **`‖(q : ℚ_[5]) - (z : ℚ_[5])‖ < ε`**! -/
theorem five_x_plus_one_affPhi_unit_ball_zero_hitting_and_dense_in_Z5 :
    let _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    let ha5 : Odd (5 : ℤ) := by decide
    let hb1 : Odd (1 : ℤ) := by decide
    (31 : ℤ_[2]) * affPhi 5 1 ha5 hb1 1 = -3 ∧
    (∀ n : ℕ, affReachesOne 5 n →
      ∃! q : ℚ,
        (q : ℚ_[2]) = (affPhi 5 1 ha5 hb1 (n : ℤ_[2]) : ℚ_[2]) ∧
        (∃ K : ℤ, (31 : ℚ) * q = (K : ℚ)) ∧
        ‖(q : ℚ_[5])‖ ≤ 1) ∧
    (affReachesOne 5 993 ∧ (31 : ℤ_[2]) * affPhi 5 1 ha5 hb1 (993 : ℤ_[2]) = -16786083) ∧
    (∀ k : ℕ, 1 ≤ k →
      ∃ m : ℕ, m < 5 ^ (k - 1) ∧
        let n_k : ℕ := (2 * 16 ^ m * 993 - 1) / 5
        affReachesOne 5 n_k ∧
        ∃ q : ℚ,
          (q : ℚ_[2]) = (affPhi 5 1 ha5 hb1 (n_k : ℤ_[2]) : ℚ_[2]) ∧
          0 < ‖(q : ℚ_[5])‖ ∧ ‖(q : ℚ_[5])‖ ≤ (1 / 5 : ℝ) ^ k) ∧
    (∀ (z : ℤ_[5]) {ε : ℝ}, 0 < ε →
      ∃ (n : ℕ) (q : ℚ),
        affReachesOne 5 n ∧
        (q : ℚ_[2]) = (affPhi 5 1 ha5 hb1 (n : ℤ_[2]) : ℚ_[2]) ∧
        ‖(q : ℚ_[5]) - (z : ℚ_[5])‖ < ε) := by
  dsimp only
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have ha5 : Odd (5 : ℤ) := by decide
  have hb1 : Odd (1 : ℤ) := by decide
  -- Part 1: `31 * Φ_5(1) = -3` from `1 → 3 → 8 → 4 → 2 → 1` (`5` steps!)
  have hcyc1 : (affCompStepNat 5)^[5] 1 = 1 := by decide
  have hpre1 : affPhiPrefixNat 5 5 1 = 3 := by decide
  have hPhi1 : (31 : ℤ_[2]) * affPhi 5 1 ha5 hb1 1 = -3 := by
    have hu := affPhi_nat_unroll_b9 (a := 5) ha5 5 1
    rw [hcyc1, hpre1] at hu
    simp only [Nat.cast_one, Nat.cast_ofNat] at hu
    linear_combination -hu
  -- Part 2: Closed unit ball `‖(q : ℚ_[5])‖ ≤ 1` for ALL `n ∈ B_5(1)`!
  have hball : ∀ n : ℕ, affReachesOne 5 n →
      ∃! q : ℚ,
        (q : ℚ_[2]) = (affPhi 5 1 ha5 hb1 (n : ℤ_[2]) : ℚ_[2]) ∧
        (∃ K : ℤ, (31 : ℚ) * q = (K : ℚ)) ∧
        ‖(q : ℚ_[5])‖ ≤ 1 := by
    intro n ⟨m, hm⟩
    set M : ℕ := affPhiPrefixNat 5 m n
    set K : ℤ := 31 * (M : ℤ) - 3 * (2 : ℤ) ^ m
    set q : ℚ := (K : ℚ) / 31
    have h31_Phi : (31 : ℤ_[2]) * affPhi 5 1 ha5 hb1 (n : ℤ_[2]) = (K : ℤ_[2]) := by
      have hu := affPhi_nat_unroll_b9 (a := 5) ha5 m n
      rw [hm, Nat.cast_one] at hu
      have hmul := congrArg (fun z : ℤ_[2] => (31 : ℤ_[2]) * z) hu
      dsimp only [K, M]; push_cast
      linear_combination hmul + (2 : ℤ_[2]) ^ m * hPhi1
    have hq_Q2 : (q : ℚ_[2]) = (affPhi 5 1 ha5 hb1 (n : ℤ_[2]) : ℚ_[2]) := by
      have hZ := congrArg (fun z : ℤ_[2] => (z : ℚ_[2])) h31_Phi
      simp only [PadicInt.coe_mul] at hZ
      rw [show ((31 : ℤ_[2]) : ℚ_[2]) = 31 by norm_cast] at hZ
      dsimp only [q]; push_cast at hZ ⊢
      rw [div_eq_iff (by norm_num : (31 : ℚ_[2]) ≠ 0)]
      linear_combination -hZ
    have hq_norm5 : ‖(q : ℚ_[5])‖ ≤ 1 := by
      have h31_n5 : ‖(31 : ℚ_[5])‖ = 1 := by
        change ‖((31 : ℤ) : ℚ_[5])‖ = 1
        rw [← PadicInt.norm_intCast_eq_padic_norm (p := 5) 31]
        have hnot_lt : ¬ ‖((31 : ℤ) : ℤ_[5])‖ < 1 := by
          rw [PadicInt.norm_int_lt_one_iff_dvd]; decide
        exact le_antisymm (PadicInt.norm_le_one _) (not_lt.mp hnot_lt)
      have hK_le1 : ‖(K : ℚ_[5])‖ ≤ 1 := by
        rw [← PadicInt.norm_intCast_eq_padic_norm (p := 5) K]
        exact PadicInt.norm_le_one _
      dsimp only [q]; push_cast; rw [norm_div, h31_n5, div_one]; exact hK_le1
    refine ⟨q, ⟨hq_Q2, ⟨K, by dsimp only [q]; ring⟩, hq_norm5⟩, ?_⟩
    intro q' ⟨hq'_Q2, _⟩
    exact Rat.cast_injective (α := ℚ_[2]) (hq'_Q2.trans hq_Q2.symm)
  -- Part 3: Seed `993 ∈ B_5(1)` (`24` steps, `31 * Φ_5(993) = -16786083`)!
  have h993_24 : (affCompStepNat 5)^[24] 993 = 1 := by decide
  have h993_pre : affPhiPrefixNat 5 24 993 = 1082115 := by decide
  have h993_reach : affReachesOne 5 993 := ⟨24, h993_24⟩
  have h993_Phi : (31 : ℤ_[2]) * affPhi 5 1 ha5 hb1 (993 : ℤ_[2]) = -16786083 := by
    have hu := affPhi_nat_unroll_b9 (a := 5) ha5 24 993
    rw [h993_24, h993_pre] at hu
    simp only [Nat.cast_one, Nat.cast_ofNat] at hu
    have hmul := congrArg (fun z : ℤ_[2] => (31 : ℤ_[2]) * z) hu
    linear_combination hmul + (2 : ℤ_[2]) ^ 24 * hPhi1
  -- Helpers for doubling family `2^r * 993` and odd-child family `(2 * 16^m * 993 - 1) / 5`!
  have hreach_two_pow : ∀ r : ℕ, affReachesOne 5 (2 ^ r * 993) ∧
      (31 : ℤ_[2]) * affPhi 5 1 ha5 hb1 ((2 ^ r * 993 : ℕ) : ℤ_[2]) = -16786083 * (2 : ℤ_[2]) ^ r := by
    intro r
    have hstep_r : (affCompStepNat 5)^[r] (2 ^ r * 993) = 993 ∧ affPhiPrefixNat 5 r (2 ^ r * 993) = 0 := by
      induction r with
      | zero => simp [affPhiPrefixNat]
      | succ r ih =>
        have hstep : affCompStepNat 5 (2 ^ (r + 1) * 993) = 2 ^ r * 993 := by
          unfold affCompStepNat
          have hev : (2 ^ (r + 1) * 993) % 2 = 0 := by rw [pow_succ', mul_assoc]; omega
          simp only [hev, ↓reduceIte]
          rw [pow_succ', mul_assoc]; omega
        rw [Function.iterate_succ_apply, affPhiPrefixNat, hstep]
        have hev : (2 ^ (r + 1) * 993) % 2 = 0 := by rw [pow_succ', mul_assoc]; omega
        simp only [hev, ↓reduceIte, zero_add, ih.1, ih.2, mul_zero, and_self]
    refine ⟨⟨24 + r, by rw [Function.iterate_add_apply, hstep_r.1, h993_24]⟩, ?_⟩
    have hu := affPhi_nat_unroll_b9 (a := 5) ha5 r (2 ^ r * 993)
    rw [hstep_r.1, hstep_r.2, Nat.cast_zero, zero_add] at hu
    have hmul := congrArg (fun z : ℤ_[2] => (31 : ℤ_[2]) * z) hu
    linear_combination hmul + (2 : ℤ_[2]) ^ r * h993_Phi
  have hchild_spec : ∀ m : ℕ,
      let n_m : ℕ := (2 * 16 ^ m * 993 - 1) / 5
      affReachesOne 5 n_m ∧
      (31 : ℤ_[2]) * affPhi 5 1 ha5 hb1 (n_m : ℤ_[2]) = 31 - 33572166 * (16 : ℤ_[2]) ^ m := by
    intro m
    dsimp only
    set n_m : ℕ := (2 * 16 ^ m * 993 - 1) / 5
    have hmod5 : (2 * 16 ^ m * 993) % 5 = 1 := by
      rw [Nat.mul_mod (2 * 16 ^ m) 993, Nat.mul_mod 2 (16 ^ m), Nat.pow_mod]; norm_num
    have hpos : 1 ≤ 2 * 16 ^ m * 993 := by
      have := Nat.one_le_pow m 16 (by decide); omega
    have h5n : 5 * n_m + 1 = 2 * (16 ^ m * 993) := by
      dsimp only [n_m]; omega
    have hn_odd : n_m % 2 = 1 := by omega
    have hstep1 : affCompStepNat 5 n_m = 2 ^ (4 * m) * 993 := by
      unfold affCompStepNat
      simp only [hn_odd, one_ne_zero, ↓reduceIte]
      have h16 : 16 ^ m = 2 ^ (4 * m) := by rw [pow_mul]; norm_num
      rw [← h16]; omega
    have h4m := hreach_two_pow (4 * m)
    refine ⟨?_, ?_⟩
    · rcases h4m.1 with ⟨t, ht⟩
      exact ⟨t + 1, by rw [Function.iterate_succ_apply, hstep1, ht]⟩
    · have hu := affPhi_nat_unroll_b9 (a := 5) ha5 1 n_m
      have hpre : affPhiPrefixNat 5 1 n_m = 1 := by
        simp [affPhiPrefixNat, hn_odd]
      rw [Function.iterate_one, hstep1, hpre, pow_one, Nat.cast_one] at hu
      have hmul := congrArg (fun z : ℤ_[2] => (31 : ℤ_[2]) * z) hu
      have h16P : (2 : ℤ_[2]) ^ (4 * m) = (16 : ℤ_[2]) ^ m := by rw [pow_mul]; norm_num
      have h4m2 := h4m.2
      rw [h16P] at h4m2
      linear_combination hmul + 2 * h4m2
  -- Helper: norm bound `‖((K : ℚ) / 31 - z : ℚ_[5])‖ ≤ (1 / 5)^k` when `5^k ∣ (K - 31 * z_appr)`!
  have hnorm5_of_mod : ∀ {k : ℕ} {K : ℤ} {z : ℤ_[5]},
      (5 : ℤ) ^ k ∣ (K - 31 * (z.appr k : ℤ)) →
      ‖(((K : ℚ) / 31 : ℚ) : ℚ_[5]) - (z : ℚ_[5])‖ ≤ (1 / 5 : ℝ) ^ k := by
    intro k K z hdvd
    have h5k_appr : ((5 : ℤ_[5]) ^ k) ∣ (z - (z.appr k : ℤ_[5])) := by
      have hmem := PadicInt.appr_spec k z
      rw [Ideal.mem_span_singleton] at hmem
      simpa using hmem
    have h5k_K : ((5 : ℤ_[5]) ^ k) ∣ ((K : ℤ_[5]) - 31 * (z.appr k : ℤ_[5])) := by
      rcases hdvd with ⟨q, hq⟩
      refine ⟨(q : ℤ_[5]), ?_⟩
      have hc := congrArg (Int.cast : ℤ → ℤ_[5]) hq
      push_cast at hc; exact hc
    have h5k_tot : ((5 : ℤ_[5]) ^ k) ∣ ((K : ℤ_[5]) - 31 * z) := by
      have hrew : (K : ℤ_[5]) - 31 * z =
          ((K : ℤ_[5]) - 31 * (z.appr k : ℤ_[5])) - 31 * (z - (z.appr k : ℤ_[5])) := by ring
      rw [hrew]; exact dvd_sub h5k_K (dvd_mul_of_dvd_right h5k_appr 31)
    have hnorm_num : ‖((K : ℤ_[5]) - 31 * z : ℤ_[5])‖ ≤ (1 / 5 : ℝ) ^ k := by
      rcases h5k_tot with ⟨q, hq⟩
      rw [hq, norm_mul, norm_pow]
      have h5n : ‖(5 : ℤ_[5])‖ = 1 / 5 := by
        change ‖((5 : ℕ) : ℤ_[5])‖ = 1 / 5; rw [PadicInt.norm_p]; norm_num
      rw [h5n]
      calc (1 / 5 : ℝ) ^ k * ‖q‖ ≤ (1 / 5 : ℝ) ^ k * 1 :=
            mul_le_mul_of_nonneg_left (PadicInt.norm_le_one q) (by positivity)
        _ = (1 / 5 : ℝ) ^ k := mul_one _
    have h31_n5 : ‖(31 : ℚ_[5])‖ = 1 := by
      change ‖((31 : ℤ) : ℚ_[5])‖ = 1
      rw [← PadicInt.norm_intCast_eq_padic_norm (p := 5) 31]
      have hnot_lt : ¬ ‖((31 : ℤ) : ℤ_[5])‖ < 1 := by
        rw [PadicInt.norm_int_lt_one_iff_dvd]; decide
      exact le_antisymm (PadicInt.norm_le_one _) (not_lt.mp hnot_lt)
    have hrel : (((K : ℚ) / 31 : ℚ) : ℚ_[5]) - (z : ℚ_[5]) =
        (((K : ℤ_[5]) - 31 * z : ℤ_[5]) : ℚ_[5]) / (31 : ℚ_[5]) := by
      simp only [PadicInt.coe_sub, PadicInt.coe_mul]
      rw [show ((31 : ℤ_[5]) : ℚ_[5]) = 31 by norm_cast]
      have h31ne : (31 : ℚ_[5]) ≠ 0 := by norm_num
      push_cast
      field_simp [h31ne]
    rw [hrel, norm_div, h31_n5, div_one, ← PadicInt.norm_def]
    exact hnorm_num
  -- Helper: solve `A * 16^m ≡ B [ZMOD 5^k]` whenever `A % 5 = B % 5` and `5 ∤ A`!
  have hsolve_sylow : ∀ (k : ℕ), 1 ≤ k → ∀ (A B : ℤ),
      A % 5 ≠ 0 → (A - B) % 5 = 0 →
      ∃ m : ℕ, m < 5 ^ (k - 1) ∧ (5 : ℤ) ^ k ∣ (A * (16 : ℤ) ^ m - B) := by
    intro k hk A B hA5 hAB5
    have hcop_A : Nat.Coprime A.natAbs (5 ^ k) := by
      have hnd5 : ¬ 5 ∣ A.natAbs := by omega
      exact ((Nat.Prime.coprime_iff_not_dvd Nat.prime_five).mpr hnd5).symm.pow_right k
    -- Work in `ZMod (5 ^ k)`: `A` is a unit, so `y_Z := B * A⁻¹` has `y_Z.val % 5 = 1`!
    have hA_unit : IsUnit (A : ZMod (5 ^ k)) := by
      have hA_mod : ((A % (5 ^ k : ℕ)).toNat : ZMod (5 ^ k)) = (A : ZMod (5 ^ k)) := by
        have hnn : 0 ≤ A % (5 ^ k : ℕ) := Int.emod_nonneg A (by positivity)
        have hZ : ((A % (5 ^ k : ℕ)).toNat : ℤ) = A % (5 ^ k : ℕ) := Int.toNat_of_nonneg hnn
        have hdiv : A = (A % (5 ^ k : ℕ)) + (5 ^ k : ℕ) * (A / (5 ^ k : ℕ)) :=
          (Int.emod_add_mul_ediv A (5 ^ k : ℕ)).symm
        have hc := congrArg (Int.cast : ℤ → ZMod (5 ^ k)) hdiv
        simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero] at hc
        rw [← hZ] at hc
        simpa only [Int.cast_natCast] using hc.symm
      rw [← hA_mod, ZMod.isUnit_iff_coprime]
      have hnd5' : ¬ 5 ∣ (A % (5 ^ k : ℕ)).toNat := by
        intro h5
        have h5k : (5 : ℤ) ∣ ((5 ^ k : ℕ) : ℤ) := by exact_mod_cast dvd_pow_self 5 (by omega)
        have h5_rem : (5 : ℤ) ∣ (A % (5 ^ k : ℕ)) := by
          have hnn : 0 ≤ A % (5 ^ k : ℕ) := Int.emod_nonneg A (by positivity)
          have hZ : ((A % (5 ^ k : ℕ)).toNat : ℤ) = A % (5 ^ k : ℕ) := Int.toNat_of_nonneg hnn
          rw [← hZ]; exact_mod_cast h5
        have hdiv : A = (A % (5 ^ k : ℕ)) + (5 ^ k : ℕ) * (A / (5 ^ k : ℕ)) :=
          (Int.emod_add_mul_ediv A (5 ^ k : ℕ)).symm
        have h5A : (5 : ℤ) ∣ A := by rw [hdiv]; exact dvd_add h5_rem (dvd_mul_of_dvd_left h5k _)
        omega
      exact ((Nat.Prime.coprime_iff_not_dvd Nat.prime_five).mpr hnd5').symm.pow_right k
    rcases hA_unit with ⟨uA, huA⟩
    set y_mod : ZMod (5 ^ k) := (B : ZMod (5 ^ k)) * ((uA⁻¹ : (ZMod (5 ^ k))ˣ) : ZMod (5 ^ k))
    have hAy : (A : ZMod (5 ^ k)) * y_mod = (B : ZMod (5 ^ k)) := by
      dsimp only [y_mod]; rw [← huA, mul_left_comm, Units.mul_inv, mul_one]
    set y : ℕ := y_mod.val
    have hy_cast : (y : ZMod (5 ^ k)) = y_mod := ZMod.natCast_zmod_val y_mod
    have hAy_Z : (5 : ℤ) ^ k ∣ (A * (y : ℤ) - B) := by
      have hz0 : ((A * (y : ℤ) - B : ℤ) : ZMod (5 ^ k)) = 0 := by
        push_cast; rw [hy_cast, hAy, sub_self]
      have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd (A * (y : ℤ) - B) (5 ^ k)).mp hz0
      simpa using hd
    have hy5 : y % 5 = 1 := by
      have h5_dvd : (5 : ℤ) ∣ (A * (y : ℤ) - B) := dvd_trans (dvd_pow_self 5 (by omega)) hAy_Z
      have h5_Ay1 : (5 : ℤ) ∣ A * ((y : ℤ) - 1) := by
        have hrew : A * ((y : ℤ) - 1) = (A * (y : ℤ) - B) - (A - B) := by ring
        rw [hrew]; exact dvd_sub h5_dvd (by omega)
      have h5_y1 : (5 : ℤ) ∣ ((y : ℤ) - 1) := by
        have hnd : ¬ (5 : ℤ) ∣ A := by omega
        have hp5Z : Prime (5 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide : Nat.Prime (5 : ℤ).natAbs)
        exact (hp5Z.dvd_or_dvd h5_Ay1).resolve_left hnd
      omega
    obtain ⟨m, hm_lt, hm_mod⟩ := sixteen_sylow_surjective_mod_five_pow_b9 hk hy5
    refine ⟨m, hm_lt, ?_⟩
    have h16_y : (5 : ℤ) ^ k ∣ ((16 : ℤ) ^ m - (y : ℤ)) := by
      have hc := (ZMod.natCast_eq_natCast_iff (16 ^ m) y (5 ^ k)).mpr hm_mod
      have hz0 : (((16 : ℤ) ^ m - (y : ℤ) : ℤ) : ZMod (5 ^ k)) = 0 := by
        push_cast at hc ⊢; rw [hc, sub_self]
      simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd ((16 : ℤ) ^ m - (y : ℤ)) (5 ^ k)).mp hz0
    have hrew : A * (16 : ℤ) ^ m - B = A * ((16 : ℤ) ^ m - (y : ℤ)) + (A * (y : ℤ) - B) := by ring
    rw [hrew]; exact dvd_add (dvd_mul_of_dvd_right h16_y A) hAy_Z
  -- Part 4: Explicit Zero-Hitting Family `n_k = (2 * 16^m * 993 - 1) / 5`!
  have hzero_hit : ∀ k : ℕ, 1 ≤ k →
      ∃ m : ℕ, m < 5 ^ (k - 1) ∧
        let n_k : ℕ := (2 * 16 ^ m * 993 - 1) / 5
        affReachesOne 5 n_k ∧
        ∃ q : ℚ,
          (q : ℚ_[2]) = (affPhi 5 1 ha5 hb1 (n_k : ℤ_[2]) : ℚ_[2]) ∧
          0 < ‖(q : ℚ_[5])‖ ∧ ‖(q : ℚ_[5])‖ ≤ (1 / 5 : ℝ) ^ k := by
    intro k hk
    -- Solve `33572166 * 16^m ≡ 31 [ZMOD 5^k]` (both `≡ 1 mod 5`!)
    obtain ⟨m, hm_lt, hdvd⟩ := hsolve_sylow k hk 33572166 31 (by decide) (by decide)
    obtain ⟨hreach_m, hPhi_m⟩ := hchild_spec m
    set n_k : ℕ := (2 * 16 ^ m * 993 - 1) / 5
    set K : ℤ := 31 - 33572166 * (16 : ℤ) ^ m
    set q : ℚ := (K : ℚ) / 31
    have hq_Q2 : (q : ℚ_[2]) = (affPhi 5 1 ha5 hb1 (n_k : ℤ_[2]) : ℚ_[2]) := by
      have hPhi_K : (31 : ℤ_[2]) * affPhi 5 1 ha5 hb1 (n_k : ℤ_[2]) = (K : ℤ_[2]) := by
        dsimp only [K]; push_cast; exact hPhi_m
      have hZ := congrArg (fun z : ℤ_[2] => (z : ℚ_[2])) hPhi_K
      simp only [PadicInt.coe_mul] at hZ
      rw [show ((31 : ℤ_[2]) : ℚ_[2]) = 31 by norm_cast] at hZ
      dsimp only [q]; push_cast at hZ ⊢
      rw [div_eq_iff (by norm_num : (31 : ℚ_[2]) ≠ 0)]
      linear_combination -hZ
    have hq_ne0 : (q : ℚ_[5]) ≠ 0 := by
      have hK_neg : K < 0 := by
        have h16_pos : (1 : ℤ) ≤ (16 : ℤ) ^ m := by exact_mod_cast Nat.one_le_pow m 16 (by decide)
        dsimp only [K]; omega
      have hq_neQ : q ≠ 0 := by
        dsimp only [q]; exact div_ne_zero (by exact_mod_cast ne_of_lt hK_neg) (by norm_num)
      exact_mod_cast hq_neQ
    have hnorm_le : ‖(q : ℚ_[5])‖ ≤ (1 / 5 : ℝ) ^ k := by
      have h5k_K : (5 : ℤ) ^ k ∣ K := by
        have hneg : K = -(33572166 * (16 : ℤ) ^ m - 31) := by dsimp only [K]; ring
        rw [hneg]; exact dvd_neg.mpr hdvd
      rcases h5k_K with ⟨t, ht⟩
      have h31_n5 : ‖(31 : ℚ_[5])‖ = 1 := by
        change ‖((31 : ℤ) : ℚ_[5])‖ = 1
        rw [← PadicInt.norm_intCast_eq_padic_norm (p := 5) 31]
        have hnot_lt : ¬ ‖((31 : ℤ) : ℤ_[5])‖ < 1 := by
          rw [PadicInt.norm_int_lt_one_iff_dvd]; decide
        exact le_antisymm (PadicInt.norm_le_one _) (not_lt.mp hnot_lt)
      have hK_n5 : ‖(K : ℚ_[5])‖ ≤ (1 / 5 : ℝ) ^ k := by
        rw [ht]; push_cast; rw [norm_mul, norm_pow]
        have h5n : ‖(5 : ℚ_[5])‖ = 1 / 5 := by
          change ‖((5 : ℕ) : ℚ_[5])‖ = 1 / 5; rw [Padic.norm_p]; norm_num
        have ht_le1 : ‖(t : ℚ_[5])‖ ≤ 1 := by
          rw [← PadicInt.norm_intCast_eq_padic_norm (p := 5) t]
          exact PadicInt.norm_le_one _
        rw [h5n]
        calc (1 / 5 : ℝ) ^ k * ‖(t : ℚ_[5])‖ ≤ (1 / 5 : ℝ) ^ k * 1 :=
              mul_le_mul_of_nonneg_left ht_le1 (by positivity)
          _ = (1 / 5 : ℝ) ^ k := mul_one _
      dsimp only [q]; push_cast; rw [norm_div, h31_n5, div_one]; exact hK_n5
    exact ⟨m, hm_lt, hreach_m, q, hq_Q2, norm_pos_iff.mpr hq_ne0, hnorm_le⟩
  -- Part 5: COMPLETE `5`-Adic Density of `Φ_5(B_5(1))` in `100%` of `ℤ_[5]`!
  have hdense : ∀ (z : ℤ_[5]) {ε : ℝ}, 0 < ε →
      ∃ (n : ℕ) (q : ℚ),
        affReachesOne 5 n ∧
        (q : ℚ_[2]) = (affPhi 5 1 ha5 hb1 (n : ℤ_[2]) : ℚ_[2]) ∧
        ‖(q : ℚ_[5]) - (z : ℚ_[5])‖ < ε := by
    intro z ε hε
    obtain ⟨k0, hk0⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 5 : ℝ) < 1)
    set k : ℕ := max k0 1
    have hk1 : 1 ≤ k := le_max_right k0 1
    have h5k_lt : (1 / 5 : ℝ) ^ k < ε :=
      lt_of_le_of_lt (pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_left k0 1)) hk0
    set r : ℕ := z.appr k
    -- Split by `r % 5 ∈ {0, 1, 2, 3, 4}`!
    by_cases hr0 : r % 5 = 0
    · -- `r ≡ 0 mod 5`: use odd-child family `n_m = (2 * 16^m * 993 - 1) / 5` (`K = 31 - 33572166 * 16^m`)!
      obtain ⟨m, _, hdvd⟩ := hsolve_sylow k hk1 33572166 (31 - 31 * (r : ℤ)) (by decide) (by omega)
      obtain ⟨hreach_m, hPhi_m⟩ := hchild_spec m
      set n_m : ℕ := (2 * 16 ^ m * 993 - 1) / 5
      set K : ℤ := 31 - 33572166 * (16 : ℤ) ^ m
      set q : ℚ := (K : ℚ) / 31
      have hq_Q2 : (q : ℚ_[2]) = (affPhi 5 1 ha5 hb1 (n_m : ℤ_[2]) : ℚ_[2]) := by
        have hPhi_K : (31 : ℤ_[2]) * affPhi 5 1 ha5 hb1 (n_m : ℤ_[2]) = (K : ℤ_[2]) := by
          dsimp only [K]; push_cast; exact hPhi_m
        have hZ := congrArg (fun w : ℤ_[2] => (w : ℚ_[2])) hPhi_K
        simp only [PadicInt.coe_mul] at hZ
        rw [show ((31 : ℤ_[2]) : ℚ_[2]) = 31 by norm_cast] at hZ
        dsimp only [q]; push_cast at hZ ⊢
        rw [div_eq_iff (by norm_num : (31 : ℚ_[2]) ≠ 0)]
        linear_combination -hZ
      have hdvd' : (5 : ℤ) ^ k ∣ (K - 31 * (r : ℤ)) := by
        have hneg : K - 31 * (r : ℤ) = -(33572166 * (16 : ℤ) ^ m - (31 - 31 * (r : ℤ))) := by
          dsimp only [K]; ring
        rw [hneg]; exact dvd_neg.mpr hdvd
      exact ⟨n_m, q, hreach_m, hq_Q2, lt_of_le_of_lt (hnorm5_of_mod hdvd') h5k_lt⟩
    · -- `r % 5 ∈ {1, 2, 3, 4}`: pick `j ∈ {0, 1, 2, 3}` with `(-16786083 * 2^j) ≡ 31 * r (mod 5)`!
      -- Notice `-16786083 ≡ 2 (mod 5)` and `31 ≡ 1 (mod 5)`, so:
      -- `r % 5 = 1 → j = 3` (`2 * 8 = 16 ≡ 1`); `r % 5 = 2 → j = 0` (`2 * 1 = 2`);
      -- `r % 5 = 3 → j = 2` (`2 * 4 = 8 ≡ 3`); `r % 5 = 4 → j = 1` (`2 * 2 = 4`)!
      set j : ℕ := if r % 5 = 1 then 3 else if r % 5 = 2 then 0 else if r % 5 = 3 then 2 else 1
      have hj_match : ((-16786083 : ℤ) * (2 : ℤ) ^ j) % 5 ≠ 0 ∧
          ((-16786083 : ℤ) * (2 : ℤ) ^ j - 31 * (r : ℤ)) % 5 = 0 := by
        have hcases : r % 5 = 1 ∨ r % 5 = 2 ∨ r % 5 = 3 ∨ r % 5 = 4 := by omega
        dsimp only [j]
        rcases hcases with h | h | h | h <;> simp only [h] <;> norm_num <;> omega
      obtain ⟨m, _, hdvd⟩ := hsolve_sylow k hk1 (-16786083 * (2 : ℤ) ^ j) (31 * (r : ℤ))
        hj_match.1 hj_match.2
      obtain ⟨hreach_jm, hPhi_jm⟩ := hreach_two_pow (j + 4 * m)
      set n_jm : ℕ := 2 ^ (j + 4 * m) * 993
      set K : ℤ := -16786083 * (2 : ℤ) ^ j * (16 : ℤ) ^ m
      set q : ℚ := (K : ℚ) / 31
      have hK_eq : (K : ℤ_[2]) = -16786083 * (2 : ℤ_[2]) ^ (j + 4 * m) := by
        dsimp only [K]; push_cast
        rw [pow_add, pow_mul, show (2 : ℤ_[2]) ^ 4 = 16 by norm_num]; ring
      have hq_Q2 : (q : ℚ_[2]) = (affPhi 5 1 ha5 hb1 (n_jm : ℤ_[2]) : ℚ_[2]) := by
        have hPhi' : (31 : ℤ_[2]) * affPhi 5 1 ha5 hb1 (n_jm : ℤ_[2]) = (K : ℤ_[2]) := by
          rw [hK_eq]; exact hPhi_jm
        have hZ := congrArg (fun w : ℤ_[2] => (w : ℚ_[2])) hPhi'
        simp only [PadicInt.coe_mul] at hZ
        rw [show ((31 : ℤ_[2]) : ℚ_[2]) = 31 by norm_cast] at hZ
        dsimp only [q]; push_cast at hZ ⊢
        rw [div_eq_iff (by norm_num : (31 : ℚ_[2]) ≠ 0)]
        linear_combination -hZ
      exact ⟨n_jm, q, hreach_jm, hq_Q2, lt_of_le_of_lt (hnorm5_of_mod hdvd) h5k_lt⟩
  exact ⟨hPhi1, hball, ⟨h993_reach, h993_Phi⟩, hzero_hit, hdense⟩

end MersenneSphereVsFiveAdicDensity

/-!
## §4. Master Capstone
-/

/-- **Master Capstone (Phase 25 Pillar 3 Batch 9)**:
bundles (1) `[JB3]` + `[JC3B]` Simultaneous `2.25×` exponent upgrade on BOTH `|S_d^+|` and `|S_d^-|`
via the `6`-case mod-`9` collision-free deterministic tree (`≥ (2/13) · (13/10)^d ≥ (2/13) · 2^{(3/8) d}`),
(2) `[JA3]`++ Exact Reverse-Tree Ruelle Zeta Criticality (`M_a(1) = 1`, `M_a'(1) = log(a/4) < 0 ↔ a = 3`,
`s_*(3) = 2` vs unique `s_*(a) ∈ (0, 2/3)` & `< log 2 / log(a/2)` for ALL `a ≥ 5`), and
(3) `[JC3A]`++ Exact Mersenne-Prime `a`-Adic Sphere (`‖Φ_a(n)‖_a = a` on `100%` of `B_a(1)` ∀ Mersenne
prime `a = 2^t - 1`) vs `5x + 1` Closed Unit Ball + Explicit Zero-Hitting (`0 < ‖Φ_5(n_k)‖_5 ≤ 5^{-k}`)
+ COMPLETE `5`-Adic Density of `Φ_5(B_5(1))` in `100%` of `ℤ_[5]`! -/
theorem mod_nine_tree_ruelle_zeta_and_mersenne_vs_five_adic_density_master :
    let _ : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    (∀ d : ℕ,
      (2 / 13 : ℝ) * (13 / 10 : ℝ) ^ d ≤ (((bitFlipLevelSet d).filter (0 < ·)).card : ℝ) ∧
      (2 / 13 : ℝ) * (2 : ℝ) ^ ((3 * (d : ℝ)) / 8) ≤ (((bitFlipLevelSet d).filter (0 < ·)).card : ℝ) ∧
      ((bitFlipLevelSet d).filter (0 < ·)).card ≤ 2 ^ (d + 1) ∧
      (2 / 13 : ℝ) * (13 / 10 : ℝ) ^ d ≤ (((bitFlipLevelSet d).filter (· < 0)).card : ℝ) ∧
      (2 / 13 : ℝ) * (2 : ℝ) ^ ((3 * (d : ℝ)) / 8) ≤ (((bitFlipLevelSet d).filter (· < 0)).card : ℝ) ∧
      ((bitFlipLevelSet d).filter (· < 0)).card ≤ 2 ^ d) ∧
    (∀ a : ℝ, 2 < a →
      ruelleZetaMult a 1 = 1 ∧
      HasDerivAt (ruelleZetaMult a) (Real.log (a / 4)) 1 ∧
      (deriv (ruelleZetaMult a) 1 < 0 ↔ a < 4)) ∧
    (ruelleZetaMult 3 2 = 1 ∧
      (∀ s : ℝ, 0 < s → s < 1 → 1 < ruelleZetaMult 3 s) ∧
      (∀ s : ℝ, 1 < s → s < 2 → ruelleZetaMult 3 s < 1)) ∧
    (∀ a : ℝ, 5 ≤ a →
      ∃! s_star : ℝ, (0 < s_star ∧ s_star < 1 ∧ ruelleZetaMult a s_star = 1) ∧
        (∀ s : ℝ, 0 < s → s < s_star → 1 < ruelleZetaMult a s) ∧
        (∀ s : ℝ, s_star < s → s < 1 → ruelleZetaMult a s < 1) ∧
        (∀ s : ℝ, 1 < s → s < Real.log a / Real.log (a / 2) → 1 < ruelleZetaMult a s) ∧
        s_star < 2 / 3 ∧
        s_star < Real.log 2 / Real.log (a / 2) ∧
        (a = 5 → 1 / 2 < s_star) ∧
        (a = 7 → 1 / 3 < s_star ∧ s_star < 1 / 2)) ∧
    (∀ {t : ℕ} (_ht : 2 ≤ t) (hp : Nat.Prime (2 ^ t - 1)),
      let a : ℕ := 2 ^ t - 1
      let _ : Fact (Nat.Prime a) := ⟨hp⟩
      have ha : Odd (a : ℤ) := by
        have h1 : 2 ^ t = 2 * 2 ^ (t - 1) := by
          conv_lhs => rw [show t = (t - 1) + 1 by omega, pow_succ']
        have hge2 : 1 ≤ 2 ^ (t - 1) := Nat.one_le_pow _ 2 (by decide)
        have hnat : a = 2 * (2 ^ (t - 1) - 1) + 1 := by dsimp only [a]; omega
        exact ⟨(2 ^ (t - 1) - 1 : ℕ), by exact_mod_cast hnat⟩
      ∀ n : ℕ, affReachesOne a n →
        ∃! q : ℚ,
          (q : ℚ_[2]) = (affPhi (a : ℤ) 1 ha (by decide : Odd (1 : ℤ)) (n : ℤ_[2]) : ℚ_[2]) ∧
          ‖(q : ℚ_[a])‖ = (a : ℝ)) ∧
    (let ha5 : Odd (5 : ℤ) := by decide
      let hb1 : Odd (1 : ℤ) := by decide
      (∀ n : ℕ, affReachesOne 5 n →
        ∃! q : ℚ,
          (q : ℚ_[2]) = (affPhi 5 1 ha5 hb1 (n : ℤ_[2]) : ℚ_[2]) ∧
          (∃ K : ℤ, (31 : ℚ) * q = (K : ℚ)) ∧
          ‖(q : ℚ_[5])‖ ≤ 1) ∧
      (∀ k : ℕ, 1 ≤ k →
        ∃ m : ℕ, m < 5 ^ (k - 1) ∧
          let n_k : ℕ := (2 * 16 ^ m * 993 - 1) / 5
          affReachesOne 5 n_k ∧
          ∃ q : ℚ,
            (q : ℚ_[2]) = (affPhi 5 1 ha5 hb1 (n_k : ℤ_[2]) : ℚ_[2]) ∧
            0 < ‖(q : ℚ_[5])‖ ∧ ‖(q : ℚ_[5])‖ ≤ (1 / 5 : ℝ) ^ k) ∧
      (∀ (z : ℤ_[5]) {ε : ℝ}, 0 < ε →
        ∃ (n : ℕ) (q : ℚ),
          affReachesOne 5 n ∧
          (q : ℚ_[2]) = (affPhi 5 1 ha5 hb1 (n : ℤ_[2]) : ℚ_[2]) ∧
          ‖(q : ℚ_[5]) - (z : ℚ_[5])‖ < ε)) := by
  refine ⟨bitFlipLevelSet_pos_and_neg_two_point_two_five_x_upgrade,
    fun a ha => ruelleZeta_at_one_and_deriv ha,
    ⟨ruelleZeta_a_eq_three_exact_criticality.2.2.1,
      ruelleZeta_a_eq_three_exact_criticality.2.2.2.1,
      ruelleZeta_a_eq_three_exact_criticality.2.2.2.2.1⟩,
    fun a ha => ruelleZeta_a_ge_five_unique_subone_root_and_bounds ha,
    fun ht hp => (mersenne_prime_affPhi_exact_a_adic_sphere ht hp).2,
    ⟨five_x_plus_one_affPhi_unit_ball_zero_hitting_and_dense_in_Z5.2.1,
      five_x_plus_one_affPhi_unit_ball_zero_hitting_and_dense_in_Z5.2.2.2.1,
      five_x_plus_one_affPhi_unit_ball_zero_hitting_and_dense_in_Z5.2.2.2.2⟩⟩

end ModNineLevelSetTreeTwoPointTwoFiveXRuelleZetaCriticalityAndMersenneVsFiveAdicDensity

end
