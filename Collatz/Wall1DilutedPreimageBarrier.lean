module

public import Collatz.Wall1HypercontractiveBarriers

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Wall-1 Diluted Preimage-Tree Barrier: Multi-Step Refutation of `C_α` and `M_α` Cones (`∀ m ≥ 1, ∀ α ∈ [1, 2)`)

Building directly on `Collatz.Wall1HypercontractiveBarriers` with pure finite sums, modular
arithmetic, and elementary real inequalities, this module establishes the **6th Exact
Unconditional Wall-1 Barrier**, completing the Wall-1 Trilogy (`Wall1LaplaceAndBarriers` +
`Wall1HypercontractiveBarriers` + `Wall1DilutedPreimageBarrier`):

1. **§1 Exact `3`-Adic Fixed-Point & Preimage-Graph Anatomy of `klNormStep`**:
   - Proves `d1FixedPoint n = 3^n - 1` is the unique fixed point of `j ↦ (3j + 2) mod 3^n`, and
     gives the explicit closed-form `d3FixedPoint n = (d3FixedCoeff n * 3^n - 4) / 5` (`-4/5 mod 3^n`)
     as the unique fixed point of `k ↦ (6k + 4) mod 3^n`, proving `d3FixedPoint n % 9 = 1` for all
     `n ≥ 2` and `(4 * d3FixedPoint n + 2) % 3 = 0` for all `n ≥ 1` (exiting `D2` immediately into `D1`).
   - Defines the iterated normalized transfer operator `klNormStepIter lam m f`, exact `m`-step
     ancestor sets `klAncSet m n S`, and exact `m`-step descendant sets `klDescSet m n S`, proving
     exact duality (`a ∈ klAncSet m n {i} ↔ i ∈ klDescSet m n {a}`), uniform degree bounds
     (`(klAncSet m n S).card ≤ 2^m * S.card`, `(klDescSet m n S).card ≤ 5^m * S.card`), and
     exact upper/lower propagation bounds for `klNormStepIter`.
   - Proves the exact `2`-step singleton ancestor classification (`klAncSet_two_singleton_mem`):
     for every `n ≥ 2` and `m ≥ 2`, `klAncSet m n {i} = {a}` forces `a = d1FixedPoint n` or
     `a = (4 * d3FixedPoint n + 2) mod 3^n`. Deduces universal strict branching
     `2 ≤ (klAncSet m n {i}).card` for every `m ≥ 3` and `n ≥ 2` (zero singletons!).
2. **§2 Greedy Balanced Diluted Preimage-Tree Construction (`T ∪ D`)**:
   - For any `m ≥ 2`, `n₀ ≥ 2`, target ancestor tree `T`, and balance count `r` satisfying the
     linear capacity bound `3 + (10^m + 9) * (T.card + 2 * r) < 3^(n₀ - 1)`, constructs a balanced
     dilution set `D` avoiding all `D1`/`D3` edges with `T ∪ D`, avoiding all singleton-ancestor
     and self-loop vertices, and keeping all `m`-step descendant cones of `D` pairwise disjoint
     and disjoint from `klDescSet m n₀ T`.
   - Proves exact non-propagation outside `klDescSet m n₀ T`: every `i ∉ klDescSet m n₀ T` has at
     least one `m`-step ancestor outside `T ∪ D`.
3. **§3 6th Exact Unconditional Wall-1 Barrier — Simultaneous Multi-Step Refutation of `C_α` & `M_α`**:
   - Proves that for EVERY `m ≥ 1`, EVERY `lam > 0`, EVERY `α ∈ [1, 2)` (including `α = 1`!), and
     EVERY threshold `B : ℝ`, there exist `n₀ : ℕ` and a strictly positive `f : Fin (3^n₀) → ℝ`
     lying simultaneously in BOTH the Laplace negative-association cone `C_1` (hence `C_{α'}` for
     every `α' ≥ 1`) AND the negative-moment cone `M_1` (hence `M_{α'}` for every `α' ≥ 1`), whose
     `m`-step image `g = klNormStepIter lam m f` simultaneously blows up BOTH `H_α^{(D1)}(g, t) > B`
     (for some `t > 0`) AND `M_α^{(D1)}(g, 1) > B`, scaling exponentially as
     `Ω_{m, α, lam}((3^(n₀ + m))^(2 / α - 1)) → +∞`!
-/

@[expose] public section

open scoped BigOperators

/-!
## 1. Exact `3`-Adic Fixed-Point & Preimage-Graph Anatomy of `klNormStep`
-/

section ThreeAdicFixedPointsAndPreimageGraph

/-- Exact `D1` coupling fixed point `j_* = 3^n - 1` (`-1 mod 3^n`), satisfying
`3 * j_* + 2 ≡ j_* (mod 3^n)`. -/
def d1FixedPoint (n : ℕ) : Fin (3 ^ n) :=
  ⟨3 ^ n - 1, Nat.sub_lt (Nat.pow_pos (by decide)) (by decide)⟩

/-- Exact `D1` fixed-point equation `(3 * j_* + 2) % 3^n = j_*`. -/
theorem d1FixedPoint_fixed (n : ℕ) :
    (3 * (d1FixedPoint n).val + 2) % 3 ^ n = (d1FixedPoint n).val := by
  unfold d1FixedPoint
  have hpos : 1 ≤ 3 ^ n := Nat.pow_pos (by decide)
  have hrew : 3 * (3 ^ n - 1) + 2 = (3 ^ n - 1) + 2 * 3 ^ n := by omega
  rw [hrew, Nat.add_mul_mod_self_right]
  exact Nat.mod_eq_of_lt (by omega)

/-- Uniqueness of the `D1` coupling fixed point on `Fin (3 ^ n)`. -/
theorem d1FixedPoint_unique (n : ℕ) (j : Fin (3 ^ n)) :
    (3 * j.val + 2) % 3 ^ n = j.val ↔ j = d1FixedPoint n := by
  constructor
  · intro h
    have hpos : 1 ≤ 3 ^ n := Nat.pow_pos (by decide)
    have hlt : j.val < 3 ^ n := j.isLt
    have hme : 3 * j.val + 2 ≡ j.val [MOD 3 ^ n] := by
      rw [Nat.ModEq, h, Nat.mod_eq_of_lt hlt]
    have h2 : 2 * (j.val + 1) ≡ 2 * 3 ^ n [MOD 3 ^ n] := by
      have hsub : 2 * (j.val + 1) + j.val = 3 * j.val + 2 := by ring
      have hrhs : 2 * 3 ^ n + j.val ≡ j.val [MOD 3 ^ n] := by
        rw [Nat.ModEq, Nat.mul_add_mod_self_right]
      have hcomb : 2 * (j.val + 1) + j.val ≡ 2 * 3 ^ n + j.val [MOD 3 ^ n] := by
        rw [hsub]; exact hme.trans hrhs.symm
      exact Nat.ModEq.add_right_cancel' j.val hcomb
    have hcop2 : Nat.Coprime 2 (3 ^ n) := Nat.Coprime.pow_right n (by decide)
    have hjp : j.val + 1 ≡ 3 ^ n [MOD 3 ^ n] := Nat.ModEq.cancel_left_of_coprime hcop2.symm h2
    rw [Nat.ModEq, Nat.mod_self] at hjp
    have hjp_le : j.val + 1 ≤ 3 ^ n := hlt
    have hval : j.val + 1 = 3 ^ n := by
      rcases eq_or_lt_of_le hjp_le with heq | hstrict
      · exact heq
      · rw [Nat.mod_eq_of_lt hstrict] at hjp; omega
    exact Fin.ext (by dsimp only [d1FixedPoint]; omega)
  · rintro rfl; exact d1FixedPoint_fixed n

/-- Periodic multiplier `c(n) ∈ {1, 2, 3, 4}` such that `c(n) * 3^n ≡ 4 (mod 5)` for all `n : ℕ`. -/
def d3FixedCoeff (n : ℕ) : ℕ :=
  match n % 4 with
  | 0 => 4
  | 1 => 3
  | 2 => 1
  | _ => 2

private theorem d3FixedCoeff_bounds (n : ℕ) :
    1 ≤ d3FixedCoeff n ∧ d3FixedCoeff n ≤ 4 := by
  unfold d3FixedCoeff
  rcases (by omega : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3) with h | h | h | h <;>
    simp [h]

private theorem d3FixedCoeff_mul_pow_mod5 (n : ℕ) :
    (d3FixedCoeff n * 3 ^ n) % 5 = 4 ∧ 4 ≤ d3FixedCoeff n * 3 ^ n := by
  have hpow4 : ∀ k : ℕ, (3 ^ (4 * k)) % 5 = 1 := by
    intro k
    induction k with
    | zero => decide
    | succ k ih =>
      rw [show 4 * (k + 1) = 4 * k + 4 by ring, pow_add, Nat.mul_mod, ih]
      decide
  have hdm : n = 4 * (n / 4) + n % 4 := (Nat.div_add_mod n 4).symm
  have hmod3 : 3 ^ n % 5 = (3 ^ (n % 4)) % 5 := by
    conv_lhs => rw [hdm, pow_add, Nat.mul_mod, hpow4 (n / 4), one_mul, Nat.mod_mod]
  have hpos : 1 ≤ 3 ^ n := Nat.pow_pos (by decide)
  constructor
  · rw [Nat.mul_mod, hmod3]
    unfold d3FixedCoeff
    rcases (by omega : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3) with h | h | h | h <;>
      simp [h]
  · unfold d3FixedCoeff
    rcases (by omega : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3) with h | h | h | h
    · simp only [h]; omega
    · simp only [h]
      have h3 : 3 ≤ 3 ^ n := by
        have hn1 : 1 ≤ n := by omega
        calc 3 = 3 ^ 1 := by decide
          _ ≤ 3 ^ n := Nat.pow_le_pow_right (by decide) hn1
      omega
    · simp only [h]
      have h9 : 9 ≤ 3 ^ n := by
        have hn2 : 2 ≤ n := by omega
        calc 9 = 3 ^ 2 := by decide
          _ ≤ 3 ^ n := Nat.pow_le_pow_right (by decide) hn2
      omega
    · simp only [h]
      have h27 : 27 ≤ 3 ^ n := by
        have hn3 : 3 ≤ n := by omega
        calc 27 = 3 ^ 3 := by decide
          _ ≤ 3 ^ n := Nat.pow_le_pow_right (by decide) hn3
      omega

/-- Exact `D3` coupling fixed point `k_* = (d3FixedCoeff n * 3^n - 4) / 5` (`-4/5 mod 3^n`),
giving `k_*(1) = 1`, `k_*(2) = 1`, `k_*(3) = 10`, `k_*(4) = 64`, `k_*(5) = 145`, ... -/
def d3FixedPoint (n : ℕ) : Fin (3 ^ n) :=
  ⟨(d3FixedCoeff n * 3 ^ n - 4) / 5, by
    have hhi : d3FixedCoeff n ≤ 4 := (d3FixedCoeff_bounds n).2
    have hpos : 1 ≤ 3 ^ n := Nat.pow_pos (by decide)
    have hmul : d3FixedCoeff n * 3 ^ n ≤ 4 * 3 ^ n := Nat.mul_le_mul_right _ hhi
    omega⟩

/-- Exact linear identity `5 * k_* + 4 = d3FixedCoeff n * 3^n`. -/
theorem d3FixedPoint_eq_mul (n : ℕ) :
    5 * (d3FixedPoint n).val + 4 = d3FixedCoeff n * 3 ^ n := by
  unfold d3FixedPoint
  dsimp only
  obtain ⟨hmod, hge⟩ := d3FixedCoeff_mul_pow_mod5 n
  omega

/-- Exact `D3` fixed-point equation `(6 * k_* + 4) % 3^n = k_*`. -/
theorem d3FixedPoint_fixed (n : ℕ) :
    (6 * (d3FixedPoint n).val + 4) % 3 ^ n = (d3FixedPoint n).val := by
  have heq := d3FixedPoint_eq_mul n
  have hrew : 6 * (d3FixedPoint n).val + 4 = (d3FixedPoint n).val + d3FixedCoeff n * 3 ^ n := by omega
  rw [hrew, Nat.add_mul_mod_self_right]
  exact Nat.mod_eq_of_lt (d3FixedPoint n).isLt

/-- Uniqueness of the `D3` coupling fixed point on `Fin (3 ^ n)`. -/
theorem d3FixedPoint_unique (n : ℕ) (k : Fin (3 ^ n)) :
    (6 * k.val + 4) % 3 ^ n = k.val ↔ k = d3FixedPoint n := by
  constructor
  · intro h
    have hlt : k.val < 3 ^ n := k.isLt
    have hme : 6 * k.val + 4 ≡ k.val [MOD 3 ^ n] := by
      rw [Nat.ModEq, h, Nat.mod_eq_of_lt hlt]
    have h5k : 5 * k.val + 4 ≡ 0 [MOD 3 ^ n] := by
      have hsub : (5 * k.val + 4) + k.val = 6 * k.val + 4 := by ring
      have hcomb : (5 * k.val + 4) + k.val ≡ 0 + k.val [MOD 3 ^ n] := by
        rw [hsub, zero_add]; exact hme
      exact Nat.ModEq.add_right_cancel' k.val hcomb
    have h5star : 5 * (d3FixedPoint n).val + 4 ≡ 0 [MOD 3 ^ n] := by
      rw [d3FixedPoint_eq_mul, Nat.ModEq, Nat.mul_mod_left, Nat.zero_mod]
    have h5eq : 5 * k.val ≡ 5 * (d3FixedPoint n).val [MOD 3 ^ n] :=
      Nat.ModEq.add_right_cancel' 4 (h5k.trans h5star.symm)
    have hcop5 : Nat.Coprime 5 (3 ^ n) := Nat.Coprime.pow_right n (by decide)
    have hkeq : k.val ≡ (d3FixedPoint n).val [MOD 3 ^ n] :=
      Nat.ModEq.cancel_left_of_coprime hcop5.symm h5eq
    rw [Nat.ModEq, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (d3FixedPoint n).isLt] at hkeq
    exact Fin.ext hkeq
  · rintro rfl; exact d3FixedPoint_fixed n

/-- For every `n ≥ 1`, `d3FixedPoint n ≡ 1 (mod 3)` (lies in `D2`). -/
theorem d3FixedPoint_mod3 {n : ℕ} (hn : 1 ≤ n) :
    (d3FixedPoint n).val % 3 = 1 := by
  have heq := d3FixedPoint_eq_mul n
  have h3_dvd : 3 ∣ 3 ^ n := ⟨3 ^ (n - 1), by conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']⟩
  rcases h3_dvd with ⟨t, ht⟩
  have h5 : 5 * (d3FixedPoint n).val + 4 = 3 * (d3FixedCoeff n * t) := by
    calc 5 * (d3FixedPoint n).val + 4 = d3FixedCoeff n * 3 ^ n := heq
      _ = d3FixedCoeff n * (3 * t) := by rw [ht]
      _ = 3 * (d3FixedCoeff n * t) := by ring
  omega

/-- For every `n ≥ 2`, `d3FixedPoint n ≡ 1 (mod 9)`. -/
theorem d3FixedPoint_mod9 {n : ℕ} (hn : 2 ≤ n) :
    (d3FixedPoint n).val % 9 = 1 := by
  have heq := d3FixedPoint_eq_mul n
  have h9_dvd : 9 ∣ 3 ^ n := ⟨3 ^ (n - 2), by
    calc 3 ^ n = 3 ^ ((n - 2) + 2) := by congr 1; omega
      _ = 3 ^ (n - 2) * 3 ^ 2 := pow_add 3 (n - 2) 2
      _ = 9 * 3 ^ (n - 2) := by ring⟩
  rcases h9_dvd with ⟨t, ht⟩
  have h5 : 5 * (d3FixedPoint n).val + 4 = 9 * (d3FixedCoeff n * t) := by
    calc 5 * (d3FixedPoint n).val + 4 = d3FixedCoeff n * 3 ^ n := heq
      _ = d3FixedCoeff n * (9 * t) := by rw [ht]
      _ = 9 * (d3FixedCoeff n * t) := by ring
  omega

/-- For every `n ≥ 1`, the `D3` fixed point `k_* ∈ D2` exits `D2` immediately into `D1` under
`i ↦ 4i + 2`: `(4 * k_* + 2) % 3 = 0`. -/
theorem d3FixedPoint_next4_mod3 {n : ℕ} (hn : 1 ≤ n) :
    (4 * (d3FixedPoint n).val + 2) % 3 = 0 := by
  have hm := d3FixedPoint_mod3 hn
  omega

/-- Iterated normalized transfer operator `L_λ^m : (Fin (3^n) → ℝ) → (Fin (3^(n + m)) → ℝ)`. -/
noncomputable def klNormStepIter (lam : ℝ) :
    (m : ℕ) → {n : ℕ} → (Fin (3 ^ n) → ℝ) → (Fin (3 ^ (n + m)) → ℝ)
  | 0, _, f => f
  | m + 1, _, f => klNormStep lam (klNormStepIter lam m f)

/-- `klNormStepIter lam m` agrees identically with `klNormIter` when applied to `klNormIter lam n`. -/
theorem klNormStepIter_klNormIter {lam : ℝ} (hlam : 0 < lam) (m n : ℕ) (i : Fin (3 ^ (n + m))) :
    klNormStepIter lam m (klNormIter lam n) i = klNormIter lam (n + m) i := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change klNormStep lam (klNormStepIter lam m (klNormIter lam n)) i = klNormIter lam ((n + m) + 1) i
    rw [klNormIter_succ hlam (n + m) i]
    have hfun : klNormStepIter lam m (klNormIter lam n) = klNormIter lam (n + m) := funext ih
    rw [hfun]

/-- Primary `U_0` parent `(4i + 2) mod 3^n` of `i : Fin (3^(n + 1))`. -/
def klParentU0 (n : ℕ) (i : Fin (3 ^ (n + 1))) : Fin (3 ^ n) :=
  ⟨(4 * i.val + 2) % 3 ^ n, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩

/-- `D1` branch parent `(4 * (i / 3)) mod 3^n` of `i : Fin (3^(n + 1))`. -/
def klParentD1 (n : ℕ) (i : Fin (3 ^ (n + 1))) : Fin (3 ^ n) :=
  ⟨(4 * (i.val / 3)) % 3 ^ n, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩

/-- `D3` branch parent `(2 * (i / 3) + 1) mod 3^n` of `i : Fin (3^(n + 1))`. -/
def klParentD3 (n : ℕ) (i : Fin (3 ^ (n + 1))) : Fin (3 ^ n) :=
  ⟨(2 * (i.val / 3) + 1) % 3 ^ n, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩

/-- Exact 1-step parent set of `i : Fin (3^(n + 1))` in the `klNormStep` dependency graph. -/
def klStepParents (n : ℕ) (i : Fin (3 ^ (n + 1))) : Finset (Fin (3 ^ n)) :=
  if i.val % 3 = 0 then {klParentU0 n i, klParentD1 n i}
  else if i.val % 3 = 2 then {klParentU0 n i, klParentD3 n i}
  else {klParentU0 n i}

/-- Exact 1-step child (descendant) set of `x : Fin (3^n)` in the `klNormStep` dependency graph. -/
def klStepChildren (n : ℕ) (x : Fin (3 ^ n)) : Finset (Fin (3 ^ (n + 1))) :=
  Finset.univ.filter (fun i => x ∈ klStepParents n i)

/-- Exact `m`-step ancestor set of `S : Finset (Fin (3^(n + m)))` at level `n`. -/
def klAncSet : (m n : ℕ) → Finset (Fin (3 ^ (n + m))) → Finset (Fin (3 ^ n))
  | 0, _, S => S
  | m + 1, n, S => klAncSet m n (S.biUnion (klStepParents (n + m)))

/-- Exact `m`-step descendant set of `S : Finset (Fin (3^n))` at level `n + m`. -/
def klDescSet : (m n : ℕ) → Finset (Fin (3 ^ n)) → Finset (Fin (3 ^ (n + m)))
  | 0, _, S => S
  | m + 1, n, S => (klDescSet m n S).biUnion (klStepChildren (n + m))

theorem klParentU0_mem_klStepParents (n : ℕ) (i : Fin (3 ^ (n + 1))) :
    klParentU0 n i ∈ klStepParents n i := by
  unfold klStepParents
  split_ifs <;> simp

theorem klParentD1_mem_klStepParents {n : ℕ} {i : Fin (3 ^ (n + 1))} (hi : i.val % 3 = 0) :
    klParentD1 n i ∈ klStepParents n i := by
  unfold klStepParents
  simp [hi]

theorem klParentD3_mem_klStepParents {n : ℕ} {i : Fin (3 ^ (n + 1))} (hi : i.val % 3 = 2) :
    klParentD3 n i ∈ klStepParents n i := by
  unfold klStepParents
  simp [hi]

theorem card_klStepParents_le_two (n : ℕ) (i : Fin (3 ^ (n + 1))) :
    (klStepParents n i).card ≤ 2 := by
  unfold klStepParents
  split_ifs
  · exact le_trans (Finset.card_insert_le _ _) (by simp)
  · exact le_trans (Finset.card_insert_le _ _) (by simp)
  · simp

/-- Exact uniform 1-step descendant degree bound `(klStepChildren n x).card ≤ 5`:
at most `3` preimages via `U_0`, `1` via `D1`, and `1` via `D3`. -/
theorem card_klStepChildren_le_five (n : ℕ) (x : Fin (3 ^ n)) :
    (klStepChildren n x).card ≤ 5 := by
  let S0 : Finset (Fin (3 ^ (n + 1))) := Finset.univ.filter (fun i => klParentU0 n i = x)
  let S1 : Finset (Fin (3 ^ (n + 1))) := Finset.univ.filter (fun i => i.val % 3 = 0 ∧ klParentD1 n i = x)
  let S2 : Finset (Fin (3 ^ (n + 1))) := Finset.univ.filter (fun i => i.val % 3 = 2 ∧ klParentD3 n i = x)
  have hsub : klStepChildren n x ⊆ S0 ∪ (S1 ∪ S2) := by
    intro i hi
    unfold klStepChildren at hi
    rw [Finset.mem_filter] at hi
    have hi' := hi.2
    unfold klStepParents at hi'
    simp only [Finset.mem_union, S0, S1, S2, Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs at hi' with h0 h2
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hi'
      rcases hi' with rfl | rfl
      · left; rfl
      · right; left; exact ⟨h0, rfl⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hi'
      rcases hi' with rfl | rfl
      · left; rfl
      · right; right; exact ⟨h2, rfl⟩
    · simp only [Finset.mem_singleton] at hi'
      left; exact hi'.symm
  have hcop4 : Nat.Coprime 4 (3 ^ n) := Nat.Coprime.pow_right n (by decide)
  have hcop2 : Nat.Coprime 2 (3 ^ n) := Nat.Coprime.pow_right n (by decide)
  have hpow : 3 ^ (n + 1) = 3 * 3 ^ n := pow_succ' 3 n
  have hS0 : S0.card ≤ 3 := by
    let g : Fin (3 ^ (n + 1)) → Fin 3 := fun i =>
      ⟨i.val / 3 ^ n, by
        have hi : i.val < 3 ^ (n + 1) := i.isLt
        have hi' : i.val < 3 * 3 ^ n := by omega
        exact Nat.div_lt_of_lt_mul (by linarith)⟩
    have hinj : Set.InjOn g (S0 : Set (Fin (3 ^ (n + 1)))) := by
      intro i hi j hj hEq
      simp only [Finset.mem_coe, S0, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      have hdiv : i.val / 3 ^ n = j.val / 3 ^ n := congrArg Fin.val hEq
      have h4 : (4 * i.val + 2) % 3 ^ n = (4 * j.val + 2) % 3 ^ n := by
        have h1 : (klParentU0 n i).val = x.val := congrArg Fin.val hi
        have h2 : (klParentU0 n j).val = x.val := congrArg Fin.val hj
        dsimp only [klParentU0] at h1 h2; omega
      have hme : 4 * i.val + 2 ≡ 4 * j.val + 2 [MOD 3 ^ n] := h4
      have hmod : i.val % 3 ^ n = j.val % 3 ^ n :=
        Nat.ModEq.cancel_left_of_coprime hcop4.symm (Nat.ModEq.add_right_cancel' 2 hme)
      have hdm1 := Nat.div_add_mod i.val (3 ^ n)
      have hdm2 := Nat.div_add_mod j.val (3 ^ n)
      rw [hdiv, hmod] at hdm1
      exact Fin.ext (by omega)
    have hcard := Finset.card_le_card_of_injOn g (fun _ _ => Finset.mem_univ _) hinj
    simpa only [Finset.card_univ, Fintype.card_fin] using hcard
  have hS1 : S1.card ≤ 1 := by
    refine Finset.card_le_one.mpr fun i hi j hj => ?_
    simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    have h4 : (4 * (i.val / 3)) % 3 ^ n = (4 * (j.val / 3)) % 3 ^ n := by
      have h1 := congrArg Fin.val hi.2
      have h2 := congrArg Fin.val hj.2
      dsimp only [klParentD1] at h1 h2; omega
    have hmod : i.val / 3 ≡ j.val / 3 [MOD 3 ^ n] :=
      Nat.ModEq.cancel_left_of_coprime hcop4.symm h4
    have hi_lt : i.val / 3 < 3 ^ n := by have := i.isLt; omega
    have hj_lt : j.val / 3 < 3 ^ n := by have := j.isLt; omega
    rw [Nat.ModEq, Nat.mod_eq_of_lt hi_lt, Nat.mod_eq_of_lt hj_lt] at hmod
    exact Fin.ext (by omega)
  have hS2 : S2.card ≤ 1 := by
    refine Finset.card_le_one.mpr fun i hi j hj => ?_
    simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    have h2 : (2 * (i.val / 3) + 1) % 3 ^ n = (2 * (j.val / 3) + 1) % 3 ^ n := by
      have h1 := congrArg Fin.val hi.2
      have h2 := congrArg Fin.val hj.2
      dsimp only [klParentD3] at h1 h2; omega
    have hmod : i.val / 3 ≡ j.val / 3 [MOD 3 ^ n] :=
      Nat.ModEq.cancel_left_of_coprime hcop2.symm (Nat.ModEq.add_right_cancel' 1 h2)
    have hi_lt : i.val / 3 < 3 ^ n := by have := i.isLt; omega
    have hj_lt : j.val / 3 < 3 ^ n := by have := j.isLt; omega
    rw [Nat.ModEq, Nat.mod_eq_of_lt hi_lt, Nat.mod_eq_of_lt hj_lt] at hmod
    exact Fin.ext (by omega)
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le S0 (S1 ∪ S2)
  have h3 := Finset.card_union_le S1 S2
  omega

theorem klAncSet_biUnion {α : Type*} [DecidableEq α] (m n : ℕ) (U : Finset α)
    (F : α → Finset (Fin (3 ^ (n + m)))) :
    klAncSet m n (U.biUnion F) = U.biUnion (fun u => klAncSet m n (F u)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change klAncSet m n ((U.biUnion F).biUnion (klStepParents (n + m))) =
      U.biUnion (fun u => klAncSet m n ((F u).biUnion (klStepParents (n + m))))
    rw [Finset.biUnion_biUnion]
    exact ih (fun u => (F u).biUnion (klStepParents (n + m)))

theorem klAncSet_union (m n : ℕ) (S T : Finset (Fin (3 ^ (n + m)))) :
    klAncSet m n (S ∪ T) = klAncSet m n S ∪ klAncSet m n T := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change klAncSet m n ((S ∪ T).biUnion (klStepParents (n + m))) =
      klAncSet m n (S.biUnion (klStepParents (n + m))) ∪
      klAncSet m n (T.biUnion (klStepParents (n + m)))
    rw [Finset.union_biUnion]
    exact ih _ _

theorem klDescSet_biUnion {α : Type*} [DecidableEq α] (m n : ℕ) (U : Finset α)
    (F : α → Finset (Fin (3 ^ n))) :
    klDescSet m n (U.biUnion F) = U.biUnion (fun u => klDescSet m n (F u)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change (klDescSet m n (U.biUnion F)).biUnion (klStepChildren (n + m)) =
      U.biUnion (fun u => (klDescSet m n (F u)).biUnion (klStepChildren (n + m)))
    rw [ih, Finset.biUnion_biUnion]

theorem klDescSet_union (m n : ℕ) (S T : Finset (Fin (3 ^ n))) :
    klDescSet m n (S ∪ T) = klDescSet m n S ∪ klDescSet m n T := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change (klDescSet m n (S ∪ T)).biUnion (klStepChildren (n + m)) =
      (klDescSet m n S).biUnion (klStepChildren (n + m)) ∪
      (klDescSet m n T).biUnion (klStepChildren (n + m))
    rw [ih, Finset.union_biUnion]

theorem mem_klAncSet_iff (m n : ℕ) (S : Finset (Fin (3 ^ (n + m)))) (a : Fin (3 ^ n)) :
    a ∈ klAncSet m n S ↔ ∃ i ∈ S, a ∈ klAncSet m n {i} := by
  have hS : S = S.biUnion (fun i => {i}) := by ext x; simp
  conv_lhs => rw [hS, klAncSet_biUnion]
  simp only [Finset.mem_biUnion]

theorem mem_klDescSet_iff (m n : ℕ) (S : Finset (Fin (3 ^ n))) (i : Fin (3 ^ (n + m))) :
    i ∈ klDescSet m n S ↔ ∃ a ∈ S, i ∈ klDescSet m n {a} := by
  have hS : S = S.biUnion (fun a => {a}) := by ext x; simp
  conv_lhs => rw [hS, klDescSet_biUnion]
  simp only [Finset.mem_biUnion]

/-- Exact `m`-step ancestor–descendant duality: `a ∈ klAncSet m n {i} ↔ i ∈ klDescSet m n {a}`. -/
theorem mem_klAncSet_singleton_iff_mem_klDescSet_singleton (m n : ℕ)
    (i : Fin (3 ^ (n + m))) (a : Fin (3 ^ n)) :
    a ∈ klAncSet m n {i} ↔ i ∈ klDescSet m n {a} := by
  induction m with
  | zero => simp [klAncSet, klDescSet, eq_comm]
  | succ m ih =>
    change a ∈ klAncSet m n (({i} : Finset _).biUnion (klStepParents (n + m))) ↔
      i ∈ (klDescSet m n {a}).biUnion (klStepChildren (n + m))
    rw [Finset.singleton_biUnion, mem_klAncSet_iff, Finset.mem_biUnion]
    constructor
    · rintro ⟨y, hy, ha⟩
      refine ⟨y, (ih y).mp ha, ?_⟩
      simp only [klStepChildren, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hy
    · rintro ⟨y, hy, hi⟩
      simp only [klStepChildren, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact ⟨y, hi, (ih y).mpr hy⟩

/-- Exact monotonicity of `klAncSet`. -/
theorem klAncSet_mono {m n : ℕ} {S T : Finset (Fin (3 ^ (n + m)))} (hST : S ⊆ T) :
    klAncSet m n S ⊆ klAncSet m n T := by
  intro a ha
  rw [mem_klAncSet_iff] at ha ⊢
  rcases ha with ⟨i, hi, hai⟩
  exact ⟨i, hST hi, hai⟩

/-- Exact monotonicity of `klDescSet`. -/
theorem klDescSet_mono {m n : ℕ} {S T : Finset (Fin (3 ^ n))} (hST : S ⊆ T) :
    klDescSet m n S ⊆ klDescSet m n T := by
  intro i hi
  rw [mem_klDescSet_iff] at hi ⊢
  rcases hi with ⟨a, ha, hia⟩
  exact ⟨a, hST ha, hia⟩

/-- Every vertex has a nonempty `m`-step ancestor set. -/
theorem klAncSet_nonempty (m n : ℕ) (i : Fin (3 ^ (n + m))) :
    (klAncSet m n {i}).Nonempty := by
  induction m with
  | zero => exact ⟨i, by simp [klAncSet]⟩
  | succ m ih =>
    rcases ih (klParentU0 (n + m) i) with ⟨a, ha⟩
    refine ⟨a, ?_⟩
    change a ∈ klAncSet m n (({i} : Finset _).biUnion (klStepParents (n + m)))
    rw [Finset.singleton_biUnion]
    exact klAncSet_mono (Finset.singleton_subset_iff.mpr (klParentU0_mem_klStepParents (n + m) i)) ha

/-- Uniform `m`-step ancestor cardinality bound `(klAncSet m n S).card ≤ 2^m * S.card`. -/
theorem card_klAncSet_le (m n : ℕ) (S : Finset (Fin (3 ^ (n + m)))) :
    (klAncSet m n S).card ≤ 2 ^ m * S.card := by
  induction m with
  | zero => simp [klAncSet]
  | succ m ih =>
    change (klAncSet m n (S.biUnion (klStepParents (n + m)))).card ≤ 2 ^ (m + 1) * S.card
    have h1 := ih (S.biUnion (klStepParents (n + m)))
    have h2 : (S.biUnion (klStepParents (n + m))).card ≤ 2 * S.card := by
      calc (S.biUnion (klStepParents (n + m))).card
          ≤ ∑ i ∈ S, (klStepParents (n + m) i).card := Finset.card_biUnion_le
        _ ≤ ∑ _i ∈ S, 2 := Finset.sum_le_sum fun i _ => card_klStepParents_le_two (n + m) i
        _ = 2 * S.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    calc (klAncSet m n (S.biUnion (klStepParents (n + m)))).card
        ≤ 2 ^ m * (S.biUnion (klStepParents (n + m))).card := h1
      _ ≤ 2 ^ m * (2 * S.card) := Nat.mul_le_mul_left _ h2
      _ = 2 ^ (m + 1) * S.card := by rw [pow_succ]; ring

/-- Uniform `m`-step descendant cardinality bound `(klDescSet m n S).card ≤ 5^m * S.card`. -/
theorem card_klDescSet_le (m n : ℕ) (S : Finset (Fin (3 ^ n))) :
    (klDescSet m n S).card ≤ 5 ^ m * S.card := by
  induction m with
  | zero => simp [klDescSet]
  | succ m ih =>
    change ((klDescSet m n S).biUnion (klStepChildren (n + m))).card ≤ 5 ^ (m + 1) * S.card
    have h1 : ((klDescSet m n S).biUnion (klStepChildren (n + m))).card ≤
        5 * (klDescSet m n S).card := by
      calc ((klDescSet m n S).biUnion (klStepChildren (n + m))).card
          ≤ ∑ x ∈ klDescSet m n S, (klStepChildren (n + m) x).card := Finset.card_biUnion_le
        _ ≤ ∑ _x ∈ klDescSet m n S, 5 :=
            Finset.sum_le_sum fun x _ => card_klStepChildren_le_five (n + m) x
        _ = 5 * (klDescSet m n S).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    calc ((klDescSet m n S).biUnion (klStepChildren (n + m))).card
        ≤ 5 * (klDescSet m n S).card := h1
      _ ≤ 5 * (5 ^ m * S.card) := Nat.mul_le_mul_left _ ih
      _ = 5 ^ (m + 1) * S.card := by rw [pow_succ]; ring

/-- Minimum 1-step positive transfer weight `m_λ = min(u_4, u_1, u_3)`. -/
noncomputable def klStepMinWeight (lam : ℝ) : ℝ :=
  min (lam ^ (-2 : ℝ) / klHaarFactor lam)
    (min (lam ^ (klAlpha - 2) / klHaarFactor lam) (lam ^ (klAlpha - 1) / klHaarFactor lam))

/-- Upper 1-step transfer weight `M_λ = u_4 + u_1 + u_3`. -/
noncomputable def klStepMaxWeight (lam : ℝ) : ℝ :=
  lam ^ (-2 : ℝ) / klHaarFactor lam +
    lam ^ (klAlpha - 2) / klHaarFactor lam +
    lam ^ (klAlpha - 1) / klHaarFactor lam

theorem klStepMinWeight_pos {lam : ℝ} (hlam : 0 < lam) : 0 < klStepMinWeight lam := by
  have hg := klHaarFactor_pos hlam
  unfold klStepMinWeight
  exact lt_min (div_pos (Real.rpow_pos_of_pos hlam _) hg)
    (lt_min (div_pos (Real.rpow_pos_of_pos hlam _) hg) (div_pos (Real.rpow_pos_of_pos hlam _) hg))

theorem klStepMaxWeight_pos {lam : ℝ} (hlam : 0 < lam) : 0 < klStepMaxWeight lam := by
  have hg := klHaarFactor_pos hlam
  unfold klStepMaxWeight
  have h1 : 0 < lam ^ (-2 : ℝ) / klHaarFactor lam := div_pos (Real.rpow_pos_of_pos hlam _) hg
  have h2 : 0 < lam ^ (klAlpha - 2) / klHaarFactor lam := div_pos (Real.rpow_pos_of_pos hlam _) hg
  have h3 : 0 < lam ^ (klAlpha - 1) / klHaarFactor lam := div_pos (Real.rpow_pos_of_pos hlam _) hg
  linarith only [h1, h2, h3]

private theorem klNormStep_eval (lam : ℝ) {n : ℕ} (f : Fin (3 ^ n) → ℝ) (i : Fin (3 ^ (n + 1))) :
    klNormStep lam f i =
      (lam ^ (-2 : ℝ) / klHaarFactor lam) * f (klParentU0 n i) +
      (if i.val % 3 = 0 then (lam ^ (klAlpha - 2) / klHaarFactor lam) * f (klParentD1 n i) else 0) +
      (if i.val % 3 = 2 then (lam ^ (klAlpha - 1) / klHaarFactor lam) * f (klParentD3 n i) else 0) := by
  unfold klNormStep klLinearStep klParentU0 klParentD1 klParentD3
  split_ifs <;> ring

theorem klNormStep_nonneg {lam : ℝ} (hlam : 0 < lam) {n : ℕ} {f : Fin (3 ^ n) → ℝ}
    (hf : ∀ x, 0 ≤ f x) (i : Fin (3 ^ (n + 1))) :
    0 ≤ klNormStep lam f i := by
  rw [klNormStep_eval]
  have hg := (klHaarFactor_pos hlam).le
  have h1 : 0 ≤ (lam ^ (-2 : ℝ) / klHaarFactor lam) * f (klParentU0 n i) :=
    mul_nonneg (div_nonneg (Real.rpow_pos_of_pos hlam _).le hg) (hf _)
  have h2 : 0 ≤ if i.val % 3 = 0 then (lam ^ (klAlpha - 2) / klHaarFactor lam) * f (klParentD1 n i) else 0 := by
    split_ifs
    · exact mul_nonneg (div_nonneg (Real.rpow_pos_of_pos hlam _).le hg) (hf _)
    · exact le_refl 0
  have h3 : 0 ≤ if i.val % 3 = 2 then (lam ^ (klAlpha - 1) / klHaarFactor lam) * f (klParentD3 n i) else 0 := by
    split_ifs
    · exact mul_nonneg (div_nonneg (Real.rpow_pos_of_pos hlam _).le hg) (hf _)
    · exact le_refl 0
  linarith only [h1, h2, h3]

theorem klNormStepIter_nonneg {lam : ℝ} (hlam : 0 < lam) (m : ℕ) {n : ℕ} {f : Fin (3 ^ n) → ℝ}
    (hf : ∀ x, 0 ≤ f x) (i : Fin (3 ^ (n + m))) :
    0 ≤ klNormStepIter lam m f i := by
  induction m with
  | zero => exact hf i
  | succ m ih => exact klNormStep_nonneg hlam ih i

/-- Exact `m`-step upper propagation: if `0 ≤ f` and every `m`-step ancestor of `i` has `f a ≤ B`,
then `klNormStepIter lam m f i ≤ (klStepMaxWeight lam)^m * B`. -/
theorem klNormStepIter_le_of_anc_le {lam B : ℝ} (hlam : 0 < lam) (m : ℕ) {n : ℕ}
    {f : Fin (3 ^ n) → ℝ} (hf : ∀ x, 0 ≤ f x) (i : Fin (3 ^ (n + m)))
    (hanc : ∀ a ∈ klAncSet m n {i}, f a ≤ B) :
    klNormStepIter lam m f i ≤ (klStepMaxWeight lam) ^ m * B := by
  induction m with
  | zero =>
    simp only [klNormStepIter, pow_zero, one_mul]
    exact hanc i (by simp [klAncSet])
  | succ m ih =>
    have hB_nn : 0 ≤ B := by
      rcases klAncSet_nonempty (m + 1) n i with ⟨a, ha⟩
      exact le_trans (hf a) (hanc a ha)
    have hpar_le : ∀ y ∈ klStepParents (n + m) i,
        klNormStepIter lam m f y ≤ (klStepMaxWeight lam) ^ m * B := by
      intro y hy
      refine ih y fun a ha => hanc a ?_
      change a ∈ klAncSet m n (({i} : Finset _).biUnion (klStepParents (n + m)))
      rw [Finset.singleton_biUnion]
      exact klAncSet_mono (Finset.singleton_subset_iff.mpr hy) ha
    change klNormStep lam (klNormStepIter lam m f) i ≤ (klStepMaxWeight lam) ^ (m + 1) * B
    rw [klNormStep_eval]
    have hg := klHaarFactor_pos hlam
    have hu4 : 0 < lam ^ (-2 : ℝ) / klHaarFactor lam := div_pos (Real.rpow_pos_of_pos hlam _) hg
    have hu1 : 0 < lam ^ (klAlpha - 2) / klHaarFactor lam := div_pos (Real.rpow_pos_of_pos hlam _) hg
    have hu3 : 0 < lam ^ (klAlpha - 1) / klHaarFactor lam := div_pos (Real.rpow_pos_of_pos hlam _) hg
    have hMB_nn : 0 ≤ (klStepMaxWeight lam) ^ m * B :=
      mul_nonneg (pow_nonneg (klStepMaxWeight_pos hlam).le _) hB_nn
    have h0 := mul_le_mul_of_nonneg_left
      (hpar_le _ (klParentU0_mem_klStepParents (n + m) i)) hu4.le
    have h1 : (if i.val % 3 = 0 then (lam ^ (klAlpha - 2) / klHaarFactor lam) *
          klNormStepIter lam m f (klParentD1 (n + m) i) else 0) ≤
        (lam ^ (klAlpha - 2) / klHaarFactor lam) * ((klStepMaxWeight lam) ^ m * B) := by
      split_ifs with hi0
      · exact mul_le_mul_of_nonneg_left
          (hpar_le _ (klParentD1_mem_klStepParents hi0)) hu1.le
      · exact mul_nonneg hu1.le hMB_nn
    have h2 : (if i.val % 3 = 2 then (lam ^ (klAlpha - 1) / klHaarFactor lam) *
          klNormStepIter lam m f (klParentD3 (n + m) i) else 0) ≤
        (lam ^ (klAlpha - 1) / klHaarFactor lam) * ((klStepMaxWeight lam) ^ m * B) := by
      split_ifs with hi2
      · exact mul_le_mul_of_nonneg_left
          (hpar_le _ (klParentD3_mem_klStepParents hi2)) hu3.le
      · exact mul_nonneg hu3.le hMB_nn
    have hsum : (lam ^ (-2 : ℝ) / klHaarFactor lam) * ((klStepMaxWeight lam) ^ m * B) +
        (lam ^ (klAlpha - 2) / klHaarFactor lam) * ((klStepMaxWeight lam) ^ m * B) +
        (lam ^ (klAlpha - 1) / klHaarFactor lam) * ((klStepMaxWeight lam) ^ m * B) =
        (klStepMaxWeight lam) ^ (m + 1) * B := by
      rw [pow_succ']; unfold klStepMaxWeight; ring
    linarith only [h0, h1, h2, hsum]

/-- Exact `m`-step lower propagation: if `0 ≤ f` and AT LEAST ONE `m`-step ancestor `a` of `i`
satisfies `B ≤ f a`, then `(klStepMinWeight lam)^m * B ≤ klNormStepIter lam m f i`. -/
theorem klNormStepIter_ge_of_exists_anc_ge {lam B : ℝ} (hlam : 0 < lam) (m : ℕ) {n : ℕ}
    {f : Fin (3 ^ n) → ℝ} (hf : ∀ x, 0 ≤ f x) (i : Fin (3 ^ (n + m)))
    (hex : ∃ a ∈ klAncSet m n {i}, B ≤ f a) :
    (klStepMinWeight lam) ^ m * B ≤ klNormStepIter lam m f i := by
  induction m with
  | zero =>
    simp only [klNormStepIter, pow_zero, one_mul]
    rcases hex with ⟨a, ha, hB⟩
    simp only [klAncSet, Finset.mem_singleton] at ha
    rwa [← ha]
  | succ m ih =>
    rcases hex with ⟨a, ha, hB⟩
    change a ∈ klAncSet m n (({i} : Finset _).biUnion (klStepParents (n + m))) at ha
    rw [Finset.singleton_biUnion, mem_klAncSet_iff] at ha
    rcases ha with ⟨y, hy, hay⟩
    have hy_ge : (klStepMinWeight lam) ^ m * B ≤ klNormStepIter lam m f y := ih y ⟨a, hay, hB⟩
    have hm_pos := klStepMinWeight_pos hlam
    have hstep_ge : klStepMinWeight lam * klNormStepIter lam m f y ≤
        klNormStep lam (klNormStepIter lam m f) i := by
      rw [klNormStep_eval]
      have hfn := fun z => klNormStepIter_nonneg hlam m hf z
      have hg := (klHaarFactor_pos hlam).le
      have hu4_nn : 0 ≤ lam ^ (-2 : ℝ) / klHaarFactor lam := div_nonneg (Real.rpow_pos_of_pos hlam _).le hg
      have hu1_nn : 0 ≤ lam ^ (klAlpha - 2) / klHaarFactor lam := div_nonneg (Real.rpow_pos_of_pos hlam _).le hg
      have hu3_nn : 0 ≤ lam ^ (klAlpha - 1) / klHaarFactor lam := div_nonneg (Real.rpow_pos_of_pos hlam _).le hg
      have h0_nn : 0 ≤ (lam ^ (-2 : ℝ) / klHaarFactor lam) * klNormStepIter lam m f (klParentU0 (n + m) i) :=
        mul_nonneg hu4_nn (hfn _)
      have h1_nn : 0 ≤ if i.val % 3 = 0 then (lam ^ (klAlpha - 2) / klHaarFactor lam) *
          klNormStepIter lam m f (klParentD1 (n + m) i) else 0 := by
        split_ifs
        · exact mul_nonneg hu1_nn (hfn _)
        · exact le_refl 0
      have h2_nn : 0 ≤ if i.val % 3 = 2 then (lam ^ (klAlpha - 1) / klHaarFactor lam) *
          klNormStepIter lam m f (klParentD3 (n + m) i) else 0 := by
        split_ifs
        · exact mul_nonneg hu3_nn (hfn _)
        · exact le_refl 0
      unfold klStepParents at hy
      split_ifs at hy with hi0 hi2
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl
        · have hle : klStepMinWeight lam ≤ lam ^ (-2 : ℝ) / klHaarFactor lam := min_le_left _ _
          have hm := mul_le_mul_of_nonneg_right hle (hfn (klParentU0 (n + m) i))
          linarith only [hm, h1_nn, h2_nn]
        · have hle : klStepMinWeight lam ≤ lam ^ (klAlpha - 2) / klHaarFactor lam :=
            le_trans (min_le_right _ _) (min_le_left _ _)
          have hm := mul_le_mul_of_nonneg_right hle (hfn (klParentD1 (n + m) i))
          have h1eq : (if i.val % 3 = 0 then (lam ^ (klAlpha - 2) / klHaarFactor lam) *
              klNormStepIter lam m f (klParentD1 (n + m) i) else 0) =
              (lam ^ (klAlpha - 2) / klHaarFactor lam) * klNormStepIter lam m f (klParentD1 (n + m) i) := by
            simp only [hi0, ↓reduceIte]
          linarith only [hm, h0_nn, h1eq, h2_nn]
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl
        · have hle : klStepMinWeight lam ≤ lam ^ (-2 : ℝ) / klHaarFactor lam := min_le_left _ _
          have hm := mul_le_mul_of_nonneg_right hle (hfn (klParentU0 (n + m) i))
          linarith only [hm, h1_nn, h2_nn]
        · have hle : klStepMinWeight lam ≤ lam ^ (klAlpha - 1) / klHaarFactor lam :=
            le_trans (min_le_right _ _) (min_le_right _ _)
          have hm := mul_le_mul_of_nonneg_right hle (hfn (klParentD3 (n + m) i))
          have h2eq : (if i.val % 3 = 2 then (lam ^ (klAlpha - 1) / klHaarFactor lam) *
              klNormStepIter lam m f (klParentD3 (n + m) i) else 0) =
              (lam ^ (klAlpha - 1) / klHaarFactor lam) * klNormStepIter lam m f (klParentD3 (n + m) i) := by
            simp only [hi2, ↓reduceIte]
          linarith only [hm, h0_nn, h1_nn, h2eq]
      · simp only [Finset.mem_singleton] at hy
        rw [hy]
        have hle : klStepMinWeight lam ≤ lam ^ (-2 : ℝ) / klHaarFactor lam := min_le_left _ _
        have hm := mul_le_mul_of_nonneg_right hle (hfn (klParentU0 (n + m) i))
        linarith only [hm, h1_nn, h2_nn]
    change (klStepMinWeight lam) ^ (m + 1) * B ≤ klNormStep lam (klNormStepIter lam m f) i
    rw [pow_succ', mul_assoc]
    exact le_trans (mul_le_mul_of_nonneg_left hy_ge hm_pos.le) hstep_ge

private theorem klStepParents_singleton_D1 {n : ℕ} {y : Fin (3 ^ (n + 1))} {a : Fin (3 ^ n)}
    (hy0 : y.val % 3 = 0) (hs : klStepParents n y = {a}) :
    a = d1FixedPoint n := by
  have h1 : klParentU0 n y = a :=
    Finset.mem_singleton.mp (hs ▸ klParentU0_mem_klStepParents n y)
  have h2 : klParentD1 n y = a :=
    Finset.mem_singleton.mp (hs ▸ klParentD1_mem_klStepParents hy0)
  have hv1 : (4 * y.val + 2) % 3 ^ n = a.val := congrArg Fin.val h1
  have hv2 : (4 * (y.val / 3)) % 3 ^ n = a.val := congrArg Fin.val h2
  have h3a : (3 * a.val + 2) % 3 ^ n = a.val := by
    have hme : 4 * (y.val / 3) ≡ a.val [MOD 3 ^ n] := by
      rw [Nat.ModEq, hv2, Nat.mod_eq_of_lt a.isLt]
    have hmul := (hme.mul_left 3).add_right 2
    have hrew : 3 * (4 * (y.val / 3)) + 2 = 4 * y.val + 2 := by omega
    rw [hrew, Nat.ModEq, hv1] at hmul
    exact hmul.symm
  exact (d1FixedPoint_unique n a).mp h3a

private theorem klStepParents_singleton_D3 {n : ℕ} {y : Fin (3 ^ (n + 1))} {a : Fin (3 ^ n)}
    (hy2 : y.val % 3 = 2) (hs : klStepParents n y = {a}) :
    a = d3FixedPoint n := by
  have h1 : klParentU0 n y = a :=
    Finset.mem_singleton.mp (hs ▸ klParentU0_mem_klStepParents n y)
  have h2 : klParentD3 n y = a :=
    Finset.mem_singleton.mp (hs ▸ klParentD3_mem_klStepParents hy2)
  have hv1 : (4 * y.val + 2) % 3 ^ n = a.val := congrArg Fin.val h1
  have hv2 : (2 * (y.val / 3) + 1) % 3 ^ n = a.val := congrArg Fin.val h2
  have h6a : (6 * a.val + 4) % 3 ^ n = a.val := by
    have hme : 2 * (y.val / 3) + 1 ≡ a.val [MOD 3 ^ n] := by
      rw [Nat.ModEq, hv2, Nat.mod_eq_of_lt a.isLt]
    have hmul := (hme.mul_left 6).add_right 4
    have hrew : 6 * (2 * (y.val / 3) + 1) + 4 = 4 * y.val + 2 := by omega
    rw [hrew, Nat.ModEq, hv1] at hmul
    exact hmul.symm
  exact (d3FixedPoint_unique n a).mp h6a

private theorem klAncSet_two_eq_singleton_iff {n : ℕ} {x : Fin (3 ^ (n + 2))} {a : Fin (3 ^ n)} :
    klAncSet 2 n {x} = {a} ↔ ∀ y ∈ klStepParents (n + 1) x, klStepParents n y = {a} := by
  have hrew : klAncSet 2 n {x} = (klStepParents (n + 1) x).biUnion (klStepParents n) := by
    change klAncSet 0 n (((({x} : Finset _).biUnion (klStepParents (n + 1))).biUnion (klStepParents n))) = _
    rw [Finset.singleton_biUnion]; rfl
  rw [hrew]
  constructor
  · intro h y hy
    ext z
    simp only [Finset.mem_singleton]
    constructor
    · intro hz
      have hmem : z ∈ (klStepParents (n + 1) x).biUnion (klStepParents n) :=
        Finset.mem_biUnion.mpr ⟨y, hy, hz⟩
      rw [h] at hmem
      exact Finset.mem_singleton.mp hmem
    · intro hz
      have hne : (klStepParents n y).Nonempty := ⟨klParentU0 n y, klParentU0_mem_klStepParents n y⟩
      rcases hne with ⟨w, hw⟩
      have hmem : w ∈ (klStepParents (n + 1) x).biUnion (klStepParents n) :=
        Finset.mem_biUnion.mpr ⟨y, hy, hw⟩
      rw [h] at hmem
      have hwa : w = a := Finset.mem_singleton.mp hmem
      rwa [hz, ← hwa]
  · intro h
    ext z
    simp only [Finset.mem_biUnion, Finset.mem_singleton]
    constructor
    · rintro ⟨y, hy, hz⟩
      rw [h y hy] at hz
      exact Finset.mem_singleton.mp hz
    · intro hz
      refine ⟨klParentU0 (n + 1) x, klParentU0_mem_klStepParents (n + 1) x, ?_⟩
      rw [h _ (klParentU0_mem_klStepParents (n + 1) x), hz]
      exact Finset.mem_singleton_self a

/-- **Exact 2-Step Singleton Ancestor Classification**:
for EVERY `n ≥ 2`, `x : Fin (3^(n + 2))`, and `a : Fin (3^n)`, if `klAncSet 2 n {x} = {a}` then
EITHER `x % 3 = 1` and `a = d1FixedPoint n`, OR `x % 3 = 2` and
`a.val = (4 * (d3FixedPoint n).val + 2) % 3^n`! -/
theorem klAncSet_two_singleton_mem {n : ℕ} (hn : 2 ≤ n)
    (x : Fin (3 ^ (n + 2))) (a : Fin (3 ^ n))
    (hs : klAncSet 2 n {x} = {a}) :
    (x.val % 3 = 1 ∧ a = d1FixedPoint n) ∨
    (x.val % 3 = 2 ∧ a.val = (4 * (d3FixedPoint n).val + 2) % 3 ^ n) := by
  have hall := klAncSet_two_eq_singleton_iff.mp hs
  have h3_dvd : 3 ∣ 3 ^ (n + 1) := ⟨3 ^ n, pow_succ' 3 n⟩
  have h3n_dvd : 3 ^ n ∣ 3 ^ (n + 1) := ⟨3, pow_succ 3 n⟩
  have h9_dvd : 9 ∣ 3 ^ n := ⟨3 ^ (n - 2), by
    calc 3 ^ n = 3 ^ ((n - 2) + 2) := by congr 1; omega
      _ = 3 ^ (n - 2) * 3 ^ 2 := pow_add 3 (n - 2) 2
      _ = 9 * 3 ^ (n - 2) := by ring⟩
  have hxmod : x.val % 3 = 0 ∨ x.val % 3 = 1 ∨ x.val % 3 = 2 := by omega
  rcases hxmod with hx0 | hx1 | hx2
  · -- Case `x % 3 = 0` (`D1`): impossible for `n ≥ 2` (`9 ∣ 12` contradiction!).
    exfalso
    set y0 := klParentU0 (n + 1) x
    set y1 := klParentD1 (n + 1) x
    have hy0_s : klStepParents n y0 = {a} := hall y0 (klParentU0_mem_klStepParents (n + 1) x)
    have hy1_s : klStepParents n y1 = {a} := hall y1 (klParentD1_mem_klStepParents hx0)
    have hy0_mod3 : y0.val % 3 = 2 := by
      dsimp only [y0, klParentU0]
      rw [Nat.mod_mod_of_dvd _ h3_dvd]; omega
    have ha_star : a = d3FixedPoint n := klStepParents_singleton_D3 hy0_mod3 hy0_s
    have h5a : 5 * a.val + 4 = d3FixedCoeff n * 3 ^ n := by
      rw [ha_star]; exact d3FixedPoint_eq_mul n
    have hy0_u0 : (4 * y0.val + 2) % 3 ^ n = a.val :=
      congrArg Fin.val (Finset.mem_singleton.mp (hy0_s ▸ klParentU0_mem_klStepParents n y0))
    have hy1_u0 : (4 * y1.val + 2) % 3 ^ n = a.val :=
      congrArg Fin.val (Finset.mem_singleton.mp (hy1_s ▸ klParentU0_mem_klStepParents n y1))
    have hy0_modn : y0.val ≡ 12 * (x.val / 3) + 2 [MOD 3 ^ n] := by
      dsimp only [y0, klParentU0]
      rw [Nat.ModEq, Nat.mod_mod_of_dvd _ h3n_dvd]
      congr 1; omega
    have hy1_modn : y1.val ≡ 4 * (x.val / 3) [MOD 3 ^ n] := by
      dsimp only [y1, klParentD1]
      rw [Nat.ModEq, Nat.mod_mod_of_dvd _ h3n_dvd]
    have h48 : 48 * (x.val / 3) + 10 ≡ a.val [MOD 3 ^ n] := by
      have h1 := (hy0_modn.mul_left 4).add_right 2
      have h2 : 4 * y0.val + 2 ≡ a.val [MOD 3 ^ n] := by
        rw [Nat.ModEq, hy0_u0, Nat.mod_eq_of_lt a.isLt]
      have hrew : 4 * (12 * (x.val / 3) + 2) + 2 = 48 * (x.val / 3) + 10 := by ring
      rw [← hrew]; exact h1.symm.trans h2
    have h16 : 16 * (x.val / 3) + 2 ≡ a.val [MOD 3 ^ n] := by
      have h1 := (hy1_modn.mul_left 4).add_right 2
      have h2 : 4 * y1.val + 2 ≡ a.val [MOD 3 ^ n] := by
        rw [Nat.ModEq, hy1_u0, Nat.mod_eq_of_lt a.isLt]
      have hrew : 4 * (4 * (x.val / 3)) + 2 = 16 * (x.val / 3) + 2 := by ring
      rw [← hrew]; exact h1.symm.trans h2
    have h48' : 48 * (x.val / 3) + 6 ≡ 3 * a.val [MOD 3 ^ n] := by
      have hm := h16.mul_left 3
      rwa [show 3 * (16 * (x.val / 3) + 2) = 48 * (x.val / 3) + 6 by ring] at hm
    have h2a4 : 3 * a.val + 4 ≡ a.val [MOD 3 ^ n] := by
      have hcomb : (48 * (x.val / 3) + 6) + 4 ≡ 3 * a.val + 4 [MOD 3 ^ n] := h48'.add_right 4
      rw [show (48 * (x.val / 3) + 6) + 4 = 48 * (x.val / 3) + 10 by ring] at hcomb
      exact hcomb.symm.trans h48
    have h2a : 2 * a.val + 4 ≡ 0 [MOD 3 ^ n] := by
      have hsub : (2 * a.val + 4) + a.val = 3 * a.val + 4 := by ring
      have h0 : (2 * a.val + 4) + a.val ≡ 0 + a.val [MOD 3 ^ n] := by
        rw [hsub, zero_add]; exact h2a4
      exact Nat.ModEq.add_right_cancel' a.val h0
    have h5a0 : 5 * a.val + 4 ≡ 0 [MOD 3 ^ n] := by
      rw [h5a, Nat.ModEq, Nat.mul_mod_left, Nat.zero_mod]
    have h12 : 12 ≡ 0 [MOD 3 ^ n] := by
      have h1 := h2a.mul_left 5
      have h2 := h5a0.mul_left 2
      have h3 : 10 * a.val + 20 ≡ 10 * a.val + 8 [MOD 3 ^ n] := by
        calc 10 * a.val + 20 = 5 * (2 * a.val + 4) := by ring
          _ ≡ 5 * 0 [MOD 3 ^ n] := h1
          _ = 2 * 0 := by ring
          _ ≡ 2 * (5 * a.val + 4) [MOD 3 ^ n] := h2.symm
          _ = 10 * a.val + 8 := by ring
      have h4 : 12 + (10 * a.val + 8) = 10 * a.val + 20 := by ring
      have h5 : 12 + (10 * a.val + 8) ≡ 0 + (10 * a.val + 8) [MOD 3 ^ n] := by
        rw [h4, zero_add]; exact h3
      exact Nat.ModEq.add_right_cancel' (10 * a.val + 8) h5
    rw [Nat.ModEq, Nat.zero_mod] at h12
    have h9 : 12 % 9 = 0 := by
      have hm := Nat.mod_mod_of_dvd 12 h9_dvd
      rw [h12] at hm; simpa using hm.symm
    omega
  · -- Case `x % 3 = 1` (`D2`): `y0 ∈ D1`, forcing `a = d1FixedPoint n`.
    left
    set y0 := klParentU0 (n + 1) x
    have hy0_s : klStepParents n y0 = {a} := hall y0 (klParentU0_mem_klStepParents (n + 1) x)
    have hy0_mod3 : y0.val % 3 = 0 := by
      dsimp only [y0, klParentU0]
      rw [Nat.mod_mod_of_dvd _ h3_dvd]; omega
    exact ⟨hx1, klStepParents_singleton_D1 hy0_mod3 hy0_s⟩
  · -- Case `x % 3 = 2` (`D3`): `5a + 6 ≡ 0 (mod 3^n)`, forcing `a = (4 * k_* + 2) % 3^n`.
    right
    set y0 := klParentU0 (n + 1) x
    set y1 := klParentD3 (n + 1) x
    have hy0_s : klStepParents n y0 = {a} := hall y0 (klParentU0_mem_klStepParents (n + 1) x)
    have hy1_s : klStepParents n y1 = {a} := hall y1 (klParentD3_mem_klStepParents hx2)
    have hy0_u0 : (4 * y0.val + 2) % 3 ^ n = a.val :=
      congrArg Fin.val (Finset.mem_singleton.mp (hy0_s ▸ klParentU0_mem_klStepParents n y0))
    have hy1_u0 : (4 * y1.val + 2) % 3 ^ n = a.val :=
      congrArg Fin.val (Finset.mem_singleton.mp (hy1_s ▸ klParentU0_mem_klStepParents n y1))
    have hy0_modn : y0.val ≡ 12 * (x.val / 3) + 10 [MOD 3 ^ n] := by
      dsimp only [y0, klParentU0]
      rw [Nat.ModEq, Nat.mod_mod_of_dvd _ h3n_dvd]
      congr 1; omega
    have hy1_modn : y1.val ≡ 2 * (x.val / 3) + 1 [MOD 3 ^ n] := by
      dsimp only [y1, klParentD3]
      rw [Nat.ModEq, Nat.mod_mod_of_dvd _ h3n_dvd]
    have h48 : 48 * (x.val / 3) + 42 ≡ a.val [MOD 3 ^ n] := by
      have h1 := (hy0_modn.mul_left 4).add_right 2
      have h2 : 4 * y0.val + 2 ≡ a.val [MOD 3 ^ n] := by
        rw [Nat.ModEq, hy0_u0, Nat.mod_eq_of_lt a.isLt]
      have hrew : 4 * (12 * (x.val / 3) + 10) + 2 = 48 * (x.val / 3) + 42 := by ring
      rw [← hrew]; exact h1.symm.trans h2
    have h8 : 8 * (x.val / 3) + 6 ≡ a.val [MOD 3 ^ n] := by
      have h1 := (hy1_modn.mul_left 4).add_right 2
      have h2 : 4 * y1.val + 2 ≡ a.val [MOD 3 ^ n] := by
        rw [Nat.ModEq, hy1_u0, Nat.mod_eq_of_lt a.isLt]
      have hrew : 4 * (2 * (x.val / 3) + 1) + 2 = 8 * (x.val / 3) + 6 := by ring
      rw [← hrew]; exact h1.symm.trans h2
    have h48' : 48 * (x.val / 3) + 36 ≡ 6 * a.val [MOD 3 ^ n] := by
      have hm := h8.mul_left 6
      rwa [show 6 * (8 * (x.val / 3) + 6) = 48 * (x.val / 3) + 36 by ring] at hm
    have h5a6 : 5 * a.val + 6 ≡ 0 [MOD 3 ^ n] := by
      have hcomb : (48 * (x.val / 3) + 36) + 6 ≡ 6 * a.val + 6 [MOD 3 ^ n] := h48'.add_right 6
      rw [show (48 * (x.val / 3) + 36) + 6 = 48 * (x.val / 3) + 42 by ring] at hcomb
      have h6a6 : 6 * a.val + 6 ≡ a.val [MOD 3 ^ n] := hcomb.symm.trans h48
      have hsub : (5 * a.val + 6) + a.val = 6 * a.val + 6 := by ring
      have h0 : (5 * a.val + 6) + a.val ≡ 0 + a.val [MOD 3 ^ n] := by
        rw [hsub, zero_add]; exact h6a6
      exact Nat.ModEq.add_right_cancel' a.val h0
    have h5rhs : 5 * (4 * (d3FixedPoint n).val + 2) + 6 ≡ 0 [MOD 3 ^ n] := by
      have hrew : 5 * (4 * (d3FixedPoint n).val + 2) + 6 = 4 * (5 * (d3FixedPoint n).val + 4) := by ring
      rw [hrew, d3FixedPoint_eq_mul, Nat.ModEq, show 4 * (d3FixedCoeff n * 3 ^ n) =
        (4 * d3FixedCoeff n) * 3 ^ n by ring, Nat.mul_mod_left, Nat.zero_mod]
    have h5eq : 5 * a.val ≡ 5 * (4 * (d3FixedPoint n).val + 2) [MOD 3 ^ n] :=
      Nat.ModEq.add_right_cancel' 6 (h5a6.trans h5rhs.symm)
    have hcop5 : Nat.Coprime 5 (3 ^ n) := Nat.Coprime.pow_right n (by decide)
    have haeq : a.val ≡ 4 * (d3FixedPoint n).val + 2 [MOD 3 ^ n] :=
      Nat.ModEq.cancel_left_of_coprime hcop5.symm h5eq
    rw [Nat.ModEq, Nat.mod_eq_of_lt a.isLt] at haeq
    exact ⟨hx2, haeq⟩

/-- Extension of the 2-step singleton ancestor classification to EVERY depth `m ≥ 2` (`m = k + 2`). -/
theorem klAncSet_ge_two_singleton_mem (k : ℕ) {n : ℕ} (hn : 2 ≤ n)
    (i : Fin (3 ^ (n + (k + 2)))) (a : Fin (3 ^ n))
    (hs : klAncSet (k + 2) n {i} = {a}) :
    a = d1FixedPoint n ∨ a.val = (4 * (d3FixedPoint n).val + 2) % 3 ^ n := by
  induction k with
  | zero =>
    rcases klAncSet_two_singleton_mem hn i a hs with ⟨_, h1⟩ | ⟨_, h2⟩
    · exact Or.inl h1
    · exact Or.inr h2
  | succ k ih =>
    set y := klParentU0 (n + (k + 2)) i
    have hsub : klAncSet (k + 2) n {y} ⊆ klAncSet ((k + 2) + 1) n {i} := by
      intro z hz
      change z ∈ klAncSet (k + 2) n (({i} : Finset _).biUnion (klStepParents (n + (k + 2))))
      rw [Finset.singleton_biUnion]
      exact klAncSet_mono (Finset.singleton_subset_iff.mpr (klParentU0_mem_klStepParents (n + (k + 2)) i)) hz
    have hs' : klAncSet (k + 2) n {y} = {a} := by
      rw [hs] at hsub
      rcases klAncSet_nonempty (k + 2) n y with ⟨w, hw⟩
      have hwa : w = a := Finset.mem_singleton.mp (hsub hw)
      ext z
      constructor
      · intro hz; exact hsub hz
      · intro hz; rw [Finset.mem_singleton.mp hz, ← hwa]; exact hw
    exact ih y hs'

/-- **Exact 3-Step Universal Branching (Zero Singletons!)**:
for EVERY `n ≥ 2` and EVERY `i : Fin (3^(n + 3))`, `2 ≤ (klAncSet 3 n {i}).card`! -/
theorem two_le_card_klAncSet_three {n : ℕ} (hn : 2 ≤ n) (i : Fin (3 ^ (n + 3))) :
    2 ≤ (klAncSet 3 n {i}).card := by
  have hne := klAncSet_nonempty 3 n i
  by_contra hlt
  have hcard1 : (klAncSet 3 n {i}).card = 1 := by
    have hge1 : 1 ≤ (klAncSet 3 n {i}).card := Finset.card_pos.mpr hne
    omega
  rcases Finset.card_eq_one.mp hcard1 with ⟨a, ha⟩
  have h3_dvd : 3 ∣ 3 ^ (n + 2) := ⟨3 ^ (n + 1), pow_succ' 3 (n + 1)⟩
  have h3n1_dvd : 3 ^ (n + 1) ∣ 3 ^ (n + 2) := ⟨3, pow_succ 3 (n + 1)⟩
  have h3n_dvd_n1 : 3 ^ n ∣ 3 ^ (n + 1) := ⟨3, pow_succ 3 n⟩
  have h3n_dvd_n2 : 3 ^ n ∣ 3 ^ (n + 2) := dvd_trans h3n_dvd_n1 h3n1_dvd
  have h9_dvd : 9 ∣ 3 ^ n := ⟨3 ^ (n - 2), by
    calc 3 ^ n = 3 ^ ((n - 2) + 2) := by congr 1; omega
      _ = 3 ^ (n - 2) * 3 ^ 2 := pow_add 3 (n - 2) 2
      _ = 9 * 3 ^ (n - 2) := by ring⟩
  have h27_dvd : 27 ∣ 3 ^ (n + 1) := ⟨3 ^ (n - 2), by
    calc 3 ^ (n + 1) = 3 ^ ((n - 2) + 3) := by congr 1; omega
      _ = 3 ^ (n - 2) * 3 ^ 3 := pow_add 3 (n - 2) 3
      _ = 27 * 3 ^ (n - 2) := by ring⟩
  -- Every 1-step parent `x ∈ klStepParents (n + 2) i` must satisfy `klAncSet 2 n {x} = {a}`.
  have hpar2 : ∀ x ∈ klStepParents (n + 2) i, klAncSet 2 n {x} = {a} := by
    intro x hx
    have hsub : klAncSet 2 n {x} ⊆ klAncSet 3 n {i} := by
      intro z hz
      change z ∈ klAncSet 2 n (({i} : Finset _).biUnion (klStepParents (n + 2)))
      rw [Finset.singleton_biUnion]
      exact klAncSet_mono (Finset.singleton_subset_iff.mpr hx) hz
    rw [ha] at hsub
    rcases klAncSet_nonempty 2 n x with ⟨w, hw⟩
    have hwa : w = a := Finset.mem_singleton.mp (hsub hw)
    ext z
    constructor
    · intro hz; exact hsub hz
    · intro hz; rw [Finset.mem_singleton.mp hz, ← hwa]; exact hw
  -- Note `d1FixedPoint n ≠ (4 * d3FixedPoint n + 2) % 3^n` (mod 3: `2 ≠ 0`!).
  have hdisj_a : (d1FixedPoint n).val ≠ (4 * (d3FixedPoint n).val + 2) % 3 ^ n := by
    intro heq
    have h3_dvd_n : 3 ∣ 3 ^ n := ⟨3 ^ (n - 1), by conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']⟩
    have hl : (d1FixedPoint n).val % 3 = 2 := by
      unfold d1FixedPoint; dsimp only
      rcases h3_dvd_n with ⟨t, ht⟩
      have hpos : 1 ≤ 3 ^ n := Nat.pow_pos (by decide)
      omega
    have hr : ((4 * (d3FixedPoint n).val + 2) % 3 ^ n) % 3 = 0 := by
      rw [Nat.mod_mod_of_dvd _ h3_dvd_n]
      exact d3FixedPoint_next4_mod3 (by omega)
    rw [heq] at hl; omega
  -- Inspect `x0 = klParentU0 (n + 2) i`:
  set x0 := klParentU0 (n + 2) i
  have hx0_2 := klAncSet_two_singleton_mem hn x0 a (hpar2 x0 (klParentU0_mem_klStepParents (n + 2) i))
  rcases hx0_2 with ⟨hx0_mod, ha_d1⟩ | ⟨hx0_mod, ha_d3⟩
  · -- Branch 1: `a = d1FixedPoint n`, so EVERY parent `x` of `i` has `x % 3 = 1`!
    have hi_mod : i.val % 3 = 2 := by
      have hm : (4 * i.val + 2) % 3 = 1 := by
        have h1 := Nat.mod_mod_of_dvd (4 * i.val + 2) h3_dvd
        dsimp only [x0, klParentU0] at hx0_mod
        rw [hx0_mod] at h1; exact h1.symm
      omega
    set x1 := klParentD3 (n + 2) i
    have hx1_2 := klAncSet_two_singleton_mem hn x1 a (hpar2 x1 (klParentD3_mem_klStepParents hi_mod))
    have hx1_mod : x1.val % 3 = 1 := by
      rcases hx1_2 with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact h1
      · exact absurd (ha_d1 ▸ h2) hdisj_a
    -- For `x ∈ {x0, x1}`, `y = klParentU0 (n + 1) x` has `y % 3 = 0` and `klParentD1 n y = d1FixedPoint n`,
    -- which fixes `4 * y ≡ -3 (mod 3^(n + 1))`, hence `16 * x + 11 ≡ 0 (mod 3^(n + 1))`!
    have h16x : ∀ x : Fin (3 ^ (n + 2)), x.val % 3 = 1 → klAncSet 2 n {x} = {d1FixedPoint n} →
        16 * x.val + 11 ≡ 0 [MOD 3 ^ (n + 1)] := by
      intro x hx1 hxs
      have hy_s := klAncSet_two_eq_singleton_iff.mp hxs (klParentU0 (n + 1) x)
        (klParentU0_mem_klStepParents (n + 1) x)
      set y := klParentU0 (n + 1) x
      have hy0 : y.val % 3 = 0 := by
        dsimp only [y, klParentU0]
        rw [Nat.mod_mod_of_dvd _ (⟨3 ^ n, pow_succ' 3 n⟩ : 3 ∣ 3 ^ (n + 1))]; omega
      have hd1 : klParentD1 n y = d1FixedPoint n :=
        Finset.mem_singleton.mp (hy_s ▸ klParentD1_mem_klStepParents hy0)
      have h4q : (4 * (y.val / 3)) % 3 ^ n = 3 ^ n - 1 := congrArg Fin.val hd1
      have h4q1 : 4 * (y.val / 3) + 1 ≡ 0 [MOD 3 ^ n] := by
        have hpos : 1 ≤ 3 ^ n := Nat.pow_pos (by decide)
        rw [Nat.ModEq, Nat.add_mod, h4q, Nat.zero_mod]
        have hrew : (3 ^ n - 1) + 1 % 3 ^ n = 3 ^ n + (1 % 3 ^ n - 1) := by
          have : 1 % 3 ^ n = 1 := Nat.mod_eq_of_lt (by have := Nat.pow_le_pow_right (by decide : 1 ≤ 3) hn; omega)
          omega
        have h1m : 1 % 3 ^ n = 1 := Nat.mod_eq_of_lt (by have := Nat.pow_le_pow_right (by decide : 1 ≤ 3) hn; omega)
        rw [h1m, show 3 ^ n - 1 + 1 = 3 ^ n by omega, Nat.mod_self]
      have h4y3 : 4 * y.val + 3 ≡ 0 [MOD 3 ^ (n + 1)] := by
        have hmul := Nat.ModEq.mul_left' 3 h4q1
        rw [show 3 * 3 ^ n = 3 ^ (n + 1) by rw [pow_succ'], mul_zero] at hmul
        rwa [show 3 * (4 * (y.val / 3) + 1) = 4 * y.val + 3 by omega] at hmul
      have hym : y.val ≡ 4 * x.val + 2 [MOD 3 ^ (n + 1)] := by
        dsimp only [y, klParentU0]; exact Nat.mod_modEq _ _
      have h16 := (hym.mul_left 4).add_right 3
      rw [show 4 * (4 * x.val + 2) + 3 = 16 * x.val + 11 by ring] at h16
      exact h16.symm.trans h4y3
    have hx0_16 := h16x x0 hx0_mod (ha_d1 ▸ hpar2 x0 (klParentU0_mem_klStepParents (n + 2) i))
    have hx1_16 := h16x x1 hx1_mod (ha_d1 ▸ hpar2 x1 (klParentD3_mem_klStepParents hi_mod))
    -- `x0 ≡ 12 * q + 10` and `x1 ≡ 2 * q + 1 (mod 3^(n + 1))` (`q = i / 3`):
    have hx0_q : x0.val ≡ 12 * (i.val / 3) + 10 [MOD 3 ^ (n + 1)] := by
      dsimp only [x0, klParentU0]
      rw [Nat.ModEq, Nat.mod_mod_of_dvd _ h3n1_dvd]; congr 1; omega
    have hx1_q : x1.val ≡ 2 * (i.val / 3) + 1 [MOD 3 ^ (n + 1)] := by
      dsimp only [x1, klParentD3]
      rw [Nat.ModEq, Nat.mod_mod_of_dvd _ h3n1_dvd]
    have hA : 192 * (i.val / 3) + 171 ≡ 0 [MOD 3 ^ (n + 1)] := by
      have h1 := (hx0_q.mul_left 16).add_right 11
      rw [show 16 * (12 * (i.val / 3) + 10) + 11 = 192 * (i.val / 3) + 171 by ring] at h1
      exact h1.symm.trans hx0_16
    have hB : 192 * (i.val / 3) + 162 ≡ 0 [MOD 3 ^ (n + 1)] := by
      have h1 := ((hx1_q.mul_left 16).add_right 11).mul_left 6
      rw [show 6 * (16 * (2 * (i.val / 3) + 1) + 11) = 192 * (i.val / 3) + 162 by ring] at h1
      have h2 := hx1_16.mul_left 6
      rw [mul_zero] at h2
      exact h1.symm.trans h2
    have h9_zero : 9 ≡ 0 [MOD 3 ^ (n + 1)] := by
      have hdiff : 9 + (192 * (i.val / 3) + 162) ≡ 0 + (192 * (i.val / 3) + 162) [MOD 3 ^ (n + 1)] := by
        rw [show 9 + (192 * (i.val / 3) + 162) = 192 * (i.val / 3) + 171 by ring, zero_add]
        exact hA.trans hB.symm
      exact Nat.ModEq.add_right_cancel' (192 * (i.val / 3) + 162) hdiff
    rw [Nat.ModEq, Nat.zero_mod] at h9_zero
    have h27 : 9 % 27 = 0 := by
      have hm := Nat.mod_mod_of_dvd 9 h27_dvd
      rw [h9_zero] at hm; simpa using hm.symm
    omega
  · -- Branch 2: `a = (4 * d3FixedPoint n + 2) % 3^n`, so EVERY parent `x` of `i` has `x % 3 = 2`!
    have hi_mod : i.val % 3 = 0 := by
      have hm : (4 * i.val + 2) % 3 = 2 := by
        have h1 := Nat.mod_mod_of_dvd (4 * i.val + 2) h3_dvd
        dsimp only [x0, klParentU0] at hx0_mod
        rw [hx0_mod] at h1; exact h1.symm
      omega
    set x1 := klParentD1 (n + 2) i
    have hx1_2 := klAncSet_two_singleton_mem hn x1 a (hpar2 x1 (klParentD1_mem_klStepParents hi_mod))
    have hx1_mod : x1.val % 3 = 2 := by
      rcases hx1_2 with ⟨_, h1⟩ | ⟨h2, _⟩
      · exact absurd (h1 ▸ ha_d3) hdisj_a
      · exact h2
    -- For `x ∈ {x0, x1}`, `klParentU0 (n + 1) x` has `4 * (4 * x + 2) + 2 ≡ a (mod 3^n)`, i.e.
    -- `16 * x + 10 ≡ a (mod 3^n)`!
    have h16x : ∀ x : Fin (3 ^ (n + 2)), klAncSet 2 n {x} = {a} →
        16 * x.val + 10 ≡ a.val [MOD 3 ^ n] := by
      intro x hxs
      set y := klParentU0 (n + 1) x
      have hy_s := klAncSet_two_eq_singleton_iff.mp hxs y (klParentU0_mem_klStepParents (n + 1) x)
      have hy_u0 : (4 * y.val + 2) % 3 ^ n = a.val :=
        congrArg Fin.val (Finset.mem_singleton.mp (hy_s ▸ klParentU0_mem_klStepParents n y))
      have hym : y.val ≡ 4 * x.val + 2 [MOD 3 ^ n] := by
        dsimp only [y, klParentU0]
        rw [Nat.ModEq, Nat.mod_mod_of_dvd _ h3n_dvd_n1]
      have h1 := (hym.mul_left 4).add_right 2
      have h2 : 4 * y.val + 2 ≡ a.val [MOD 3 ^ n] := by
        rw [Nat.ModEq, hy_u0, Nat.mod_eq_of_lt a.isLt]
      rw [show 4 * (4 * x.val + 2) + 2 = 16 * x.val + 10 by ring] at h1
      exact h1.symm.trans h2
    have hx0_16 := h16x x0 (hpar2 x0 (klParentU0_mem_klStepParents (n + 2) i))
    have hx1_16 := h16x x1 (hpar2 x1 (klParentD1_mem_klStepParents hi_mod))
    -- `x0 ≡ 12 * q + 2` and `x1 ≡ 4 * q (mod 3^n)` (`q = i / 3`):
    have hx0_q : x0.val ≡ 12 * (i.val / 3) + 2 [MOD 3 ^ n] := by
      dsimp only [x0, klParentU0]
      rw [Nat.ModEq, Nat.mod_mod_of_dvd _ h3n_dvd_n2]; congr 1; omega
    have hx1_q : x1.val ≡ 4 * (i.val / 3) [MOD 3 ^ n] := by
      dsimp only [x1, klParentD1]
      rw [Nat.ModEq, Nat.mod_mod_of_dvd _ h3n_dvd_n2]
    have hA : 192 * (i.val / 3) + 42 ≡ a.val [MOD 3 ^ n] := by
      have h1 := (hx0_q.mul_left 16).add_right 10
      rw [show 16 * (12 * (i.val / 3) + 2) + 10 = 192 * (i.val / 3) + 42 by ring] at h1
      exact h1.symm.trans hx0_16
    have hB : 192 * (i.val / 3) + 30 ≡ 3 * a.val [MOD 3 ^ n] := by
      have h1 := ((hx1_q.mul_left 16).add_right 10).mul_left 3
      rw [show 3 * (16 * (4 * (i.val / 3)) + 10) = 192 * (i.val / 3) + 30 by ring] at h1
      exact h1.symm.trans (hx1_16.mul_left 3)
    have h2a12 : 2 * a.val + 12 ≡ 0 [MOD 3 ^ n] := by
      have h1 : (192 * (i.val / 3) + 30) + 12 ≡ 3 * a.val + 12 [MOD 3 ^ n] := hB.add_right 12
      rw [show (192 * (i.val / 3) + 30) + 12 = 192 * (i.val / 3) + 42 by ring] at h1
      have h3a12 : 3 * a.val + 12 ≡ a.val [MOD 3 ^ n] := h1.symm.trans hA
      have hsub : (2 * a.val + 12) + a.val = 3 * a.val + 12 := by ring
      have h0 : (2 * a.val + 12) + a.val ≡ 0 + a.val [MOD 3 ^ n] := by
        rw [hsub, zero_add]; exact h3a12
      exact Nat.ModEq.add_right_cancel' a.val h0
    -- Also `5 * a + 6 ≡ 0 (mod 3^n)` from `a = (4 * d3FixedPoint n + 2) % 3^n`:
    have h5a6 : 5 * a.val + 6 ≡ 0 [MOD 3 ^ n] := by
      have ha_me : a.val ≡ 4 * (d3FixedPoint n).val + 2 [MOD 3 ^ n] := by
        rw [Nat.ModEq, ha_d3, Nat.mod_mod]
      have h1 := (ha_me.mul_left 5).add_right 6
      have h2 : 5 * (4 * (d3FixedPoint n).val + 2) + 6 ≡ 0 [MOD 3 ^ n] := by
        have hrew : 5 * (4 * (d3FixedPoint n).val + 2) + 6 = 4 * (5 * (d3FixedPoint n).val + 4) := by ring
        rw [hrew, d3FixedPoint_eq_mul, Nat.ModEq,
            show 4 * (d3FixedCoeff n * 3 ^ n) = (4 * d3FixedCoeff n) * 3 ^ n by ring,
            Nat.mul_mod_left, Nat.zero_mod]
      exact h1.trans h2
    -- Eliminate `a`: `5*(2a + 12) - 2*(5a + 6) = 48 ≡ 0 (mod 3^n)`, impossible since `9 ∣ 3^n` and `¬ 9 ∣ 48`!
    have h48_zero : 48 ≡ 0 [MOD 3 ^ n] := by
      have h1 := h2a12.mul_left 5
      have h2 := h5a6.mul_left 2
      have h3 : 10 * a.val + 60 ≡ 10 * a.val + 12 [MOD 3 ^ n] := by
        calc 10 * a.val + 60 = 5 * (2 * a.val + 12) := by ring
          _ ≡ 5 * 0 [MOD 3 ^ n] := h1
          _ = 2 * 0 := by ring
          _ ≡ 2 * (5 * a.val + 6) [MOD 3 ^ n] := h2.symm
          _ = 10 * a.val + 12 := by ring
      have h4 : 48 + (10 * a.val + 12) ≡ 0 + (10 * a.val + 12) [MOD 3 ^ n] := by
        rw [show 48 + (10 * a.val + 12) = 10 * a.val + 60 by ring, zero_add]; exact h3
      exact Nat.ModEq.add_right_cancel' (10 * a.val + 12) h4
    rw [Nat.ModEq, Nat.zero_mod] at h48_zero
    have h9 : 48 % 9 = 0 := by
      have hm := Nat.mod_mod_of_dvd 48 h9_dvd
      rw [h48_zero] at hm; simpa using hm.symm
    omega

/-- **Universal Strict Branching for ALL `m ≥ 3` and `n ≥ 2`**:
for every `k : ℕ`, `n ≥ 2`, and `i : Fin (3^(n + (k + 3)))`, `2 ≤ (klAncSet (k + 3) n {i}).card`! -/
theorem two_le_card_klAncSet_ge_three (k : ℕ) {n : ℕ} (hn : 2 ≤ n)
    (i : Fin (3 ^ (n + (k + 3)))) :
    2 ≤ (klAncSet (k + 3) n {i}).card := by
  induction k with
  | zero => exact two_le_card_klAncSet_three hn i
  | succ k ih =>
    set y := klParentU0 (n + (k + 3)) i
    have hsub : klAncSet (k + 3) n {y} ⊆ klAncSet ((k + 3) + 1) n {i} := by
      intro z hz
      change z ∈ klAncSet (k + 3) n (({i} : Finset _).biUnion (klStepParents (n + (k + 3))))
      rw [Finset.singleton_biUnion]
      exact klAncSet_mono (Finset.singleton_subset_iff.mpr (klParentU0_mem_klStepParents (n + (k + 3)) i)) hz
    exact le_trans (ih y) (Finset.card_le_card hsub)

end ThreeAdicFixedPointsAndPreimageGraph


/-!
## 2. Greedy Balanced Diluted Preimage-Tree Construction (`T ∪ D`)
-/

section GreedyDilutedPreimageTree

/-- All `D1` and `D3` coupling neighbors of `y` on `Fin (3^n)` (including `y` itself):
forward/backward images under `j ↦ (3j + 2) mod 3^n` and `k ↦ (6k + 4) mod 3^n`. -/
def d1d3Neighbors (n : ℕ) (y : Fin (3 ^ n)) : Finset (Fin (3 ^ n)) :=
  ({y,
    ⟨(3 * y.val + 2) % 3 ^ n, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩,
    ⟨(6 * y.val + 4) % 3 ^ n, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩} : Finset (Fin (3 ^ n))) ∪
  Finset.univ.filter (fun j : Fin (3 ^ n) => (3 * j.val + 2) % 3 ^ n = y.val) ∪
  Finset.univ.filter (fun k : Fin (3 ^ n) => (6 * k.val + 4) % 3 ^ n = y.val)

theorem self_mem_d1d3Neighbors (n : ℕ) (y : Fin (3 ^ n)) : y ∈ d1d3Neighbors n y := by
  unfold d1d3Neighbors
  simp

theorem d1_edge_mem_d1d3Neighbors {n : ℕ} {a b : Fin (3 ^ n)}
    (h : (3 * b.val + 2) % 3 ^ n = a.val) :
    a ∈ d1d3Neighbors n b ∧ b ∈ d1d3Neighbors n a := by
  unfold d1d3Neighbors
  constructor
  · apply Finset.mem_union_left
    apply Finset.mem_union_left
    simp only [Finset.mem_insert, Finset.mem_singleton]
    right; left; exact Fin.ext h.symm
  · apply Finset.mem_union_left
    apply Finset.mem_union_right
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact h

theorem d3_edge_mem_d1d3Neighbors {n : ℕ} {a b : Fin (3 ^ n)}
    (h : (6 * b.val + 4) % 3 ^ n = a.val) :
    a ∈ d1d3Neighbors n b ∧ b ∈ d1d3Neighbors n a := by
  unfold d1d3Neighbors
  constructor
  · apply Finset.mem_union_left
    apply Finset.mem_union_left
    simp only [Finset.mem_insert, Finset.mem_singleton]
    right; right; exact Fin.ext h.symm
  · apply Finset.mem_union_right
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact h

/-- Uniform `O(1)` degree bound `(d1d3Neighbors n y).card ≤ 9` for EVERY `n : ℕ` and `y : Fin (3^n)`. -/
theorem card_d1d3Neighbors_le (n : ℕ) (y : Fin (3 ^ n)) : (d1d3Neighbors n y).card ≤ 9 := by
  cases n with
  | zero =>
    have hle : (d1d3Neighbors 0 y).card ≤ (Finset.univ : Finset (Fin (3 ^ 0))).card :=
      Finset.card_le_univ _
    simp only [Finset.card_univ, Fintype.card_fin, pow_zero] at hle
    omega
  | succ m =>
    unfold d1d3Neighbors
    let A : Finset (Fin (3 ^ (m + 1))) :=
      {y,
       ⟨(3 * y.val + 2) % 3 ^ (m + 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩,
       ⟨(6 * y.val + 4) % 3 ^ (m + 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩}
    let B : Finset (Fin (3 ^ (m + 1))) :=
      Finset.univ.filter (fun j : Fin (3 ^ (m + 1)) => (3 * j.val + 2) % 3 ^ (m + 1) = y.val)
    let C : Finset (Fin (3 ^ (m + 1))) :=
      Finset.univ.filter (fun k : Fin (3 ^ (m + 1)) => (6 * k.val + 4) % 3 ^ (m + 1) = y.val)
    have hA : A.card ≤ 3 :=
      le_trans (Finset.card_insert_le _ _) (by
        have h1 := Finset.card_insert_le
          (⟨(3 * y.val + 2) % 3 ^ (m + 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ : Fin (3 ^ (m + 1)))
          ({⟨(6 * y.val + 4) % 3 ^ (m + 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩} : Finset (Fin (3 ^ (m + 1))))
        simp only [Finset.card_singleton] at h1
        omega)
    have hpow : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m
    have hpos_m : 0 < 3 ^ m := Nat.pow_pos (by decide)
    let qfn : Fin (3 ^ (m + 1)) → Fin 3 := fun j =>
      ⟨j.val / 3 ^ m, by
        have hj : j.val < 3 ^ (m + 1) := j.isLt
        have hj' : j.val < 3 * 3 ^ m := by omega
        exact Nat.div_lt_of_lt_mul (by linarith)⟩
    have hB : B.card ≤ 3 := by
      have hinj : Set.InjOn qfn (B : Set (Fin (3 ^ (m + 1)))) := by
        intro j hj k hk hEq
        simp only [Finset.mem_coe, B, Finset.mem_filter, Finset.mem_univ, true_and] at hj hk
        have hdiv : j.val / 3 ^ m = k.val / 3 ^ m := congrArg Fin.val hEq
        have hme : 3 * j.val + 2 ≡ 3 * k.val + 2 [MOD 3 ^ (m + 1)] := by
          rw [Nat.ModEq, hj, hk]
        have h3 : 3 * j.val ≡ 3 * k.val [MOD 3 * 3 ^ m] := by
          rw [← hpow]; exact Nat.ModEq.add_right_cancel' 2 hme
        have hmod : j.val % 3 ^ m = k.val % 3 ^ m := by
          rw [Nat.ModEq, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at h3
          exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) h3
        have hdm1 := Nat.div_add_mod j.val (3 ^ m)
        have hdm2 := Nat.div_add_mod k.val (3 ^ m)
        rw [hdiv, hmod] at hdm1
        exact Fin.ext (by omega)
      have hcard := Finset.card_le_card_of_injOn qfn (fun _ _ => Finset.mem_univ _) hinj
      simpa only [Finset.card_univ, Fintype.card_fin] using hcard
    have hC : C.card ≤ 3 := by
      have hcop2 : Nat.Coprime 2 (3 ^ m) := Nat.Coprime.pow_right m (by decide)
      have hinj : Set.InjOn qfn (C : Set (Fin (3 ^ (m + 1)))) := by
        intro j hj k hk hEq
        simp only [Finset.mem_coe, C, Finset.mem_filter, Finset.mem_univ, true_and] at hj hk
        have hdiv : j.val / 3 ^ m = k.val / 3 ^ m := congrArg Fin.val hEq
        have hme : 6 * j.val + 4 ≡ 6 * k.val + 4 [MOD 3 ^ (m + 1)] := by
          rw [Nat.ModEq, hj, hk]
        have h6 : 3 * (2 * j.val) ≡ 3 * (2 * k.val) [MOD 3 * 3 ^ m] := by
          have h1 := Nat.ModEq.add_right_cancel' 4 hme
          rw [← hpow]
          simpa only [show 3 * (2 * j.val) = 6 * j.val by ring,
                      show 3 * (2 * k.val) = 6 * k.val by ring] using h1
        have h2 : 2 * j.val ≡ 2 * k.val [MOD 3 ^ m] := by
          rw [Nat.ModEq, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at h6
          exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) h6
        have hmod : j.val % 3 ^ m = k.val % 3 ^ m :=
          Nat.ModEq.cancel_left_of_coprime hcop2.symm h2
        have hdm1 := Nat.div_add_mod j.val (3 ^ m)
        have hdm2 := Nat.div_add_mod k.val (3 ^ m)
        rw [hdiv, hmod] at hdm1
        exact Fin.ext (by omega)
      have hcard := Finset.card_le_card_of_injOn qfn (fun _ _ => Finset.mem_univ _) hinj
      simpa only [Finset.card_univ, Fintype.card_fin] using hcard
    have h1 := Finset.card_union_le (A ∪ B) C
    have h2 := Finset.card_union_le A B
    change (A ∪ B ∪ C).card ≤ 9
    omega

/-- The 3 forbidden base vertices at level `n`: the `D1` fixed point, the `D3` fixed point, and
the `U_0` parent of the `D3` fixed point (covering all `D1`/`D3` self-loops AND all `m ≥ 2`
singleton ancestors!). -/
def badSingletonAncs (n : ℕ) : Finset (Fin (3 ^ n)) :=
  {d1FixedPoint n, d3FixedPoint n,
   ⟨(4 * (d3FixedPoint n).val + 2) % 3 ^ n, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩}

theorem card_badSingletonAncs_le_three (n : ℕ) : (badSingletonAncs n).card ≤ 3 := by
  unfold badSingletonAncs
  refine le_trans (Finset.card_insert_le _ _) ?_
  have h1 := Finset.card_insert_le (d3FixedPoint n)
    ({⟨(4 * (d3FixedPoint n).val + 2) % 3 ^ n, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩} : Finset (Fin (3 ^ n)))
  simp only [Finset.card_singleton] at h1
  omega

/-- Structural predicate for a valid `m`-step diluted preimage tree `(T, D)` on `Fin (3^n₀)`:
`D` is disjoint from `T` and from `badSingletonAncs n₀`, creates ZERO `D1`/`D3` coupling edges
touching `D` inside `T ∪ D`, and keeps all `m`-step descendant cones of elements of `D` pairwise
disjoint and disjoint from `klDescSet m n₀ T`. -/
structure IsDilutedTree (m n₀ : ℕ) (T D : Finset (Fin (3 ^ n₀))) : Prop where
  disj_TD : Disjoint T D
  disj_bad : Disjoint (badSingletonAncs n₀) D
  no_d1_edge : ∀ a ∈ T ∪ D, ∀ b ∈ T ∪ D, (3 * b.val + 2) % 3 ^ n₀ = a.val → a ∈ T ∧ b ∈ T
  no_d3_edge : ∀ a ∈ T ∪ D, ∀ b ∈ T ∪ D, (6 * b.val + 4) % 3 ^ n₀ = a.val → a ∈ T ∧ b ∈ T
  disj_desc_T : ∀ x ∈ D, Disjoint (klDescSet m n₀ {x}) (klDescSet m n₀ T)
  disj_desc_D : ∀ x ∈ D, ∀ y ∈ D, x ≠ y → Disjoint (klDescSet m n₀ {x}) (klDescSet m n₀ {y})

theorem isDilutedTree_empty (m n₀ : ℕ) (T : Finset (Fin (3 ^ n₀))) :
    IsDilutedTree m n₀ T ∅ where
  disj_TD := Finset.disjoint_empty_right T
  disj_bad := Finset.disjoint_empty_right _
  no_d1_edge := fun _ ha _ hb _ => by
    simp only [Finset.union_empty] at ha hb; exact ⟨ha, hb⟩
  no_d3_edge := fun _ ha _ hb _ => by
    simp only [Finset.union_empty] at ha hb; exact ⟨ha, hb⟩
  disj_desc_T := fun _ hx => absurd hx (Finset.notMem_empty _)
  disj_desc_D := fun _ hx => absurd hx (Finset.notMem_empty _)

private theorem card_mod3_filter_ge {n₀ c : ℕ} (hn₀ : 1 ≤ n₀) (hc : c < 3) :
    3 ^ (n₀ - 1) ≤ (Finset.univ.filter (fun x : Fin (3 ^ n₀) => x.val % 3 = c)).card := by
  have hpow : 3 ^ n₀ = 3 * 3 ^ (n₀ - 1) := by
    conv_lhs => rw [show n₀ = (n₀ - 1) + 1 by omega, pow_succ']
  let f : Fin (3 ^ (n₀ - 1)) → Fin (3 ^ n₀) := fun q =>
    ⟨3 * q.val + c, by have := q.isLt; omega⟩
  have hmaps : Set.MapsTo f (Finset.univ : Finset (Fin (3 ^ (n₀ - 1))))
      (Finset.univ.filter (fun x : Fin (3 ^ n₀) => x.val % 3 = c)) := by
    intro q _
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, f]
    omega
  have hinj : Set.InjOn f (Finset.univ : Finset (Fin (3 ^ (n₀ - 1)))) := by
    intro q₁ _ q₂ _ hEq
    have hv := congrArg Fin.val hEq
    dsimp only [f] at hv
    exact Fin.ext (by omega)
  have hcard := Finset.card_le_card_of_injOn f hmaps hinj
  simpa only [Finset.card_univ, Fintype.card_fin] using hcard

/-- Greedy single-residue extension of a diluted tree: adds `r` new elements in residue class
`c mod 3` while preserving ALL `IsDilutedTree` invariants. -/
theorem exists_diluted_extend_residue (m n₀ c : ℕ) (hn₀ : 1 ≤ n₀) (hc : c < 3)
    (T D₀ : Finset (Fin (3 ^ n₀))) (hD₀ : IsDilutedTree m n₀ T D₀) (r : ℕ)
    (hcap : 3 + (10 ^ m + 9) * (T.card + D₀.card + r) < 3 ^ (n₀ - 1)) :
    ∃ D : Finset (Fin (3 ^ n₀)),
      D₀ ⊆ D ∧
      IsDilutedTree m n₀ T D ∧
      D.card = D₀.card + r ∧
      (D.filter (fun x => x.val % 3 = c)).card =
        (D₀.filter (fun x => x.val % 3 = c)).card + r := by
  induction r with
  | zero => exact ⟨D₀, Finset.Subset.refl _, hD₀, by simp, by simp⟩
  | succ r ih =>
    have hcap_r : 3 + (10 ^ m + 9) * (T.card + D₀.card + r) < 3 ^ (n₀ - 1) := by
      have : T.card + D₀.card + r ≤ T.card + D₀.card + (r + 1) := by omega
      have hmul := Nat.mul_le_mul_left (10 ^ m + 9) this
      omega
    rcases ih hcap_r with ⟨D, hD₀D, hD, hDcard, hDres⟩
    let Forb : Finset (Fin (3 ^ n₀)) :=
      badSingletonAncs n₀ ∪
      (T ∪ D).biUnion (d1d3Neighbors n₀) ∪
      klAncSet m n₀ (klDescSet m n₀ (T ∪ D))
    have hTD_card : (T ∪ D).card ≤ T.card + D.card := Finset.card_union_le T D
    have hForb_card : Forb.card ≤ 3 + (10 ^ m + 9) * (T.card + D.card) := by
      have h1 : (badSingletonAncs n₀).card ≤ 3 := card_badSingletonAncs_le_three n₀
      have h2 : ((T ∪ D).biUnion (d1d3Neighbors n₀)).card ≤ 9 * (T ∪ D).card := by
        calc ((T ∪ D).biUnion (d1d3Neighbors n₀)).card
            ≤ ∑ y ∈ T ∪ D, (d1d3Neighbors n₀ y).card := Finset.card_biUnion_le
          _ ≤ ∑ _y ∈ T ∪ D, 9 := Finset.sum_le_sum fun y _ => card_d1d3Neighbors_le n₀ y
          _ = 9 * (T ∪ D).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      have h3 : (klAncSet m n₀ (klDescSet m n₀ (T ∪ D))).card ≤ 10 ^ m * (T ∪ D).card := by
        calc (klAncSet m n₀ (klDescSet m n₀ (T ∪ D))).card
            ≤ 2 ^ m * (klDescSet m n₀ (T ∪ D)).card := card_klAncSet_le m n₀ _
          _ ≤ 2 ^ m * (5 ^ m * (T ∪ D).card) := Nat.mul_le_mul_left _ (card_klDescSet_le m n₀ _)
          _ = (2 * 5) ^ m * (T ∪ D).card := by rw [mul_pow]; ring
          _ = 10 ^ m * (T ∪ D).card := by norm_num
      have hu1 := Finset.card_union_le (badSingletonAncs n₀ ∪ (T ∪ D).biUnion (d1d3Neighbors n₀))
        (klAncSet m n₀ (klDescSet m n₀ (T ∪ D)))
      have hu2 := Finset.card_union_le (badSingletonAncs n₀) ((T ∪ D).biUnion (d1d3Neighbors n₀))
      have hmul := Nat.mul_le_mul_left (10 ^ m + 9) hTD_card
      change (badSingletonAncs n₀ ∪ (T ∪ D).biUnion (d1d3Neighbors n₀) ∪
        klAncSet m n₀ (klDescSet m n₀ (T ∪ D))).card ≤ _
      linarith only [h1, h2, h3, hu1, hu2, hmul]
    let Res := Finset.univ.filter (fun x : Fin (3 ^ n₀) => x.val % 3 = c)
    have hForb_lt_Res : Forb.card < Res.card := by
      have hRes : 3 ^ (n₀ - 1) ≤ Res.card := card_mod3_filter_ge hn₀ hc
      have hle : 3 + (10 ^ m + 9) * (T.card + D.card) ≤
          3 + (10 ^ m + 9) * (T.card + D₀.card + (r + 1)) := by
        have : T.card + D.card ≤ T.card + D₀.card + (r + 1) := by omega
        have := Nat.mul_le_mul_left (10 ^ m + 9) this
        omega
      omega
    rcases Finset.exists_mem_notMem_of_card_lt_card hForb_lt_Res with ⟨x, hxRes, hxNotForb⟩
    have hxMod : x.val % 3 = c := (Finset.mem_filter.mp hxRes).2
    have hxNotBad : x ∉ badSingletonAncs n₀ := fun h =>
      hxNotForb (Finset.mem_union_left _ (Finset.mem_union_left _ h))
    have hxNotNb : ∀ y ∈ T ∪ D, x ∉ d1d3Neighbors n₀ y := fun y hy h =>
      hxNotForb (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨y, hy, h⟩)))
    have hxNotAnc : x ∉ klAncSet m n₀ (klDescSet m n₀ (T ∪ D)) := fun h =>
      hxNotForb (Finset.mem_union_right _ h)
    have hxNotTD : x ∉ T ∪ D := fun h => hxNotNb x h (self_mem_d1d3Neighbors n₀ x)
    have hxNotT : x ∉ T := fun h => hxNotTD (Finset.mem_union_left _ h)
    have hxNotD : x ∉ D := fun h => hxNotTD (Finset.mem_union_right _ h)
    have hTD_eq : T ∪ insert x D = insert x (T ∪ D) := by ext z; simp
    have hdisj_x_TD : Disjoint (klDescSet m n₀ {x}) (klDescSet m n₀ (T ∪ D)) := by
      rw [Finset.disjoint_left]
      intro i hix hiTD
      have hx_anc : x ∈ klAncSet m n₀ {i} :=
        (mem_klAncSet_singleton_iff_mem_klDescSet_singleton m n₀ i x).mpr hix
      exact hxNotAnc (klAncSet_mono (Finset.singleton_subset_iff.mpr hiTD) hx_anc)
    have hD' : IsDilutedTree m n₀ T (insert x D) := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [Finset.disjoint_insert_right]; exact ⟨hxNotT, hD.disj_TD⟩
      · rw [Finset.disjoint_insert_right]; exact ⟨hxNotBad, hD.disj_bad⟩
      · intro a ha b hb h3
        rw [hTD_eq, Finset.mem_insert] at ha hb
        rcases ha with ha_eq | haTD <;> rcases hb with hb_eq | hbTD
        · rw [ha_eq, hb_eq] at h3
          exfalso
          have hfx : x = d1FixedPoint n₀ := (d1FixedPoint_unique n₀ x).mp h3
          exact hxNotBad (by rw [hfx]; unfold badSingletonAncs; simp)
        · rw [ha_eq] at h3
          exact absurd (d1_edge_mem_d1d3Neighbors h3).1 (hxNotNb b hbTD)
        · rw [hb_eq] at h3
          exact absurd (d1_edge_mem_d1d3Neighbors h3).2 (hxNotNb a haTD)
        · exact hD.no_d1_edge a haTD b hbTD h3
      · intro a ha b hb h6
        rw [hTD_eq, Finset.mem_insert] at ha hb
        rcases ha with ha_eq | haTD <;> rcases hb with hb_eq | hbTD
        · rw [ha_eq, hb_eq] at h6
          exfalso
          have hfx : x = d3FixedPoint n₀ := (d3FixedPoint_unique n₀ x).mp h6
          exact hxNotBad (by rw [hfx]; unfold badSingletonAncs; simp)
        · rw [ha_eq] at h6
          exact absurd (d3_edge_mem_d1d3Neighbors h6).1 (hxNotNb b hbTD)
        · rw [hb_eq] at h6
          exact absurd (d3_edge_mem_d1d3Neighbors h6).2 (hxNotNb a haTD)
        · exact hD.no_d3_edge a haTD b hbTD h6
      · intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hyD
        · exact Finset.disjoint_of_subset_right
            (klDescSet_mono Finset.subset_union_left) hdisj_x_TD
        · exact hD.disj_desc_T y hyD
      · intro y hy z hz hyz
        rcases Finset.mem_insert.mp hy with rfl | hyD <;>
          rcases Finset.mem_insert.mp hz with rfl | hzD
        · exact absurd rfl hyz
        · exact Finset.disjoint_of_subset_right
            (klDescSet_mono (Finset.singleton_subset_iff.mpr (Finset.mem_union_right _ hzD)))
            hdisj_x_TD
        · exact (Finset.disjoint_of_subset_right
            (klDescSet_mono (Finset.singleton_subset_iff.mpr (Finset.mem_union_right _ hyD)))
            hdisj_x_TD).symm
        · exact hD.disj_desc_D y hyD z hzD hyz
    refine ⟨insert x D, Finset.Subset.trans hD₀D (Finset.subset_insert x D), hD', ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hxNotD, hDcard]; omega
    · rw [Finset.filter_insert]
      simp only [hxMod, ↓reduceIte]
      rw [Finset.card_insert_of_notMem (by
        intro hmem; exact hxNotD (Finset.mem_filter.mp hmem).1), hDres]
      omega

/-- **Balanced Diluted Tree Existence**: for every `m ≥ 1`, `n₀ ≥ 1`, `T`, and `r` satisfying
`3 + (10^m + 9) * (T.card + 2 * r) < 3^(n₀ - 1)`, there exists a dilution set `D` with
`IsDilutedTree m n₀ T D`, `|D| = 2 * r`, `|D ∩ Res₁| ≥ r`, and `|D ∩ Res₂| ≥ r`. -/
theorem exists_balanced_diluted_tree (m n₀ : ℕ) (hn₀ : 1 ≤ n₀)
    (T : Finset (Fin (3 ^ n₀))) (r : ℕ)
    (hcap : 3 + (10 ^ m + 9) * (T.card + 2 * r) < 3 ^ (n₀ - 1)) :
    ∃ D : Finset (Fin (3 ^ n₀)),
      IsDilutedTree m n₀ T D ∧
      D.card = 2 * r ∧
      r ≤ (D.filter (fun x => x.val % 3 = 1)).card ∧
      r ≤ (D.filter (fun x => x.val % 3 = 2)).card := by
  have hcap1 : 3 + (10 ^ m + 9) * (T.card + (∅ : Finset (Fin (3 ^ n₀))).card + r) < 3 ^ (n₀ - 1) := by
    simp only [Finset.card_empty, add_zero]
    have hle : T.card + r ≤ T.card + 2 * r := by omega
    have := Nat.mul_le_mul_left (10 ^ m + 9) hle
    omega
  rcases exists_diluted_extend_residue m n₀ 1 hn₀ (by decide) T ∅ (isDilutedTree_empty m n₀ T) r hcap1
    with ⟨D₁, _, hD₁, hD₁card, hD₁res1⟩
  have hcap2 : 3 + (10 ^ m + 9) * (T.card + D₁.card + r) < 3 ^ (n₀ - 1) := by
    rw [hD₁card]; simp only [Finset.card_empty, zero_add]
    have hrew : T.card + r + r = T.card + 2 * r := by omega
    rwa [hrew]
  rcases exists_diluted_extend_residue m n₀ 2 hn₀ (by decide) T D₁ hD₁ r hcap2
    with ⟨D₂, hD₁D₂, hD₂, hD₂card, hD₂res2⟩
  refine ⟨D₂, hD₂, ?_, ?_, ?_⟩
  · rw [hD₂card, hD₁card]; simp only [Finset.card_empty, zero_add]; omega
  · have hsub : D₁.filter (fun x => x.val % 3 = 1) ⊆ D₂.filter (fun x => x.val % 3 = 1) :=
      Finset.filter_subset_filter _ hD₁D₂
    have hle := Finset.card_le_card hsub
    simp only [Finset.filter_empty, Finset.card_empty, zero_add] at hD₁res1
    omega
  · omega

/-- Canonical target collision pair `{0, 2}` at level `n₀ + m` (`n₀ + m ≥ 1`, so `0, 2 < 3^(n₀ + m)`). -/
def targetCollisionPair (m n₀ : ℕ) (h : 1 ≤ n₀ + m) : Finset (Fin (3 ^ (n₀ + m))) :=
  {⟨0, Nat.pow_pos (by decide)⟩,
   ⟨2, by
     have h3 : 3 ≤ 3 ^ (n₀ + m) := by
       calc 3 = 3 ^ 1 := by decide
         _ ≤ 3 ^ (n₀ + m) := Nat.pow_le_pow_right (by decide) h
     omega⟩}

theorem card_targetCollisionPair_le_two (m n₀ : ℕ) (h : 1 ≤ n₀ + m) :
    (targetCollisionPair m n₀ h).card ≤ 2 := by
  unfold targetCollisionPair
  exact le_trans (Finset.card_insert_le _ _) (by simp)

/-- For EVERY `m ≥ 2` and EVERY minimum level `N_min`, there exists an odd level `n₀ ≥ max 2 N_min`
and a balanced dilution set `D` for `T := klAncSet m n₀ (targetCollisionPair m n₀ _)` whose
cardinality `r := Nat.sqrt (T.card * 3^n₀) + 1` satisfies `T.card * 3^n₀ ≤ r^2`! -/
theorem exists_level_for_target_dilution (m N_min : ℕ) :
    ∃ n₀ : ℕ, ∃ hn₀ : 2 ≤ n₀, N_min ≤ n₀ ∧
      ∃ D : Finset (Fin (3 ^ n₀)),
        let T := klAncSet m n₀ (targetCollisionPair m n₀ (by omega))
        IsDilutedTree m n₀ T D ∧
        ∃ r : ℕ,
          T.card * 3 ^ n₀ ≤ r ^ 2 ∧
          D.card = 2 * r ∧
          r ≤ (D.filter (fun x => x.val % 3 = 1)).card ∧
          r ≤ (D.filter (fun x => x.val % 3 = 2)).card := by
  let M := 10 ^ m + 9
  let K := 2 ^ (m + 1)
  let k := max (max 1 N_min) (3 + M * (7 * K + 2) + 1)
  let n₀ := 2 * k + 1
  have hn₀_ge2 : 2 ≤ n₀ := by dsimp only [n₀, k]; omega
  have hn₀_geN : N_min ≤ n₀ := by dsimp only [n₀, k]; omega
  let T := klAncSet m n₀ (targetCollisionPair m n₀ (by omega))
  have hT_le : T.card ≤ K := by
    calc T.card ≤ 2 ^ m * (targetCollisionPair m n₀ (by omega)).card := card_klAncSet_le m n₀ _
      _ ≤ 2 ^ m * 2 := Nat.mul_le_mul_left _ (card_targetCollisionPair_le_two m n₀ _)
      _ = 2 ^ (m + 1) := (pow_succ 2 m).symm
  let r := Nat.sqrt (T.card * 3 ^ n₀) + 1
  have hr_sq : T.card * 3 ^ n₀ ≤ r ^ 2 := by
    have hlt := Nat.lt_succ_sqrt (T.card * 3 ^ n₀)
    dsimp only [r]
    nlinarith only [hlt]
  have h3pow_eq : 3 ^ (n₀ - 1) = 3 ^ k * 3 ^ k := by
    have : n₀ - 1 = k + k := by dsimp only [n₀]; omega
    rw [this, pow_add]
  have h3n0_eq : 3 ^ n₀ = 3 * (3 ^ k * 3 ^ k) := by
    have : n₀ = (n₀ - 1) + 1 := by omega
    rw [this, pow_succ', h3pow_eq]
  have hsqrt_le : Nat.sqrt (T.card * 3 ^ n₀) ≤ 3 * K * 3 ^ k := by
    have hK_ge1 : 1 ≤ K := Nat.pow_pos (by decide)
    have hsq1 : Nat.sqrt (T.card * 3 ^ n₀) ^ 2 ≤ T.card * 3 ^ n₀ := Nat.sqrt_le' _
    have hsq2 : T.card * 3 ^ n₀ ≤ (3 * K * 3 ^ k) ^ 2 := by
      calc T.card * 3 ^ n₀
          ≤ K * 3 ^ n₀ := Nat.mul_le_mul_right _ hT_le
        _ = K * (3 * (3 ^ k * 3 ^ k)) := by rw [h3n0_eq]
        _ ≤ (3 * K) * (3 * K) * (3 ^ k * 3 ^ k) := by
            have : K * 3 ≤ (3 * K) * (3 * K) := by nlinarith only [hK_ge1]
            nlinarith only [this]
        _ = (3 * K * 3 ^ k) ^ 2 := by ring
    by_contra hgt
    have hlt : 3 * K * 3 ^ k < Nat.sqrt (T.card * 3 ^ n₀) := by omega
    have hmul := Nat.mul_lt_mul'' hlt hlt
    simp only [sq] at hsq1 hsq2
    omega
  have h3k_pos : 1 ≤ 3 ^ k := Nat.pow_pos (by decide)
  have h3k_gt : 3 + M * (7 * K + 2) < 3 ^ k := by
    have hk_lt : k < 3 ^ k := Nat.lt_pow_self (by decide : 1 < 3)
    have hk_ge : 3 + M * (7 * K + 2) + 1 ≤ k := le_max_right _ _
    omega
  have hcap : 3 + (10 ^ m + 9) * (T.card + 2 * r) < 3 ^ (n₀ - 1) := by
    have hT2r : T.card + 2 * r ≤ (7 * K + 2) * 3 ^ k := by
      have h1 : r ≤ 3 * K * 3 ^ k + 1 := by dsimp only [r]; omega
      nlinarith only [hT_le, h1, h3k_pos]
    have hmul : 3 + M * (T.card + 2 * r) ≤ (3 + M * (7 * K + 2)) * 3 ^ k := by
      have h1 := Nat.mul_le_mul_left M hT2r
      nlinarith only [h1, h3k_pos]
    have hstrict : (3 + M * (7 * K + 2)) * 3 ^ k < 3 ^ k * 3 ^ k :=
      Nat.mul_lt_mul_of_pos_right h3k_gt (by omega)
    rw [h3pow_eq]
    exact lt_of_le_of_lt hmul hstrict
  rcases exists_balanced_diluted_tree m n₀ (by omega) T r hcap with ⟨D, hD, hDcard, hD1, hD2⟩
  exact ⟨n₀, hn₀_ge2, hn₀_geN, D, hD, r, hr_sq, hDcard, hD1, hD2⟩

/-- **Exact Non-Propagation Outside `klDescSet m n₀ T`**:
for EVERY `m ≥ 2` (`m = k + 2`), EVERY `n₀ ≥ 2`, EVERY `IsDilutedTree (k + 2) n₀ T D`, and EVERY
`i : Fin (3^(n₀ + (k + 2)))` with `i ∉ klDescSet (k + 2) n₀ T`, there exists AT LEAST ONE
`(k + 2)`-step ancestor `a ∈ klAncSet (k + 2) n₀ {i}` lying OUTSIDE `T ∪ D`! -/
theorem dilutedTree_non_propagation (k : ℕ) {n₀ : ℕ} (hn₀ : 2 ≤ n₀)
    {T D : Finset (Fin (3 ^ n₀))} (hD : IsDilutedTree (k + 2) n₀ T D)
    (i : Fin (3 ^ (n₀ + (k + 2)))) (hi : i ∉ klDescSet (k + 2) n₀ T) :
    ∃ a ∈ klAncSet (k + 2) n₀ {i}, a ∉ T ∪ D := by
  by_contra hall
  push Not at hall
  -- First, `klAncSet (k + 2) n₀ {i}` is completely disjoint from `T`:
  have hdisj_T : ∀ a ∈ klAncSet (k + 2) n₀ {i}, a ∉ T := by
    intro a ha haT
    have hid : i ∈ klDescSet (k + 2) n₀ {a} :=
      (mem_klAncSet_singleton_iff_mem_klDescSet_singleton (k + 2) n₀ i a).mp ha
    exact hi (klDescSet_mono (Finset.singleton_subset_iff.mpr haT) hid)
  -- Hence every ancestor lies in `D`:
  have hall_D : ∀ a ∈ klAncSet (k + 2) n₀ {i}, a ∈ D := by
    intro a ha
    rcases Finset.mem_union.mp (hall a ha) with haT | haD
    · exact absurd haT (hdisj_T a ha)
    · exact haD
  -- Furthermore `klAncSet (k + 2) n₀ {i}` cannot contain two distinct elements of `D`!
  have hsubsingleton : ∀ a ∈ klAncSet (k + 2) n₀ {i}, ∀ b ∈ klAncSet (k + 2) n₀ {i}, a = b := by
    intro a ha b hb
    by_contra hab
    have hda : i ∈ klDescSet (k + 2) n₀ {a} :=
      (mem_klAncSet_singleton_iff_mem_klDescSet_singleton (k + 2) n₀ i a).mp ha
    have hdb : i ∈ klDescSet (k + 2) n₀ {b} :=
      (mem_klAncSet_singleton_iff_mem_klDescSet_singleton (k + 2) n₀ i b).mp hb
    exact Finset.disjoint_left.mp (hD.disj_desc_D a (hall_D a ha) b (hall_D b hb) hab) hda hdb
  -- Therefore `klAncSet (k + 2) n₀ {i} = {a}` for some `a ∈ D`!
  rcases klAncSet_nonempty (k + 2) n₀ i with ⟨a, ha⟩
  have hsing : klAncSet (k + 2) n₀ {i} = {a} := by
    ext b
    simp only [Finset.mem_singleton]
    exact ⟨fun hb => hsubsingleton b hb a ha, fun hb => hb ▸ ha⟩
  -- By our exact `m ≥ 2` singleton classification, `a ∈ badSingletonAncs n₀`, contradicting `disj_bad`!
  have hbad : a ∈ badSingletonAncs n₀ := by
    rcases klAncSet_ge_two_singleton_mem k hn₀ i a hsing with rfl | ha_d3
    · unfold badSingletonAncs; simp
    · unfold badSingletonAncs
      simp only [Finset.mem_insert, Finset.mem_singleton]
      right; right; exact Fin.ext ha_d3
  exact Finset.disjoint_left.mp hD.disj_bad hbad (hall_D a ha)

end GreedyDilutedPreimageTree


/-!
## 3. 6th Exact Unconditional Wall-1 Barrier — Multi-Step Refutation of Both `C_α` and `M_α` Cones
-/

section DilutedPreimageConeBarriers

/-- Diluted preimage-tree spike `f(x) = ε` on `T ∪ D`, `1` elsewhere. -/
noncomputable def dilutedSpike {n : ℕ} (T D : Finset (Fin (3 ^ n))) (ε : ℝ) (x : Fin (3 ^ n)) : ℝ :=
  if x ∈ T ∪ D then ε else 1

/-- Generic `D1` branch-A negative-moment factor `f((12q + 2) mod 3^n)^(-q_exp / 2)`. -/
noncomputable def klNegD1FactorA {n : ℕ} (f : Fin (3 ^ n) → ℝ) (q_exp : ℝ) (q : Fin (3 ^ n)) : ℝ :=
  (f ⟨(12 * q.val + 2) % 3 ^ n, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩) ^ (-q_exp / 2)

/-- Generic `D1` branch-B negative-moment factor `f((4q) mod 3^n)^(-q_exp / 2)`. -/
noncomputable def klNegD1FactorB {n : ℕ} (f : Fin (3 ^ n) → ℝ) (q_exp : ℝ) (q : Fin (3 ^ n)) : ℝ :=
  (f ⟨(4 * q.val) % 3 ^ n, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩) ^ (-q_exp / 2)

/-- Generic `D3` branch-A negative-moment factor `f((12q + 10) mod 3^n)^(-q_exp / 2)`. -/
noncomputable def klNegD3FactorA {n : ℕ} (f : Fin (3 ^ n) → ℝ) (q_exp : ℝ) (q : Fin (3 ^ n)) : ℝ :=
  (f ⟨(12 * q.val + 10) % 3 ^ n, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩) ^ (-q_exp / 2)

/-- Generic `D3` branch-B negative-moment factor `f((2q + 1) mod 3^n)^(-q_exp / 2)`. -/
noncomputable def klNegD3FactorB {n : ℕ} (f : Fin (3 ^ n) → ℝ) (q_exp : ℝ) (q : Fin (3 ^ n)) : ℝ :=
  (f ⟨(2 * q.val + 1) % 3 ^ n, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩) ^ (-q_exp / 2)

/-- Step-0 membership in the `α`-hypercontractive Laplace cone `C_α` (both `D1` and `D3` channels,
all `t ≥ 0`). -/
def InLaplaceConeAlpha (lam α : ℝ) {n : ℕ} (f : Fin (3 ^ n) → ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t →
    haarMean (fun q => klStepD1FactorA lam f t q * klStepD1FactorB lam f t q) ≤
      (haarMean (fun q => (klStepD1FactorA lam f t q) ^ α)) ^ (1 / α) *
      (haarMean (fun q => (klStepD1FactorB lam f t q) ^ α)) ^ (1 / α) ∧
    haarMean (fun q => klStepD3FactorA lam f t q * klStepD3FactorB lam f t q) ≤
      (haarMean (fun q => (klStepD3FactorA lam f t q) ^ α)) ^ (1 / α) *
      (haarMean (fun q => (klStepD3FactorB lam f t q) ^ α)) ^ (1 / α)

/-- Step-0 membership in the `α`-hypercontractive negative-moment cone `M_α` (both `D1` and `D3`
channels, all `q_exp > 0`). -/
def InNegMomentConeAlpha (α : ℝ) {n : ℕ} (f : Fin (3 ^ n) → ℝ) : Prop :=
  ∀ q_exp : ℝ, 0 < q_exp →
    haarMean (fun q => klNegD1FactorA f q_exp q * klNegD1FactorB f q_exp q) ≤
      (haarMean (fun q => (klNegD1FactorA f q_exp q) ^ α)) ^ (1 / α) *
      (haarMean (fun q => (klNegD1FactorB f q_exp q) ^ α)) ^ (1 / α) ∧
    haarMean (fun q => klNegD3FactorA f q_exp q * klNegD3FactorB f q_exp q) ≤
      (haarMean (fun q => (klNegD3FactorA f q_exp q) ^ α)) ^ (1 / α) *
      (haarMean (fun q => (klNegD3FactorB f q_exp q) ^ α)) ^ (1 / α)

private theorem haarMean_rpow_ge_local {n : ℕ} {p : ℝ} (hp : 1 ≤ p) {g : Fin (3 ^ n) → ℝ}
    (hg : ∀ i, 0 ≤ g i) :
    (haarMean g) ^ p ≤ haarMean (fun i => (g i) ^ p) := by
  have hp_pos : 0 < p := by linarith only [hp]
  have hμ_nn : 0 ≤ haarMean g := mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => hg i)
  rcases eq_or_lt_of_le hμ_nn with hμ0 | hμ_pos
  · rw [← hμ0, Real.zero_rpow hp_pos.ne']
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hg i) _)
  · set μ : ℝ := haarMean g
    have hpt : ∀ i : Fin (3 ^ n), g i / μ ≤ (1 / p) * (g i / μ) ^ p + (1 - 1 / p) := by
      intro i
      have hgm := Real.geom_mean_le_arith_mean2_weighted (p₁ := (g i / μ) ^ p) (p₂ := 1)
        (w₁ := 1 / p) (w₂ := 1 - 1 / p)
        (by positivity) (by rw [sub_nonneg]; exact div_le_one_of_le₀ hp hp_pos.le)
        (Real.rpow_nonneg (div_nonneg (hg i) hμ_pos.le) _) zero_le_one (by ring)
      rw [← Real.rpow_mul (div_nonneg (hg i) hμ_pos.le), mul_one_div_cancel hp_pos.ne',
          Real.rpow_one, Real.one_rpow, mul_one, mul_one] at hgm
      exact hgm
    have hsum : haarMean (fun i => g i / μ) ≤
        haarMean (fun i => (1 / p) * (g i / μ) ^ p + (1 - 1 / p)) := by
      unfold haarMean
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hpt i) (by positivity)
    have hlhs : haarMean (fun i => g i / μ) = 1 := by
      unfold haarMean
      have hsum_div : ∑ i : Fin (3 ^ n), g i / μ = (∑ i : Fin (3 ^ n), g i) / μ :=
        (Finset.sum_div _ _ _).symm
      rw [hsum_div, ← mul_div_assoc]
      change μ / μ = 1
      exact div_self hμ_pos.ne'
    have hrhs : haarMean (fun i => (1 / p) * (g i / μ) ^ p + (1 - 1 / p)) =
        (1 / p) * (haarMean (fun i => (g i) ^ p) / μ ^ p) + (1 - 1 / p) := by
      unfold haarMean
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_add]
      have hconst : (1 / (3 : ℝ) ^ n) * ((3 : ℝ) ^ n * (1 - 1 / p)) = 1 - 1 / p := by
        field_simp [(by positivity : (3 : ℝ) ^ n ≠ 0)]
      have hdiv : ∀ i : Fin (3 ^ n), (g i / μ) ^ p = (g i) ^ p * (μ ^ p)⁻¹ := by
        intro i; rw [Real.div_rpow (hg i) hμ_pos.le, div_eq_mul_inv]
      simp_rw [hdiv, ← Finset.sum_mul]
      rw [hconst]; ring
    rw [hlhs, hrhs] at hsum
    have h1 : 1 ≤ haarMean (fun i => (g i) ^ p) / μ ^ p := by
      have hsub : 1 / p ≤ (1 / p) * (haarMean (fun i => (g i) ^ p) / μ ^ p) := by linarith only [hsum]
      exact le_of_mul_le_mul_left (by linarith only [hsub]) (show 0 < 1 / p by positivity)
    exact (one_le_div (Real.rpow_pos_of_pos hμ_pos _)).mp h1

private theorem haarMean_le_rpow_inv {n : ℕ} {α : ℝ} (hα : 1 ≤ α) {g : Fin (3 ^ n) → ℝ}
    (hg : ∀ i, 0 ≤ g i) :
    haarMean g ≤ (haarMean (fun i => (g i) ^ α)) ^ (1 / α) := by
  have hα_pos : 0 < α := by linarith only [hα]
  have hm_nn : 0 ≤ haarMean g := mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => hg i)
  have hj := haarMean_rpow_ge_local hα hg
  have hr := Real.rpow_le_rpow (Real.rpow_nonneg hm_nn _) hj (by positivity : 0 ≤ 1 / α)
  rwa [← Real.rpow_mul hm_nn, mul_one_div_cancel hα_pos.ne', Real.rpow_one] at hr

/-- Monotonicity of `C_α` from `α = 1` to every `α ≥ 1` via power-mean Jensen. -/
theorem inLaplaceConeAlpha_of_one {lam α : ℝ} {n : ℕ} {f : Fin (3 ^ n) → ℝ}
    (h1 : InLaplaceConeAlpha lam 1 f) (hα : 1 ≤ α) :
    InLaplaceConeAlpha lam α f := by
  intro t ht
  obtain ⟨hD1, hD3⟩ := h1 t ht
  simp only [Real.rpow_one, div_one] at hD1 hD3
  have hA1 : ∀ q, 0 ≤ klStepD1FactorA lam f t q := fun _ => (Real.exp_pos _).le
  have hB1 : ∀ q, 0 ≤ klStepD1FactorB lam f t q := fun _ => (Real.exp_pos _).le
  have hA3 : ∀ q, 0 ≤ klStepD3FactorA lam f t q := fun _ => (Real.exp_pos _).le
  have hB3 : ∀ q, 0 ≤ klStepD3FactorB lam f t q := fun _ => (Real.exp_pos _).le
  constructor
  · exact le_trans hD1 (mul_le_mul (haarMean_le_rpow_inv hα hA1) (haarMean_le_rpow_inv hα hB1)
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun q _ => hB1 q))
      (Real.rpow_nonneg (mul_nonneg (by positivity)
        (Finset.sum_nonneg fun q _ => Real.rpow_nonneg (hA1 q) _)) _))
  · exact le_trans hD3 (mul_le_mul (haarMean_le_rpow_inv hα hA3) (haarMean_le_rpow_inv hα hB3)
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun q _ => hB3 q))
      (Real.rpow_nonneg (mul_nonneg (by positivity)
        (Finset.sum_nonneg fun q _ => Real.rpow_nonneg (hA3 q) _)) _))

/-- Monotonicity of `M_α` from `α = 1` to every `α ≥ 1` via power-mean Jensen. -/
theorem inNegMomentConeAlpha_of_one {α : ℝ} {n : ℕ} {f : Fin (3 ^ n) → ℝ}
    (hf : ∀ x, 0 ≤ f x) (h1 : InNegMomentConeAlpha 1 f) (hα : 1 ≤ α) :
    InNegMomentConeAlpha α f := by
  intro q_exp hq
  obtain ⟨hD1, hD3⟩ := h1 q_exp hq
  simp only [Real.rpow_one, div_one] at hD1 hD3
  have hA1 : ∀ q, 0 ≤ klNegD1FactorA f q_exp q := fun _ => Real.rpow_nonneg (hf _) _
  have hB1 : ∀ q, 0 ≤ klNegD1FactorB f q_exp q := fun _ => Real.rpow_nonneg (hf _) _
  have hA3 : ∀ q, 0 ≤ klNegD3FactorA f q_exp q := fun _ => Real.rpow_nonneg (hf _) _
  have hB3 : ∀ q, 0 ≤ klNegD3FactorB f q_exp q := fun _ => Real.rpow_nonneg (hf _) _
  constructor
  · exact le_trans hD1 (mul_le_mul (haarMean_le_rpow_inv hα hA1) (haarMean_le_rpow_inv hα hB1)
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun q _ => hB1 q))
      (Real.rpow_nonneg (mul_nonneg (by positivity)
        (Finset.sum_nonneg fun q _ => Real.rpow_nonneg (hA1 q) _)) _))
  · exact le_trans hD3 (mul_le_mul (haarMean_le_rpow_inv hα hA3) (haarMean_le_rpow_inv hα hB3)
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun q _ => hB3 q))
      (Real.rpow_nonneg (mul_nonneg (by positivity)
        (Finset.sum_nonneg fun q _ => Real.rpow_nonneg (hA3 q) _)) _))

private theorem sum_fin_affine_coprime_local {n : ℕ} (a b : ℕ) (hcop : Nat.Coprime a (3 ^ n))
    (h : Fin (3 ^ n) → ℝ) :
    ∑ q : Fin (3 ^ n), h ⟨(a * q.val + b) % 3 ^ n, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ =
      ∑ j : Fin (3 ^ n), h j := by
  let e : Fin (3 ^ n) → Fin (3 ^ n) := fun q =>
    ⟨(a * q.val + b) % 3 ^ n, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
  have he_bij : Function.Bijective e := by
    rw [← Finite.injective_iff_bijective]
    intro q₁ q₂ hq
    have hv : (a * q₁.val + b) % 3 ^ n = (a * q₂.val + b) % 3 ^ n := congrArg Fin.val hq
    have hme : a * q₁.val ≡ a * q₂.val [MOD 3 ^ n] := Nat.ModEq.add_right_cancel' b hv
    have hqme : q₁.val ≡ q₂.val [MOD 3 ^ n] := Nat.ModEq.cancel_left_of_coprime hcop.symm hme
    rw [Nat.ModEq, Nat.mod_eq_of_lt q₁.isLt, Nat.mod_eq_of_lt q₂.isLt] at hqme
    exact Fin.ext hqme
  exact Fintype.sum_bijective e he_bij _ _ (fun _ => rfl)

private theorem sum_three_mul_affine_mod_eq_local {d r : ℕ} (hr : r < 3) (a b : ℕ)
    (hcop : Nat.Coprime a (3 ^ d)) (h : Fin (3 ^ (d + 1)) → ℝ) :
    ∑ q : Fin (3 ^ (d + 1)),
        h ⟨(3 * (a * q.val + b) + r) % 3 ^ (d + 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ =
      3 * ∑ j ∈ Finset.univ.filter (fun j : Fin (3 ^ (d + 1)) => j.val % 3 = r), h j := by
  have hpow : 3 ^ (d + 1) = 3 * 3 ^ d := pow_succ' 3 d
  have h3d_pos : 0 < 3 ^ d := Nat.pow_pos (by decide)
  -- Step 1: Index depends only on `q % 3^d`.
  have hmod_red : ∀ q : Fin (3 ^ (d + 1)),
      (3 * (a * q.val + b) + r) % 3 ^ (d + 1) =
        3 * ((a * (q.val % 3 ^ d) + b) % 3 ^ d) + r := by
    intro q
    have h1 : (a * q.val + b) % 3 ^ d = (a * (q.val % 3 ^ d) + b) % 3 ^ d := by
      symm; rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
    have hdm := Nat.div_add_mod (a * q.val + b) (3 ^ d)
    have hrew : 3 * (a * q.val + b) + r =
        (3 * ((a * q.val + b) % 3 ^ d) + r) + ((a * q.val + b) / 3 ^ d) * 3 ^ (d + 1) := by
      calc 3 * (a * q.val + b) + r
          = 3 * (3 ^ d * ((a * q.val + b) / 3 ^ d) + (a * q.val + b) % 3 ^ d) + r := by rw [hdm]
        _ = (3 * ((a * q.val + b) % 3 ^ d) + r) + ((a * q.val + b) / 3 ^ d) * (3 * 3 ^ d) := by ring
        _ = (3 * ((a * q.val + b) % 3 ^ d) + r) + ((a * q.val + b) / 3 ^ d) * 3 ^ (d + 1) := by rw [← hpow]
    have hlt : 3 * ((a * q.val + b) % 3 ^ d) + r < 3 ^ (d + 1) := by
      have := Nat.mod_lt (a * q.val + b) h3d_pos; omega
    rw [hrew, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt, h1]
  -- Step 2: Fiberwise collapse over `q ↦ q % 3^d` (exact 3-to-1).
  let proj : Fin (3 ^ (d + 1)) → Fin (3 ^ d) := fun q => ⟨q.val % 3 ^ d, Nat.mod_lt _ h3d_pos⟩
  let g : Fin (3 ^ d) → ℝ := fun q₀ =>
    h ⟨3 * ((a * q₀.val + b) % 3 ^ d) + r, by have := Nat.mod_lt (a * q₀.val + b) h3d_pos; omega⟩
  have hterm : ∀ q : Fin (3 ^ (d + 1)),
      h ⟨(3 * (a * q.val + b) + r) % 3 ^ (d + 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ =
        g (proj q) := fun q => congrArg h (Fin.ext (hmod_red q))
  simp_rw [hterm]
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (Fin (3 ^ (d + 1)))))
    (t := (Finset.univ : Finset (Fin (3 ^ d))))
    (g := proj) (fun _ _ => Finset.mem_univ _) (fun q => g (proj q))
  rw [← hfib]
  have hfiber_sum : ∀ q₀ : Fin (3 ^ d),
      ∑ q ∈ Finset.univ.filter (fun q => proj q = q₀), g (proj q) = 3 * g q₀ := by
    intro q₀
    have hconst : ∀ q ∈ Finset.univ.filter (fun q => proj q = q₀), g (proj q) = g q₀ :=
      fun q hq => congrArg g (Finset.mem_filter.mp hq).2
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    have hcard : (Finset.univ.filter (fun q : Fin (3 ^ (d + 1)) => proj q = q₀)).card = 3 := by
      let f3 : Fin 3 → Fin (3 ^ (d + 1)) := fun s =>
        ⟨q₀.val + s.val * 3 ^ d, by have := q₀.isLt; have := s.isLt; nlinarith⟩
      have hbij : Finset.univ.image f3 =
          Finset.univ.filter (fun q : Fin (3 ^ (d + 1)) => proj q = q₀) := by
        ext q
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
        constructor
        · rintro ⟨s, rfl⟩
          exact Fin.ext (by
            dsimp only [proj, f3]
            rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt q₀.isLt])
        · intro hq
          have hmod : q.val % 3 ^ d = q₀.val := congrArg Fin.val hq
          have hdiv_lt : q.val / 3 ^ d < 3 := by
            have := q.isLt; exact Nat.div_lt_of_lt_mul (by omega)
          refine ⟨⟨q.val / 3 ^ d, hdiv_lt⟩, Fin.ext ?_⟩
          dsimp only [f3]
          have hdm := Nat.div_add_mod q.val (3 ^ d)
          rw [hmod] at hdm; linarith only [hdm]
      have hinj : Function.Injective f3 := by
        intro s₁ s₂ hs
        have hv := congrArg Fin.val hs
        dsimp only [f3] at hv
        exact Fin.ext (Nat.eq_of_mul_eq_mul_right h3d_pos (by omega))
      rw [← hbij, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    rw [hcard]; norm_num
  rw [Finset.sum_congr rfl (fun q₀ _ => hfiber_sum q₀), ← Finset.mul_sum]
  congr 1
  -- Step 3: Bijection between `Fin (3^d)` and `{j ∈ Fin (3^(d+1)) | j % 3 = r}`.
  let bij : Fin (3 ^ d) → Fin (3 ^ (d + 1)) := fun q₀ =>
    ⟨3 * ((a * q₀.val + b) % 3 ^ d) + r, by have := Nat.mod_lt (a * q₀.val + b) h3d_pos; omega⟩
  have himg : Finset.univ.image bij =
      Finset.univ.filter (fun j : Fin (3 ^ (d + 1)) => j.val % 3 = r) := by
    ext j
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨q₀, rfl⟩; dsimp only [bij]; omega
    · intro hj
      have hdiv_lt : j.val / 3 < 3 ^ d := by have := j.isLt; omega
      -- Since `q₀ ↦ (a * q₀ + b) % 3^d` is bijective on `Fin (3^d)`, find its preimage of `j / 3`.
      let aff : Fin (3 ^ d) → Fin (3 ^ d) := fun q₀ =>
        ⟨(a * q₀.val + b) % 3 ^ d, Nat.mod_lt _ h3d_pos⟩
      have haff_bij : Function.Bijective aff := by
        rw [← Finite.injective_iff_bijective]
        intro q₁ q₂ hq
        have hv : (a * q₁.val + b) % 3 ^ d = (a * q₂.val + b) % 3 ^ d := congrArg Fin.val hq
        have hme : a * q₁.val ≡ a * q₂.val [MOD 3 ^ d] := Nat.ModEq.add_right_cancel' b hv
        have hqme : q₁.val ≡ q₂.val [MOD 3 ^ d] := Nat.ModEq.cancel_left_of_coprime hcop.symm hme
        rw [Nat.ModEq, Nat.mod_eq_of_lt q₁.isLt, Nat.mod_eq_of_lt q₂.isLt] at hqme
        exact Fin.ext hqme
      rcases haff_bij.2 ⟨j.val / 3, hdiv_lt⟩ with ⟨q₀, hq₀⟩
      refine ⟨q₀, Fin.ext ?_⟩
      have hval : (a * q₀.val + b) % 3 ^ d = j.val / 3 := congrArg Fin.val hq₀
      dsimp only [bij]; omega
  have hbij_inj : Function.Injective bij := by
    intro q₁ q₂ hq
    have hv := congrArg Fin.val hq
    dsimp only [bij] at hv
    have hmod : (a * q₁.val + b) % 3 ^ d = (a * q₂.val + b) % 3 ^ d := by omega
    have hme : a * q₁.val ≡ a * q₂.val [MOD 3 ^ d] := Nat.ModEq.add_right_cancel' b hmod
    have hqme : q₁.val ≡ q₂.val [MOD 3 ^ d] := Nat.ModEq.cancel_left_of_coprime hcop.symm hme
    rw [Nat.ModEq, Nat.mod_eq_of_lt q₁.isLt, Nat.mod_eq_of_lt q₂.isLt] at hqme
    exact Fin.ext hqme
  rw [← himg, Finset.sum_image (fun x _ y _ hxy => hbij_inj hxy)]

private theorem card_filter_affine_coprime {n : ℕ} (a b : ℕ) (hcop : Nat.Coprime a (3 ^ n))
    (S : Finset (Fin (3 ^ n))) :
    (Finset.univ.filter (fun q : Fin (3 ^ n) =>
      (⟨(a * q.val + b) % 3 ^ n, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ : Fin (3 ^ n)) ∈ S)).card =
    S.card := by
  have hsum := sum_fin_affine_coprime_local a b hcop (fun j => if j ∈ S then (1 : ℝ) else 0)
  have hlhs : ∑ q : Fin (3 ^ n),
      (if (⟨(a * q.val + b) % 3 ^ n, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ : Fin (3 ^ n)) ∈ S
       then (1 : ℝ) else 0) =
      ((Finset.univ.filter (fun q : Fin (3 ^ n) =>
        (⟨(a * q.val + b) % 3 ^ n, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ : Fin (3 ^ n)) ∈ S)).card : ℝ) := by
    rw [Finset.sum_boole]
  have hrhs : ∑ j : Fin (3 ^ n), (if j ∈ S then (1 : ℝ) else 0) = (S.card : ℝ) := by
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hlhs, hrhs] at hsum
  exact_mod_cast hsum

private theorem card_filter_three_mul_affine {d r : ℕ} (hr : r < 3) (a b : ℕ)
    (hcop : Nat.Coprime a (3 ^ d)) (S : Finset (Fin (3 ^ (d + 1)))) :
    (Finset.univ.filter (fun q : Fin (3 ^ (d + 1)) =>
      (⟨(3 * (a * q.val + b) + r) % 3 ^ (d + 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ :
        Fin (3 ^ (d + 1))) ∈ S)).card =
    3 * (S.filter (fun j => j.val % 3 = r)).card := by
  have hsum := sum_three_mul_affine_mod_eq_local hr a b hcop (fun j => if j ∈ S then (1 : ℝ) else 0)
  have hlhs : ∑ q : Fin (3 ^ (d + 1)),
      (if (⟨(3 * (a * q.val + b) + r) % 3 ^ (d + 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ :
        Fin (3 ^ (d + 1))) ∈ S then (1 : ℝ) else 0) =
      ((Finset.univ.filter (fun q : Fin (3 ^ (d + 1)) =>
        (⟨(3 * (a * q.val + b) + r) % 3 ^ (d + 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ :
          Fin (3 ^ (d + 1))) ∈ S)).card : ℝ) := by
    rw [Finset.sum_boole]
  have hrhs : ∑ j ∈ Finset.univ.filter (fun j : Fin (3 ^ (d + 1)) => j.val % 3 = r),
      (if j ∈ S then (1 : ℝ) else 0) = ((S.filter (fun j => j.val % 3 = r)).card : ℝ) := by
    rw [Finset.sum_ite_mem]
    have hinter : Finset.univ.filter (fun j : Fin (3 ^ (d + 1)) => j.val % 3 = r) ∩ S =
        S.filter (fun j => j.val % 3 = r) := by
      ext j; simp [and_comm]
    rw [hinter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hlhs, hrhs] at hsum
  exact_mod_cast hsum

/-- **Unified Two-Indicator Negative-Association Lemma**:
whenever two events `P, Q` on `Fin (3^n)` satisfy `|P ∩ Q| * 3^n ≤ |P| * |Q|` and `u * v ≥ 0`,
`E[a₀(1 + u 1_P) * b₀(1 + v 1_Q)] ≤ E[a₀(1 + u 1_P)] * E[b₀(1 + v 1_Q)]`! -/
theorem haarMean_two_indicator_mul_le {n : ℕ} {P Q : Fin (3 ^ n) → Prop}
    [DecidablePred P] [DecidablePred Q]
    {a₀ b₀ u v : ℝ} (ha₀ : 0 ≤ a₀) (hb₀ : 0 ≤ b₀) (huv : 0 ≤ u * v)
    (hneg : (Finset.univ.filter (fun q : Fin (3 ^ n) => P q ∧ Q q)).card * 3 ^ n ≤
            (Finset.univ.filter P).card * (Finset.univ.filter Q).card) :
    haarMean (fun q => (a₀ * (1 + if P q then u else 0)) * (b₀ * (1 + if Q q then v else 0))) ≤
      haarMean (fun q => a₀ * (1 + if P q then u else 0)) *
      haarMean (fun q => b₀ * (1 + if Q q then v else 0)) := by
  set N : ℝ := (3 : ℝ) ^ n
  have hN_pos : 0 < N := by positivity
  set cP : ℝ := ((Finset.univ.filter P).card : ℝ)
  set cQ : ℝ := ((Finset.univ.filter Q).card : ℝ)
  set cPQ : ℝ := ((Finset.univ.filter (fun q : Fin (3 ^ n) => P q ∧ Q q)).card : ℝ)
  have hmean_ind : ∀ (R : Fin (3 ^ n) → Prop) [DecidablePred R] (w : ℝ),
      haarMean (fun q => if R q then w else 0) = (((Finset.univ.filter R).card : ℝ) / N) * w := by
    intro R _ w
    unfold haarMean
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]
    change (1 / N) * (((Finset.univ.filter R).card : ℝ) * w) = _
    ring
  have hmean_one : haarMean (fun _ : Fin (3 ^ n) => (1 : ℝ)) = 1 := by
    unfold haarMean
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      Nat.cast_pow, Nat.cast_ofNat]
    field_simp [(by positivity : (3 : ℝ) ^ n ≠ 0)]
  have hEA : haarMean (fun q => a₀ * (1 + if P q then u else 0)) = a₀ * (1 + (cP / N) * u) := by
    have h1 : haarMean (fun q => a₀ * (1 + if P q then u else 0)) =
        a₀ * (haarMean (fun _ : Fin (3 ^ n) => (1 : ℝ)) + haarMean (fun q => if P q then u else 0)) := by
      unfold haarMean
      rw [← Finset.mul_sum, Finset.sum_add_distrib, mul_add]
      ring
    rw [h1, hmean_one, hmean_ind P u]
  have hEB : haarMean (fun q => b₀ * (1 + if Q q then v else 0)) = b₀ * (1 + (cQ / N) * v) := by
    have h1 : haarMean (fun q => b₀ * (1 + if Q q then v else 0)) =
        b₀ * (haarMean (fun _ : Fin (3 ^ n) => (1 : ℝ)) + haarMean (fun q => if Q q then v else 0)) := by
      unfold haarMean
      rw [← Finset.mul_sum, Finset.sum_add_distrib, mul_add]
      ring
    rw [h1, hmean_one, hmean_ind Q v]
  have hEAB : haarMean (fun q => (a₀ * (1 + if P q then u else 0)) * (b₀ * (1 + if Q q then v else 0))) =
      a₀ * b₀ * (1 + (cP / N) * u + (cQ / N) * v + (cPQ / N) * (u * v)) := by
    have hpt : ∀ q : Fin (3 ^ n),
        (a₀ * (1 + if P q then u else 0)) * (b₀ * (1 + if Q q then v else 0)) =
        a₀ * b₀ * ((1 + (if P q then u else 0)) + ((if Q q then v else 0) +
          (if P q ∧ Q q then u * v else 0))) := by
      intro q
      by_cases hp : P q <;> by_cases hq : Q q <;> simp [hp, hq] <;> ring
    simp_rw [hpt]
    have h1 : haarMean (fun q : Fin (3 ^ n) =>
        a₀ * b₀ * ((1 + (if P q then u else 0)) + ((if Q q then v else 0) +
          (if P q ∧ Q q then u * v else 0)))) =
        a₀ * b₀ * ((haarMean (fun _ : Fin (3 ^ n) => (1 : ℝ)) + haarMean (fun q => if P q then u else 0)) +
          (haarMean (fun q => if Q q then v else 0) + haarMean (fun q => if P q ∧ Q q then u * v else 0))) := by
      unfold haarMean
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
      ring
    rw [h1, hmean_one, hmean_ind P u, hmean_ind Q v, hmean_ind (fun q => P q ∧ Q q) (u * v)]
    ring
  rw [hEA, hEB, hEAB]
  have hneg_real : cPQ * N ≤ cP * cQ := by
    have hcast : (((Finset.univ.filter (fun q : Fin (3 ^ n) => P q ∧ Q q)).card * 3 ^ n : ℕ) : ℝ) ≤
        (((Finset.univ.filter P).card * (Finset.univ.filter Q).card : ℕ) : ℝ) := by exact_mod_cast hneg
    push_cast at hcast
    exact hcast
  have hdiff :
      a₀ * (1 + cP / N * u) * (b₀ * (1 + cQ / N * v)) -
      a₀ * b₀ * (1 + cP / N * u + cQ / N * v + cPQ / N * (u * v)) =
      a₀ * b₀ * (u * v) * ((cP * cQ - cPQ * N) / N ^ 2) := by
    field_simp [hN_pos.ne']
    ring
  have hnn : 0 ≤ a₀ * b₀ * (u * v) * ((cP * cQ - cPQ * N) / N ^ 2) :=
    mul_nonneg (mul_nonneg (mul_nonneg ha₀ hb₀) huv)
      (div_nonneg (by linarith only [hneg_real]) (sq_nonneg N))
  linarith only [hdiff, hnn]

/-- **Step-0 Cone Membership (`C_1 ∩ M_1`, hence `C_α ∩ M_α` for ALL `α ≥ 1`)**:
for EVERY balanced diluted preimage tree `(T, D)` with `T.card * 3^n₀ ≤ r^2`, EVERY `lam > 0`,
and EVERY `ε ∈ (0, 1)`, `dilutedSpike T D ε` is strictly positive and lies simultaneously in
BOTH `InLaplaceConeAlpha lam 1` AND `InNegMomentConeAlpha 1` (hence in `C_α ∩ M_α` for ALL `α ≥ 1`)! -/
theorem dilutedSpike_mem_C1_and_M1 {m n₀ r : ℕ} (hn₀ : 1 ≤ n₀)
    {T D : Finset (Fin (3 ^ n₀))} (hD : IsDilutedTree m n₀ T D)
    (hr_sq : T.card * 3 ^ n₀ ≤ r ^ 2) (hDcard : D.card = 2 * r)
    (hD1 : r ≤ (D.filter (fun x => x.val % 3 = 1)).card)
    (hD2 : r ≤ (D.filter (fun x => x.val % 3 = 2)).card)
    {lam ε : ℝ} (hlam : 0 < lam) (hε0 : 0 < ε) (hε1 : ε < 1) :
    (∀ x, 0 < dilutedSpike T D ε x) ∧
    InLaplaceConeAlpha lam 1 (dilutedSpike T D ε) ∧
    InNegMomentConeAlpha 1 (dilutedSpike T D ε) := by
  let S : Finset (Fin (3 ^ n₀)) := T ∪ D
  -- Extract `n₀ = d + 1` cleanly via `cases n₀` (impossible `0` since `1 ≤ n₀`):
  cases n₀ with
  | zero => omega
  | succ d =>
    have hpos_f : ∀ x : Fin (3 ^ (d + 1)), 0 < dilutedSpike T D ε x := by
      intro x; unfold dilutedSpike; split_ifs <;> linarith only [hε0]
    -- Establish `cPQ * 3^(d+1) ≤ cP * cQ` for BOTH `D1` and `D3` channels!
    let P1 : Fin (3 ^ (d + 1)) → Prop := fun q =>
      (⟨(12 * q.val + 2) % 3 ^ (d + 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ : Fin (3 ^ (d + 1))) ∈ S
    let Q1 : Fin (3 ^ (d + 1)) → Prop := fun q =>
      (⟨(4 * q.val) % 3 ^ (d + 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ : Fin (3 ^ (d + 1))) ∈ S
    let P3 : Fin (3 ^ (d + 1)) → Prop := fun q =>
      (⟨(12 * q.val + 10) % 3 ^ (d + 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ : Fin (3 ^ (d + 1))) ∈ S
    let Q3 : Fin (3 ^ (d + 1)) → Prop := fun q =>
      (⟨(2 * q.val + 1) % 3 ^ (d + 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ : Fin (3 ^ (d + 1))) ∈ S
    have hcop4d : Nat.Coprime 4 (3 ^ d) := Nat.Coprime.pow_right d (by decide)
    have hcop4n : Nat.Coprime 4 (3 ^ (d + 1)) := Nat.Coprime.pow_right (d + 1) (by decide)
    have hcop2n : Nat.Coprime 2 (3 ^ (d + 1)) := Nat.Coprime.pow_right (d + 1) (by decide)
    have hneg_D1 : (Finset.univ.filter (fun q : Fin (3 ^ (d + 1)) => P1 q ∧ Q1 q)).card * 3 ^ (d + 1) ≤
        (Finset.univ.filter P1).card * (Finset.univ.filter Q1).card := by
      have hcP1 : 3 * r ≤ (Finset.univ.filter P1).card := by
        have heq := card_filter_three_mul_affine (d := d) (r := 2) (by decide) 4 0 hcop4d S
        have hfilt_eq : Finset.univ.filter P1 = Finset.univ.filter (fun q : Fin (3 ^ (d + 1)) =>
            (⟨(3 * (4 * q.val + 0) + 2) % 3 ^ (d + 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ :
              Fin (3 ^ (d + 1))) ∈ S) := by
          ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, P1]
          have hfin : (⟨(12 * q.val + 2) % 3 ^ (d + 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ : Fin (3 ^ (d + 1))) =
              ⟨(3 * (4 * q.val + 0) + 2) % 3 ^ (d + 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ :=
            Fin.ext (by dsimp only; congr 1; ring)
          rw [hfin]
        rw [hfilt_eq, heq]
        have hsub : D.filter (fun x => x.val % 3 = 2) ⊆ S.filter (fun x => x.val % 3 = 2) :=
          Finset.filter_subset_filter _ Finset.subset_union_right
        have hle := Finset.card_le_card hsub
        omega
      have hcQ1 : 2 * r ≤ (Finset.univ.filter Q1).card := by
        have heq := card_filter_affine_coprime (n := d + 1) 4 0 hcop4n S
        have hfilt_eq : Finset.univ.filter Q1 = Finset.univ.filter (fun q : Fin (3 ^ (d + 1)) =>
            (⟨(4 * q.val + 0) % 3 ^ (d + 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ :
              Fin (3 ^ (d + 1))) ∈ S) := by
          ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Q1, add_zero]
        rw [hfilt_eq, heq]
        have hle : D.card ≤ S.card := Finset.card_le_card (Finset.subset_union_right (s₁ := T) (s₂ := D))
        omega
      have hcPQ1 : (Finset.univ.filter (fun q : Fin (3 ^ (d + 1)) => P1 q ∧ Q1 q)).card ≤ T.card := by
        have hsub : Finset.univ.filter (fun q : Fin (3 ^ (d + 1)) => P1 q ∧ Q1 q) ⊆
            Finset.univ.filter (fun q : Fin (3 ^ (d + 1)) =>
              (⟨(4 * q.val + 0) % 3 ^ (d + 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ :
                Fin (3 ^ (d + 1))) ∈ T) := by
          intro q hq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, P1, Q1, add_zero] at hq ⊢
          set a : Fin (3 ^ (d + 1)) := ⟨(12 * q.val + 2) % 3 ^ (d + 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
          set b : Fin (3 ^ (d + 1)) := ⟨(4 * q.val) % 3 ^ (d + 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
          have h3b : (3 * b.val + 2) % 3 ^ (d + 1) = a.val := by
            dsimp only [a, b]
            rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
            congr 1; ring
          exact (hD.no_d1_edge a hq.1 b hq.2 h3b).2
        have hle := Finset.card_le_card hsub
        rwa [card_filter_affine_coprime (n := d + 1) 4 0 hcop4n T] at hle
      calc (Finset.univ.filter (fun q : Fin (3 ^ (d + 1)) => P1 q ∧ Q1 q)).card * 3 ^ (d + 1)
          ≤ T.card * 3 ^ (d + 1) := Nat.mul_le_mul_right _ hcPQ1
        _ ≤ r ^ 2 := hr_sq
        _ ≤ (3 * r) * (2 * r) := by nlinarith
        _ ≤ (Finset.univ.filter P1).card * (Finset.univ.filter Q1).card :=
            Nat.mul_le_mul hcP1 hcQ1
    have hneg_D3 : (Finset.univ.filter (fun q : Fin (3 ^ (d + 1)) => P3 q ∧ Q3 q)).card * 3 ^ (d + 1) ≤
        (Finset.univ.filter P3).card * (Finset.univ.filter Q3).card := by
      have hcP3 : 3 * r ≤ (Finset.univ.filter P3).card := by
        have heq := card_filter_three_mul_affine (d := d) (r := 1) (by decide) 4 3 hcop4d S
        have hfilt_eq : Finset.univ.filter P3 = Finset.univ.filter (fun q : Fin (3 ^ (d + 1)) =>
            (⟨(3 * (4 * q.val + 3) + 1) % 3 ^ (d + 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ :
              Fin (3 ^ (d + 1))) ∈ S) := by
          ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, P3]
          have hfin : (⟨(12 * q.val + 10) % 3 ^ (d + 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ : Fin (3 ^ (d + 1))) =
              ⟨(3 * (4 * q.val + 3) + 1) % 3 ^ (d + 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ :=
            Fin.ext (by dsimp only; congr 1; ring)
          rw [hfin]
        rw [hfilt_eq, heq]
        have hsub : D.filter (fun x => x.val % 3 = 1) ⊆ S.filter (fun x => x.val % 3 = 1) :=
          Finset.filter_subset_filter _ Finset.subset_union_right
        have hle := Finset.card_le_card hsub
        omega
      have hcQ3 : 2 * r ≤ (Finset.univ.filter Q3).card := by
        have heq := card_filter_affine_coprime (n := d + 1) 2 1 hcop2n S
        have hfilt_eq : Finset.univ.filter Q3 = Finset.univ.filter (fun q : Fin (3 ^ (d + 1)) =>
            (⟨(2 * q.val + 1) % 3 ^ (d + 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ :
              Fin (3 ^ (d + 1))) ∈ S) := rfl
        rw [hfilt_eq, heq]
        have hle : D.card ≤ S.card := Finset.card_le_card (Finset.subset_union_right (s₁ := T) (s₂ := D))
        omega
      have hcPQ3 : (Finset.univ.filter (fun q : Fin (3 ^ (d + 1)) => P3 q ∧ Q3 q)).card ≤ T.card := by
        have hsub : Finset.univ.filter (fun q : Fin (3 ^ (d + 1)) => P3 q ∧ Q3 q) ⊆
            Finset.univ.filter (fun q : Fin (3 ^ (d + 1)) =>
              (⟨(2 * q.val + 1) % 3 ^ (d + 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ :
                Fin (3 ^ (d + 1))) ∈ T) := by
          intro q hq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, P3, Q3] at hq ⊢
          set a : Fin (3 ^ (d + 1)) := ⟨(12 * q.val + 10) % 3 ^ (d + 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
          set b : Fin (3 ^ (d + 1)) := ⟨(2 * q.val + 1) % 3 ^ (d + 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
          have h6b : (6 * b.val + 4) % 3 ^ (d + 1) = a.val := by
            dsimp only [a, b]
            rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
            congr 1; ring
          exact (hD.no_d3_edge a hq.1 b hq.2 h6b).2
        have hle := Finset.card_le_card hsub
        rwa [card_filter_affine_coprime (n := d + 1) 2 1 hcop2n T] at hle
      calc (Finset.univ.filter (fun q : Fin (3 ^ (d + 1)) => P3 q ∧ Q3 q)).card * 3 ^ (d + 1)
          ≤ T.card * 3 ^ (d + 1) := Nat.mul_le_mul_right _ hcPQ3
        _ ≤ r ^ 2 := hr_sq
        _ ≤ (3 * r) * (2 * r) := by nlinarith
        _ ≤ (Finset.univ.filter P3).card * (Finset.univ.filter Q3).card :=
            Nat.mul_le_mul hcP3 hcQ3
    refine ⟨hpos_f, ?_, ?_⟩
    · -- Prove `InLaplaceConeAlpha lam 1 (dilutedSpike T D ε)`:
      intro t ht
      simp only [Real.rpow_one, div_one]
      have hg := klHaarFactor_pos hlam
      set u4 : ℝ := lam ^ (-2 : ℝ) / klHaarFactor lam
      set u1 : ℝ := lam ^ (klAlpha - 2) / klHaarFactor lam
      set u3 : ℝ := lam ^ (klAlpha - 1) / klHaarFactor lam
      have hu4_nn : 0 ≤ u4 := div_nonneg (Real.rpow_pos_of_pos hlam _).le hg.le
      have hu1_nn : 0 ≤ u1 := div_nonneg (Real.rpow_pos_of_pos hlam _).le hg.le
      have hu3_nn : 0 ≤ u3 := div_nonneg (Real.rpow_pos_of_pos hlam _).le hg.le
      have hexp_shift : ∀ (w : ℝ) (x : Fin (3 ^ (d + 1))),
          Real.exp (-t * w * dilutedSpike T D ε x) =
            Real.exp (-t * w) * (1 + if x ∈ S then Real.exp (t * w * (1 - ε)) - 1 else 0) := by
        intro w x
        unfold dilutedSpike
        by_cases hx : x ∈ S
        · have hx' : x ∈ T ∪ D := hx
          simp only [hx, hx', ↓reduceIte]
          rw [show (1 : ℝ) + (Real.exp (t * w * (1 - ε)) - 1) = Real.exp (t * w * (1 - ε)) by ring,
              ← Real.exp_add]
          congr 1; ring
        · have hx' : x ∉ T ∪ D := hx
          simp only [hx, hx', ↓reduceIte, add_zero, mul_one]
      constructor
      · have hA : ∀ q, klStepD1FactorA lam (dilutedSpike T D ε) t q =
            Real.exp (-t * u4) * (1 + if P1 q then Real.exp (t * u4 * (1 - ε)) - 1 else 0) :=
          fun q => hexp_shift u4 _
        have hB : ∀ q, klStepD1FactorB lam (dilutedSpike T D ε) t q =
            Real.exp (-t * u1) * (1 + if Q1 q then Real.exp (t * u1 * (1 - ε)) - 1 else 0) :=
          fun q => hexp_shift u1 _
        have h1 : 0 ≤ Real.exp (t * u4 * (1 - ε)) - 1 := by
          have : 1 ≤ Real.exp (t * u4 * (1 - ε)) :=
            Real.one_le_exp (mul_nonneg (mul_nonneg ht hu4_nn) (by linarith only [hε1]))
          linarith only [this]
        have h2 : 0 ≤ Real.exp (t * u1 * (1 - ε)) - 1 := by
          have : 1 ≤ Real.exp (t * u1 * (1 - ε)) :=
            Real.one_le_exp (mul_nonneg (mul_nonneg ht hu1_nn) (by linarith only [hε1]))
          linarith only [this]
        have hm := haarMean_two_indicator_mul_le (P := P1) (Q := Q1)
          (Real.exp_pos (-t * u4)).le (Real.exp_pos (-t * u1)).le (mul_nonneg h1 h2) hneg_D1
        simpa only [← hA, ← hB] using hm
      · have hA : ∀ q, klStepD3FactorA lam (dilutedSpike T D ε) t q =
            Real.exp (-t * u4) * (1 + if P3 q then Real.exp (t * u4 * (1 - ε)) - 1 else 0) :=
          fun q => hexp_shift u4 _
        have hB : ∀ q, klStepD3FactorB lam (dilutedSpike T D ε) t q =
            Real.exp (-t * u3) * (1 + if Q3 q then Real.exp (t * u3 * (1 - ε)) - 1 else 0) :=
          fun q => hexp_shift u3 _
        have h1 : 0 ≤ Real.exp (t * u4 * (1 - ε)) - 1 := by
          have : 1 ≤ Real.exp (t * u4 * (1 - ε)) :=
            Real.one_le_exp (mul_nonneg (mul_nonneg ht hu4_nn) (by linarith only [hε1]))
          linarith only [this]
        have h2 : 0 ≤ Real.exp (t * u3 * (1 - ε)) - 1 := by
          have : 1 ≤ Real.exp (t * u3 * (1 - ε)) :=
            Real.one_le_exp (mul_nonneg (mul_nonneg ht hu3_nn) (by linarith only [hε1]))
          linarith only [this]
        have hm := haarMean_two_indicator_mul_le (P := P3) (Q := Q3)
          (Real.exp_pos (-t * u4)).le (Real.exp_pos (-t * u3)).le (mul_nonneg h1 h2) hneg_D3
        simpa only [← hA, ← hB] using hm
    · -- Prove `InNegMomentConeAlpha 1 (dilutedSpike T D ε)`:
      intro q_exp _
      simp only [Real.rpow_one, div_one]
      have hpow_shift : ∀ x : Fin (3 ^ (d + 1)),
          (dilutedSpike T D ε x) ^ (-q_exp / 2) =
            1 * (1 + if x ∈ S then ε ^ (-q_exp / 2) - 1 else 0) := by
        intro x
        unfold dilutedSpike
        by_cases hx : x ∈ S
        · have hx' : x ∈ T ∪ D := hx
          simp only [hx, hx', ↓reduceIte]; ring
        · have hx' : x ∉ T ∪ D := hx
          simp only [hx, hx', ↓reduceIte, Real.one_rpow, add_zero, mul_one]
      have hsq : 0 ≤ (ε ^ (-q_exp / 2) - 1) * (ε ^ (-q_exp / 2) - 1) := mul_self_nonneg _
      constructor
      · have hA : ∀ q, klNegD1FactorA (dilutedSpike T D ε) q_exp q =
            1 * (1 + if P1 q then ε ^ (-q_exp / 2) - 1 else 0) := fun q => hpow_shift _
        have hB : ∀ q, klNegD1FactorB (dilutedSpike T D ε) q_exp q =
            1 * (1 + if Q1 q then ε ^ (-q_exp / 2) - 1 else 0) := fun q => hpow_shift _
        have hm := haarMean_two_indicator_mul_le (P := P1) (Q := Q1)
          zero_le_one zero_le_one hsq hneg_D1
        simpa only [← hA, ← hB] using hm
      · have hA : ∀ q, klNegD3FactorA (dilutedSpike T D ε) q_exp q =
            1 * (1 + if P3 q then ε ^ (-q_exp / 2) - 1 else 0) := fun q => hpow_shift _
        have hB : ∀ q, klNegD3FactorB (dilutedSpike T D ε) q_exp q =
            1 * (1 + if Q3 q then ε ^ (-q_exp / 2) - 1 else 0) := fun q => hpow_shift _
        have hm := haarMean_two_indicator_mul_le (P := P3) (Q := Q3)
          zero_le_one zero_le_one hsq hneg_D3
        simpa only [← hA, ← hB] using hm

/-- **Simultaneous Quantitative Exponential Blowup of BOTH `H_α^{(D1)}` and `M_α^{(D1)}` at Step `m = k + 2`**:
for EVERY `k : ℕ`, EVERY `n₀ ≥ 2`, EVERY `IsDilutedTree (k + 2) n₀ T D` with
`T = klAncSet (k + 2) n₀ (targetCollisionPair (k + 2) n₀ _)`, EVERY `lam > 0`, and EVERY `α ∈ (0, 2)`,
there exist `ε ∈ (0, 1)` and `t > 0` such that `g := klNormStepIter lam (k + 2) (dilutedSpike T D ε)`
SIMULTANEOUSLY blows up:
1. `H_α^{(D1)}(g, t) ≥ (1 / (2 * (6 * 10^(k+2) + 3)^(2/α))) * (3^(n₀ + k + 2))^(2/α - 1)`, AND
2. `M_α^{(D1)}(g, 1) ≥ ((m_λ / M_λ)^(k+2) / (6 * 10^(k+2) + 3)^(2/α)) * (3^(n₀ + k + 2))^(2/α - 1)`! -/
theorem klNormStepIter_dilutedSpike_simultaneous_blowup (k : ℕ) {n₀ : ℕ} (hn₀ : 2 ≤ n₀)
    {D : Finset (Fin (3 ^ n₀))}
    (hD : IsDilutedTree (k + 2) n₀
      (klAncSet (k + 2) n₀ (targetCollisionPair (k + 2) n₀ (by omega))) D)
    {lam α : ℝ} (hlam : 0 < lam) (hα0 : 0 < α) (_hα2 : α < 2) :
    let T := klAncSet (k + 2) n₀ (targetCollisionPair (k + 2) n₀ (by omega))
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
      let g := klNormStepIter lam (k + 2) (dilutedSpike T D ε)
      (∃ t : ℝ, 0 < t ∧
        (1 / (2 * (6 * (10 : ℝ) ^ (k + 2) + 3) ^ (2 / α))) *
          ((3 : ℝ) ^ (n₀ + (k + 2))) ^ (2 / α - 1) *
          ((haarMean (fun q => (klStepD1FactorA lam g t q) ^ α)) ^ (1 / α) *
           (haarMean (fun q => (klStepD1FactorB lam g t q) ^ α)) ^ (1 / α)) ≤
        haarMean (fun q => klStepD1FactorA lam g t q * klStepD1FactorB lam g t q)) ∧
      (((klStepMinWeight lam / klStepMaxWeight lam) ^ (k + 2) /
          (6 * (10 : ℝ) ^ (k + 2) + 3) ^ (2 / α)) *
          ((3 : ℝ) ^ (n₀ + (k + 2))) ^ (2 / α - 1) *
          ((haarMean (fun q => (klNegD1FactorA g 1 q) ^ α)) ^ (1 / α) *
           (haarMean (fun q => (klNegD1FactorB g 1 q) ^ α)) ^ (1 / α)) ≤
        haarMean (fun q => klNegD1FactorA g 1 q * klNegD1FactorB g 1 q)) := by
  intro T
  set m : ℕ := k + 2
  set d : ℕ := n₀ + m - 1
  have hd_eq : d + 1 = n₀ + m := by dsimp only [d, m]; omega
  set N : ℝ := (3 : ℝ) ^ (n₀ + m)
  have hN_pos : 0 < N := by positivity
  have hN_ge1 : 1 ≤ N := one_le_pow₀ (by norm_num)
  set u4 : ℝ := lam ^ (-2 : ℝ) / klHaarFactor lam
  set u1 : ℝ := lam ^ (klAlpha - 2) / klHaarFactor lam
  have hg_pos := klHaarFactor_pos hlam
  have hu4_pos : 0 < u4 := div_pos (Real.rpow_pos_of_pos hlam _) hg_pos
  have hu1_pos : 0 < u1 := div_pos (Real.rpow_pos_of_pos hlam _) hg_pos
  set w_min : ℝ := min u4 u1
  set w_max : ℝ := max u4 u1
  have hwmin_pos : 0 < w_min := lt_min hu4_pos hu1_pos
  have hwmax_pos : 0 < w_max := lt_of_lt_of_le hu4_pos (le_max_left _ _)
  set m_w : ℝ := (klStepMinWeight lam) ^ m
  set M_w : ℝ := (klStepMaxWeight lam) ^ m
  have hmw_pos : 0 < m_w := pow_pos (klStepMinWeight_pos hlam) m
  have hMw_pos : 0 < M_w := pow_pos (klStepMaxWeight_pos hlam) m
  -- Choose `t > 0` first (independent of `ε`) to kill the Laplace tail outside `Bad = klDescSet m n₀ T`:
  set t : ℝ := (Real.log N + 1) / (α * w_min * m_w)
  have hlogN_nn : 0 ≤ Real.log N := Real.log_nonneg hN_ge1
  have ht_pos : 0 < t := div_pos (by linarith only [hlogN_nn]) (by positivity)
  have hexp_tail_le : Real.exp (-α * t * w_min * m_w) ≤ 1 / N := by
    have hmul : -α * t * w_min * m_w = -(Real.log N + 1) := by
      dsimp only [t]; field_simp [hα0.ne', hwmin_pos.ne', hmw_pos.ne']
    rw [hmul]
    calc Real.exp (-(Real.log N + 1)) ≤ Real.exp (-Real.log N) := Real.exp_le_exp.mpr (by linarith)
      _ = (Real.exp (Real.log N))⁻¹ := Real.exp_neg _
      _ = 1 / N := by rw [Real.exp_log hN_pos, one_div]
  -- Choose `ε ∈ (0, 1)` small enough for BOTH Laplace (`0, 2` near `1/√2`) AND NegMoment (`q = 1` tail):
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set ε₁ : ℝ := Real.log 2 / (2 * (t * w_max * M_w + 1))
  set ε₂ : ℝ := N ^ (-(2 / α))
  set ε : ℝ := min (1 / 2) (min ε₁ ε₂)
  have hε₁_pos : 0 < ε₁ := div_pos hlog2_pos (by positivity)
  have hε₂_pos : 0 < ε₂ := Real.rpow_pos_of_pos hN_pos _
  have hε0 : 0 < ε := lt_min (by norm_num) (lt_min hε₁_pos hε₂_pos)
  have hε1 : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hε_le_ε1 : ε ≤ ε₁ := le_trans (min_le_right _ _) (min_le_left _ _)
  have hε_le_ε2 : ε ≤ ε₂ := le_trans (min_le_right _ _) (min_le_right _ _)
  refine ⟨ε, hε0, hε1, ?_⟩
  set f : Fin (3 ^ n₀) → ℝ := dilutedSpike T D ε
  set g : Fin (3 ^ (n₀ + m)) → ℝ := klNormStepIter lam m f
  have hf_nn : ∀ x, 0 ≤ f x := fun x => by dsimp only [f, dilutedSpike]; split_ifs <;> linarith only [hε0]
  have hf_ge_eps : ∀ x, ε ≤ f x := fun x => by dsimp only [f, dilutedSpike]; split_ifs <;> linarith only [hε1]
  -- Exact 4 pointwise bounds on `g`:
  set i0 : Fin (3 ^ (n₀ + m)) := ⟨0, Nat.pow_pos (by decide)⟩
  set i2 : Fin (3 ^ (n₀ + m)) := ⟨2, by
    have h3 : 3 ≤ 3 ^ (n₀ + m) := by
      calc 3 = 3 ^ 1 := by decide
        _ ≤ 3 ^ (n₀ + m) := Nat.pow_le_pow_right (by decide) (by omega)
    omega⟩
  have hg_i0_le : g i0 ≤ M_w * ε := by
    refine klNormStepIter_le_of_anc_le hlam m hf_nn i0 fun a ha => ?_
    have hi0_mem : i0 ∈ targetCollisionPair m n₀ (by omega) := by
      unfold targetCollisionPair
      exact Finset.mem_insert_self _ _
    have haT : a ∈ T := klAncSet_mono (Finset.singleton_subset_iff.mpr hi0_mem) ha
    dsimp only [f, dilutedSpike]
    simp only [Finset.mem_union_left D haT, ↓reduceIte, le_refl]
  have hg_i2_le : g i2 ≤ M_w * ε := by
    refine klNormStepIter_le_of_anc_le hlam m hf_nn i2 fun a ha => ?_
    have hi2_mem : i2 ∈ targetCollisionPair m n₀ (by omega) := by
      unfold targetCollisionPair
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have haT : a ∈ T := klAncSet_mono (Finset.singleton_subset_iff.mpr hi2_mem) ha
    dsimp only [f, dilutedSpike]
    simp only [Finset.mem_union_left D haT, ↓reduceIte, le_refl]
  have hg_ge_low : ∀ i : Fin (3 ^ (n₀ + m)), m_w * ε ≤ g i := fun i => by
    rcases klAncSet_nonempty m n₀ i with ⟨a, ha⟩
    exact klNormStepIter_ge_of_exists_anc_ge hlam m hf_nn i ⟨a, ha, hf_ge_eps a⟩
  set Bad : Finset (Fin (3 ^ (n₀ + m))) := klDescSet m n₀ T
  have hg_outside_Bad : ∀ i : Fin (3 ^ (n₀ + m)), i ∉ Bad → m_w ≤ g i := fun i hi => by
    rcases dilutedTree_non_propagation k hn₀ hD i hi with ⟨a, ha, haNot⟩
    have haNot' : a ∉ T ∪ D := haNot
    have hfa : f a = 1 := by dsimp only [f, dilutedSpike]; simp only [haNot', ↓reduceIte]
    have hge := klNormStepIter_ge_of_exists_anc_ge hlam m hf_nn i ⟨a, ha, by rw [hfa]⟩
    simpa only [mul_one] using hge
  have hBad_card : (Bad.card : ℝ) ≤ 2 * (10 : ℝ) ^ m := by
    have hT_card : T.card ≤ 2 ^ (m + 1) := by
      calc T.card ≤ 2 ^ m * (targetCollisionPair m n₀ (by omega)).card := card_klAncSet_le m n₀ _
        _ ≤ 2 ^ m * 2 := Nat.mul_le_mul_left _ (card_targetCollisionPair_le_two m n₀ _)
        _ = 2 ^ (m + 1) := (pow_succ 2 m).symm
    have hnat : Bad.card ≤ 2 * 10 ^ m := by
      calc Bad.card ≤ 5 ^ m * T.card := card_klDescSet_le m n₀ T
        _ ≤ 5 ^ m * 2 ^ (m + 1) := Nat.mul_le_mul_left _ hT_card
        _ = 2 * (5 * 2) ^ m := by rw [pow_succ, mul_pow]; ring
        _ = 2 * 10 ^ m := by norm_num
    exact_mod_cast hnat
  set C_m : ℝ := 6 * (10 : ℝ) ^ m + 3
  have hCm_pos : 0 < C_m := by positivity
  -- Helper: general upper bound `∑ q, H((12q+2)%3^(n₀+m)) ≤ 3 * ∑ j, H j` for `H ≥ 0`:
  have hsum_12q2_le : ∀ H : Fin (3 ^ (n₀ + m)) → ℝ, (∀ j, 0 ≤ H j) →
      ∑ q : Fin (3 ^ (n₀ + m)),
          H ⟨(12 * q.val + 2) % 3 ^ (n₀ + m), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ ≤
        3 * ∑ j : Fin (3 ^ (n₀ + m)), H j := by
    intro H hH
    -- Transport via `hd_eq : d + 1 = n₀ + m` cleanly by generalizing `n₀ + m`:
    have hgen : ∀ (n' : ℕ), 1 ≤ n' → ∀ (H' : Fin (3 ^ n') → ℝ), (∀ j, 0 ≤ H' j) →
        ∑ q : Fin (3 ^ n'), H' ⟨(12 * q.val + 2) % 3 ^ n', Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ ≤
          3 * ∑ j : Fin (3 ^ n'), H' j := by
      intro n' hn' H' hH'
      cases n' with
      | zero => omega
      | succ d' =>
        have hrew : ∀ q : Fin (3 ^ (d' + 1)),
            H' ⟨(12 * q.val + 2) % 3 ^ (d' + 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ =
            H' ⟨(3 * (4 * q.val + 0) + 2) % 3 ^ (d' + 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ := by
          intro q; congr 1; exact Fin.ext (by dsimp only; congr 1; ring)
        simp_rw [hrew]
        rw [sum_three_mul_affine_mod_eq_local (r := 2) (by decide) 4 0
          (Nat.Coprime.pow_right d' (by decide)) H']
        exact mul_le_mul_of_nonneg_left
          (Finset.sum_le_univ_sum_of_nonneg hH') (by norm_num)
    exact hgen (n₀ + m) (by omega) H hH
  have hsum_4q_eq : ∀ H : Fin (3 ^ (n₀ + m)) → ℝ,
      ∑ q : Fin (3 ^ (n₀ + m)),
          H ⟨(4 * q.val) % 3 ^ (n₀ + m), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ =
        ∑ j : Fin (3 ^ (n₀ + m)), H j := by
    intro H
    have hrew : ∀ q : Fin (3 ^ (n₀ + m)),
        H ⟨(4 * q.val) % 3 ^ (n₀ + m), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ =
        H ⟨(4 * q.val + 0) % 3 ^ (n₀ + m), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ := by
      intro q; simp only [add_zero]
    simp_rw [hrew]
    exact sum_fin_affine_coprime_local 4 0 (Nat.Coprime.pow_right (n₀ + m) (by decide)) H
  -- Helper for splitting `∑ j, H j ≤ (Bad.card + 1) * M_top`:
  have hsum_split_Bad : ∀ (H : Fin (3 ^ (n₀ + m)) → ℝ) (M_top : ℝ),
      0 ≤ M_top →
      (∀ j, H j ≤ M_top) →
      (∀ j, j ∉ Bad → H j ≤ M_top / N) →
      ∑ j : Fin (3 ^ (n₀ + m)), H j ≤ ((Bad.card : ℝ) + 1) * M_top := by
    intro H M_top hM_nn htop hout
    have hpt : ∀ j : Fin (3 ^ (n₀ + m)), H j ≤ (if j ∈ Bad then M_top else 0) + M_top / N := by
      intro j
      by_cases hj : j ∈ Bad
      · simp only [hj, ↓reduceIte]
        have : 0 ≤ M_top / N := div_nonneg hM_nn hN_pos.le
        linarith only [htop j, this]
      · simp only [hj, ↓reduceIte, zero_add]; exact hout j hj
    calc ∑ j : Fin (3 ^ (n₀ + m)), H j
        ≤ ∑ j : Fin (3 ^ (n₀ + m)), ((if j ∈ Bad then M_top else 0) + M_top / N) :=
          Finset.sum_le_sum fun j _ => hpt j
      _ = (Bad.card : ℝ) * M_top + N * (M_top / N) := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter,
              Finset.sum_const, nsmul_eq_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      _ = ((Bad.card : ℝ) + 1) * M_top := by field_simp [hN_pos.ne']
  -- Helper: `(C_m / N)^(1/α) * (C_m / N)^(1/α) = C_m^(2/α) * N^(-(2/α))`:
  have hCmN_prod :
      ((C_m / N) ^ (1 / α)) * ((C_m / N) ^ (1 / α)) = C_m ^ (2 / α) * N ^ (-(2 / α)) := by
    rw [← Real.rpow_add (div_pos hCm_pos hN_pos),
        show 1 / α + 1 / α = 2 / α by ring,
        Real.div_rpow hCm_pos.le hN_pos.le, div_eq_mul_inv,
        ← Real.rpow_neg hN_pos.le]
  have hN_cancel : N ^ (2 / α - 1) * N ^ (-(2 / α)) = 1 / N := by
    rw [← Real.rpow_add hN_pos, show (2 / α - 1) + -(2 / α) = -1 by ring, Real.rpow_neg_one, one_div]
  constructor
  · -- Part 1: Laplace `H_α^{(D1)}(g, t)` blowup!
    refine ⟨t, ht_pos, ?_⟩
    -- Lower bound at `q = 0`:
    have hlhs_ge : (1 / 2 : ℝ) / N ≤
        haarMean (fun q => klStepD1FactorA lam g t q * klStepD1FactorB lam g t q) := by
      unfold haarMean
      have hterm0 : (1 / 2 : ℝ) ≤
          klStepD1FactorA lam g t i0 * klStepD1FactorB lam g t i0 := by
        unfold klStepD1FactorA klStepD1FactorB
        have hidxA : (⟨(12 * i0.val + 2) % 3 ^ (n₀ + m), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ :
            Fin (3 ^ (n₀ + m))) = i2 := Fin.ext (by
          dsimp only [i0, i2]
          have hlt : 2 < 3 ^ (n₀ + m) := i2.isLt
          simpa using Nat.mod_eq_of_lt hlt)
        have hidxB : (⟨(4 * i0.val) % 3 ^ (n₀ + m), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ :
            Fin (3 ^ (n₀ + m))) = i0 := Fin.ext (by dsimp only [i0]; simp)
        rw [hidxA, hidxB]
        have hprod_bound : t * w_max * (M_w * ε) ≤ Real.log 2 / 2 := by
          have h1 : t * w_max * M_w * ε ≤ t * w_max * M_w * ε₁ :=
            mul_le_mul_of_nonneg_left hε_le_ε1 (by positivity)
          have h2 : t * w_max * M_w * ε₁ ≤ Real.log 2 / 2 := by
            dsimp only [ε₁]
            rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
            nlinarith only [hlog2_pos, ht_pos, hwmax_pos, hMw_pos]
          linarith only [h1, h2]
        have hA_ge : Real.exp (-(Real.log 2 / 2)) ≤ Real.exp (-t * u4 * g i2) := by
          refine Real.exp_le_exp.mpr ?_
          have h1 : t * u4 * g i2 ≤ t * u4 * (M_w * ε) :=
            mul_le_mul_of_nonneg_left hg_i2_le (by positivity)
          have h2 : t * u4 * (M_w * ε) ≤ t * w_max * (M_w * ε) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left _ _) ht_pos.le) (by positivity)
          linarith only [h1, h2, hprod_bound]
        have hB_ge : Real.exp (-(Real.log 2 / 2)) ≤ Real.exp (-t * u1 * g i0) := by
          refine Real.exp_le_exp.mpr ?_
          have h1 : t * u1 * g i0 ≤ t * u1 * (M_w * ε) :=
            mul_le_mul_of_nonneg_left hg_i0_le (by positivity)
          have h2 : t * u1 * (M_w * ε) ≤ t * w_max * (M_w * ε) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_right _ _) ht_pos.le) (by positivity)
          linarith only [h1, h2, hprod_bound]
        have hmul := mul_le_mul hA_ge hB_ge (Real.exp_pos _).le (Real.exp_pos _).le
        rw [← Real.exp_add, show -(Real.log 2 / 2) + -(Real.log 2 / 2) = -Real.log 2 by ring,
            Real.exp_neg, Real.exp_log (by norm_num), inv_eq_one_div] at hmul
        exact hmul
      have hsum_ge : (1 / 2 : ℝ) ≤
          ∑ q : Fin (3 ^ (n₀ + m)), klStepD1FactorA lam g t q * klStepD1FactorB lam g t q :=
        le_trans hterm0 (Finset.single_le_sum
          (f := fun q => klStepD1FactorA lam g t q * klStepD1FactorB lam g t q)
          (fun q _ => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) (Finset.mem_univ i0))
      have hm := mul_le_mul_of_nonneg_left hsum_ge (show 0 ≤ 1 / N by positivity)
      change (1 / 2 : ℝ) / N ≤ (1 / N) * _
      rw [show (1 / 2 : ℝ) / N = (1 / N) * (1 / 2 : ℝ) by ring]
      exact hm
    -- Upper bounds on `haarMean (A_L ^ α)` and `haarMean (B_L ^ α)`:
    have hAL_le : haarMean (fun q => (klStepD1FactorA lam g t q) ^ α) ≤ C_m / N := by
      unfold haarMean klStepD1FactorA
      have hH_le := hsum_12q2_le (fun j => (Real.exp (-t * u4 * g j)) ^ α)
        (fun j => Real.rpow_nonneg (Real.exp_pos _).le _)
      have hsp := hsum_split_Bad (fun j => (Real.exp (-t * u4 * g j)) ^ α) 1 zero_le_one
        (fun j => by
          rw [← Real.exp_mul]
          have hgj := le_trans (mul_nonneg hmw_pos.le hε0.le) (hg_ge_low j)
          have hnn : 0 ≤ t * u4 * g j * α := by positivity
          exact Real.exp_le_one_iff.mpr (by linarith only [hnn]))
        (fun j hj => by
          rw [← Real.exp_mul]
          have hgj := hg_outside_Bad j hj
          have hexp : (-t * u4 * g j) * α ≤ -α * t * w_min * m_w := by
            have h1 : w_min * m_w ≤ u4 * g j :=
              mul_le_mul (min_le_left _ _) hgj hmw_pos.le hu4_pos.le
            have hαt : 0 < α * t := mul_pos hα0 ht_pos
            nlinarith only [h1, hαt]
          exact le_trans (Real.exp_le_exp.mpr hexp) hexp_tail_le)
      have htot : ∑ q : Fin (3 ^ (n₀ + m)), (Real.exp (-t * u4 *
          g ⟨(12 * q.val + 2) % 3 ^ (n₀ + m), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩)) ^ α ≤ C_m := by
        dsimp only [C_m]; linarith only [hH_le, hsp, hBad_card]
      have hm := mul_le_mul_of_nonneg_left htot (show 0 ≤ 1 / N by positivity)
      change (1 / N) * _ ≤ C_m / N
      rw [show C_m / N = (1 / N) * C_m by ring]
      exact hm
    have hBL_le : haarMean (fun q => (klStepD1FactorB lam g t q) ^ α) ≤ C_m / N := by
      unfold haarMean klStepD1FactorB
      have hH_eq := hsum_4q_eq (fun j => (Real.exp (-t * u1 * g j)) ^ α)
      have hsp := hsum_split_Bad (fun j => (Real.exp (-t * u1 * g j)) ^ α) 1 zero_le_one
        (fun j => by
          rw [← Real.exp_mul]
          have hgj := le_trans (mul_nonneg hmw_pos.le hε0.le) (hg_ge_low j)
          have hnn : 0 ≤ t * u1 * g j * α := by positivity
          exact Real.exp_le_one_iff.mpr (by linarith only [hnn]))
        (fun j hj => by
          rw [← Real.exp_mul]
          have hgj := hg_outside_Bad j hj
          have hexp : (-t * u1 * g j) * α ≤ -α * t * w_min * m_w := by
            have h1 : w_min * m_w ≤ u1 * g j :=
              mul_le_mul (min_le_right _ _) hgj hmw_pos.le hu1_pos.le
            have hαt : 0 < α * t := mul_pos hα0 ht_pos
            nlinarith only [h1, hαt]
          exact le_trans (Real.exp_le_exp.mpr hexp) hexp_tail_le)
      have htot : ∑ q : Fin (3 ^ (n₀ + m)), (Real.exp (-t * u1 *
          g ⟨(4 * q.val) % 3 ^ (n₀ + m), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩)) ^ α ≤ C_m := by
        rw [hH_eq]; dsimp only [C_m]; linarith only [hsp, hBad_card]
      have hm := mul_le_mul_of_nonneg_left htot (show 0 ≤ 1 / N by positivity)
      change (1 / N) * _ ≤ C_m / N
      rw [show C_m / N = (1 / N) * C_m by ring]
      exact hm
    have hAL_nn : 0 ≤ haarMean (fun q => (klStepD1FactorA lam g t q) ^ α) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (Real.exp_pos _).le _)
    have hBL_nn : 0 ≤ haarMean (fun q => (klStepD1FactorB lam g t q) ^ α) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (Real.exp_pos _).le _)
    have hprod_le :
        (haarMean (fun q => (klStepD1FactorA lam g t q) ^ α)) ^ (1 / α) *
        (haarMean (fun q => (klStepD1FactorB lam g t q) ^ α)) ^ (1 / α) ≤
        C_m ^ (2 / α) * N ^ (-(2 / α)) := by
      rw [← hCmN_prod]
      exact mul_le_mul (Real.rpow_le_rpow hAL_nn hAL_le (by positivity))
        (Real.rpow_le_rpow hBL_nn hBL_le (by positivity))
        (Real.rpow_nonneg hBL_nn _) (Real.rpow_nonneg (div_nonneg hCm_pos.le hN_pos.le) _)
    have hcoef_nn : 0 ≤ (1 / (2 * C_m ^ (2 / α))) * N ^ (2 / α - 1) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hprod_le hcoef_nn
    have hcollapse :
        (1 / (2 * C_m ^ (2 / α))) * N ^ (2 / α - 1) * (C_m ^ (2 / α) * N ^ (-(2 / α))) =
        (1 / 2 : ℝ) / N := by
      have hCmα_ne : C_m ^ (2 / α) ≠ 0 := (Real.rpow_pos_of_pos hCm_pos _).ne'
      calc (1 / (2 * C_m ^ (2 / α))) * N ^ (2 / α - 1) * (C_m ^ (2 / α) * N ^ (-(2 / α)))
          = (1 / 2 : ℝ) * (C_m ^ (2 / α) / C_m ^ (2 / α)) * (N ^ (2 / α - 1) * N ^ (-(2 / α))) := by ring
        _ = (1 / 2 : ℝ) * 1 * (1 / N) := by rw [div_self hCmα_ne, hN_cancel]
        _ = (1 / 2 : ℝ) / N := by ring
    linarith only [hmul, hcollapse, hlhs_ge]
  · -- Part 2: Negative-moment `M_α^{(D1)}(g, 1)` blowup!
    have hme_pos : 0 < m_w * ε := mul_pos hmw_pos hε0
    have hMe_pos : 0 < M_w * ε := mul_pos hMw_pos hε0
    have hg_pos_all : ∀ i, 0 < g i := fun i => lt_of_lt_of_le hme_pos (hg_ge_low i)
    -- Tail bound `ε^(α/2) ≤ 1/N`, so `m_w^(-α/2) ≤ (m_w * ε)^(-α/2) / N`:
    have hε_tail : ε ^ (α / 2) ≤ 1 / N := by
      have h1 : ε ^ (α / 2) ≤ ε₂ ^ (α / 2) :=
        Real.rpow_le_rpow hε0.le hε_le_ε2 (by positivity)
      have h2 : ε₂ ^ (α / 2) = 1 / N := by
        dsimp only [ε₂]
        rw [← Real.rpow_mul hN_pos.le, show -(2 / α) * (α / 2) = -1 by field_simp [hα0.ne'],
            Real.rpow_neg_one, one_div]
      linarith only [h1, h2]
    have htail_rpow : m_w ^ (-α / 2) ≤ (m_w * ε) ^ (-α / 2) / N := by
      have hfac : (m_w * ε) ^ (-α / 2) = m_w ^ (-α / 2) * (ε ^ (α / 2))⁻¹ := by
        rw [Real.mul_rpow hmw_pos.le hε0.le, show -α / 2 = -(α / 2) by ring, Real.rpow_neg hε0.le]
      rw [hfac, mul_div_assoc]
      have hinv : 1 ≤ (ε ^ (α / 2))⁻¹ / N := by
        rw [one_le_div hN_pos, le_inv_comm₀ hN_pos (Real.rpow_pos_of_pos hε0 _), ← one_div]
        exact hε_tail
      have hm := mul_le_mul_of_nonneg_left hinv (Real.rpow_pos_of_pos hmw_pos (-α / 2)).le
      linarith only [hm]
    -- Lower bound at `q = 0`:
    have hlhs_ge : (M_w * ε) ^ (-1 : ℝ) / N ≤
        haarMean (fun q => klNegD1FactorA g 1 q * klNegD1FactorB g 1 q) := by
      unfold haarMean
      have hterm0 : (M_w * ε) ^ (-1 : ℝ) ≤ klNegD1FactorA g 1 i0 * klNegD1FactorB g 1 i0 := by
        unfold klNegD1FactorA klNegD1FactorB
        have hidxA : (⟨(12 * i0.val + 2) % 3 ^ (n₀ + m), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ :
            Fin (3 ^ (n₀ + m))) = i2 := Fin.ext (by
          dsimp only [i0, i2]; simpa using Nat.mod_eq_of_lt i2.isLt)
        have hidxB : (⟨(4 * i0.val) % 3 ^ (n₀ + m), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ :
            Fin (3 ^ (n₀ + m))) = i0 := Fin.ext (by dsimp only [i0]; simp)
        rw [hidxA, hidxB]
        have hA_ge : (M_w * ε) ^ (-(1 : ℝ) / 2) ≤ (g i2) ^ (-(1 : ℝ) / 2) :=
          Real.rpow_le_rpow_of_nonpos (hg_pos_all i2) hg_i2_le (by norm_num)
        have hB_ge : (M_w * ε) ^ (-(1 : ℝ) / 2) ≤ (g i0) ^ (-(1 : ℝ) / 2) :=
          Real.rpow_le_rpow_of_nonpos (hg_pos_all i0) hg_i0_le (by norm_num)
        have hmul := mul_le_mul hA_ge hB_ge
          (Real.rpow_nonneg hMe_pos.le _) (Real.rpow_nonneg (hg_pos_all i2).le _)
        rw [← Real.rpow_add hMe_pos, show -(1 : ℝ) / 2 + -(1 : ℝ) / 2 = -1 by ring] at hmul
        exact hmul
      have hsum_ge : (M_w * ε) ^ (-1 : ℝ) ≤
          ∑ q : Fin (3 ^ (n₀ + m)), klNegD1FactorA g 1 q * klNegD1FactorB g 1 q :=
        le_trans hterm0 (Finset.single_le_sum
          (f := fun q => klNegD1FactorA g 1 q * klNegD1FactorB g 1 q)
          (fun q _ => mul_nonneg (Real.rpow_nonneg (hg_pos_all _).le _)
            (Real.rpow_nonneg (hg_pos_all _).le _)) (Finset.mem_univ i0))
      have hm := mul_le_mul_of_nonneg_left hsum_ge (show 0 ≤ 1 / N by positivity)
      change (M_w * ε) ^ (-1 : ℝ) / N ≤ (1 / N) * _
      rw [show (M_w * ε) ^ (-1 : ℝ) / N = (1 / N) * (M_w * ε) ^ (-1 : ℝ) by ring]
      exact hm
    -- Upper bounds on `haarMean (A_M ^ α)` and `haarMean (B_M ^ α)`:
    have hrpow_simp : ∀ j : Fin (3 ^ (n₀ + m)), ((g j) ^ (-(1 : ℝ) / 2)) ^ α = (g j) ^ (-α / 2) :=
      fun j => by rw [← Real.rpow_mul (hg_pos_all j).le]; congr 1; ring
    have hAM_le : haarMean (fun q => (klNegD1FactorA g 1 q) ^ α) ≤
        (C_m / N) * (m_w * ε) ^ (-α / 2) := by
      unfold haarMean klNegD1FactorA
      have hH_le := hsum_12q2_le (fun j => ((g j) ^ (-(1 : ℝ) / 2)) ^ α)
        (fun j => Real.rpow_nonneg (Real.rpow_nonneg (hg_pos_all j).le _) _)
      have hsp := hsum_split_Bad (fun j => ((g j) ^ (-(1 : ℝ) / 2)) ^ α) ((m_w * ε) ^ (-α / 2))
        (Real.rpow_nonneg hme_pos.le _)
        (fun j => by
          rw [hrpow_simp j]
          exact Real.rpow_le_rpow_of_nonpos hme_pos (hg_ge_low j) (by linarith only [hα0]))
        (fun j hj => by
          rw [hrpow_simp j]
          exact le_trans (Real.rpow_le_rpow_of_nonpos hmw_pos (hg_outside_Bad j hj)
            (by linarith only [hα0])) htail_rpow)
      have htot : ∑ q : Fin (3 ^ (n₀ + m)),
          ((g ⟨(12 * q.val + 2) % 3 ^ (n₀ + m), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩) ^
            (-(1 : ℝ) / 2)) ^ α ≤ C_m * (m_w * ε) ^ (-α / 2) := by
        have h1 : (3 * ((Bad.card : ℝ) + 1)) * (m_w * ε) ^ (-α / 2) ≤ C_m * (m_w * ε) ^ (-α / 2) :=
          mul_le_mul_of_nonneg_right (by dsimp only [C_m]; linarith only [hBad_card])
            (Real.rpow_nonneg hme_pos.le _)
        linarith only [hH_le, hsp, h1]
      have hm := mul_le_mul_of_nonneg_left htot (show 0 ≤ 1 / N by positivity)
      change (1 / N) * _ ≤ (C_m / N) * (m_w * ε) ^ (-α / 2)
      rw [show (C_m / N) * (m_w * ε) ^ (-α / 2) = (1 / N) * (C_m * (m_w * ε) ^ (-α / 2)) by ring]
      exact hm
    have hBM_le : haarMean (fun q => (klNegD1FactorB g 1 q) ^ α) ≤
        (C_m / N) * (m_w * ε) ^ (-α / 2) := by
      unfold haarMean klNegD1FactorB
      have hH_eq := hsum_4q_eq (fun j => ((g j) ^ (-(1 : ℝ) / 2)) ^ α)
      have hsp := hsum_split_Bad (fun j => ((g j) ^ (-(1 : ℝ) / 2)) ^ α) ((m_w * ε) ^ (-α / 2))
        (Real.rpow_nonneg hme_pos.le _)
        (fun j => by
          rw [hrpow_simp j]
          exact Real.rpow_le_rpow_of_nonpos hme_pos (hg_ge_low j) (by linarith only [hα0]))
        (fun j hj => by
          rw [hrpow_simp j]
          exact le_trans (Real.rpow_le_rpow_of_nonpos hmw_pos (hg_outside_Bad j hj)
            (by linarith only [hα0])) htail_rpow)
      have htot : ∑ q : Fin (3 ^ (n₀ + m)),
          ((g ⟨(4 * q.val) % 3 ^ (n₀ + m), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩) ^
            (-(1 : ℝ) / 2)) ^ α ≤ C_m * (m_w * ε) ^ (-α / 2) := by
        rw [hH_eq]
        have h1 : ((Bad.card : ℝ) + 1) * (m_w * ε) ^ (-α / 2) ≤ C_m * (m_w * ε) ^ (-α / 2) :=
          mul_le_mul_of_nonneg_right (by dsimp only [C_m]; linarith only [hBad_card])
            (Real.rpow_nonneg hme_pos.le _)
        linarith only [hsp, h1]
      have hm := mul_le_mul_of_nonneg_left htot (show 0 ≤ 1 / N by positivity)
      change (1 / N) * _ ≤ (C_m / N) * (m_w * ε) ^ (-α / 2)
      rw [show (C_m / N) * (m_w * ε) ^ (-α / 2) = (1 / N) * (C_m * (m_w * ε) ^ (-α / 2)) by ring]
      exact hm
    have hAM_nn : 0 ≤ haarMean (fun q => (klNegD1FactorA g 1 q) ^ α) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ =>
        Real.rpow_nonneg (Real.rpow_nonneg (hg_pos_all _).le _) _)
    have hBM_nn : 0 ≤ haarMean (fun q => (klNegD1FactorB g 1 q) ^ α) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ =>
        Real.rpow_nonneg (Real.rpow_nonneg (hg_pos_all _).le _) _)
    have hside_simp :
        (((C_m / N) * (m_w * ε) ^ (-α / 2)) ^ (1 / α)) *
        (((C_m / N) * (m_w * ε) ^ (-α / 2)) ^ (1 / α)) =
        C_m ^ (2 / α) * N ^ (-(2 / α)) * (m_w * ε) ^ (-1 : ℝ) := by
      rw [Real.mul_rpow (div_nonneg hCm_pos.le hN_pos.le) (Real.rpow_nonneg hme_pos.le _),
          ← Real.rpow_mul hme_pos.le,
          show (-α / 2) * (1 / α) = -(1 : ℝ) / 2 by field_simp [hα0.ne']]
      calc ((C_m / N) ^ (1 / α) * (m_w * ε) ^ (-(1 : ℝ) / 2)) *
              ((C_m / N) ^ (1 / α) * (m_w * ε) ^ (-(1 : ℝ) / 2))
          = ((C_m / N) ^ (1 / α) * (C_m / N) ^ (1 / α)) *
              ((m_w * ε) ^ (-(1 : ℝ) / 2) * (m_w * ε) ^ (-(1 : ℝ) / 2)) := by ring
        _ = (C_m ^ (2 / α) * N ^ (-(2 / α))) * (m_w * ε) ^ (-1 : ℝ) := by
            rw [hCmN_prod, ← Real.rpow_add hme_pos, show -(1 : ℝ) / 2 + -(1 : ℝ) / 2 = -1 by ring]
    have hprod_le :
        (haarMean (fun q => (klNegD1FactorA g 1 q) ^ α)) ^ (1 / α) *
        (haarMean (fun q => (klNegD1FactorB g 1 q) ^ α)) ^ (1 / α) ≤
        C_m ^ (2 / α) * N ^ (-(2 / α)) * (m_w * ε) ^ (-1 : ℝ) := by
      rw [← hside_simp]
      exact mul_le_mul (Real.rpow_le_rpow hAM_nn hAM_le (by positivity))
        (Real.rpow_le_rpow hBM_nn hBM_le (by positivity))
        (Real.rpow_nonneg hBM_nn _) (Real.rpow_nonneg (by positivity) _)
    have hrat_eq : (klStepMinWeight lam / klStepMaxWeight lam) ^ m = m_w / M_w := by
      dsimp only [m_w, M_w]; exact div_pow _ _ _
    have hcoef_nn : 0 ≤ ((klStepMinWeight lam / klStepMaxWeight lam) ^ m / C_m ^ (2 / α)) *
        N ^ (2 / α - 1) := by
      rw [hrat_eq]; positivity
    have hmul := mul_le_mul_of_nonneg_left hprod_le hcoef_nn
    have hcollapse :
        ((klStepMinWeight lam / klStepMaxWeight lam) ^ m / C_m ^ (2 / α)) * N ^ (2 / α - 1) *
          (C_m ^ (2 / α) * N ^ (-(2 / α)) * (m_w * ε) ^ (-1 : ℝ)) =
        (M_w * ε) ^ (-1 : ℝ) / N := by
      rw [hrat_eq, Real.rpow_neg_one, Real.rpow_neg_one]
      have hCmα_ne : C_m ^ (2 / α) ≠ 0 := (Real.rpow_pos_of_pos hCm_pos _).ne'
      calc (m_w / M_w / C_m ^ (2 / α)) * N ^ (2 / α - 1) *
              (C_m ^ (2 / α) * N ^ (-(2 / α)) * (m_w * ε)⁻¹)
          = (C_m ^ (2 / α) / C_m ^ (2 / α)) * (N ^ (2 / α - 1) * N ^ (-(2 / α))) *
              ((m_w / M_w) * (m_w * ε)⁻¹) := by ring
        _ = 1 * (1 / N) * ((M_w * ε)⁻¹) := by
            rw [div_self hCmα_ne, hN_cancel]
            congr 1
            field_simp [hmw_pos.ne', hMw_pos.ne', hε0.ne']
        _ = (M_w * ε)⁻¹ / N := by ring
    linarith only [hmul, hcollapse, hlhs_ge]

/-- **1-Step Negative-Moment Companion to `singlePointSpike` (`m = 1`)**:
`singlePointSpike n ε` (`n ≥ 1`, `ε ∈ (0, 1)`) lies in `InNegMomentConeAlpha 1` (exact `M_1 = 1`
on both `D1` and `D3`), yet after a SINGLE step `g = klNormStep lam (singlePointSpike n ε)` blows
up `M_α^{(D1)}(g, q) ≥ (1 / 2) * (3^n)^(2/α - 1)` for EVERY `α ∈ (0, 2)`! -/
theorem klNormStep_singlePointSpike_negMoment_blowup {lam ε α : ℝ} {n : ℕ}
    (hlam : 0 < lam) (hn : 1 ≤ n) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hα0 : 0 < α) (_hα2 : α < 2) :
    InNegMomentConeAlpha 1 (singlePointSpike n ε) ∧
    let g := klNormStep lam (singlePointSpike n ε)
    ∃ q_exp : ℝ, 0 < q_exp ∧
      (1 / 2 : ℝ) * ((3 : ℝ) ^ n) ^ (2 / α - 1) *
        ((haarMean (fun q => (klNegD1FactorA g q_exp q) ^ α)) ^ (1 / α) *
         (haarMean (fun q => (klNegD1FactorB g q_exp q) ^ α)) ^ (1 / α)) ≤
      haarMean (fun q => klNegD1FactorA g q_exp q * klNegD1FactorB g q_exp q) := by
  have h3_dvd : 3 ∣ 3 ^ n := ⟨3 ^ (n - 1), by conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']⟩
  have hM1 : InNegMomentConeAlpha 1 (singlePointSpike n ε) := by
    intro q_exp _
    simp only [Real.rpow_one, div_one]
    have hA1_one : ∀ q : Fin (3 ^ n), klNegD1FactorA (singlePointSpike n ε) q_exp q = 1 := by
      intro q; unfold klNegD1FactorA singlePointSpike
      have hne : (12 * q.val + 2) % 3 ^ n ≠ 0 := by
        intro h0; have hm := Nat.mod_mod_of_dvd (12 * q.val + 2) h3_dvd; rw [h0] at hm; omega
      simp only [hne, ↓reduceIte, Real.one_rpow]
    have hA3_one : ∀ q : Fin (3 ^ n), klNegD3FactorA (singlePointSpike n ε) q_exp q = 1 := by
      intro q; unfold klNegD3FactorA singlePointSpike
      have hne : (12 * q.val + 10) % 3 ^ n ≠ 0 := by
        intro h0; have hm := Nat.mod_mod_of_dvd (12 * q.val + 10) h3_dvd; rw [h0] at hm; omega
      simp only [hne, ↓reduceIte, Real.one_rpow]
    have hmean_one : haarMean (fun _ : Fin (3 ^ n) => (1 : ℝ)) = 1 := by
      unfold haarMean
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
        Nat.cast_pow, Nat.cast_ofNat]
      field_simp [(by positivity : (3 : ℝ) ^ n ≠ 0)]
    constructor
    · simp_rw [hA1_one, one_mul]; rw [hmean_one, one_mul]
    · simp_rw [hA3_one, one_mul]; rw [hmean_one, one_mul]
  refine ⟨hM1, ?_⟩
  intro g
  set u4 : ℝ := lam ^ (-2 : ℝ) / klHaarFactor lam
  set u3 : ℝ := lam ^ (klAlpha - 1) / klHaarFactor lam
  have hg_pos := klHaarFactor_pos hlam
  have hu4_pos : 0 < u4 := div_pos (Real.rpow_pos_of_pos hlam _) hg_pos
  have hu3_pos : 0 < u3 := div_pos (Real.rpow_pos_of_pos hlam _) hg_pos
  set j₀ : Fin (3 ^ n) := odomColdSpot n
  have hodd : 3 ^ n % 2 = 1 := Nat.odd_iff.mp (Odd.pow (by decide))
  have h3n_pos : 1 ≤ 3 ^ n := Nat.pow_pos (by decide)
  have hj0_mod3 : j₀.val % 3 = 1 := by
    dsimp only [j₀, odomColdSpot]
    rcases h3_dvd with ⟨t, ht⟩
    omega
  have h2j0 : 2 * j₀.val + 1 = 3 ^ n := by dsimp only [j₀, odomColdSpot]; omega
  have h4j0 : 4 * j₀.val + 2 = 2 * 3 ^ n := by omega
  have hf_pos : ∀ x : Fin (3 ^ n), 0 < singlePointSpike n ε x := fun x => by
    unfold singlePointSpike; split_ifs <;> linarith only [hε0]
  have hg_at_j0 : ∀ i : Fin (3 ^ (n + 1)), i.val % 3 ^ n = j₀.val → g i = u4 * ε := by
    intro i hi
    have hi3 : i.val % 3 = 1 := by
      have hm := Nat.mod_mod_of_dvd i.val h3_dvd
      rw [hi] at hm; exact hm.symm.trans hj0_mod3
    have h4i_zero : (4 * i.val + 2) % 3 ^ n = 0 := by
      have hdm := Nat.div_add_mod i.val (3 ^ n)
      rw [hi] at hdm
      have hrew : 4 * i.val + 2 = (4 * (i.val / 3 ^ n) + 2) * 3 ^ n := by
        calc 4 * i.val + 2 = 4 * (3 ^ n * (i.val / 3 ^ n) + j₀.val) + 2 := by rw [hdm]
          _ = 4 * (i.val / 3 ^ n) * 3 ^ n + (4 * j₀.val + 2) := by ring
          _ = 4 * (i.val / 3 ^ n) * 3 ^ n + 2 * 3 ^ n := by rw [h4j0]
          _ = (4 * (i.val / 3 ^ n) + 2) * 3 ^ n := by ring
      rw [hrew, Nat.mul_mod_left]
    dsimp only [g]; rw [klNormStep_eval]
    simp only [hi3, show (1 : ℕ) ≠ 0 by decide, show (1 : ℕ) ≠ 2 by decide, ↓reduceIte, add_zero]
    have hpeq : singlePointSpike n ε (klParentU0 n i) = ε := by
      unfold singlePointSpike klParentU0; simp only [h4i_zero, ↓reduceIte]
    rw [hpeq]
  have hg_outside_j0 : ∀ i : Fin (3 ^ (n + 1)), i.val % 3 ^ n ≠ j₀.val → u4 ≤ g i := by
    intro i hne
    have h4i_ne : (4 * i.val + 2) % 3 ^ n ≠ 0 := by
      intro h0
      have hmod1 : 4 * i.val + 2 ≡ 4 * j₀.val + 2 [MOD 3 ^ n] := by
        rw [Nat.ModEq, h0, h4j0, Nat.mul_mod_left]
      have hcop4 : Nat.Coprime 4 (3 ^ n) := Nat.Coprime.pow_right n (by decide)
      have hmod3 : i.val ≡ j₀.val [MOD 3 ^ n] :=
        Nat.ModEq.cancel_left_of_coprime hcop4.symm (Nat.ModEq.add_right_cancel' 2 hmod1)
      rw [Nat.ModEq, Nat.mod_eq_of_lt j₀.isLt] at hmod3
      exact hne hmod3
    dsimp only [g]; rw [klNormStep_eval]
    have hf1 : singlePointSpike n ε (klParentU0 n i) = 1 := by
      unfold singlePointSpike klParentU0; simp only [h4i_ne, ↓reduceIte]
    rw [hf1, mul_one]
    have ht1 : 0 ≤ if i.val % 3 = 0 then (lam ^ (klAlpha - 2) / klHaarFactor lam) *
        singlePointSpike n ε (klParentD1 n i) else 0 := by
      split_ifs
      · exact mul_nonneg (div_nonneg (Real.rpow_pos_of_pos hlam _).le hg_pos.le) (hf_pos _).le
      · exact le_rfl
    have ht2 : 0 ≤ if i.val % 3 = 2 then (lam ^ (klAlpha - 1) / klHaarFactor lam) *
        singlePointSpike n ε (klParentD3 n i) else 0 := by
      split_ifs
      · exact mul_nonneg (div_nonneg (Real.rpow_pos_of_pos hlam _).le hg_pos.le) (hf_pos _).le
      · exact le_rfl
    dsimp only [u4]; linarith only [ht1, ht2]
  have hg_D3_eval : ∀ j : Fin (3 ^ (n + 1)),
      g ⟨(3 * j.val + 2) % 3 ^ (n + 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ =
        if j.val % 3 ^ n = j₀.val then u4 + u3 * ε else u4 + u3 := by
    intro j
    set r : ℕ := j.val % 3 ^ n
    have hr_lt : r < 3 ^ n := Nat.mod_lt _ (Nat.pow_pos (by decide))
    have hidx : (3 * j.val + 2) % 3 ^ (n + 1) = 3 * r + 2 := by
      have hdm := Nat.div_add_mod j.val (3 ^ n)
      have hpow : 3 ^ (n + 1) = 3 * 3 ^ n := pow_succ' 3 n
      have hrew : 3 * j.val + 2 = (3 * r + 2) + (j.val / 3 ^ n) * 3 ^ (n + 1) := by
        calc 3 * j.val + 2 = 3 * (3 ^ n * (j.val / 3 ^ n) + r) + 2 := by rw [hdm]
          _ = (3 * r + 2) + (j.val / 3 ^ n) * (3 * 3 ^ n) := by ring
          _ = (3 * r + 2) + (j.val / 3 ^ n) * 3 ^ (n + 1) := by rw [← hpow]
      rw [hrew, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    have hfin : (⟨(3 * j.val + 2) % 3 ^ (n + 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ : Fin (3 ^ (n + 1))) =
        ⟨3 * r + 2, by have := pow_succ' 3 n; omega⟩ := Fin.ext hidx
    rw [hfin]; dsimp only [g]; rw [klNormStep_eval]
    have hmod2 : (3 * r + 2) % 3 = 2 := by omega
    have hdiv2 : (3 * r + 2) / 3 = r := by omega
    have h4_ne0 : (4 * (3 * r + 2) + 2) % 3 ^ n ≠ 0 := by
      intro h0; have hm := Nat.mod_mod_of_dvd (4 * (3 * r + 2) + 2) h3_dvd; rw [h0] at hm; omega
    have h2r_iff : (2 * r + 1) % 3 ^ n = 0 ↔ r = j₀.val := by
      constructor
      · intro h0
        have hlt : 2 * r + 1 < 2 * 3 ^ n := by omega
        obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero h0
        have hk1 : k = 1 := by nlinarith only [hk, hlt, h3n_pos]
        rw [hk1, mul_one] at hk; omega
      · intro heq; rw [heq, h2j0, Nat.mod_self]
    simp only [hmod2, show (2 : ℕ) ≠ 0 by decide, ↓reduceIte, add_zero]
    have hf1 : singlePointSpike n ε (klParentU0 n ⟨3 * r + 2, by have := pow_succ' 3 n; omega⟩) = 1 := by
      unfold singlePointSpike klParentU0; simp only [h4_ne0, ↓reduceIte]
    rw [hf1, mul_one]
    have hD3_val : (klParentD3 n ⟨3 * r + 2, by have := pow_succ' 3 n; omega⟩).val = (2 * r + 1) % 3 ^ n := by
      unfold klParentD3; dsimp only; rw [hdiv2]
    by_cases hrj : r = j₀.val
    · have hf2 : singlePointSpike n ε (klParentD3 n ⟨3 * r + 2, by have := pow_succ' 3 n; omega⟩) = ε := by
        unfold singlePointSpike; rw [hD3_val]; simp only [h2r_iff.mpr hrj, ↓reduceIte]
      rw [hf2]; simp only [hrj, ↓reduceIte]; dsimp only [u4, u3]
    · have hf2 : singlePointSpike n ε (klParentD3 n ⟨3 * r + 2, by have := pow_succ' 3 n; omega⟩) = 1 := by
        unfold singlePointSpike; rw [hD3_val]
        have hne : (2 * r + 1) % 3 ^ n ≠ 0 := fun h => hrj (h2r_iff.mp h)
        simp only [hne, ↓reduceIte]
      rw [hf2]; simp only [hrj, ↓reduceIte, mul_one]; dsimp only [u4, u3]
  -- Choose `q_exp > 0` large enough to concentrate BOTH `A_M^α` and `B_M^α` on `S_* = {j | j % 3^n = j₀}`!
  set rA : ℝ := (u4 + u3 * ε) / (u4 + u3)
  set ρ : ℝ := max rA ε
  have hrA_pos : 0 < rA := div_pos (by nlinarith only [hu4_pos, hu3_pos, hε0]) (by linarith only [hu4_pos, hu3_pos])
  have hrA_lt1 : rA < 1 := (div_lt_one (by linarith only [hu4_pos, hu3_pos])).mpr (by nlinarith only [hu3_pos, hε1])
  have hρ_pos : 0 < ρ := lt_of_lt_of_le hε0 (le_max_right _ _)
  have hρ_lt1 : ρ < 1 := max_lt hrA_lt1 hε1
  have hneglogρ_pos : 0 < -Real.log ρ := by
    have := Real.log_neg hρ_pos hρ_lt1; linarith only [this]
  set δ_α : ℝ := (2 : ℝ) ^ (α / 2) - 1
  have hδα_pos : 0 < δ_α := by
    have h1 : (1 : ℝ) < (2 : ℝ) ^ (α / 2) := Real.one_lt_rpow (by norm_num) (by positivity)
    linarith only [h1]
  have h1δ : 1 + δ_α = (2 : ℝ) ^ (α / 2) := by dsimp only [δ_α]; ring
  set q_exp : ℝ := (2 / α) * (|Real.log (δ_α / (3 : ℝ) ^ n)| + 1) / (-Real.log ρ)
  have hq_pos : 0 < q_exp := div_pos (mul_pos (by positivity) (by positivity)) hneglogρ_pos
  have hρ_tail : ρ ^ (α * q_exp / 2) ≤ δ_α / (3 : ℝ) ^ n := by
    rw [Real.rpow_def_of_pos hρ_pos]
    have hmul : Real.log ρ * (α * q_exp / 2) = -(|Real.log (δ_α / (3 : ℝ) ^ n)| + 1) := by
      dsimp only [q_exp]
      have hlogne : Real.log ρ ≠ 0 := by linarith only [hneglogρ_pos]
      field_simp [hα0.ne', hlogne]
    rw [hmul]
    calc Real.exp (-(|Real.log (δ_α / (3 : ℝ) ^ n)| + 1))
        ≤ Real.exp (Real.log (δ_α / (3 : ℝ) ^ n)) :=
          Real.exp_le_exp.mpr (by have := neg_abs_le (Real.log (δ_α / (3 : ℝ) ^ n)); linarith)
      _ = δ_α / (3 : ℝ) ^ n := Real.exp_log (div_pos hδα_pos (by positivity))
  refine ⟨q_exp, hq_pos, ?_⟩
  set E_A : ℝ := (u4 + u3 * ε) ^ (-q_exp / 2)
  set E_B : ℝ := (u4 * ε) ^ (-q_exp / 2)
  have hEA_pos : 0 < E_A := Real.rpow_pos_of_pos (by nlinarith only [hu4_pos, hu3_pos, hε0]) _
  have hEB_pos : 0 < E_B := Real.rpow_pos_of_pos (mul_pos hu4_pos hε0) _
  set S_star : Finset (Fin (3 ^ (n + 1))) := Finset.univ.filter (fun j => j.val % 3 ^ n = j₀.val)
  have hSstar_card : (S_star.card : ℝ) = 3 := by
    let f3 : Fin 3 → Fin (3 ^ (n + 1)) := fun s =>
      ⟨j₀.val + s.val * 3 ^ n, by have := j₀.isLt; have := s.isLt; have := pow_succ' 3 n; nlinarith⟩
    have himg : Finset.univ.image f3 = S_star := by
      ext j; simp only [Finset.mem_image, Finset.mem_univ, true_and, S_star, Finset.mem_filter]
      constructor
      · rintro ⟨s, rfl⟩; dsimp only [f3]
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j₀.isLt]
      · intro hj
        have hlt : j.val / 3 ^ n < 3 := by
          have := j.isLt; have := pow_succ' 3 n; exact Nat.div_lt_of_lt_mul (by omega)
        refine ⟨⟨j.val / 3 ^ n, hlt⟩, Fin.ext ?_⟩
        dsimp only [f3]; have hdm := Nat.div_add_mod j.val (3 ^ n); rw [hj] at hdm; linarith only [hdm]
    have hinj : Function.Injective f3 := fun s₁ s₂ hs => by
      have hv := congrArg Fin.val hs; dsimp only [f3] at hv
      have hpos3n : 0 < 3 ^ n := Nat.pow_pos (by decide)
      exact Fin.ext (Nat.eq_of_mul_eq_mul_right hpos3n (by omega))
    have hnat : S_star.card = 3 := by
      rw [← himg, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    exact_mod_cast hnat
  have hcop4 : Nat.Coprime 4 (3 ^ (n + 1)) := Nat.Coprime.pow_right (n + 1) (by decide)
  have h12_eq_34 : ∀ q : Fin (3 ^ (n + 1)),
      (⟨(12 * q.val + 2) % 3 ^ (n + 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ : Fin (3 ^ (n + 1))) =
      ⟨(3 * ((4 * q.val + 0) % 3 ^ (n + 1)) + 2) % 3 ^ (n + 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ := by
    intro q; apply Fin.ext; dsimp only
    symm; rw [add_zero, Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
    congr 1; ring
  have hg_pos_all : ∀ j : Fin (3 ^ (n + 1)), 0 < g j := fun j => by
    by_cases hj : j.val % 3 ^ n = j₀.val
    · rw [hg_at_j0 j hj]; exact mul_pos hu4_pos hε0
    · exact lt_of_lt_of_le hu4_pos (hg_outside_j0 j hj)
  -- 1. Lower bound on `haarMean (A_M * B_M)`:
  have hlhs_ge : (1 / (3 : ℝ) ^ n) * (E_A * E_B) ≤
      haarMean (fun q => klNegD1FactorA g q_exp q * klNegD1FactorB g q_exp q) := by
    unfold haarMean klNegD1FactorA klNegD1FactorB
    have hrew : ∑ q : Fin (3 ^ (n + 1)),
        (g ⟨(12 * q.val + 2) % 3 ^ (n + 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩) ^ (-q_exp / 2) *
        (g ⟨(4 * q.val) % 3 ^ (n + 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩) ^ (-q_exp / 2) =
      ∑ j : Fin (3 ^ (n + 1)),
        (g ⟨(3 * j.val + 2) % 3 ^ (n + 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩) ^ (-q_exp / 2) *
        (g j) ^ (-q_exp / 2) := by
      have h1 : ∀ q : Fin (3 ^ (n + 1)),
          (g ⟨(12 * q.val + 2) % 3 ^ (n + 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩) ^ (-q_exp / 2) *
          (g ⟨(4 * q.val) % 3 ^ (n + 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩) ^ (-q_exp / 2) =
          (g ⟨(3 * ((4 * q.val + 0) % 3 ^ (n + 1)) + 2) % 3 ^ (n + 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩) ^ (-q_exp / 2) *
          (g ⟨(4 * q.val + 0) % 3 ^ (n + 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩) ^ (-q_exp / 2) := by
        intro q; rw [h12_eq_34 q]; simp only [add_zero]
      simp_rw [h1]
      exact sum_fin_affine_coprime_local 4 0 hcop4 (fun j =>
        (g ⟨(3 * j.val + 2) % 3 ^ (n + 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩) ^ (-q_exp / 2) *
        (g j) ^ (-q_exp / 2))
    rw [hrew]
    have hsub : ∑ j ∈ S_star, (E_A * E_B) ≤
        ∑ j : Fin (3 ^ (n + 1)),
          (g ⟨(3 * j.val + 2) % 3 ^ (n + 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩) ^ (-q_exp / 2) *
          (g j) ^ (-q_exp / 2) := by
      calc ∑ j ∈ S_star, (E_A * E_B)
          = ∑ j ∈ S_star,
              (g ⟨(3 * j.val + 2) % 3 ^ (n + 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩) ^ (-q_exp / 2) *
              (g j) ^ (-q_exp / 2) := by
            refine Finset.sum_congr rfl fun j hj => ?_
            have hjm : j.val % 3 ^ n = j₀.val := (Finset.mem_filter.mp hj).2
            rw [hg_D3_eval j, hg_at_j0 j hjm]; simp only [hjm, ↓reduceIte]; rfl
        _ ≤ ∑ j : Fin (3 ^ (n + 1)), _ :=
            Finset.sum_le_univ_sum_of_nonneg fun j =>
              mul_nonneg (Real.rpow_nonneg (hg_pos_all _).le _) (Real.rpow_nonneg (hg_pos_all _).le _)
    rw [Finset.sum_const, nsmul_eq_mul, hSstar_card] at hsub
    have hm := mul_le_mul_of_nonneg_left hsub (show 0 ≤ 1 / (3 : ℝ) ^ (n + 1) by positivity)
    have hsimp : (1 / (3 : ℝ) ^ (n + 1)) * (3 * (E_A * E_B)) = (1 / (3 : ℝ) ^ n) * (E_A * E_B) := by
      rw [pow_succ']; field_simp [(by positivity : (3 : ℝ) ^ n ≠ 0)]
    linarith only [hm, hsimp]
  -- 2. Upper bounds on `haarMean (A_M ^ α)` and `haarMean (B_M ^ α)`:
  have hMA_le : haarMean (fun q => (klNegD1FactorA g q_exp q) ^ α) ≤
      ((2 : ℝ) ^ (α / 2) / (3 : ℝ) ^ n) * E_A ^ α := by
    unfold haarMean klNegD1FactorA
    have hrew : ∑ q : Fin (3 ^ (n + 1)),
        ((g ⟨(12 * q.val + 2) % 3 ^ (n + 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩) ^ (-q_exp / 2)) ^ α =
      ∑ j : Fin (3 ^ (n + 1)),
        ((g ⟨(3 * j.val + 2) % 3 ^ (n + 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩) ^ (-q_exp / 2)) ^ α := by
      simp_rw [h12_eq_34]
      exact sum_fin_affine_coprime_local 4 0 hcop4 (fun j =>
        ((g ⟨(3 * j.val + 2) % 3 ^ (n + 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩) ^ (-q_exp / 2)) ^ α)
    rw [hrew]
    have hpt : ∀ j : Fin (3 ^ (n + 1)),
        ((g ⟨(3 * j.val + 2) % 3 ^ (n + 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩) ^ (-q_exp / 2)) ^ α ≤
        (if j ∈ S_star then E_A ^ α else 0) + E_A ^ α * (δ_α / (3 : ℝ) ^ n) := by
      intro j
      rw [hg_D3_eval j]
      by_cases hj : j ∈ S_star
      · have hjm : j.val % 3 ^ n = j₀.val := (Finset.mem_filter.mp hj).2
        simp only [hj, hjm, ↓reduceIte]
        have : 0 ≤ E_A ^ α * (δ_α / (3 : ℝ) ^ n) := by positivity
        linarith only [this]
      · have hjm : j.val % 3 ^ n ≠ j₀.val := fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        simp only [hj, hjm, ↓reduceIte, zero_add]
        have hpos_sum : 0 < u4 + u3 := by linarith only [hu4_pos, hu3_pos]
        have hpos_eps : 0 < u4 + u3 * ε := by nlinarith only [hu4_pos, hu3_pos, hε0]
        rw [← Real.rpow_mul hpos_sum.le, show (-q_exp / 2) * α = -(α * q_exp / 2) by ring]
        have hEAα : E_A ^ α = (u4 + u3 * ε) ^ (-(α * q_exp / 2)) := by
          dsimp only [E_A]; rw [← Real.rpow_mul hpos_eps.le]; congr 1; ring
        have hfac : (u4 + u3) ^ (-(α * q_exp / 2)) = E_A ^ α * rA ^ (α * q_exp / 2) := by
          rw [hEAα]; dsimp only [rA]
          rw [Real.div_rpow hpos_eps.le hpos_sum.le,
              Real.rpow_neg hpos_eps.le, Real.rpow_neg hpos_sum.le]
          field_simp [(Real.rpow_pos_of_pos hpos_eps _).ne', (Real.rpow_pos_of_pos hpos_sum _).ne']
        rw [hfac]
        exact mul_le_mul_of_nonneg_left
          (le_trans (Real.rpow_le_rpow hrA_pos.le (le_max_left _ _) (by positivity)) hρ_tail)
          (Real.rpow_pos_of_pos hEA_pos _).le
    have hsum : ∑ j : Fin (3 ^ (n + 1)),
        ((g ⟨(3 * j.val + 2) % 3 ^ (n + 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩) ^ (-q_exp / 2)) ^ α ≤
        3 * (2 : ℝ) ^ (α / 2) * E_A ^ α := by
      calc ∑ j : Fin (3 ^ (n + 1)), _
          ≤ ∑ j : Fin (3 ^ (n + 1)), ((if j ∈ S_star then E_A ^ α else 0) + E_A ^ α * (δ_α / (3 : ℝ) ^ n)) :=
            Finset.sum_le_sum fun j _ => hpt j
        _ = 3 * E_A ^ α + (3 : ℝ) ^ (n + 1) * (E_A ^ α * (δ_α / (3 : ℝ) ^ n)) := by
            rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter,
                Finset.sum_const, nsmul_eq_mul, hSstar_card,
                Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                Nat.cast_pow, Nat.cast_ofNat]
        _ = 3 * (1 + δ_α) * E_A ^ α := by
            rw [pow_succ']; field_simp [(by positivity : (3 : ℝ) ^ n ≠ 0)]
        _ = 3 * (2 : ℝ) ^ (α / 2) * E_A ^ α := by rw [h1δ]
    have hm := mul_le_mul_of_nonneg_left hsum (show 0 ≤ 1 / (3 : ℝ) ^ (n + 1) by positivity)
    have hsimp : (1 / (3 : ℝ) ^ (n + 1)) * (3 * (2 : ℝ) ^ (α / 2) * E_A ^ α) =
        ((2 : ℝ) ^ (α / 2) / (3 : ℝ) ^ n) * E_A ^ α := by
      rw [pow_succ']; field_simp [(by positivity : (3 : ℝ) ^ n ≠ 0)]
    linarith only [hm, hsimp]
  have hMB_le : haarMean (fun q => (klNegD1FactorB g q_exp q) ^ α) ≤
      ((2 : ℝ) ^ (α / 2) / (3 : ℝ) ^ n) * E_B ^ α := by
    unfold haarMean klNegD1FactorB
    have hrew : ∑ q : Fin (3 ^ (n + 1)),
        ((g ⟨(4 * q.val) % 3 ^ (n + 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩) ^ (-q_exp / 2)) ^ α =
      ∑ j : Fin (3 ^ (n + 1)), ((g j) ^ (-q_exp / 2)) ^ α := by
      have h1 : ∀ q : Fin (3 ^ (n + 1)),
          ((g ⟨(4 * q.val) % 3 ^ (n + 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩) ^ (-q_exp / 2)) ^ α =
          ((g ⟨(4 * q.val + 0) % 3 ^ (n + 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩) ^ (-q_exp / 2)) ^ α := by
        intro q; simp only [add_zero]
      simp_rw [h1]
      exact sum_fin_affine_coprime_local 4 0 hcop4 (fun j => ((g j) ^ (-q_exp / 2)) ^ α)
    rw [hrew]
    have hpt : ∀ j : Fin (3 ^ (n + 1)),
        ((g j) ^ (-q_exp / 2)) ^ α ≤
        (if j ∈ S_star then E_B ^ α else 0) + E_B ^ α * (δ_α / (3 : ℝ) ^ n) := by
      intro j
      by_cases hj : j ∈ S_star
      · have hjm : j.val % 3 ^ n = j₀.val := (Finset.mem_filter.mp hj).2
        simp only [hj, ↓reduceIte]; rw [hg_at_j0 j hjm]
        have : 0 ≤ E_B ^ α * (δ_α / (3 : ℝ) ^ n) := by positivity
        linarith only [this]
      · have hjm : j.val % 3 ^ n ≠ j₀.val := fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        simp only [hj, ↓reduceIte, zero_add]
        rw [← Real.rpow_mul (hg_pos_all j).le, show (-q_exp / 2) * α = -(α * q_exp / 2) by ring]
        have hstep : (g j) ^ (-(α * q_exp / 2)) ≤ u4 ^ (-(α * q_exp / 2)) :=
          Real.rpow_le_rpow_of_nonpos hu4_pos (hg_outside_j0 j hjm) (by linarith only [mul_pos hα0 hq_pos])
        have hEBα : E_B ^ α = (u4 * ε) ^ (-(α * q_exp / 2)) := by
          dsimp only [E_B]; rw [← Real.rpow_mul (mul_pos hu4_pos hε0).le]; congr 1; ring
        have hfac : u4 ^ (-(α * q_exp / 2)) = E_B ^ α * ε ^ (α * q_exp / 2) := by
          rw [hEBα, Real.mul_rpow hu4_pos.le hε0.le, Real.rpow_neg hε0.le]
          field_simp [(Real.rpow_pos_of_pos hε0 _).ne']
        rw [hfac] at hstep
        exact le_trans hstep (mul_le_mul_of_nonneg_left
          (le_trans (Real.rpow_le_rpow hε0.le (le_max_right _ _) (by positivity)) hρ_tail)
          (Real.rpow_pos_of_pos hEB_pos _).le)
    have hsum : ∑ j : Fin (3 ^ (n + 1)), ((g j) ^ (-q_exp / 2)) ^ α ≤
        3 * (2 : ℝ) ^ (α / 2) * E_B ^ α := by
      calc ∑ j : Fin (3 ^ (n + 1)), _
          ≤ ∑ j : Fin (3 ^ (n + 1)), ((if j ∈ S_star then E_B ^ α else 0) + E_B ^ α * (δ_α / (3 : ℝ) ^ n)) :=
            Finset.sum_le_sum fun j _ => hpt j
        _ = 3 * E_B ^ α + (3 : ℝ) ^ (n + 1) * (E_B ^ α * (δ_α / (3 : ℝ) ^ n)) := by
            rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter,
                Finset.sum_const, nsmul_eq_mul, hSstar_card,
                Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                Nat.cast_pow, Nat.cast_ofNat]
        _ = 3 * (1 + δ_α) * E_B ^ α := by
            rw [pow_succ']; field_simp [(by positivity : (3 : ℝ) ^ n ≠ 0)]
        _ = 3 * (2 : ℝ) ^ (α / 2) * E_B ^ α := by rw [h1δ]
    have hm := mul_le_mul_of_nonneg_left hsum (show 0 ≤ 1 / (3 : ℝ) ^ (n + 1) by positivity)
    have hsimp : (1 / (3 : ℝ) ^ (n + 1)) * (3 * (2 : ℝ) ^ (α / 2) * E_B ^ α) =
        ((2 : ℝ) ^ (α / 2) / (3 : ℝ) ^ n) * E_B ^ α := by
      rw [pow_succ']; field_simp [(by positivity : (3 : ℝ) ^ n ≠ 0)]
    linarith only [hm, hsimp]
  -- 3. Combine and cancel `E_A * E_B` identically!
  have hMA_nn : 0 ≤ haarMean (fun q => (klNegD1FactorA g q_exp q) ^ α) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ =>
      Real.rpow_nonneg (Real.rpow_nonneg (hg_pos_all _).le _) _)
  have hMB_nn : 0 ≤ haarMean (fun q => (klNegD1FactorB g q_exp q) ^ α) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ =>
      Real.rpow_nonneg (Real.rpow_nonneg (hg_pos_all _).le _) _)
  have hprod_le := mul_le_mul (Real.rpow_le_rpow hMA_nn hMA_le (by positivity : 0 ≤ 1 / α))
    (Real.rpow_le_rpow hMB_nn hMB_le (by positivity : 0 ≤ 1 / α))
    (Real.rpow_nonneg hMB_nn _) (by positivity)
  have hsimp_rpow : ∀ E : ℝ, 0 < E →
      (((2 : ℝ) ^ (α / 2) / (3 : ℝ) ^ n) * E ^ α) ^ (1 / α) =
        (2 : ℝ) ^ ((1 : ℝ) / 2) * ((3 : ℝ) ^ n) ^ (-(1 / α)) * E := by
    intro E hE
    rw [Real.mul_rpow (by positivity) (Real.rpow_pos_of_pos hE _).le,
        Real.div_rpow (by positivity) (by positivity),
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        show (α / 2) * (1 / α) = (1 : ℝ) / 2 by field_simp [hα0.ne'],
        ← Real.rpow_mul hE.le, mul_one_div_cancel hα0.ne', Real.rpow_one,
        div_eq_mul_inv, ← Real.rpow_neg (by positivity : (0 : ℝ) ≤ (3 : ℝ) ^ n)]
  rw [hsimp_rpow E_A hEA_pos, hsimp_rpow E_B hEB_pos] at hprod_le
  have hprod_eq :
      ((2 : ℝ) ^ ((1 : ℝ) / 2) * ((3 : ℝ) ^ n) ^ (-(1 / α)) * E_A) *
      ((2 : ℝ) ^ ((1 : ℝ) / 2) * ((3 : ℝ) ^ n) ^ (-(1 / α)) * E_B) =
      2 * ((3 : ℝ) ^ n) ^ (-(2 / α)) * (E_A * E_B) := by
    have h2 : (2 : ℝ) ^ ((1 : ℝ) / 2) * (2 : ℝ) ^ ((1 : ℝ) / 2) = 2 := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; norm_num
    have h3 : ((3 : ℝ) ^ n) ^ (-(1 / α)) * ((3 : ℝ) ^ n) ^ (-(1 / α)) = ((3 : ℝ) ^ n) ^ (-(2 / α)) := by
      rw [← Real.rpow_add (by positivity : (0 : ℝ) < (3 : ℝ) ^ n)]; congr 1; ring
    calc ((2 : ℝ) ^ ((1 : ℝ) / 2) * ((3 : ℝ) ^ n) ^ (-(1 / α)) * E_A) *
            ((2 : ℝ) ^ ((1 : ℝ) / 2) * ((3 : ℝ) ^ n) ^ (-(1 / α)) * E_B)
        = ((2 : ℝ) ^ ((1 : ℝ) / 2) * (2 : ℝ) ^ ((1 : ℝ) / 2)) *
            (((3 : ℝ) ^ n) ^ (-(1 / α)) * ((3 : ℝ) ^ n) ^ (-(1 / α))) * (E_A * E_B) := by ring
      _ = 2 * ((3 : ℝ) ^ n) ^ (-(2 / α)) * (E_A * E_B) := by rw [h2, h3]
  rw [hprod_eq] at hprod_le
  have hmul := mul_le_mul_of_nonneg_left hprod_le (show 0 ≤ (1 / 2 : ℝ) * ((3 : ℝ) ^ n) ^ (2 / α - 1) by positivity)
  have hcollapse :
      (1 / 2 : ℝ) * ((3 : ℝ) ^ n) ^ (2 / α - 1) * (2 * ((3 : ℝ) ^ n) ^ (-(2 / α)) * (E_A * E_B)) =
      (1 / (3 : ℝ) ^ n) * (E_A * E_B) := by
    have h3 : ((3 : ℝ) ^ n) ^ (2 / α - 1) * ((3 : ℝ) ^ n) ^ (-(2 / α)) = 1 / (3 : ℝ) ^ n := by
      rw [← Real.rpow_add (by positivity : (0 : ℝ) < (3 : ℝ) ^ n),
          show (2 / α - 1) + -(2 / α) = -1 by ring, Real.rpow_neg_one, one_div]
    calc (1 / 2 : ℝ) * ((3 : ℝ) ^ n) ^ (2 / α - 1) * (2 * ((3 : ℝ) ^ n) ^ (-(2 / α)) * (E_A * E_B))
        = (((3 : ℝ) ^ n) ^ (2 / α - 1) * ((3 : ℝ) ^ n) ^ (-(2 / α))) * (E_A * E_B) := by ring
      _ = (1 / (3 : ℝ) ^ n) * (E_A * E_B) := by rw [h3]
  linarith only [hmul, hcollapse, hlhs_ge]

private theorem exists_pow_three_rpow_gt {c e B : ℝ} (hc : 0 < c) (he : 0 < e) :
    ∃ N_min : ℕ, ∀ n : ℕ, N_min ≤ n → B < c * ((3 : ℝ) ^ n) ^ e := by
  set M : ℝ := max 1 ((|B| + 1) / c)
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hbase_gt1 : (1 : ℝ) < (3 : ℝ) ^ e := Real.one_lt_rpow (by norm_num) he
  set δ : ℝ := (3 : ℝ) ^ e - 1
  have hδ_pos : 0 < δ := by linarith only [hbase_gt1]
  obtain ⟨N_min, hN_min⟩ := exists_nat_gt (M / δ)
  refine ⟨N_min, fun n hn => ?_⟩
  have hn_real : M / δ < (n : ℝ) := lt_of_lt_of_le hN_min (Nat.cast_le.mpr hn)
  have hbern : 1 + (n : ℝ) * δ ≤ (1 + δ) ^ n := by
    have h1 := one_add_mul_le_pow (by linarith only [hδ_pos] : (-2 : ℝ) ≤ δ) n
    exact h1
  have hpow_eq : ((3 : ℝ) ^ n) ^ e = (1 + δ) ^ n := by
    rw [show (1 + δ : ℝ) = (3 : ℝ) ^ e by dsimp only [δ]; ring,
        ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3),
        ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
    congr 1; ring
  have hM_lt : M < ((3 : ℝ) ^ n) ^ e := by
    rw [hpow_eq]
    have hmul : M < (n : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp hn_real
    linarith only [hmul, hbern]
  have hB_le : B < c * M := by
    have h1 : (|B| + 1) / c ≤ M := le_max_right _ _
    have h2 : |B| + 1 ≤ M * c := (div_le_iff₀ hc).mp h1
    have h3 := le_abs_self B
    linarith only [h2, h3]
  have hcm := mul_lt_mul_of_pos_left hM_lt hc
  linarith only [hB_le, hcm]

/-- **6th Exact Unconditional Wall-1 Barrier — Master Simultaneous Multi-Step Refutation of Both
`C_α` and `M_α` Cones (`∀ m ≥ 1, ∀ α ∈ [1, 2)`)**:
for EVERY `m ≥ 1`, EVERY `lam > 0`, EVERY `α ∈ [1, 2)` (INCLUDING `α = 1`!), and EVERY target
blowup threshold `B : ℝ`, there exist a level `n₀ : ℕ` and a strictly positive function
`f : Fin (3^n₀) → ℝ` lying simultaneously in BOTH `C_1` (`InLaplaceConeAlpha lam 1 f`, hence
`C_{α'}` for EVERY `α' ≥ 1`) AND `M_1` (`InNegMomentConeAlpha 1 f`, hence `M_{α'}` for EVERY
`α' ≥ 1`), whose `m`-step normalized transfer image `g := klNormStepIter lam m f` SIMULTANEOUSLY
violates BOTH `H_α^{(D1)}(g, t) > B` (for some `t > 0`) AND `M_α^{(D1)}(g, q) > B` (for some
`q > 0`; in fact `q = 1` for all `m ≥ 2`)! -/
theorem klNormStepIter_refutes_C_alpha_and_M_alpha_simultaneous {m : ℕ} (hm : 1 ≤ m)
    {lam α : ℝ} (hlam : 0 < lam) (hα1 : 1 ≤ α) (hα2 : α < 2) (B : ℝ) :
    ∃ (n₀ : ℕ) (f : Fin (3 ^ n₀) → ℝ),
      (∀ x, 0 < f x) ∧
      InLaplaceConeAlpha lam 1 f ∧
      InNegMomentConeAlpha 1 f ∧
      (∀ α' : ℝ, 1 ≤ α' → InLaplaceConeAlpha lam α' f ∧ InNegMomentConeAlpha α' f) ∧
      let g := klNormStepIter lam m f
      (∃ t : ℝ, 0 < t ∧
        B * ((haarMean (fun q => (klStepD1FactorA lam g t q) ^ α)) ^ (1 / α) *
             (haarMean (fun q => (klStepD1FactorB lam g t q) ^ α)) ^ (1 / α)) <
        haarMean (fun q => klStepD1FactorA lam g t q * klStepD1FactorB lam g t q)) ∧
      (∃ q_exp : ℝ, 0 < q_exp ∧
        B * ((haarMean (fun q => (klNegD1FactorA g q_exp q) ^ α)) ^ (1 / α) *
             (haarMean (fun q => (klNegD1FactorB g q_exp q) ^ α)) ^ (1 / α)) <
        haarMean (fun q => klNegD1FactorA g q_exp q * klNegD1FactorB g q_exp q)) := by
  have hα0 : 0 < α := by linarith only [hα1]
  have hexp_pos : 0 < 2 / α - 1 := by
    rw [sub_pos, one_lt_div hα0]; exact hα2
  have hdenom_pos : ∀ {n : ℕ} (A B_fn : Fin (3 ^ n) → ℝ), (∀ q, 0 < A q) → (∀ q, 0 < B_fn q) →
      0 < (haarMean (fun q => (A q) ^ α)) ^ (1 / α) * (haarMean (fun q => (B_fn q) ^ α)) ^ (1 / α) := by
    intro n A B_fn hA hB
    have hmean_pos : ∀ F : Fin (3 ^ n) → ℝ, (∀ q, 0 < F q) → 0 < haarMean (fun q => (F q) ^ α) := by
      intro F hF
      unfold haarMean
      refine mul_pos (by positivity) ?_
      have h0 : Fin (3 ^ n) := ⟨0, Nat.pow_pos (by decide)⟩
      exact lt_of_lt_of_le (Real.rpow_pos_of_pos (hF h0) _)
        (Finset.single_le_sum (fun q _ => Real.rpow_nonneg (hF q).le _) (Finset.mem_univ h0))
    exact mul_pos (Real.rpow_pos_of_pos (hmean_pos A hA) _) (Real.rpow_pos_of_pos (hmean_pos B_fn hB) _)
  rcases eq_or_lt_of_le hm with rfl | hm2
  · -- Case `m = 1`: `singlePointSpike n₀ (1/2)`!
    obtain ⟨N_min, hN_min⟩ := exists_pow_three_rpow_gt (c := 1 / 2) (e := 2 / α - 1) (B := B)
      (by norm_num) hexp_pos
    set n₀ : ℕ := max 1 N_min
    have hn₀1 : 1 ≤ n₀ := le_max_left _ _
    have hB_lt : B < (1 / 2 : ℝ) * ((3 : ℝ) ^ n₀) ^ (2 / α - 1) := hN_min n₀ (le_max_right _ _)
    set f : Fin (3 ^ n₀) → ℝ := singlePointSpike n₀ (1 / 2)
    have hf_pos : ∀ x, 0 < f x := fun x => by dsimp only [f, singlePointSpike]; split_ifs <;> norm_num
    have hC1 : InLaplaceConeAlpha lam 1 f := fun t _ => by
      have h := singlePointSpike_exact_H1_and_Halpha (lam := lam) (ε := 1 / 2) (t := t) (α := 1) hn₀1 le_rfl
      exact ⟨h.2.2.1, h.2.2.2⟩
    have hM1_and := klNormStep_singlePointSpike_negMoment_blowup (lam := lam) (ε := 1 / 2) (α := α)
      hlam hn₀1 (by norm_num) (by norm_num) hα0 hα2
    have hM1 : InNegMomentConeAlpha 1 f := hM1_and.1
    have hL_blow := klNormStep_singlePointSpike_refutes_alpha_lt_two (lam := lam) (ε := 1 / 2) (α := α)
      hlam hn₀1 (by norm_num) (by norm_num) hα0 hα2
    refine ⟨n₀, f, hf_pos, hC1, hM1, fun α' hα' =>
      ⟨inLaplaceConeAlpha_of_one hC1 hα', inNegMomentConeAlpha_of_one (fun x => (hf_pos x).le) hM1 hα'⟩,
      ?_, ?_⟩
    · rcases hL_blow with ⟨t, ht, hle⟩
      refine ⟨t, ht, lt_of_lt_of_le ?_ hle⟩
      exact mul_lt_mul_of_pos_right hB_lt (hdenom_pos _ _ (fun _ => Real.exp_pos _) (fun _ => Real.exp_pos _))
    · rcases hM1_and.2 with ⟨q_exp, hq, hle⟩
      refine ⟨q_exp, hq, lt_of_lt_of_le ?_ hle⟩
      have hg_pos : ∀ i : Fin (3 ^ (n₀ + 1)), 0 < klNormStepIter lam 1 f i := fun i => by
        rcases klAncSet_nonempty 1 n₀ i with ⟨a, ha⟩
        have hge := klNormStepIter_ge_of_exists_anc_ge (B := 1 / 2) hlam 1 (fun x => (hf_pos x).le) i
          ⟨a, ha, by dsimp only [f, singlePointSpike]; split_ifs <;> norm_num⟩
        exact lt_of_lt_of_le (mul_pos (pow_pos (klStepMinWeight_pos hlam) 1) (by norm_num)) hge
      exact mul_lt_mul_of_pos_right hB_lt (hdenom_pos _ _
        (fun _ => Real.rpow_pos_of_pos (hg_pos _) _) (fun _ => Real.rpow_pos_of_pos (hg_pos _) _))
  · -- Case `m ≥ 2` (`m = k + 2`): greedy balanced `dilutedSpike T D ε`!
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
    set cL : ℝ := 1 / (2 * (6 * (10 : ℝ) ^ (k + 2) + 3) ^ (2 / α))
    set cM : ℝ := (klStepMinWeight lam / klStepMaxWeight lam) ^ (k + 2) /
      (6 * (10 : ℝ) ^ (k + 2) + 3) ^ (2 / α)
    have hcL_pos : 0 < cL := by positivity
    have hcM_pos : 0 < cM := div_pos (pow_pos (div_pos (klStepMinWeight_pos hlam) (klStepMaxWeight_pos hlam)) _)
      (by positivity)
    set c_min : ℝ := min cL cM
    have hcmin_pos : 0 < c_min := lt_min hcL_pos hcM_pos
    obtain ⟨N_min, hN_min⟩ := exists_pow_three_rpow_gt (c := c_min) (e := 2 / α - 1) (B := B)
      hcmin_pos hexp_pos
    rcases exists_level_for_target_dilution (k + 2) N_min with
      ⟨n₀, hn₀2, hn₀N, D, hD, r, hr_sq, hDcard, hD1, hD2⟩
    set T := klAncSet (k + 2) n₀ (targetCollisionPair (k + 2) n₀ (by omega))
    rcases klNormStepIter_dilutedSpike_simultaneous_blowup k hn₀2 hD hlam hα0 hα2 with
      ⟨ε, hε0, hε1, ⟨t, ht, hL_le⟩, hM_le⟩
    set f : Fin (3 ^ n₀) → ℝ := dilutedSpike T D ε
    obtain ⟨hf_pos, hC1, hM1⟩ := dilutedSpike_mem_C1_and_M1 (by omega) hD hr_sq hDcard hD1 hD2 hlam hε0 hε1
    have hN_gt : B < c_min * ((3 : ℝ) ^ (n₀ + (k + 2))) ^ (2 / α - 1) := hN_min (n₀ + (k + 2)) (by omega)
    have hBL_lt : B < cL * ((3 : ℝ) ^ (n₀ + (k + 2))) ^ (2 / α - 1) :=
      lt_of_lt_of_le hN_gt (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))
    have hBM_lt : B < cM * ((3 : ℝ) ^ (n₀ + (k + 2))) ^ (2 / α - 1) :=
      lt_of_lt_of_le hN_gt (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity))
    have hg_pos : ∀ i : Fin (3 ^ (n₀ + (k + 2))), 0 < klNormStepIter lam (k + 2) f i := fun i => by
      rcases klAncSet_nonempty (k + 2) n₀ i with ⟨a, ha⟩
      have hge := klNormStepIter_ge_of_exists_anc_ge (B := ε) hlam (k + 2) (fun x => (hf_pos x).le) i
        ⟨a, ha, by dsimp only [f, dilutedSpike]; split_ifs <;> linarith only [hε1]⟩
      exact lt_of_lt_of_le (mul_pos (pow_pos (klStepMinWeight_pos hlam) (k + 2)) hε0) hge
    refine ⟨n₀, f, hf_pos, hC1, hM1, fun α' hα' =>
      ⟨inLaplaceConeAlpha_of_one hC1 hα', inNegMomentConeAlpha_of_one (fun x => (hf_pos x).le) hM1 hα'⟩,
      ?_, ?_⟩
    · refine ⟨t, ht, lt_of_lt_of_le ?_ hL_le⟩
      exact mul_lt_mul_of_pos_right hBL_lt (hdenom_pos _ _ (fun _ => Real.exp_pos _) (fun _ => Real.exp_pos _))
    · refine ⟨1, zero_lt_one, lt_of_lt_of_le ?_ hM_le⟩
      exact mul_lt_mul_of_pos_right hBM_lt (hdenom_pos _ _
        (fun _ => Real.rpow_pos_of_pos (hg_pos _) _) (fun _ => Real.rpow_pos_of_pos (hg_pos _) _))

/-- **Standalone Corollary A — Complete Multi-Step Refutation of Laplace `C_α` Cone Preservation**:
for EVERY `m ≥ 1`, EVERY `lam > 0`, EVERY `α ∈ [1, 2)`, and EVERY `B : ℝ`, there exist `n₀` and
strictly positive `f ∈ C_α` (in fact `f ∈ C_1`) whose `m`-step image `klNormStepIter lam m f`
violates `H_α^{(D1)} > B`! -/
theorem klNormStepIter_refutes_C_alpha_cone {m : ℕ} (hm : 1 ≤ m)
    {lam α : ℝ} (hlam : 0 < lam) (hα1 : 1 ≤ α) (hα2 : α < 2) (B : ℝ) :
    ∃ (n₀ : ℕ) (f : Fin (3 ^ n₀) → ℝ),
      (∀ x, 0 < f x) ∧
      InLaplaceConeAlpha lam α f ∧
      let g := klNormStepIter lam m f
      ∃ t : ℝ, 0 < t ∧
        B * ((haarMean (fun q => (klStepD1FactorA lam g t q) ^ α)) ^ (1 / α) *
             (haarMean (fun q => (klStepD1FactorB lam g t q) ^ α)) ^ (1 / α)) <
        haarMean (fun q => klStepD1FactorA lam g t q * klStepD1FactorB lam g t q) := by
  obtain ⟨n₀, f, hf_pos, _, _, hall, hL, _⟩ :=
    klNormStepIter_refutes_C_alpha_and_M_alpha_simultaneous hm hlam hα1 hα2 B
  exact ⟨n₀, f, hf_pos, (hall α hα1).1, hL⟩

/-- **Standalone Corollary B — Complete Multi-Step Refutation of Negative-Moment `M_α` Cone Preservation**:
for EVERY `m ≥ 1`, EVERY `lam > 0`, EVERY `α ∈ [1, 2)`, and EVERY `B : ℝ`, there exist `n₀` and
strictly positive `f ∈ M_α` (in fact `f ∈ M_1`) whose `m`-step image `klNormStepIter lam m f`
violates `M_α^{(D1)} > B`! -/
theorem klNormStepIter_refutes_M_alpha_cone {m : ℕ} (hm : 1 ≤ m)
    {lam α : ℝ} (hlam : 0 < lam) (hα1 : 1 ≤ α) (hα2 : α < 2) (B : ℝ) :
    ∃ (n₀ : ℕ) (f : Fin (3 ^ n₀) → ℝ),
      (∀ x, 0 < f x) ∧
      InNegMomentConeAlpha α f ∧
      let g := klNormStepIter lam m f
      ∃ q_exp : ℝ, 0 < q_exp ∧
        B * ((haarMean (fun q => (klNegD1FactorA g q_exp q) ^ α)) ^ (1 / α) *
             (haarMean (fun q => (klNegD1FactorB g q_exp q) ^ α)) ^ (1 / α)) <
        haarMean (fun q => klNegD1FactorA g q_exp q * klNegD1FactorB g q_exp q) := by
  obtain ⟨n₀, f, hf_pos, _, _, hall, _, hM⟩ :=
    klNormStepIter_refutes_C_alpha_and_M_alpha_simultaneous hm hlam hα1 hα2 B
  exact ⟨n₀, f, hf_pos, (hall α hα1).2, hM⟩

end DilutedPreimageConeBarriers
