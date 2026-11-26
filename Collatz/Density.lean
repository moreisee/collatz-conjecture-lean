module

public import Collatz.Terras

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Korec (1994) Power-Law Descent and Arbitrary-Contraction Natural-Density-1 Theorems

This file proves:

1. **Pure-`ℕ` General Telescoping Product Bound** (`comp_telescoping_bound`):
   if `∀ i < k, L ≤ compIter i n`, then
   `2^k * L^(compOddCount k n) * compIter k n ≤ (3 * L + 1)^(compOddCount k n) * n`.
2. **Natural Density 1 (`HasNatDensityOne`)** and its equivalence with
   `Filter.Tendsto (fun N => (((Finset.Icc 1 N).filter P).card : ℝ) / N) Filter.atTop (nhds 1)`.
3. **Korec's Power-Law Descent Density-1 Theorem (1994)** (`korec_density_one`,
   `korec_density_tendsto_one`):
   for all `p > 0, q > 0` with `3^q < 4^p`, the set `{n | ∃ k, (compIter k n)^q < n^p}` has
   natural asymptotic density `1`.
4. **Concrete Corollaries**:
   - `korec_four_fifths_density_one` / `korec_four_fifths_tendsto_one`:
     natural density `1` of `{n | ∃ k, (compIter k n)^5 < n^4}`.
   - `terras_arbitrary_contraction_density_one` / `terras_arbitrary_contraction_tendsto_one`:
     for every `C > 0`, natural density `1` of `{n | ∃ k, C * compIter k n < n}`.
-/

@[expose] public section

/-!
## 1. Pure-`ℕ` General Telescoping Product Bound
-/

section TelescopingBound

/-- Right-stepping recurrence for `compOddCount`. -/
theorem compOddCount_succ_right (k n : ℕ) :
    compOddCount (k + 1) n = compOddCount k n + if compIter k n % 2 = 0 then 0 else 1 := by
  induction k generalizing n with
  | zero =>
    simp only [compOddCount, compIter_zero, add_zero, zero_add]
    split <;> simp_all
  | succ k ih =>
    conv_lhs => rw [compOddCount]
    rw [compIter_succ, ih (compStep n)]
    conv_rhs => rw [compOddCount]
    omega

/-- **Pure-`ℕ` General Telescoping Product Bound**:
whenever every intermediate iterate `compIter i n` (`i < k`) is at least `L`,
`2^k * L^(compOddCount k n) * compIter k n ≤ (3 * L + 1)^(compOddCount k n) * n`. -/
theorem comp_telescoping_bound (k n L : ℕ) (hL : ∀ i < k, L ≤ compIter i n) :
    2 ^ k * L ^ compOddCount k n * compIter k n ≤ (3 * L + 1) ^ compOddCount k n * n := by
  induction k with
  | zero =>
    simp [compOddCount]
  | succ k ih =>
    have hih := ih (fun i hi => hL i (Nat.lt_succ_of_lt hi))
    have hkL : L ≤ compIter k n := hL k (Nat.lt_succ_self k)
    rw [compOddCount_succ_right, compIter_succ']
    by_cases heven : compIter k n % 2 = 0
    · simp only [heven, ↓reduceIte, add_zero]
      have h2 : 2 * compStep (compIter k n) = compIter k n := by
        rw [compStep_even heven]
        omega
      calc
        2 ^ (k + 1) * L ^ compOddCount k n * compStep (compIter k n)
            = 2 ^ k * L ^ compOddCount k n * (2 * compStep (compIter k n)) := by ring
        _ = 2 ^ k * L ^ compOddCount k n * compIter k n := by rw [h2]
        _ ≤ (3 * L + 1) ^ compOddCount k n * n := hih
    · have hodd : compIter k n % 2 = 1 := by omega
      simp only [heven, ↓reduceIte]
      have h2 : 2 * compStep (compIter k n) = 3 * compIter k n + 1 := by
        rw [compStep_odd hodd]
        omega
      have hstep : L * (3 * compIter k n + 1) ≤ (3 * L + 1) * compIter k n := by nlinarith
      calc
        2 ^ (k + 1) * L ^ (compOddCount k n + 1) * compStep (compIter k n)
            = 2 ^ k * L ^ compOddCount k n * (L * (2 * compStep (compIter k n))) := by ring
        _ = 2 ^ k * L ^ compOddCount k n * (L * (3 * compIter k n + 1)) := by rw [h2]
        _ ≤ 2 ^ k * L ^ compOddCount k n * ((3 * L + 1) * compIter k n) :=
            Nat.mul_le_mul_left _ hstep
        _ = (3 * L + 1) * (2 ^ k * L ^ compOddCount k n * compIter k n) := by ring
        _ ≤ (3 * L + 1) * ((3 * L + 1) ^ compOddCount k n * n) :=
            Nat.mul_le_mul_left _ hih
        _ = (3 * L + 1) ^ (compOddCount k n + 1) * n := by ring

end TelescopingBound

/-!
## 2. Elementary Pure-`ℕ` Bounds (Chebyshev Tail, Bernoulli, Exponential Growth)
-/

section ElementaryBounds

/-- General Chebyshev tail bound on `Fin (2^k)` for `compOddCount`:
for every `k > 0` and `A > 0`, at most `(A^2 / k) * 2^k` residues satisfy
`2 * A * compOddCount k r > (A + 1) * k`. -/
theorem card_bad_residues_le (k A : ℕ) (hk : 0 < k) (hA : 0 < A) :
    ((Finset.univ : Finset (Fin (2 ^ k))).filter
      (fun r => (A + 1) * k < 2 * A * compOddCount k r.1)).card * k ≤ A ^ 2 * 2 ^ k := by
  let S := (Finset.univ : Finset (Fin (2 ^ k))).filter
    (fun r => (A + 1) * k < 2 * A * compOddCount k r.1)
  have hcard_eq :
      S.card =
        ∑ m ∈ (Finset.range (k + 1)).filter (fun m => (A + 1) * k < 2 * A * m), Nat.choose k m := by
    have hbi :
        S = ((Finset.range (k + 1)).filter (fun m => (A + 1) * k < 2 * A * m)).biUnion
          (fun m => (Finset.univ : Finset (Fin (2 ^ k))).filter (fun r => compOddCount k r.1 = m)) := by
      ext r
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_range]
      constructor
      · intro hr
        exact ⟨compOddCount k r.1, ⟨Nat.lt_succ_of_le (compOddCount_le k r.1), hr⟩, rfl⟩
      · rintro ⟨m, ⟨_, hm⟩, rfl⟩
        exact hm
    rw [hbi, Finset.card_biUnion]
    · apply Finset.sum_congr rfl
      intro m _
      exact card_compOddCount_eq k m
    · intro m₁ _ m₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro r hr₁ hr₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr₁ hr₂
      exact hne (hr₁.symm.trans hr₂)
  have hZ : ((k : ℤ) ^ 2) * (S.card : ℤ) ≤ (A : ℤ) ^ 2 * ((k : ℤ) * (2 : ℤ) ^ k) := by
    rw [hcard_eq, Nat.cast_sum, Finset.mul_sum]
    calc
      ∑ m ∈ (Finset.range (k + 1)).filter (fun m => (A + 1) * k < 2 * A * m),
          (k : ℤ) ^ 2 * (Nat.choose k m : ℤ)
          ≤ ∑ m ∈ (Finset.range (k + 1)).filter (fun m => (A + 1) * k < 2 * A * m),
              (A : ℤ) ^ 2 * (2 * (m : ℤ) - (k : ℤ)) ^ 2 * (Nat.choose k m : ℤ) := by
            apply Finset.sum_le_sum
            intro m hm
            have hlt : (A + 1) * k < 2 * A * m := (Finset.mem_filter.mp hm).2
            have hlin : (k : ℤ) ≤ (A : ℤ) * (2 * (m : ℤ) - (k : ℤ)) := by
              have hltZ : (((A + 1) * k : ℕ) : ℤ) < ((2 * A * m : ℕ) : ℤ) := by
                exact_mod_cast hlt
              push_cast at hltZ
              linarith
            have hsq : (k : ℤ) ^ 2 ≤ (A : ℤ) ^ 2 * (2 * (m : ℤ) - (k : ℤ)) ^ 2 := by
              have hk0 : (0 : ℤ) ≤ (k : ℤ) := Nat.cast_nonneg k
              nlinarith
            exact mul_le_mul_of_nonneg_right hsq (Nat.cast_nonneg _)
      _ ≤ ∑ m ∈ Finset.range (k + 1),
            (A : ℤ) ^ 2 * (2 * (m : ℤ) - (k : ℤ)) ^ 2 * (Nat.choose k m : ℤ) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            intro m _ _
            positivity
      _ = (A : ℤ) ^ 2 * ∑ m ∈ Finset.range (k + 1),
            (2 * (m : ℤ) - (k : ℤ)) ^ 2 * (Nat.choose k m : ℤ) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro m _
            ring
      _ = (A : ℤ) ^ 2 * ((k : ℤ) * (2 : ℤ) ^ k) := by rw [sum_sq_sub_choose]
  have hN : k * (S.card * k) ≤ k * (A ^ 2 * 2 ^ k) := by
    have hZ' : ((k * (S.card * k) : ℕ) : ℤ) ≤ ((k * (A ^ 2 * 2 ^ k) : ℕ) : ℤ) := by
      push_cast
      linarith
    exact Int.ofNat_le.mp hZ'
  exact Nat.le_of_mul_le_mul_left hN hk

/-- Counting integers in `Finset.Icc 1 N` whose residue mod `d` lies in a set `B`. -/
theorem card_filter_mod_le (N d : ℕ) (hd : 0 < d) (B : Finset (Fin d)) :
    ((Finset.Icc 1 N).filter (fun n => ⟨n % d, Nat.mod_lt n hd⟩ ∈ B)).card ≤
      B.card * (N / d + 1) := by
  have hsub :
      (Finset.Icc 1 N).filter (fun n => ⟨n % d, Nat.mod_lt n hd⟩ ∈ B) ⊆
        B.biUnion (fun r => (Finset.Icc 1 N).filter (fun n => n % d = r.1)) := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn
    refine Finset.mem_biUnion.mpr ⟨⟨n % d, Nat.mod_lt n hd⟩, hn.2, ?_⟩
    simp [hn.1.1, hn.1.2]
  have hfiber : ∀ r : Fin d, ((Finset.Icc 1 N).filter (fun n => n % d = r.1)).card ≤ N / d + 1 := by
    intro r
    have hle :
        ((Finset.Icc 1 N).filter (fun n => n % d = r.1)).card ≤ (Finset.range (N / d + 1)).card := by
      apply Finset.card_le_card_of_injOn (fun n => n / d)
      · intro n hn
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hn
        exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hn.1.2)))
      · intro a ha b hb hdiv
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at ha hb
        dsimp only at hdiv
        have h1 := Nat.div_add_mod a d
        have h2 := Nat.div_add_mod b d
        rw [hdiv, ha.2, ← hb.2] at h1
        omega
    simpa using hle
  calc
    ((Finset.Icc 1 N).filter (fun n => ⟨n % d, Nat.mod_lt n hd⟩ ∈ B)).card
        ≤ (B.biUnion (fun r => (Finset.Icc 1 N).filter (fun n => n % d = r.1))).card :=
          Finset.card_le_card hsub
    _ ≤ ∑ r ∈ B, ((Finset.Icc 1 N).filter (fun n => n % d = r.1)).card :=
          Finset.card_biUnion_le
    _ ≤ ∑ _r ∈ B, (N / d + 1) := Finset.sum_le_sum fun r _ => hfiber r
    _ = B.card * (N / d + 1) := by simp [Finset.sum_const, smul_eq_mul]

/-- Pure-`ℕ` Bernoulli inequality helper: `(x + 1)^m * (x + 1 - m) ≤ x^m * (x + 1)` for `m ≤ x + 1`. -/
theorem bernoulli_nat_aux (x m : ℕ) (h : m ≤ x + 1) :
    (x + 1) ^ m * (x + 1 - m) ≤ x ^ m * (x + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hle : m ≤ x := by omega
    have hstep : (x + 1) * (x - m) ≤ x * (x + 1 - m) := by
      have h1 : x + 1 - m = (x - m) + 1 := by omega
      have h2 : x - m ≤ x := Nat.sub_le x m
      rw [h1]
      nlinarith
    have hih := ih (by omega)
    calc
      (x + 1) ^ (m + 1) * (x + 1 - (m + 1))
          = (x + 1) ^ m * ((x + 1) * (x - m)) := by
            rw [Nat.add_sub_add_right]
            ring
      _ ≤ (x + 1) ^ m * (x * (x + 1 - m)) := Nat.mul_le_mul_left _ hstep
      _ = x * ((x + 1) ^ m * (x + 1 - m)) := by ring
      _ ≤ x * (x ^ m * (x + 1)) := Nat.mul_le_mul_left _ hih
      _ = x ^ (m + 1) * (x + 1) := by ring

/-- Pure-`ℕ` multiplicative error bound: `(3 * L + 1)^m ≤ 2 * (3 * L)^m` whenever `m ≤ L`. -/
theorem three_mul_add_one_pow_le {L m : ℕ} (h : m ≤ L) :
    (3 * L + 1) ^ m ≤ 2 * (3 * L) ^ m := by
  have hb := bernoulli_nat_aux (3 * L) m (by omega)
  have h2 : 3 * L + 1 ≤ 2 * (3 * L + 1 - m) := by omega
  have hmul : (3 * L + 1) ^ m * (3 * L + 1) ≤ (2 * (3 * L) ^ m) * (3 * L + 1) := by
    calc
      (3 * L + 1) ^ m * (3 * L + 1)
          ≤ (3 * L + 1) ^ m * (2 * (3 * L + 1 - m)) := Nat.mul_le_mul_left _ h2
      _ = 2 * ((3 * L + 1) ^ m * (3 * L + 1 - m)) := by ring
      _ ≤ 2 * ((3 * L) ^ m * (3 * L + 1)) := Nat.mul_le_mul_left _ hb
      _ = (2 * (3 * L) ^ m) * (3 * L + 1) := by ring
  exact Nat.le_of_mul_le_mul_right hmul (by omega)

private theorem add_one_pow_ge_linear (a k : ℕ) : (a + k) * a ^ k ≤ a * (a + 1) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      (a + (k + 1)) * a ^ (k + 1)
          = (a ^ 2 + a * k + a) * a ^ k := by ring
      _ ≤ (a ^ 2 + a * k + a + k) * a ^ k := Nat.mul_le_mul_right _ (by omega)
      _ = (a + 1) * ((a + k) * a ^ k) := by ring
      _ ≤ (a + 1) * (a * (a + 1) ^ k) := Nat.mul_le_mul_left _ ih
      _ = a * (a + 1) ^ (k + 1) := by ring

/-- Pure-`ℕ` exponential domination: if `a < b`, then for every constant `C` there exists `r₀`
such that `C * a^r < b^r` for all `r ≥ r₀`. -/
theorem exists_pow_gt_mul_pow {a b : ℕ} (h : a < b) (C : ℕ) :
    ∃ r₀ : ℕ, ∀ r ≥ r₀, C * a ^ r < b ^ r := by
  cases a with
  | zero =>
    refine ⟨1, fun r hr => ?_⟩
    have hr0 : r ≠ 0 := by omega
    rw [Nat.zero_pow (by omega), mul_zero]
    exact Nat.pow_pos (by omega)
  | succ a' =>
    let a := a' + 1
    have ha_pos : 0 < a := Nat.succ_pos a'
    have h2a : 2 * a ^ a ≤ (a + 1) ^ a := by
      have hlin := add_one_pow_ge_linear a a
      have hmul : a * (2 * a ^ a) ≤ a * (a + 1) ^ a := by
        calc
          a * (2 * a ^ a) = (a + a) * a ^ a := by ring
          _ ≤ a * (a + 1) ^ a := hlin
      exact Nat.le_of_mul_le_mul_left hmul ha_pos
    have hbase : C * a ^ (a * C) < b ^ (a * C) := by
      have hltC : C < 2 ^ C := Nat.lt_two_pow_self
      have ha_pow_pos : 0 < a ^ (a * C) := Nat.pow_pos ha_pos
      calc
        C * a ^ (a * C) < 2 ^ C * a ^ (a * C) := Nat.mul_lt_mul_of_pos_right hltC ha_pow_pos
        _ = (2 * a ^ a) ^ C := by rw [mul_pow, ← pow_mul]
        _ ≤ ((a + 1) ^ a) ^ C := Nat.pow_le_pow_left h2a C
        _ = (a + 1) ^ (a * C) := by rw [← pow_mul]
        _ ≤ b ^ (a * C) := Nat.pow_le_pow_left h (a * C)
    refine ⟨a * C, fun r hr => ?_⟩
    have hdiff : r = a * C + (r - a * C) := by omega
    rw [hdiff, pow_add, pow_add]
    have hle_tail : a ^ (r - a * C) ≤ b ^ (r - a * C) := Nat.pow_le_pow_left (le_of_lt h) _
    have hpos_tail : 0 < b ^ (r - a * C) := Nat.pow_pos (by omega)
    calc
      C * (a ^ (a * C) * a ^ (r - a * C))
          = (C * a ^ (a * C)) * a ^ (r - a * C) := by ring
      _ ≤ (C * a ^ (a * C)) * b ^ (r - a * C) := Nat.mul_le_mul_left _ hle_tail
      _ < b ^ (a * C) * b ^ (r - a * C) := Nat.mul_lt_mul_of_pos_right hbase hpos_tail

/-- Pure-`ℕ` polynomial vs `2^k` domination: for any `q`, `(k + 1)^q ≤ 2^k` for all large `k`. -/
theorem exists_pow_two_ge_add_one_pow (q : ℕ) :
    ∃ k₁ : ℕ, ∀ k ≥ k₁, (k + 1) ^ q ≤ 2 ^ k := by
  have hstep : ∀ k, 4 * q ≤ k + 2 → 3 * (k + 2) ^ q ≤ 4 * (k + 1) ^ q := by
    intro k hk
    have hb := bernoulli_nat_aux (k + 1) q (by omega)
    have h34 : 3 * (k + 2) ≤ 4 * (k + 2 - q) := by omega
    have hmul : (3 * (k + 2) ^ q) * (k + 2) ≤ (4 * (k + 1) ^ q) * (k + 2) := by
      calc
        (3 * (k + 2) ^ q) * (k + 2) = (k + 2) ^ q * (3 * (k + 2)) := by ring
        _ ≤ (k + 2) ^ q * (4 * (k + 2 - q)) := Nat.mul_le_mul_left _ h34
        _ = 4 * ((k + 1 + 1) ^ q * (k + 1 + 1 - q)) := by ring
        _ ≤ 4 * ((k + 1) ^ q * (k + 1 + 1)) := Nat.mul_le_mul_left _ hb
        _ = (4 * (k + 1) ^ q) * (k + 2) := by ring
    exact Nat.le_of_mul_le_mul_right hmul (by omega)
  have hiter : ∀ t : ℕ, 3 ^ t * (4 * q + t + 1) ^ q ≤ 4 ^ t * (4 * q + 1) ^ q := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      have hs := hstep (4 * q + t) (by omega)
      calc
        3 ^ (t + 1) * (4 * q + (t + 1) + 1) ^ q
            = 3 ^ t * (3 * (4 * q + t + 2) ^ q) := by ring
        _ ≤ 3 ^ t * (4 * (4 * q + t + 1) ^ q) := Nat.mul_le_mul_left _ hs
        _ = 4 * (3 ^ t * (4 * q + t + 1) ^ q) := by ring
        _ ≤ 4 * (4 ^ t * (4 * q + 1) ^ q) := Nat.mul_le_mul_left _ ih
        _ = 4 ^ (t + 1) * (4 * q + 1) ^ q := by ring
  obtain ⟨t₀, ht₀⟩ := exists_pow_gt_mul_pow (a := 4) (b := 6) (by omega) ((4 * q + 1) ^ q)
  refine ⟨4 * q + t₀, fun k hk => ?_⟩
  let t := k - 4 * q
  have hk_eq : k = 4 * q + t := by omega
  have ht_ge : t₀ ≤ t := by omega
  have hdom : (4 * q + 1) ^ q * 4 ^ t < 6 ^ t := ht₀ t ht_ge
  have h3pos : 0 < 3 ^ t := Nat.pow_pos (by omega)
  have hmul : 3 ^ t * (k + 1) ^ q ≤ 3 ^ t * 2 ^ k := by
    calc
      3 ^ t * (k + 1) ^ q = 3 ^ t * (4 * q + t + 1) ^ q := by rw [hk_eq]
      _ ≤ 4 ^ t * (4 * q + 1) ^ q := hiter t
      _ = (4 * q + 1) ^ q * 4 ^ t := by ring
      _ ≤ 6 ^ t := le_of_lt hdom
      _ = 3 ^ t * 2 ^ t := by rw [show (6 : ℕ) = 3 * 2 by rfl, mul_pow]
      _ ≤ 3 ^ t * 2 ^ (4 * q + t) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
      _ = 3 ^ t * 2 ^ k := by rw [← hk_eq]
  exact Nat.le_of_mul_le_mul_left hmul h3pos

end ElementaryBounds

/-!
## 3. Natural Density 1 and Equivalence with `Filter.Tendsto`
-/

section DensityEquiv

open scoped Classical

/-- A predicate `P : ℕ → Prop` holds on a set of natural density `1` if for every `M > 0`,
for all sufficiently large `N`, at most `N / M` integers in `{1, ..., N}` fail `P`. -/
def HasNatDensityOne (P : ℕ → Prop) : Prop :=
  ∀ M : ℕ, 0 < M → ∃ N₀ : ℕ, ∀ N ≥ N₀,
    M * ((Finset.Icc 1 N).filter (fun n => ¬ P n)).card ≤ N

/-- Equivalence between `HasNatDensityOne P` and the real asymptotic density limit
`card {n ∈ [1, N] | P n} / N → 1` as `N → ∞`. -/
theorem hasNatDensityOne_iff_tendsto_one (P : ℕ → Prop) :
    HasNatDensityOne P ↔
      Filter.Tendsto
        (fun N : ℕ => (((Finset.Icc 1 N).filter P).card : ℝ) / (N : ℝ))
        Filter.atTop (nhds 1) := by
  have hcompl : ∀ N ≥ 1,
      (((Finset.Icc 1 N).filter P).card : ℝ) / (N : ℝ) =
        1 - (((Finset.Icc 1 N).filter (fun n => ¬ P n)).card : ℝ) / (N : ℝ) := by
    intro N hN
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hadd := Finset.card_filter_add_card_filter_not (s := Finset.Icc 1 N) (p := P)
    have hIcc : (Finset.Icc 1 N).card = N := by rw [Nat.card_Icc]; omega
    rw [hIcc] at hadd
    have haddR :
        (((Finset.Icc 1 N).filter P).card : ℝ) +
          (((Finset.Icc 1 N).filter (fun n => ¬ P n)).card : ℝ) = (N : ℝ) := by
      exact_mod_cast hadd
    field_simp [hN_ne]
    linarith
  constructor
  · intro hdens
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M, hM_gt⟩ := exists_nat_gt (1 / ε)
    have hM_pos : 0 < M := by
      have h0 : (0 : ℝ) < 1 / ε := by positivity
      have hM0 : (0 : ℝ) < (M : ℝ) := lt_trans h0 hM_gt
      exact_mod_cast hM0
    obtain ⟨N₀, hN₀⟩ := hdens M hM_pos
    refine ⟨max N₀ 1, fun N hN => ?_⟩
    have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hM_pos_R : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
    rw [hcompl N hN1, Real.dist_eq]
    have hsub : (1 - (((Finset.Icc 1 N).filter (fun n => ¬ P n)).card : ℝ) / (N : ℝ)) - 1 =
        -((((Finset.Icc 1 N).filter (fun n => ¬ P n)).card : ℝ) / (N : ℝ)) := by ring
    rw [hsub, abs_neg, abs_of_nonneg (by positivity)]
    have hnat := hN₀ N (le_trans (le_max_left _ _) hN)
    have hcast : (M : ℝ) * (((Finset.Icc 1 N).filter (fun n => ¬ P n)).card : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast hnat
    have hle1 : (((Finset.Icc 1 N).filter (fun n => ¬ P n)).card : ℝ) / (N : ℝ) ≤ 1 / (M : ℝ) := by
      rw [div_le_div_iff₀ hN_pos hM_pos_R]
      linarith
    have hlt2 : 1 / (M : ℝ) < ε := by
      rw [div_lt_iff₀ hM_pos_R]
      have h1 := (div_lt_iff₀ hε).mp hM_gt
      linarith
    exact lt_of_le_of_lt hle1 hlt2
  · intro htend M hM
    rw [Metric.tendsto_atTop] at htend
    have hM_pos_R : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    obtain ⟨N₀, hN₀⟩ := htend (1 / (M : ℝ)) (by positivity)
    refine ⟨max N₀ 1, fun N hN => ?_⟩
    have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hdist := hN₀ N (le_trans (le_max_left _ _) hN)
    rw [hcompl N hN1, Real.dist_eq] at hdist
    have hsub : (1 - (((Finset.Icc 1 N).filter (fun n => ¬ P n)).card : ℝ) / (N : ℝ)) - 1 =
        -((((Finset.Icc 1 N).filter (fun n => ¬ P n)).card : ℝ) / (N : ℝ)) := by ring
    rw [hsub, abs_neg, abs_of_nonneg (by positivity)] at hdist
    have hmul : (M : ℝ) * (((Finset.Icc 1 N).filter (fun n => ¬ P n)).card : ℝ) < (N : ℝ) := by
      have h := (div_lt_div_iff₀ hN_pos hM_pos_R).mp hdist
      linarith
    have hleR : ((M * ((Finset.Icc 1 N).filter (fun n => ¬ P n)).card : ℕ) : ℝ) ≤ (N : ℝ) := by
      push_cast
      exact le_of_lt hmul
    exact Nat.cast_le.mp hleR

theorem hasNatDensityOne_mono {P Q : ℕ → Prop} (hP : HasNatDensityOne P)
    (himp : ∃ K : ℕ, ∀ n > K, P n → Q n) : HasNatDensityOne Q := by
  rcases himp with ⟨K, hK⟩
  intro M hM
  obtain ⟨N₁, hN₁⟩ := hP (2 * M) (by omega)
  refine ⟨max N₁ (2 * M * K), fun N hN => ?_⟩
  have hsub :
      (Finset.Icc 1 N).filter (fun n => ¬ Q n) ⊆
        Finset.Icc 1 K ∪ (Finset.Icc 1 N).filter (fun n => ¬ P n) := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn
    by_cases hle : n ≤ K
    · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨hn.1.1, hle⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr hn.1, fun hp => hn.2 (hK n (by omega) hp)⟩)
  have hcard :
      ((Finset.Icc 1 N).filter (fun n => ¬ Q n)).card ≤
        K + ((Finset.Icc 1 N).filter (fun n => ¬ P n)).card := by
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le (Finset.Icc 1 K) ((Finset.Icc 1 N).filter (fun n => ¬ P n))
    have hIcc : (Finset.Icc 1 K).card ≤ K := by rw [Nat.card_Icc]; omega
    omega
  have h2M := hN₁ N (le_trans (le_max_left _ _) hN)
  have h2MK : 2 * M * K ≤ N := le_trans (le_max_right _ _) hN
  have h2mul : 2 * (M * ((Finset.Icc 1 N).filter (fun n => ¬ Q n)).card) ≤ 2 * N := by
    calc
      2 * (M * ((Finset.Icc 1 N).filter (fun n => ¬ Q n)).card)
          ≤ 2 * (M * (K + ((Finset.Icc 1 N).filter (fun n => ¬ P n)).card)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hcard)
      _ = 2 * M * K + (2 * M) * ((Finset.Icc 1 N).filter (fun n => ¬ P n)).card := by ring
      _ ≤ N + N := Nat.add_le_add h2MK h2M
      _ = 2 * N := by ring
  omega

end DensityEquiv

/-!
## 4. Korec's (1994) Power-Law Descent Density-1 Theorem and Corollaries
-/

section KorecTheorem

open scoped Classical

private theorem exists_korec_params {p q : ℕ} (_hp : 0 < p) (hq : 0 < q) (hpq : p < q)
    (h34 : 3 ^ q < 4 ^ p) :
    ∃ A D : ℕ, 2 ≤ A ∧ 2 ≤ D ∧
      3 ^ ((A + 1) * (D - 1) * q) * 2 ^ (2 * A * D * (q - p)) < 2 ^ (2 * A * (D - 1) * q) := by
  let C := 3 ^ q
  let B := 4 ^ p
  obtain ⟨r₀, hr₀⟩ := exists_pow_gt_mul_pow (a := C) (b := B) h34 (2 ^ (2 * q))
  let r := max r₀ q
  have hr_ge_q : q ≤ r := le_max_right _ _
  have hr_pos : 0 < r := lt_of_lt_of_le hq hr_ge_q
  have hstep : 2 ^ (2 * q) * C ^ r < B ^ r := hr₀ r (le_max_left _ _)
  let A := r + 1
  let D := r + 1
  refine ⟨A, D, by omega, by omega, ?_⟩
  have hB_eq : B = 2 ^ (2 * p) := by
    change 4 ^ p = 2 ^ (2 * p)
    rw [pow_mul]
    norm_num
  have hpow1 : (2 ^ (2 * q) * C ^ r) ^ (r + 1) < (B ^ r) ^ (r + 1) :=
    Nat.pow_lt_pow_left hstep (by omega)
  have hpow2 : C ^ r < B ^ (r + 1) := by
    have hCB : C ^ r < B ^ r := Nat.pow_lt_pow_left h34 (by omega)
    have hB_gt1 : 1 < B := by
      have : 3 ≤ C := by
        have h1 : 3 ^ 1 ≤ 3 ^ q := Nat.pow_le_pow_right (by omega) hq
        omega
      omega
    have hBr : B ^ r < B ^ (r + 1) := Nat.pow_lt_pow_right hB_gt1 (Nat.lt_succ_self r)
    exact lt_trans hCB hBr
  have hprod : (2 ^ (2 * q) * C ^ r) ^ (r + 1) * C ^ r < (B ^ r) ^ (r + 1) * B ^ (r + 1) :=
    Nat.mul_lt_mul'' hpow1 hpow2
  have hlhs_eq :
      (2 ^ (2 * q) * C ^ r) ^ (r + 1) * C ^ r =
        3 ^ ((A + 1) * (D - 1) * q) * 2 ^ (2 * A * q) := by
    have hD1 : D - 1 = r := by omega
    rw [hD1, mul_pow, ← pow_mul, ← pow_mul]
    dsimp only [C, A]
    rw [← pow_mul, ← pow_mul, mul_assoc, ← pow_add]
    have hexp1 : q * (r * (r + 1)) + q * r = (r + 1 + 1) * r * q := by ring
    have hexp2 : 2 * q * (r + 1) = 2 * (r + 1) * q := by ring
    rw [hexp1, hexp2, mul_comm]
  have hrhs_eq : (B ^ r) ^ (r + 1) * B ^ (r + 1) = 2 ^ (2 * A * D * p) := by
    rw [hB_eq, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]
    dsimp only [A, D]
    congr 1
    ring
  rw [hlhs_eq, hrhs_eq] at hprod
  have hcancel :
      (3 ^ ((A + 1) * (D - 1) * q) * 2 ^ (2 * A * D * (q - p))) * 2 ^ (2 * A * q) <
        2 ^ (2 * A * (D - 1) * q) * 2 ^ (2 * A * q) := by
    have h1 :
        (3 ^ ((A + 1) * (D - 1) * q) * 2 ^ (2 * A * D * (q - p))) * 2 ^ (2 * A * q) =
          (3 ^ ((A + 1) * (D - 1) * q) * 2 ^ (2 * A * q)) * 2 ^ (2 * A * D * (q - p)) := by ring
    have h2 :
        2 ^ (2 * A * D * p) * 2 ^ (2 * A * D * (q - p)) =
          2 ^ (2 * A * (D - 1) * q) * 2 ^ (2 * A * q) := by
      rw [← pow_add, ← pow_add]
      congr 1
      have hD1 : D = (D - 1) + 1 := by omega
      have hqp : p + (q - p) = q := by omega
      calc
        2 * A * D * p + 2 * A * D * (q - p) = 2 * A * D * (p + (q - p)) := by ring
        _ = 2 * A * D * q := by rw [hqp]
        _ = 2 * A * ((D - 1) + 1) * q := by conv_lhs => rw [hD1]
        _ = 2 * A * (D - 1) * q + 2 * A * q := by ring
    rw [h1, ← h2]
    exact Nat.mul_lt_mul_of_pos_right hprod (Nat.two_pow_pos _)
  exact Nat.lt_of_mul_lt_mul_right hcancel

private theorem exists_floor_root {q X : ℕ} (hq : 0 < q) :
    ∃ L : ℕ, L ^ q ≤ X ∧ X < (L + 1) ^ q := by
  have hex : ∃ x : ℕ, X < x ^ q := by
    refine ⟨X + 1, ?_⟩
    have h1 : (X + 1) ^ 1 ≤ (X + 1) ^ q := Nat.pow_le_pow_right (by omega) hq
    rw [pow_one] at h1
    omega
  let x := Nat.find hex
  have hx : X < x ^ q := Nat.find_spec hex
  have hx_pos : 0 < x := by
    by_contra h0
    have hx0 : x = 0 := by omega
    rw [hx0, Nat.zero_pow (by omega)] at hx
    omega
  refine ⟨x - 1, ?_, ?_⟩
  · by_contra hgt
    push Not at hgt
    exact Nat.find_min hex (by omega) hgt
  · have hsucc : x - 1 + 1 = x := by omega
    rw [hsucc]
    exact hx

private theorem exists_compIter_lt_of_collatzIter_lt (s m target : ℕ)
    (hm : target ≤ m) (hlt : collatzIter s m < target) :
    ∃ k, compIter k m < target := by
  induction s using Nat.strongRecOn generalizing m with
  | ind s ih =>
    cases s with
    | zero =>
      simp only [collatzIter_zero] at hlt
      omega
    | succ s =>
      by_cases heven : m % 2 = 0
      · rw [collatzIter_succ, ← compStep_eq_collatzStep_of_even heven] at hlt
        by_cases h1 : compStep m < target
        · exact ⟨1, by rw [compIter_succ, compIter_zero]; exact h1⟩
        · rcases ih s (Nat.lt_succ_self s) (compStep m) (by omega) hlt with ⟨k, hk⟩
          exact ⟨k + 1, by rw [compIter_succ]; exact hk⟩
      · have hodd : m % 2 = 1 := by omega
        cases s with
        | zero =>
          rw [collatzIter_succ, collatzIter_zero, collatzStep_odd hodd] at hlt
          omega
        | succ s =>
          rw [show s + 1 + 1 = s + 2 by omega, collatzIter_add,
              ← compStep_eq_collatzIter_two_of_odd hodd] at hlt
          by_cases h1 : compStep m < target
          · exact ⟨1, by rw [compIter_succ, compIter_zero]; exact h1⟩
          · rcases ih s (by omega) (compStep m) (by omega) hlt with ⟨k, hk⟩
            exact ⟨k + 1, by rw [compIter_succ]; exact hk⟩

/-- **Korec's Power-Law Descent Density-1 Theorem (1994)** (pure-`ℕ` density form):
for any `p > 0, q > 0` with `3^q < 4^p`, the set `{n | ∃ k, (compIter k n)^q < n^p}` has
natural asymptotic density `1`. -/
theorem korec_density_one (p q : ℕ) (hp : 0 < p) (hq : 0 < q) (h34 : 3 ^ q < 4 ^ p) :
    HasNatDensityOne (fun n => ∃ k, (compIter k n) ^ q < n ^ p) := by
  by_cases hpq : q ≤ p
  · -- Trivial case `q ≤ p`: follows immediately from Terras's stopping-time density-1 theorem.
    have hterras : HasNatDensityOne (fun n => ∃ t > 0, collatzIter t n < n) :=
      (hasNatDensityOne_iff_tendsto_one _).mpr terras_stopping_time_density_tendsto_one
    refine hasNatDensityOne_mono hterras ⟨1, fun n hn hdrop => ?_⟩
    rcases hdrop with ⟨t, _, hlt⟩
    rcases exists_compIter_lt_of_collatzIter_lt t n n le_rfl hlt with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hpow1 : (compIter k n) ^ q < n ^ q := Nat.pow_lt_pow_left hk (by omega)
    have hpow2 : n ^ q ≤ n ^ p := Nat.pow_le_pow_right (by omega) hpq
    exact lt_of_lt_of_le hpow1 hpow2
  · -- Genuine Korec regime `p < q` with `3^q < 4^p`
    have hpq' : p < q := by omega
    obtain ⟨A, D, hA2, hD2, hparams⟩ := exists_korec_params hp hq hpq' h34
    let α := 3 ^ ((A + 1) * (D - 1) * q) * 2 ^ (2 * A * D * (q - p))
    let β := 2 ^ (2 * A * (D - 1) * q)
    have hαβ : α < β := hparams
    let C₀ := 2 ^ (2 * A * (D - 1) * q + 2 * A * D * (q - p))
    obtain ⟨k₁, hk₁⟩ := exists_pow_two_ge_add_one_pow q
    obtain ⟨k₂, hk₂⟩ := exists_pow_gt_mul_pow hαβ C₀
    intro M hM
    let Kmin := max (max k₁ k₂) (max (4 * M * A ^ 2) 1)
    let N₀ := max ((4 * M) ^ D) (2 ^ (D * (Kmin + 1)))
    refine ⟨N₀, fun N hN => ?_⟩
    have hN_ge_pow : (4 * M) ^ D ≤ N := le_trans (le_max_left _ _) hN
    have hN_ge_2 : 2 ^ (D * (Kmin + 1)) ≤ N := le_trans (le_max_right _ _) hN
    have hN_pos : 0 < N := by
      have hpos : 0 < 2 ^ (D * (Kmin + 1)) := Nat.two_pow_pos _
      omega
    have hN_pow_ge : 2 ^ (D * (Kmin + 1)) ≤ N ^ (D - 1) := by
      have h1 : N ^ 1 ≤ N ^ (D - 1) := Nat.pow_le_pow_right hN_pos (by omega)
      rw [pow_one] at h1
      omega
    let k := Nat.log 2 (N ^ (D - 1)) / D
    have hlog_ge : D * (Kmin + 1) ≤ Nat.log 2 (N ^ (D - 1)) :=
      Nat.le_log_of_pow_le (by omega) hN_pow_ge
    have hk_ge_Kmin : Kmin ≤ k := by
      have h1 : Kmin + 1 ≤ k := by
        dsimp only [k]
        exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hlog_ge)
      omega
    have hk_ge_k1 : k₁ ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hk_ge_Kmin
    have hk_ge_k2 : k₂ ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hk_ge_Kmin
    have hk_ge_4MA2 : 4 * M * A ^ 2 ≤ k :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hk_ge_Kmin
    have hk_pos : 0 < k :=
      lt_of_lt_of_le (by omega) (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hk_ge_Kmin)
    have h2Dk_le : 2 ^ (D * k) ≤ N ^ (D - 1) := by
      have hDk_le : D * k ≤ Nat.log 2 (N ^ (D - 1)) := Nat.mul_div_le _ _
      exact le_trans (Nat.pow_le_pow_right (by omega) hDk_le)
        (Nat.pow_log_le_self 2 (by positivity))
    have hND1_lt : N ^ (D - 1) < 2 ^ (D * (k + 1)) := by
      have hlt_log : N ^ (D - 1) < 2 ^ (Nat.log 2 (N ^ (D - 1)) + 1) :=
        Nat.lt_pow_succ_log_self (by omega) _
      have hle_exp : Nat.log 2 (N ^ (D - 1)) + 1 ≤ D * (k + 1) := by
        have hdm := Nat.div_add_mod (Nat.log 2 (N ^ (D - 1))) D
        have hmlt := Nat.mod_lt (Nat.log 2 (N ^ (D - 1))) (by omega : 0 < D)
        dsimp only [k]
        have : D * (Nat.log 2 (N ^ (D - 1)) / D + 1) = D * (Nat.log 2 (N ^ (D - 1)) / D) + D := by
          ring
        omega
      exact lt_of_lt_of_le hlt_log (Nat.pow_le_pow_right (by omega) hle_exp)
    have h4M2k_le_N : 4 * M * 2 ^ k ≤ N := by
      have hpow : (4 * M * 2 ^ k) ^ D ≤ N ^ D := by
        have hD1 : D = 1 + (D - 1) := by omega
        calc
          (4 * M * 2 ^ k) ^ D = (4 * M) ^ D * 2 ^ (D * k) := by
            rw [mul_pow, ← pow_mul, mul_comm k D]
          _ ≤ N * N ^ (D - 1) := Nat.mul_le_mul hN_ge_pow h2Dk_le
          _ = N ^ D := by
            conv_rhs => rw [hD1, pow_add, pow_one]
      exact (Nat.pow_le_pow_iff_left (by omega : D ≠ 0)).mp hpow
    let Bbad : Finset (Fin (2 ^ k)) :=
      (Finset.univ : Finset (Fin (2 ^ k))).filter
        (fun r => (A + 1) * k < 2 * A * compOddCount k r.1)
    have hsub :
        (Finset.Icc 1 N).filter (fun n => ¬ ∃ i, (compIter i n) ^ q < n ^ p) ⊆
          Finset.Icc 1 (N / (4 * M)) ∪
            (Finset.Icc 1 N).filter (fun n => ⟨n % 2 ^ k, Nat.mod_lt n (Nat.two_pow_pos k)⟩ ∈ Bbad) := by
      intro n hn
      simp only [Finset.mem_filter, Finset.mem_Icc] at hn
      by_cases hsmall : 4 * M * n < N
      · apply Finset.mem_union_left
        refine Finset.mem_Icc.mpr ⟨hn.1.1, ?_⟩
        exact (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
      · apply Finset.mem_union_right
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hn.1, ?_⟩
        simp only [Bbad, Finset.mem_filter, Finset.mem_univ, true_and]
        by_contra hgood
        push Not at hgood
        rw [compOddCount_mod] at hgood
        have hno : ∀ i, n ^ p ≤ (compIter i n) ^ q := by
          intro i
          by_contra hlt
          push Not at hlt
          exact hn.2 ⟨i, hlt⟩
        have h2k_le_n : 2 ^ k ≤ n := by
          have h1 : 4 * M * 2 ^ k ≤ 4 * M * n := by omega
          exact Nat.le_of_mul_le_mul_left h1 (by omega)
        obtain ⟨L, hLq_le, hnp_lt⟩ := exists_floor_root (q := q) (X := n ^ p) hq
        have hL_le : ∀ i < k, L ≤ compIter i n := by
          intro i _
          have h1 : L ^ q ≤ (compIter i n) ^ q := le_trans hLq_le (hno i)
          exact (Nat.pow_le_pow_iff_left (by omega : q ≠ 0)).mp h1
        have hk_le_L : k ≤ L := by
          have hk1_le : (k + 1) ^ q ≤ 2 ^ k := hk₁ k hk_ge_k1
          have h2k_le_np : 2 ^ k ≤ n ^ p :=
            le_trans h2k_le_n (le_trans (by simp) (Nat.pow_le_pow_right hn.1.1 hp))
          have hltL : (k + 1) ^ q < (L + 1) ^ q := lt_of_le_of_lt (le_trans hk1_le h2k_le_np) hnp_lt
          have hltL' : k + 1 < L + 1 := (Nat.pow_lt_pow_iff_left (by omega : q ≠ 0)).mp hltL
          omega
        set m := compOddCount k n
        have hm_le_L : m ≤ L := le_trans (compOddCount_le k n) hk_le_L
        have hL_pos : 0 < L := lt_of_lt_of_le hk_pos hk_le_L
        have htele := comp_telescoping_bound k n L hL_le
        have hbern := three_mul_add_one_pow_le hm_le_L
        have hlin_bound : 2 ^ k * compIter k n ≤ 2 * 3 ^ m * n := by
          have h1 : (2 ^ k * compIter k n) * L ^ m ≤ (2 * 3 ^ m * n) * L ^ m := by
            calc
              (2 ^ k * compIter k n) * L ^ m = 2 ^ k * L ^ m * compIter k n := by ring
              _ ≤ (3 * L + 1) ^ m * n := htele
              _ ≤ (2 * (3 * L) ^ m) * n := Nat.mul_le_mul_right n hbern
              _ = (2 * 3 ^ m * n) * L ^ m := by rw [mul_pow]; ring
          exact Nat.le_of_mul_le_mul_right h1 (Nat.pow_pos hL_pos)
        have hq_bound : 2 ^ (k * q) ≤ 2 ^ q * 3 ^ (m * q) * N ^ (q - p) := by
          have hpowq : (2 ^ k * compIter k n) ^ q ≤ (2 * 3 ^ m * n) ^ q :=
            Nat.pow_le_pow_left hlin_bound q
          have hnp_pos : 0 < n ^ p := Nat.pow_pos hn.1.1
          have hmul_np : 2 ^ (k * q) * n ^ p ≤ (2 ^ q * 3 ^ (m * q) * N ^ (q - p)) * n ^ p := by
            have hqp : (q - p) + p = q := by omega
            calc
              2 ^ (k * q) * n ^ p ≤ 2 ^ (k * q) * (compIter k n) ^ q :=
                Nat.mul_le_mul_left _ (hno k)
              _ = (2 ^ k * compIter k n) ^ q := by rw [mul_pow, ← pow_mul]
              _ ≤ (2 * 3 ^ m * n) ^ q := hpowq
              _ = 2 ^ q * 3 ^ (m * q) * n ^ q := by rw [mul_pow, mul_pow, ← pow_mul]
              _ = (2 ^ q * 3 ^ (m * q) * n ^ (q - p)) * n ^ p := by
                have hnq : n ^ q = n ^ (q - p) * n ^ p := by
                  conv_lhs => rw [← hqp]
                  exact pow_add n (q - p) p
                rw [hnq]; ring
              _ ≤ (2 ^ q * 3 ^ (m * q) * N ^ (q - p)) * n ^ p :=
                Nat.mul_le_mul_right _
                  (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn.1.2 (q - p)))
          exact Nat.le_of_mul_le_mul_right hmul_np hnp_pos
        have hfinal : β ^ k ≤ C₀ * α ^ k := by
          have hpow_all := Nat.pow_le_pow_left hq_bound (2 * A * (D - 1))
          have hlhs : (2 ^ (k * q)) ^ (2 * A * (D - 1)) = β ^ k := by
            dsimp only [β]
            rw [← pow_mul, ← pow_mul]
            congr 1
            ring
          rw [hlhs] at hpow_all
          have h3_le : (3 ^ (m * q)) ^ (2 * A * (D - 1)) ≤ 3 ^ ((A + 1) * (D - 1) * q * k) := by
            rw [← pow_mul]
            apply Nat.pow_le_pow_right (by omega)
            have hexp : m * q * (2 * A * (D - 1)) = (2 * A * m) * ((D - 1) * q) := by ring
            have hexp2 : (A + 1) * (D - 1) * q * k = ((A + 1) * k) * ((D - 1) * q) := by ring
            rw [hexp, hexp2]
            exact Nat.mul_le_mul_right _ hgood
          have hN_le :
              (N ^ (q - p)) ^ (2 * A * (D - 1)) ≤ 2 ^ (2 * A * D * (q - p) * (k + 1)) := by
            have hre : (N ^ (q - p)) ^ (2 * A * (D - 1)) = (N ^ (D - 1)) ^ (2 * A * (q - p)) := by
              rw [← pow_mul, ← pow_mul]
              congr 1
              ring
            rw [hre]
            calc
              (N ^ (D - 1)) ^ (2 * A * (q - p))
                  ≤ (2 ^ (D * (k + 1))) ^ (2 * A * (q - p)) :=
                    Nat.pow_le_pow_left (le_of_lt hND1_lt) _
              _ = 2 ^ (2 * A * D * (q - p) * (k + 1)) := by
                    rw [← pow_mul]
                    congr 1
                    ring
          calc
            β ^ k ≤ (2 ^ q * 3 ^ (m * q) * N ^ (q - p)) ^ (2 * A * (D - 1)) := hpow_all
            _ = (2 ^ q) ^ (2 * A * (D - 1)) * (3 ^ (m * q)) ^ (2 * A * (D - 1)) *
                  (N ^ (q - p)) ^ (2 * A * (D - 1)) := by rw [mul_pow, mul_pow]
            _ ≤ 2 ^ (2 * A * (D - 1) * q) * 3 ^ ((A + 1) * (D - 1) * q * k) *
                  2 ^ (2 * A * D * (q - p) * (k + 1)) := by
                have h2q : (2 ^ q) ^ (2 * A * (D - 1)) = 2 ^ (2 * A * (D - 1) * q) := by
                  rw [← pow_mul]; congr 1; ring
                rw [h2q]
                exact Nat.mul_le_mul (Nat.mul_le_mul_left _ h3_le) hN_le
            _ = C₀ * α ^ k := by
                dsimp only [C₀, α]
                rw [mul_pow, ← pow_mul, ← pow_mul, pow_add]
                have hexp :
                    2 * A * D * (q - p) * (k + 1) =
                      2 * A * D * (q - p) + 2 * A * D * (q - p) * k := by ring
                rw [hexp, pow_add]
                ring
        have hstrict := hk₂ k hk_ge_k2
        omega
    -- Combine cardinality bounds cleanly in pure `ℕ`
    have hcard_bad :
        ((Finset.Icc 1 N).filter (fun n => ¬ ∃ i, (compIter i n) ^ q < n ^ p)).card ≤
          N / (4 * M) + Bbad.card * (N / 2 ^ k + 1) := by
      have h1 := Finset.card_le_card hsub
      have h2 := Finset.card_union_le (Finset.Icc 1 (N / (4 * M)))
        ((Finset.Icc 1 N).filter (fun n => ⟨n % 2 ^ k, Nat.mod_lt n (Nat.two_pow_pos k)⟩ ∈ Bbad))
      have h3 : (Finset.Icc 1 (N / (4 * M))).card ≤ N / (4 * M) := by
        rw [Nat.card_Icc, Nat.add_sub_cancel]
      have h4 := card_filter_mod_le N (2 ^ k) (Nat.two_pow_pos k) Bbad
      omega
    have hB_le_2k : Bbad.card ≤ 2 ^ k := by
      calc
        Bbad.card ≤ (Finset.univ : Finset (Fin (2 ^ k))).card := Finset.card_filter_le _ _
        _ = 2 ^ k := by simp
    have h4MB_le_2k : 4 * M * Bbad.card ≤ 2 ^ k := by
      have hcheb := card_bad_residues_le k A hk_pos (by omega)
      have hmul : A ^ 2 * (4 * M * Bbad.card) ≤ A ^ 2 * 2 ^ k := by
        calc
          A ^ 2 * (4 * M * Bbad.card) = Bbad.card * (4 * M * A ^ 2) := by ring
          _ ≤ Bbad.card * k := Nat.mul_le_mul_left _ hk_ge_4MA2
          _ ≤ A ^ 2 * 2 ^ k := hcheb
      exact Nat.le_of_mul_le_mul_left hmul (by positivity)
    have h4M_total :
        4 * (M * ((Finset.Icc 1 N).filter (fun n => ¬ ∃ i, (compIter i n) ^ q < n ^ p)).card) ≤
          4 * N := by
      have hterm1 : 4 * M * (N / (4 * M)) ≤ N := Nat.mul_div_le N (4 * M)
      have hterm2 : 4 * M * (Bbad.card * (N / 2 ^ k)) ≤ N := by
        calc
          4 * M * (Bbad.card * (N / 2 ^ k)) = (4 * M * Bbad.card) * (N / 2 ^ k) := by ring
          _ ≤ 2 ^ k * (N / 2 ^ k) := Nat.mul_le_mul_right _ h4MB_le_2k
          _ ≤ N := Nat.mul_div_le N (2 ^ k)
      have hterm3 : 4 * M * Bbad.card ≤ N :=
        le_trans (Nat.mul_le_mul_left (4 * M) hB_le_2k) h4M2k_le_N
      calc
        4 * (M * ((Finset.Icc 1 N).filter (fun n => ¬ ∃ i, (compIter i n) ^ q < n ^ p)).card)
            ≤ 4 * M * (N / (4 * M) + Bbad.card * (N / 2 ^ k + 1)) := by
              rw [← mul_assoc]
              exact Nat.mul_le_mul_left _ hcard_bad
        _ = 4 * M * (N / (4 * M)) + 4 * M * (Bbad.card * (N / 2 ^ k)) + 4 * M * Bbad.card := by
              ring
        _ ≤ N + N + N := Nat.add_le_add (Nat.add_le_add hterm1 hterm2) hterm3
        _ ≤ 4 * N := by omega
    exact Nat.le_of_mul_le_mul_left h4M_total (by omega)

/-- **Korec's Power-Law Descent Density-1 Theorem (1994)** (`Filter.Tendsto` form). -/
theorem korec_density_tendsto_one (p q : ℕ) (hp : 0 < p) (hq : 0 < q) (h34 : 3 ^ q < 4 ^ p) :
    Filter.Tendsto
      (fun N : ℕ =>
        (((Finset.Icc 1 N).filter (fun n => ∃ k, (compIter k n) ^ q < n ^ p)).card : ℝ) / (N : ℝ))
      Filter.atTop (nhds 1) :=
  (hasNatDensityOne_iff_tendsto_one _).mp (korec_density_one p q hp hq h34)

/-- Concrete Korec corollary (`3^5 = 243 < 256 = 4^4`): natural density `1` of integers
descend strictly below `n^(4/5)`. -/
theorem korec_four_fifths_density_one :
    HasNatDensityOne (fun n => ∃ k, (compIter k n) ^ 5 < n ^ 4) :=
  korec_density_one 4 5 (by omega) (by omega) (by norm_num)

theorem korec_four_fifths_tendsto_one :
    Filter.Tendsto
      (fun N : ℕ =>
        (((Finset.Icc 1 N).filter (fun n => ∃ k, (compIter k n) ^ 5 < n ^ 4)).card : ℝ) / (N : ℝ))
      Filter.atTop (nhds 1) :=
  (hasNatDensityOne_iff_tendsto_one _).mp korec_four_fifths_density_one

/-- **Terras Arbitrary-Contraction Density-1 Theorem**: for every `C > 0`, the set
`{n | ∃ k, C * compIter k n < n}` has natural asymptotic density `1`. -/
theorem terras_arbitrary_contraction_density_one (C : ℕ) (hC : 0 < C) :
    HasNatDensityOne (fun n => ∃ k, C * compIter k n < n) := by
  refine hasNatDensityOne_mono korec_four_fifths_density_one ⟨C ^ 5, fun n hn hk => ?_⟩
  rcases hk with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  have h5 : (C * compIter k n) ^ 5 < n ^ 5 := by
    have hC5_pos : 0 < C ^ 5 := Nat.pow_pos hC
    have hn4_pos : 0 < n ^ 4 := Nat.pow_pos (by omega)
    calc
      (C * compIter k n) ^ 5 = C ^ 5 * (compIter k n) ^ 5 := mul_pow C (compIter k n) 5
      _ < C ^ 5 * n ^ 4 := Nat.mul_lt_mul_of_pos_left hk hC5_pos
      _ < n * n ^ 4 := Nat.mul_lt_mul_of_pos_right hn hn4_pos
      _ = n ^ 5 := by ring
  exact (Nat.pow_lt_pow_iff_left (by omega : 5 ≠ 0)).mp h5

theorem terras_arbitrary_contraction_tendsto_one (C : ℕ) (hC : 0 < C) :
    Filter.Tendsto
      (fun N : ℕ =>
        (((Finset.Icc 1 N).filter (fun n => ∃ k, C * compIter k n < n)).card : ℝ) / (N : ℝ))
      Filter.atTop (nhds 1) :=
  (hasNatDensityOne_iff_tendsto_one _).mp (terras_arbitrary_contraction_density_one C hC)

end KorecTheorem

end
