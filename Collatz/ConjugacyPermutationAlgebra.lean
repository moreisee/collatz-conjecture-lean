module

public import Collatz.MatthewsWattsMaps
public import Collatz.TwoAdic
public import Collatz.MonksYazinskiAutoconjugacy
public import Collatz.PadicMatthewsWattsErgodicity
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.GroupTheory.OrderOfElement

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Conjugacy Permutation Algebra, Sylow `p`-Wreath Structure, Fixed-Point Branching Rigidity,
# Twin-Coalescence, & Real-Line Monna Shadow Variation

Formalizing the finite-level and global `p`-adic permutation algebra of Collatz and Matthews–Watts
conjugacy maps `Φ_k` using strictly standard Lean foundations (`{propext, Classical.choice, Quot.sound}`):

1. **§1 — Universal Permutation Sign Theorem for `(a x + d)/2` & `p = 3` Matthews–Watts Maps**:
   - Exact finite-level parity-vector bijection `affParityPerm a d ha hd n : Equiv.Perm (Fin (2^n))`
     for all odd `a, d`.
   - Exact floor-sum and lift-sign identities yielding the **Universal Sign Theorem (`affParityPerm_sign`)**:
     `sign = +1` (`n = 1`), `sign = (-1)^{(a + d) / 2}` (`n = 2`), and for EVERY `n ≥ 3`,
     `sign (affParityPerm a d ha hd n) = (-1 : ℤˣ) ^ ((d + 1) / 2)` — independent of both `n` and `a`!
   - Immediate Collatz Odd-Permutation Theorem (`collatzParityPerm_sign_neg_one`: `sign = -1` for all `n ≥ 3`,
     likewise `-1` for `3x + 5`, `+1` for `3x + 3` and `3x + 7`).
   - Exact `p = 3` Matthews–Watts lift-sign recurrence (`mw3ConjPerm_sign_succ`), proving that BOTH
     `matthewsLupei3` and `matthewsWattsContractive3` are ALWAYS even permutations (`sign = +1` for all `k ≥ 1`),
     while the single-`2`-mod-`3` map `[1, 2, 1]` has exact period-`4` sign `(-1 : ℤˣ) ^ (k / 2)`.
2. **§2 — Iterated Wreath Sylow `2`-Group & `3`-Group `PadicIsomGroup` & Power-of-`p` Cycle Theorem**:
   - Finite-level `p`-adic isometry subgroup `PadicIsomGroup p k ≤ Equiv.Perm (Fin (p^k))`.
   - Exact wreath bijection `padicIsomTwoEquiv` proving `Nat.card (PadicIsomGroup 2 k) = 2 ^ (2^k - 1)`
     (exact Sylow `2`-subgroup of `Equiv.Perm (Fin (2^k))`), `orderOf g ∣ 2^k` (`∣ 2^(k-1)` when fixing
     `mod 2`), every cycle length is a power of `2`, and `orderOf g` equals the maximum cycle length.
   - Oriented `3`-adic wreath Sylow `3`-subgroup `Sylow3IsomGroup k` of exact order `3^((3^k - 1)/2)`,
     proving `matthewsLupei3`'s conjugacy permutation `Φ_k` lies in `Sylow3IsomGroup k` with every cycle
     length and `orderOf Φ_k` a power of `3` dividing `3^(k - 1)`.
3. **§3 — Exact Fixed-Point `0`-or-`2` Branching Dichotomy, Global `ℤ_[2]` Infinite Family, & Finite Rigidity**:
   - Exact `0`-or-`2` lifting theorem (`affParityPerm_fix_lift_iff`) proving `2 ∣ #Fix(affParityPerm a d k)`
     for all `k ≥ 1` and odd `a, d`.
   - Global `2`-adic fixed-point family `{0} ∪ {-2^m : m ≥ 0} ∪ {2^m / 3 : m ≥ 0} ⊆ Fix(Phi)` proving
     `Set.Infinite {x : ℤ_[2] | Phi x = x}`.
   - Sharp finite fixed-point rigidity contrast: `#Fix(affParityPerm 3 3 k) = 2` and `#Fix(affParityPerm 3 7 k) = 2`
     for all `k ≥ 1` (in fact for every `a + d ≡ 2 (mod 4)`!), and `#Fix(affParityPerm 3 5 k) = 8` for all `k ≥ 4`.
4. **§4 — Exact Twin-Coalescence & Bit-Reversed Monna Shadow `f_Φ` Dyadic Jumps & Divergent Variation**:
   - Exact `3`-step twin coalescence `compIter 3 (8 * m + 4) = compIter 3 (8 * m + 5)`, forcing
     `|(collatzParityPerm n (8 * m + 5) : ℤ) - (collatzParityPerm n (8 * m + 4) : ℤ)| = 3` for all `n ≥ 3`.
   - Bit-reversed dyadic Monna shadow `monnaPhi n : Equiv.Perm (Fin (2^n))`, dyadic measure preservation,
     exact dyadic jump limits at `1/2` (`+1/6`) and `1/4` (`+1/12`), and unconditional linear total variation
     divergence `monnaTV n ≥ (n - 2) / 8 → +∞` via an exact 1-step variation identity and 16-case mod-`8` block bound.
-/

@[expose] public section

open scoped BigOperators Classical

/-!
## §1. Universal Permutation Sign Theorem for `(a x + d)/2` & `p = 3` Matthews–Watts Maps
-/

section UniversalPermutationSign

/-- General compressed odd-affine map `T_{a,d}(x) = x / 2` (even) or `(a * x + d) / 2` (odd). -/
def affCompStep (a d x : ℕ) : ℕ :=
  if x % 2 = 0 then x / 2 else (a * x + d) / 2

/-- `k`-th iterate of `affCompStep a d`. -/
def affIter (a d k x : ℕ) : ℕ :=
  (affCompStep a d)^[k] x

/-- Number of odd steps among the first `k` iterates of `affCompStep a d` starting at `x`. -/
def affOddCount (a d k x : ℕ) : ℕ :=
  (Finset.range k).filter (fun j => affIter a d j x % 2 = 1) |>.card

/-- `n`-bit parity code `∑_{j < n} (affIter a d j x % 2) * 2^j` of `x` under `affCompStep a d`. -/
def affParityCode (a d n x : ℕ) : ℕ :=
  ∑ j ∈ Finset.range n, (affIter a d j x % 2) * 2 ^ j

theorem affCompStep_three_one : affCompStep 3 1 = compStep := by
  funext x
  unfold affCompStep compStep
  rfl

theorem affIter_zero (a d x : ℕ) : affIter a d 0 x = x := rfl

theorem affIter_succ (a d k x : ℕ) :
    affIter a d (k + 1) x = affIter a d k (affCompStep a d x) :=
  Function.iterate_succ_apply (affCompStep a d) k x

theorem affIter_succ' (a d k x : ℕ) :
    affIter a d (k + 1) x = affCompStep a d (affIter a d k x) :=
  Function.iterate_succ_apply' (affCompStep a d) k x

theorem affParityCode_zero (a d x : ℕ) : affParityCode a d 0 x = 0 := rfl

theorem affParityCode_succ (a d n x : ℕ) :
    affParityCode a d (n + 1) x = affParityCode a d n x + (affIter a d n x % 2) * 2 ^ n :=
  Finset.sum_range_succ _ n

theorem affParityCode_lt (a d n x : ℕ) : affParityCode a d n x < 2 ^ n := by
  induction n with
  | zero => simp [affParityCode]
  | succ n ih =>
    rw [affParityCode_succ, pow_succ']
    have hbit : affIter a d n x % 2 ≤ 1 := by omega
    nlinarith

theorem affCompStep_add_two_mul {a d : ℕ} (x t : ℕ) :
    affCompStep a d (x + 2 * t) = affCompStep a d x + (if x % 2 = 0 then t else a * t) := by
  unfold affCompStep
  have hmod : (x + 2 * t) % 2 = x % 2 := Nat.add_mul_mod_self_left x 2 t
  rw [hmod]
  by_cases hx : x % 2 = 0
  · simp only [hx, ↓reduceIte]
    rw [Nat.add_mul_div_left _ _ (by decide)]
  · simp only [hx, ↓reduceIte]
    have heq : a * (x + 2 * t) + d = (a * x + d) + 2 * (a * t) := by ring
    rw [heq, Nat.add_mul_div_left _ _ (by decide)]

theorem affIter_add_pow_two_mul {a d : ℕ} (ha : a % 2 = 1) (hd : d % 2 = 1) :
    ∀ (k x t : ℕ),
      affIter a d k (x + 2 ^ k * t) = affIter a d k x + a ^ affOddCount a d k x * t
  | 0, x, t => by unfold affIter affOddCount; simp
  | k + 1, x, t => by
    have hsplit : x + 2 ^ (k + 1) * t = x + 2 * (2 ^ k * t) := by rw [pow_succ']; ring
    rw [affIter_succ, affIter_succ, hsplit, affCompStep_add_two_mul]
    have hcnt : affOddCount a d (k + 1) x =
        (if x % 2 = 1 then 1 else 0) + affOddCount a d k (affCompStep a d x) := by
      unfold affOddCount
      rw [Finset.card_filter, Finset.card_filter, Finset.sum_range_succ', add_comm]
      rfl
    by_cases hx : x % 2 = 0
    · simp only [hx, ↓reduceIte, show ¬ (0 = 1) by decide] at hcnt ⊢
      rw [hcnt, zero_add]
      exact affIter_add_pow_two_mul ha hd k (affCompStep a d x) t
    · have hx1 : x % 2 = 1 := by omega
      simp only [hx, ↓reduceIte]
      simp only [hx1, ↓reduceIte] at hcnt
      rw [hcnt, show a * (2 ^ k * t) = 2 ^ k * (a * t) by ring,
          affIter_add_pow_two_mul ha hd k (affCompStep a d x) (a * t), pow_add, pow_one]
      ring

theorem affParityCode_mod_pow {a d : ℕ}
    {r n : ℕ} (hrn : r ≤ n) (x : ℕ) :
    affParityCode a d n x % 2 ^ r = affParityCode a d r x := by
  induction n with
  | zero =>
    have hr0 : r = 0 := by omega
    subst hr0; simp [affParityCode]
  | succ n ih =>
    rcases eq_or_lt_of_le hrn with rfl | hlt
    · exact Nat.mod_eq_of_lt (affParityCode_lt a d (n + 1) x)
    · rw [affParityCode_succ]
      have hdvd : 2 ^ r ∣ 2 ^ n := Nat.pow_dvd_pow 2 (by omega)
      rcases hdvd with ⟨q, hq⟩
      rw [hq, show affParityCode a d n x + affIter a d n x % 2 * (2 ^ r * q) =
          affParityCode a d n x + 2 ^ r * (affIter a d n x % 2 * q) by ring,
          Nat.add_mul_mod_self_left]
      exact ih (by omega)

theorem affParityCode_add_pow_two_mul {a d : ℕ} (ha : a % 2 = 1) (hd : d % 2 = 1)
    (n x t : ℕ) :
    affParityCode a d n (x + 2 ^ n * t) = affParityCode a d n x := by
  unfold affParityCode
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjn : j < n := Finset.mem_range.mp hj
  have hpow : 2 ^ n * t = 2 ^ j * (2 ^ (n - j) * t) := by
    rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hjn.le]
  rw [hpow, affIter_add_pow_two_mul ha hd j x (2 ^ (n - j) * t)]
  have h2dvd : 2 ∣ 2 ^ (n - j) := dvd_pow_self 2 (by omega)
  rcases h2dvd with ⟨q, hq⟩
  rw [hq, show affIter a d j x + a ^ affOddCount a d j x * (2 * q * t) =
      affIter a d j x + 2 * (a ^ affOddCount a d j x * q * t) by ring,
      Nat.add_mul_mod_self_left]

theorem affParityCode_add_pow_two_succ {a d : ℕ} (ha : a % 2 = 1) (hd : d % 2 = 1)
    (k x : ℕ) :
    affParityCode a d (k + 1) (x + 2 ^ k) =
      affParityCode a d k x + (1 - affIter a d k x % 2) * 2 ^ k := by
  rw [affParityCode_succ,
      show x + 2 ^ k = x + 2 ^ k * 1 by ring,
      affParityCode_add_pow_two_mul ha hd k x 1,
      affIter_add_pow_two_mul ha hd k x 1, mul_one]
  have ha_pow_odd : a ^ affOddCount a d k x % 2 = 1 := by
    have : Odd (a ^ affOddCount a d k x) := Odd.pow ⟨a / 2, by omega⟩
    rcases this with ⟨m, hm⟩; omega
  have hflip : (affIter a d k x + a ^ affOddCount a d k x) % 2 = 1 - affIter a d k x % 2 := by
    omega
  rw [hflip]

theorem affParityCode_inj_mod {a d : ℕ} (ha : a % 2 = 1) (hd : d % 2 = 1) :
    ∀ (n : ℕ) {x y : ℕ}, x < 2 ^ n → y < 2 ^ n →
      affParityCode a d n x = affParityCode a d n y → x = y
  | 0, x, y, hx, hy, _ => by omega
  | n + 1, x, y, hx, hy, heq => by
    have hmod_eq : affParityCode a d n (x % 2 ^ n) = affParityCode a d n (y % 2 ^ n) := by
      have hx_div : x = x % 2 ^ n + 2 ^ n * (x / 2 ^ n) := by rw [Nat.mod_add_div]
      have hy_div : y = y % 2 ^ n + 2 ^ n * (y / 2 ^ n) := by rw [Nat.mod_add_div]
      have h1 : affParityCode a d (n + 1) x % 2 ^ n = affParityCode a d n x :=
        affParityCode_mod_pow (Nat.le_succ n) x
      have h2 : affParityCode a d (n + 1) y % 2 ^ n = affParityCode a d n y :=
        affParityCode_mod_pow (Nat.le_succ n) y
      have h3 : affParityCode a d n x = affParityCode a d n y := by rw [← h1, ← h2, heq]
      conv_lhs at h3 => rw [hx_div, affParityCode_add_pow_two_mul ha hd]
      conv_rhs at h3 => rw [hy_div, affParityCode_add_pow_two_mul ha hd]
      exact h3
    have hrem_eq : x % 2 ^ n = y % 2 ^ n :=
      affParityCode_inj_mod ha hd n (Nat.mod_lt x (Nat.pow_pos (by decide)))
        (Nat.mod_lt y (Nat.pow_pos (by decide))) hmod_eq
    have hqx : x / 2 ^ n < 2 := Nat.div_lt_of_lt_mul (by rwa [← pow_succ])
    have hqy : y / 2 ^ n < 2 := Nat.div_lt_of_lt_mul (by rwa [← pow_succ])
    set r := x % 2 ^ n
    have hx_split : x = r + 2 ^ n * (x / 2 ^ n) := (Nat.mod_add_div x (2 ^ n)).symm
    have hy_split : y = r + 2 ^ n * (y / 2 ^ n) := by
      have h := (Nat.mod_add_div y (2 ^ n)).symm; rwa [← hrem_eq] at h
    have hq_eq : x / 2 ^ n = y / 2 ^ n := by
      by_contra hne
      have hcases : (x / 2 ^ n = 0 ∧ y / 2 ^ n = 1) ∨ (x / 2 ^ n = 1 ∧ y / 2 ^ n = 0) := by
        have h01 : ∀ u v : ℕ, u < 2 → v < 2 → u ≠ v → (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) := by omega
        exact h01 _ _ hqx hqy hne
      have h2p : 0 < 2 ^ n := Nat.pow_pos (by decide)
      rcases hcases with ⟨hx0, hy1⟩ | ⟨hx1, hy0⟩
      · rw [hx0, mul_zero, add_zero] at hx_split
        rw [hy1, mul_one] at hy_split
        rw [hx_split, hy_split, affParityCode_succ, affParityCode_add_pow_two_succ ha hd] at heq
        have hmul := Nat.add_left_cancel heq
        have hbit_eq := Nat.eq_of_mul_eq_mul_right h2p hmul
        omega
      · rw [hx1, mul_one] at hx_split
        rw [hy0, mul_zero, add_zero] at hy_split
        rw [hx_split, hy_split, affParityCode_add_pow_two_succ ha hd, affParityCode_succ] at heq
        have hmul := Nat.add_left_cancel heq
        have hbit_eq := Nat.eq_of_mul_eq_mul_right h2p hmul
        omega
    rw [hx_split, hy_split, hq_eq]

/-- Finite-level parity-vector bijection `affParityPerm a d ha hd n : Equiv.Perm (Fin (2^n))`
for any odd integers `a, d`. -/
noncomputable def affParityPerm (a d : ℕ) (ha : a % 2 = 1) (hd : d % 2 = 1) (n : ℕ) :
    Equiv.Perm (Fin (2 ^ n)) :=
  Equiv.ofBijective
    (fun x : Fin (2 ^ n) => ⟨affParityCode a d n x.val, affParityCode_lt a d n x.val⟩)
    (Finite.injective_iff_bijective.mp fun x y heq =>
      Fin.ext (affParityCode_inj_mod ha hd n x.isLt y.isLt (congrArg Fin.val heq)))

theorem affParityPerm_val (a d : ℕ) (ha : a % 2 = 1) (hd : d % 2 = 1) (n : ℕ) (x : Fin (2 ^ n)) :
    (affParityPerm a d ha hd n x).val = affParityCode a d n x.val := rfl

/-- Standard Collatz (`3x + 1`) finite-level parity permutation `Φ_n : Equiv.Perm (Fin (2^n))`. -/
noncomputable def collatzParityPerm (n : ℕ) : Equiv.Perm (Fin (2 ^ n)) :=
  affParityPerm 3 1 (by decide) (by decide) n

theorem collatzParityPerm_eq_collatzConjEquiv (n : ℕ) :
    collatzParityPerm n = collatzConjEquiv n := by
  ext x
  rw [collatzParityPerm, affParityPerm_val, collatzConjEquiv_val]
  unfold affParityCode parityCode
  refine Finset.sum_congr rfl fun j _ => ?_
  have hiter : affIter 3 1 j x.val = compIter j x.val := by
    unfold affIter
    rw [affCompStep_three_one]
    induction j generalizing x with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply, compIter_succ]
      clear ih
      have hgen : ∀ k y, (compStep^[k]) y = compIter k y := fun k => by
        induction k with
        | zero => intro _; rfl
        | succ k ihk => intro y; rw [Function.iterate_succ_apply, compIter_succ, ihk]
      exact hgen j (compStep x.val)
  rw [hiter]

/-! ### Exact Block-Lift & Fiber-Swap Sign Lemmas (for `p = 2` and `p = 3`) -/

/-- Block-lifted permutation on `Fin (2 * m)` applying `g` identically on `[0, m)` and `[m, 2 * m)`. -/
def liftPerm2 {m : ℕ} (g : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (2 * m)) where
  toFun x :=
    if hx : x.val < m then ⟨(g ⟨x.val, hx⟩).val, by have := (g ⟨x.val, hx⟩).isLt; omega⟩
    else ⟨(g ⟨x.val - m, by omega⟩).val + m, by have := (g ⟨x.val - m, by omega⟩).isLt; omega⟩
  invFun y :=
    if hy : y.val < m then ⟨(g.symm ⟨y.val, hy⟩).val, by have := (g.symm ⟨y.val, hy⟩).isLt; omega⟩
    else ⟨(g.symm ⟨y.val - m, by omega⟩).val + m, by have := (g.symm ⟨y.val - m, by omega⟩).isLt; omega⟩
  left_inv x := by
    apply Fin.ext
    by_cases hx : x.val < m
    · simp only [hx, ↓reduceDIte, (g ⟨x.val, hx⟩).isLt, Fin.eta, Equiv.symm_apply_apply]
    · have hlt : ¬ (g ⟨x.val - m, by omega⟩).val + m < m := by omega
      simp only [hx, ↓reduceDIte, hlt, Nat.add_sub_cancel, Fin.eta, Equiv.symm_apply_apply]
      omega
  right_inv y := by
    apply Fin.ext
    by_cases hy : y.val < m
    · simp only [hy, ↓reduceDIte, (g.symm ⟨y.val, hy⟩).isLt, Fin.eta, Equiv.apply_symm_apply]
    · have hlt : ¬ (g.symm ⟨y.val - m, by omega⟩).val + m < m := by omega
      simp only [hy, ↓reduceDIte, hlt, Nat.add_sub_cancel, Fin.eta, Equiv.apply_symm_apply]
      omega

private def embedLow2 {m : ℕ} (g : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (2 * m)) where
  toFun x := if hx : x.val < m then ⟨(g ⟨x.val, hx⟩).val, by have := (g ⟨x.val, hx⟩).isLt; omega⟩ else x
  invFun y := if hy : y.val < m then ⟨(g.symm ⟨y.val, hy⟩).val, by have := (g.symm ⟨y.val, hy⟩).isLt; omega⟩ else y
  left_inv x := by
    apply Fin.ext; by_cases hx : x.val < m
    · simp only [hx, ↓reduceDIte, (g ⟨x.val, hx⟩).isLt, Fin.eta, Equiv.symm_apply_apply]
    · simp [hx]
  right_inv y := by
    apply Fin.ext; by_cases hy : y.val < m
    · simp only [hy, ↓reduceDIte, (g.symm ⟨y.val, hy⟩).isLt, Fin.eta, Equiv.apply_symm_apply]
    · simp [hy]

private def embedHigh2 {m : ℕ} (g : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (2 * m)) where
  toFun x := if hx : x.val < m then x
    else ⟨(g ⟨x.val - m, by omega⟩).val + m, by have := (g ⟨x.val - m, by omega⟩).isLt; omega⟩
  invFun y := if hy : y.val < m then y
    else ⟨(g.symm ⟨y.val - m, by omega⟩).val + m, by have := (g.symm ⟨y.val - m, by omega⟩).isLt; omega⟩
  left_inv x := by
    apply Fin.ext; by_cases hx : x.val < m
    · simp [hx]
    · have hlt : ¬ (g ⟨x.val - m, by omega⟩).val + m < m := by omega
      simp only [hx, ↓reduceDIte, hlt, Nat.add_sub_cancel, Fin.eta, Equiv.symm_apply_apply]; omega
  right_inv y := by
    apply Fin.ext; by_cases hy : y.val < m
    · simp [hy]
    · have hlt : ¬ (g.symm ⟨y.val - m, by omega⟩).val + m < m := by omega
      simp only [hy, ↓reduceDIte, hlt, Nat.add_sub_cancel, Fin.eta, Equiv.apply_symm_apply]; omega

private def swapHalves2 (m : ℕ) : Equiv.Perm (Fin (2 * m)) where
  toFun x := if hx : x.val < m then ⟨x.val + m, by omega⟩ else ⟨x.val - m, by omega⟩
  invFun y := if hy : y.val < m then ⟨y.val + m, by omega⟩ else ⟨y.val - m, by omega⟩
  left_inv x := by
    apply Fin.ext; by_cases hx : x.val < m
    · simp only [hx, ↓reduceDIte, show ¬ x.val + m < m by omega, Nat.add_sub_cancel]
    · simp only [hx, ↓reduceDIte, show x.val - m < m by omega]; omega
  right_inv y := by
    apply Fin.ext; by_cases hy : y.val < m
    · simp only [hy, ↓reduceDIte, show ¬ y.val + m < m by omega, Nat.add_sub_cancel]
    · simp only [hy, ↓reduceDIte, show y.val - m < m by omega]; omega

/-- The doubled block-lift `liftPerm2 g` is ALWAYS an even permutation (`sign = +1`). -/
theorem sign_liftPerm2 {m : ℕ} (g : Equiv.Perm (Fin m)) :
    Equiv.Perm.sign (liftPerm2 g) = 1 := by
  have hprod : liftPerm2 g = embedLow2 g * embedHigh2 g := by
    ext x
    simp only [Equiv.Perm.coe_mul, Function.comp_apply, liftPerm2, embedLow2, embedHigh2,
      Equiv.coe_fn_mk]
    by_cases hx : x.val < m
    · simp [hx]
    · have hlt : ¬ (g ⟨x.val - m, by omega⟩).val + m < m := by omega
      simp [hx, hlt]
  have hconj : embedHigh2 g = swapHalves2 m * embedLow2 g * (swapHalves2 m)⁻¹ := by
    ext x
    change (embedHigh2 g x).val = (swapHalves2 m (embedLow2 g ((swapHalves2 m).symm x))).val
    by_cases hx : x.val < m
    · have h1 : ¬ x.val + m < m := by omega
      simp [embedHigh2, embedLow2, swapHalves2, hx, h1]
    · have h1 : x.val - m < m := by omega
      have h2 : (g ⟨x.val - m, by omega⟩).val < m := (g ⟨x.val - m, by omega⟩).isLt
      simp [embedHigh2, embedLow2, swapHalves2, hx, h1, h2]
  rw [hprod, map_mul, hconj, map_mul, map_mul, map_inv]
  have hsq : ∀ u : ℤˣ, u * (u * 1) = 1 := fun u => by
    rcases Int.units_eq_one_or u with rfl | rfl <;> decide
  have hinv_cancel : ∀ a b : ℤˣ, a * (b * a * b⁻¹) = 1 := fun a b => by
    rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or b with rfl | rfl <;> decide
  exact hinv_cancel _ _

/-- Fiber-swap involution on `Fin (2 * m)` transposing `y ↔ y + m` for every `y ∈ s`. -/
def fiberSwapSet {m : ℕ} (s : Finset (Fin m)) : Equiv.Perm (Fin (2 * m)) where
  toFun x :=
    if hx : x.val < m then
      if ⟨x.val, hx⟩ ∈ s then ⟨x.val + m, by omega⟩ else x
    else
      if ⟨x.val - m, by omega⟩ ∈ s then ⟨x.val - m, by omega⟩ else x
  invFun y :=
    if hy : y.val < m then
      if ⟨y.val, hy⟩ ∈ s then ⟨y.val + m, by omega⟩ else y
    else
      if ⟨y.val - m, by omega⟩ ∈ s then ⟨y.val - m, by omega⟩ else y
  left_inv x := by
    apply Fin.ext
    by_cases hx : x.val < m
    · by_cases hmem : (⟨x.val, hx⟩ : Fin m) ∈ s
      · have hnot : ¬ x.val + m < m := by omega
        simp [hx, hmem, hnot]
      · simp [hx, hmem]
    · by_cases hmem : (⟨x.val - m, by omega⟩ : Fin m) ∈ s
      · have hlt : x.val - m < m := by omega
        simp [hx, hmem, hlt]; omega
      · simp [hx, hmem]
  right_inv y := by
    apply Fin.ext
    by_cases hy : y.val < m
    · by_cases hmem : (⟨y.val, hy⟩ : Fin m) ∈ s
      · have hnot : ¬ y.val + m < m := by omega
        simp [hy, hmem, hnot]
      · simp [hy, hmem]
    · by_cases hmem : (⟨y.val - m, by omega⟩ : Fin m) ∈ s
      · have hlt : y.val - m < m := by omega
        simp [hy, hmem, hlt]; omega
      · simp [hy, hmem]

/-- Exact sign of disjoint fiber transpositions: `sign (fiberSwapSet s) = (-1 : ℤˣ) ^ s.card`. -/
theorem sign_fiberSwapSet {m : ℕ} (s : Finset (Fin m)) :
    Equiv.Perm.sign (fiberSwapSet s) = (-1 : ℤˣ) ^ s.card := by
  induction s using Finset.cons_induction with
  | empty =>
    have h1 : fiberSwapSet (∅ : Finset (Fin m)) = 1 := by
      ext x; by_cases hx : x.val < m <;> simp [fiberSwapSet]
    rw [h1, map_one, Finset.card_empty, pow_zero]
  | cons y s hy ih =>
    have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h0 => by subst h0; exact Fin.elim0 y
    let lo : Fin (2 * m) := ⟨y.val, by omega⟩
    let hi : Fin (2 * m) := ⟨y.val + m, by omega⟩
    have hne : lo ≠ hi := fun h => by
      have := congrArg Fin.val h; dsimp only [lo, hi] at this; omega
    have hstep : fiberSwapSet (Finset.cons y s hy) = Equiv.swap lo hi * fiberSwapSet s := by
      ext x
      rw [Equiv.Perm.coe_mul, Function.comp_apply]
      by_cases hx : x.val < m
      · by_cases hxy : (⟨x.val, hx⟩ : Fin m) = y
        · have hmem_not : (⟨x.val, hx⟩ : Fin m) ∉ s := hxy ▸ hy
          have hxv : x.val = y.val := congrArg Fin.val hxy
          have hx_lo : x = lo := Fin.ext hxv
          have hmem_cons : (⟨x.val, hx⟩ : Fin m) ∈ Finset.cons y s hy := by rw [hxy]; simp
          simp only [fiberSwapSet, Equiv.coe_fn_mk, hx, ↓reduceDIte, hmem_cons, hmem_not, ↓reduceIte]
          rw [hx_lo, Equiv.swap_apply_left]
        · have hmem_iff : (⟨x.val, hx⟩ : Fin m) ∈ Finset.cons y s hy ↔ (⟨x.val, hx⟩ : Fin m) ∈ s := by
            simp [hxy]
          simp only [fiberSwapSet, Equiv.coe_fn_mk, hx, ↓reduceDIte, hmem_iff]
          by_cases hms : (⟨x.val, hx⟩ : Fin m) ∈ s
          · simp only [hms, ↓reduceIte]
            have hne1 : (⟨x.val + m, by omega⟩ : Fin (2 * m)) ≠ lo := fun h => by
              have := congrArg Fin.val h; dsimp only [lo] at this; omega
            have hne2 : (⟨x.val + m, by omega⟩ : Fin (2 * m)) ≠ hi := fun h => by
              have hv : x.val + m = y.val + m := congrArg Fin.val h
              exact hxy (Fin.ext (by dsimp only; omega))
            rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
          · simp only [hms, ↓reduceIte]
            have hne1 : x ≠ lo := fun h => hxy (Fin.ext (by have hv : x.val = y.val := congrArg Fin.val h; exact hv))
            have hne2 : x ≠ hi := fun h => by
              have hv : x.val = y.val + m := congrArg Fin.val h; omega
            rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
      · by_cases hxy : (⟨x.val - m, by omega⟩ : Fin m) = y
        · have hmem_not : (⟨x.val - m, by omega⟩ : Fin m) ∉ s := hxy ▸ hy
          have hxv : x.val - m = y.val := congrArg Fin.val hxy
          have hx_hi : x = hi := Fin.ext (by dsimp only [hi]; omega)
          have hmem_cons : (⟨x.val - m, by omega⟩ : Fin m) ∈ Finset.cons y s hy := by rw [hxy]; simp
          simp only [fiberSwapSet, Equiv.coe_fn_mk, hx, ↓reduceDIte, hmem_cons, hmem_not, ↓reduceIte]
          rw [hx_hi, Equiv.swap_apply_right]; dsimp only [lo, hi]; omega
        · have hmem_iff : (⟨x.val - m, by omega⟩ : Fin m) ∈ Finset.cons y s hy ↔
              (⟨x.val - m, by omega⟩ : Fin m) ∈ s := by simp [hxy]
          simp only [fiberSwapSet, Equiv.coe_fn_mk, hx, ↓reduceDIte, hmem_iff]
          by_cases hms : (⟨x.val - m, by omega⟩ : Fin m) ∈ s
          · simp only [hms, ↓reduceIte]
            have hne1 : (⟨x.val - m, by omega⟩ : Fin (2 * m)) ≠ lo := fun h =>
              hxy (Fin.ext (by have hv : x.val - m = y.val := congrArg Fin.val h; exact hv))
            have hne2 : (⟨x.val - m, by omega⟩ : Fin (2 * m)) ≠ hi := fun h => by
              have hv : x.val - m = y.val + m := congrArg Fin.val h; omega
            rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
          · simp only [hms, ↓reduceIte]
            have hne1 : x ≠ lo := fun h => by
              have hv : x.val = y.val := congrArg Fin.val h; omega
            have hne2 : x ≠ hi := fun h => by
              have hv : x.val = y.val + m := congrArg Fin.val h
              exact hxy (Fin.ext (by dsimp only; omega))
            rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
    rw [hstep, map_mul, Equiv.Perm.sign_swap hne, ih, Finset.card_cons, pow_succ']

/-- **Exact Lift-Sign Identity for `affParityPerm`**:
for every odd `a, d` and every `k : ℕ`,
`Equiv.Perm.sign (affParityPerm a d ha hd (k + 1)) = (-1 : ℤˣ) ^ #{x : Fin (2^k) | affIter a d k x.val % 2 = 1}`. -/
theorem affParityPerm_sign_succ (a d : ℕ) (ha : a % 2 = 1) (hd : d % 2 = 1) (k : ℕ) :
    Equiv.Perm.sign (affParityPerm a d ha hd (k + 1)) =
      (-1 : ℤˣ) ^ ((Finset.univ : Finset (Fin (2 ^ k))).filter
        (fun x => affIter a d k x.val % 2 = 1)).card := by
  let e : Fin (2 ^ (k + 1)) ≃ Fin (2 * 2 ^ k) := finCongr (pow_succ' 2 k)
  let s : Finset (Fin (2 ^ k)) :=
    Finset.univ.filter fun y : Fin (2 ^ k) =>
      affIter a d k ((affParityPerm a d ha hd k).symm y).val % 2 = 1
  have hconj : (e.permCongr) (affParityPerm a d ha hd (k + 1)) =
      fiberSwapSet s * liftPerm2 (affParityPerm a d ha hd k) := by
    ext x
    rw [Equiv.Perm.coe_mul, Function.comp_apply]
    change (affParityPerm a d ha hd (k + 1) (e.symm x)).val =
      (fiberSwapSet s (liftPerm2 (affParityPerm a d ha hd k) x)).val
    rw [affParityPerm_val]
    have hex : (e.symm x).val = x.val := rfl
    rw [hex]
    by_cases hx : x.val < 2 ^ k
    · have hlift : liftPerm2 (affParityPerm a d ha hd k) x =
          ⟨(affParityPerm a d ha hd k ⟨x.val, hx⟩).val,
            by have := (affParityPerm a d ha hd k ⟨x.val, hx⟩).isLt; omega⟩ := by
        apply Fin.ext; simp [liftPerm2, hx]
      rw [hlift]
      have hy_lt : (affParityPerm a d ha hd k ⟨x.val, hx⟩).val < 2 ^ k :=
        (affParityPerm a d ha hd k ⟨x.val, hx⟩).isLt
      have hmem : (⟨(affParityPerm a d ha hd k ⟨x.val, hx⟩).val, hy_lt⟩ : Fin (2 ^ k)) ∈ s ↔
          affIter a d k x.val % 2 = 1 := by
        simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, Fin.eta, Equiv.symm_apply_apply]
      rw [affParityCode_succ]
      simp only [fiberSwapSet, Equiv.coe_fn_mk, hy_lt, ↓reduceDIte, hmem]
      by_cases hodd : affIter a d k x.val % 2 = 1
      · simp [hodd, affParityPerm_val]
      · have hev : affIter a d k x.val % 2 = 0 := by omega
        simp [hev, affParityPerm_val]
    · have hx_sub : x.val - 2 ^ k < 2 ^ k := by omega
      have hx_eq : x.val = (x.val - 2 ^ k) + 2 ^ k := by omega
      have hlift : liftPerm2 (affParityPerm a d ha hd k) x =
          ⟨(affParityPerm a d ha hd k ⟨x.val - 2 ^ k, hx_sub⟩).val + 2 ^ k,
            by have := (affParityPerm a d ha hd k ⟨x.val - 2 ^ k, hx_sub⟩).isLt; omega⟩ := by
        apply Fin.ext; simp [liftPerm2, hx]
      rw [hlift]
      have hnot_lt : ¬ (affParityPerm a d ha hd k ⟨x.val - 2 ^ k, hx_sub⟩).val + 2 ^ k < 2 ^ k := by omega
      have hmem : (⟨(affParityPerm a d ha hd k ⟨x.val - 2 ^ k, hx_sub⟩).val + 2 ^ k - 2 ^ k,
          by have := (affParityPerm a d ha hd k ⟨x.val - 2 ^ k, hx_sub⟩).isLt; omega⟩ : Fin (2 ^ k)) ∈ s ↔
          affIter a d k (x.val - 2 ^ k) % 2 = 1 := by
        have heta : (⟨(affParityPerm a d ha hd k ⟨x.val - 2 ^ k, hx_sub⟩).val + 2 ^ k - 2 ^ k,
            by have := (affParityPerm a d ha hd k ⟨x.val - 2 ^ k, hx_sub⟩).isLt; omega⟩ : Fin (2 ^ k)) =
            affParityPerm a d ha hd k ⟨x.val - 2 ^ k, hx_sub⟩ := by apply Fin.ext; simp
        simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, heta, Equiv.symm_apply_apply]
      conv_lhs => rw [hx_eq, affParityCode_add_pow_two_succ ha hd]
      simp only [fiberSwapSet, Equiv.coe_fn_mk, hnot_lt, ↓reduceDIte, hmem]
      by_cases hodd : affIter a d k (x.val - 2 ^ k) % 2 = 1
      · simp [hodd, affParityPerm_val]
      · have hev : affIter a d k (x.val - 2 ^ k) % 2 = 0 := by omega
        simp [hev, affParityPerm_val]
  have hsign_e : Equiv.Perm.sign ((e.permCongr) (affParityPerm a d ha hd (k + 1))) =
      Equiv.Perm.sign (affParityPerm a d ha hd (k + 1)) := Equiv.Perm.sign_permCongr e _
  rw [← hsign_e, hconj, map_mul, sign_fiberSwapSet, sign_liftPerm2, mul_one]
  congr 1
  refine Finset.card_bij (fun y _ => (affParityPerm a d ha hd k).symm y) ?_ ?_ ?_
  · intro y hy
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    exact hy
  · intro y₁ _ y₂ _ heq
    exact (affParityPerm a d ha hd k).symm.injective heq
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    refine ⟨affParityPerm a d ha hd k x, ?_, Equiv.symm_apply_apply _ x⟩
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]
    exact hx

/-- **Exact Floor-Sum Identity**: for odd `a`, any `c : ℕ`, and any `M = 2^r ≥ 1`,
`∑_{m < M} (a * m + c) / M = ((a - 1) / 2) * (M - 1) + c` (exact in `ℕ`!). -/
theorem sum_floor_odd_linear_div_pow_two {a : ℕ} (ha : a % 2 = 1) (c r : ℕ) :
    ∑ m ∈ Finset.range (2 ^ r), (a * m + c) / 2 ^ r =
      (a - 1) / 2 * (2 ^ r - 1) + c := by
  set M := 2 ^ r
  have hM_pos : 0 < M := Nat.pow_pos (by decide)
  have hcop : Nat.Coprime a M :=
    Nat.Coprime.pow_right r (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).symm
  have hrem_sum : ∑ m ∈ Finset.range M, (a * m + c) % M = ∑ m ∈ Finset.range M, m := by
    refine Finset.sum_bij (fun m _ => (a * m + c) % M) ?_ ?_ ?_ fun _ _ => rfl
    · intro m _; exact Finset.mem_range.mpr (Nat.mod_lt _ hM_pos)
    · intro m₁ hm₁ m₂ hm₂ heq
      have h1 : m₁ < M := Finset.mem_range.mp hm₁
      have h2 : m₂ < M := Finset.mem_range.mp hm₂
      have hzm : ((a * m₁ + c : ℕ) : ZMod M) = ((a * m₂ + c : ℕ) : ZMod M) := by
        rw [← ZMod.natCast_mod, heq, ZMod.natCast_mod]
      push_cast at hzm
      have hmul : (a : ZMod M) * (m₁ : ZMod M) = (a : ZMod M) * (m₂ : ZMod M) :=
        add_right_cancel hzm
      have hu : IsUnit (a : ZMod M) := ⟨ZMod.unitOfCoprime a hcop, rfl⟩
      have hcast : (m₁ : ZMod M) = (m₂ : ZMod M) := hu.mul_left_cancel hmul
      have hmod := (ZMod.natCast_eq_natCast_iff' m₁ m₂ M).mp hcast
      rwa [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod
    · intro y hy
      have hy_lt : y < M := Finset.mem_range.mp hy
      have hu : IsUnit (a : ZMod M) := ⟨ZMod.unitOfCoprime a hcop, rfl⟩
      let xZ : ZMod M := (a : ZMod M)⁻¹ * ((y : ZMod M) - (c : ZMod M))
      have : NeZero M := ⟨hM_pos.ne'⟩
      refine ⟨xZ.val, Finset.mem_range.mpr (ZMod.val_lt xZ), ?_⟩
      have hzm : ((a * xZ.val + c : ℕ) : ZMod M) = (y : ZMod M) := by
        push_cast
        rw [ZMod.natCast_zmod_val]
        dsimp only [xZ]
        rw [← mul_assoc, ZMod.mul_inv_of_unit _ hu, one_mul, sub_add_cancel]
      have hmod := (ZMod.natCast_eq_natCast_iff' (a * xZ.val + c) y M).mp hzm
      rwa [Nat.mod_eq_of_lt hy_lt] at hmod
  have hdiv_mod : M * (∑ m ∈ Finset.range M, (a * m + c) / M) +
      ∑ m ∈ Finset.range M, (a * m + c) % M = ∑ m ∈ Finset.range M, (a * m + c) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ => Nat.div_add_mod (a * m + c) M
  have hrhs : ∑ m ∈ Finset.range M, (a * m + c) =
      a * (∑ m ∈ Finset.range M, m) + M * c := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, smul_eq_mul]
  rw [hrem_sum, hrhs] at hdiv_mod
  have htri : 2 * (∑ m ∈ Finset.range M, m) = M * (M - 1) := by
    rw [Finset.sum_range_id]
    have h2dvd : 2 ∣ M * (M - 1) := by
      rcases Nat.even_or_odd M with ⟨t, ht⟩ | ⟨t, ht⟩
      · exact ⟨t * (M - 1), by rw [ht]; ring⟩
      · exact ⟨M * t, by rw [ht]; simp only [Nat.add_sub_cancel]; ring⟩
    exact Nat.mul_div_cancel' h2dvd
  have h2eq : 2 * (M * (∑ m ∈ Finset.range M, (a * m + c) / M)) =
      2 * (M * ((a - 1) / 2 * (M - 1) + c)) := by
    have ha1 : 2 * ((a - 1) / 2) = a - 1 := by omega
    have h1 : (a - 1) * (∑ m ∈ Finset.range M, m) + M * c =
        M * (∑ m ∈ Finset.range M, (a * m + c) / M) := by
      have ha_pos : 1 ≤ a := by omega
      zify [ha_pos] at hdiv_mod ⊢; linarith
    calc 2 * (M * (∑ m ∈ Finset.range M, (a * m + c) / M))
        = 2 * ((a - 1) * (∑ m ∈ Finset.range M, m) + M * c) := by rw [h1]
      _ = (a - 1) * (2 * (∑ m ∈ Finset.range M, m)) + 2 * (M * c) := by ring
      _ = (a - 1) * (M * (M - 1)) + 2 * (M * c) := by rw [htri]
      _ = (2 * ((a - 1) / 2)) * (M * (M - 1)) + 2 * (M * c) := by rw [ha1]
      _ = 2 * (M * ((a - 1) / 2 * (M - 1) + c)) := by ring
  have heq_mul : M * (∑ m ∈ Finset.range M, (a * m + c) / M) =
      M * ((a - 1) / 2 * (M - 1) + c) := by omega
  exact Nat.eq_of_mul_eq_mul_left hM_pos heq_mul

/-- Exact mod-`2` odd-iterate count identity: for every odd `a, d` and every `k ≥ 1`,
`#{x < 2^k | affIter a d k x % 2 = 1} % 2 = ((a - 1) / 2 * (2^(k - 1) - 1) + (a + d) / 2) % 2`. -/
theorem affOddIterCount_mod_two {a d : ℕ} (ha : a % 2 = 1) (hd : d % 2 = 1) {k : ℕ} (hk : 1 ≤ k) :
    ((Finset.univ : Finset (Fin (2 ^ k))).filter
      (fun x => affIter a d k x.val % 2 = 1)).card % 2 =
    ((a - 1) / 2 * (2 ^ (k - 1) - 1) + (a + d) / 2) % 2 := by
  obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  set M := 2 ^ r
  have hM_pos : 0 < M := Nat.pow_pos (by decide)
  have hcard_sum : ((Finset.univ : Finset (Fin (2 ^ (r + 1)))).filter
      (fun x => affIter a d (r + 1) x.val % 2 = 1)).card =
      ∑ x ∈ Finset.range (2 * M), (affIter a d (r + 1) x % 2) := by
    have h1 : ((Finset.univ : Finset (Fin (2 ^ (r + 1)))).filter
        (fun x => affIter a d (r + 1) x.val % 2 = 1)).card =
        ∑ x : Fin (2 ^ (r + 1)), if affIter a d (r + 1) x.val % 2 = 1 then 1 else 0 := by
      rw [Finset.sum_boole, Nat.cast_id]
    rw [h1, Fin.sum_univ_eq_sum_range (fun x => if affIter a d (r + 1) x % 2 = 1 then 1 else 0),
        show 2 ^ (r + 1) = 2 * M by rw [pow_succ']]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h : affIter a d (r + 1) x % 2 = 1
    · simp [h]
    · simp [h]; omega
  rw [hcard_sum]
  have hsplit_eo : ∑ x ∈ Finset.range (2 * M), (affIter a d (r + 1) x % 2) =
      (∑ m ∈ Finset.range M, (affIter a d (r + 1) (2 * m) % 2)) +
      (∑ m ∈ Finset.range M, (affIter a d (r + 1) (2 * m + 1) % 2)) := by
    clear hcard_sum
    induction M with
    | zero => simp
    | succ M ih =>
      rw [show 2 * (M + 1) = 2 * M + 2 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_succ, Finset.sum_range_succ, ih]
      ring
  have heven_sum : ∑ m ∈ Finset.range M, (affIter a d (r + 1) (2 * m) % 2) =
      ∑ m ∈ Finset.range M, (affIter a d r m % 2) := by
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [affIter_succ]
    have hs : affCompStep a d (2 * m) = m := by
      unfold affCompStep; simp [Nat.mul_mod_right]
    rw [hs]
  have hcop : Nat.Coprime a M :=
    Nat.Coprime.pow_right r (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).symm
  set c := (a + d) / 2
  have hodd_step : ∀ m, affCompStep a d (2 * m + 1) = a * m + c := fun m => by
    unfold affCompStep
    have hmod : (2 * m + 1) % 2 = 1 := by omega
    simp only [hmod, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
    dsimp only [c]
    have h2 : a * (2 * m + 1) + d = 2 * (a * m) + (a + d) := by ring
    rw [h2, Nat.mul_add_div (by decide)]
  have hodd_sum_mod : (∑ m ∈ Finset.range M, (affIter a d (r + 1) (2 * m + 1) % 2)) % 2 =
      ((∑ m ∈ Finset.range M, (affIter a d r ((a * m + c) % M) % 2)) +
       (∑ m ∈ Finset.range M, ((a * m + c) / M))) % 2 := by
    have hterm_mod : ∀ m ∈ Finset.range M,
        (((affIter a d (r + 1) (2 * m + 1) % 2 : ℕ) : ZMod 2)) =
          ((affIter a d r ((a * m + c) % M) % 2 : ℕ) : ZMod 2) +
          (((a * m + c) / M : ℕ) : ZMod 2) := fun m _ => by
      rw [affIter_succ, hodd_step]
      have hdm : a * m + c = (a * m + c) % M + M * ((a * m + c) / M) := (Nat.mod_add_div _ _).symm
      conv_lhs => rw [hdm, affIter_add_pow_two_mul ha hd r _ ((a * m + c) / M)]
      have ha_odd : a ^ affOddCount a d r ((a * m + c) % M) % 2 = 1 := by
        rcases Odd.pow (⟨a / 2, by omega⟩ : Odd a) (n := affOddCount a d r ((a * m + c) % M)) with ⟨t, ht⟩
        omega
      have hmod2 : (affIter a d r ((a * m + c) % M) +
          a ^ affOddCount a d r ((a * m + c) % M) * ((a * m + c) / M)) % 2 =
          (affIter a d r ((a * m + c) % M) % 2 + ((a * m + c) / M)) % 2 := by
        rw [Nat.add_mod, Nat.mul_mod, ha_odd, one_mul, Nat.mod_mod]
        omega
      rw [hmod2, ZMod.natCast_mod, Nat.cast_add]
    have hzm : ((∑ m ∈ Finset.range M, (affIter a d (r + 1) (2 * m + 1) % 2) : ℕ) : ZMod 2) =
        (((∑ m ∈ Finset.range M, (affIter a d r ((a * m + c) % M) % 2)) +
          (∑ m ∈ Finset.range M, ((a * m + c) / M)) : ℕ) : ZMod 2) := by
      push_cast
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl hterm_mod
    exact (ZMod.natCast_eq_natCast_iff' _ _ 2).mp hzm
  have hbij_sum : ∑ m ∈ Finset.range M, (affIter a d r ((a * m + c) % M) % 2) =
      ∑ m ∈ Finset.range M, (affIter a d r m % 2) := by
    refine Finset.sum_bij (fun m _ => (a * m + c) % M) ?_ ?_ ?_ fun _ _ => rfl
    · intro m _; exact Finset.mem_range.mpr (Nat.mod_lt _ hM_pos)
    · intro m₁ hm₁ m₂ hm₂ heq
      have h1 : m₁ < M := Finset.mem_range.mp hm₁
      have h2 : m₂ < M := Finset.mem_range.mp hm₂
      have hzm : ((a * m₁ + c : ℕ) : ZMod M) = ((a * m₂ + c : ℕ) : ZMod M) := by
        rw [← ZMod.natCast_mod, heq, ZMod.natCast_mod]
      push_cast at hzm
      have hmul : (a : ZMod M) * (m₁ : ZMod M) = (a : ZMod M) * (m₂ : ZMod M) := add_right_cancel hzm
      have hu : IsUnit (a : ZMod M) := ⟨ZMod.unitOfCoprime a hcop, rfl⟩
      have hmod := (ZMod.natCast_eq_natCast_iff' m₁ m₂ M).mp (hu.mul_left_cancel hmul)
      rwa [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod
    · intro y hy
      have hy_lt : y < M := Finset.mem_range.mp hy
      have hu : IsUnit (a : ZMod M) := ⟨ZMod.unitOfCoprime a hcop, rfl⟩
      have : NeZero M := ⟨hM_pos.ne'⟩
      let xZ : ZMod M := (a : ZMod M)⁻¹ * ((y : ZMod M) - (c : ZMod M))
      refine ⟨xZ.val, Finset.mem_range.mpr (ZMod.val_lt xZ), ?_⟩
      have hzm : ((a * xZ.val + c : ℕ) : ZMod M) = (y : ZMod M) := by
        push_cast; rw [ZMod.natCast_zmod_val]; dsimp only [xZ]
        rw [← mul_assoc, ZMod.mul_inv_of_unit _ hu, one_mul, sub_add_cancel]
      have hmod := (ZMod.natCast_eq_natCast_iff' (a * xZ.val + c) y M).mp hzm
      rwa [Nat.mod_eq_of_lt hy_lt] at hmod
  rw [hsplit_eo, Nat.add_mod, hodd_sum_mod, heven_sum, hbij_sum,
      sum_floor_odd_linear_div_pow_two ha c r]
  dsimp only [c]
  set S := ∑ m ∈ Finset.range M, (affIter a d r m % 2)
  set K := (a - 1) / 2 * (2 ^ r - 1) + (a + d) / 2
  omega

private lemma neg_one_pow_eq_mod_two (m n : ℕ) (h : m % 2 = n % 2) :
    (-1 : ℤˣ) ^ m = (-1 : ℤˣ) ^ n := by
  have hpow : ∀ k : ℕ, (-1 : ℤˣ) ^ k = (-1 : ℤˣ) ^ (k % 2) := fun k => by
    conv_lhs => rw [← Nat.div_add_mod k 2, pow_add, pow_mul]
    simp
  rw [hpow m, hpow n, h]

/-- **Theorem 1.1 (`affParityPerm_sign`) — Universal Permutation Sign Theorem for `(a x + d)/2`**:
for EVERY odd `a, d`:
- `n = 1`: `sign (affParityPerm a d ha hd 1) = 1`,
- `n = 2`: `sign (affParityPerm a d ha hd 2) = (-1 : ℤˣ) ^ ((a + d) / 2)`,
- **for EVERY `n ≥ 3`**: `sign (affParityPerm a d ha hd n) = (-1 : ℤˣ) ^ ((d + 1) / 2)` —
  completely independent of BOTH `n` and `a`! -/
theorem affParityPerm_sign (a d : ℕ) (ha : a % 2 = 1) (hd : d % 2 = 1) :
    Equiv.Perm.sign (affParityPerm a d ha hd 1) = 1 ∧
    Equiv.Perm.sign (affParityPerm a d ha hd 2) = (-1 : ℤˣ) ^ ((a + d) / 2) ∧
    ∀ n : ℕ, 3 ≤ n → Equiv.Perm.sign (affParityPerm a d ha hd n) = (-1 : ℤˣ) ^ ((d + 1) / 2) := by
  refine ⟨?_, ?_, ?_⟩
  · have h1 : affParityPerm a d ha hd 1 = 1 := by
      ext x; rw [affParityPerm_val]; unfold affParityCode
      simp only [Finset.sum_range_one, affIter_zero, pow_zero, mul_one, Equiv.Perm.coe_one, id_eq]
      have := x.isLt; omega
    rw [h1, map_one]
  · rw [affParityPerm_sign_succ a d ha hd 1]
    apply neg_one_pow_eq_mod_two
    simpa using affOddIterCount_mod_two ha hd (k := 1) le_rfl
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [affParityPerm_sign_succ a d ha hd k]
    apply neg_one_pow_eq_mod_two
    rw [affOddIterCount_mod_two ha hd (by omega)]
    have h2dvd : 2 ∣ 2 ^ (k - 1) := dvd_pow_self 2 (by omega)
    rcases h2dvd with ⟨t, ht⟩
    have ht1 : 1 ≤ t := Nat.pos_of_ne_zero fun h0 => by
      rw [h0, mul_zero] at ht
      exact (Nat.pow_pos (a := 2) (n := k - 1) (by decide)).ne' ht
    rw [ht]
    have hmod_eq : ((a - 1) / 2 * (2 * t - 1) + (a + d) / 2) % 2 = ((d + 1) / 2) % 2 := by
      have ht2 : 1 ≤ 2 * t := by omega
      have h1 : (a - 1) / 2 * (2 * t - 1) + (a + d) / 2 =
          2 * ((a - 1) / 2 * (t - 1)) + ((a - 1) / 2 + (a + d) / 2) := by
        zify [ht1, ht2]; ring
      rw [h1, Nat.mul_add_mod_self_left]
      omega
    exact hmod_eq

/-- **Collatz Odd-Permutation Theorem**: for EVERY `n ≥ 3`, the compressed Collatz conjugacy
permutation `collatzParityPerm n` (and `collatzConjEquiv n`) is ALWAYS an ODD permutation (`sign = -1`)! -/
theorem collatzParityPerm_sign_neg_one {n : ℕ} (hn : 3 ≤ n) :
    Equiv.Perm.sign (collatzParityPerm n) = -1 := by
  have h := (affParityPerm_sign 3 1 (by decide) (by decide)).2.2 n hn
  simpa [collatzParityPerm] using h

theorem collatz_3x_plus_d_signs {n : ℕ} (hn : 3 ≤ n) :
    Equiv.Perm.sign (affParityPerm 3 1 (by decide) (by decide) n) = -1 ∧
    Equiv.Perm.sign (affParityPerm 3 3 (by decide) (by decide) n) = 1 ∧
    Equiv.Perm.sign (affParityPerm 3 5 (by decide) (by decide) n) = -1 ∧
    Equiv.Perm.sign (affParityPerm 3 7 (by decide) (by decide) n) = 1 :=
  ⟨by rw [(affParityPerm_sign 3 1 (by decide) (by decide)).2.2 n hn]; decide,
   by rw [(affParityPerm_sign 3 3 (by decide) (by decide)).2.2 n hn]; decide,
   by rw [(affParityPerm_sign 3 5 (by decide) (by decide)).2.2 n hn]; decide,
   by rw [(affParityPerm_sign 3 7 (by decide) (by decide)).2.2 n hn]; decide⟩

/-! ### Exact `p = 3` Matthews–Watts Conjugacy Permutation & Sign Recurrence -/

/-- Finite-level `3`-adic conjugacy permutation `mw3ConjPerm M h3 hcop k : Equiv.Perm (Fin (3^k))`
induced by `mwWordEquiv` + base-`3` packing `packDigits 3 k`. -/
noncomputable def mw3ConjPerm (M : MatthewsWattsMap) (h3 : M.d = 3) (hcop : M.IsCoprime) (k : ℕ) :
    Equiv.Perm (Fin (3 ^ k)) :=
  let e1 : Fin (3 ^ k) ≃ Fin (M.d ^ k) := finCongr (congrArg (· ^ k) h3.symm)
  let eWord : Fin (M.d ^ k) ≃ (Fin k → Fin M.d) := mwWordEquiv M hcop k
  let eFin3 : (Fin k → Fin M.d) ≃ (Fin k → Fin 3) :=
    Equiv.arrowCongr (Equiv.refl (Fin k)) (finCongr h3)
  let fPack : (Fin k → Fin 3) → Fin (3 ^ k) := fun w => ⟨packDigits 3 k w, packDigits_lt (p := 3) k w⟩
  have hfPack_inj : Function.Injective fPack := fun _ _ heq =>
    packDigits_injective (p := 3) k (congrArg Fin.val heq)
  let ePack : (Fin k → Fin 3) ≃ Fin (3 ^ k) :=
    Equiv.ofBijective fPack (Fintype.bijective_iff_injective_and_card fPack |>.mpr ⟨hfPack_inj, by simp⟩)
  ((e1.trans eWord).trans eFin3).trans ePack

theorem mw3ConjPerm_val (M : MatthewsWattsMap) (h3 : M.d = 3) (hcop : M.IsCoprime)
    (k : ℕ) (x : Fin (3 ^ k)) :
    (mw3ConjPerm M h3 hcop k x).val =
      packDigits 3 k (fun j => finCongr h3 (mwWord M k (x.val : ℤ) j)) := by
  simp only [mw3ConjPerm, Equiv.trans_apply, Equiv.ofBijective_apply, finCongr_apply,
    Fin.val_cast, mwWordEquiv]
  rfl

/-- `3`-block lifted permutation on `Fin (3 * m)` applying `g` identically on `[0, m)`, `[m, 2m)`, `[2m, 3m)`. -/
def liftPerm3 {m : ℕ} (g : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (3 * m)) where
  toFun x :=
    have hm : 0 < m := Nat.pos_of_ne_zero fun h0 => by subst h0; exact Fin.elim0 x
    ⟨(g ⟨x.val % m, Nat.mod_lt _ hm⟩).val + (x.val / m) * m, by
      have hlt := (g ⟨x.val % m, Nat.mod_lt _ hm⟩).isLt
      have hq : x.val / m < 3 := Nat.div_lt_of_lt_mul (by have := x.isLt; omega)
      nlinarith⟩
  invFun y :=
    have hm : 0 < m := Nat.pos_of_ne_zero fun h0 => by subst h0; exact Fin.elim0 y
    ⟨(g.symm ⟨y.val % m, Nat.mod_lt _ hm⟩).val + (y.val / m) * m, by
      have hlt := (g.symm ⟨y.val % m, Nat.mod_lt _ hm⟩).isLt
      have hq : y.val / m < 3 := Nat.div_lt_of_lt_mul (by have := y.isLt; omega)
      nlinarith⟩
  left_inv x := by
    have hm : 0 < m := Nat.pos_of_ne_zero fun h0 => by subst h0; exact Fin.elim0 x
    apply Fin.ext
    dsimp only
    have hlt := (g ⟨x.val % m, Nat.mod_lt _ hm⟩).isLt
    have hmod : ((g ⟨x.val % m, Nat.mod_lt _ hm⟩).val + (x.val / m) * m) % m =
        (g ⟨x.val % m, Nat.mod_lt _ hm⟩).val := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
    have hdiv : ((g ⟨x.val % m, Nat.mod_lt _ hm⟩).val + (x.val / m) * m) / m = x.val / m := by
      rw [Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt hlt, zero_add]
    have heta : (⟨((g ⟨x.val % m, Nat.mod_lt _ hm⟩).val + (x.val / m) * m) % m,
        Nat.mod_lt _ hm⟩ : Fin m) = g ⟨x.val % m, Nat.mod_lt _ hm⟩ := Fin.ext hmod
    rw [heta, hdiv, Equiv.symm_apply_apply]
    have h := Nat.mod_add_div x.val m; nlinarith
  right_inv y := by
    have hm : 0 < m := Nat.pos_of_ne_zero fun h0 => by subst h0; exact Fin.elim0 y
    apply Fin.ext
    dsimp only
    have hlt := (g.symm ⟨y.val % m, Nat.mod_lt _ hm⟩).isLt
    have hmod : ((g.symm ⟨y.val % m, Nat.mod_lt _ hm⟩).val + (y.val / m) * m) % m =
        (g.symm ⟨y.val % m, Nat.mod_lt _ hm⟩).val := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
    have hdiv : ((g.symm ⟨y.val % m, Nat.mod_lt _ hm⟩).val + (y.val / m) * m) / m = y.val / m := by
      rw [Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt hlt, zero_add]
    have heta : (⟨((g.symm ⟨y.val % m, Nat.mod_lt _ hm⟩).val + (y.val / m) * m) % m,
        Nat.mod_lt _ hm⟩ : Fin m) = g.symm ⟨y.val % m, Nat.mod_lt _ hm⟩ := Fin.ext hmod
    rw [heta, hdiv, Equiv.apply_symm_apply]
    have h := Nat.mod_add_div y.val m; nlinarith

/-- `liftPerm3` is a group homomorphism preserving permutation sign: `sign (liftPerm3 g) = sign g`. -/
theorem sign_liftPerm3 {m : ℕ} (g : Equiv.Perm (Fin m)) :
    Equiv.Perm.sign (liftPerm3 g) = Equiv.Perm.sign g := by
  have hmul : ∀ g₁ g₂ : Equiv.Perm (Fin m), liftPerm3 (g₁ * g₂) = liftPerm3 g₁ * liftPerm3 g₂ := by
    intro g₁ g₂; ext x
    have hm : 0 < m := Nat.pos_of_ne_zero fun h0 => by subst h0; exact Fin.elim0 x
    rw [Equiv.Perm.coe_mul, Function.comp_apply]
    dsimp only [liftPerm3, Equiv.coe_fn_mk]
    have hlt := (g₂ ⟨x.val % m, Nat.mod_lt _ hm⟩).isLt
    have hmod : ((g₂ ⟨x.val % m, Nat.mod_lt _ hm⟩).val + x.val / m * m) % m =
        (g₂ ⟨x.val % m, Nat.mod_lt _ hm⟩).val := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
    have hdiv : ((g₂ ⟨x.val % m, Nat.mod_lt _ hm⟩).val + x.val / m * m) / m = x.val / m := by
      rw [Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt hlt, zero_add]
    have heta : (⟨((g₂ ⟨x.val % m, Nat.mod_lt _ hm⟩).val + x.val / m * m) % m,
        Nat.mod_lt _ hm⟩ : Fin m) = g₂ ⟨x.val % m, Nat.mod_lt _ hm⟩ := Fin.ext hmod
    rw [heta, hdiv]; rfl
  have hone : liftPerm3 (1 : Equiv.Perm (Fin m)) = 1 := by
    ext x
    have hm : 0 < m := Nat.pos_of_ne_zero fun h0 => by subst h0; exact Fin.elim0 x
    change x.val % m + (x.val / m) * m = x.val
    have h := Nat.mod_add_div x.val m; nlinarith
  induction g using Equiv.Perm.swap_induction_on with
  | one => rw [hone, map_one, map_one]
  | swap_mul f a b hab ih =>
    rw [hmul, map_mul, map_mul, ih]
    congr 1
    let a0 : Fin (3 * m) := ⟨a.val, by have := a.isLt; omega⟩
    let b0 : Fin (3 * m) := ⟨b.val, by have := b.isLt; omega⟩
    let a1 : Fin (3 * m) := ⟨a.val + m, by have := a.isLt; omega⟩
    let b1 : Fin (3 * m) := ⟨b.val + m, by have := b.isLt; omega⟩
    let a2 : Fin (3 * m) := ⟨a.val + 2 * m, by have := a.isLt; omega⟩
    let b2 : Fin (3 * m) := ⟨b.val + 2 * m, by have := b.isLt; omega⟩
    have hne0 : a0 ≠ b0 := fun h => by have hv : a0.val = b0.val := congrArg Fin.val h; exact hab (Fin.ext hv)
    have hne1 : a1 ≠ b1 := fun h => hab (Fin.ext (by have hv : a.val + m = b.val + m := congrArg Fin.val h; omega))
    have hne2 : a2 ≠ b2 := fun h => hab (Fin.ext (by have hv : a.val + 2 * m = b.val + 2 * m := congrArg Fin.val h; omega))
    have hswap3 : liftPerm3 (Equiv.swap a b) =
        Equiv.swap a0 b0 * (Equiv.swap a1 b1 * Equiv.swap a2 b2) := by
      ext x
      have hm : 0 < m := Nat.pos_of_ne_zero fun h0 => by subst h0; exact Fin.elim0 x
      rw [Equiv.Perm.coe_mul, Equiv.Perm.coe_mul, Function.comp_apply, Function.comp_apply]
      dsimp only [liftPerm3, Equiv.coe_fn_mk]
      have hq : x.val / m < 3 := Nat.div_lt_of_lt_mul (by have := x.isLt; omega)
      have hdm : x.val = x.val % m + (x.val / m) * m := by
        have h := Nat.mod_add_div x.val m; nlinarith
      have hne_val : a.val ≠ b.val := fun h => hab (Fin.ext h)
      have ha_lt := a.isLt; have hb_lt := b.isLt
      have hmod_lt := Nat.mod_lt x.val hm
      set q := x.val / m
      interval_cases q
      · have hne_a1 : x ≠ a1 := fun h => by have := congrArg Fin.val h; dsimp only [a1] at this; omega
        have hne_b1 : x ≠ b1 := fun h => by have := congrArg Fin.val h; dsimp only [b1] at this; omega
        have hne_a2 : x ≠ a2 := fun h => by have := congrArg Fin.val h; dsimp only [a2] at this; omega
        have hne_b2 : x ≠ b2 := fun h => by have := congrArg Fin.val h; dsimp only [b2] at this; omega
        rw [Equiv.swap_apply_of_ne_of_ne hne_a2 hne_b2, Equiv.swap_apply_of_ne_of_ne hne_a1 hne_b1]
        by_cases hxa : x.val % m = a.val
        · have hx0 : x = a0 := Fin.ext (by dsimp only [a0]; omega)
          have hfa : (⟨x.val % m, hmod_lt⟩ : Fin m) = a := Fin.ext hxa
          rw [hfa, hx0, Equiv.swap_apply_left, Equiv.swap_apply_left]; dsimp only [b0]; omega
        · by_cases hxb : x.val % m = b.val
          · have hx0 : x = b0 := Fin.ext (by dsimp only [b0]; omega)
            have hfb : (⟨x.val % m, hmod_lt⟩ : Fin m) = b := Fin.ext hxb
            rw [hfb, hx0, Equiv.swap_apply_right, Equiv.swap_apply_right]; dsimp only [a0]; omega
          · have hne_a0 : x ≠ a0 := fun h => hxa (by have := congrArg Fin.val h; dsimp only [a0] at this; omega)
            have hne_b0 : x ≠ b0 := fun h => hxb (by have := congrArg Fin.val h; dsimp only [b0] at this; omega)
            have hfa : (⟨x.val % m, hmod_lt⟩ : Fin m) ≠ a := fun h => hxa (congrArg Fin.val h)
            have hfb : (⟨x.val % m, hmod_lt⟩ : Fin m) ≠ b := fun h => hxb (congrArg Fin.val h)
            rw [Equiv.swap_apply_of_ne_of_ne hfa hfb, Equiv.swap_apply_of_ne_of_ne hne_a0 hne_b0]
            dsimp only; omega
      · have hne_a2 : x ≠ a2 := fun h => by have := congrArg Fin.val h; dsimp only [a2] at this; omega
        have hne_b2 : x ≠ b2 := fun h => by have := congrArg Fin.val h; dsimp only [b2] at this; omega
        rw [Equiv.swap_apply_of_ne_of_ne hne_a2 hne_b2]
        by_cases hxa : x.val % m = a.val
        · have hx1 : x = a1 := Fin.ext (by dsimp only [a1]; omega)
          have hfa : (⟨x.val % m, hmod_lt⟩ : Fin m) = a := Fin.ext hxa
          have hne_b1a0 : b1 ≠ a0 := fun h => by have := congrArg Fin.val h; dsimp only [b1, a0] at this; omega
          have hne_b1b0 : b1 ≠ b0 := fun h => by have := congrArg Fin.val h; dsimp only [b1, b0] at this; omega
          rw [hfa, hx1, Equiv.swap_apply_left, Equiv.swap_apply_left,
              Equiv.swap_apply_of_ne_of_ne hne_b1a0 hne_b1b0]; dsimp only [b1]; omega
        · by_cases hxb : x.val % m = b.val
          · have hx1 : x = b1 := Fin.ext (by dsimp only [b1]; omega)
            have hfb : (⟨x.val % m, hmod_lt⟩ : Fin m) = b := Fin.ext hxb
            have hne_a1a0 : a1 ≠ a0 := fun h => by have := congrArg Fin.val h; dsimp only [a1, a0] at this; omega
            have hne_a1b0 : a1 ≠ b0 := fun h => by have := congrArg Fin.val h; dsimp only [a1, b0] at this; omega
            rw [hfb, hx1, Equiv.swap_apply_right, Equiv.swap_apply_right,
                Equiv.swap_apply_of_ne_of_ne hne_a1a0 hne_a1b0]; dsimp only [a1]; omega
          · have hne_a1 : x ≠ a1 := fun h => hxa (by have := congrArg Fin.val h; dsimp only [a1] at this; omega)
            have hne_b1 : x ≠ b1 := fun h => hxb (by have := congrArg Fin.val h; dsimp only [b1] at this; omega)
            have hne_a0 : x ≠ a0 := fun h => by have := congrArg Fin.val h; dsimp only [a0] at this; omega
            have hne_b0 : x ≠ b0 := fun h => by have := congrArg Fin.val h; dsimp only [b0] at this; omega
            have hfa : (⟨x.val % m, hmod_lt⟩ : Fin m) ≠ a := fun h => hxa (congrArg Fin.val h)
            have hfb : (⟨x.val % m, hmod_lt⟩ : Fin m) ≠ b := fun h => hxb (congrArg Fin.val h)
            rw [Equiv.swap_apply_of_ne_of_ne hfa hfb, Equiv.swap_apply_of_ne_of_ne hne_a1 hne_b1,
                Equiv.swap_apply_of_ne_of_ne hne_a0 hne_b0]
            dsimp only; omega
      · by_cases hxa : x.val % m = a.val
        · have hx2 : x = a2 := Fin.ext (by dsimp only [a2]; omega)
          have hfa : (⟨x.val % m, hmod_lt⟩ : Fin m) = a := Fin.ext hxa
          have h1 : b2 ≠ a1 := fun h => by have := congrArg Fin.val h; dsimp only [b2, a1] at this; omega
          have h2 : b2 ≠ b1 := fun h => by have := congrArg Fin.val h; dsimp only [b2, b1] at this; omega
          have h3 : b2 ≠ a0 := fun h => by have := congrArg Fin.val h; dsimp only [b2, a0] at this; omega
          have h4 : b2 ≠ b0 := fun h => by have := congrArg Fin.val h; dsimp only [b2, b0] at this; omega
          rw [hfa, hx2, Equiv.swap_apply_left, Equiv.swap_apply_left,
              Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h3 h4]
        · by_cases hxb : x.val % m = b.val
          · have hx2 : x = b2 := Fin.ext (by dsimp only [b2]; omega)
            have hfb : (⟨x.val % m, hmod_lt⟩ : Fin m) = b := Fin.ext hxb
            have h1 : a2 ≠ a1 := fun h => by have := congrArg Fin.val h; dsimp only [a2, a1] at this; omega
            have h2 : a2 ≠ b1 := fun h => by have := congrArg Fin.val h; dsimp only [a2, b1] at this; omega
            have h3 : a2 ≠ a0 := fun h => by have := congrArg Fin.val h; dsimp only [a2, a0] at this; omega
            have h4 : a2 ≠ b0 := fun h => by have := congrArg Fin.val h; dsimp only [a2, b0] at this; omega
            rw [hfb, hx2, Equiv.swap_apply_right, Equiv.swap_apply_right,
                Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h3 h4]
          · have hne_a2 : x ≠ a2 := fun h => hxa (by have := congrArg Fin.val h; dsimp only [a2] at this; omega)
            have hne_b2 : x ≠ b2 := fun h => hxb (by have := congrArg Fin.val h; dsimp only [b2] at this; omega)
            have hne_a1 : x ≠ a1 := fun h => by have := congrArg Fin.val h; dsimp only [a1] at this; omega
            have hne_b1 : x ≠ b1 := fun h => by have := congrArg Fin.val h; dsimp only [b1] at this; omega
            have hne_a0 : x ≠ a0 := fun h => by have := congrArg Fin.val h; dsimp only [a0] at this; omega
            have hne_b0 : x ≠ b0 := fun h => by have := congrArg Fin.val h; dsimp only [b0] at this; omega
            have hfa : (⟨x.val % m, hmod_lt⟩ : Fin m) ≠ a := fun h => hxa (congrArg Fin.val h)
            have hfb : (⟨x.val % m, hmod_lt⟩ : Fin m) ≠ b := fun h => hxb (congrArg Fin.val h)
            rw [Equiv.swap_apply_of_ne_of_ne hfa hfb, Equiv.swap_apply_of_ne_of_ne hne_a2 hne_b2,
                Equiv.swap_apply_of_ne_of_ne hne_a1 hne_b1, Equiv.swap_apply_of_ne_of_ne hne_a0 hne_b0]
            dsimp only; omega
    rw [hswap3, map_mul, map_mul, Equiv.Perm.sign_swap hne0, Equiv.Perm.sign_swap hne1,
        Equiv.Perm.sign_swap hne2, Equiv.Perm.sign_swap hab]
    decide

/-- Fiber-wise affine permutation on `Fin (3 * m)`: on fiber `y : Fin m`, sends
`y + s * m ↦ y + ((c y + (if neg y then 2 else 1) * s) % 3) * m`. -/
def fiberAff3 {m : ℕ} (c : Fin m → Fin 3) (neg : Fin m → Bool) : Equiv.Perm (Fin (3 * m)) where
  toFun x :=
    have hm : 0 < m := Nat.pos_of_ne_zero fun h0 => by subst h0; exact Fin.elim0 x
    let y : Fin m := ⟨x.val % m, Nat.mod_lt _ hm⟩
    let s : ℕ := x.val / m
    let s' : ℕ := ((c y).val + (if neg y then 2 else 1) * s) % 3
    ⟨y.val + s' * m, by
      have h1 := y.isLt; have h2 : s' < 3 := Nat.mod_lt _ (by decide); nlinarith⟩
  invFun z :=
    have hm : 0 < m := Nat.pos_of_ne_zero fun h0 => by subst h0; exact Fin.elim0 z
    let y : Fin m := ⟨z.val % m, Nat.mod_lt _ hm⟩
    let t : ℕ := z.val / m
    let s : ℕ := ((if neg y then 2 else 1) * (t + 3 - (c y).val)) % 3
    ⟨y.val + s * m, by
      have h1 := y.isLt; have h2 : s < 3 := Nat.mod_lt _ (by decide); nlinarith⟩
  left_inv x := by
    have hm : 0 < m := Nat.pos_of_ne_zero fun h0 => by subst h0; exact Fin.elim0 x
    apply Fin.ext; dsimp only
    have hy_lt : x.val % m < m := Nat.mod_lt _ hm
    have hq : x.val / m < 3 := Nat.div_lt_of_lt_mul (by have := x.isLt; omega)
    have hmod : (x.val % m + ((c ⟨x.val % m, hy_lt⟩).val +
        (if neg ⟨x.val % m, hy_lt⟩ then 2 else 1) * (x.val / m)) % 3 * m) % m = x.val % m := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy_lt]
    have hdiv : (x.val % m + ((c ⟨x.val % m, hy_lt⟩).val +
        (if neg ⟨x.val % m, hy_lt⟩ then 2 else 1) * (x.val / m)) % 3 * m) / m =
        ((c ⟨x.val % m, hy_lt⟩).val + (if neg ⟨x.val % m, hy_lt⟩ then 2 else 1) * (x.val / m)) % 3 := by
      rw [Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt hy_lt, zero_add]
    have heta : (⟨(x.val % m + ((c ⟨x.val % m, hy_lt⟩).val +
        (if neg ⟨x.val % m, hy_lt⟩ then 2 else 1) * (x.val / m)) % 3 * m) % m,
        Nat.mod_lt _ hm⟩ : Fin m) = ⟨x.val % m, hy_lt⟩ := Fin.ext hmod
    rw [heta, hdiv]
    have hdm : x.val % m + (x.val / m) * m = x.val := by
      have h := Nat.mod_add_div x.val m; nlinarith
    have hinv_s : ((if neg ⟨x.val % m, hy_lt⟩ then 2 else 1) *
        (((c ⟨x.val % m, hy_lt⟩).val + (if neg ⟨x.val % m, hy_lt⟩ then 2 else 1) * (x.val / m)) % 3 +
          3 - (c ⟨x.val % m, hy_lt⟩).val)) % 3 = x.val / m := by
      have hc := (c ⟨x.val % m, hy_lt⟩).isLt
      have h3inv : ∀ (b : Bool) (c0 s0 : ℕ), c0 < 3 → s0 < 3 →
          ((if b then 2 else 1) * ((c0 + (if b then 2 else 1) * s0) % 3 + 3 - c0)) % 3 = s0 := by
        intro b c0 s0 hc0 hs0; cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, one_mul] <;> omega
      exact h3inv (neg ⟨x.val % m, hy_lt⟩) (c ⟨x.val % m, hy_lt⟩).val (x.val / m) hc hq
    rw [hinv_s, hmod, hdm]
  right_inv z := by
    have hm : 0 < m := Nat.pos_of_ne_zero fun h0 => by subst h0; exact Fin.elim0 z
    apply Fin.ext; dsimp only
    have hy_lt : z.val % m < m := Nat.mod_lt _ hm
    have hq : z.val / m < 3 := Nat.div_lt_of_lt_mul (by have := z.isLt; omega)
    have hmod : (z.val % m + ((if neg ⟨z.val % m, hy_lt⟩ then 2 else 1) *
        (z.val / m + 3 - (c ⟨z.val % m, hy_lt⟩).val)) % 3 * m) % m = z.val % m := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy_lt]
    have hdiv : (z.val % m + ((if neg ⟨z.val % m, hy_lt⟩ then 2 else 1) *
        (z.val / m + 3 - (c ⟨z.val % m, hy_lt⟩).val)) % 3 * m) / m =
        ((if neg ⟨z.val % m, hy_lt⟩ then 2 else 1) *
          (z.val / m + 3 - (c ⟨z.val % m, hy_lt⟩).val)) % 3 := by
      rw [Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt hy_lt, zero_add]
    have heta : (⟨(z.val % m + ((if neg ⟨z.val % m, hy_lt⟩ then 2 else 1) *
        (z.val / m + 3 - (c ⟨z.val % m, hy_lt⟩).val)) % 3 * m) % m,
        Nat.mod_lt _ hm⟩ : Fin m) = ⟨z.val % m, hy_lt⟩ := Fin.ext hmod
    rw [heta, hdiv]
    have hdm : z.val % m + (z.val / m) * m = z.val := by
      have h := Nat.mod_add_div z.val m; nlinarith
    have hinv_t : ((c ⟨z.val % m, hy_lt⟩).val + (if neg ⟨z.val % m, hy_lt⟩ then 2 else 1) *
        (((if neg ⟨z.val % m, hy_lt⟩ then 2 else 1) *
          (z.val / m + 3 - (c ⟨z.val % m, hy_lt⟩).val)) % 3)) % 3 = z.val / m := by
      have hc := (c ⟨z.val % m, hy_lt⟩).isLt
      have h3inv : ∀ (b : Bool) (c0 t0 : ℕ), c0 < 3 → t0 < 3 →
          (c0 + (if b then 2 else 1) * (((if b then 2 else 1) * (t0 + 3 - c0)) % 3)) % 3 = t0 := by
        intro b c0 t0 hc0 ht0; cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, one_mul] <;> omega
      exact h3inv (neg ⟨z.val % m, hy_lt⟩) (c ⟨z.val % m, hy_lt⟩).val (z.val / m) hc hq
    rw [hinv_t, hmod, hdm]

/-- Single-fiber affine permutation on `Fin (3 * m)` acting only on fiber `y`. -/
private def singleFiberAff3 {m : ℕ} (y : Fin m) (c : Fin 3) (neg : Bool) : Equiv.Perm (Fin (3 * m)) :=
  fiberAff3 (fun z => if z = y then c else 0) (fun z => if z = y then neg else false)

private lemma sign_singleFiberAff3 {m : ℕ} (y : Fin m) (c : Fin 3) (neg : Bool) :
    Equiv.Perm.sign (singleFiberAff3 y c neg) = if neg then -1 else 1 := by
  have hm : 0 < m := Nat.pos_of_ne_zero fun h0 => by subst h0; exact Fin.elim0 y
  let p0 : Fin (3 * m) := ⟨y.val, by have := y.isLt; omega⟩
  let p1 : Fin (3 * m) := ⟨y.val + m, by have := y.isLt; omega⟩
  let p2 : Fin (3 * m) := ⟨y.val + 2 * m, by have := y.isLt; omega⟩
  have h01 : p0 ≠ p1 := fun h => by have := congrArg Fin.val h; dsimp only [p0, p1] at this; omega
  have h02 : p0 ≠ p2 := fun h => by have := congrArg Fin.val h; dsimp only [p0, p2] at this; omega
  have h12 : p1 ≠ p2 := fun h => by have := congrArg Fin.val h; dsimp only [p1, p2] at this; omega
  have h_eq_swap : ∀ (σ : Equiv.Perm (Fin (3 * m))),
      (∀ x : Fin (3 * m), x ≠ p0 → x ≠ p1 → x ≠ p2 → σ x = x) →
      σ p0 = singleFiberAff3 y c neg p0 →
      σ p1 = singleFiberAff3 y c neg p1 →
      σ p2 = singleFiberAff3 y c neg p2 →
      singleFiberAff3 y c neg = σ := by
    intro σ hout h0 h1 h2
    ext x
    by_cases hx0 : x = p0
    · rw [hx0, h0]
    · by_cases hx1 : x = p1
      · rw [hx1, h1]
      · by_cases hx2 : x = p2
        · rw [hx2, h2]
        · rw [hout x hx0 hx1 hx2]
          have hne_y : (⟨x.val % m, Nat.mod_lt _ hm⟩ : Fin m) ≠ y := by
            intro hxy
            have hmv : x.val % m = y.val := congrArg Fin.val hxy
            have hq : x.val / m < 3 := Nat.div_lt_of_lt_mul (by have := x.isLt; omega)
            have hdm : x.val = x.val % m + (x.val / m) * m := by
              have h := Nat.mod_add_div x.val m; nlinarith
            set q := x.val / m
            interval_cases q
            · exact hx0 (Fin.ext (by dsimp only [p0]; omega))
            · exact hx1 (Fin.ext (by dsimp only [p1]; omega))
            · exact hx2 (Fin.ext (by dsimp only [p2]; omega))
          dsimp only [singleFiberAff3, fiberAff3, Equiv.coe_fn_mk]
          simp only [hne_y, ↓reduceIte, Fin.val_zero, zero_add, Bool.false_eq_true, one_mul]
          have hq : x.val / m < 3 := Nat.div_lt_of_lt_mul (by have := x.isLt; omega)
          rw [Nat.mod_eq_of_lt hq]
          have h := Nat.mod_add_div x.val m; nlinarith
  have hp0 : singleFiberAff3 y c neg p0 = ⟨y.val + c.val * m, by have := y.isLt; have := c.isLt; nlinarith⟩ := by
    apply Fin.ext; dsimp only [singleFiberAff3, fiberAff3, Equiv.coe_fn_mk, p0]
    have hmod : y.val % m = y.val := Nat.mod_eq_of_lt y.isLt
    have hdiv : y.val / m = 0 := Nat.div_eq_of_lt y.isLt
    have heta : (⟨y.val % m, Nat.mod_lt _ hm⟩ : Fin m) = y := Fin.ext hmod
    rw [heta, hmod, hdiv]; simp [Nat.mod_eq_of_lt c.isLt]
  have hp1 : singleFiberAff3 y c neg p1 =
      ⟨y.val + ((c.val + if neg then 2 else 1) % 3) * m,
        by have := y.isLt; have := Nat.mod_lt (c.val + if neg then 2 else 1) (by decide : 0 < 3); nlinarith⟩ := by
    apply Fin.ext; dsimp only [singleFiberAff3, fiberAff3, Equiv.coe_fn_mk, p1]
    have hmod : (y.val + m) % m = y.val := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt y.isLt]
    have hdiv : (y.val + m) / m = 1 := by
      rw [show y.val + m = y.val + 1 * m by ring, Nat.add_mul_div_right _ _ hm,
          Nat.div_eq_of_lt y.isLt, zero_add]
    have heta : (⟨(y.val + m) % m, Nat.mod_lt _ hm⟩ : Fin m) = y := Fin.ext hmod
    rw [heta, hmod, hdiv]; simp
  have hp2 : singleFiberAff3 y c neg p2 =
      ⟨y.val + ((c.val + (if neg then 2 else 1) * 2) % 3) * m,
        by have := y.isLt; have := Nat.mod_lt (c.val + (if neg then 2 else 1) * 2) (by decide : 0 < 3); nlinarith⟩ := by
    apply Fin.ext; dsimp only [singleFiberAff3, fiberAff3, Equiv.coe_fn_mk, p2]
    have hmod : (y.val + 2 * m) % m = y.val := by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt y.isLt]
    have hdiv : (y.val + 2 * m) / m = 2 := by
      rw [Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt y.isLt, zero_add]
    have heta : (⟨(y.val + 2 * m) % m, Nat.mod_lt _ hm⟩ : Fin m) = y := Fin.ext hmod
    rw [heta, hmod, hdiv]; simp
  cases neg
  · fin_cases c
    · change Equiv.Perm.sign (singleFiberAff3 y 0 false) = 1
      have h1 : singleFiberAff3 y 0 false = 1 :=
        h_eq_swap 1 (fun _ _ _ _ => rfl)
          (by rw [hp0]; apply Fin.ext; dsimp only [p0]; simp)
          (by rw [hp1]; apply Fin.ext; dsimp only [p1]; simp)
          (by rw [hp2]; apply Fin.ext; dsimp only [p2]; simp)
      rw [h1, map_one]
    · change Equiv.Perm.sign (singleFiberAff3 y 1 false) = 1
      have h1 : singleFiberAff3 y 1 false = Equiv.swap p0 p1 * Equiv.swap p1 p2 :=
        h_eq_swap (Equiv.swap p0 p1 * Equiv.swap p1 p2)
          (fun x hx0 hx1 hx2 => by
            rw [Equiv.Perm.coe_mul, Function.comp_apply,
                Equiv.swap_apply_of_ne_of_ne hx1 hx2, Equiv.swap_apply_of_ne_of_ne hx0 hx1])
          (by rw [hp0, Equiv.Perm.coe_mul, Function.comp_apply,
                  Equiv.swap_apply_of_ne_of_ne h01 h02, Equiv.swap_apply_left]
              apply Fin.ext; dsimp only [p1]; simp)
          (by rw [hp1, Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_left,
                  Equiv.swap_apply_of_ne_of_ne h02.symm h12.symm]
              apply Fin.ext; dsimp only [p2]; simp)
          (by rw [hp2, Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_right,
                  Equiv.swap_apply_right]
              apply Fin.ext; dsimp only [p0]; simp)
      rw [h1, map_mul, Equiv.Perm.sign_swap h01, Equiv.Perm.sign_swap h12]; decide
    · change Equiv.Perm.sign (singleFiberAff3 y 2 false) = 1
      have h1 : singleFiberAff3 y 2 false = Equiv.swap p0 p2 * Equiv.swap p2 p1 :=
        h_eq_swap (Equiv.swap p0 p2 * Equiv.swap p2 p1)
          (fun x hx0 hx1 hx2 => by
            rw [Equiv.Perm.coe_mul, Function.comp_apply,
                Equiv.swap_apply_of_ne_of_ne hx2 hx1, Equiv.swap_apply_of_ne_of_ne hx0 hx2])
          (by rw [hp0, Equiv.Perm.coe_mul, Function.comp_apply,
                  Equiv.swap_apply_of_ne_of_ne h02 h01, Equiv.swap_apply_left])
          (by rw [hp1, Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_right,
                  Equiv.swap_apply_right]
              apply Fin.ext; dsimp only [p0]; simp)
          (by rw [hp2, Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_left,
                  Equiv.swap_apply_of_ne_of_ne h01.symm h12]
              apply Fin.ext; dsimp only [p1]; simp)
      rw [h1, map_mul, Equiv.Perm.sign_swap h02, Equiv.Perm.sign_swap h12.symm]; decide
  · fin_cases c
    · change Equiv.Perm.sign (singleFiberAff3 y 0 true) = -1
      have h1 : singleFiberAff3 y 0 true = Equiv.swap p1 p2 :=
        h_eq_swap (Equiv.swap p1 p2)
          (fun x _ hx1 hx2 => Equiv.swap_apply_of_ne_of_ne hx1 hx2)
          (by rw [hp0, Equiv.swap_apply_of_ne_of_ne h01 h02]; apply Fin.ext; dsimp only [p0]; simp)
          (by rw [hp1, Equiv.swap_apply_left]; apply Fin.ext; dsimp only [p2]; simp)
          (by rw [hp2, Equiv.swap_apply_right]; apply Fin.ext; dsimp only [p1]; simp)
      rw [h1, Equiv.Perm.sign_swap h12]
    · change Equiv.Perm.sign (singleFiberAff3 y 1 true) = -1
      have h1 : singleFiberAff3 y 1 true = Equiv.swap p0 p1 :=
        h_eq_swap (Equiv.swap p0 p1)
          (fun x hx0 hx1 _ => Equiv.swap_apply_of_ne_of_ne hx0 hx1)
          (by rw [hp0, Equiv.swap_apply_left]; apply Fin.ext; dsimp only [p1]; simp)
          (by rw [hp1, Equiv.swap_apply_right]; apply Fin.ext; dsimp only [p0]; simp)
          (by rw [hp2, Equiv.swap_apply_of_ne_of_ne h02.symm h12.symm]; apply Fin.ext; dsimp only [p2]; simp)
      rw [h1, Equiv.Perm.sign_swap h01]
    · change Equiv.Perm.sign (singleFiberAff3 y 2 true) = -1
      have h1 : singleFiberAff3 y 2 true = Equiv.swap p0 p2 :=
        h_eq_swap (Equiv.swap p0 p2)
          (fun x hx0 _ hx2 => Equiv.swap_apply_of_ne_of_ne hx0 hx2)
          (by rw [hp0, Equiv.swap_apply_left])
          (by rw [hp1, Equiv.swap_apply_of_ne_of_ne h01.symm h12]; apply Fin.ext; dsimp only [p1]; simp)
          (by rw [hp2, Equiv.swap_apply_right]; apply Fin.ext; dsimp only [p0]; simp)
      rw [h1, Equiv.Perm.sign_swap h02]

/-- Exact sign of `fiberAff3`: `Equiv.Perm.sign (fiberAff3 c neg) = (-1 : ℤˣ) ^ #{y | neg y = true}`. -/
theorem sign_fiberAff3 {m : ℕ} (c : Fin m → Fin 3) (neg : Fin m → Bool) :
    Equiv.Perm.sign (fiberAff3 c neg) =
      (-1 : ℤˣ) ^ ((Finset.univ : Finset (Fin m)).filter (fun y => neg y = true)).card := by
  have hgen : ∀ s : Finset (Fin m),
      Equiv.Perm.sign (fiberAff3 (fun y => if y ∈ s then c y else 0) (fun y => if y ∈ s then neg y else false)) =
        (-1 : ℤˣ) ^ (s.filter (fun y => neg y = true)).card := by
    intro s
    induction s using Finset.cons_induction with
    | empty =>
      have h1 : fiberAff3 (fun _ : Fin m => (0 : Fin 3)) (fun _ => false) = 1 := by
        ext x
        have hm : 0 < m := Nat.pos_of_ne_zero fun h0 => by subst h0; exact Fin.elim0 x
        dsimp only [fiberAff3, Equiv.coe_fn_mk, Equiv.Perm.coe_one, id_eq]
        have hq : x.val / m < 3 := Nat.div_lt_of_lt_mul (by have := x.isLt; omega)
        simp only [Fin.val_zero, zero_add, Bool.false_eq_true, ↓reduceIte, one_mul, Nat.mod_eq_of_lt hq]
        have h := Nat.mod_add_div x.val m; nlinarith
      simpa using (congrArg Equiv.Perm.sign h1).trans (map_one _)
    | cons a s ha ih =>
      have hprod :
          fiberAff3 (fun y => if y ∈ Finset.cons a s ha then c y else 0)
            (fun y => if y ∈ Finset.cons a s ha then neg y else false) =
          singleFiberAff3 a (c a) (neg a) *
            fiberAff3 (fun y => if y ∈ s then c y else 0) (fun y => if y ∈ s then neg y else false) := by
        ext x
        have hm : 0 < m := Nat.pos_of_ne_zero fun h0 => by subst h0; exact Fin.elim0 x
        rw [Equiv.Perm.coe_mul, Function.comp_apply]
        dsimp only [singleFiberAff3, fiberAff3, Equiv.coe_fn_mk]
        set y : Fin m := ⟨x.val % m, Nat.mod_lt _ hm⟩
        have hq : x.val / m < 3 := Nat.div_lt_of_lt_mul (by have := x.isLt; omega)
        have hmod : (y.val + ((if y ∈ s then c y else 0).val +
            (if (if y ∈ s then neg y else false) = true then 2 else 1) * (x.val / m)) % 3 * m) % m = y.val := by
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt y.isLt]
        have hdiv : (y.val + ((if y ∈ s then c y else 0).val +
            (if (if y ∈ s then neg y else false) = true then 2 else 1) * (x.val / m)) % 3 * m) / m =
            ((if y ∈ s then c y else 0).val +
              (if (if y ∈ s then neg y else false) = true then 2 else 1) * (x.val / m)) % 3 := by
          rw [Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt y.isLt, zero_add]
        have heta : (⟨(y.val + ((if y ∈ s then c y else 0).val +
            (if (if y ∈ s then neg y else false) = true then 2 else 1) * (x.val / m)) % 3 * m) % m,
            Nat.mod_lt _ hm⟩ : Fin m) = y := Fin.ext hmod
        change y.val + ((if y ∈ Finset.cons a s ha then c y else 0).val +
            (if (if y ∈ Finset.cons a s ha then neg y else false) = true then 2 else 1) * (x.val / m)) % 3 * m =
          (y.val + ((if y ∈ s then c y else 0).val +
            (if (if y ∈ s then neg y else false) = true then 2 else 1) * (x.val / m)) % 3 * m) % m +
          ((if (⟨(y.val + ((if y ∈ s then c y else 0).val +
            (if (if y ∈ s then neg y else false) = true then 2 else 1) * (x.val / m)) % 3 * m) % m,
            Nat.mod_lt _ hm⟩ : Fin m) = a then c a else 0).val +
            (if (if (⟨(y.val + ((if y ∈ s then c y else 0).val +
              (if (if y ∈ s then neg y else false) = true then 2 else 1) * (x.val / m)) % 3 * m) % m,
              Nat.mod_lt _ hm⟩ : Fin m) = a then neg a else false) = true then 2 else 1) *
              ((y.val + ((if y ∈ s then c y else 0).val +
                (if (if y ∈ s then neg y else false) = true then 2 else 1) * (x.val / m)) % 3 * m) / m)) % 3 * m
        rw [heta, hmod, hdiv]
        by_cases hya : y = a
        · subst hya
          simp [ha, Nat.mod_eq_of_lt hq]
        · have hmem : y ∈ Finset.cons a s ha ↔ y ∈ s := by simp [hya]
          simp only [hmem, hya, ↓reduceIte, Fin.val_zero, zero_add, Bool.false_eq_true, one_mul, Nat.mod_mod]
      rw [hprod, map_mul, sign_singleFiberAff3, ih, Finset.filter_cons]
      cases hna : neg a
      · simp
      · simp only [↓reduceIte, Finset.card_cons, pow_succ']
  simpa using hgen Finset.univ

/-- **Exact `p = 3` Matthews–Watts Lift-Sign Recurrence (`mw3ConjPerm_sign_succ`)**:
for EVERY coprime `3`-branch Matthews–Watts map `M` (`M.d = 3`) and EVERY `k : ℕ`,
`sign (mw3ConjPerm M h3 hcop (k + 1)) = sign (mw3ConjPerm M h3 hcop k) * (-1)^#{w : Fin k → Fin 3 | mwProd M w % 3 = 2}`. -/
theorem mw3ConjPerm_sign_succ (M : MatthewsWattsMap) (h3 : M.d = 3) (hcop : M.IsCoprime) (k : ℕ) :
    Equiv.Perm.sign (mw3ConjPerm M h3 hcop (k + 1)) =
      Equiv.Perm.sign (mw3ConjPerm M h3 hcop k) *
        (-1 : ℤˣ) ^ ((Finset.univ : Finset (Fin k → Fin M.d)).filter
          (fun w => mwProd M w % 3 = 2)).card := by
  let e : Fin (3 ^ (k + 1)) ≃ Fin (3 * 3 ^ k) := finCongr (pow_succ' 3 k)
  let Φk := mw3ConjPerm M h3 hcop k
  let c : Fin (3 ^ k) → Fin 3 := fun y =>
    let x := (Φk.symm y).val
    ⟨(mwBranch M (mwIter M k (x : ℤ))).val, h3 ▸ (mwBranch M (mwIter M k (x : ℤ))).isLt⟩
  let neg : Fin (3 ^ k) → Bool := fun y =>
    let x := (Φk.symm y).val
    decide (mwProd M (mwWord M k (x : ℤ)) % 3 = 2)
  have hconj : (e.permCongr) (mw3ConjPerm M h3 hcop (k + 1)) = fiberAff3 c neg * liftPerm3 Φk := by
    ext z
    rw [Equiv.Perm.coe_mul, Function.comp_apply]
    change (mw3ConjPerm M h3 hcop (k + 1) (e.symm z)).val = (fiberAff3 c neg (liftPerm3 Φk z)).val
    have h3k_pos : 0 < 3 ^ k := Nat.pow_pos (by decide)
    set x := z.val % 3 ^ k
    set s := z.val / 3 ^ k
    have hx_lt : x < 3 ^ k := Nat.mod_lt _ h3k_pos
    have hs_lt : s < 3 := Nat.div_lt_of_lt_mul (by have := z.isLt; omega)
    have hz_split : (e.symm z).val = x + 3 ^ k * s := by
      change z.val = x + 3 ^ k * s; exact (Nat.mod_add_div z.val (3 ^ k)).symm
    have hword_same : mwWord M k ((e.symm z).val : ℤ) = mwWord M k (x : ℤ) := by
      have hmod_eq : ((e.symm z).val : ℤ) ≡ (x : ℤ) [ZMOD (M.d : ℤ) ^ k] := by
        rw [Int.modEq_iff_dvd, hz_split]
        refine ⟨-(s : ℤ), ?_⟩
        have h3k : (M.d : ℤ) ^ k = (3 : ℤ) ^ k := by exact_mod_cast congrArg (· ^ k) h3
        rw [h3k]; push_cast; ring
      exact (mwWord_eq_iff_mod_pow M hcop k ((e.symm z).val : ℤ) (x : ℤ)).mpr hmod_eq
    have hiter_shift : mwIter M k ((e.symm z).val : ℤ) =
        mwIter M k (x : ℤ) + mwProd M (mwWord M k (x : ℤ)) * (s : ℤ) := by
      have haff1 := mwIter_affine M k ((e.symm z).val : ℤ)
      have haff2 := mwIter_affine M k (x : ℤ)
      rw [hword_same] at haff1
      have h3k : (M.d : ℤ) ^ k = (3 : ℤ) ^ k := by exact_mod_cast congrArg (· ^ k) h3
      have h3k_ne : (3 : ℤ) ^ k ≠ 0 := by positivity
      apply mul_left_cancel₀ h3k_ne
      rw [← h3k, haff1, mul_add, haff2, h3k, hz_split]
      push_cast; ring
    have hprod_cop : Nat.Coprime (mwProd M (mwWord M k (x : ℤ))).natAbs 3 := by
      have h1 := mwProd_coprime M hcop (mwWord M k (x : ℤ))
      have h3k : M.d ^ k = 3 ^ k := congrArg (· ^ k) h3
      rw [h3k] at h1
      cases k with
      | zero => simp [mwProd]
      | succ k' => exact Nat.Coprime.coprime_dvd_right (dvd_pow_self 3 (Nat.succ_ne_zero k')) h1
    have hprod_mod3 : mwProd M (mwWord M k (x : ℤ)) % 3 = 1 ∨
        mwProd M (mwWord M k (x : ℤ)) % 3 = 2 := by
      have hndvd : ¬ (3 : ℤ) ∣ mwProd M (mwWord M k (x : ℤ)) := by
        intro hd
        have hN : 3 ∣ (mwProd M (mwWord M k (x : ℤ))).natAbs := Int.natCast_dvd.mp hd
        have h1 : 3 ∣ 1 := by
          have := Nat.dvd_gcd hN (dvd_refl 3); rwa [hprod_cop.gcd_eq_one] at this
        omega
      omega
    have hbranch_k : (mwBranch M (mwIter M k ((e.symm z).val : ℤ))).val =
        ((mwBranch M (mwIter M k (x : ℤ))).val +
          (if decide (mwProd M (mwWord M k (x : ℤ)) % 3 = 2) then 2 else 1) * s) % 3 := by
      have hbr_val : ∀ u : ℤ, (mwBranch M u).val = (u % 3).toNat := fun u => by
        unfold mwBranch; simp [h3]
      rw [hbr_val, hbr_val, hiter_shift]
      have hmod_nonneg : ∀ u : ℤ, 0 ≤ u % 3 := fun u => Int.emod_nonneg u (by decide)
      have hmod_lt3 : ∀ u : ℤ, u % 3 < 3 := fun u => Int.emod_lt_of_pos u (by decide)
      set r0 := mwIter M k (x : ℤ) % 3
      set p0 := mwProd M (mwWord M k (x : ℤ)) % 3
      have hr0_0 := hmod_nonneg (mwIter M k (x : ℤ))
      have hr0_3 := hmod_lt3 (mwIter M k (x : ℤ))
      have hadd_mod : (mwIter M k (x : ℤ) + mwProd M (mwWord M k (x : ℤ)) * (s : ℤ)) % 3 =
          (r0 + p0 * (s : ℤ)) % 3 := by
        have hs_mod : (s : ℤ) % 3 = s := Int.emod_eq_of_lt (Int.natCast_nonneg s) (by exact_mod_cast hs_lt)
        have hm1 : (mwProd M (mwWord M k (x : ℤ)) * (s : ℤ)) % 3 = (p0 * (s : ℤ)) % 3 := by
          rw [Int.mul_emod, hs_mod]
        calc (mwIter M k (x : ℤ) + mwProd M (mwWord M k (x : ℤ)) * (s : ℤ)) % 3
            = (r0 + (mwProd M (mwWord M k (x : ℤ)) * (s : ℤ)) % 3) % 3 := Int.add_emod _ _ _
          _ = (r0 + (p0 * (s : ℤ)) % 3) % 3 := by rw [hm1]
          _ = (r0 + p0 * (s : ℤ)) % 3 := Int.add_emod_emod _ _ _
      rw [hadd_mod]
      rcases hprod_mod3 with hp1 | hp2
      · simp only [hp1, show ¬ (1 : ℤ) = 2 by decide, decide_false, Bool.false_eq_true, ↓reduceIte, one_mul]
        omega
      · simp only [hp2, decide_true, ↓reduceIte]
        omega
    -- Now match LHS packDigits (k+1) and RHS fiberAff3 (liftPerm3 Φk z)!
    have hlhs : (mw3ConjPerm M h3 hcop (k + 1) (e.symm z)).val =
        (Φk ⟨x, hx_lt⟩).val + (mwBranch M (mwIter M k ((e.symm z).val : ℤ))).val * 3 ^ k := by
      rw [mw3ConjPerm_val, mw3ConjPerm_val]
      unfold packDigits
      rw [Fin.sum_univ_castSucc]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      have hjw : mwWord M (k + 1) ((e.symm z).val : ℤ) j.castSucc = mwWord M k (x : ℤ) j := by
        rw [← hword_same]; rfl
      simp [hjw]
    have hrhs : (fiberAff3 c neg (liftPerm3 Φk z)).val =
        (Φk ⟨x, hx_lt⟩).val + ((c (Φk ⟨x, hx_lt⟩)).val + (if neg (Φk ⟨x, hx_lt⟩) then 2 else 1) * s) % 3 * 3 ^ k := by
      dsimp only [fiberAff3, liftPerm3, Equiv.coe_fn_mk]
      have hlt_phi := (Φk ⟨x, hx_lt⟩).isLt
      have hmod : ((Φk ⟨x, hx_lt⟩).val + s * 3 ^ k) % 3 ^ k = (Φk ⟨x, hx_lt⟩).val := by
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt_phi]
      have hdiv : ((Φk ⟨x, hx_lt⟩).val + s * 3 ^ k) / 3 ^ k = s := by
        rw [Nat.add_mul_div_right _ _ h3k_pos, Nat.div_eq_of_lt hlt_phi, zero_add]
      have heta : (⟨((Φk ⟨x, hx_lt⟩).val + s * 3 ^ k) % 3 ^ k, Nat.mod_lt _ h3k_pos⟩ : Fin (3 ^ k)) =
          Φk ⟨x, hx_lt⟩ := Fin.ext hmod
      change ((Φk ⟨x, hx_lt⟩).val + s * 3 ^ k) % 3 ^ k +
        ((c ⟨((Φk ⟨x, hx_lt⟩).val + s * 3 ^ k) % 3 ^ k, Nat.mod_lt _ h3k_pos⟩).val +
          (if neg ⟨((Φk ⟨x, hx_lt⟩).val + s * 3 ^ k) % 3 ^ k, Nat.mod_lt _ h3k_pos⟩ then 2 else 1) *
            (((Φk ⟨x, hx_lt⟩).val + s * 3 ^ k) / 3 ^ k)) % 3 * 3 ^ k = _
      rw [heta, hmod, hdiv]
    rw [hlhs, hrhs, hbranch_k]
    dsimp only [c, neg]
    simp only [Equiv.symm_apply_apply]
  have hsign_e : Equiv.Perm.sign ((e.permCongr) (mw3ConjPerm M h3 hcop (k + 1))) =
      Equiv.Perm.sign (mw3ConjPerm M h3 hcop (k + 1)) := Equiv.Perm.sign_permCongr e _
  rw [← hsign_e, hconj, map_mul, sign_fiberAff3, sign_liftPerm3, mul_comm]
  congr 2
  let eW : Fin (3 ^ k) ≃ (Fin k → Fin M.d) :=
    (finCongr (congrArg (· ^ k) h3.symm)).trans (mwWordEquiv M hcop k)
  refine Finset.card_bij (fun y _ => eW (Φk.symm y)) ?_ ?_ ?_
  · intro y hy
    simp only [neg, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hy ⊢
    exact hy
  · intro y₁ _ y₂ _ heq
    exact Φk.symm.injective (eW.injective heq)
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    refine ⟨Φk (eW.symm w), ?_, by simp⟩
    simp only [neg, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
      Equiv.symm_apply_apply]
    have hew : mwWord M k ((eW.symm w).val : ℤ) = w := by
      have := eW.apply_symm_apply w; exact this
    rwa [hew]

/-- Exact closed-form count of `mwProd M w % 3 = 2` words of length `k` for any coprime `3`-branch
Matthews–Watts map `M`:
`2 * #{w | mwProd M w % 3 = 2} = 3^k - (c₁ - c₂)^k` over `ℤ`! -/
theorem two_mul_mw3_negProd_card (M : MatthewsWattsMap) (h3 : M.d = 3) (hcop : M.IsCoprime) (k : ℕ) :
    let c1 : ℤ := ((Finset.univ : Finset (Fin M.d)).filter (fun i => M.m i % 3 = 1)).card
    let c2 : ℤ := ((Finset.univ : Finset (Fin M.d)).filter (fun i => M.m i % 3 = 2)).card
    2 * (((Finset.univ : Finset (Fin k → Fin M.d)).filter (fun w => mwProd M w % 3 = 2)).card : ℤ) =
      (3 : ℤ) ^ k - (c1 - c2) ^ k := by
  intro c1 c2
  have hm_mod : ∀ i : Fin M.d, M.m i % 3 = 1 ∨ M.m i % 3 = 2 := fun i => by
    have hc := M.coprime_natAbs hcop i
    rw [h3] at hc
    have hndvd : ¬ (3 : ℤ) ∣ M.m i := fun hd => by
      have hN : 3 ∣ (M.m i).natAbs := Int.natCast_dvd.mp hd
      have h1 : 3 ∣ 1 := by have := Nat.dvd_gcd hN (dvd_refl 3); rwa [hc.gcd_eq_one] at this
      omega
    omega
  have hsum_sign :
      (∑ w : Fin k → Fin M.d, if mwProd M w % 3 = 2 then (-1 : ℤ) else 1) = (c1 - c2) ^ k := by
    have hprod_sign : ∀ w : Fin k → Fin M.d,
        (if mwProd M w % 3 = 2 then (-1 : ℤ) else 1) =
          ∏ j : Fin k, (if M.m (w j) % 3 = 2 then (-1 : ℤ) else 1) := by
      intro w
      have hmod_prod_all : ∀ (t : Finset (Fin k)),
          (∏ j ∈ t, M.m (w j)) % 3 = 1 ∨ (∏ j ∈ t, M.m (w j)) % 3 = 2 := by
        intro t
        induction t using Finset.cons_induction with
        | empty => left; simp
        | cons b t hb iht =>
          rw [Finset.prod_cons, Int.mul_emod]
          rcases hm_mod (w b) with h1 | h2 <;> rcases iht with h3 | h4
          · rw [h1, h3]; left; decide
          · rw [h1, h4]; right; decide
          · rw [h2, h3]; right; decide
          · rw [h2, h4]; left; decide
      have hgen : ∀ (s : Finset (Fin k)),
          (if (∏ j ∈ s, M.m (w j)) % 3 = 2 then (-1 : ℤ) else 1) =
            ∏ j ∈ s, (if M.m (w j) % 3 = 2 then (-1 : ℤ) else 1) := by
        intro s
        induction s using Finset.cons_induction with
        | empty => simp
        | cons a s ha ih =>
          rw [Finset.prod_cons, Finset.prod_cons, ← ih, Int.mul_emod]
          rcases hm_mod (w a) with h1 | h2 <;> rcases hmod_prod_all s with h3 | h4
          · rw [h1, h3]; decide
          · rw [h1, h4]; decide
          · rw [h2, h3]; decide
          · rw [h2, h4]; decide
      exact hgen Finset.univ
    simp_rw [hprod_sign]
    rw [← Fintype.prod_sum (fun (_ : Fin k) (i : Fin M.d) => if M.m i % 3 = 2 then (-1 : ℤ) else 1)]
    have h1 : (∑ i : Fin M.d, if M.m i % 3 = 2 then (-1 : ℤ) else 1) = c1 - c2 := by
      have hcard_d : Fintype.card (Fin M.d) = 3 := by rw [Fintype.card_fin, h3]
      have htot : c1 + c2 = (3 : ℤ) := by
        have hdisj : Disjoint
            ((Finset.univ : Finset (Fin M.d)).filter (fun i => M.m i % 3 = 1))
            ((Finset.univ : Finset (Fin M.d)).filter (fun i => M.m i % 3 = 2)) := by
          rw [Finset.disjoint_left]; intro i h1 h2
          simp only [Finset.mem_filter] at h1 h2; omega
        have hunion : ((Finset.univ : Finset (Fin M.d)).filter (fun i => M.m i % 3 = 1)) ∪
            ((Finset.univ : Finset (Fin M.d)).filter (fun i => M.m i % 3 = 2)) = Finset.univ := by
          ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          exact hm_mod i
        have hcard := Finset.card_union_of_disjoint hdisj
        rw [hunion, Finset.card_univ, hcard_d] at hcard
        dsimp only [c1, c2]
        exact_mod_cast hcard.symm
      have hsum_ite : (∑ i : Fin M.d, if M.m i % 3 = 2 then (-1 : ℤ) else 1) =
          (3 : ℤ) - 2 * c2 := by
        have hsplit : ∀ i : Fin M.d, (if M.m i % 3 = 2 then (-1 : ℤ) else 1) =
            1 - 2 * (if M.m i % 3 = 2 then (1 : ℤ) else 0) := fun i => by
          split_ifs <;> ring
        simp_rw [hsplit]
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, hcard_d,
            ← Finset.mul_sum, Finset.sum_boole]
        simp [c2]
      linarith
    simp [h1]
  have hsum_rel : (∑ w : Fin k → Fin M.d, if mwProd M w % 3 = 2 then (-1 : ℤ) else 1) =
      (3 : ℤ) ^ k -
        2 * (((Finset.univ : Finset (Fin k → Fin M.d)).filter (fun w => mwProd M w % 3 = 2)).card : ℤ) := by
    have hsplit : ∀ w : Fin k → Fin M.d, (if mwProd M w % 3 = 2 then (-1 : ℤ) else 1) =
        1 - 2 * (if mwProd M w % 3 = 2 then (1 : ℤ) else 0) := fun w => by split_ifs <;> ring
    have hcard_fun : Fintype.card (Fin k → Fin M.d) = 3 ^ k := by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, h3]
    simp_rw [hsplit]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, hcard_fun,
        ← Finset.mul_sum, Finset.sum_boole]
    simp
  linarith

/-- **Matthews–Lupei (`m = [7, 7, 1]`) & Matthews–Watts Contractive (`m = [1, 2, 11]`) Always-Even Sign Theorem**:
BOTH `matthewsLupei3` and `matthewsWattsContractive3` have `Equiv.Perm.sign (mw3ConjPerm ... k) = 1`
for EVERY `k ≥ 1`! -/
theorem matthewsLupei3_conjPerm_sign_one (k : ℕ) :
    Equiv.Perm.sign (mw3ConjPerm matthewsLupei3 rfl matthewsLupei3_isCoprime k) = 1 := by
  induction k with
  | zero =>
    have h1 : mw3ConjPerm matthewsLupei3 rfl matthewsLupei3_isCoprime 0 = 1 := by
      ext x; have := x.isLt; have := (mw3ConjPerm matthewsLupei3 rfl matthewsLupei3_isCoprime 0 x).isLt; omega
    rw [h1, map_one]
  | succ k ih =>
    rw [mw3ConjPerm_sign_succ matthewsLupei3 rfl matthewsLupei3_isCoprime, ih, one_mul]
    have hcnt := two_mul_mw3_negProd_card matthewsLupei3 rfl matthewsLupei3_isCoprime k
    have hc1 : ((Finset.univ : Finset (Fin matthewsLupei3.d)).filter
        (fun i => matthewsLupei3.m i % 3 = 1)).card = 3 := by decide
    have hc2 : ((Finset.univ : Finset (Fin matthewsLupei3.d)).filter
        (fun i => matthewsLupei3.m i % 3 = 2)).card = 0 := by decide
    dsimp only at hcnt
    rw [hc1, hc2] at hcnt
    have h0 : ((Finset.univ : Finset (Fin k → Fin matthewsLupei3.d)).filter
        (fun w => mwProd matthewsLupei3 w % 3 = 2)).card = 0 := by
      have hz : 2 * (((Finset.univ : Finset (Fin k → Fin matthewsLupei3.d)).filter
          (fun w => mwProd matthewsLupei3 w % 3 = 2)).card : ℤ) = 0 := by
        calc _ = (3 : ℤ) ^ k - ((3 : ℤ) - 0) ^ k := hcnt
          _ = 0 := by ring
      omega
    rw [h0, pow_zero]

theorem matthewsWattsContractive3_conjPerm_sign_one (k : ℕ) :
    Equiv.Perm.sign (mw3ConjPerm matthewsWattsContractive3 rfl matthewsWattsContractive3_isCoprime k) = 1 := by
  induction k with
  | zero =>
    have h1 : mw3ConjPerm matthewsWattsContractive3 rfl matthewsWattsContractive3_isCoprime 0 = 1 := by
      ext x; have := x.isLt
      have := (mw3ConjPerm matthewsWattsContractive3 rfl matthewsWattsContractive3_isCoprime 0 x).isLt; omega
    rw [h1, map_one]
  | succ k ih =>
    rw [mw3ConjPerm_sign_succ matthewsWattsContractive3 rfl matthewsWattsContractive3_isCoprime, ih, one_mul]
    have hcnt := two_mul_mw3_negProd_card matthewsWattsContractive3 rfl matthewsWattsContractive3_isCoprime k
    have hc1 : ((Finset.univ : Finset (Fin matthewsWattsContractive3.d)).filter
        (fun i => matthewsWattsContractive3.m i % 3 = 1)).card = 1 := by decide
    have hc2 : ((Finset.univ : Finset (Fin matthewsWattsContractive3.d)).filter
        (fun i => matthewsWattsContractive3.m i % 3 = 2)).card = 2 := by decide
    dsimp only at hcnt
    rw [hc1, hc2] at hcnt
    have h4dvd : (4 : ℤ) ∣ (3 : ℤ) ^ k - (-1 : ℤ) ^ k := by
      have hmod : ∀ n : ℕ, ((3 : ℤ) ^ n - (-1 : ℤ) ^ n) % 4 = 0 := fun n => by
        induction n with
        | zero => decide
        | succ n ihn =>
          have hstep : (3 : ℤ) ^ (n + 1) - (-1 : ℤ) ^ (n + 1) =
              3 * ((3 : ℤ) ^ n - (-1 : ℤ) ^ n) + 4 * (-1 : ℤ) ^ n := by ring
          rw [hstep, Int.add_emod, Int.mul_emod, ihn]
          omega
      exact Int.dvd_of_emod_eq_zero (hmod k)
    have heven : ((Finset.univ : Finset (Fin k → Fin matthewsWattsContractive3.d)).filter
        (fun w => mwProd matthewsWattsContractive3 w % 3 = 2)).card % 2 = 0 := by
      rcases h4dvd with ⟨t, ht⟩
      have h2t : (((Finset.univ : Finset (Fin k → Fin matthewsWattsContractive3.d)).filter
          (fun w => mwProd matthewsWattsContractive3 w % 3 = 2)).card : ℤ) = 2 * t := by
        norm_num at hcnt; linarith
      omega
    rw [neg_one_pow_eq_mod_two _ 0 (by simpa using heven), pow_zero]

/-- Single `≡ 2 (mod 3)` multiplier Matthews–Watts map (`d = 3`, `m = [1, 2, 1]`, `r = [0, 2, 2]`). -/
def mwSingleNeg3 : MatthewsWattsMap where
  d := 3
  hd := by decide
  m := fun i => match i.val with | 0 => 1 | 1 => 2 | _ => 1
  hm_ne := by intro i; fin_cases i <;> decide
  r := fun i => match i.val with | 0 => 0 | 1 => 2 | _ => 2
  hcong := by intro i; fin_cases i <;> decide

theorem mwSingleNeg3_isCoprime : mwSingleNeg3.IsCoprime := by
  intro i; fin_cases i <;> decide

/-- **Exact Period-`4` Sign Theorem for `mwSingleNeg3` (`m = [1, 2, 1]`)**:
`Equiv.Perm.sign (mw3ConjPerm mwSingleNeg3 rfl mwSingleNeg3_isCoprime k) = (-1 : ℤˣ) ^ (k / 2)`
for EVERY `k : ℕ` (`+ + - - + + - - ...` for `k = 0, 1, 2, 3, 4, 5, 6, 7, ...`)! -/
theorem mwSingleNeg3_conjPerm_sign (k : ℕ) :
    Equiv.Perm.sign (mw3ConjPerm mwSingleNeg3 rfl mwSingleNeg3_isCoprime k) =
      (-1 : ℤˣ) ^ (k / 2) := by
  induction k with
  | zero =>
    have h1 : mw3ConjPerm mwSingleNeg3 rfl mwSingleNeg3_isCoprime 0 = 1 := by
      ext x; have := x.isLt
      have := (mw3ConjPerm mwSingleNeg3 rfl mwSingleNeg3_isCoprime 0 x).isLt; omega
    rw [h1, map_one]; rfl
  | succ k ih =>
    rw [mw3ConjPerm_sign_succ mwSingleNeg3 rfl mwSingleNeg3_isCoprime, ih]
    have hcnt := two_mul_mw3_negProd_card mwSingleNeg3 rfl mwSingleNeg3_isCoprime k
    have hc1 : ((Finset.univ : Finset (Fin mwSingleNeg3.d)).filter
        (fun i => mwSingleNeg3.m i % 3 = 1)).card = 2 := by decide
    have hc2 : ((Finset.univ : Finset (Fin mwSingleNeg3.d)).filter
        (fun i => mwSingleNeg3.m i % 3 = 2)).card = 1 := by decide
    dsimp only at hcnt
    rw [hc1, hc2] at hcnt
    have hmod_par : ((Finset.univ : Finset (Fin k → Fin mwSingleNeg3.d)).filter
        (fun w => mwProd mwSingleNeg3 w % 3 = 2)).card % 2 = k % 2 := by
      have h3k_mod4 : ∀ n : ℕ, (3 : ℤ) ^ n % 4 = if n % 2 = 0 then 1 else 3 := fun n => by
        induction n with
        | zero => decide
        | succ m ihm =>
          rw [pow_succ, Int.mul_emod, ihm]
          by_cases hm : m % 2 = 0
          · have hm1 : (m + 1) % 2 ≠ 0 := by omega
            simp [hm, hm1]
          · have hm1 : (m + 1) % 2 = 0 := by omega
            simp [hm, hm1]
      have h3k := h3k_mod4 k
      norm_num at hcnt
      by_cases hk : k % 2 = 0
      · simp only [hk, ↓reduceIte] at h3k; omega
      · simp only [hk, ↓reduceIte] at h3k; omega
    rw [← pow_add]
    apply neg_one_pow_eq_mod_two
    omega

end UniversalPermutationSign

/-!
## §2. Iterated Wreath Sylow `2`-Group & `3`-Group `PadicIsomGroup` & Power-of-`p` Cycle Theorem
-/

section SylowWreathIsometryGroups

/-- Helper: any surjection on `Fin (p^k)` preserving congruence `mod p^j` (`j ≤ k`) reflects
congruence `mod p^j` (by finite pigeonhole on `Fin (p^j)`). -/
private lemma reflects_mod_of_preserves_mod {p k j : ℕ} (hp : 0 < p) (hjk : j ≤ k)
    (g : Equiv.Perm (Fin (p ^ k)))
    (hpres : ∀ x y : Fin (p ^ k), x.val % p ^ j = y.val % p ^ j → (g x).val % p ^ j = (g y).val % p ^ j)
    (x y : Fin (p ^ k)) (heq : (g x).val % p ^ j = (g y).val % p ^ j) :
    x.val % p ^ j = y.val % p ^ j := by
  have hpj_pos : 0 < p ^ j := Nat.pow_pos hp
  have hpj_le : p ^ j ≤ p ^ k := Nat.pow_le_pow_right hp hjk
  let proj : Fin (p ^ j) → Fin (p ^ j) := fun r =>
    ⟨(g ⟨r.val, lt_of_lt_of_le r.isLt hpj_le⟩).val % p ^ j, Nat.mod_lt _ hpj_pos⟩
  have hproj_eq : ∀ z : Fin (p ^ k), proj ⟨z.val % p ^ j, Nat.mod_lt _ hpj_pos⟩ =
      ⟨(g z).val % p ^ j, Nat.mod_lt _ hpj_pos⟩ := fun z => by
    apply Fin.ext
    exact hpres ⟨z.val % p ^ j, lt_of_lt_of_le (Nat.mod_lt _ hpj_pos) hpj_le⟩ z
      (Nat.mod_eq_of_lt (Nat.mod_lt _ hpj_pos))
  have hsurj : Function.Surjective proj := fun r => by
    obtain ⟨z, hz⟩ := g.surjective ⟨r.val, lt_of_lt_of_le r.isLt hpj_le⟩
    refine ⟨⟨z.val % p ^ j, Nat.mod_lt _ hpj_pos⟩, ?_⟩
    rw [hproj_eq, hz]
    apply Fin.ext; exact Nat.mod_eq_of_lt r.isLt
  have hinj : Function.Injective proj := (Finite.injective_iff_surjective).mpr hsurj
  have hpeq : proj ⟨x.val % p ^ j, Nat.mod_lt _ hpj_pos⟩ =
      proj ⟨y.val % p ^ j, Nat.mod_lt _ hpj_pos⟩ := by
    rw [hproj_eq, hproj_eq]; exact Fin.ext heq
  exact congrArg Fin.val (hinj hpeq)

/-- Finite-level `p`-adic isometry subgroup `PadicIsomGroup p k ≤ Equiv.Perm (Fin (p^k))`:
permutations preserving congruence `mod p^j` for every `j ≤ k`. -/
def PadicIsomGroup (p : ℕ) (hp : 0 < p) (k : ℕ) : Subgroup (Equiv.Perm (Fin (p ^ k))) where
  carrier := {g : Equiv.Perm (Fin (p ^ k)) |
    ∀ j ≤ k, ∀ x y : Fin (p ^ k), x.val % p ^ j = y.val % p ^ j → (g x).val % p ^ j = (g y).val % p ^ j}
  one_mem' := fun _ _ _ _ h => h
  mul_mem' := fun ha hb j hjk x y hxy => ha j hjk _ _ (hb j hjk x y hxy)
  inv_mem' := fun {g} hg j hjk x y hxy => by
    apply reflects_mod_of_preserves_mod hp hjk g (hg j hjk)
    change (g (g.symm x)).val % p ^ j = (g (g.symm y)).val % p ^ j
    rw [g.apply_symm_apply, g.apply_symm_apply]
    exact hxy

/-- Projection of `g ∈ PadicIsomGroup 2 (k + 1)` down to `PadicIsomGroup 2 k`. -/
noncomputable def padicIsomTwoProj (k : ℕ) (g : PadicIsomGroup 2 (by decide) (k + 1)) :
    PadicIsomGroup 2 (by decide) k := by
  have h2k_pos : 0 < 2 ^ k := Nat.pow_pos (by decide)
  have h2k_le : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ k)
  let f : Fin (2 ^ k) → Fin (2 ^ k) := fun x =>
    ⟨(g.1 ⟨x.val, lt_of_lt_of_le x.isLt h2k_le⟩).val % 2 ^ k, Nat.mod_lt _ h2k_pos⟩
  have hf_inj : Function.Injective f := fun x y heq => by
    have href := reflects_mod_of_preserves_mod (p := 2) (k := k + 1) (j := k) (by decide)
      (Nat.le_succ k) g.1 (g.2 k (Nat.le_succ k))
      ⟨x.val, lt_of_lt_of_le x.isLt h2k_le⟩ ⟨y.val, lt_of_lt_of_le y.isLt h2k_le⟩
      (congrArg Fin.val heq)
    apply Fin.ext
    simpa [Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt] using href
  let σ : Equiv.Perm (Fin (2 ^ k)) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  refine ⟨σ, fun j hjk x y hxy => ?_⟩
  have hpres := g.2 j (le_trans hjk (Nat.le_succ k))
    ⟨x.val, lt_of_lt_of_le x.isLt h2k_le⟩ ⟨y.val, lt_of_lt_of_le y.isLt h2k_le⟩ hxy
  have hdvd : 2 ^ j ∣ 2 ^ k := Nat.pow_dvd_pow 2 hjk
  change ((g.1 ⟨x.val, _⟩).val % 2 ^ k) % 2 ^ j = ((g.1 ⟨y.val, _⟩).val % 2 ^ k) % 2 ^ j
  rw [Nat.mod_mod_of_dvd _ hdvd, Nat.mod_mod_of_dvd _ hdvd]
  exact hpres

/-- Explicit wreath bijection `PadicIsomGroup 2 (k + 1) ≃ PadicIsomGroup 2 k × (Fin (2^k) → Bool)`. -/
noncomputable def padicIsomTwoEquiv (k : ℕ) :
    PadicIsomGroup 2 (by decide) (k + 1) ≃
      PadicIsomGroup 2 (by decide) k × (Fin (2 ^ k) → Bool) where
  toFun g :=
    (padicIsomTwoProj k g,
     fun x => decide (2 ^ k ≤ (g.1 ⟨x.val, lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) (Nat.le_succ k))⟩).val))
  invFun p := by
    have h2k_pos : 0 < 2 ^ k := Nat.pow_pos (by decide)
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
    let h := p.1.1
    let b := p.2
    let toF : Fin (2 ^ (k + 1)) → Fin (2 ^ (k + 1)) := fun z =>
      let x : Fin (2 ^ k) := ⟨z.val % 2 ^ k, Nat.mod_lt _ h2k_pos⟩
      let top : Bool := decide (2 ^ k ≤ z.val)
      ⟨(h x).val + if xor top (b x) then 2 ^ k else 0, by
        have := (h x).isLt; split_ifs <;> omega⟩
    have htoF_inj : Function.Injective toF := fun z₁ z₂ heq => by
      have hval := congrArg Fin.val heq
      dsimp only [toF] at hval
      have hmod : (h ⟨z₁.val % 2 ^ k, Nat.mod_lt _ h2k_pos⟩).val =
          (h ⟨z₂.val % 2 ^ k, Nat.mod_lt _ h2k_pos⟩).val := by
        have h1 := congrArg (· % 2 ^ k) hval
        have hlt1 := (h ⟨z₁.val % 2 ^ k, Nat.mod_lt _ h2k_pos⟩).isLt
        have hlt2 := (h ⟨z₂.val % 2 ^ k, Nat.mod_lt _ h2k_pos⟩).isLt
        split_ifs at h1 <;> simp only [Nat.add_mod_right, add_zero, Nat.mod_eq_of_lt hlt1,
          Nat.mod_eq_of_lt hlt2] at h1 <;> exact h1
      have hx_eq : z₁.val % 2 ^ k = z₂.val % 2 ^ k :=
        congrArg Fin.val (h.injective (Fin.ext hmod))
      have hxe : (⟨z₁.val % 2 ^ k, Nat.mod_lt _ h2k_pos⟩ : Fin (2 ^ k)) =
          ⟨z₂.val % 2 ^ k, Nat.mod_lt _ h2k_pos⟩ := Fin.ext hx_eq
      rw [hxe] at hval
      have htop_eq : decide (2 ^ k ≤ z₁.val) = decide (2 ^ k ≤ z₂.val) := by
        cases h1 : decide (2 ^ k ≤ z₁.val) <;> cases h2 : decide (2 ^ k ≤ z₂.val) <;>
          cases hb : b ⟨z₂.val % 2 ^ k, Nat.mod_lt _ h2k_pos⟩ <;> simp [h1, h2, hb] at hval ⊢
      have hiff : 2 ^ k ≤ z₁.val ↔ 2 ^ k ≤ z₂.val := by
        simpa only [decide_eq_decide] using htop_eq
      have hz_split : ∀ z : Fin (2 ^ (k + 1)),
          z.val = z.val % 2 ^ k + if 2 ^ k ≤ z.val then 2 ^ k else 0 := fun z => by
        have hlt := z.isLt
        by_cases hz : 2 ^ k ≤ z.val
        · simp only [hz, ↓reduceIte]
          have hsub : z.val - 2 ^ k < 2 ^ k := by omega
          have hmod_z : z.val % 2 ^ k = z.val - 2 ^ k := by
            rw [Nat.mod_eq_sub_mod hz, Nat.mod_eq_of_lt hsub]
          omega
        · simp only [hz, ↓reduceIte, add_zero]
          exact (Nat.mod_eq_of_lt (by omega)).symm
      apply Fin.ext
      rw [hz_split z₁, hz_split z₂, hx_eq]
      by_cases hz1 : 2 ^ k ≤ z₁.val
      · simp [hz1, hiff.mp hz1]
      · simp [hz1, mt hiff.mpr hz1]
    let σ : Equiv.Perm (Fin (2 ^ (k + 1))) :=
      Equiv.ofBijective toF (Finite.injective_iff_bijective.mp htoF_inj)
    refine ⟨σ, fun j hjk z₁ z₂ hz => ?_⟩
    rcases eq_or_lt_of_le hjk with rfl | hlt
    · have hz_eq : z₁ = z₂ := Fin.ext (by rwa [Nat.mod_eq_of_lt z₁.isLt, Nat.mod_eq_of_lt z₂.isLt] at hz)
      rw [hz_eq]
    · have hjk' : j ≤ k := by omega
      have hdvd : 2 ^ j ∣ 2 ^ k := Nat.pow_dvd_pow 2 hjk'
      have hx_mod : (z₁.val % 2 ^ k) % 2 ^ j = (z₂.val % 2 ^ k) % 2 ^ j := by
        rw [Nat.mod_mod_of_dvd _ hdvd, Nat.mod_mod_of_dvd _ hdvd]; exact hz
      have hh : (h ⟨z₁.val % 2 ^ k, Nat.mod_lt _ h2k_pos⟩).val % 2 ^ j =
          (h ⟨z₂.val % 2 ^ k, Nat.mod_lt _ h2k_pos⟩).val % 2 ^ j :=
        p.1.2 j hjk' ⟨z₁.val % 2 ^ k, Nat.mod_lt _ h2k_pos⟩
          ⟨z₂.val % 2 ^ k, Nat.mod_lt _ h2k_pos⟩ hx_mod
      change (toF z₁).val % 2 ^ j = (toF z₂).val % 2 ^ j
      dsimp only [toF]
      have hadd_mod : ∀ a : ℕ, (a + 2 ^ k) % 2 ^ j = a % 2 ^ j := fun a => by
        rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hdvd, add_zero, Nat.mod_mod]
      split_ifs <;> simp only [add_zero, hadd_mod] <;> exact hh
  left_inv g := by
    apply Subtype.ext; ext z
    have h2k_pos : 0 < 2 ^ k := Nat.pow_pos (by decide)
    have h2k_le : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ k)
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
    change ((padicIsomTwoProj k g).1 ⟨z.val % 2 ^ k, Nat.mod_lt _ h2k_pos⟩).val +
        (if xor (decide (2 ^ k ≤ z.val))
          (decide (2 ^ k ≤ (g.1 ⟨z.val % 2 ^ k, lt_of_lt_of_le (Nat.mod_lt _ h2k_pos) h2k_le⟩).val))
        then 2 ^ k else 0) = (g.1 z).val
    set x : Fin (2 ^ (k + 1)) := ⟨z.val % 2 ^ k, lt_of_lt_of_le (Nat.mod_lt _ h2k_pos) h2k_le⟩
    have hproj : ((padicIsomTwoProj k g).1 ⟨z.val % 2 ^ k, Nat.mod_lt _ h2k_pos⟩).val =
        (g.1 x).val % 2 ^ k := rfl
    rw [hproj]
    have hgx_mod : (g.1 z).val % 2 ^ k = (g.1 x).val % 2 ^ k :=
      g.2 k (Nat.le_succ k) z x (by dsimp only [x]; rw [Nat.mod_eq_of_lt (Nat.mod_lt _ h2k_pos)])
    have hsplit : ∀ u : Fin (2 ^ (k + 1)),
        u.val = u.val % 2 ^ k + if 2 ^ k ≤ u.val then 2 ^ k else 0 := fun u => by
      have hlt := u.isLt
      by_cases hu : 2 ^ k ≤ u.val
      · simp only [hu, ↓reduceIte]
        have hsub : u.val - 2 ^ k < 2 ^ k := by omega
        have hm : u.val % 2 ^ k = u.val - 2 ^ k := by rw [Nat.mod_eq_sub_mod hu, Nat.mod_eq_of_lt hsub]
        omega
      · simp only [hu, ↓reduceIte, add_zero]
        exact (Nat.mod_eq_of_lt (by omega)).symm
    have hs_gz := hsplit (g.1 z)
    have hs_gx := hsplit (g.1 x)
    by_cases hz : 2 ^ k ≤ z.val
    · have hzx_ne : z ≠ x := fun h => by
        have := congrArg Fin.val h; dsimp only [x] at this
        have := Nat.mod_lt z.val h2k_pos; omega
      have hgz_ne : g.1 z ≠ g.1 x := fun h => hzx_ne (g.1.injective h)
      have hgz_val_ne : (g.1 z).val ≠ (g.1 x).val := fun h => hgz_ne (Fin.ext h)
      by_cases hgx_top : 2 ^ k ≤ (g.1 x).val
      · simp only [hz, hgx_top, decide_true, Bool.xor_self, Bool.false_eq_true, ↓reduceIte, add_zero]
        by_cases hgz_top : 2 ^ k ≤ (g.1 z).val <;> simp only [hgx_top, hgz_top, ↓reduceIte] at hs_gx hs_gz <;> omega
      · simp only [hz, hgx_top, decide_true, decide_false, Bool.xor_false, ↓reduceIte]
        by_cases hgz_top : 2 ^ k ≤ (g.1 z).val <;> simp only [hgx_top, hgz_top, ↓reduceIte] at hs_gx hs_gz <;> omega
    · have hzx : z = x := Fin.ext (by dsimp only [x]; exact (Nat.mod_eq_of_lt (by omega)).symm)
      have hx_not : ¬ 2 ^ k ≤ x.val := by rwa [← hzx]
      rw [hzx]
      by_cases hgx_top : 2 ^ k ≤ (g.1 x).val
      · simp only [hx_not, hgx_top, decide_false, decide_true, Bool.false_xor, ↓reduceIte]
        simp only [hgx_top, ↓reduceIte] at hs_gx; omega
      · simp only [hx_not, hgx_top, decide_false, Bool.xor_self, Bool.false_eq_true, ↓reduceIte, add_zero]
        simp only [hgx_top, ↓reduceIte] at hs_gx; omega
  right_inv p := by
    rcases p with ⟨h, b⟩
    apply Prod.ext
    · apply Subtype.ext; ext x
      have h2k_pos : 0 < 2 ^ k := Nat.pow_pos (by decide)
      have hmod_x : x.val % 2 ^ k = x.val := Nat.mod_eq_of_lt x.isLt
      have htop_x : ¬ 2 ^ k ≤ x.val := by omega
      change ((h.1 ⟨x.val % 2 ^ k, Nat.mod_lt _ h2k_pos⟩).val +
        if xor (decide (2 ^ k ≤ x.val)) (b ⟨x.val % 2 ^ k, Nat.mod_lt _ h2k_pos⟩) then 2 ^ k else 0) % 2 ^ k =
        (h.1 x).val
      have heta : (⟨x.val % 2 ^ k, Nat.mod_lt _ h2k_pos⟩ : Fin (2 ^ k)) = x := Fin.ext hmod_x
      rw [heta]
      have hlt := (h.1 x).isLt
      split_ifs <;> simp [Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
    · funext x
      have h2k_pos : 0 < 2 ^ k := Nat.pow_pos (by decide)
      have hmod_x : x.val % 2 ^ k = x.val := Nat.mod_eq_of_lt x.isLt
      have htop_x : ¬ 2 ^ k ≤ x.val := by omega
      have heta : (⟨x.val % 2 ^ k, Nat.mod_lt _ h2k_pos⟩ : Fin (2 ^ k)) = x := Fin.ext hmod_x
      change decide (2 ^ k ≤ (h.1 ⟨x.val % 2 ^ k, Nat.mod_lt _ h2k_pos⟩).val +
        if xor (decide (2 ^ k ≤ x.val)) (b ⟨x.val % 2 ^ k, Nat.mod_lt _ h2k_pos⟩) then 2 ^ k else 0) = b x
      rw [heta]
      have hlt := (h.1 x).isLt
      simp only [htop_x, decide_false, Bool.false_xor]
      cases hbx : b x <;> simp [hlt]

/-- **Theorem 2.1 (`PadicIsomGroup_two_card`) — Exact Sylow `2`-Subgroup Cardinality**:
`Nat.card (PadicIsomGroup 2 (by decide) k) = 2 ^ (2 ^ k - 1)` for EVERY `k : ℕ`! -/
theorem PadicIsomGroup_two_card (k : ℕ) :
    Nat.card (PadicIsomGroup 2 (by decide) k) = 2 ^ (2 ^ k - 1) := by
  induction k with
  | zero =>
    have huniq : Unique (PadicIsomGroup 2 (by decide) 0) :=
      { default := 1
        uniq := fun g => by
          apply Subtype.ext; ext x
          have := x.isLt; have := (g.1 x).isLt; omega }
    rw [Nat.card_unique]; rfl
  | succ k ih =>
    rw [Nat.card_congr (padicIsomTwoEquiv k), Nat.card_prod, ih, Nat.card_fun,
        Nat.card_eq_fintype_card, Fintype.card_bool, Nat.card_fin, ← pow_add]
    congr 1
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    rw [pow_succ']; omega

/-- Every `g ∈ PadicIsomGroup 2 k` satisfies `g ^ (2 ^ k) = 1`; moreover, if `g` fixes residues
`mod 2` and `k ≥ 1`, then `g ^ (2 ^ (k - 1)) = 1` (`orderOf g ∣ 2 ^ (k - 1)`). -/
theorem PadicIsomGroup_two_pow_eq_one :
    ∀ (k : ℕ) (g : PadicIsomGroup 2 (by decide) k), g.1 ^ (2 ^ k) = 1
  | 0, g => by
    ext x; have := x.isLt; have := (g.1 x).isLt; simp only [pow_zero, pow_one]; omega
  | k + 1, g => by
    have hproj_pow : ∀ n : ℕ, (padicIsomTwoProj k (g ^ n)).1 = (padicIsomTwoProj k g).1 ^ n := by
      intro n
      induction n with
      | zero =>
        ext x
        have h2k_pos : 0 < 2 ^ k := Nat.pow_pos (by decide)
        change x.val % 2 ^ k = x.val
        exact Nat.mod_eq_of_lt x.isLt
      | succ n ihn =>
        ext x
        rw [pow_succ g n, pow_succ (padicIsomTwoProj k g).1 n, Equiv.Perm.coe_mul, Function.comp_apply, ← ihn]
        have h2k_pos : 0 < 2 ^ k := Nat.pow_pos (by decide)
        have h2k_le : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ k)
        change ((g ^ n).1 (g.1 ⟨x.val, lt_of_lt_of_le x.isLt h2k_le⟩)).val % 2 ^ k =
          ((g ^ n).1 ⟨(g.1 ⟨x.val, lt_of_lt_of_le x.isLt h2k_le⟩).val % 2 ^ k,
            lt_of_lt_of_le (Nat.mod_lt _ h2k_pos) h2k_le⟩).val % 2 ^ k
        exact (g ^ n).2 k (Nat.le_succ k) _ _ (by rw [Nat.mod_eq_of_lt (Nat.mod_lt _ h2k_pos)])
    set h := g ^ (2 ^ k)
    have hh_proj : (padicIsomTwoProj k h).1 = 1 := by
      rw [hproj_pow, PadicIsomGroup_two_pow_eq_one k (padicIsomTwoProj k g)]
    have hh_mod : ∀ z : Fin (2 ^ (k + 1)), (h.1 z).val % 2 ^ k = z.val % 2 ^ k := fun z => by
      have h2k_pos : 0 < 2 ^ k := Nat.pow_pos (by decide)
      have h2k_le : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ k)
      have h1 := h.2 k (Nat.le_succ k) z ⟨z.val % 2 ^ k, lt_of_lt_of_le (Nat.mod_lt _ h2k_pos) h2k_le⟩
        (by rw [Nat.mod_eq_of_lt (Nat.mod_lt _ h2k_pos)])
      have h2 : ((padicIsomTwoProj k h).1 ⟨z.val % 2 ^ k, Nat.mod_lt _ h2k_pos⟩).val = z.val % 2 ^ k := by
        rw [hh_proj]; rfl
      exact h1.trans h2
    have hh_sq : h.1 ^ 2 = 1 := by
      ext z
      rw [sq, Equiv.Perm.coe_mul, Function.comp_apply, Equiv.Perm.coe_one, id_eq]
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
      have hsplit : ∀ u : Fin (2 ^ (k + 1)),
          u.val = u.val % 2 ^ k + if 2 ^ k ≤ u.val then 2 ^ k else 0 := fun u => by
        have hlt := u.isLt
        by_cases hu : 2 ^ k ≤ u.val
        · simp only [hu, ↓reduceIte]
          have hsub : u.val - 2 ^ k < 2 ^ k := by omega
          have hm : u.val % 2 ^ k = u.val - 2 ^ k := by rw [Nat.mod_eq_sub_mod hu, Nat.mod_eq_of_lt hsub]
          omega
        · simp only [hu, ↓reduceIte, add_zero]
          exact (Nat.mod_eq_of_lt (by omega)).symm
      by_cases hfix : h.1 z = z
      · rw [hfix, hfix]
      · have hne : (h.1 (h.1 z)).val ≠ (h.1 z).val := fun heq => hfix (h.1.injective (Fin.ext heq))
        have hne1 : (h.1 z).val ≠ z.val := fun heq => hfix (Fin.ext heq)
        have hm1 := hh_mod z; have hm2 := hh_mod (h.1 z)
        have hs1 := hsplit z; have hs2 := hsplit (h.1 z); have hs3 := hsplit (h.1 (h.1 z))
        by_cases c1 : 2 ^ k ≤ z.val <;> by_cases c2 : 2 ^ k ≤ (h.1 z).val <;>
          by_cases c3 : 2 ^ k ≤ (h.1 (h.1 z)).val <;> simp only [c1, c2, c3, ↓reduceIte] at hs1 hs2 hs3 <;> omega
    have hsub_pow : h.1 = g.1 ^ (2 ^ k) := rfl
    calc g.1 ^ (2 ^ (k + 1)) = g.1 ^ (2 ^ k * 2) := by congr 1
      _ = (g.1 ^ (2 ^ k)) ^ 2 := pow_mul g.1 (2 ^ k) 2
      _ = h.1 ^ 2 := by rw [← hsub_pow]
      _ = 1 := hh_sq

theorem PadicIsomGroup_two_pow_pred_eq_one {k : ℕ} (hk : 1 ≤ k)
    (g : PadicIsomGroup 2 (by decide) k)
    (hmod2 : ∀ x : Fin (2 ^ k), (g.1 x).val % 2 = x.val % 2) :
    g.1 ^ (2 ^ (k - 1)) = 1 := by
  induction k, hk using Nat.le_induction with
  | base =>
    ext x
    have h1 := hmod2 x
    have hx := x.isLt; have hgx := (g.1 x).isLt
    simp only [Nat.sub_self, pow_zero, pow_one, Equiv.Perm.coe_one, id_eq]
    omega
  | succ k hk ih =>
    have hproj_pow : ∀ n : ℕ, (padicIsomTwoProj k (g ^ n)).1 = (padicIsomTwoProj k g).1 ^ n := by
      intro n
      induction n with
      | zero =>
        ext x
        have h2k_pos : 0 < 2 ^ k := Nat.pow_pos (by decide)
        exact Nat.mod_eq_of_lt x.isLt
      | succ n ihn =>
        ext x
        rw [pow_succ g n, pow_succ (padicIsomTwoProj k g).1 n, Equiv.Perm.coe_mul, Function.comp_apply, ← ihn]
        have h2k_pos : 0 < 2 ^ k := Nat.pow_pos (by decide)
        have h2k_le : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ k)
        change ((g ^ n).1 (g.1 ⟨x.val, lt_of_lt_of_le x.isLt h2k_le⟩)).val % 2 ^ k =
          ((g ^ n).1 ⟨(g.1 ⟨x.val, lt_of_lt_of_le x.isLt h2k_le⟩).val % 2 ^ k,
            lt_of_lt_of_le (Nat.mod_lt _ h2k_pos) h2k_le⟩).val % 2 ^ k
        exact (g ^ n).2 k (Nat.le_succ k) _ _ (by rw [Nat.mod_eq_of_lt (Nat.mod_lt _ h2k_pos)])
    have hproj_mod2 : ∀ x : Fin (2 ^ k), ((padicIsomTwoProj k g).1 x).val % 2 = x.val % 2 := fun x => by
      have h2k_le : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ k)
      have hdvd : 2 ∣ 2 ^ k := dvd_pow_self 2 (by omega)
      change ((g.1 ⟨x.val, lt_of_lt_of_le x.isLt h2k_le⟩).val % 2 ^ k) % 2 = x.val % 2
      rw [Nat.mod_mod_of_dvd _ hdvd]
      exact hmod2 ⟨x.val, lt_of_lt_of_le x.isLt h2k_le⟩
    set h := g ^ (2 ^ (k - 1))
    have hh_proj : (padicIsomTwoProj k h).1 = 1 := by
      rw [hproj_pow]; exact ih (padicIsomTwoProj k g) hproj_mod2
    have hh_mod : ∀ z : Fin (2 ^ (k + 1)), (h.1 z).val % 2 ^ k = z.val % 2 ^ k := fun z => by
      have h2k_pos : 0 < 2 ^ k := Nat.pow_pos (by decide)
      have h2k_le : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ k)
      have h1 := h.2 k (Nat.le_succ k) z ⟨z.val % 2 ^ k, lt_of_lt_of_le (Nat.mod_lt _ h2k_pos) h2k_le⟩
        (by rw [Nat.mod_eq_of_lt (Nat.mod_lt _ h2k_pos)])
      have h2 : ((padicIsomTwoProj k h).1 ⟨z.val % 2 ^ k, Nat.mod_lt _ h2k_pos⟩).val = z.val % 2 ^ k := by
        rw [hh_proj]; rfl
      exact h1.trans h2
    have hh_sq : h.1 ^ 2 = 1 := by
      ext z
      rw [sq, Equiv.Perm.coe_mul, Function.comp_apply, Equiv.Perm.coe_one, id_eq]
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
      have hsplit : ∀ u : Fin (2 ^ (k + 1)),
          u.val = u.val % 2 ^ k + if 2 ^ k ≤ u.val then 2 ^ k else 0 := fun u => by
        have hlt := u.isLt
        by_cases hu : 2 ^ k ≤ u.val
        · simp only [hu, ↓reduceIte]
          have hsub : u.val - 2 ^ k < 2 ^ k := by omega
          have hm : u.val % 2 ^ k = u.val - 2 ^ k := by rw [Nat.mod_eq_sub_mod hu, Nat.mod_eq_of_lt hsub]
          omega
        · simp only [hu, ↓reduceIte, add_zero]
          exact (Nat.mod_eq_of_lt (by omega)).symm
      by_cases hfix : h.1 z = z
      · rw [hfix, hfix]
      · have hne : (h.1 (h.1 z)).val ≠ (h.1 z).val := fun heq => hfix (h.1.injective (Fin.ext heq))
        have hne1 : (h.1 z).val ≠ z.val := fun heq => hfix (Fin.ext heq)
        have hm1 := hh_mod z; have hm2 := hh_mod (h.1 z)
        have hs1 := hsplit z; have hs2 := hsplit (h.1 z); have hs3 := hsplit (h.1 (h.1 z))
        by_cases c1 : 2 ^ k ≤ z.val <;> by_cases c2 : 2 ^ k ≤ (h.1 z).val <;>
          by_cases c3 : 2 ^ k ≤ (h.1 (h.1 z)).val <;> simp only [c1, c2, c3, ↓reduceIte] at hs1 hs2 hs3 <;> omega
    have hsub_pow : h.1 = g.1 ^ (2 ^ (k - 1)) := rfl
    have hexp : 2 ^ (k + 1 - 1) = 2 ^ (k - 1) * 2 := by
      have : k + 1 - 1 = (k - 1) + 1 := by omega
      rw [this, pow_succ]
    calc g.1 ^ (2 ^ (k + 1 - 1)) = g.1 ^ (2 ^ (k - 1) * 2) := by rw [hexp]
      _ = (g.1 ^ (2 ^ (k - 1))) ^ 2 := pow_mul g.1 (2 ^ (k - 1)) 2
      _ = h.1 ^ 2 := by rw [← hsub_pow]
      _ = 1 := hh_sq

/-- Cycle length of an element `x` under a permutation `g` on a finite type:
`cycleLen g x = minimal positive m with (g ^ m) x = x` (equals the cardinality of the orbit of `x`). -/
noncomputable def permCycleLen {α : Type*} [Finite α] (g : Equiv.Perm α) (x : α) : ℕ :=
  Nat.find (⟨orderOf g, orderOf_pos_iff.mpr (isOfFinOrder_of_finite g),
    by rw [pow_orderOf_eq_one]; rfl⟩ : ∃ m : ℕ, 0 < m ∧ (g ^ m) x = x)

private lemma permCycleLen_pos {α : Type*} [Finite α] (g : Equiv.Perm α) (x : α) :
    0 < permCycleLen g x :=
  (Nat.find_spec (⟨orderOf g, orderOf_pos_iff.mpr (isOfFinOrder_of_finite g),
    by rw [pow_orderOf_eq_one]; rfl⟩ : ∃ m : ℕ, 0 < m ∧ (g ^ m) x = x)).1

private lemma permCycleLen_pow_apply {α : Type*} [Finite α] (g : Equiv.Perm α) (x : α) :
    (g ^ permCycleLen g x) x = x :=
  (Nat.find_spec (⟨orderOf g, orderOf_pos_iff.mpr (isOfFinOrder_of_finite g),
    by rw [pow_orderOf_eq_one]; rfl⟩ : ∃ m : ℕ, 0 < m ∧ (g ^ m) x = x)).2

theorem permCycleLen_dvd_orderOf {α : Type*} [Finite α] (g : Equiv.Perm α) (x : α) :
    permCycleLen g x ∣ orderOf g := by
  set hex : ∃ m : ℕ, 0 < m ∧ (g ^ m) x = x :=
    ⟨orderOf g, orderOf_pos_iff.mpr (isOfFinOrder_of_finite g), by rw [pow_orderOf_eq_one]; rfl⟩
  have hspec := Nat.find_spec hex
  set c := permCycleLen g x
  have hc_pos : 0 < c := hspec.1
  have hc_fix : (g ^ c) x = x := hspec.2
  have hmul_fix : ∀ q : ℕ, (g ^ (q * c)) x = x := fun q => by
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.succ_mul, pow_add, Equiv.Perm.coe_mul, Function.comp_apply, hc_fix, ih]
  have hrem_fix : (g ^ (orderOf g % c)) x = x := by
    have hdiv : orderOf g % c + (orderOf g / c) * c = orderOf g := by
      have := Nat.div_add_mod (orderOf g) c; rw [mul_comm] at this; omega
    calc (g ^ (orderOf g % c)) x
        = (g ^ (orderOf g % c)) ((g ^ ((orderOf g / c) * c)) x) := by rw [hmul_fix]
      _ = (g ^ (orderOf g % c + (orderOf g / c) * c)) x := by rw [pow_add, Equiv.Perm.coe_mul]; rfl
      _ = (g ^ orderOf g) x := by rw [hdiv]
      _ = x := by rw [pow_orderOf_eq_one]; rfl
  by_contra hndvd
  exact Nat.find_min hex (Nat.mod_lt (orderOf g) hc_pos)
    ⟨Nat.pos_of_ne_zero fun h0 => hndvd (Nat.dvd_of_mod_eq_zero h0), hrem_fix⟩

/-- **Theorem 2.2 (`PadicIsomGroup_two_power_of_two_cycles`) — Universal Power-of-`2` Cycle & Max-Cycle Theorem**:
for EVERY `g ∈ PadicIsomGroup 2 k`:
1. `orderOf g ∣ 2 ^ k` (`∃ m ≤ k, orderOf g = 2 ^ m`),
2. EVERY cycle length `permCycleLen g.1 x` is a power of `2` (`∃ m, permCycleLen g.1 x = 2 ^ m`),
3. `orderOf g.1` equals the MAXIMUM cycle length `∃ x, permCycleLen g.1 x = orderOf g.1`! -/
theorem PadicIsomGroup_two_power_of_two_cycles (k : ℕ) (g : PadicIsomGroup 2 (by decide) k) :
    (orderOf g.1 ∣ 2 ^ k) ∧
    (∀ x : Fin (2 ^ k), ∃ m : ℕ, permCycleLen g.1 x = 2 ^ m) ∧
    (∃ x : Fin (2 ^ k), permCycleLen g.1 x = orderOf g.1) ∧
    (∀ x : Fin (2 ^ k), permCycleLen g.1 x ≤ orderOf g.1) := by
  have hord_dvd : orderOf g.1 ∣ 2 ^ k := orderOf_dvd_of_pow_eq_one (PadicIsomGroup_two_pow_eq_one k g)
  have hord_pos : 0 < orderOf g.1 := orderOf_pos_iff.mpr (isOfFinOrder_of_finite g.1)
  have hcyc_pow : ∀ x : Fin (2 ^ k), ∃ m : ℕ, permCycleLen g.1 x = 2 ^ m := fun x =>
    (Nat.dvd_prime_pow Nat.prime_two).mp (dvd_trans (permCycleLen_dvd_orderOf g.1 x) hord_dvd) |>.imp
      fun _ h => h.2
  have hcyc_le : ∀ x : Fin (2 ^ k), permCycleLen g.1 x ≤ orderOf g.1 := fun x =>
    Nat.le_of_dvd hord_pos (permCycleLen_dvd_orderOf g.1 x)
  have hex_max : ∃ x : Fin (2 ^ k), permCycleLen g.1 x = orderOf g.1 := by
    by_contra hno
    push Not at hno
    rcases (Nat.dvd_prime_pow Nat.prime_two).mp hord_dvd with ⟨M, _, hM⟩
    cases M with
    | zero =>
      have h1 : orderOf g.1 = 1 := by simpa using hM
      have hc0 := hno ⟨0, Nat.pow_pos (by decide)⟩
      have hle0 := hcyc_le ⟨0, Nat.pow_pos (by decide)⟩
      have hpos0 : 0 < permCycleLen g.1 ⟨0, Nat.pow_pos (by decide)⟩ :=
        permCycleLen_pos g.1 ⟨0, Nat.pow_pos (by decide)⟩
      omega
    | succ M' =>
      have hhalf : g.1 ^ (2 ^ M') = 1 := by
        ext x
        rcases hcyc_pow x with ⟨m, hm⟩
        have hle_m : m ≤ M' := by
          have hlt : 2 ^ m < 2 ^ (M' + 1) := by
            have := hcyc_le x; have := hno x; omega
          by_contra hgt
          have : 2 ^ (M' + 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        have hdvd_m : permCycleLen g.1 x ∣ 2 ^ M' := by rw [hm]; exact Nat.pow_dvd_pow 2 hle_m
        rcases hdvd_m with ⟨q, hq⟩
        have hfix : (g.1 ^ permCycleLen g.1 x) x = x := permCycleLen_pow_apply g.1 x
        have hmul_fix : ∀ r : ℕ, (g.1 ^ (permCycleLen g.1 x * r)) x = x := fun r => by
          induction r with
          | zero => simp
          | succ r ihr =>
            rw [Nat.mul_succ, pow_add, Equiv.Perm.coe_mul, Function.comp_apply, hfix, ihr]
        rw [hq]; exact congrArg Fin.val (hmul_fix q)
      have hdvd_half : orderOf g.1 ∣ 2 ^ M' := orderOf_dvd_of_pow_eq_one hhalf
      have hle := Nat.le_of_dvd (Nat.pow_pos (by decide)) hdvd_half
      rw [hM, pow_succ'] at hle
      have : 0 < 2 ^ M' := Nat.pow_pos (by decide)
      omega
  exact ⟨hord_dvd, hcyc_pow, hex_max, hcyc_le⟩

/-- Every `affParityPerm a d ha hd k` lies in `PadicIsomGroup 2 k` and fixes residues `mod 2`,
hence `orderOf (affParityPerm a d ha hd k) ∣ 2 ^ (k - 1)` for all `k ≥ 1`! -/
theorem affParityPerm_mem_PadicIsomGroup (a d : ℕ) (ha : a % 2 = 1) (hd : d % 2 = 1) (k : ℕ) :
    affParityPerm a d ha hd k ∈ PadicIsomGroup 2 (by decide) k := by
  intro j hjk x y hxy
  rw [affParityPerm_val, affParityPerm_val, affParityCode_mod_pow hjk,
      affParityCode_mod_pow hjk]
  have hx : x.val = x.val % 2 ^ j + 2 ^ j * (x.val / 2 ^ j) := (Nat.mod_add_div _ _).symm
  have hy : y.val = y.val % 2 ^ j + 2 ^ j * (y.val / 2 ^ j) := (Nat.mod_add_div _ _).symm
  conv_lhs => rw [hx, affParityCode_add_pow_two_mul ha hd]
  conv_rhs => rw [hy, affParityCode_add_pow_two_mul ha hd]
  rw [hxy]

theorem affParityPerm_orderOf_dvd (a d : ℕ) (ha : a % 2 = 1) (hd : d % 2 = 1) {k : ℕ} (hk : 1 ≤ k) :
    orderOf (affParityPerm a d ha hd k) ∣ 2 ^ (k - 1) := by
  refine orderOf_dvd_of_pow_eq_one (PadicIsomGroup_two_pow_pred_eq_one hk
    ⟨affParityPerm a d ha hd k, affParityPerm_mem_PadicIsomGroup a d ha hd k⟩ fun x => ?_)
  rw [affParityPerm_val]
  have h := affParityCode_mod_pow (a := a) (d := d) hk x.val
  simpa [affParityCode, affIter_zero] using h

theorem omegaEquiv_mem_PadicIsomGroup (k : ℕ) :
    omegaEquiv k ∈ PadicIsomGroup 2 (by decide) k := by
  intro j hjk x y hxy
  exact (omegaMap_isometry_mod_pow hjk x y).mpr hxy

theorem omega_comp_collatzParityPerm_props {k : ℕ} (hk : 3 ≤ k) :
    omegaEquiv k * collatzParityPerm k ∈ PadicIsomGroup 2 (by decide) k ∧
    Equiv.Perm.sign (omegaEquiv k * collatzParityPerm k) = -1 ∧
    (∀ x : Fin (2 ^ k), (omegaEquiv k * collatzParityPerm k) x ≠ x) := by
  have hmem : omegaEquiv k * collatzParityPerm k ∈ PadicIsomGroup 2 (by decide) k :=
    Subgroup.mul_mem _ (omegaEquiv_mem_PadicIsomGroup k)
      (affParityPerm_mem_PadicIsomGroup 3 1 (by decide) (by decide) k)
  have hsign_omega : Equiv.Perm.sign (omegaEquiv k) = 1 := by
    have hinv : ∀ x, omegaEquiv k (omegaEquiv k x) = x := fun x => omegaMap_involutive k x
    have hnofix : ∀ x, omegaEquiv k x ≠ x := fun x => omegaMap_no_fixed_point (by omega) x
    -- Wait: omegaEquiv k = collatzConjEquiv k⁻¹ * bitNotEquiv k * collatzConjEquiv k!
    have hconj : omegaEquiv k = (collatzConjEquiv k)⁻¹ * bitNotEquiv k * collatzConjEquiv k := by
      ext x; rfl
    rw [hconj, map_mul, map_mul, map_inv]
    have hbit_sign : Equiv.Perm.sign (bitNotEquiv k) = 1 := by
      -- bitNotEquiv k = flip top bit ∘ liftPerm2 (bitNotEquiv (k-1)) = fiberSwapSet univ * ...
      -- Even simpler: bitNotEquiv k is a product of 2^(k-1) disjoint transpositions {x, 2^k - 1 - x}!
      have hswap_all : Equiv.Perm.sign (bitNotEquiv k) = (-1 : ℤˣ) ^ (2 ^ (k - 1)) := by
        let s : Finset (Fin (2 ^ (k - 1))) := Finset.univ
        let e : Fin (2 ^ k) ≃ Fin (2 * 2 ^ (k - 1)) :=
          finCongr (by rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ k)])
        have hperm : ∀ x : Fin (2 ^ k), (bitNotEquiv k x).val = 2 ^ k - 1 - x.val := fun _ => rfl
        -- Conjugate bitNotEquiv k by (x ↦ x if x < 2^(k-1) else 3*2^(k-1) - 1 - x) to fiberSwapSet univ!
        let m := 2 ^ (k - 1)
        have h2m : 2 * m = 2 ^ k := by dsimp only [m]; rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ k)]
        let τ : Fin (2 * m) ≃ Fin (2 * m) :=
          { toFun := fun x => if hx : x.val < m then x else ⟨3 * m - 1 - x.val, by omega⟩
            invFun := fun y => if hy : y.val < m then y else ⟨3 * m - 1 - y.val, by omega⟩
            left_inv := fun x => by
              apply Fin.ext; by_cases hx : x.val < m
              · simp [hx]
              · simp only [hx, ↓reduceDIte, show ¬ 3 * m - 1 - x.val < m by omega]; omega
            right_inv := fun y => by
              apply Fin.ext; by_cases hy : y.val < m
              · simp [hy]
              · simp only [hy, ↓reduceDIte, show ¬ 3 * m - 1 - y.val < m by omega]; omega }
        have hconj2 : (e.trans τ).permCongr (bitNotEquiv k) = fiberSwapSet (Finset.univ : Finset (Fin m)) := by
          ext x
          change (τ (e (bitNotEquiv k (e.symm (τ.symm x))))).val = (fiberSwapSet Finset.univ x).val
          have hx_lt := x.isLt
          by_cases hx : x.val < m
          · have htx : τ.symm x = x := by apply Fin.ext; simp [τ, hx]
            rw [htx]
            have hbit : (bitNotEquiv k (e.symm x)).val = 2 * m - 1 - x.val := by
              rw [hperm]; change 2 ^ k - 1 - x.val = _; omega
            have heval : (e (bitNotEquiv k (e.symm x))).val = 2 * m - 1 - x.val := hbit
            have hnot_lt : ¬ (e (bitNotEquiv k (e.symm x))).val < m := by omega
            have hlhs_val : ∀ u : Fin (2 * m), ¬ u.val < m → (τ u).val = 3 * m - 1 - u.val := fun u hu => by
              simp [τ, hu]
            rw [hlhs_val _ hnot_lt, heval]
            simp only [fiberSwapSet, Equiv.coe_fn_mk, hx, ↓reduceDIte, Finset.mem_univ, ↓reduceIte]
            omega
          · have htx : (τ.symm x).val = 3 * m - 1 - x.val := by
              dsimp only [τ, Equiv.coe_fn_symm_mk]; simp [hx]
            have hbit : (bitNotEquiv k (e.symm (τ.symm x))).val = x.val - m := by
              rw [hperm]; change 2 ^ k - 1 - (τ.symm x).val = _; rw [htx]; omega
            have heval : (e (bitNotEquiv k (e.symm (τ.symm x)))).val = x.val - m := hbit
            have hlt_m : (e (bitNotEquiv k (e.symm (τ.symm x)))).val < m := by omega
            have hlhs_val : ∀ u : Fin (2 * m), u.val < m → (τ u).val = u.val := fun u hu => by
              simp [τ, hu]
            rw [hlhs_val _ hlt_m, heval]
            simp only [fiberSwapSet, Equiv.coe_fn_mk, hx, ↓reduceDIte, Finset.mem_univ, ↓reduceIte]
        have hs := Equiv.Perm.sign_permCongr (e.trans τ) (bitNotEquiv k)
        rw [← hs, hconj2, sign_fiberSwapSet, Finset.card_univ, Fintype.card_fin]
      rw [hswap_all, neg_one_pow_eq_mod_two _ 0 (by
        have h2 : 2 ∣ 2 ^ (k - 1) := dvd_pow_self 2 (by omega)
        exact Nat.mod_eq_zero_of_dvd h2), pow_zero]
    rw [hbit_sign, mul_one]
    rcases Int.units_eq_one_or (Equiv.Perm.sign (collatzConjEquiv k)) with h | h <;> rw [h] <;> decide
  refine ⟨hmem, ?_, ?_⟩
  · rw [map_mul, hsign_omega, collatzParityPerm_sign_neg_one hk, one_mul]
  · intro x hfix
    rw [Equiv.Perm.coe_mul, Function.comp_apply, collatzParityPerm_eq_collatzConjEquiv] at hfix
    have hcomp := omegaMap_parity_complement (j := 0) (k := k) (by omega) (collatzConjEquiv k x)
    have hpar_c : (collatzConjEquiv k x).val % 2 = x.val % 2 := by
      rw [← collatzParityPerm_eq_collatzConjEquiv, collatzParityPerm, affParityPerm_val]
      simpa [affParityCode, affIter_zero] using affParityCode_mod_pow (a := 3) (d := 1)
        (by omega : 1 ≤ k) x.val
    have hpar_o : (omegaEquiv k (collatzConjEquiv k x)).val % 2 = 1 - (collatzConjEquiv k x).val % 2 := by
      simpa [pow_zero, Nat.div_one, omegaMap] using hcomp
    have heq := congrArg (fun z : Fin (2 ^ k) => z.val % 2) hfix
    omega

/-! ### Oriented Sylow `3`-Subgroup `Sylow3IsomGroup k` & `matthewsLupei3` Power-of-`3` Cycle Theorem -/

/-- Oriented `3`-adic wreath Sylow `3`-subgroup `Sylow3IsomGroup k ≤ Equiv.Perm (Fin (3^k))`:
`3`-adic isometries whose action on every `3`-element fiber `{x, x + 3^j, x + 2*3^j} mod 3^{j+1}`
is a cyclic shift (`+ 3^j` preserved mod `3^{j+1}`). -/
def Sylow3IsomGroup (k : ℕ) : Subgroup (Equiv.Perm (Fin (3 ^ k))) where
  carrier := {g : Equiv.Perm (Fin (3 ^ k)) |
    g ∈ PadicIsomGroup 3 (by decide) k ∧
    ∀ j < k, ∀ x y : Fin (3 ^ k),
      ((y.val : ZMod (3 ^ (j + 1))) = (x.val : ZMod (3 ^ (j + 1))) + (3 ^ j : ℕ)) →
      (((g y).val : ZMod (3 ^ (j + 1))) = ((g x).val : ZMod (3 ^ (j + 1))) + (3 ^ j : ℕ))}
  one_mem' := ⟨Subgroup.one_mem _, fun _ _ _ _ h => h⟩
  mul_mem' := fun ha hb =>
    ⟨Subgroup.mul_mem _ ha.1 hb.1, fun j hjk x y hxy => ha.2 j hjk _ _ (hb.2 j hjk x y hxy)⟩
  inv_mem' := fun {g} hg => by
    refine ⟨Subgroup.inv_mem _ hg.1, fun j hjk x y hxy => ?_⟩
    have h3j_pos : 0 < 3 ^ j := Nat.pow_pos (by decide)
    have hsame_j : (g⁻¹ y).val % 3 ^ j = (g⁻¹ x).val % 3 ^ j := by
      refine (Subgroup.inv_mem _ hg.1) j hjk.le y x ?_
      have hdvd : 3 ^ j ∣ 3 ^ (j + 1) := Nat.pow_dvd_pow 3 (Nat.le_succ j)
      have hzm : ((y.val : ℕ) : ZMod (3 ^ j)) = ((x.val : ℕ) : ZMod (3 ^ j)) := by
        have h1 := congrArg (ZMod.castHom hdvd (ZMod (3 ^ j))) hxy
        simp only [map_add, map_natCast, ZMod.natCast_self, add_zero] at h1
        exact h1
      exact (ZMod.natCast_eq_natCast_iff' y.val x.val (3 ^ j)).mp hzm
    have hdiff_s : ∃ s : ℕ, s < 3 ∧
        ((g⁻¹ y).val : ZMod (3 ^ (j + 1))) = ((g⁻¹ x).val : ZMod (3 ^ (j + 1))) + (s * 3 ^ j : ℕ) := by
      have hsub_dvd : 3 ^ j ∣ ((g⁻¹ y).val + 3 ^ (j + 1) - (g⁻¹ x).val % 3 ^ (j + 1)) := by
        have h1 : (g⁻¹ x).val % 3 ^ (j + 1) % 3 ^ j = (g⁻¹ x).val % 3 ^ j :=
          Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 3 (Nat.le_succ j))
        have hle : (g⁻¹ x).val % 3 ^ (j + 1) ≤ 3 ^ (j + 1) := (Nat.mod_lt _ (Nat.pow_pos (by decide))).le
        have hq_le : (g⁻¹ x).val % 3 ^ (j + 1) / 3 ^ j ≤ 3 := by
          have hlt : (g⁻¹ x).val % 3 ^ (j + 1) < 3 ^ j * 3 := by
            rw [← pow_succ]; exact Nat.mod_lt _ (Nat.pow_pos (by decide))
          exact (Nat.div_lt_of_lt_mul hlt).le
        have hd1 := Nat.mod_add_div (g⁻¹ y).val (3 ^ j)
        have hd2 := Nat.mod_add_div ((g⁻¹ x).val % 3 ^ (j + 1)) (3 ^ j)
        have h3j1 : 3 ^ (j + 1) = 3 ^ j * 3 := pow_succ 3 j
        have hsub1 : (g⁻¹ x).val % 3 ^ (j + 1) ≤ (g⁻¹ y).val + 3 ^ (j + 1) := le_trans hle (Nat.le_add_left _ _)
        have hsub2 : (g⁻¹ x).val % 3 ^ (j + 1) / 3 ^ j ≤ (g⁻¹ y).val / 3 ^ j + 3 :=
          le_trans hq_le (Nat.le_add_left _ _)
        refine ⟨(g⁻¹ y).val / 3 ^ j + 3 - (g⁻¹ x).val % 3 ^ (j + 1) / 3 ^ j, ?_⟩
        zify [hsub1, hsub2]
        zify at hd1 hd2 h1 hsame_j h3j1
        linarith
      rcases hsub_dvd with ⟨q, hq⟩
      refine ⟨q % 3, Nat.mod_lt q (by decide), ?_⟩
      have hle : (g⁻¹ x).val % 3 ^ (j + 1) ≤ 3 ^ (j + 1) := (Nat.mod_lt _ (Nat.pow_pos (by decide))).le
      have hnat : (g⁻¹ y).val + 3 ^ (j + 1) = (g⁻¹ x).val % 3 ^ (j + 1) + 3 ^ j * q := by omega
      have hzm := congrArg (Nat.cast (R := ZMod (3 ^ (j + 1)))) hnat
      rw [Nat.cast_add, ZMod.natCast_self, add_zero, Nat.cast_add, ZMod.natCast_mod, Nat.cast_mul] at hzm
      have hq_mod : ((3 ^ j : ℕ) : ZMod (3 ^ (j + 1))) * (q : ZMod (3 ^ (j + 1))) =
          ((q % 3 * 3 ^ j : ℕ) : ZMod (3 ^ (j + 1))) := by
        have hdm : q = q % 3 + 3 * (q / 3) := (Nat.mod_add_div q 3).symm
        conv_lhs => rw [hdm]
        rw [Nat.cast_add, Nat.cast_mul]
        have hzero : ((3 ^ j : ℕ) : ZMod (3 ^ (j + 1))) * ((3 : ℕ) : ZMod (3 ^ (j + 1))) = 0 := by
          rw [← Nat.cast_mul, ← pow_succ, ZMod.natCast_self]
        calc ((3 ^ j : ℕ) : ZMod (3 ^ (j + 1))) * ((q % 3 : ℕ) + (3 : ℕ) * (q / 3 : ℕ))
            = ((q % 3 : ℕ) : ZMod (3 ^ (j + 1))) * (3 ^ j : ℕ) +
                (((3 ^ j : ℕ) : ZMod (3 ^ (j + 1))) * (3 : ℕ)) * (q / 3 : ℕ) := by ring
          _ = ((q % 3 : ℕ) : ZMod (3 ^ (j + 1))) * (3 ^ j : ℕ) := by rw [hzero, zero_mul, add_zero]
          _ = ((q % 3 * 3 ^ j : ℕ) : ZMod (3 ^ (j + 1))) := by rw [Nat.cast_mul]
      rw [hq_mod] at hzm
      exact hzm
    rcases hdiff_s with ⟨s, hs3, hs_eq⟩
    have hs1 : s = 1 := by
      have hpow_step : ∀ u v : Fin (3 ^ k), ∀ t : ℕ,
          ((v.val : ZMod (3 ^ (j + 1))) = (u.val : ZMod (3 ^ (j + 1))) + (t * 3 ^ j : ℕ)) →
          (((g v).val : ZMod (3 ^ (j + 1))) = ((g u).val : ZMod (3 ^ (j + 1))) + (t * 3 ^ j : ℕ)) := by
        intro u v t
        induction t generalizing v with
        | zero =>
          intro huv
          simp only [zero_mul, Nat.cast_zero, add_zero] at huv ⊢
          have hmod := (ZMod.natCast_eq_natCast_iff' v.val u.val (3 ^ (j + 1))).mp huv
          have hgm := hg.1 (j + 1) hjk v u hmod
          rw [← ZMod.natCast_mod, hgm, ZMod.natCast_mod]
        | succ t iht =>
          intro huv
          have h3j1_le : 3 ^ (j + 1) ≤ 3 ^ k := Nat.pow_le_pow_right (by decide) hjk
          let w : Fin (3 ^ k) :=
            ⟨(u.val + t * 3 ^ j) % 3 ^ (j + 1),
              lt_of_lt_of_le (Nat.mod_lt _ (Nat.pow_pos (by decide))) h3j1_le⟩
          have hw_eq : (w.val : ZMod (3 ^ (j + 1))) = (u.val : ZMod (3 ^ (j + 1))) + (t * 3 ^ j : ℕ) := by
            dsimp only [w]; rw [ZMod.natCast_mod]; push_cast; rfl
          have hvw : (v.val : ZMod (3 ^ (j + 1))) = (w.val : ZMod (3 ^ (j + 1))) + (3 ^ j : ℕ) := by
            rw [hw_eq, huv]; push_cast; ring
          have hgw := iht w hw_eq
          have hgv := hg.2 j hjk w v hvw
          rw [hgv, hgw]; push_cast; ring
      have happ := hpow_step (g⁻¹ x) (g⁻¹ y) s hs_eq
      have hgy : g (g⁻¹ y) = y := g.apply_symm_apply y
      have hgx : g (g⁻¹ x) = x := g.apply_symm_apply x
      rw [hgy, hgx] at happ
      have heq_z : ((s * 3 ^ j : ℕ) : ZMod (3 ^ (j + 1))) = ((3 ^ j : ℕ) : ZMod (3 ^ (j + 1))) :=
        add_left_cancel (happ.symm.trans hxy)
      have hmod := (ZMod.natCast_eq_natCast_iff' (s * 3 ^ j) (3 ^ j) (3 ^ (j + 1))).mp heq_z
      have h3j1 : 3 ^ (j + 1) = 3 * 3 ^ j := pow_succ' 3 j
      have h1 : (s * 3 ^ j) % (3 ^ (j + 1)) = s * 3 ^ j := Nat.mod_eq_of_lt (by rw [h3j1]; nlinarith)
      have h2 : (3 ^ j) % (3 ^ (j + 1)) = 3 ^ j := Nat.mod_eq_of_lt (by rw [h3j1]; nlinarith)
      rw [h1, h2] at hmod
      nlinarith
    rw [hs1, one_mul] at hs_eq
    exact hs_eq

/-- Projection of `g ∈ Sylow3IsomGroup (k + 1)` down to `Sylow3IsomGroup k`. -/
noncomputable def sylow3Proj (k : ℕ) (g : Sylow3IsomGroup (k + 1)) : Sylow3IsomGroup k := by
  have h3k_pos : 0 < 3 ^ k := Nat.pow_pos (by decide)
  have h3k_le : 3 ^ k ≤ 3 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ k)
  let f : Fin (3 ^ k) → Fin (3 ^ k) := fun x =>
    ⟨(g.1 ⟨x.val, lt_of_lt_of_le x.isLt h3k_le⟩).val % 3 ^ k, Nat.mod_lt _ h3k_pos⟩
  have hf_inj : Function.Injective f := fun x y heq => by
    have href := reflects_mod_of_preserves_mod (p := 3) (k := k + 1) (j := k) (by decide)
      (Nat.le_succ k) g.1 (g.2.1 k (Nat.le_succ k))
      ⟨x.val, lt_of_lt_of_le x.isLt h3k_le⟩ ⟨y.val, lt_of_lt_of_le y.isLt h3k_le⟩
      (congrArg Fin.val heq)
    apply Fin.ext
    simpa [Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt] using href
  let σ : Equiv.Perm (Fin (3 ^ k)) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  refine ⟨σ, fun j hjk x y hxy => ?_, fun j hjk x y hxy => ?_⟩
  · have hpres := g.2.1 j (le_trans hjk (Nat.le_succ k))
      ⟨x.val, lt_of_lt_of_le x.isLt h3k_le⟩ ⟨y.val, lt_of_lt_of_le y.isLt h3k_le⟩ hxy
    have hdvd : 3 ^ j ∣ 3 ^ k := Nat.pow_dvd_pow 3 hjk
    change ((g.1 ⟨x.val, _⟩).val % 3 ^ k) % 3 ^ j = ((g.1 ⟨y.val, _⟩).val % 3 ^ k) % 3 ^ j
    rw [Nat.mod_mod_of_dvd _ hdvd, Nat.mod_mod_of_dvd _ hdvd]
    exact hpres
  · have hstep := g.2.2 j (lt_trans hjk (Nat.lt_succ_self k))
      ⟨x.val, lt_of_lt_of_le x.isLt h3k_le⟩ ⟨y.val, lt_of_lt_of_le y.isLt h3k_le⟩ hxy
    have hdvd : 3 ^ (j + 1) ∣ 3 ^ k := Nat.pow_dvd_pow 3 hjk
    change (((g.1 ⟨y.val, _⟩).val % 3 ^ k : ℕ) : ZMod (3 ^ (j + 1))) =
      (((g.1 ⟨x.val, _⟩).val % 3 ^ k : ℕ) : ZMod (3 ^ (j + 1))) + (3 ^ j : ℕ)
    have hcast : ∀ n : ℕ, ((n % 3 ^ k : ℕ) : ZMod (3 ^ (j + 1))) = (n : ZMod (3 ^ (j + 1))) := fun n => by
      rw [← ZMod.natCast_mod (n % 3 ^ k), Nat.mod_mod_of_dvd _ hdvd, ZMod.natCast_mod]
    rw [hcast, hcast]
    exact hstep

/-- Explicit wreath bijection `Sylow3IsomGroup (k + 1) ≃ Sylow3IsomGroup k × (Fin (3^k) → Fin 3)`. -/
noncomputable def sylow3Equiv (k : ℕ) :
    Sylow3IsomGroup (k + 1) ≃ Sylow3IsomGroup k × (Fin (3 ^ k) → Fin 3) where
  toFun g :=
    (sylow3Proj k g,
     fun x => ⟨(g.1 ⟨x.val, lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) (Nat.le_succ k))⟩).val / 3 ^ k,
       Nat.div_lt_of_lt_mul (by rw [← pow_succ]; exact (g.1 _).isLt)⟩)
  invFun p := by
    have h3k_pos : 0 < 3 ^ k := Nat.pow_pos (by decide)
    have hpow : 3 ^ (k + 1) = 3 * 3 ^ k := pow_succ' 3 k
    let h := p.1.1
    let c := p.2
    let toF : Fin (3 ^ (k + 1)) → Fin (3 ^ (k + 1)) := fun z =>
      let x : Fin (3 ^ k) := ⟨z.val % 3 ^ k, Nat.mod_lt _ h3k_pos⟩
      let s : ℕ := z.val / 3 ^ k
      ⟨(h x).val + ((s + (c x).val) % 3) * 3 ^ k, by
        have := (h x).isLt; have := Nat.mod_lt (s + (c x).val) (by decide : 0 < 3); nlinarith⟩
    have htoF_inj : Function.Injective toF := fun z₁ z₂ heq => by
      have hval := congrArg Fin.val heq
      dsimp only [toF] at hval
      have hmod : (h ⟨z₁.val % 3 ^ k, Nat.mod_lt _ h3k_pos⟩).val =
          (h ⟨z₂.val % 3 ^ k, Nat.mod_lt _ h3k_pos⟩).val := by
        have h1 := congrArg (· % 3 ^ k) hval
        rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
            Nat.mod_eq_of_lt (h _).isLt, Nat.mod_eq_of_lt (h _).isLt] at h1
        exact h1
      have hx_eq : z₁.val % 3 ^ k = z₂.val % 3 ^ k := congrArg Fin.val (h.injective (Fin.ext hmod))
      have hxe : (⟨z₁.val % 3 ^ k, Nat.mod_lt _ h3k_pos⟩ : Fin (3 ^ k)) =
          ⟨z₂.val % 3 ^ k, Nat.mod_lt _ h3k_pos⟩ := Fin.ext hx_eq
      rw [hxe] at hval
      have hq1 : z₁.val / 3 ^ k < 3 := Nat.div_lt_of_lt_mul (by rw [← pow_succ]; exact z₁.isLt)
      have hq2 : z₂.val / 3 ^ k < 3 := Nat.div_lt_of_lt_mul (by rw [← pow_succ]; exact z₂.isLt)
      have hdiv_eq : (z₁.val / 3 ^ k + (c ⟨z₂.val % 3 ^ k, Nat.mod_lt _ h3k_pos⟩).val) % 3 =
          (z₂.val / 3 ^ k + (c ⟨z₂.val % 3 ^ k, Nat.mod_lt _ h3k_pos⟩).val) % 3 := by
        have := Nat.add_left_cancel hval
        exact Nat.eq_of_mul_eq_mul_right h3k_pos this
      have hc_lt := (c ⟨z₂.val % 3 ^ k, Nat.mod_lt _ h3k_pos⟩).isLt
      have hq_eq : z₁.val / 3 ^ k = z₂.val / 3 ^ k := by
        have h3eq : ∀ a b c0 : ℕ, a < 3 → b < 3 → c0 < 3 → (a + c0) % 3 = (b + c0) % 3 → a = b := by
          intro a b c0 ha hb hc0 hab; omega
        exact h3eq _ _ _ hq1 hq2 hc_lt hdiv_eq
      apply Fin.ext
      have h1 := (Nat.mod_add_div z₁.val (3 ^ k)).symm
      have h2 := (Nat.mod_add_div z₂.val (3 ^ k)).symm
      rw [h1, h2, hx_eq, hq_eq]
    let σ : Equiv.Perm (Fin (3 ^ (k + 1))) :=
      Equiv.ofBijective toF (Finite.injective_iff_bijective.mp htoF_inj)
    refine ⟨σ, fun j hjk z₁ z₂ hz => ?_, fun j hjk z₁ z₂ hz => ?_⟩
    · rcases eq_or_lt_of_le hjk with rfl | hlt
      · have hz_eq : z₁ = z₂ := Fin.ext (by rwa [Nat.mod_eq_of_lt z₁.isLt, Nat.mod_eq_of_lt z₂.isLt] at hz)
        rw [hz_eq]
      · have hjk' : j ≤ k := by omega
        have hdvd : 3 ^ j ∣ 3 ^ k := Nat.pow_dvd_pow 3 hjk'
        have hx_mod : (z₁.val % 3 ^ k) % 3 ^ j = (z₂.val % 3 ^ k) % 3 ^ j := by
          rw [Nat.mod_mod_of_dvd _ hdvd, Nat.mod_mod_of_dvd _ hdvd]; exact hz
        have hh : (h ⟨z₁.val % 3 ^ k, Nat.mod_lt _ h3k_pos⟩).val % 3 ^ j =
            (h ⟨z₂.val % 3 ^ k, Nat.mod_lt _ h3k_pos⟩).val % 3 ^ j :=
          p.1.2.1 j hjk' ⟨z₁.val % 3 ^ k, Nat.mod_lt _ h3k_pos⟩
            ⟨z₂.val % 3 ^ k, Nat.mod_lt _ h3k_pos⟩ hx_mod
        change (toF z₁).val % 3 ^ j = (toF z₂).val % 3 ^ j
        dsimp only [toF]
        have hadd_mod : ∀ a b : ℕ, (a + b * 3 ^ k) % 3 ^ j = a % 3 ^ j := fun a b => by
          rw [Nat.add_mod, Nat.mul_mod, Nat.mod_eq_zero_of_dvd hdvd, mul_zero,
              Nat.zero_mod, add_zero, Nat.mod_mod]
        rw [hadd_mod, hadd_mod]
        exact hh
    · rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hjk) with hj_eq | hlt
      · subst hj_eq
        have hsame_k : z₂.val % 3 ^ j = z₁.val % 3 ^ j := by
          have hdvd : 3 ^ j ∣ 3 ^ (j + 1) := Nat.pow_dvd_pow 3 (Nat.le_succ j)
          have h1 := congrArg (ZMod.castHom hdvd (ZMod (3 ^ j))) hz
          simp only [map_add, map_natCast, ZMod.natCast_self, add_zero] at h1
          exact (ZMod.natCast_eq_natCast_iff' z₂.val z₁.val (3 ^ j)).mp h1
        have hxe : (⟨z₂.val % 3 ^ j, Nat.mod_lt _ h3k_pos⟩ : Fin (3 ^ j)) =
            ⟨z₁.val % 3 ^ j, Nat.mod_lt _ h3k_pos⟩ := Fin.ext hsame_k
        have hq_succ : z₂.val / 3 ^ j = (z₁.val / 3 ^ j + 1) % 3 := by
          have hdm1 := Nat.mod_add_div z₁.val (3 ^ j)
          have hdm2 := Nat.mod_add_div z₂.val (3 ^ j)
          have hrem1 := Nat.mod_lt z₁.val h3k_pos
          have hrem2 := Nat.mod_lt z₂.val h3k_pos
          have hq1 : z₁.val / 3 ^ j < 3 := Nat.div_lt_of_lt_mul (by rw [← pow_succ]; exact z₁.isLt)
          have hq2 : z₂.val / 3 ^ j < 3 := Nat.div_lt_of_lt_mul (by rw [← pow_succ]; exact z₂.isLt)
          have hmod := (ZMod.natCast_eq_natCast_iff' z₂.val (z₁.val + 3 ^ j) (3 ^ (j + 1))).mp
            (by simpa [Nat.cast_add] using hz)
          rw [Nat.mod_eq_of_lt z₂.isLt] at hmod
          by_cases hq1_2 : z₁.val / 3 ^ j < 2
          · have hlt1 : z₁.val + 3 ^ j < 3 ^ (j + 1) := by nlinarith [hpow]
            rw [Nat.mod_eq_of_lt hlt1] at hmod
            have hmul_eq : 3 ^ j * (z₂.val / 3 ^ j) = 3 ^ j * (z₁.val / 3 ^ j + 1) := by linarith
            have hq_eq := Nat.eq_of_mul_eq_mul_left h3k_pos hmul_eq
            rw [hq_eq, Nat.mod_eq_of_lt (by omega)]
          · have hq1_eq : z₁.val / 3 ^ j = 2 := by omega
            rw [hq1_eq] at hdm1 ⊢
            have hge1 : 3 ^ (j + 1) ≤ z₁.val + 3 ^ j := by omega
            have hlt2 : z₁.val + 3 ^ j - 3 ^ (j + 1) < 3 ^ (j + 1) := by omega
            have hmod2 : (z₁.val + 3 ^ j) % 3 ^ (j + 1) = z₁.val + 3 ^ j - 3 ^ (j + 1) := by
              rw [Nat.mod_eq_sub_mod hge1, Nat.mod_eq_of_lt hlt2]
            rw [hmod2] at hmod
            have hmul_eq : 3 ^ j * (z₂.val / 3 ^ j) = 3 ^ j * 0 := by omega
            have := Nat.eq_of_mul_eq_mul_left h3k_pos hmul_eq
            omega
        change ((toF z₂).val : ZMod (3 ^ (j + 1))) = ((toF z₁).val : ZMod (3 ^ (j + 1))) + (3 ^ j : ℕ)
        dsimp only [toF]
        rw [hxe, hq_succ]
        have hq_add : ((z₁.val / 3 ^ j + 1) % 3 + (c ⟨z₁.val % 3 ^ j, Nat.mod_lt _ h3k_pos⟩).val) % 3 =
            ((z₁.val / 3 ^ j + (c ⟨z₁.val % 3 ^ j, Nat.mod_lt _ h3k_pos⟩).val) % 3 + 1) % 3 := by omega
        rw [hq_add]
        set t := (z₁.val / 3 ^ j + (c ⟨z₁.val % 3 ^ j, Nat.mod_lt _ h3k_pos⟩).val) % 3
        have ht3 : t < 3 := Nat.mod_lt _ (by decide)
        interval_cases t <;> push_cast
        · ring
        · ring
        · have h3zero : (3 : ZMod (3 ^ (j + 1))) * (3 : ZMod (3 ^ (j + 1))) ^ j = 0 := by
            rw [← pow_succ']
            change ((3 : ℕ) : ZMod (3 ^ (j + 1))) ^ (j + 1) = 0
            rw [← Nat.cast_pow, ZMod.natCast_self]
          calc ((h ⟨z₁.val % 3 ^ j, Nat.mod_lt _ h3k_pos⟩).val : ZMod (3 ^ (j + 1))) + 0 * (3 : ZMod (3 ^ (j + 1))) ^ j
              = ((h ⟨z₁.val % 3 ^ j, Nat.mod_lt _ h3k_pos⟩).val : ZMod (3 ^ (j + 1))) +
                  3 * (3 : ZMod (3 ^ (j + 1))) ^ j := by rw [h3zero, zero_mul]
            _ = ((h ⟨z₁.val % 3 ^ j, Nat.mod_lt _ h3k_pos⟩).val : ZMod (3 ^ (j + 1))) +
                  2 * (3 : ZMod (3 ^ (j + 1))) ^ j + (3 : ZMod (3 ^ (j + 1))) ^ j := by ring
      · have hdvd : 3 ^ (j + 1) ∣ 3 ^ k := Nat.pow_dvd_pow 3 hlt
        have hcast : ∀ n : ℕ, ((n % 3 ^ k : ℕ) : ZMod (3 ^ (j + 1))) = (n : ZMod (3 ^ (j + 1))) := fun n => by
          rw [← ZMod.natCast_mod (n % 3 ^ k), Nat.mod_mod_of_dvd _ hdvd, ZMod.natCast_mod]
        have hxy : (((z₂.val % 3 ^ k : ℕ) : ZMod (3 ^ (j + 1))) =
            ((z₁.val % 3 ^ k : ℕ) : ZMod (3 ^ (j + 1))) + (3 ^ j : ℕ)) := by
          rw [hcast, hcast]; exact hz
        have hh := p.1.2.2 j hlt ⟨z₁.val % 3 ^ k, Nat.mod_lt _ h3k_pos⟩
          ⟨z₂.val % 3 ^ k, Nat.mod_lt _ h3k_pos⟩ hxy
        change ((toF z₂).val : ZMod (3 ^ (j + 1))) = ((toF z₁).val : ZMod (3 ^ (j + 1))) + (3 ^ j : ℕ)
        dsimp only [toF]
        have h3k_zero : (3 : ZMod (3 ^ (j + 1))) ^ k = 0 := by
          change ((3 : ℕ) : ZMod (3 ^ (j + 1))) ^ k = 0
          rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]; exact hdvd
        push_cast
        rw [h3k_zero, mul_zero, mul_zero, add_zero, add_zero]
        simpa [Nat.cast_pow] using hh
  left_inv g := by
    apply Subtype.ext; ext z
    have h3k_pos : 0 < 3 ^ k := Nat.pow_pos (by decide)
    have h3k_le : 3 ^ k ≤ 3 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ k)
    have hpow : 3 ^ (k + 1) = 3 * 3 ^ k := pow_succ' 3 k
    set x : Fin (3 ^ (k + 1)) := ⟨z.val % 3 ^ k, lt_of_lt_of_le (Nat.mod_lt _ h3k_pos) h3k_le⟩
    set s := z.val / 3 ^ k
    have hs3 : s < 3 := Nat.div_lt_of_lt_mul (by rw [← pow_succ]; exact z.isLt)
    have hstep_s : ∀ t : ℕ, ∀ v : Fin (3 ^ (k + 1)),
        (v.val : ZMod (3 ^ (k + 1))) = (x.val : ZMod (3 ^ (k + 1))) + (t * 3 ^ k : ℕ) →
        ((g.1 v).val : ZMod (3 ^ (k + 1))) = ((g.1 x).val : ZMod (3 ^ (k + 1))) + (t * 3 ^ k : ℕ) := by
      intro t
      induction t with
      | zero =>
        intro v hv
        simp only [zero_mul, Nat.cast_zero, add_zero] at hv ⊢
        have hmod := (ZMod.natCast_eq_natCast_iff' v.val x.val (3 ^ (k + 1))).mp hv
        rw [Nat.mod_eq_of_lt v.isLt, Nat.mod_eq_of_lt x.isLt] at hmod
        rw [show v = x from Fin.ext hmod]
      | succ t iht =>
        intro v hv
        let w : Fin (3 ^ (k + 1)) := ⟨(x.val + t * 3 ^ k) % 3 ^ (k + 1), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
        have hw : (w.val : ZMod (3 ^ (k + 1))) = (x.val : ZMod (3 ^ (k + 1))) + (t * 3 ^ k : ℕ) := by
          dsimp only [w]; rw [ZMod.natCast_mod]; push_cast; rfl
        have hvw : (v.val : ZMod (3 ^ (k + 1))) = (w.val : ZMod (3 ^ (k + 1))) + (3 ^ k : ℕ) := by
          rw [hw, hv]; push_cast; ring
        rw [g.2.2 k (Nat.lt_succ_self k) w v hvw, iht w hw]; push_cast; ring
    have hz_eq : (z.val : ZMod (3 ^ (k + 1))) = (x.val : ZMod (3 ^ (k + 1))) + (s * 3 ^ k : ℕ) := by
      have hdm : z.val = x.val + s * 3 ^ k := by
        dsimp only [x, s]; have h := Nat.mod_add_div z.val (3 ^ k); nlinarith
      conv_lhs => rw [hdm]
      push_cast; rfl
    have hgz := hstep_s s z hz_eq
    have hgz_nat : (g.1 z).val = (g.1 x).val % 3 ^ k + ((s + (g.1 x).val / 3 ^ k) % 3) * 3 ^ k := by
      have hdm : (g.1 x).val = (g.1 x).val % 3 ^ k + ((g.1 x).val / 3 ^ k) * 3 ^ k := by
        have h := Nat.mod_add_div (g.1 x).val (3 ^ k); nlinarith
      have hq_gx : (g.1 x).val / 3 ^ k < 3 := Nat.div_lt_of_lt_mul (by rw [← pow_succ]; exact (g.1 x).isLt)
      have hrhs_lt : (g.1 x).val % 3 ^ k + ((s + (g.1 x).val / 3 ^ k) % 3) * 3 ^ k < 3 ^ (k + 1) := by
        have h1 := Nat.mod_lt (g.1 x).val h3k_pos
        have h2 := Nat.mod_lt (s + (g.1 x).val / 3 ^ k) (by decide : 0 < 3)
        nlinarith [hpow]
      have hzm_rhs : (((g.1 x).val % 3 ^ k + ((s + (g.1 x).val / 3 ^ k) % 3) * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1))) =
          ((g.1 x).val : ZMod (3 ^ (k + 1))) + (s * 3 ^ k : ℕ) := by
        conv_rhs => rw [hdm]
        push_cast
        have hzero : (3 : ZMod (3 ^ (k + 1))) * (3 : ZMod (3 ^ (k + 1))) ^ k = 0 := by
          rw [← pow_succ']
          change ((3 : ℕ) : ZMod (3 ^ (k + 1))) ^ (k + 1) = 0
          rw [← Nat.cast_pow, ZMod.natCast_self]
        have hq_mod : (((s + (g.1 x).val / 3 ^ k) % 3 : ℕ) : ZMod (3 ^ (k + 1))) * (3 : ZMod (3 ^ (k + 1))) ^ k =
            ((s + (g.1 x).val / 3 ^ k : ℕ) : ZMod (3 ^ (k + 1))) * (3 : ZMod (3 ^ (k + 1))) ^ k := by
          have hdm3 : s + (g.1 x).val / 3 ^ k = (s + (g.1 x).val / 3 ^ k) % 3 + 3 * ((s + (g.1 x).val / 3 ^ k) / 3) :=
            (Nat.mod_add_div _ 3).symm
          conv_rhs => rw [hdm3]
          push_cast
          calc (((s + (g.1 x).val / 3 ^ k) % 3 : ℕ) : ZMod (3 ^ (k + 1))) * (3 : ZMod (3 ^ (k + 1))) ^ k
              = (((s + (g.1 x).val / 3 ^ k) % 3 : ℕ) : ZMod (3 ^ (k + 1))) * (3 : ZMod (3 ^ (k + 1))) ^ k +
                  ((s + (g.1 x).val / 3 ^ k) / 3 : ℕ) * ((3 : ZMod (3 ^ (k + 1))) * (3 : ZMod (3 ^ (k + 1))) ^ k) := by
                rw [hzero, mul_zero, add_zero]
            _ = _ := by ring
        rw [hq_mod]; push_cast; ring
      have hzm_eq : ((g.1 z).val : ZMod (3 ^ (k + 1))) =
          (((g.1 x).val % 3 ^ k + ((s + (g.1 x).val / 3 ^ k) % 3) * 3 ^ k : ℕ) : ZMod (3 ^ (k + 1))) :=
        hgz.trans hzm_rhs.symm
      have hmod := (ZMod.natCast_eq_natCast_iff' _ _ (3 ^ (k + 1))).mp hzm_eq
      rwa [Nat.mod_eq_of_lt (g.1 z).isLt, Nat.mod_eq_of_lt hrhs_lt] at hmod
    exact hgz_nat.symm
  right_inv p := by
    rcases p with ⟨h, c⟩
    have h3k_pos : 0 < 3 ^ k := Nat.pow_pos (by decide)
    apply Prod.ext
    · apply Subtype.ext; ext x
      have hmod_x : x.val % 3 ^ k = x.val := Nat.mod_eq_of_lt x.isLt
      have heta : (⟨x.val % 3 ^ k, Nat.mod_lt _ h3k_pos⟩ : Fin (3 ^ k)) = x := Fin.ext hmod_x
      change ((h.1 ⟨x.val % 3 ^ k, Nat.mod_lt _ h3k_pos⟩).val +
        ((x.val / 3 ^ k + (c ⟨x.val % 3 ^ k, Nat.mod_lt _ h3k_pos⟩).val) % 3) * 3 ^ k) % 3 ^ k = (h.1 x).val
      rw [heta, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (h.1 x).isLt]
    · funext x
      apply Fin.ext
      have hmod_x : x.val % 3 ^ k = x.val := Nat.mod_eq_of_lt x.isLt
      have hdiv_x : x.val / 3 ^ k = 0 := Nat.div_eq_of_lt x.isLt
      have heta : (⟨x.val % 3 ^ k, Nat.mod_lt _ h3k_pos⟩ : Fin (3 ^ k)) = x := Fin.ext hmod_x
      change ((h.1 ⟨x.val % 3 ^ k, Nat.mod_lt _ h3k_pos⟩).val +
        ((x.val / 3 ^ k + (c ⟨x.val % 3 ^ k, Nat.mod_lt _ h3k_pos⟩).val) % 3) * 3 ^ k) / 3 ^ k = (c x).val
      rw [heta, hdiv_x, zero_add, Nat.mod_eq_of_lt (c x).isLt,
          Nat.add_mul_div_right _ _ h3k_pos, Nat.div_eq_of_lt (h.1 x).isLt, zero_add]

/-- **Theorem 2.3 (`Sylow3IsomGroup_card`) — Exact Sylow `3`-Subgroup Cardinality**:
`Nat.card (Sylow3IsomGroup k) = 3 ^ ((3 ^ k - 1) / 2)` for EVERY `k : ℕ`! -/
theorem Sylow3IsomGroup_card (k : ℕ) :
    Nat.card (Sylow3IsomGroup k) = 3 ^ ((3 ^ k - 1) / 2) := by
  induction k with
  | zero =>
    have huniq : Unique (Sylow3IsomGroup 0) :=
      { default := 1
        uniq := fun g => by
          apply Subtype.ext; ext x; have := x.isLt; have := (g.1 x).isLt; omega }
    rw [Nat.card_unique]; rfl
  | succ k ih =>
    rw [Nat.card_congr (sylow3Equiv k), Nat.card_prod, ih, Nat.card_fun, Nat.card_fin, Nat.card_fin,
        ← pow_add]
    congr 1
    have h2 : 2 ∣ 3 ^ k - 1 := by
      rcases Odd.pow (by decide : Odd 3) (n := k) with ⟨t, ht⟩; exact ⟨t, by omega⟩
    have hpow : 3 ^ (k + 1) - 1 = 3 ^ k - 1 + 2 * 3 ^ k := by
      have h1 : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by decide)
      rw [pow_succ']; omega
    rw [hpow]
    rcases h2 with ⟨t, ht⟩
    rw [ht]
    omega

/-- Every `g ∈ Sylow3IsomGroup k` has power-of-`3` order and every cycle length is a power of `3`! -/
theorem Sylow3IsomGroup_power_of_three_cycles (k : ℕ) (g : Sylow3IsomGroup k) :
    (∃ m : ℕ, orderOf g.1 = 3 ^ m) ∧
    (∀ x : Fin (3 ^ k), ∃ m : ℕ, permCycleLen g.1 x = 3 ^ m) := by
  have hord_dvd_card : orderOf g ∣ Nat.card (Sylow3IsomGroup k) := by
    let _ : Fintype (Sylow3IsomGroup k) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card]
    exact orderOf_dvd_card
  rw [Sylow3IsomGroup_card] at hord_dvd_card
  have hord_eq : orderOf g = orderOf g.1 := (Subgroup.orderOf_coe g).symm
  rw [hord_eq] at hord_dvd_card
  rcases (Nat.dvd_prime_pow Nat.prime_three).mp hord_dvd_card with ⟨M, _, hM⟩
  refine ⟨⟨M, hM⟩, fun x => ?_⟩
  rcases (Nat.dvd_prime_pow Nat.prime_three).mp
    (dvd_trans (permCycleLen_dvd_orderOf g.1 x) hord_dvd_card) with ⟨m, _, hm⟩
  exact ⟨m, hm⟩

/-- **`matthewsLupei3` Sylow `3`-Group Membership & Power-of-`3` Cycles**:
since every multiplier of `matthewsLupei3` (`m = [7, 7, 1]`) satisfies `m_i ≡ 1 (mod 3)`,
`mw3ConjPerm matthewsLupei3 rfl matthewsLupei3_isCoprime k ∈ Sylow3IsomGroup k` for EVERY `k : ℕ`,
so `orderOf` and EVERY cycle length of `matthewsLupei3`'s conjugacy permutation is a power of `3`! -/
theorem matthewsLupei3_mem_Sylow3IsomGroup (k : ℕ) :
    mw3ConjPerm matthewsLupei3 rfl matthewsLupei3_isCoprime k ∈ Sylow3IsomGroup k := by
  refine ⟨fun j hjk x y hxy => ?_, fun j hjk x y hxy => ?_⟩
  · rw [mw3ConjPerm_val matthewsLupei3 rfl matthewsLupei3_isCoprime,
        mw3ConjPerm_val matthewsLupei3 rfl matthewsLupei3_isCoprime]
    have hmod_pack : ∀ (w : Fin k → Fin 3),
        packDigits 3 k w % 3 ^ j = packDigits 3 j (fun i => w ⟨i.val, lt_of_lt_of_le i.isLt hjk⟩) := fun w => by
      have hsplit : packDigits 3 k w =
          packDigits 3 j (fun i => w ⟨i.val, lt_of_lt_of_le i.isLt hjk⟩) +
            3 ^ j * ∑ i ∈ Finset.univ.filter (fun i : Fin k => j ≤ i.val), (w i).val * 3 ^ (i.val - j) := by
        unfold packDigits
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin k => i.val < j)]
        congr 1
        · refine Finset.sum_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ fun _ _ => rfl
          · intro _ _; exact Finset.mem_univ _
          · intro i₁ _ i₂ _ h; exact Fin.ext (congrArg (Fin.val (n := j)) h)
          · intro i _
            refine ⟨⟨i.val, lt_of_lt_of_le i.isLt hjk⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, rfl⟩
        · rw [Finset.mul_sum]
          have hfilt : Finset.univ.filter (fun i : Fin k => ¬ i.val < j) =
              Finset.univ.filter (fun i : Fin k => j ≤ i.val) := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
          rw [hfilt]
          refine Finset.sum_congr rfl fun i hi => ?_
          have hij : j ≤ i.val := (Finset.mem_filter.mp hi).2
          rw [show (w i).val * 3 ^ i.val = 3 ^ j * ((w i).val * 3 ^ (i.val - j)) by
            rw [← mul_left_comm, ← pow_add, Nat.add_sub_of_le hij]]
      rw [hsplit, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (packDigits_lt (p := 3) j _)]
    rw [hmod_pack, hmod_pack]
    have hword_j : mwWord matthewsLupei3 j (x.val : ℤ) = mwWord matthewsLupei3 j (y.val : ℤ) := by
      refine (mwWord_eq_iff_mod_pow matthewsLupei3 matthewsLupei3_isCoprime j (x.val : ℤ) (y.val : ℤ)).mpr ?_
      change (x.val : ℤ) % (3 : ℤ) ^ j = (y.val : ℤ) % (3 : ℤ) ^ j
      exact_mod_cast hxy
    exact congrArg (packDigits 3 j) (funext fun i => Fin.ext (congrArg Fin.val (congrFun hword_j i)))
  · rw [mw3ConjPerm_val matthewsLupei3 rfl matthewsLupei3_isCoprime,
        mw3ConjPerm_val matthewsLupei3 rfl matthewsLupei3_isCoprime]
    have hmod_pack : ∀ (w : Fin k → Fin 3),
        packDigits 3 k w % 3 ^ (j + 1) =
          packDigits 3 (j + 1) (fun i => w ⟨i.val, lt_of_lt_of_le i.isLt hjk⟩) := fun w => by
      have hsplit : packDigits 3 k w =
          packDigits 3 (j + 1) (fun i => w ⟨i.val, lt_of_lt_of_le i.isLt hjk⟩) +
            3 ^ (j + 1) * ∑ i ∈ Finset.univ.filter (fun i : Fin k => j + 1 ≤ i.val),
              (w i).val * 3 ^ (i.val - (j + 1)) := by
        unfold packDigits
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin k => i.val < j + 1)]
        congr 1
        · refine Finset.sum_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ fun _ _ => rfl
          · intro _ _; exact Finset.mem_univ _
          · intro i₁ _ i₂ _ h; exact Fin.ext (congrArg (Fin.val (n := j + 1)) h)
          · intro i _
            refine ⟨⟨i.val, lt_of_lt_of_le i.isLt hjk⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, rfl⟩
        · rw [Finset.mul_sum]
          have hfilt : Finset.univ.filter (fun i : Fin k => ¬ i.val < j + 1) =
              Finset.univ.filter (fun i : Fin k => j + 1 ≤ i.val) := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
          rw [hfilt]
          refine Finset.sum_congr rfl fun i hi => ?_
          have hij : j + 1 ≤ i.val := (Finset.mem_filter.mp hi).2
          rw [show (w i).val * 3 ^ i.val = 3 ^ (j + 1) * ((w i).val * 3 ^ (i.val - (j + 1))) by
            rw [← mul_left_comm, ← pow_add, Nat.add_sub_of_le hij]]
      rw [hsplit, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (packDigits_lt (p := 3) (j + 1) _)]
    rw [← ZMod.natCast_mod (packDigits 3 k _), ← ZMod.natCast_mod (packDigits 3 k _),
        hmod_pack, hmod_pack]
    have hsame_j : (y.val : ℤ) ≡ (x.val : ℤ) [ZMOD (3 : ℤ) ^ j] := by
      have hdvd : 3 ^ j ∣ 3 ^ (j + 1) := Nat.pow_dvd_pow 3 (Nat.le_succ j)
      have h1 := congrArg (ZMod.castHom hdvd (ZMod (3 ^ j))) hxy
      simp only [map_add, map_natCast, ZMod.natCast_self, add_zero] at h1
      have hmod := (ZMod.natCast_eq_natCast_iff' y.val x.val (3 ^ j)).mp h1
      exact_mod_cast hmod
    have hword_j : mwWord matthewsLupei3 j (y.val : ℤ) = mwWord matthewsLupei3 j (x.val : ℤ) :=
      (mwWord_eq_iff_mod_pow matthewsLupei3 matthewsLupei3_isCoprime j (y.val : ℤ) (x.val : ℤ)).mpr hsame_j
    have hprod_mod3 : mwProd matthewsLupei3 (mwWord matthewsLupei3 j (x.val : ℤ)) % 3 = 1 := by
      have hgen : ∀ (s : Finset (Fin j)),
          (∏ i ∈ s, matthewsLupei3.m (mwWord matthewsLupei3 j (x.val : ℤ) i)) % 3 = 1 := by
        intro s
        induction s using Finset.cons_induction with
        | empty => simp
        | cons a s ha ih =>
          rw [Finset.prod_cons, Int.mul_emod, ih]
          have hm1 : matthewsLupei3.m (mwWord matthewsLupei3 j (x.val : ℤ) a) % 3 = 1 := by
            generalize mwWord matthewsLupei3 j (x.val : ℤ) a = idx
            fin_cases idx <;> decide
          rw [hm1]; decide
      exact hgen Finset.univ
    have hdiff_Z : ∃ q : ℤ, (y.val : ℤ) - (x.val : ℤ) = (3 : ℤ) ^ j + (3 : ℤ) ^ (j + 1) * q := by
      have hsub : (((y.val : ℤ) - (x.val : ℤ) - (3 : ℤ) ^ j : ℤ) : ZMod (3 ^ (j + 1))) = 0 := by
        push_cast at hxy ⊢; rw [hxy]; ring
      rcases (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hsub with ⟨q, hq⟩
      exact ⟨q, by push_cast at hq; linarith⟩
    rcases hdiff_Z with ⟨q, hq⟩
    have hiter_mod : mwIter matthewsLupei3 j (y.val : ℤ) % 3 =
        (mwIter matthewsLupei3 j (x.val : ℤ) + 1) % 3 := by
      have haff1 := mwIter_affine matthewsLupei3 j (y.val : ℤ)
      have haff2 := mwIter_affine matthewsLupei3 j (x.val : ℤ)
      rw [hword_j] at haff1
      have h3j_ne : (3 : ℤ) ^ j ≠ 0 := by positivity
      have hdiff_iter : mwIter matthewsLupei3 j (y.val : ℤ) - mwIter matthewsLupei3 j (x.val : ℤ) =
          mwProd matthewsLupei3 (mwWord matthewsLupei3 j (x.val : ℤ)) * (1 + 3 * q) := by
        apply mul_left_cancel₀ h3j_ne
        have h1 : (3 : ℤ) ^ j * (mwIter matthewsLupei3 j (y.val : ℤ) - mwIter matthewsLupei3 j (x.val : ℤ)) =
            mwProd matthewsLupei3 (mwWord matthewsLupei3 j (x.val : ℤ)) * ((y.val : ℤ) - (x.val : ℤ)) := by
          change (matthewsLupei3.d : ℤ) ^ j * _ = _ at *
          linear_combination haff1 - haff2
        rw [h1, hq, pow_succ]; ring
      have heq_y : mwIter matthewsLupei3 j (y.val : ℤ) =
          mwIter matthewsLupei3 j (x.val : ℤ) +
            mwProd matthewsLupei3 (mwWord matthewsLupei3 j (x.val : ℤ)) * (1 + 3 * q) := by linarith
      rw [heq_y, Int.add_emod, Int.mul_emod, hprod_mod3]
      have h13q : (1 + 3 * q) % 3 = 1 := by omega
      rw [h13q, mul_one]; simp [Int.add_emod]
    have hpack_split : ∀ (hd : matthewsLupei3.d = 3) (z : Fin (3 ^ k)),
        packDigits 3 (j + 1) (fun i => finCongr hd
          (mwWord matthewsLupei3 k (z.val : ℤ) ⟨i.val, lt_of_lt_of_le i.isLt hjk⟩)) =
        packDigits 3 j (fun i => finCongr hd (mwWord matthewsLupei3 j (z.val : ℤ) i)) +
          (mwBranch matthewsLupei3 (mwIter matthewsLupei3 j (z.val : ℤ))).val * 3 ^ j := fun hd z => by
      unfold packDigits; rw [Fin.sum_univ_castSucc]; rfl
    rw [hpack_split rfl y, hpack_split rfl x, hword_j]
    have hbr_y : ((mwBranch matthewsLupei3 (mwIter matthewsLupei3 j (y.val : ℤ))).val : ZMod (3 ^ (j + 1))) *
        (3 : ZMod (3 ^ (j + 1))) ^ j =
        (((mwBranch matthewsLupei3 (mwIter matthewsLupei3 j (x.val : ℤ))).val + 1 : ℕ) : ZMod (3 ^ (j + 1))) *
          (3 : ZMod (3 ^ (j + 1))) ^ j := by
      have hby : (mwBranch matthewsLupei3 (mwIter matthewsLupei3 j (y.val : ℤ))).val =
          ((mwBranch matthewsLupei3 (mwIter matthewsLupei3 j (x.val : ℤ))).val + 1) % 3 := by
        change (mwIter matthewsLupei3 j (y.val : ℤ) % 3).toNat =
          ((mwIter matthewsLupei3 j (x.val : ℤ) % 3).toNat + 1) % 3
        rw [hiter_mod]
        have h0 : 0 ≤ mwIter matthewsLupei3 j (x.val : ℤ) % 3 := Int.emod_nonneg _ (by decide)
        have h3 : mwIter matthewsLupei3 j (x.val : ℤ) % 3 < 3 := Int.emod_lt_of_pos _ (by decide)
        omega
      rw [hby]
      have hbx_lt : (mwBranch matthewsLupei3 (mwIter matthewsLupei3 j (x.val : ℤ))).val < 3 :=
        (mwBranch matthewsLupei3 _).isLt
      set b := (mwBranch matthewsLupei3 (mwIter matthewsLupei3 j (x.val : ℤ))).val
      interval_cases b
      · simp
      · simp
      · have hzero : (3 : ZMod (3 ^ (j + 1))) * (3 : ZMod (3 ^ (j + 1))) ^ j = 0 := by
          rw [← pow_succ']
          change ((3 : ℕ) : ZMod (3 ^ (j + 1))) ^ (j + 1) = 0
          rw [← Nat.cast_pow, ZMod.natCast_self]
        simp [hzero]
    push_cast
    rw [hbr_y]; push_cast; ring

end SylowWreathIsometryGroups

/-!
## §3. Fixed-Point Lifting, Global `2`-adic Fixed Points, and Finite Rigidity
-/

section FixedPointLiftingAndRigidity

/-- Finite-level fixed-point set `Fix(affParityPerm a d k) ⊆ Fin (2^k)`. -/
noncomputable def affParityFixSet (a d : ℕ) (ha : a % 2 = 1) (hd : d % 2 = 1) (k : ℕ) :
    Finset (Fin (2 ^ k)) :=
  Finset.univ.filter fun x => affParityPerm a d ha hd k x = x

theorem mem_affParityFixSet_iff {a d : ℕ} {ha : a % 2 = 1} {hd : d % 2 = 1} {k : ℕ}
    {x : Fin (2 ^ k)} :
    x ∈ affParityFixSet a d ha hd k ↔ affParityCode a d k x.val = x.val := by
  simp only [affParityFixSet, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff,
    affParityPerm_val]

/-- **Theorem 3.1 (`affParityPerm_fix_lift_iff`) — Exact `0`-or-`2` Lifting Criterion**:
for every odd `a, d`, every `k : ℕ`, and every `x : Fin (2 ^ k)`:
- the lower lift `x` is fixed at level `k + 1` iff `x` is fixed at level `k` AND `affIter a d k x` is even;
- the upper lift `x + 2^k` is fixed at level `k + 1` iff `x` is fixed at level `k` AND `affIter a d k x` is even! -/
theorem affParityPerm_fix_lift_iff {a d : ℕ} (ha : a % 2 = 1) (hd : d % 2 = 1)
    (k : ℕ) (x : Fin (2 ^ k)) :
    (⟨x.val, lt_trans x.isLt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self k))⟩ ∈
        affParityFixSet a d ha hd (k + 1) ↔
      x ∈ affParityFixSet a d ha hd k ∧ affIter a d k x.val % 2 = 0) ∧
    (⟨x.val + 2 ^ k, by rw [pow_succ']; have := x.isLt; omega⟩ ∈
        affParityFixSet a d ha hd (k + 1) ↔
      x ∈ affParityFixSet a d ha hd k ∧ affIter a d k x.val % 2 = 0) := by
  have hlt_code : affParityCode a d k x.val < 2 ^ k := affParityCode_lt a d k x.val
  have hx_lt : x.val < 2 ^ k := x.isLt
  have h2k_pos : 0 < 2 ^ k := Nat.pow_pos (by decide)
  constructor
  · rw [mem_affParityFixSet_iff, mem_affParityFixSet_iff, affParityCode_succ]
    dsimp only
    constructor
    · intro h
      have hbit : affIter a d k x.val % 2 = 0 := by
        by_contra hne
        have h1 : affIter a d k x.val % 2 = 1 := by omega
        rw [h1, one_mul] at h
        omega
      rw [hbit, zero_mul, add_zero] at h
      exact ⟨h, hbit⟩
    · rintro ⟨hfix, hbit⟩
      rw [hfix, hbit, zero_mul, add_zero]
  · rw [mem_affParityFixSet_iff, mem_affParityFixSet_iff, affParityCode_add_pow_two_succ ha hd]
    dsimp only
    constructor
    · intro h
      have hbit : affIter a d k x.val % 2 = 0 := by
        by_contra hne
        have h1 : affIter a d k x.val % 2 = 1 := by omega
        rw [h1] at h
        simp only [Nat.sub_self, zero_mul, add_zero] at h
        omega
      rw [hbit] at h
      simp only [Nat.sub_zero, one_mul] at h
      exact ⟨by omega, hbit⟩
    · rintro ⟨hfix, hbit⟩
      rw [hfix, hbit]
      simp only [Nat.sub_zero, one_mul]

/-- Exact fixed-point cardinality recurrence:
`#Fix(affParityPerm a d (k + 1)) = 2 * #{x ∈ Fix(affParityPerm a d k) | affIter a d k x % 2 = 0}`. -/
theorem affParityFixSet_card_succ {a d : ℕ} (ha : a % 2 = 1) (hd : d % 2 = 1) (k : ℕ) :
    (affParityFixSet a d ha hd (k + 1)).card =
      2 * ((affParityFixSet a d ha hd k).filter (fun x => affIter a d k x.val % 2 = 0)).card := by
  let S := (affParityFixSet a d ha hd k).filter (fun x => affIter a d k x.val % 2 = 0)
  let lo := (affParityFixSet a d ha hd (k + 1)).filter (fun z : Fin (2 ^ (k + 1)) => z.val < 2 ^ k)
  let hi := (affParityFixSet a d ha hd (k + 1)).filter (fun z : Fin (2 ^ (k + 1)) => ¬ z.val < 2 ^ k)
  have hpart : (affParityFixSet a d ha hd (k + 1)).card = lo.card + hi.card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter_not _ _ _),
        Finset.filter_union_filter_not_eq]
  have hlo : lo.card = S.card := by
    refine Finset.card_bij (fun z hz => ⟨z.val, (Finset.mem_filter.mp hz).2⟩) ?_ ?_ ?_
    · intro z hz
      rcases Finset.mem_filter.mp hz with ⟨hfix, hlt⟩
      have hlift := (affParityPerm_fix_lift_iff ha hd k ⟨z.val, hlt⟩).1.mp hfix
      exact Finset.mem_filter.mpr hlift
    · intro z₁ _ z₂ _ h
      exact Fin.ext (congrArg (Fin.val (n := 2 ^ k)) h)
    · intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hfix, hev⟩
      refine ⟨⟨x.val, lt_trans x.isLt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self k))⟩,
        Finset.mem_filter.mpr ⟨(affParityPerm_fix_lift_iff ha hd k x).1.mpr ⟨hfix, hev⟩, x.isLt⟩,
        by ext; rfl⟩
  have hhi : hi.card = S.card := by
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
    refine Finset.card_bij (fun z hz => ⟨z.val - 2 ^ k, by
        have := z.isLt; have := (Finset.mem_filter.mp hz).2; omega⟩) ?_ ?_ ?_
    · intro z hz
      rcases Finset.mem_filter.mp hz with ⟨hfix, hnot⟩
      have hsub : z.val - 2 ^ k < 2 ^ k := by have := z.isLt; omega
      have hzeq : (⟨(z.val - 2 ^ k) + 2 ^ k, by have := z.isLt; omega⟩ : Fin (2 ^ (k + 1))) = z :=
        Fin.ext (by dsimp only; omega)
      rw [← hzeq] at hfix
      have hlift := (affParityPerm_fix_lift_iff ha hd k ⟨z.val - 2 ^ k, hsub⟩).2.mp hfix
      exact Finset.mem_filter.mpr hlift
    · intro z₁ hz₁ z₂ hz₂ h
      have h1 := (Finset.mem_filter.mp hz₁).2
      have h2 := (Finset.mem_filter.mp hz₂).2
      have hv : z₁.val - 2 ^ k = z₂.val - 2 ^ k := congrArg (Fin.val (n := 2 ^ k)) h
      exact Fin.ext (by omega)
    · intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hfix, hev⟩
      refine ⟨⟨x.val + 2 ^ k, by have := x.isLt; omega⟩,
        Finset.mem_filter.mpr ⟨(affParityPerm_fix_lift_iff ha hd k x).2.mpr ⟨hfix, hev⟩, by dsimp only; omega⟩,
        Fin.ext (by dsimp only; omega)⟩
  rw [hpart, hlo, hhi, two_mul]

/-- For EVERY odd `a, d` and EVERY `k ≥ 1`, `#Fix(affParityPerm a d k)` is ALWAYS even! -/
theorem two_dvd_affParityFixSet_card {a d : ℕ} (ha : a % 2 = 1) (hd : d % 2 = 1)
    {k : ℕ} (hk : 1 ≤ k) :
    2 ∣ (affParityFixSet a d ha hd k).card := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [affParityFixSet_card_succ ha hd m]
  exact dvd_mul_right 2 _

/-! ### Global `2`-adic Fixed-Point Bridge (`Collatz.TwoAdic.Phi`) -/

/-- The `2`-adic reciprocal `1 / 3 ∈ ℤ_[2]` (via `Collatz.TwoAdic.isUnit_three_padic`). -/
noncomputable def inv3Padic2 : ℤ_[2] :=
  (↑(isUnit_three_padic.unit⁻¹) : ℤ_[2])

theorem three_mul_inv3Padic2 : (3 : ℤ_[2]) * inv3Padic2 = 1 := by
  let u3 : ℤ_[2]ˣ := isUnit_three_padic.unit
  have hu3 : (u3 : ℤ_[2]) = 3 := isUnit_three_padic.unit_spec
  change (3 : ℤ_[2]) * (↑(u3⁻¹) : ℤ_[2]) = 1
  rw [← hu3]
  exact_mod_cast Units.mul_inv u3

theorem padicPhi_two_mul (x : ℤ_[2]) : Phi (2 * x) = 2 * Phi x := by
  have h2 : (2 : ℤ_[2]) ∣ 2 * x := dvd_mul_right 2 x
  have hstep : compStep2 (2 * x) = x := by
    apply mul_left_cancel₀ two_ne_zero_padic
    exact two_mul_compStep2_even h2
  have hbit : collatzBit2 (2 * x) 0 = 0 := by simp [collatzBit2, h2]
  have h := two_mul_Phi_compStep2 (2 * x)
  rw [hstep, hbit, Nat.cast_zero, add_zero] at h
  exact h.symm

theorem padicPhi_two_pow_mul (m : ℕ) (x : ℤ_[2]) :
    Phi ((2 : ℤ_[2]) ^ m * x) = (2 : ℤ_[2]) ^ m * Phi x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_assoc, padicPhi_two_mul, ih, mul_assoc]

theorem padicPhi_zero : Phi 0 = 0 := by
  have h := padicPhi_two_mul 0
  rw [mul_zero] at h
  linear_combination -h

private lemma not_two_dvd_one_padic2 : ¬ (2 : ℤ_[2]) ∣ (1 : ℤ_[2]) := by
  intro h
  have hZ := (PadicInt.pow_p_dvd_int_iff (p := 2) 1 1).mp (by simpa using h)
  norm_num at hZ

theorem padicPhi_neg_one : Phi (-1) = -1 := by
  have hodd : ¬ (2 : ℤ_[2]) ∣ (-1 : ℤ_[2]) := fun h =>
    not_two_dvd_one_padic2 (by simpa using dvd_neg.mp h)
  have hstep : compStep2 (-1 : ℤ_[2]) = -1 := by
    apply mul_left_cancel₀ two_ne_zero_padic
    rw [two_mul_compStep2_odd hodd]
    ring
  have hbit : collatzBit2 (-1 : ℤ_[2]) 0 = 1 := by simp [collatzBit2, hodd]
  have h := two_mul_Phi_compStep2 (-1 : ℤ_[2])
  rw [hstep, hbit, Nat.cast_one] at h
  linear_combination h

theorem padicPhi_inv3Padic2 : Phi inv3Padic2 = inv3Padic2 := by
  have hodd : ¬ (2 : ℤ_[2]) ∣ inv3Padic2 := fun h => by
    have h1 : (2 : ℤ_[2]) ∣ 3 * inv3Padic2 := dvd_mul_of_dvd_right h 3
    rw [three_mul_inv3Padic2] at h1
    exact not_two_dvd_one_padic2 h1
  have hstep : compStep2 inv3Padic2 = 1 := by
    apply mul_left_cancel₀ two_ne_zero_padic
    rw [two_mul_compStep2_odd hodd, three_mul_inv3Padic2]
    ring
  have hbit : collatzBit2 inv3Padic2 0 = 1 := by simp [collatzBit2, hodd]
  have h := two_mul_Phi_compStep2 inv3Padic2
  rw [hstep, hbit, Nat.cast_one] at h
  have h3 : (3 : ℤ_[2]) * Phi inv3Padic2 = 3 * inv3Padic2 := by
    calc (3 : ℤ_[2]) * Phi inv3Padic2
        = 3 * (2 * Phi 1 + 1) := by rw [← h]
      _ = 2 * (3 * Phi 1) + 3 := by ring
      _ = 2 * (-1) + 3 := by rw [three_mul_Phi_one]
      _ = 1 := by ring
      _ = 3 * inv3Padic2 := three_mul_inv3Padic2.symm
  exact isUnit_three_padic.mul_left_cancel h3

/-- **Theorem 3.2 (`padicPhi_fixedPoints_families` & `padicPhi_fixedPoints_infinite`)**:
the global `2`-adic conjugacy `Phi : ℤ_[2] → ℤ_[2]` fixes the three explicit infinite families
`{0} ∪ { -2^m | m : ℕ } ∪ { 2^m / 3 | m : ℕ }`, and therefore `{x : ℤ_[2] | Phi x = x}` is INFINITE! -/
theorem padicPhi_fixedPoints_families :
    Phi 0 = 0 ∧
    (∀ m : ℕ, Phi (-(2 : ℤ_[2]) ^ m) = -(2 : ℤ_[2]) ^ m) ∧
    (∀ m : ℕ, Phi ((2 : ℤ_[2]) ^ m * inv3Padic2) = (2 : ℤ_[2]) ^ m * inv3Padic2) := by
  refine ⟨padicPhi_zero, fun m => ?_, fun m => ?_⟩
  · have h := padicPhi_two_pow_mul m (-1 : ℤ_[2])
    rw [padicPhi_neg_one] at h
    simpa [mul_neg, mul_one] using h
  · rw [padicPhi_two_pow_mul, padicPhi_inv3Padic2]

theorem padicPhi_fixedPoints_infinite : Set.Infinite {x : ℤ_[2] | Phi x = x} := by
  let f : ℕ → ℤ_[2] := fun m => -(2 : ℤ_[2]) ^ m
  have hf_mem : ∀ m : ℕ, f m ∈ {x : ℤ_[2] | Phi x = x} := fun m =>
    padicPhi_fixedPoints_families.2.1 m
  have hf_inj : Function.Injective f := by
    intro m n hmn
    have hpow : (2 : ℤ_[2]) ^ m = (2 : ℤ_[2]) ^ n := neg_injective hmn
    by_contra hne
    have hlt_contra : ∀ a b : ℕ, a < b → (2 : ℤ_[2]) ^ a = (2 : ℤ_[2]) ^ b → False := by
      intro a b hab heq
      have hne0 : (2 : ℤ_[2]) ^ a ≠ 0 := pow_ne_zero a two_ne_zero_padic
      have hsplit : (2 : ℤ_[2]) ^ b = (2 : ℤ_[2]) ^ a * (2 : ℤ_[2]) ^ (b - a) := by
        rw [← pow_add, Nat.add_sub_of_le hab.le]
      rw [hsplit] at heq
      have h1 : (1 : ℤ_[2]) = (2 : ℤ_[2]) ^ (b - a) :=
        mul_left_cancel₀ hne0 (by rw [mul_one]; exact heq)
      have h2dvd : (2 : ℤ_[2]) ∣ (2 : ℤ_[2]) ^ (b - a) := dvd_pow_self 2 (by omega)
      rw [← h1] at h2dvd
      exact not_two_dvd_one_padic2 h2dvd
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hlt_contra m n hlt hpow
    · exact hlt_contra n m hgt hpow.symm
  exact Set.infinite_of_injective_forall_mem hf_inj hf_mem

/-! ### Exact Finite Fixed-Point Rigidity Contrast: `#Fix(3x+3) = #Fix(3x+7) = 2` vs `#Fix(3x+5) = 8` -/

private lemma affIter_two_pow_mul (a d : ℕ) :
    ∀ (r c : ℕ), affIter a d r (2 ^ r * c) = c
  | 0, c => by simp [affIter]
  | r + 1, c => by
    rw [affIter_succ]
    have hstep : affCompStep a d (2 ^ (r + 1) * c) = 2 ^ r * c := by
      unfold affCompStep
      simp only [pow_succ', mul_assoc, Nat.mul_mod_right, ↓reduceIte]
      exact Nat.mul_div_right _ (by decide)
    rw [hstep]
    exact affIter_two_pow_mul a d r c

/-- **Theorem 3.3 (`affParityFixSet_card_two_of_odd_half_sum`) — Universal `#Fix = 2` Rigidity**:
for EVERY odd `a, d` with `((a + d) / 2) % 2 = 1` (including ALL `3x + (4t + 3)` maps:
`3x + 3`, `3x + 7`, `3x + 11`, ...) and EVERY `k ≥ 1`,
`Fix(affParityPerm a d k) = {0, 2^(k-1)}` and `#Fix(affParityPerm a d k) = 2`! -/
theorem affParityFixSet_eq_pair_of_odd_half_sum {a d : ℕ} (ha : a % 2 = 1) (hd : d % 2 = 1)
    (hodd : ((a + d) / 2) % 2 = 1) {k : ℕ} (hk : 1 ≤ k) :
    affParityFixSet a d ha hd k =
      {⟨0, Nat.pow_pos (by decide)⟩,
       ⟨2 ^ (k - 1), Nat.pow_lt_pow_right (by decide) (by omega)⟩} := by
  induction k, hk using Nat.le_induction with
  | base =>
    ext x
    rw [mem_affParityFixSet_iff, Finset.mem_insert, Finset.mem_singleton]
    have hx := x.isLt
    unfold affParityCode
    simp only [Finset.sum_range_one, affIter_zero, pow_zero, mul_one, Nat.sub_self, Fin.ext_iff]
    omega
  | succ k hk ih =>
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
    have h2k_pos : 0 < 2 ^ k := Nat.pow_pos (by decide)
    have hiter0 : affIter a d k 0 = 0 := by
      simpa using affIter_two_pow_mul a d k 0
    have hiter_half : affIter a d k (2 ^ (k - 1)) = (a + d) / 2 := by
      have hk_eq : k = (k - 1) + 1 := by omega
      have hrew : affIter a d k (2 ^ (k - 1)) = affIter a d ((k - 1) + 1) (2 ^ (k - 1)) := by
        rw [← hk_eq]
      rw [hrew]
      unfold affIter
      rw [Function.iterate_succ_apply']
      have h1 : (affCompStep a d)^[k - 1] (2 ^ (k - 1)) = 1 := by
        simpa [affIter] using affIter_two_pow_mul a d (k - 1) 1
      rw [h1]
      unfold affCompStep
      simp only [show ¬ (1 : ℕ) % 2 = 0 by decide, ↓reduceIte, mul_one]
    have hsub_fin : (⟨2 ^ (k + 1 - 1), Nat.pow_lt_pow_right (by decide) (by omega)⟩ : Fin (2 ^ (k + 1))) =
        ⟨2 ^ k, Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self k)⟩ := Fin.ext (by simp)
    ext z
    rw [Finset.mem_insert, Finset.mem_singleton, hsub_fin]
    by_cases hz : z.val < 2 ^ k
    · have hlift := (affParityPerm_fix_lift_iff ha hd k ⟨z.val, hz⟩).1
      rw [hlift, ih, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨h0 | hh, hev⟩
        · left; exact Fin.ext (congrArg (Fin.val (n := 2 ^ k)) h0)
        · have hv : z.val = 2 ^ (k - 1) := congrArg (Fin.val (n := 2 ^ k)) hh
          rw [hv, hiter_half] at hev; omega
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, by simp [hiter0]⟩
        · exfalso; dsimp only at hz; omega
    · have hsub : z.val - 2 ^ k < 2 ^ k := by have := z.isLt; omega
      have hzeq : (⟨(z.val - 2 ^ k) + 2 ^ k, by have := z.isLt; omega⟩ : Fin (2 ^ (k + 1))) = z :=
        Fin.ext (by dsimp only; omega)
      have hlift := (affParityPerm_fix_lift_iff ha hd k ⟨z.val - 2 ^ k, hsub⟩).2
      rw [hzeq] at hlift
      rw [hlift, ih, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨h0 | hh, hev⟩
        · have hv : z.val - 2 ^ k = 0 := congrArg (Fin.val (n := 2 ^ k)) h0
          right; exact Fin.ext (by dsimp only; omega)
        · have hv : z.val - 2 ^ k = 2 ^ (k - 1) := congrArg (Fin.val (n := 2 ^ k)) hh
          dsimp only at hev; rw [hv, hiter_half] at hev; omega
      · rintro (rfl | rfl)
        · exfalso; dsimp only at hz; omega
        · exact ⟨Or.inl (Fin.ext (by dsimp only; omega)), by simp [hiter0]⟩

theorem affParityFixSet_card_two_of_odd_half_sum {a d : ℕ} (ha : a % 2 = 1) (hd : d % 2 = 1)
    (hodd : ((a + d) / 2) % 2 = 1) {k : ℕ} (hk : 1 ≤ k) :
    (affParityFixSet a d ha hd k).card = 2 := by
  rw [affParityFixSet_eq_pair_of_odd_half_sum ha hd hodd hk, Finset.card_pair]
  intro h
  have hv : (0 : ℕ) = 2 ^ (k - 1) := congrArg Fin.val h
  exact (Nat.pow_pos (a := 2) (n := k - 1) (by decide)).ne hv

/-- Exact `#Fix(3x + 3, k) = 2` and `#Fix(3x + 7, k) = 2` for ALL `k ≥ 1`! -/
theorem affParityFixSet_three_three_and_seven_card {k : ℕ} (hk : 1 ≤ k) :
    (affParityFixSet 3 3 (by decide) (by decide) k).card = 2 ∧
    (affParityFixSet 3 7 (by decide) (by decide) k).card = 2 :=
  ⟨affParityFixSet_card_two_of_odd_half_sum (by decide) (by decide) (by decide) hk,
   affParityFixSet_card_two_of_odd_half_sum (by decide) (by decide) (by decide) hk⟩

/-- The `8` universal fixed-point seeds for `3x + 5`:
at every level `k ≥ 4`, `Fix(3x + 5, k) = { 2^(k-4) * c | c ∈ {0, 2, 4, 5, 8, 10, 12, 13} }`! -/
def threeFiveFixSeeds : Finset ℕ := {0, 2, 4, 5, 8, 10, 12, 13}

private lemma threeFiveFixSeeds_mem_iff_four (x : Fin 16) :
    affParityCode 3 5 4 x.val = x.val ↔ x.val ∈ threeFiveFixSeeds := by
  fin_cases x <;> decide

private lemma threeFiveFixSeeds_even_iter4 (c : ℕ) (hc : c ∈ threeFiveFixSeeds) :
    affIter 3 5 4 c % 2 = 0 ↔ c ∈ ({0, 4, 8, 10} : Finset ℕ) := by
  simp only [threeFiveFixSeeds, Finset.mem_insert, Finset.mem_singleton] at hc ⊢
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- **Theorem 3.4 (`affParityFixSet_three_five_eq` & `affParityFixSet_three_five_card`)**:
for EVERY `k ≥ 4`:
`x ∈ Fix(affParityPerm 3 5 k) ↔ ∃ c ∈ {0, 2, 4, 5, 8, 10, 12, 13}, x.val = 2^(k-4) * c`,
and hence `#Fix(affParityPerm 3 5 k) = 8` for ALL `k ≥ 4`! -/
theorem affParityFixSet_three_five_mem_iff :
    ∀ {k : ℕ}, 4 ≤ k → ∀ x : Fin (2 ^ k),
      x ∈ affParityFixSet 3 5 (by decide) (by decide) k ↔
        ∃ c ∈ threeFiveFixSeeds, x.val = 2 ^ (k - 4) * c := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    intro x
    rw [mem_affParityFixSet_iff]
    simp only [Nat.sub_self, pow_zero, one_mul, exists_eq_right']
    exact threeFiveFixSeeds_mem_iff_four x
  | succ k hk ih =>
    intro z
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
    have hpow4 : 2 ^ (k + 1 - 4) = 2 * 2 ^ (k - 4) := by
      have : k + 1 - 4 = (k - 4) + 1 := by omega
      rw [this, pow_succ']
    have hpow16 : 2 ^ k = 2 ^ (k - 4) * 16 := by
      rw [show (16 : ℕ) = 2 ^ 4 by decide, ← pow_add, Nat.sub_add_cancel hk]
    have hiter_c : ∀ c : ℕ, affIter 3 5 k (2 ^ (k - 4) * c) = affIter 3 5 4 c := fun c => by
      have hk_eq : k = 4 + (k - 4) := by omega
      have hrew : affIter 3 5 k (2 ^ (k - 4) * c) = affIter 3 5 (4 + (k - 4)) (2 ^ (k - 4) * c) := by
        rw [← hk_eq]
      rw [hrew]
      unfold affIter
      rw [Function.iterate_add_apply]
      have h1 : (affCompStep 3 5)^[k - 4] (2 ^ (k - 4) * c) = c := affIter_two_pow_mul 3 5 (k - 4) c
      rw [h1]
    have h2pos : 0 < 2 ^ (k - 4) := Nat.pow_pos (by decide)
    by_cases hz : z.val < 2 ^ k
    · have hlift := (affParityPerm_fix_lift_iff (a := 3) (d := 5) (by decide) (by decide) k ⟨z.val, hz⟩).1
      rw [hlift, ih ⟨z.val, hz⟩]
      dsimp only
      constructor
      · rintro ⟨⟨c, hc, hzc⟩, hev⟩
        rw [hzc, hiter_c, threeFiveFixSeeds_even_iter4 c hc] at hev
        simp only [Finset.mem_insert, Finset.mem_singleton] at hev
        rcases hev with rfl | rfl | rfl | rfl
        · exact ⟨0, by decide, by rw [hzc, hpow4]; ring⟩
        · exact ⟨2, by decide, by rw [hzc, hpow4]; ring⟩
        · exact ⟨4, by decide, by rw [hzc, hpow4]; ring⟩
        · exact ⟨5, by decide, by rw [hzc, hpow4]; ring⟩
      · rintro ⟨c', hc', hzc'⟩
        have hc'_lt : c' < 8 := by
          rw [hzc', hpow4, hpow16] at hz
          nlinarith
        simp only [threeFiveFixSeeds, Finset.mem_insert, Finset.mem_singleton] at hc'
        rcases hc' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨⟨0, by decide, by rw [hzc', hpow4]; ring⟩,
            by rw [hzc', hpow4, show 2 * 2 ^ (k - 4) * 0 = 2 ^ (k - 4) * 0 by ring, hiter_c]; decide⟩
        · exact ⟨⟨4, by decide, by rw [hzc', hpow4]; ring⟩,
            by rw [hzc', hpow4, show 2 * 2 ^ (k - 4) * 2 = 2 ^ (k - 4) * 4 by ring, hiter_c]; decide⟩
        · exact ⟨⟨8, by decide, by rw [hzc', hpow4]; ring⟩,
            by rw [hzc', hpow4, show 2 * 2 ^ (k - 4) * 4 = 2 ^ (k - 4) * 8 by ring, hiter_c]; decide⟩
        · exact ⟨⟨10, by decide, by rw [hzc', hpow4]; ring⟩,
            by rw [hzc', hpow4, show 2 * 2 ^ (k - 4) * 5 = 2 ^ (k - 4) * 10 by ring, hiter_c]; decide⟩
        · omega
        · omega
        · omega
        · omega
    · have hsub : z.val - 2 ^ k < 2 ^ k := by have := z.isLt; omega
      have hzeq : (⟨(z.val - 2 ^ k) + 2 ^ k, by have := z.isLt; omega⟩ : Fin (2 ^ (k + 1))) = z :=
        Fin.ext (by dsimp only; omega)
      have hlift := (affParityPerm_fix_lift_iff (a := 3) (d := 5) (by decide) (by decide) k ⟨z.val - 2 ^ k, hsub⟩).2
      rw [hzeq] at hlift
      rw [hlift, ih ⟨z.val - 2 ^ k, hsub⟩]
      dsimp only
      constructor
      · rintro ⟨⟨c, hc, hzc⟩, hev⟩
        rw [hzc, hiter_c, threeFiveFixSeeds_even_iter4 c hc] at hev
        have hz_val : z.val = 2 ^ (k - 4) * c + 2 ^ k := by omega
        simp only [Finset.mem_insert, Finset.mem_singleton] at hev
        rcases hev with rfl | rfl | rfl | rfl
        · exact ⟨8, by decide, by rw [hz_val, hpow4, hpow16]; ring⟩
        · exact ⟨10, by decide, by rw [hz_val, hpow4, hpow16]; ring⟩
        · exact ⟨12, by decide, by rw [hz_val, hpow4, hpow16]; ring⟩
        · exact ⟨13, by decide, by rw [hz_val, hpow4, hpow16]; ring⟩
      · rintro ⟨c', hc', hzc'⟩
        have hc'_ge : 8 ≤ c' := by
          rw [hzc', hpow4, hpow16] at hz
          nlinarith
        simp only [threeFiveFixSeeds, Finset.mem_insert, Finset.mem_singleton] at hc'
        rcases hc' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · omega
        · omega
        · omega
        · omega
        · have hsub_eq : z.val - 2 ^ k = 2 ^ (k - 4) * 0 := by rw [hzc', hpow4, hpow16]; omega
          exact ⟨⟨0, by decide, hsub_eq⟩, by rw [hsub_eq, hiter_c]; decide⟩
        · have hsub_eq : z.val - 2 ^ k = 2 ^ (k - 4) * 4 := by rw [hzc', hpow4, hpow16]; omega
          exact ⟨⟨4, by decide, hsub_eq⟩, by rw [hsub_eq, hiter_c]; decide⟩
        · have hsub_eq : z.val - 2 ^ k = 2 ^ (k - 4) * 8 := by rw [hzc', hpow4, hpow16]; omega
          exact ⟨⟨8, by decide, hsub_eq⟩, by rw [hsub_eq, hiter_c]; decide⟩
        · have hsub_eq : z.val - 2 ^ k = 2 ^ (k - 4) * 10 := by rw [hzc', hpow4, hpow16]; omega
          exact ⟨⟨10, by decide, hsub_eq⟩, by rw [hsub_eq, hiter_c]; decide⟩

theorem affParityFixSet_three_five_card {k : ℕ} (hk : 4 ≤ k) :
    (affParityFixSet 3 5 (by decide) (by decide) k).card = 8 := by
  have hcard_seeds : threeFiveFixSeeds.card = 8 := by decide
  rw [← hcard_seeds]
  have hpow16 : 2 ^ k = 2 ^ (k - 4) * 16 := by
    rw [show (16 : ℕ) = 2 ^ 4 by decide, ← pow_add, Nat.sub_add_cancel hk]
  have h2pos : 0 < 2 ^ (k - 4) := Nat.pow_pos (by decide)
  refine Finset.card_bij (fun x _ => x.val / 2 ^ (k - 4)) ?_ ?_ ?_
  · intro x hx
    rcases (affParityFixSet_three_five_mem_iff hk x).mp hx with ⟨c, hc, hxc⟩
    rwa [hxc, Nat.mul_div_cancel_left c h2pos]
  · intro x₁ hx₁ x₂ hx₂ heq
    rcases (affParityFixSet_three_five_mem_iff hk x₁).mp hx₁ with ⟨c₁, _, hx₁c⟩
    rcases (affParityFixSet_three_five_mem_iff hk x₂).mp hx₂ with ⟨c₂, _, hx₂c⟩
    rw [hx₁c, hx₂c, Nat.mul_div_cancel_left c₁ h2pos, Nat.mul_div_cancel_left c₂ h2pos] at heq
    exact Fin.ext (by rw [hx₁c, hx₂c, heq])
  · intro c hc
    have hc16 : c < 16 := by
      simp only [threeFiveFixSeeds, Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    refine ⟨⟨2 ^ (k - 4) * c, by rw [hpow16]; exact Nat.mul_lt_mul_of_pos_left hc16 h2pos⟩,
      (affParityFixSet_three_five_mem_iff hk _).mpr ⟨c, hc, rfl⟩,
      Nat.mul_div_cancel_left c h2pos⟩

end FixedPointLiftingAndRigidity

/-!
## §4. Twin Coalescence, Bit-Reversed Dyadic Monna Shadow, Exact Jumps, and TV Divergence
-/

section TwinCoalescenceAndMonnaShadow

/-! ### Exact `3`-Step Twin Coalescence (`8m + 4` and `8m + 5`) -/

private lemma affIter_three_one_eq_compIter (j x : ℕ) :
    affIter 3 1 j x = compIter j x := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih =>
    rw [affIter_succ, compIter_succ, affCompStep_three_one, ih]

/-- **Theorem 4.1 (`collatz_twin_coalescence_three`)**:
for EVERY `m : ℕ`, the adjacent pair `8 * m + 4` and `8 * m + 5` coalesce after exactly `3`
compressed Collatz steps at `3 * m + 2` (`8m+4 → 4m+2 → 2m+1 → 3m+2` and
`8m+5 → 12m+8 → 6m+4 → 3m+2`)! -/
theorem collatz_twin_coalescence_three (m : ℕ) :
    compIter 3 (8 * m + 4) = compIter 3 (8 * m + 5) ∧
    compIter 3 (8 * m + 4) = 3 * m + 2 := by
  have hs1 : compStep (8 * m + 4) = 4 * m + 2 := by
    unfold compStep
    simp only [show (8 * m + 4) % 2 = 0 by omega, ↓reduceIte]
    omega
  have hs2 : compStep (4 * m + 2) = 2 * m + 1 := by
    unfold compStep
    simp only [show (4 * m + 2) % 2 = 0 by omega, ↓reduceIte]
    omega
  have hs3 : compStep (2 * m + 1) = 3 * m + 2 := by
    unfold compStep
    simp only [show ¬ (2 * m + 1) % 2 = 0 by omega, ↓reduceIte]
    omega
  have ht1 : compStep (8 * m + 5) = 12 * m + 8 := by
    unfold compStep
    simp only [show ¬ (8 * m + 5) % 2 = 0 by omega, ↓reduceIte]
    omega
  have ht2 : compStep (12 * m + 8) = 6 * m + 4 := by
    unfold compStep
    simp only [show (12 * m + 8) % 2 = 0 by omega, ↓reduceIte]
    omega
  have ht3 : compStep (6 * m + 4) = 3 * m + 2 := by
    unfold compStep
    simp only [show (6 * m + 4) % 2 = 0 by omega, ↓reduceIte]
    omega
  have hL : compIter 3 (8 * m + 4) = 3 * m + 2 := by
    rw [compIter_succ, hs1, compIter_succ, hs2, compIter_succ, hs3, compIter_zero]
  have hR : compIter 3 (8 * m + 5) = 3 * m + 2 := by
    rw [compIter_succ, ht1, compIter_succ, ht2, compIter_succ, ht3, compIter_zero]
  exact ⟨hL.trans hR.symm, hL⟩

/-- **Theorem 4.2 (`collatzParityPerm_twin_diff_three`)**:
for EVERY `n ≥ 3` and EVERY `m : ℕ` with `8 * m + 5 < 2 ^ n`,
`affParityCode 3 1 n (8 * m + 4) = affParityCode 3 1 n (8 * m + 5) + 3`,
and hence `|(collatzParityPerm n (8m+5) : ℤ) - (collatzParityPerm n (8m+4) : ℤ)| = 3`! -/
theorem collatzParityPerm_twin_diff_three {n m : ℕ} (hn : 3 ≤ n) (hlt : 8 * m + 5 < 2 ^ n) :
    affParityCode 3 1 n (8 * m + 4) = affParityCode 3 1 n (8 * m + 5) + 3 ∧
    |((collatzParityPerm n ⟨8 * m + 5, hlt⟩).val : ℤ) -
      ((collatzParityPerm n ⟨8 * m + 4, by omega⟩).val : ℤ)| = 3 := by
  have hcoal := collatz_twin_coalescence_three m
  have hsplit_code : ∀ x : ℕ, affParityCode 3 1 n x =
      affParityCode 3 1 3 x +
        ∑ r ∈ Finset.range (n - 3), (affIter 3 1 r (compIter 3 x) % 2) * 2 ^ (3 + r) := fun x => by
    unfold affParityCode
    have hn_eq : n = 3 + (n - 3) := by omega
    conv_lhs => rw [hn_eq]
    rw [Finset.sum_range_add]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    have hiter : affIter 3 1 (3 + r) x = affIter 3 1 r (compIter 3 x) := by
      rw [show 3 + r = r + 3 by omega]
      unfold affIter
      rw [Function.iterate_add_apply]
      exact congrArg ((affCompStep 3 1)^[r]) (affIter_three_one_eq_compIter 3 x)
    rw [hiter]
  have hpre4 : affParityCode 3 1 3 (8 * m + 4) = 4 := by
    unfold affParityCode
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    have h0 : affIter 3 1 0 (8 * m + 4) = 8 * m + 4 := rfl
    have h1 : affIter 3 1 1 (8 * m + 4) = 4 * m + 2 := by
      rw [affIter_succ, affIter_zero]; unfold affCompStep
      simp only [show (8 * m + 4) % 2 = 0 by omega, ↓reduceIte]; omega
    have h2 : affIter 3 1 2 (8 * m + 4) = 2 * m + 1 := by
      rw [affIter_succ, affIter_succ, affIter_zero]; unfold affCompStep
      simp only [show (8 * m + 4) % 2 = 0 by omega, ↓reduceIte]
      rw [show (8 * m + 4) / 2 = 4 * m + 2 by omega]
      simp only [show (4 * m + 2) % 2 = 0 by omega, ↓reduceIte]; omega
    rw [h0, h1, h2]
    omega
  have hpre5 : affParityCode 3 1 3 (8 * m + 5) = 1 := by
    unfold affParityCode
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    have h0 : affIter 3 1 0 (8 * m + 5) = 8 * m + 5 := rfl
    have h1 : affIter 3 1 1 (8 * m + 5) = 12 * m + 8 := by
      rw [affIter_succ, affIter_zero]; unfold affCompStep
      simp only [show ¬ (8 * m + 5) % 2 = 0 by omega, ↓reduceIte]; omega
    have h2 : affIter 3 1 2 (8 * m + 5) = 6 * m + 4 := by
      rw [affIter_succ, affIter_succ, affIter_zero]; unfold affCompStep
      simp only [show ¬ (8 * m + 5) % 2 = 0 by omega, ↓reduceIte]
      rw [show (3 * (8 * m + 5) + 1) / 2 = 12 * m + 8 by omega]
      simp only [show (12 * m + 8) % 2 = 0 by omega, ↓reduceIte]; omega
    rw [h0, h1, h2]
    omega
  have hcode : affParityCode 3 1 n (8 * m + 4) = affParityCode 3 1 n (8 * m + 5) + 3 := by
    rw [hsplit_code (8 * m + 4), hsplit_code (8 * m + 5), hpre4, hpre5, hcoal.1]
    omega
  refine ⟨hcode, ?_⟩
  rw [collatzParityPerm, affParityPerm_val, affParityPerm_val]
  dsimp only
  rw [hcode]
  push_cast
  have hsub : (affParityCode 3 1 n (8 * m + 5) : ℤ) - ((affParityCode 3 1 n (8 * m + 5) : ℤ) + 3) = -3 := by ring
  rw [hsub]
  norm_num

/-! ### Bit-Reversed Dyadic Monna Shadow `monnaPhi n` & Dyadic Measure Preservation -/

/-- `n`-bit binary reversal `revBits n x = ∑_{j < n} bit_j(x) * 2^(n - 1 - j)`. -/
def revBits (n x : ℕ) : ℕ :=
  ∑ j ∈ Finset.range n, ((x / 2 ^ j) % 2) * 2 ^ (n - 1 - j)

theorem revBits_zero (x : ℕ) : revBits 0 x = 0 := by simp [revBits]

theorem revBits_succ_top (n x : ℕ) :
    revBits (n + 1) x = 2 * revBits n x + (x / 2 ^ n) % 2 := by
  unfold revBits
  rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjn : j < n := Finset.mem_range.mp hj
  have hexp : n - j = (n - 1 - j) + 1 := by omega
  rw [hexp, pow_succ']
  ring

theorem revBits_succ_bot (n x : ℕ) :
    revBits (n + 1) x = (x % 2) * 2 ^ n + revBits n (x / 2) := by
  unfold revBits
  rw [Finset.sum_range_succ', pow_zero, Nat.div_one, Nat.add_sub_cancel, Nat.sub_zero, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have hdiv : x / 2 ^ (j + 1) = (x / 2) / 2 ^ j := by
    rw [pow_succ', Nat.div_div_eq_div_mul]
  have hexp : n - (j + 1) = n - 1 - j := by omega
  rw [hdiv, hexp]

theorem revBits_lt (n x : ℕ) : revBits n x < 2 ^ n := by
  induction n with
  | zero => simp [revBits]
  | succ n ih =>
    rw [revBits_succ_top, pow_succ']
    have hbit : (x / 2 ^ n) % 2 < 2 := Nat.mod_lt _ (by decide)
    omega

theorem revBits_mod_pow (n x : ℕ) : revBits n (x % 2 ^ n) = revBits n x := by
  unfold revBits
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjn : j < n := Finset.mem_range.mp hj
  have hsplit : x = x % 2 ^ n + 2 ^ n * (x / 2 ^ n) := (Nat.mod_add_div x (2 ^ n)).symm
  have hpow : 2 ^ n = 2 ^ j * (2 * 2 ^ (n - 1 - j)) := by
    rw [← pow_succ', ← pow_add, show j + (n - 1 - j + 1) = n by omega]
  have hdiv : (x % 2 ^ n + 2 ^ n * (x / 2 ^ n)) / 2 ^ j =
      (x % 2 ^ n) / 2 ^ j + 2 * (2 ^ (n - 1 - j) * (x / 2 ^ n)) := by
    have hterm : 2 ^ n * (x / 2 ^ n) = 2 ^ j * (2 * (2 ^ (n - 1 - j) * (x / 2 ^ n))) := by
      rw [hpow]; ring
    rw [hterm, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide))]
  conv_rhs => rw [hsplit, hdiv, Nat.add_mul_mod_self_left]

theorem revBits_involutive : ∀ (n x : ℕ), x < 2 ^ n → revBits n (revBits n x) = x
  | 0, x, hx => by simp [revBits]; omega
  | n + 1, x, hx => by
    rw [revBits_succ_bot, revBits_succ_top]
    have hbit_lt : (x / 2 ^ n) % 2 < 2 := Nat.mod_lt _ (by decide)
    have hmod : (2 * revBits n x + (x / 2 ^ n) % 2) % 2 = (x / 2 ^ n) % 2 := by
      rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hbit_lt]
    have hdiv : (2 * revBits n x + (x / 2 ^ n) % 2) / 2 = revBits n x := by
      rw [Nat.mul_add_div (by decide), Nat.div_eq_of_lt hbit_lt, add_zero]
    rw [hmod, hdiv, ← revBits_mod_pow n x,
        revBits_involutive n (x % 2 ^ n) (Nat.mod_lt _ (Nat.pow_pos (by decide)))]
    have hq_lt : x / 2 ^ n < 2 := Nat.div_lt_of_lt_mul (by rwa [← pow_succ])
    rw [Nat.mod_eq_of_lt hq_lt]
    have hdm := Nat.div_add_mod x (2 ^ n)
    rw [mul_comm] at hdm
    exact hdm

theorem revBits_sum_bits (b : ℕ → ℕ) (hb : ∀ j, b j ≤ 1) :
    ∀ n : ℕ, revBits n (∑ j ∈ Finset.range n, b j * 2 ^ j) =
      ∑ j ∈ Finset.range n, b j * 2 ^ (n - 1 - j)
  | 0 => by simp [revBits]
  | n + 1 => by
    have hS_lt_all : ∀ m : ℕ, ∑ j ∈ Finset.range m, b j * 2 ^ j < 2 ^ m := fun m => by
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [Finset.sum_range_succ, pow_succ']
        have hbm : b m * 2 ^ m ≤ 1 * 2 ^ m := Nat.mul_le_mul_right _ (hb m)
        omega
    set S := ∑ j ∈ Finset.range n, b j * 2 ^ j
    have hS_lt : S < 2 ^ n := hS_lt_all n
    rw [Finset.sum_range_succ, revBits_succ_top]
    have hmod : (S + b n * 2 ^ n) % 2 ^ n = S := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hS_lt]
    have hdiv : (S + b n * 2 ^ n) / 2 ^ n = b n := by
      rw [Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)), Nat.div_eq_of_lt hS_lt, zero_add]
    rw [← revBits_mod_pow n (S + b n * 2 ^ n), hmod, hdiv,
        Nat.mod_eq_of_lt (by have := hb n; omega : b n < 2),
        revBits_sum_bits b hb n, Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self,
        pow_zero, mul_one, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjn : j < n := Finset.mem_range.mp hj
    have hexp : n - j = (n - 1 - j) + 1 := by omega
    rw [hexp, pow_succ']
    ring

/-- Bit-reversal involution `revBitsEquiv n : Equiv.Perm (Fin (2^n))`. -/
def revBitsEquiv (n : ℕ) : Equiv.Perm (Fin (2 ^ n)) where
  toFun x := ⟨revBits n x.val, revBits_lt n x.val⟩
  invFun y := ⟨revBits n y.val, revBits_lt n y.val⟩
  left_inv x := Fin.ext (revBits_involutive n x.val x.isLt)
  right_inv y := Fin.ext (revBits_involutive n y.val y.isLt)

/-- Level-`n` dyadic Monna shadow permutation `monnaPhi n = revBitsEquiv n * collatzParityPerm n * revBitsEquiv n`
on `Fin (2^n)` (mapping dyadic grid point `j / 2^n` to `(monnaPhi n j) / 2^n`). -/
noncomputable def monnaPhi (n : ℕ) : Equiv.Perm (Fin (2 ^ n)) :=
  revBitsEquiv n * collatzParityPerm n * revBitsEquiv n

/-- Unbundled natural value `monnaVal n j = revBits n (affParityCode 3 1 n (revBits n j))`. -/
def monnaVal (n j : ℕ) : ℕ :=
  revBits n (affParityCode 3 1 n (revBits n j))

theorem monnaPhi_val (n : ℕ) (j : Fin (2 ^ n)) :
    (monnaPhi n j).val = monnaVal n j.val := by
  rfl

theorem monnaVal_eq_sum (n j : ℕ) :
    monnaVal n j = ∑ i ∈ Finset.range n, (affIter 3 1 i (revBits n j) % 2) * 2 ^ (n - 1 - i) := by
  unfold monnaVal affParityCode
  exact revBits_sum_bits (fun i => affIter 3 1 i (revBits n j) % 2) (fun i => by omega) n

/-- **Dyadic Measure Preservation of the Monna Shadow**:
`monnaPhi n` is a bijection on the `2^n` level-`n` dyadic intervals, preserving exact cardinality
(uniform dyadic probability measure) of EVERY subset `S ⊆ Fin (2^n)`! -/
theorem monnaPhi_dyadic_measure_preserving (n : ℕ) :
    Function.Bijective (monnaPhi n) ∧
    ∀ S : Finset (Fin (2 ^ n)), (Finset.univ.filter (fun x => monnaPhi n x ∈ S)).card = S.card := by
  refine ⟨(monnaPhi n).bijective, fun S => ?_⟩
  refine Finset.card_bij (fun x _ => monnaPhi n x) ?_ ?_ ?_
  · intro x hx; exact (Finset.mem_filter.mp hx).2
  · intro x₁ _ x₂ _ h; exact (monnaPhi n).injective h
  · intro y hy
    refine ⟨(monnaPhi n).symm y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hy⟩,
      Equiv.apply_symm_apply _ y⟩

/-! ### Exact Dyadic Jump Limits at `1/2` (`+1/6`) and `1/4` (`+1/12`) -/

/-- Rescaled dyadic Monna shadow value `monnaPhi n j / 2^n ∈ [0, 1)`. -/
noncomputable def monnaReal (n j : ℕ) : ℝ :=
  (monnaVal n j : ℝ) / (2 : ℝ) ^ n

private lemma affIter_three_one_one (j : ℕ) :
    affIter 3 1 j 1 = if j % 2 = 0 then 1 else 2 := by
  induction j with
  | zero => simp [affIter]
  | succ j ih =>
    rw [affIter_succ_right, ih]
    by_cases hj : j % 2 = 0
    · have hj1 : ¬ (j + 1) % 2 = 0 := by omega
      simp only [hj, hj1, ↓reduceIte]; unfold affCompStep; decide
    · have hj1 : (j + 1) % 2 = 0 := by omega
      simp only [hj, hj1, ↓reduceIte]; unfold affCompStep; decide
where
  affIter_succ_right (a d j x : ℕ) : affIter a d (j + 1) x = affCompStep a d (affIter a d j x) :=
    Function.iterate_succ_apply' (affCompStep a d) j x

private lemma affIter_three_one_all_ones :
    ∀ (r j t : ℕ), j ≤ r →
      affIter 3 1 j (2 ^ r * (t + 1) - 1) + 1 = 3 ^ j * 2 ^ (r - j) * (t + 1)
  | r, 0, t, _ => by
    have hpos : 1 ≤ 2 ^ r * (t + 1) := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.succ_pos t)
    simp only [affIter_zero, pow_zero, one_mul, Nat.sub_zero]
    omega
  | r, j + 1, t, hjr => by
    have ih := affIter_three_one_all_ones r j t (by omega)
    have hstep_eq : affIter 3 1 (j + 1) (2 ^ r * (t + 1) - 1) =
        affCompStep 3 1 (affIter 3 1 j (2 ^ r * (t + 1) - 1)) :=
      Function.iterate_succ_apply' (affCompStep 3 1) j _
    rw [hstep_eq]
    set m := affIter 3 1 j (2 ^ r * (t + 1) - 1)
    have hrj : r - j = (r - (j + 1)) + 1 := by omega
    have h2m : m + 1 = 2 * (3 ^ j * 2 ^ (r - (j + 1)) * (t + 1)) := by
      rw [ih, hrj, pow_succ']; ring
    have hm_odd : ¬ m % 2 = 0 := by omega
    unfold affCompStep
    simp only [hm_odd, ↓reduceIte]
    have hpos : 1 ≤ 3 ^ (j + 1) * 2 ^ (r - (j + 1)) * (t + 1) :=
      Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))) (Nat.succ_pos t)
    have h3m : 3 * m + 1 = 2 * (3 ^ (j + 1) * 2 ^ (r - (j + 1)) * (t + 1) - 1) := by
      zify [hpos] at h2m ⊢
      rw [pow_succ]
      linarith
    rw [h3m, Nat.mul_div_right _ (by decide)]
    omega

private lemma revBits_pow_sub_one {n : ℕ} (hn : 1 ≤ n) :
    revBits n (2 ^ (n - 1)) = 1 ∧ revBits n (2 ^ (n - 1) - 1) = 2 ^ n - 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  constructor
  · have hsum : 2 ^ m = ∑ j ∈ Finset.range (m + 1), (if j = m then 1 else 0) * 2 ^ j := by
      rw [Finset.sum_eq_single m]
      · simp
      · intro b _ hne; simp [hne]
      · intro hnot; exfalso; exact hnot (Finset.mem_range.mpr (Nat.lt_succ_self m))
    rw [hsum, revBits_sum_bits (fun j => if j = m then 1 else 0) (fun j => by split_ifs <;> omega) (m + 1),
        Finset.sum_eq_single m]
    · simp
    · intro b _ hne; simp [hne]
    · intro hnot; exfalso; exact hnot (Finset.mem_range.mpr (Nat.lt_succ_self m))
  · have hsum : 2 ^ m - 1 = ∑ j ∈ Finset.range (m + 1), (if j < m then 1 else 0) * 2 ^ j := by
      have hgeom : ∀ r : ℕ, ∑ j ∈ Finset.range r, 2 ^ j = 2 ^ r - 1 := fun r => by
        induction r with
        | zero => simp
        | succ r ihr =>
          rw [Finset.sum_range_succ, ihr, pow_succ']
          have := Nat.one_le_two_pow (n := r)
          omega
      rw [Finset.sum_range_succ]
      simp only [lt_irrefl, ↓reduceIte, zero_mul, add_zero]
      rw [← hgeom m]
      refine Finset.sum_congr rfl fun j hj => ?_
      simp [Finset.mem_range.mp hj]
    rw [hsum, revBits_sum_bits (fun j => if j < m then 1 else 0) (fun j => by split_ifs <;> omega) (m + 1),
        Finset.sum_range_succ]
    simp only [lt_irrefl, ↓reduceIte, zero_mul, add_zero, Nat.add_sub_cancel]
    have hgeom2 : ∀ r : ℕ, ∑ j ∈ Finset.range r, 2 ^ (r - j) = 2 ^ (r + 1) - 2 := fun r => by
      induction r with
      | zero => simp
      | succ r ihr =>
        rw [Finset.sum_range_succ', Nat.sub_zero]
        have hshift : ∑ x ∈ Finset.range r, 2 ^ (r + 1 - (x + 1)) = 2 ^ (r + 1) - 2 := by
          simpa using ihr
        rw [hshift, pow_succ']
        have : 2 ≤ 2 ^ (r + 1) := by rw [pow_succ']; have := Nat.one_le_two_pow (n := r); omega
        omega
    have heq_sum : ∑ j ∈ Finset.range m, (if j < m then 1 else 0) * 2 ^ (m - j) =
        ∑ j ∈ Finset.range m, 2 ^ (m - j) :=
      Finset.sum_congr rfl fun j hj => by simp [Finset.mem_range.mp hj]
    rw [heq_sum, hgeom2 m]

private lemma three_mul_monnaVal_half :
    ∀ {n : ℕ}, 1 ≤ n →
      3 * monnaVal n (2 ^ (n - 1)) = 2 ^ (n + 1) - (if n % 2 = 0 then 2 else 1) := by
  intro n hn
  rw [monnaVal_eq_sum, (revBits_pow_sub_one hn).1]
  have hsum : ∀ m : ℕ, 3 * (∑ i ∈ Finset.range m, (affIter 3 1 i 1 % 2) * 2 ^ (m - 1 - i)) =
      2 ^ (m + 1) - (if m % 2 = 0 then 2 else 1) := fun m => by
    induction m with
    | zero => simp
    | succ m ihm =>
      rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
      have hdouble : ∑ i ∈ Finset.range m, (affIter 3 1 i 1 % 2) * 2 ^ (m - i) =
          2 * ∑ i ∈ Finset.range m, (affIter 3 1 i 1 % 2) * 2 ^ (m - 1 - i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        have him : i < m := Finset.mem_range.mp hi
        have hexp : m - i = (m - 1 - i) + 1 := by omega
        rw [hexp, pow_succ']; ring
      rw [hdouble, mul_add, ← mul_assoc, mul_comm 3 2, mul_assoc, ihm, affIter_three_one_one]
      have hpow : 2 ^ (m + 1 + 1) = 2 * 2 ^ (m + 1) := pow_succ' 2 (m + 1)
      have hge : 2 ≤ 2 ^ (m + 1) := by rw [pow_succ']; have := Nat.one_le_two_pow (n := m); omega
      by_cases hm : m % 2 = 0
      · have hm1 : ¬ (m + 1) % 2 = 0 := by omega
        simp only [hm, hm1, ↓reduceIte]; omega
      · have hm1 : (m + 1) % 2 = 0 := by omega
        simp only [hm, hm1, ↓reduceIte]; omega
  exact hsum n

private lemma monnaVal_half_pred {n : ℕ} (hn : 1 ≤ n) :
    monnaVal n (2 ^ (n - 1) - 1) = 2 ^ (n - 1) - 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hrev := (revBits_pow_sub_one (n := m + 1) (by omega)).2
  simp only [Nat.add_sub_cancel] at hrev
  rw [monnaVal_eq_sum, hrev]
  have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := pow_succ' 2 m
  have hge : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have hbit0 : affIter 3 1 0 (2 ^ (m + 1) - 2) % 2 = 0 := by
    rw [affIter_zero]; omega
  have hbit_pos : ∀ i : ℕ, i < m → affIter 3 1 (i + 1) (2 ^ (m + 1) - 2) % 2 = 1 := fun i hi => by
    rw [affIter_succ]
    have hstep0 : affCompStep 3 1 (2 ^ (m + 1) - 2) = 2 ^ m - 1 := by
      unfold affCompStep
      simp only [show (2 ^ (m + 1) - 2) % 2 = 0 by omega, ↓reduceIte]
      omega
    rw [hstep0]
    have hall := affIter_three_one_all_ones m i 0 hi.le
    simp only [zero_add, mul_one] at hall
    have h2dvd : 2 ∣ 2 ^ (m - i) := dvd_pow_self 2 (by omega)
    rcases h2dvd with ⟨q, hq⟩
    rw [hq] at hall
    have hev : affIter 3 1 i (2 ^ m - 1) + 1 = 2 * (3 ^ i * q) := by rw [hall]; ring
    omega
  rw [Finset.sum_range_succ', hbit0, zero_mul, add_zero]
  have hones : ∑ i ∈ Finset.range m,
      (affIter 3 1 (i + 1) (2 ^ (m + 1) - 2) % 2) * 2 ^ (m + 1 - 1 - (i + 1)) =
      ∑ i ∈ Finset.range m, 2 ^ (m - 1 - i) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hbit_pos i (Finset.mem_range.mp hi), one_mul]
    congr 1; omega
  rw [hones]
  have hgeom_rev : ∀ r : ℕ, ∑ i ∈ Finset.range r, 2 ^ (r - 1 - i) = 2 ^ r - 1 := fun r => by
    induction r with
    | zero => simp
    | succ r ihr =>
      rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero]
      have h2 : ∑ i ∈ Finset.range r, 2 ^ (r - i) = 2 * ∑ i ∈ Finset.range r, 2 ^ (r - 1 - i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hir := Finset.mem_range.mp hi
        have hexp : r - i = (r - 1 - i) + 1 := by omega
        rw [hexp, pow_succ']
      rw [h2, ihr, pow_succ']
      have := Nat.one_le_two_pow (n := r)
      omega
  exact hgeom_rev m

private lemma monnaVal_quarter_pair {n : ℕ} (hn : 2 ≤ n) :
    monnaVal n (2 ^ (n - 2)) = monnaVal (n - 1) (2 ^ (n - 2)) ∧
    monnaVal n (2 ^ (n - 2) - 1) = 2 ^ (n - 2) - 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  simp only [Nat.add_sub_cancel, show m + 2 - 1 = m + 1 by omega]
  have hrev1 := (revBits_pow_sub_one (n := m + 1) (by omega)).1
  have hrev2 := (revBits_pow_sub_one (n := m + 1) (by omega)).2
  simp only [Nat.add_sub_cancel] at hrev1 hrev2
  have hrev_q : revBits (m + 2) (2 ^ m) = 2 := by
    rw [revBits_succ_top]
    have hlt : 2 ^ m < 2 ^ (m + 1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self m)
    rw [Nat.div_eq_of_lt hlt, Nat.zero_mod, add_zero, hrev1]
  have hrev_qp : revBits (m + 2) (2 ^ m - 1) = 2 ^ (m + 2) - 4 := by
    rw [revBits_succ_top]
    have hlt : 2 ^ m - 1 < 2 ^ (m + 1) :=
      lt_of_le_of_lt (Nat.sub_le _ _) (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self m))
    rw [Nat.div_eq_of_lt hlt, Nat.zero_mod, add_zero, hrev2]
    have hpow : 2 ^ (m + 2) = 2 * 2 ^ (m + 1) := pow_succ' 2 (m + 1)
    have hge : 2 ≤ 2 ^ (m + 1) := by rw [pow_succ']; have := Nat.one_le_two_pow (n := m); omega
    omega
  constructor
  · rw [monnaVal_eq_sum, hrev_q, monnaVal_eq_sum, hrev1, Finset.sum_range_succ']
    have h0 : affIter 3 1 0 2 % 2 = 0 := by decide
    rw [h0, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [affIter_succ, show affCompStep 3 1 2 = 1 by decide]
    congr 2; omega
  · rw [monnaVal_eq_sum, hrev_qp]
    have hpow : 2 ^ (m + 2) = 2 * 2 ^ (m + 1) := pow_succ' 2 (m + 1)
    have hge : 2 ≤ 2 ^ (m + 1) := by rw [pow_succ']; have := Nat.one_le_two_pow (n := m); omega
    have hstep0 : affCompStep 3 1 (2 ^ (m + 2) - 4) = 2 ^ (m + 1) - 2 := by
      unfold affCompStep
      simp only [show (2 ^ (m + 2) - 4) % 2 = 0 by omega, ↓reduceIte]
      omega
    have hbit0 : affIter 3 1 0 (2 ^ (m + 2) - 4) % 2 = 0 := by
      rw [affIter_zero]; omega
    rw [Finset.sum_range_succ', hbit0, zero_mul, add_zero]
    have hred : ∑ i ∈ Finset.range (m + 1),
        (affIter 3 1 (i + 1) (2 ^ (m + 2) - 4) % 2) * 2 ^ (m + 2 - 1 - (i + 1)) =
        monnaVal (m + 1) (2 ^ m - 1) := by
      rw [monnaVal_eq_sum, hrev2]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [affIter_succ, hstep0]
      congr 2; omega
    rw [hred]
    simpa only [Nat.add_sub_cancel] using monnaVal_half_pred (n := m + 1) (Nat.succ_pos m)

/-- **Theorem 4.3 (`monnaPhi_exact_jumps`) — Exact Dyadic Jump Limits at `1/2` (`+1/6`) and `1/4` (`+1/12`)**:
1. `monnaReal n (2^(n-1)) → 2/3` and `monnaReal n (2^(n-1) - 1) → 1/2`, so the jump at `1/2` is **`+1/6`**!
2. `monnaReal n (2^(n-2)) → 1/3` and `monnaReal n (2^(n-2) - 1) → 1/4`, so the jump at `1/4` is **`+1/12`**! -/
theorem monnaPhi_exact_jumps :
    Filter.Tendsto (fun n => monnaReal n (2 ^ (n - 1))) Filter.atTop (nhds (2 / 3 : ℝ)) ∧
    Filter.Tendsto (fun n => monnaReal n (2 ^ (n - 1) - 1)) Filter.atTop (nhds (1 / 2 : ℝ)) ∧
    Filter.Tendsto (fun n => monnaReal n (2 ^ (n - 1)) - monnaReal n (2 ^ (n - 1) - 1))
      Filter.atTop (nhds (1 / 6 : ℝ)) ∧
    Filter.Tendsto (fun n => monnaReal n (2 ^ (n - 2))) Filter.atTop (nhds (1 / 3 : ℝ)) ∧
    Filter.Tendsto (fun n => monnaReal n (2 ^ (n - 2) - 1)) Filter.atTop (nhds (1 / 4 : ℝ)) ∧
    Filter.Tendsto (fun n => monnaReal n (2 ^ (n - 2)) - monnaReal n (2 ^ (n - 2) - 1))
      Filter.atTop (nhds (1 / 12 : ℝ)) := by
  have hinv_pow : Filter.Tendsto (fun n : ℕ => ((1 / 2 : ℝ) ^ n)) Filter.atTop (nhds (0 : ℝ)) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
  have hinv2 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / (2 : ℝ) ^ n) Filter.atTop (nhds (0 : ℝ)) := by
    simpa [one_div, inv_pow] using hinv_pow
  have hhalf_r : Filter.Tendsto (fun n => monnaReal n (2 ^ (n - 1))) Filter.atTop (nhds (2 / 3 : ℝ)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero_norm' (a := fun n : ℕ => (2 : ℝ) / (2 : ℝ) ^ n) ?_ ?_
    · rw [Filter.eventually_atTop]
      refine ⟨1, fun n hn => ?_⟩
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_abs, monnaReal]
      have h3 := three_mul_monnaVal_half hn
      have hge : (if n % 2 = 0 then 2 else 1) ≤ 2 ^ (n + 1) := by
        have : 2 ≤ 2 ^ (n + 1) := by rw [pow_succ']; have := Nat.one_le_two_pow (n := n); omega
        split_ifs <;> omega
      have h3R : (3 : ℝ) * (monnaVal n (2 ^ (n - 1)) : ℝ) =
          (2 : ℝ) ^ (n + 1) - ((if n % 2 = 0 then 2 else 1 : ℕ) : ℝ) := by
        rw [← Nat.cast_ofNat (n := 3), ← Nat.cast_mul, h3, Nat.cast_sub hge, Nat.cast_pow, Nat.cast_ofNat]
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have hdiff : (monnaVal n (2 ^ (n - 1)) : ℝ) / (2 : ℝ) ^ n - 2 / 3 =
          -(((if n % 2 = 0 then 2 else 1 : ℕ) : ℝ) / (3 * (2 : ℝ) ^ n)) := by
        rw [pow_succ] at h3R
        field_simp
        linarith
      rw [hdiff, abs_neg, abs_of_nonneg (by positivity)]
      have hnum : ((if n % 2 = 0 then 2 else 1 : ℕ) : ℝ) ≤ 6 := by split_ifs <;> norm_num
      rw [div_le_div_iff₀ (by positivity) h2pos]
      nlinarith
    · have h2 := hinv2.const_mul (2 : ℝ)
      simp only [mul_zero] at h2
      convert h2 using 1
      ext n; ring
  have hhalf_l : Filter.Tendsto (fun n => monnaReal n (2 ^ (n - 1) - 1)) Filter.atTop (nhds (1 / 2 : ℝ)) := by
    have hev : ∀ᶠ n : ℕ in Filter.atTop,
        monnaReal n (2 ^ (n - 1) - 1) = (1 / 2 : ℝ) - (1 : ℝ) / (2 : ℝ) ^ n := by
      rw [Filter.eventually_atTop]
      refine ⟨1, fun n hn => ?_⟩
      rw [monnaReal, monnaVal_half_pred hn]
      have h1 : 1 ≤ 2 ^ (n - 1) := Nat.one_le_two_pow
      rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
      have h2pow : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hn]
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (n - 1) := by positivity
      rw [h2pow]
      field_simp
    have hlim : Filter.Tendsto (fun n : ℕ => (1 / 2 : ℝ) - (1 : ℝ) / (2 : ℝ) ^ n)
        Filter.atTop (nhds (1 / 2 : ℝ)) := by
      simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub hinv2
    exact hlim.congr' (hev.mono fun _ h => h.symm)
  have hhalf_j : Filter.Tendsto
      (fun n => monnaReal n (2 ^ (n - 1)) - monnaReal n (2 ^ (n - 1) - 1))
      Filter.atTop (nhds (1 / 6 : ℝ)) := by
    have hsub := hhalf_r.sub hhalf_l
    rwa [show (2 / 3 : ℝ) - 1 / 2 = 1 / 6 by norm_num] at hsub
  have hq_r : Filter.Tendsto (fun n => monnaReal n (2 ^ (n - 2))) Filter.atTop (nhds (1 / 3 : ℝ)) := by
    have hev : ∀ᶠ n : ℕ in Filter.atTop,
        monnaReal n (2 ^ (n - 2)) = (1 / 2 : ℝ) * monnaReal (n - 1) (2 ^ ((n - 1) - 1)) := by
      rw [Filter.eventually_atTop]
      refine ⟨2, fun n hn => ?_⟩
      rw [monnaReal, monnaReal, (monnaVal_quarter_pair hn).1, show n - 1 - 1 = n - 2 by omega]
      have h2pow : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      rw [h2pow]; ring
    have hshift : Filter.Tendsto (fun n : ℕ => monnaReal (n - 1) (2 ^ ((n - 1) - 1)))
        Filter.atTop (nhds (2 / 3 : ℝ)) :=
      hhalf_r.comp (Filter.tendsto_sub_atTop_nat 1)
    have hlim := hshift.const_mul (1 / 2 : ℝ)
    rw [show (1 / 2 : ℝ) * (2 / 3) = 1 / 3 by norm_num] at hlim
    exact hlim.congr' (hev.mono fun _ h => h.symm)
  have hq_l : Filter.Tendsto (fun n => monnaReal n (2 ^ (n - 2) - 1)) Filter.atTop (nhds (1 / 4 : ℝ)) := by
    have hev : ∀ᶠ n : ℕ in Filter.atTop,
        monnaReal n (2 ^ (n - 2) - 1) = (1 / 4 : ℝ) - (1 : ℝ) / (2 : ℝ) ^ n := by
      rw [Filter.eventually_atTop]
      refine ⟨2, fun n hn => ?_⟩
      rw [monnaReal, (monnaVal_quarter_pair hn).2]
      have h1 : 1 ≤ 2 ^ (n - 2) := Nat.one_le_two_pow
      rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
      have h2pow : (2 : ℝ) ^ n = 4 * (2 : ℝ) ^ (n - 2) := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_add, show 2 + (n - 2) = n by omega]
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (n - 2) := by positivity
      rw [h2pow]
      field_simp
    have hlim : Filter.Tendsto (fun n : ℕ => (1 / 4 : ℝ) - (1 : ℝ) / (2 : ℝ) ^ n)
        Filter.atTop (nhds (1 / 4 : ℝ)) := by
      simpa using (tendsto_const_nhds (x := (1 / 4 : ℝ))).sub hinv2
    exact hlim.congr' (hev.mono fun _ h => h.symm)
  have hq_j : Filter.Tendsto
      (fun n => monnaReal n (2 ^ (n - 2)) - monnaReal n (2 ^ (n - 2) - 1))
      Filter.atTop (nhds (1 / 12 : ℝ)) := by
    have hsub := hq_r.sub hq_l
    rwa [show (1 / 3 : ℝ) - 1 / 4 = 1 / 12 by norm_num] at hsub
  exact ⟨hhalf_r, hhalf_l, hhalf_j, hq_r, hq_l, hq_j⟩

/-! ### Unconditional Linear Total Variation Divergence (`monnaTV n ≥ (n - 2) / 8 → +∞`) -/

/-- Exact integer-scaled level-`n` total variation of the dyadic Monna shadow:
`monnaTVNat n = ∑_{j < 2^n - 1} |monnaVal n (j + 1) - monnaVal n j|`. -/
def monnaTVNat (n : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (2 ^ n - 1), Int.natAbs ((monnaVal n (j + 1) : ℤ) - (monnaVal n j : ℤ))

/-- Normalized level-`n` total variation `monnaTV n = (monnaTVNat n : ℝ) / 2^n` of the Monna shadow. -/
noncomputable def monnaTV (n : ℕ) : ℝ :=
  (monnaTVNat n : ℝ) / (2 : ℝ) ^ n

/-- Excess variation contribution `monnaDelta m j ∈ {0, 1, 2}` at step `m → m + 1` across `(j, j + 1)`. -/
def monnaDelta (m j : ℕ) : ℕ :=
  let s0 := affIter 3 1 m (revBits m j) % 2
  let s1 := affIter 3 1 m (revBits m (j + 1)) % 2
  if monnaVal m j < monnaVal m (j + 1) then s0 + s1 else 2 - s0 - s1

private lemma monnaVal_succ_even_odd (m j : ℕ) :
    monnaVal (m + 1) (2 * j) = 2 * monnaVal m j + affIter 3 1 m (revBits m j) % 2 ∧
    monnaVal (m + 1) (2 * j + 1) = 2 * monnaVal m j + (1 - affIter 3 1 m (revBits m j) % 2) := by
  have hrev0 : revBits (m + 1) (2 * j) = revBits m j := by
    rw [revBits_succ_bot, Nat.mul_mod_right, zero_mul, zero_add, Nat.mul_div_right j (by decide)]
  have hrev1 : revBits (m + 1) (2 * j + 1) = revBits m j + 2 ^ m := by
    rw [revBits_succ_bot, show (2 * j + 1) % 2 = 1 by omega, one_mul,
        show (2 * j + 1) / 2 = j by omega, add_comm]
  constructor
  · unfold monnaVal
    rw [hrev0, affParityCode_succ, revBits_succ_top]
    have hlt := affParityCode_lt 3 1 m (revBits m j)
    have hmod : (affParityCode 3 1 m (revBits m j) + affIter 3 1 m (revBits m j) % 2 * 2 ^ m) % 2 ^ m =
        affParityCode 3 1 m (revBits m j) := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
    have hdiv : (affParityCode 3 1 m (revBits m j) + affIter 3 1 m (revBits m j) % 2 * 2 ^ m) / 2 ^ m =
        affIter 3 1 m (revBits m j) % 2 := by
      rw [Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)), Nat.div_eq_of_lt hlt, zero_add]
    rw [← revBits_mod_pow m, hmod, hdiv, Nat.mod_mod]
  · unfold monnaVal
    rw [hrev1, affParityCode_add_pow_two_succ (by decide) (by decide), revBits_succ_top]
    have hlt := affParityCode_lt 3 1 m (revBits m j)
    have hmod : (affParityCode 3 1 m (revBits m j) +
        (1 - affIter 3 1 m (revBits m j) % 2) * 2 ^ m) % 2 ^ m =
        affParityCode 3 1 m (revBits m j) := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
    have hdiv : (affParityCode 3 1 m (revBits m j) +
        (1 - affIter 3 1 m (revBits m j) % 2) * 2 ^ m) / 2 ^ m =
        1 - affIter 3 1 m (revBits m j) % 2 := by
      rw [Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)), Nat.div_eq_of_lt hlt, zero_add]
    rw [← revBits_mod_pow m, hmod, hdiv, Nat.mod_eq_of_lt (by omega)]

/-- **Exact 1-Step Total-Variation Recurrence (`monnaTVNat_succ`)**:
for EVERY `m : ℕ`:
`monnaTVNat (m + 1) = 2 * monnaTVNat m + 1 + ∑ j ∈ Finset.range (2 ^ m - 1), monnaDelta m j`! -/
theorem monnaTVNat_succ (m : ℕ) :
    monnaTVNat (m + 1) =
      2 * monnaTVNat m + 1 + ∑ j ∈ Finset.range (2 ^ m - 1), monnaDelta m j := by
  have hM : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have hpow : 2 ^ (m + 1) - 1 = 2 * (2 ^ m - 1) + 1 := by rw [pow_succ']; omega
  have hsplit_sum : ∀ (N : ℕ) (f : ℕ → ℕ),
      ∑ i ∈ Finset.range (2 * N + 1), f i =
        (∑ j ∈ Finset.range (N + 1), f (2 * j)) + (∑ j ∈ Finset.range N, f (2 * j + 1)) := by
    intro N f
    induction N with
    | zero => simp
    | succ N ih =>
      rw [show 2 * (N + 1) + 1 = (2 * N + 1) + 1 + 1 by omega,
          Finset.sum_range_succ, Finset.sum_range_succ, ih,
          Finset.sum_range_succ (f := fun j => f (2 * j)) (N + 1),
          Finset.sum_range_succ (f := fun j => f (2 * j + 1)) N,
          show 2 * N + 1 + 1 = 2 * (N + 1) by omega]
      ring
  unfold monnaTVNat
  rw [hpow, hsplit_sum (2 ^ m - 1)]
  have heven : ∑ j ∈ Finset.range (2 ^ m - 1 + 1),
      Int.natAbs ((monnaVal (m + 1) (2 * j + 1) : ℤ) - (monnaVal (m + 1) (2 * j) : ℤ)) = 2 ^ m := by
    have hconst : ∀ j : ℕ,
        Int.natAbs ((monnaVal (m + 1) (2 * j + 1) : ℤ) - (monnaVal (m + 1) (2 * j) : ℤ)) = 1 := fun j => by
      rcases monnaVal_succ_even_odd m j with ⟨h0, h1⟩
      rw [h0, h1]
      set s := affIter 3 1 m (revBits m j) % 2
      have hs : s = 0 ∨ s = 1 := by omega
      rcases hs with h | h
      · rw [h]
        have heq : ((2 * monnaVal m j + (1 - 0) : ℕ) : ℤ) - ((2 * monnaVal m j + 0 : ℕ) : ℤ) = 1 := by
          push_cast; ring
        rw [heq]; rfl
      · rw [h]
        have heq : ((2 * monnaVal m j + (1 - 1) : ℕ) : ℤ) - ((2 * monnaVal m j + 1 : ℕ) : ℤ) = -1 := by
          push_cast; ring
        rw [heq]; rfl
    simp_rw [hconst]
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
    omega
  have hodd_term : ∀ j ∈ Finset.range (2 ^ m - 1),
      Int.natAbs ((monnaVal (m + 1) (2 * j + 1 + 1) : ℤ) - (monnaVal (m + 1) (2 * j + 1) : ℤ)) + 1 =
        2 * Int.natAbs ((monnaVal m (j + 1) : ℤ) - (monnaVal m j : ℤ)) + monnaDelta m j := by
    intro j hj
    have hj_lt : j < 2 ^ m - 1 := Finset.mem_range.mp hj
    have hne : monnaVal m j ≠ monnaVal m (j + 1) := by
      intro heq
      have hphi : monnaPhi m ⟨j, by omega⟩ = monnaPhi m ⟨j + 1, by omega⟩ := Fin.ext heq
      have hfin := (monnaPhi m).injective hphi
      have hv := congrArg Fin.val hfin
      dsimp only at hv; omega
    have h2j2 : 2 * j + 1 + 1 = 2 * (j + 1) := by omega
    rw [h2j2, (monnaVal_succ_even_odd m (j + 1)).1, (monnaVal_succ_even_odd m j).2]
    unfold monnaDelta
    set u0 := monnaVal m j
    set u1 := monnaVal m (j + 1)
    set s0 := affIter 3 1 m (revBits m j) % 2
    set s1 := affIter 3 1 m (revBits m (j + 1)) % 2
    have hs0 : s0 ≤ 1 := by omega
    have hs1 : s1 ≤ 1 := by omega
    have hlt_or_gt : u0 < u1 ∨ u1 < u0 := lt_or_gt_of_ne hne
    rcases hlt_or_gt with hlt | hgt
    · simp only [hlt, ↓reduceIte]
      have hpos1 : (0 : ℤ) ≤ ((2 * u1 + s1 : ℕ) : ℤ) - ((2 * u0 + (1 - s0) : ℕ) : ℤ) := by zify [hs0]; omega
      have hpos2 : (0 : ℤ) ≤ (u1 : ℤ) - (u0 : ℤ) := by omega
      zify
      rw [abs_of_nonneg (by simpa using hpos1), abs_of_nonneg hpos2]
      zify [hs0]; omega
    · have hnot : ¬ u0 < u1 := by omega
      simp only [hnot, ↓reduceIte]
      have hneg1 : ((2 * u1 + s1 : ℕ) : ℤ) - ((2 * u0 + (1 - s0) : ℕ) : ℤ) ≤ 0 := by zify [hs0]; omega
      have hneg2 : (u1 : ℤ) - (u0 : ℤ) ≤ 0 := by omega
      zify [show s0 ≤ 2 by omega, show s1 ≤ 2 - s0 by omega]
      rw [abs_of_nonpos (by simpa using hneg1), abs_of_nonpos hneg2]
      zify [hs0]; omega
  have hsum_odd :
      (∑ j ∈ Finset.range (2 ^ m - 1),
        Int.natAbs ((monnaVal (m + 1) (2 * j + 1 + 1) : ℤ) - (monnaVal (m + 1) (2 * j + 1) : ℤ))) +
        (2 ^ m - 1) =
      2 * (∑ j ∈ Finset.range (2 ^ m - 1),
        Int.natAbs ((monnaVal m (j + 1) : ℤ) - (monnaVal m j : ℤ))) +
      ∑ j ∈ Finset.range (2 ^ m - 1), monnaDelta m j := by
    calc _ = ∑ j ∈ Finset.range (2 ^ m - 1),
              (Int.natAbs ((monnaVal (m + 1) (2 * j + 1 + 1) : ℤ) - (monnaVal (m + 1) (2 * j + 1) : ℤ)) + 1) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
      _ = ∑ j ∈ Finset.range (2 ^ m - 1),
            (2 * Int.natAbs ((monnaVal m (j + 1) : ℤ) - (monnaVal m j : ℤ)) + monnaDelta m j) :=
          Finset.sum_congr rfl hodd_term
      _ = _ := by rw [Finset.sum_add_distrib, Finset.mul_sum]
  rw [heven]
  omega

/-- Finite `16`-case block excess variation checker over `(y % 8, 3^k % 8 ∈ {1, 3})`. -/
def block4DeltaSum (y8 : Fin 8) (p3 : Bool) : ℕ :=
  let pVal : ℕ := if p3 then 3 else 1
  let rev2 : ℕ → ℕ := fun b => (b % 2) * 2 + b / 2
  let v : ℕ → ℕ := fun b =>
    2 * (affIter 3 1 0 (y8.val + pVal * rev2 b) % 2) +
        (affIter 3 1 1 (y8.val + pVal * rev2 b) % 2)
  let s : ℕ → ℕ := fun b => affIter 3 1 2 (y8.val + pVal * rev2 b) % 2
  let d : ℕ → ℕ := fun b => if v b < v (b + 1) then s b + s (b + 1) else 2 - s b - s (b + 1)
  d 0 + d 1 + d 2

private lemma block4DeltaSum_ge_one (y8 : Fin 8) (p3 : Bool) : 1 ≤ block4DeltaSum y8 p3 := by
  fin_cases y8 <;> cases p3 <;> decide

private lemma affIter_three_one_mod_eight_parity {j : ℕ} (hj : j ≤ 2) (u v : ℕ)
    (hmod : u % 8 = v % 8) :
    affIter 3 1 j u % 2 = affIter 3 1 j v % 2 := by
  have hred : ∀ w : ℕ, affIter 3 1 j w % 2 = affIter 3 1 j (w % 8) % 2 := fun w => by
    have hdm : w = w % 8 + 2 ^ j * (2 ^ (3 - j) * (w / 8)) := by
      have h2 : 2 ^ j * 2 ^ (3 - j) = 8 := by rw [← pow_add, Nat.add_sub_of_le (by omega)]; decide
      calc w = w % 8 + 8 * (w / 8) := (Nat.mod_add_div w 8).symm
        _ = w % 8 + (2 ^ j * 2 ^ (3 - j)) * (w / 8) := by rw [h2]
        _ = w % 8 + 2 ^ j * (2 ^ (3 - j) * (w / 8)) := by ring
    conv_lhs => rw [hdm, affIter_add_pow_two_mul (by decide) (by decide)]
    have h2dvd : 2 ∣ 2 ^ (3 - j) := dvd_pow_self 2 (by omega)
    rcases h2dvd with ⟨q, hq⟩
    rw [hq, show affIter 3 1 j (w % 8) + 3 ^ affOddCount 3 1 j (w % 8) * (2 * q * (w / 8)) =
        affIter 3 1 j (w % 8) + 2 * (3 ^ affOddCount 3 1 j (w % 8) * q * (w / 8)) by ring,
        Nat.add_mul_mod_self_left]
  rw [hred u, hred v, hmod]

private lemma three_pow_mod_eight (k : ℕ) : 3 ^ k % 8 = 1 ∨ 3 ^ k % 8 = 3 := by
  induction k with
  | zero => left; decide
  | succ k ih =>
    rw [pow_succ, Nat.mul_mod]
    rcases ih with h | h <;> rw [h]
    · right; decide
    · left; decide

private lemma monnaDelta_block4_ge_one {m : ℕ} (hm : 2 ≤ m) (t : ℕ) :
    1 ≤ monnaDelta m (4 * t) + monnaDelta m (4 * t + 1) + monnaDelta m (4 * t + 2) := by
  set r := m - 2
  have hm_eq : m = r + 2 := by omega
  set x := revBits r t
  set y := affIter 3 1 r x
  set p := 3 ^ affOddCount 3 1 r x
  have hrev_b : ∀ b : ℕ, b < 4 →
      revBits m (4 * t + b) = x + 2 ^ r * ((b % 2) * 2 + b / 2) := fun b hb => by
    rw [hm_eq, revBits_succ_bot, revBits_succ_bot]
    have h1 : (4 * t + b) % 2 = b % 2 := by omega
    have h2 : (4 * t + b) / 2 = 2 * t + b / 2 := by omega
    have h3 : (2 * t + b / 2) % 2 = b / 2 := by omega
    have h4 : (2 * t + b / 2) / 2 = t := by omega
    rw [h1, h2, h3, h4, pow_succ']
    dsimp only [x]
    ring
  have hiter_b : ∀ (j b : ℕ), b < 4 →
      affIter 3 1 (r + j) (revBits m (4 * t + b)) = affIter 3 1 j (y + p * ((b % 2) * 2 + b / 2)) :=
    fun j b hb => by
      rw [hrev_b b hb]
      unfold affIter
      rw [show r + j = j + r by omega, Function.iterate_add_apply]
      congr 1
      exact affIter_add_pow_two_mul (by decide) (by decide) r x ((b % 2) * 2 + b / 2)
  have hmVal_b : ∀ b : ℕ, b < 4 →
      monnaVal m (4 * t + b) = 4 * monnaVal r t +
        (2 * (affIter 3 1 0 (y + p * ((b % 2) * 2 + b / 2)) % 2) +
             (affIter 3 1 1 (y + p * ((b % 2) * 2 + b / 2)) % 2)) := fun b hb => by
    rw [monnaVal_eq_sum, hm_eq, Finset.sum_range_succ, Finset.sum_range_succ]
    have hpref : ∑ i ∈ Finset.range r,
        (affIter 3 1 i (revBits (r + 2) (4 * t + b)) % 2) * 2 ^ (r + 2 - 1 - i) =
        4 * monnaVal r t := by
      rw [monnaVal_eq_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hir : i < r := Finset.mem_range.mp hi
      have hrev_eq : revBits (r + 2) (4 * t + b) = x + 2 ^ r * ((b % 2) * 2 + b / 2) := by
        simpa [hm_eq] using hrev_b b hb
      have hbit_eq : affIter 3 1 i (revBits (r + 2) (4 * t + b)) % 2 = affIter 3 1 i x % 2 := by
        rw [hrev_eq]
        have hpow : 2 ^ r * ((b % 2) * 2 + b / 2) =
            2 ^ i * (2 ^ (r - i) * ((b % 2) * 2 + b / 2)) := by
          rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hir.le]
        rw [hpow, affIter_add_pow_two_mul (by decide) (by decide)]
        have h2dvd : 2 ∣ 2 ^ (r - i) := dvd_pow_self 2 (by omega)
        rcases h2dvd with ⟨q, hq⟩
        rw [hq, show affIter 3 1 i x + 3 ^ affOddCount 3 1 i x * (2 * q * ((b % 2) * 2 + b / 2)) =
            affIter 3 1 i x + 2 * (3 ^ affOddCount 3 1 i x * q * ((b % 2) * 2 + b / 2)) by ring,
            Nat.add_mul_mod_self_left]
      rw [hbit_eq]
      have hexp : r + 2 - 1 - i = (r - 1 - i) + 2 := by omega
      rw [hexp, pow_add]; ring
    rw [hpref]
    have hi0 : affIter 3 1 r (revBits (r + 2) (4 * t + b)) = affIter 3 1 0 (y + p * ((b % 2) * 2 + b / 2)) := by
      simpa [hm_eq] using hiter_b 0 b hb
    have hi1 : affIter 3 1 (r + 1) (revBits (r + 2) (4 * t + b)) = affIter 3 1 1 (y + p * ((b % 2) * 2 + b / 2)) := by
      simpa [hm_eq] using hiter_b 1 b hb
    rw [hi0, hi1]
    simp only [show r + 2 - 1 - r = 1 by omega, show r + 2 - 1 - (r + 1) = 0 by omega, pow_one, pow_zero, mul_one]
    ring
  have hp8 : p % 8 = 1 ∨ p % 8 = 3 := three_pow_mod_eight (affOddCount 3 1 r x)
  let p3 : Bool := decide (p % 8 = 3)
  have hpVal : p % 8 = if p3 then 3 else 1 := by
    dsimp only [p3]
    rcases hp8 with h1 | h3
    · simp [h1]
    · simp [h3]
  have hmod8 : ∀ b : ℕ, (y + p * ((b % 2) * 2 + b / 2)) % 8 =
      (y % 8 + (if p3 then 3 else 1) * ((b % 2) * 2 + b / 2)) % 8 := fun b => by
    set c := (b % 2) * 2 + b / 2
    set pVal := if p3 then 3 else 1
    have hlt : pVal < 8 := by dsimp only [pVal]; split_ifs <;> decide
    have hm : (p * c) % 8 = (pVal * c) % 8 := by
      rw [Nat.mul_mod, hpVal, Nat.mul_mod pVal c, Nat.mod_eq_of_lt hlt]
    calc (y + p * c) % 8
        = (y % 8 + (p * c) % 8) % 8 := Nat.add_mod _ _ _
      _ = (y % 8 + (pVal * c) % 8) % 8 := by rw [hm]
      _ = (y % 8 + pVal * c) % 8 := Nat.add_mod_mod _ _ _
  have hpar : ∀ (j b : ℕ), j ≤ 2 →
      affIter 3 1 j (y + p * ((b % 2) * 2 + b / 2)) % 2 =
      affIter 3 1 j (y % 8 + (if p3 then 3 else 1) * ((b % 2) * 2 + b / 2)) % 2 := fun j b hj =>
    affIter_three_one_mod_eight_parity hj _ _ (hmod8 b)
  have hdelta_eq : ∀ b : ℕ, b < 3 →
      monnaDelta m (4 * t + b) =
        let pVal : ℕ := if p3 then 3 else 1
        let rev2 : ℕ → ℕ := fun c => (c % 2) * 2 + c / 2
        let v : ℕ → ℕ := fun c =>
          2 * (affIter 3 1 0 (y % 8 + pVal * rev2 c) % 2) +
              (affIter 3 1 1 (y % 8 + pVal * rev2 c) % 2)
        let s : ℕ → ℕ := fun c => affIter 3 1 2 (y % 8 + pVal * rev2 c) % 2
        if v b < v (b + 1) then s b + s (b + 1) else 2 - s b - s (b + 1) := fun b hb => by
    unfold monnaDelta
    have hs0 : affIter 3 1 m (revBits m (4 * t + b)) % 2 =
        affIter 3 1 2 (y % 8 + (if p3 then 3 else 1) * ((b % 2) * 2 + b / 2)) % 2 := by
      rw [hm_eq, show affIter 3 1 (r + 2) (revBits (r + 2) (4 * t + b)) =
          affIter 3 1 2 (y + p * ((b % 2) * 2 + b / 2)) by simpa [hm_eq] using hiter_b 2 b (by omega)]
      exact hpar 2 b le_rfl
    have hs1 : affIter 3 1 m (revBits m (4 * t + b + 1)) % 2 =
        affIter 3 1 2 (y % 8 + (if p3 then 3 else 1) * (((b + 1) % 2) * 2 + (b + 1) / 2)) % 2 := by
      rw [show 4 * t + b + 1 = 4 * t + (b + 1) by omega, hm_eq,
          show affIter 3 1 (r + 2) (revBits (r + 2) (4 * t + (b + 1))) =
            affIter 3 1 2 (y + p * (((b + 1) % 2) * 2 + (b + 1) / 2)) by simpa [hm_eq] using hiter_b 2 (b + 1) (by omega)]
      exact hpar 2 (b + 1) le_rfl
    have hlt_iff : monnaVal m (4 * t + b) < monnaVal m (4 * t + b + 1) ↔
        2 * (affIter 3 1 0 (y % 8 + (if p3 then 3 else 1) * ((b % 2) * 2 + b / 2)) % 2) +
            (affIter 3 1 1 (y % 8 + (if p3 then 3 else 1) * ((b % 2) * 2 + b / 2)) % 2) <
        2 * (affIter 3 1 0 (y % 8 + (if p3 then 3 else 1) * (((b + 1) % 2) * 2 + (b + 1) / 2)) % 2) +
            (affIter 3 1 1 (y % 8 + (if p3 then 3 else 1) * (((b + 1) % 2) * 2 + (b + 1) / 2)) % 2) := by
      rw [show 4 * t + b + 1 = 4 * t + (b + 1) by omega, hmVal_b b (by omega), hmVal_b (b + 1) (by omega),
          hpar 0 b (by decide), hpar 1 b (by decide), hpar 0 (b + 1) (by decide), hpar 1 (b + 1) (by decide)]
      omega
    dsimp only
    rw [hs0, hs1]
    by_cases hcond : monnaVal m (4 * t + b) < monnaVal m (4 * t + b + 1)
    · simp only [hcond, hlt_iff.mp hcond, ↓reduceIte]
    · simp only [hcond, mt hlt_iff.mpr hcond, ↓reduceIte]
  have heq_block : monnaDelta m (4 * t) + monnaDelta m (4 * t + 1) + monnaDelta m (4 * t + 2) =
      block4DeltaSum ⟨y % 8, Nat.mod_lt _ (by decide)⟩ p3 := by
    rw [show 4 * t = 4 * t + 0 by omega, hdelta_eq 0 (by decide),
        hdelta_eq 1 (by decide), hdelta_eq 2 (by decide)]
    rfl
  rw [heq_block]
  exact block4DeltaSum_ge_one ⟨y % 8, Nat.mod_lt _ (by decide)⟩ p3

/-- **Theorem 4.4 (`monnaTV_succ_ge` & `monnaTV_ge_linear` & `monnaTV_tendsto_atTop`) —
Unconditional Linear Total-Variation Divergence of the Collatz Monna Shadow**:
1. For EVERY `m ≥ 2`, `monnaTV (m + 1) ≥ monnaTV m + 1 / 8`.
2. For EVERY `n ≥ 2`, `monnaTV n ≥ ((n : ℝ) - 2) / 8`.
3. `Filter.Tendsto monnaTV Filter.atTop Filter.atTop` (`TV(f_Φ) = +∞` unconditionally!). -/
theorem monnaTVNat_succ_ge {m : ℕ} (hm : 2 ≤ m) :
    2 * monnaTVNat m + 2 ^ (m - 2) ≤ monnaTVNat (m + 1) := by
  rw [monnaTVNat_succ m]
  have hsum_blocks : 2 ^ (m - 2) ≤ ∑ j ∈ Finset.range (2 ^ m - 1), monnaDelta m j := by
    have hpow4 : 2 ^ m = 4 * 2 ^ (m - 2) := by
      rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_add, show 2 + (m - 2) = m by omega]
    have h4step : ∀ N : ℕ, 1 ≤ N →
        ∑ t ∈ Finset.range N, (monnaDelta m (4 * t) + monnaDelta m (4 * t + 1) + monnaDelta m (4 * t + 2)) ≤
          ∑ j ∈ Finset.range (4 * N - 1), monnaDelta m j := by
      intro N hN
      induction N, hN using Nat.le_induction with
      | base =>
        simp only [mul_zero, zero_add, mul_one, show 4 - 1 = 3 by decide,
          Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
        omega
      | succ N hN ih =>
        rw [Finset.sum_range_succ]
        have hstep4 : 4 * (N + 1) - 1 = (4 * N - 1) + 4 := by omega
        rw [hstep4, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
        have h0 : 4 * N - 1 + 1 = 4 * N := by omega
        have h1 : 4 * N - 1 + 1 + 1 = 4 * N + 1 := by omega
        have h2 : 4 * N - 1 + 1 + 1 + 1 = 4 * N + 2 := by omega
        rw [h0, h1, h2]
        omega
    calc 2 ^ (m - 2)
        = ∑ _t ∈ Finset.range (2 ^ (m - 2)), 1 := by simp
      _ ≤ ∑ t ∈ Finset.range (2 ^ (m - 2)),
            (monnaDelta m (4 * t) + monnaDelta m (4 * t + 1) + monnaDelta m (4 * t + 2)) :=
          Finset.sum_le_sum fun t _ => monnaDelta_block4_ge_one hm t
      _ ≤ ∑ j ∈ Finset.range (4 * 2 ^ (m - 2) - 1), monnaDelta m j :=
          h4step (2 ^ (m - 2)) Nat.one_le_two_pow
      _ = ∑ j ∈ Finset.range (2 ^ m - 1), monnaDelta m j := by rw [← hpow4]
  omega

theorem monnaTV_succ_ge {m : ℕ} (hm : 2 ≤ m) :
    monnaTV m + 1 / 8 ≤ monnaTV (m + 1) := by
  unfold monnaTV
  have hnat : (2 * monnaTVNat m + 2 ^ (m - 2) : ℝ) ≤ (monnaTVNat (m + 1) : ℝ) := by
    exact_mod_cast monnaTVNat_succ_ge hm
  have hpow1 : (2 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ m := by rw [pow_succ']
  have hpow2 : (2 : ℝ) ^ (m + 1) = 8 * (2 : ℝ) ^ (m - 2) := by
    rw [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, ← pow_add, show 3 + (m - 2) = m + 1 by omega]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (m + 1) := by positivity
  calc (monnaTVNat m : ℝ) / (2 : ℝ) ^ m + 1 / 8
      = (2 * (monnaTVNat m : ℝ)) / (2 * (2 : ℝ) ^ m) +
          (1 * (2 : ℝ) ^ (m - 2)) / (8 * (2 : ℝ) ^ (m - 2)) := by
        rw [mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0),
            mul_div_mul_right _ _ (by positivity : (2 : ℝ) ^ (m - 2) ≠ 0)]
    _ = (2 * (monnaTVNat m : ℝ) + (2 : ℝ) ^ (m - 2)) / (2 : ℝ) ^ (m + 1) := by
        rw [← hpow1, ← hpow2, one_mul, ← add_div]
    _ ≤ (monnaTVNat (m + 1) : ℝ) / (2 : ℝ) ^ (m + 1) :=
        div_le_div_of_nonneg_right hnat hpos.le

theorem monnaTV_ge_linear {n : ℕ} (hn : 2 ≤ n) :
    ((n : ℝ) - 2) / 8 ≤ monnaTV n := by
  induction n, hn using Nat.le_induction with
  | base =>
    simp only [Nat.cast_ofNat, sub_self, zero_div]
    unfold monnaTV
    positivity
  | succ n hn ih =>
    have hstep := monnaTV_succ_ge hn
    push_cast
    linarith

theorem monnaTV_tendsto_atTop :
    Filter.Tendsto monnaTV Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro b
  obtain ⟨N, hN⟩ := exists_nat_gt (8 * b + 2)
  refine ⟨max N 2, fun n hn => ?_⟩
  have h2 : 2 ≤ n := le_trans (le_max_right N 2) hn
  have hN_le : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_left N 2) hn
  have hlin := monnaTV_ge_linear h2
  linarith

end TwinCoalescenceAndMonnaShadow

/-!
## Master Synthesis Theorem
-/

/-- **Master Theorem (`conjugacy_permutation_algebra_master`)**:
synthesizes all four pillars of finite-level `p`-adic conjugacy permutation algebra:
1. **Universal Sign Law (`affParityPerm_sign`, `collatzParityPerm_sign_neg_one`, `mw3ConjPerm_sign_succ`)**:
   `affParityPerm a d n` has sign `(-1)^((d+1)/2)` for ALL `n ≥ 3` (hence `collatzParityPerm n` is
   ALWAYS odd for `n ≥ 3`); BOTH `matthewsLupei3` and `matthewsWattsContractive3` are ALWAYS even,
   while `mwSingleNeg3` has exact period-`4` sign `(-1)^(k/2)`.
2. **Sylow Wreath Isometry Groups (`PadicIsomGroup_two_card`, `Sylow3IsomGroup_card`)**:
   `|PadicIsomGroup 2 k| = 2^(2^k - 1)` with all cycles powers of `2` and `orderOf = max cycle`,
   and `|Sylow3IsomGroup k| = 3^((3^k - 1)/2)` containing `matthewsLupei3` (all cycles powers of `3`).
3. **Fixed-Point Lifting & Rigidity**:
   `2 ∣ #Fix(affParityPerm a d k)` (`k ≥ 1`), `Set.Infinite {x : ℤ_[2] | Phi x = x}` globally,
   contrasted with exact finite rigidity `#Fix(3x+3, k) = #Fix(3x+7, k) = 2` (`k ≥ 1`) and
   `#Fix(3x+5, k) = 8` (`k ≥ 4`).
4. **Twin Coalescence & Monna Shadow Total Variation Divergence**:
   `|(collatzParityPerm n (8m+5) : ℤ) - (collatzParityPerm n (8m+4) : ℤ)| = 3` (`n ≥ 3`),
   `monnaPhi n` preserves dyadic measure with exact jumps `+1/6` at `1/2` and `+1/12` at `1/4`,
   and `monnaTV n ≥ (n - 2)/8 → +∞` unconditionally! -/
theorem conjugacy_permutation_algebra_master :
    (∀ n : ℕ, 3 ≤ n → Equiv.Perm.sign (collatzParityPerm n) = -1) ∧
    (∀ k : ℕ, Equiv.Perm.sign (mw3ConjPerm matthewsLupei3 rfl matthewsLupei3_isCoprime k) = 1 ∧
      Equiv.Perm.sign (mw3ConjPerm matthewsWattsContractive3 rfl matthewsWattsContractive3_isCoprime k) = 1 ∧
      Equiv.Perm.sign (mw3ConjPerm mwSingleNeg3 rfl mwSingleNeg3_isCoprime k) = (-1 : ℤˣ) ^ (k / 2)) ∧
    (∀ k : ℕ, Nat.card (PadicIsomGroup 2 (by decide) k) = 2 ^ (2 ^ k - 1) ∧
      Nat.card (Sylow3IsomGroup k) = 3 ^ ((3 ^ k - 1) / 2)) ∧
    Set.Infinite {x : ℤ_[2] | Phi x = x} ∧
    (∀ k : ℕ, 1 ≤ k →
      (affParityFixSet 3 3 (by decide) (by decide) k).card = 2 ∧
      (affParityFixSet 3 7 (by decide) (by decide) k).card = 2) ∧
    (∀ k : ℕ, 4 ≤ k → (affParityFixSet 3 5 (by decide) (by decide) k).card = 8) ∧
    (∀ n m : ℕ, 3 ≤ n → (hlt : 8 * m + 5 < 2 ^ n) →
      |((collatzParityPerm n ⟨8 * m + 5, hlt⟩).val : ℤ) -
        ((collatzParityPerm n ⟨8 * m + 4, by omega⟩).val : ℤ)| = 3) ∧
    Filter.Tendsto (fun n => monnaReal n (2 ^ (n - 1)) - monnaReal n (2 ^ (n - 1) - 1))
      Filter.atTop (nhds (1 / 6 : ℝ)) ∧
    Filter.Tendsto (fun n => monnaReal n (2 ^ (n - 2)) - monnaReal n (2 ^ (n - 2) - 1))
      Filter.atTop (nhds (1 / 12 : ℝ)) ∧
    Filter.Tendsto monnaTV Filter.atTop Filter.atTop :=
  ⟨fun _ hn => collatzParityPerm_sign_neg_one hn,
   fun k => ⟨matthewsLupei3_conjPerm_sign_one k,
     matthewsWattsContractive3_conjPerm_sign_one k, mwSingleNeg3_conjPerm_sign k⟩,
   fun k => ⟨PadicIsomGroup_two_card k, Sylow3IsomGroup_card k⟩,
   padicPhi_fixedPoints_infinite,
   fun _ hk => affParityFixSet_three_three_and_seven_card hk,
   fun _ hk => affParityFixSet_three_five_card hk,
   fun _ _ hn hlt => (collatzParityPerm_twin_diff_three hn hlt).2,
   monnaPhi_exact_jumps.2.2.1,
   monnaPhi_exact_jumps.2.2.2.2.2,
   monnaTV_tendsto_atTop⟩

end
