module

public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Data.Set.Countable
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mahler `Z`-Numbers, `3/2` Parity Permutations, `F_5` Automaton Bounds,
# & General Flatto–Lagarias–Pollington Fractional-Part Spread

Self-contained Lean 4 formalization on strictly standard foundations
(`{propext, Classical.choice, Quot.sound}`):

1. **§1 — Collatz-Dual Mahler Map `M(g) = ⌈3 g / 2⌉`, `2`-Adic Bijection, Even Sign,
   & General `q`-Adic Injectivity**:
   - Exact shift formula `mahlerIter k (x + 2^k * t) = mahlerIter k x + 3^k * t`, exact
     bitwise-complement symmetry `mahlerParityCode k (2^k - 1 - x) = 2^k - 1 - mahlerParityCode k x`,
     and `2`-adic parity bijection `mahlerParityPerm k : Equiv.Perm (Fin (2^k))`.
   - **Universal Even Sign Theorem** (`mahlerParityPerm_sign_one`):
     `Equiv.Perm.sign (mahlerParityPerm k) = 1` for EVERY `k : ℕ`, proved via fixed-point-free
     complement pairing on `{x < 2^k | mahlerIter k x % 2 = 1}`.
   - **General `q`-Adic Orbit & Word Injectivity** (`genMahlerOrbit_word_injective`,
     `genMahlerWord_injective`) for all coprime `p, q` and arbitrary digit-dependent carry rules.
2. **§2 — Mahler (1968) `Z`-Numbers: Base-`3/2` Telescoping, Uniqueness, Countability,
   & Minimal Forbidden Words `F_5`**:
   - Exact finite telescoping identity for `Int.fract (ξ * (3/2)^n)`, uniqueness of a `Z`-number
     given its floor `⌊ξ⌋`, countability of `{ξ : ℝ | IsMahlerZNumber ξ}`, positivity `1 ≤ ⌊ξ⌋`,
     and elimination of all five minimal forbidden parity words
     `F_5 = {11, 10101, 101001, 1010001, 10100001}`.
3. **§3 — Pure-`ℕ` `8`-State DFA Counting Bound `Z(X) ≤ 1582 · X^{587/1000}`
   & Explicit Small-Floor Elimination**:
   - `11`-free Fibonacci counting bound (`Z(X) ≤ C · X^{7/10}`).
   - `8`-state `F_5`-avoiding DFA with pure-`ℕ` Perron–Frobenius sub-eigenvector certificates
     for both `301/200` (`Z(X) ≤ C · X^{59/100}`) and `1502/1000`
     (`Z(X) ≤ 1582 · X^{587/1000}`, smashing Mahler's `0.70` bound).
   - Explicit kernel-verified elimination of all `⌊ξ⌋ ∈ [1, 1000]`.
4. **§4 — General Flatto–Lagarias–Pollington (1995) Theorem & Strict `p < q^2` Upgrade**:
   - **`flp_range_ge_inv_p`**: `1 / p ≤ b - a` for every coprime `p > q ≥ 2`, `ξ > 0`, and
     every interval `[a, b]` containing `{fract (ξ * (p/q)^n) | n : ℕ}` (plus eventual version
     `flp_eventually_range_ge_inv_p`).
   - **`flp_range_gt_inv_p_of_lt_sq`**: strict `1 / p < b - a` for EVERY coprime `p > q ≥ 2`
     with `p < q^2` (in particular strict `1 / 3 < b - a` for `3/2`), proved via `|W_k| ≤ k + 1`
     and §1's `q`-adic word injectivity.
-/

@[expose] public section

open scoped BigOperators Classical

/-!
## §1. Collatz-Dual Mahler Map `M(g) = ⌈3 g / 2⌉`, Even Sign Theorem, & General `q`-Adic Injectivity
-/

section MahlerMapAndSign

/-- The Collatz-dual Mahler step `M(g) = ⌈3 g / 2⌉`: `3 g / 2` if `g` is even,
and `(3 g + 1) / 2` if `g` is odd. -/
def mahlerStep (g : ℕ) : ℕ :=
  if g % 2 = 0 then 3 * g / 2 else (3 * g + 1) / 2

/-- The `k`-th iterate of `mahlerStep`. -/
def mahlerIter (k g : ℕ) : ℕ :=
  mahlerStep^[k] g

/-- The length-`k` LSB parity code `∑_{j < k} (mahlerIter j g % 2) * 2^j`. -/
def mahlerParityCode (k g : ℕ) : ℕ :=
  ∑ j ∈ Finset.range k, (mahlerIter j g % 2) * 2 ^ j

theorem mahlerStep_mul_two (g : ℕ) : 2 * mahlerStep g = 3 * g + g % 2 := by
  unfold mahlerStep
  split_ifs with h <;> omega

theorem mahlerStep_zero : mahlerStep 0 = 0 := by
  simp [mahlerStep]

theorem mahlerIter_zero (g : ℕ) : mahlerIter 0 g = g := rfl

theorem mahlerIter_succ (k g : ℕ) : mahlerIter (k + 1) g = mahlerStep (mahlerIter k g) := by
  simp [mahlerIter, Function.iterate_succ_apply']

theorem mahlerIter_succ' (k g : ℕ) : mahlerIter (k + 1) g = mahlerIter k (mahlerStep g) := by
  simp [mahlerIter, Function.iterate_succ_apply]

theorem mahlerIter_add (a b g : ℕ) : mahlerIter (a + b) g = mahlerIter a (mahlerIter b g) := by
  simp [mahlerIter, Function.iterate_add_apply]

theorem mahlerIter_of_zero (k : ℕ) : mahlerIter k 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [mahlerIter_succ, ih, mahlerStep_zero]

theorem mahlerStep_add_two_mul (x t : ℕ) :
    mahlerStep (x + 2 * t) = mahlerStep x + 3 * t := by
  have h1 := mahlerStep_mul_two (x + 2 * t)
  have h2 := mahlerStep_mul_two x
  have hmod : (x + 2 * t) % 2 = x % 2 := by omega
  omega

/-- Exact unconditional shift identity for `mahlerIter`: shifting input by `2^k * t` shifts the
`k`-th iterate by `3^k * t`. -/
theorem mahlerIter_add_pow_two_mul (k x t : ℕ) :
    mahlerIter k (x + 2 ^ k * t) = mahlerIter k x + 3 ^ k * t := by
  induction k generalizing x t with
  | zero => simp [mahlerIter]
  | succ k ih =>
    rw [mahlerIter_succ', mahlerIter_succ']
    have hrewrite : x + 2 ^ (k + 1) * t = x + 2 * (2 ^ k * t) := by ring
    rw [hrewrite, mahlerStep_add_two_mul]
    have hrewrite2 : mahlerStep x + 3 * (2 ^ k * t) = mahlerStep x + 2 ^ k * (3 * t) := by ring
    rw [hrewrite2, ih]
    ring

theorem mahlerParityCode_zero (g : ℕ) : mahlerParityCode 0 g = 0 := by
  simp [mahlerParityCode]

theorem mahlerParityCode_succ (k g : ℕ) :
    mahlerParityCode (k + 1) g = mahlerParityCode k g + (mahlerIter k g % 2) * 2 ^ k := by
  simp [mahlerParityCode, Finset.sum_range_succ]

theorem mahlerParityCode_add_pow_two_mul (k x t : ℕ) :
    mahlerParityCode k (x + 2 ^ k * t) = mahlerParityCode k x := by
  unfold mahlerParityCode
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjk : j < k := Finset.mem_range.mp hj
  have hpow : 2 ^ k = 2 ^ j * 2 ^ (k - j) := by
    rw [← pow_add, Nat.add_sub_of_le (le_of_lt hjk)]
  rw [hpow, mul_assoc, mahlerIter_add_pow_two_mul]
  have heven : 2 ∣ 2 ^ (k - j) := dvd_pow_self 2 (by omega)
  obtain ⟨m, hm⟩ := heven
  rw [hm]
  have hmul2 : 3 ^ j * (2 * m * t) = 2 * (3 ^ j * m * t) := by ring
  rw [hmul2]
  have : (mahlerIter j x + 2 * (3 ^ j * m * t)) % 2 = mahlerIter j x % 2 := by omega
  rw [this]

theorem mahlerParityCode_mod (k x : ℕ) :
    mahlerParityCode k (x % 2 ^ k) = mahlerParityCode k x := by
  conv_rhs => rw [← Nat.mod_add_div x (2 ^ k)]
  exact (mahlerParityCode_add_pow_two_mul k (x % 2 ^ k) (x / 2 ^ k)).symm

theorem mahlerParityCode_lt (k x : ℕ) : mahlerParityCode k x < 2 ^ k := by
  induction k with
  | zero => simp [mahlerParityCode]
  | succ k ih =>
    rw [mahlerParityCode_succ, pow_succ]
    have hbit : mahlerIter k x % 2 ≤ 1 := by omega
    nlinarith

/-- Exact bitwise-complement sum identity: for `j ≤ k` and `x < 2^k`,
`mahlerIter j x + mahlerIter j (2^k - 1 - x) = 3^j * 2^(k - j) - 1`. -/
theorem mahlerIter_complement_sum (k j x : ℕ) (hjk : j ≤ k) (hx : x < 2 ^ k) :
    mahlerIter j x + mahlerIter j (2 ^ k - 1 - x) = 3 ^ j * 2 ^ (k - j) - 1 := by
  induction j with
  | zero =>
    simp only [mahlerIter_zero, pow_zero, one_mul, Nat.sub_zero]
    omega
  | succ j ih =>
    have hj : j ≤ k := by omega
    have hih := ih hj
    have h1 := mahlerStep_mul_two (mahlerIter j x)
    have h2 := mahlerStep_mul_two (mahlerIter j (2 ^ k - 1 - x))
    have hpow_ge : 1 ≤ 2 ^ (k - (j + 1)) := Nat.one_le_pow _ _ (by norm_num)
    have hpow_step : 2 ^ (k - j) = 2 * 2 ^ (k - (j + 1)) := by
      have : k - j = (k - (j + 1)) + 1 := by omega
      rw [this, pow_succ]
      ring
    have h3_ge : 1 ≤ 3 ^ j := Nat.one_le_pow _ _ (by norm_num)
    have h2mul : 3 ^ j * (2 * 2 ^ (k - (j + 1))) = 2 * (3 ^ j * 2 ^ (k - (j + 1))) := by ring
    have hsum_odd : (mahlerIter j x + mahlerIter j (2 ^ k - 1 - x)) % 2 = 1 := by
      rw [hih, hpow_step, h2mul]
      have hpos : 1 ≤ 3 ^ j * 2 ^ (k - (j + 1)) := by nlinarith
      omega
    have hbit_sum : mahlerIter j x % 2 + mahlerIter j (2 ^ k - 1 - x) % 2 = 1 := by omega
    rw [mahlerIter_succ, mahlerIter_succ]
    have hprod_eq : 3 ^ (j + 1) * 2 ^ (k - (j + 1)) = 3 * (3 ^ j * 2 ^ (k - (j + 1))) := by
      rw [pow_succ]; ring
    have hpos1 : 1 ≤ 3 ^ j * 2 ^ (k - (j + 1)) := by nlinarith
    have hpos2 : 1 ≤ 3 ^ (j + 1) * 2 ^ (k - (j + 1)) := by nlinarith
    rw [hpow_step, h2mul] at hih
    omega

/-- Exact bitwise-complement symmetry of `mahlerParityCode` on `[0, 2^k)`. -/
theorem mahlerParityCode_complement (k x : ℕ) (hx : x < 2 ^ k) :
    mahlerParityCode k (2 ^ k - 1 - x) = 2 ^ k - 1 - mahlerParityCode k x := by
  have hsum : mahlerParityCode k x + mahlerParityCode k (2 ^ k - 1 - x) = 2 ^ k - 1 := by
    unfold mahlerParityCode
    rw [← Finset.sum_add_distrib]
    have hterm : ∀ j ∈ Finset.range k,
        (mahlerIter j x % 2) * 2 ^ j + (mahlerIter j (2 ^ k - 1 - x) % 2) * 2 ^ j = 2 ^ j := by
      intro j hj
      have hjk : j < k := Finset.mem_range.mp hj
      have hcomp := mahlerIter_complement_sum k j x (le_of_lt hjk) hx
      have hpow_step : 2 ^ (k - j) = 2 * 2 ^ (k - (j + 1)) := by
        have : k - j = (k - (j + 1)) + 1 := by omega
        rw [this, pow_succ]; ring
      have h2mul : 3 ^ j * (2 * 2 ^ (k - (j + 1))) = 2 * (3 ^ j * 2 ^ (k - (j + 1))) := by ring
      have hpos : 1 ≤ 3 ^ j * 2 ^ (k - (j + 1)) :=
        Nat.mul_pos (pow_pos (by norm_num) j) (pow_pos (by norm_num) _)
      have hbits : mahlerIter j x % 2 + mahlerIter j (2 ^ k - 1 - x) % 2 = 1 := by
        rw [hpow_step, h2mul] at hcomp; omega
      calc (mahlerIter j x % 2) * 2 ^ j + (mahlerIter j (2 ^ k - 1 - x) % 2) * 2 ^ j
          = (mahlerIter j x % 2 + mahlerIter j (2 ^ k - 1 - x) % 2) * 2 ^ j := by ring
        _ = 1 * 2 ^ j := by rw [hbits]
        _ = 2 ^ j := one_mul _
    rw [Finset.sum_congr rfl hterm]
    have hgeom : ∀ m : ℕ, ∑ j ∈ Finset.range m, 2 ^ j = 2 ^ m - 1 := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [Finset.sum_range_succ, ihm, pow_succ]
        have : 1 ≤ 2 ^ m := Nat.one_le_pow _ _ (by norm_num)
        omega
    exact hgeom k
  have hlt := mahlerParityCode_lt k x
  omega

/-- General `q`-adic telescoping difference identity for any two integer orbits sharing
length-`k` `mod q` digit words under a digit-dependent linear carry rule. -/
theorem genMahlerOrbit_sub_mul (p q : ℕ) (c : ℤ → ℤ) (u v : ℕ → ℤ) (k : ℕ)
    (hu : ∀ j < k, (q : ℤ) * u (j + 1) = (p : ℤ) * u j + c (u j % (q : ℤ)))
    (hv : ∀ j < k, (q : ℤ) * v (j + 1) = (p : ℤ) * v j + c (v j % (q : ℤ)))
    (hword : ∀ j < k, u j % (q : ℤ) = v j % (q : ℤ)) :
    (q : ℤ) ^ k * (u k - v k) = (p : ℤ) ^ k * (u 0 - v 0) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have ih' := ih
      (fun j hj => hu j (Nat.lt_succ_of_lt hj))
      (fun j hj => hv j (Nat.lt_succ_of_lt hj))
      (fun j hj => hword j (Nat.lt_succ_of_lt hj))
    have huk := hu k (Nat.lt_succ_self k)
    have hvk := hv k (Nat.lt_succ_self k)
    have hwk := hword k (Nat.lt_succ_self k)
    have hstep : (q : ℤ) * (u (k + 1) - v (k + 1)) = (p : ℤ) * (u k - v k) := by
      rw [hwk] at huk
      linarith
    calc (q : ℤ) ^ (k + 1) * (u (k + 1) - v (k + 1))
        = (q : ℤ) ^ k * ((q : ℤ) * (u (k + 1) - v (k + 1))) := by rw [pow_succ]; ring
      _ = (q : ℤ) ^ k * ((p : ℤ) * (u k - v k)) := by rw [hstep]
      _ = (p : ℤ) * ((q : ℤ) ^ k * (u k - v k)) := by ring
      _ = (p : ℤ) * ((p : ℤ) ^ k * (u 0 - v 0)) := by rw [ih']
      _ = (p : ℤ) ^ (k + 1) * (u 0 - v 0) := by rw [pow_succ]; ring

/-- General `q`-adic divisibility: two integer orbits sharing length-`k` `mod q` words under
a digit-dependent carry rule with `Nat.Coprime p q` satisfy `q^k ∣ (u 0 - v 0)`. -/
theorem genMahlerOrbit_word_dvd (p q : ℕ) (hcop : Nat.Coprime p q)
    (c : ℤ → ℤ) (u v : ℕ → ℤ) (k : ℕ)
    (hu : ∀ j < k, (q : ℤ) * u (j + 1) = (p : ℤ) * u j + c (u j % (q : ℤ)))
    (hv : ∀ j < k, (q : ℤ) * v (j + 1) = (p : ℤ) * v j + c (v j % (q : ℤ)))
    (hword : ∀ j < k, u j % (q : ℤ) = v j % (q : ℤ)) :
    ((q : ℤ) ^ k) ∣ (u 0 - v 0) := by
  have heq := genMahlerOrbit_sub_mul p q c u v k hu hv hword
  have hdvd : ((q : ℤ) ^ k) ∣ (p : ℤ) ^ k * (u 0 - v 0) := ⟨u k - v k, heq.symm⟩
  have hcopk : IsCoprime ((q : ℤ) ^ k) ((p : ℤ) ^ k) := by
    have hnat : Nat.Coprime (q ^ k) (p ^ k) := (hcop.symm).pow k k
    exact_mod_cast hnat.isCoprime
  exact hcopk.dvd_of_dvd_mul_left hdvd

/-- General `q`-adic orbit injectivity on `[0, q^k)`: distinct starting values in `[0, q^k)`
produce distinct length-`k` `mod q` digit words for any coprime `p, q` and carry rule `c`. -/
theorem genMahlerOrbit_word_injective (p q : ℕ) (hcop : Nat.Coprime p q)
    (c : ℤ → ℤ) (u v : ℕ → ℤ) (k : ℕ)
    (hu : ∀ j < k, (q : ℤ) * u (j + 1) = (p : ℤ) * u j + c (u j % (q : ℤ)))
    (hv : ∀ j < k, (q : ℤ) * v (j + 1) = (p : ℤ) * v j + c (v j % (q : ℤ)))
    (hu0 : 0 ≤ u 0 ∧ u 0 < (q : ℤ) ^ k)
    (hv0 : 0 ≤ v 0 ∧ v 0 < (q : ℤ) ^ k)
    (hword : ∀ j < k, u j % (q : ℤ) = v j % (q : ℤ)) :
    u 0 = v 0 := by
  obtain ⟨m, hm⟩ := genMahlerOrbit_word_dvd p q hcop c u v k hu hv hword
  have hlt1 : u 0 - v 0 < (q : ℤ) ^ k := by linarith
  have hlt2 : -((q : ℤ) ^ k) < u 0 - v 0 := by linarith
  have hqpos : (0 : ℤ) < (q : ℤ) ^ k := by linarith
  have hm0 : m = 0 := by nlinarith
  rw [hm0, mul_zero] at hm
  linarith

/-- General `q`-adic word injectivity for any iterated integer map `step : ℤ → ℤ` satisfying
`q * step g = p * g + c (g % q)` with `Nat.Coprime p q`. -/
theorem genMahlerWord_injective (p q : ℕ) (hcop : Nat.Coprime p q)
    (step c : ℤ → ℤ) (hstep : ∀ g : ℤ, (q : ℤ) * step g = (p : ℤ) * g + c (g % (q : ℤ)))
    (k : ℕ) (g₁ g₂ : ℤ)
    (h1 : 0 ≤ g₁ ∧ g₁ < (q : ℤ) ^ k) (h2 : 0 ≤ g₂ ∧ g₂ < (q : ℤ) ^ k)
    (hword : ∀ j < k, (step^[j] g₁) % (q : ℤ) = (step^[j] g₂) % (q : ℤ)) :
    g₁ = g₂ :=
  genMahlerOrbit_word_injective p q hcop c (fun j => step^[j] g₁) (fun j => step^[j] g₂) k
    (fun j _ => by simp only [Function.iterate_succ_apply']; exact hstep _)
    (fun j _ => by simp only [Function.iterate_succ_apply']; exact hstep _)
    h1 h2 hword

/-- Injectivity of `mahlerParityCode k` on `[0, 2^k)`. -/
theorem mahlerParityCode_injective_on_lt (k x y : ℕ) (hx : x < 2 ^ k) (hy : y < 2 ^ k)
    (heq : mahlerParityCode k x = mahlerParityCode k y) : x = y := by
  have hbits : ∀ m a b,
      mahlerParityCode m a = mahlerParityCode m b →
      ∀ j < m, mahlerIter j a % 2 = mahlerIter j b % 2 := by
    intro m
    induction m with
    | zero => intro a b _ j hj; omega
    | succ m ihm =>
      intro a b hcode
      rw [mahlerParityCode_succ, mahlerParityCode_succ] at hcode
      have hlt_a := mahlerParityCode_lt m a
      have hlt_b := mahlerParityCode_lt m b
      have hba : mahlerIter m a % 2 ≤ 1 := by omega
      have hbb : mahlerIter m b % 2 ≤ 1 := by omega
      have htop : mahlerIter m a % 2 = mahlerIter m b % 2 := by nlinarith
      have hlow : mahlerParityCode m a = mahlerParityCode m b := by nlinarith
      intro j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
      · exact ihm a b hlow j hlt
      · exact htop
  have hword_nat : ∀ j < k, mahlerIter j x % 2 = mahlerIter j y % 2 := hbits k x y heq
  have hcop : Nat.Coprime 3 2 := by decide
  have hint : (x : ℤ) = (y : ℤ) :=
    genMahlerOrbit_word_injective 3 2 hcop (fun r => r)
      (fun j => (mahlerIter j x : ℤ)) (fun j => (mahlerIter j y : ℤ)) k
      (fun j _ => by
        rw [mahlerIter_succ]
        have h := mahlerStep_mul_two (mahlerIter j x)
        exact_mod_cast h)
      (fun j _ => by
        rw [mahlerIter_succ]
        have h := mahlerStep_mul_two (mahlerIter j y)
        exact_mod_cast h)
      ⟨Nat.cast_nonneg x, by exact_mod_cast hx⟩
      ⟨Nat.cast_nonneg y, by exact_mod_cast hy⟩
      (fun j hj => by exact_mod_cast hword_nat j hj)
  exact_mod_cast hint

/-- The finite-level `2`-adic parity permutation `mahlerParityPerm k` on `Fin (2^k)`. -/
noncomputable def mahlerParityPerm (k : ℕ) : Equiv.Perm (Fin (2 ^ k)) :=
  Equiv.ofBijective (fun x : Fin (2 ^ k) => ⟨mahlerParityCode k x.val, mahlerParityCode_lt k x.val⟩)
    (Finite.injective_iff_bijective.mp fun x y h => by
      apply Fin.ext
      exact mahlerParityCode_injective_on_lt k x.val y.val x.isLt y.isLt (congrArg Fin.val h))

theorem mahlerParityPerm_val (k : ℕ) (x : Fin (2 ^ k)) :
    (mahlerParityPerm k x).val = mahlerParityCode k x.val := rfl

theorem mahlerParityPerm_bijective (k : ℕ) : Function.Bijective (mahlerParityPerm k) :=
  (mahlerParityPerm k).bijective

theorem mahlerParityPerm_fix_zero (k : ℕ) :
    mahlerParityPerm k ⟨0, pow_pos (by norm_num) k⟩ = ⟨0, pow_pos (by norm_num) k⟩ := by
  apply Fin.ext
  change mahlerParityCode k 0 = 0
  unfold mahlerParityCode
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [mahlerIter_of_zero]
  simp

theorem mahlerParityPerm_fix_max (k : ℕ) :
    mahlerParityPerm k ⟨2 ^ k - 1, Nat.sub_lt (pow_pos (by norm_num) k) (by norm_num)⟩ =
      ⟨2 ^ k - 1, Nat.sub_lt (pow_pos (by norm_num) k) (by norm_num)⟩ := by
  apply Fin.ext
  change mahlerParityCode k (2 ^ k - 1) = 2 ^ k - 1
  have hcomp := mahlerParityCode_complement k 0 (pow_pos (by norm_num) k)
  have h0 : mahlerParityCode k 0 = 0 := by
    unfold mahlerParityCode
    exact Finset.sum_eq_zero fun j _ => by rw [mahlerIter_of_zero]; simp
  simpa [h0] using hcomp

private def lowMod (k : ℕ) (z : Fin (2 ^ (k + 1))) : Fin (2 ^ k) :=
  ⟨z.val % 2 ^ k, Nat.mod_lt _ (pow_pos (by norm_num) k)⟩

private lemma div_pow_two_lt_two (k : ℕ) (z : Fin (2 ^ (k + 1))) : z.val / 2 ^ k < 2 := by
  have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := pow_succ 2 k
  exact Nat.div_lt_of_lt_mul (by linarith [z.isLt])

private def mahlerLiftFun (k : ℕ) (σ : Equiv.Perm (Fin (2 ^ k))) (z : Fin (2 ^ (k + 1))) :
    Fin (2 ^ (k + 1)) :=
  ⟨(σ (lowMod k z)).val + (z.val / 2 ^ k) * 2 ^ k, by
    have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := pow_succ 2 k
    have hσ := (σ (lowMod k z)).isLt
    have hq : z.val / 2 ^ k ≤ 1 := Nat.lt_succ_iff.mp (div_pow_two_lt_two k z)
    nlinarith⟩

private def mahlerLiftPerm (k : ℕ) (σ : Equiv.Perm (Fin (2 ^ k))) :
    Equiv.Perm (Fin (2 ^ (k + 1))) where
  toFun := mahlerLiftFun k σ
  invFun := mahlerLiftFun k σ.symm
  left_inv z := by
    apply Fin.ext
    simp only [mahlerLiftFun]
    have hpos : 0 < 2 ^ k := pow_pos (by norm_num) k
    have hσ := (σ (lowMod k z)).isLt
    have hmod : ((σ (lowMod k z)).val + z.val / 2 ^ k * 2 ^ k) % 2 ^ k = (σ (lowMod k z)).val := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hσ]
    have hdiv : ((σ (lowMod k z)).val + z.val / 2 ^ k * 2 ^ k) / 2 ^ k = z.val / 2 ^ k := by
      rw [Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hσ, zero_add]
    have hfin : lowMod k (mahlerLiftFun k σ z) = σ (lowMod k z) := Fin.ext hmod
    change (σ.symm (lowMod k (mahlerLiftFun k σ z))).val +
        (mahlerLiftFun k σ z).val / 2 ^ k * 2 ^ k = z.val
    rw [hfin, Equiv.symm_apply_apply]
    change (lowMod k z).val + ((σ (lowMod k z)).val + z.val / 2 ^ k * 2 ^ k) / 2 ^ k * 2 ^ k = z.val
    rw [hdiv]
    change z.val % 2 ^ k + z.val / 2 ^ k * 2 ^ k = z.val
    have := Nat.mod_add_div z.val (2 ^ k)
    linarith
  right_inv z := by
    apply Fin.ext
    simp only [mahlerLiftFun]
    have hpos : 0 < 2 ^ k := pow_pos (by norm_num) k
    have hσ := (σ.symm (lowMod k z)).isLt
    have hmod : ((σ.symm (lowMod k z)).val + z.val / 2 ^ k * 2 ^ k) % 2 ^ k =
        (σ.symm (lowMod k z)).val := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hσ]
    have hdiv : ((σ.symm (lowMod k z)).val + z.val / 2 ^ k * 2 ^ k) / 2 ^ k = z.val / 2 ^ k := by
      rw [Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hσ, zero_add]
    have hfin : lowMod k (mahlerLiftFun k σ.symm z) = σ.symm (lowMod k z) := Fin.ext hmod
    change (σ (lowMod k (mahlerLiftFun k σ.symm z))).val +
        (mahlerLiftFun k σ.symm z).val / 2 ^ k * 2 ^ k = z.val
    rw [hfin, Equiv.apply_symm_apply]
    change (lowMod k z).val +
        ((σ.symm (lowMod k z)).val + z.val / 2 ^ k * 2 ^ k) / 2 ^ k * 2 ^ k = z.val
    rw [hdiv]
    change z.val % 2 ^ k + z.val / 2 ^ k * 2 ^ k = z.val
    have := Nat.mod_add_div z.val (2 ^ k)
    linarith

private lemma mahlerLiftPerm_mul (k : ℕ) (σ τ : Equiv.Perm (Fin (2 ^ k))) :
    mahlerLiftPerm k (σ * τ) = mahlerLiftPerm k σ * mahlerLiftPerm k τ := by
  ext z
  change (mahlerLiftFun k (σ * τ) z).val = (mahlerLiftFun k σ (mahlerLiftFun k τ z)).val
  have hpos : 0 < 2 ^ k := pow_pos (by norm_num) k
  have hτ := (τ (lowMod k z)).isLt
  have hmod : ((τ (lowMod k z)).val + z.val / 2 ^ k * 2 ^ k) % 2 ^ k = (τ (lowMod k z)).val := by
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hτ]
  have hdiv : ((τ (lowMod k z)).val + z.val / 2 ^ k * 2 ^ k) / 2 ^ k = z.val / 2 ^ k := by
    rw [Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hτ, zero_add]
  have hfin : lowMod k (mahlerLiftFun k τ z) = τ (lowMod k z) := Fin.ext hmod
  simp only [mahlerLiftFun, Equiv.Perm.coe_mul, Function.comp_apply]
  change (σ (τ (lowMod k z))).val + z.val / 2 ^ k * 2 ^ k =
    (σ (lowMod k (mahlerLiftFun k τ z))).val + (mahlerLiftFun k τ z).val / 2 ^ k * 2 ^ k
  rw [hfin]
  change (σ (τ (lowMod k z))).val + z.val / 2 ^ k * 2 ^ k =
    (σ (τ (lowMod k z))).val + ((τ (lowMod k z)).val + z.val / 2 ^ k * 2 ^ k) / 2 ^ k * 2 ^ k
  rw [hdiv]

private lemma mahlerLiftPerm_one (k : ℕ) : mahlerLiftPerm k 1 = 1 := by
  ext z
  simp only [mahlerLiftPerm, mahlerLiftFun, lowMod, Equiv.coe_fn_mk, Equiv.Perm.coe_one, id_eq]
  have := Nat.mod_add_div z.val (2 ^ k)
  linarith

private lemma mahlerLiftPerm_sign (k : ℕ) (σ : Equiv.Perm (Fin (2 ^ k))) :
    Equiv.Perm.sign (mahlerLiftPerm k σ) = 1 := by
  induction σ using Equiv.Perm.swap_induction_on with
  | one =>
    rw [mahlerLiftPerm_one, map_one]
  | swap_mul f a b hab ih =>
    rw [mahlerLiftPerm_mul, map_mul, ih, mul_one]
    have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := pow_succ 2 k
    let a0 : Fin (2 ^ (k + 1)) := ⟨a.val, by have := a.isLt; omega⟩
    let b0 : Fin (2 ^ (k + 1)) := ⟨b.val, by have := b.isLt; omega⟩
    let a1 : Fin (2 ^ (k + 1)) := ⟨a.val + 2 ^ k, by have := a.isLt; omega⟩
    let b1 : Fin (2 ^ (k + 1)) := ⟨b.val + 2 ^ k, by have := b.isLt; omega⟩
    have hEq : mahlerLiftPerm k (Equiv.swap a b) = Equiv.swap a0 b0 * Equiv.swap a1 b1 := by
      ext z
      simp only [mahlerLiftPerm, mahlerLiftFun, Equiv.coe_fn_mk, Equiv.Perm.coe_mul,
        Function.comp_apply]
      have hqlt : z.val / 2 ^ k < 2 := div_pow_two_lt_two k z
      have hq : z.val / 2 ^ k = 0 ∨ z.val / 2 ^ k = 1 := by
        have := Nat.zero_le (z.val / 2 ^ k); omega
      have hdecomp : z.val = (lowMod k z).val + (z.val / 2 ^ k) * 2 ^ k := by
        change z.val = z.val % 2 ^ k + z.val / 2 ^ k * 2 ^ k
        have := Nat.mod_add_div z.val (2 ^ k); linarith
      set r := lowMod k z
      rcases hq with hq0 | hq1
      · have hz_eq : z.val = r.val := by rw [hdecomp, hq0]; simp
        have hne_a1 : z ≠ a1 := fun h => by
          have := congrArg Fin.val h; simp only [a1] at this; have := r.isLt; omega
        have hne_b1 : z ≠ b1 := fun h => by
          have := congrArg Fin.val h; simp only [b1] at this; have := r.isLt; omega
        rw [Equiv.swap_apply_of_ne_of_ne hne_a1 hne_b1, hq0, zero_mul, add_zero]
        by_cases hra : r = a
        · have hza : z = a0 := Fin.ext (by rw [hz_eq, hra])
          rw [hra, Equiv.swap_apply_left, hza, Equiv.swap_apply_left]
        · by_cases hrb : r = b
          · have hzb : z = b0 := Fin.ext (by rw [hz_eq, hrb])
            rw [hrb, Equiv.swap_apply_right, hzb, Equiv.swap_apply_right]
          · have hne_a0 : z ≠ a0 := fun h => hra (Fin.ext (by
              have := congrArg Fin.val h; simp only [a0] at this; omega))
            have hne_b0 : z ≠ b0 := fun h => hrb (Fin.ext (by
              have := congrArg Fin.val h; simp only [b0] at this; omega))
            rw [Equiv.swap_apply_of_ne_of_ne hra hrb,
              Equiv.swap_apply_of_ne_of_ne hne_a0 hne_b0, hz_eq]
      · have hz_eq : z.val = r.val + 2 ^ k := by rw [hdecomp, hq1]; simp
        rw [hq1, one_mul]
        by_cases hra : r = a
        · have hza : z = a1 := Fin.ext (by rw [hz_eq, hra])
          have hne_a0 : b1 ≠ a0 := fun h => by
            have := congrArg Fin.val h; simp only [b1, a0] at this; have := a.isLt; omega
          have hne_b0 : b1 ≠ b0 := fun h => by
            have := congrArg Fin.val h; simp only [b1, b0] at this; have := b.isLt; omega
          rw [hra, Equiv.swap_apply_left, hza, Equiv.swap_apply_left,
            Equiv.swap_apply_of_ne_of_ne hne_a0 hne_b0]
        · by_cases hrb : r = b
          · have hzb : z = b1 := Fin.ext (by rw [hz_eq, hrb])
            have hne_a0 : a1 ≠ a0 := fun h => by
              have := congrArg Fin.val h; simp only [a1, a0] at this; have := a.isLt; omega
            have hne_b0 : a1 ≠ b0 := fun h => by
              have := congrArg Fin.val h; simp only [a1, b0] at this; have := b.isLt; omega
            rw [hrb, Equiv.swap_apply_right, hzb, Equiv.swap_apply_right,
              Equiv.swap_apply_of_ne_of_ne hne_a0 hne_b0]
          · have hne_a1 : z ≠ a1 := fun h => hra (Fin.ext (by
              have := congrArg Fin.val h; simp only [a1] at this; omega))
            have hne_b1 : z ≠ b1 := fun h => hrb (Fin.ext (by
              have := congrArg Fin.val h; simp only [b1] at this; omega))
            have hne_a0 : z ≠ a0 := fun h => by
              have := congrArg Fin.val h; simp only [a0] at this; have := a.isLt; omega
            have hne_b0 : z ≠ b0 := fun h => by
              have := congrArg Fin.val h; simp only [b0] at this; have := b.isLt; omega
            rw [Equiv.swap_apply_of_ne_of_ne hra hrb,
              Equiv.swap_apply_of_ne_of_ne hne_a1 hne_b1,
              Equiv.swap_apply_of_ne_of_ne hne_a0 hne_b0, hz_eq]
    rw [hEq, map_mul]
    have hne0 : a0 ≠ b0 := fun h => hab (Fin.ext (by simpa [a0, b0] using congrArg Fin.val h))
    have hne1 : a1 ≠ b1 := fun h => hab (Fin.ext (by
      have := congrArg Fin.val h; simp only [a1, b1] at this; omega))
    rw [Equiv.Perm.sign_swap hne0, Equiv.Perm.sign_swap hne1]
    rfl

private def mahlerFiberSwapFun (k : ℕ) (S : Finset (Fin (2 ^ k))) (z : Fin (2 ^ (k + 1))) :
    Fin (2 ^ (k + 1)) :=
  if lowMod k z ∈ S then
    ⟨(lowMod k z).val + (1 - z.val / 2 ^ k) * 2 ^ k, by
      have hr := (lowMod k z).isLt
      have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := pow_succ 2 k
      have h1 : 1 - z.val / 2 ^ k ≤ 1 := Nat.sub_le _ _
      nlinarith⟩
  else z

private lemma mahlerFiberSwapFun_involutive (k : ℕ) (S : Finset (Fin (2 ^ k))) :
    Function.Involutive (mahlerFiberSwapFun k S) := by
  intro z
  apply Fin.ext
  have hpos : 0 < 2 ^ k := pow_pos (by norm_num) k
  have hq : z.val / 2 ^ k ≤ 1 := Nat.lt_succ_iff.mp (div_pow_two_lt_two k z)
  by_cases hS : lowMod k z ∈ S
  · have h1 : mahlerFiberSwapFun k S z =
        ⟨(lowMod k z).val + (1 - z.val / 2 ^ k) * 2 ^ k, by
          have hr := (lowMod k z).isLt
          have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := pow_succ 2 k
          have : 1 - z.val / 2 ^ k ≤ 1 := Nat.sub_le _ _
          nlinarith⟩ := by
      unfold mahlerFiberSwapFun; simp only [hS, ↓reduceIte]
    set w := mahlerFiberSwapFun k S z
    have hmod : w.val % 2 ^ k = (lowMod k z).val := by
      rw [h1]
      exact (Nat.add_mul_mod_self_right _ _ _).trans (Nat.mod_eq_of_lt (lowMod k z).isLt)
    have hdiv : w.val / 2 ^ k = 1 - z.val / 2 ^ k := by
      rw [h1]
      change ((lowMod k z).val + (1 - z.val / 2 ^ k) * 2 ^ k) / 2 ^ k = 1 - z.val / 2 ^ k
      rw [Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt (lowMod k z).isLt, zero_add]
    have hr' : lowMod k w = lowMod k z := Fin.ext hmod
    have hS' : lowMod k w ∈ S := by rw [hr']; exact hS
    have h2 : (mahlerFiberSwapFun k S w).val =
        (lowMod k w).val + (1 - w.val / 2 ^ k) * 2 ^ k := by
      unfold mahlerFiberSwapFun
      simp only [hS', ↓reduceIte]
    change (mahlerFiberSwapFun k S w).val = z.val
    rw [h2, hr', hdiv]
    have hflip : 1 - (1 - z.val / 2 ^ k) = z.val / 2 ^ k := by
      have hq' : z.val / 2 ^ k = 0 ∨ z.val / 2 ^ k = 1 := by
        have := Nat.zero_le (z.val / 2 ^ k); omega
      rcases hq' with h0 | h1
      · simp [h0]
      · simp [h1]
    rw [hflip]
    change z.val % 2 ^ k + z.val / 2 ^ k * 2 ^ k = z.val
    have := Nat.mod_add_div z.val (2 ^ k)
    linarith
  · have h1 : mahlerFiberSwapFun k S z = z := by
      unfold mahlerFiberSwapFun; simp only [hS, ↓reduceIte]
    rw [h1, h1]

private def mahlerFiberSwap (k : ℕ) (S : Finset (Fin (2 ^ k))) :
    Equiv.Perm (Fin (2 ^ (k + 1))) :=
  (mahlerFiberSwapFun_involutive k S).toPerm

private lemma mahlerFiberSwap_empty (k : ℕ) : mahlerFiberSwap k ∅ = 1 := by
  ext z
  simp [mahlerFiberSwap, mahlerFiberSwapFun]

private lemma mahlerFiberSwap_insert (k : ℕ) (a : Fin (2 ^ k)) (S : Finset (Fin (2 ^ k)))
    (ha : a ∉ S) :
    mahlerFiberSwap k (insert a S) =
      Equiv.swap
        (⟨a.val, by have := a.isLt; have := pow_succ 2 k; omega⟩ : Fin (2 ^ (k + 1)))
        (⟨a.val + 2 ^ k, by have := a.isLt; have := pow_succ 2 k; omega⟩ : Fin (2 ^ (k + 1))) *
      mahlerFiberSwap k S := by
  have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := pow_succ 2 k
  let a0 : Fin (2 ^ (k + 1)) := ⟨a.val, by have := a.isLt; omega⟩
  let a1 : Fin (2 ^ (k + 1)) := ⟨a.val + 2 ^ k, by have := a.isLt; omega⟩
  ext z
  change (mahlerFiberSwapFun k (insert a S) z).val =
    ((Equiv.swap a0 a1) (mahlerFiberSwapFun k S z)).val
  have hqlt : z.val / 2 ^ k < 2 := div_pow_two_lt_two k z
  have hq : z.val / 2 ^ k = 0 ∨ z.val / 2 ^ k = 1 := by
    have := Nat.zero_le (z.val / 2 ^ k); omega
  have hdecomp : z.val = (lowMod k z).val + (z.val / 2 ^ k) * 2 ^ k := by
    change z.val = z.val % 2 ^ k + z.val / 2 ^ k * 2 ^ k
    have := Nat.mod_add_div z.val (2 ^ k); linarith
  by_cases hra : lowMod k z = a
  · have hr_notin : lowMod k z ∉ S := by rw [hra]; exact ha
    have hmem : lowMod k z ∈ insert a S := by rw [hra]; exact Finset.mem_insert_self a S
    have hL : (mahlerFiberSwapFun k (insert a S) z).val =
        (lowMod k z).val + (1 - z.val / 2 ^ k) * 2 ^ k := by
      unfold mahlerFiberSwapFun
      simp only [hmem, ↓reduceIte]
    have hR : mahlerFiberSwapFun k S z = z := by
      unfold mahlerFiberSwapFun
      simp only [hr_notin, ↓reduceIte]
    rw [hL, hR]
    rcases hq with hq0 | hq1
    · have hz0 : z = a0 := Fin.ext (by
        change z.val = a.val; rw [hdecomp, hq0, hra]; simp)
      rw [hq0, hra, hz0, Equiv.swap_apply_left]
      simp [a1]
    · have hz1 : z = a1 := Fin.ext (by
        change z.val = a.val + 2 ^ k; rw [hdecomp, hq1, hra]; simp)
      rw [hq1, hra, hz1, Equiv.swap_apply_right]
      simp [a0]
  · have hmem_iff : lowMod k z ∈ insert a S ↔ lowMod k z ∈ S := by simp [hra]
    have hL : mahlerFiberSwapFun k (insert a S) z = mahlerFiberSwapFun k S z := by
      unfold mahlerFiberSwapFun
      simp only [hmem_iff]
    rw [hL]
    have hmod_swap : (mahlerFiberSwapFun k S z).val % 2 ^ k = (lowMod k z).val := by
      unfold mahlerFiberSwapFun
      by_cases hS : lowMod k z ∈ S
      · simp only [hS, ↓reduceIte]
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (lowMod k z).isLt]
      · simp only [hS, ↓reduceIte]; rfl
    have hne0 : mahlerFiberSwapFun k S z ≠ a0 := fun h => hra (Fin.ext (by
      have := congrArg (fun x : Fin (2 ^ (k + 1)) => x.val % 2 ^ k) h
      rw [hmod_swap] at this
      simpa [a0, Nat.mod_eq_of_lt a.isLt] using this))
    have hne1 : mahlerFiberSwapFun k S z ≠ a1 := fun h => hra (Fin.ext (by
      have := congrArg (fun x : Fin (2 ^ (k + 1)) => x.val % 2 ^ k) h
      rw [hmod_swap] at this
      simpa [a1, Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt] using this))
    rw [Equiv.swap_apply_of_ne_of_ne hne0 hne1]

private lemma mahlerFiberSwap_sign (k : ℕ) (S : Finset (Fin (2 ^ k))) :
    Equiv.Perm.sign (mahlerFiberSwap k S) = (-1 : ℤˣ) ^ S.card := by
  induction S using Finset.induction_on with
  | empty =>
    rw [mahlerFiberSwap_empty, map_one, Finset.card_empty, pow_zero]
  | insert a S ha ih =>
    rw [mahlerFiberSwap_insert k a S ha, map_mul, ih, Finset.card_insert_of_notMem ha,
      pow_succ (-1 : ℤˣ) S.card]
    have hne : (⟨a.val, by have := a.isLt; have := pow_succ 2 k; omega⟩ : Fin (2 ^ (k + 1))) ≠
        ⟨a.val + 2 ^ k, by have := a.isLt; have := pow_succ 2 k; omega⟩ := by
      intro h
      have hval : a.val = a.val + 2 ^ k := congrArg Fin.val h
      have hpos : 0 < 2 ^ k := pow_pos (by norm_num) k
      omega
    rw [Equiv.Perm.sign_swap hne, mul_comm]

private lemma mahlerParityPerm_succ_eq (k : ℕ) :
    mahlerParityPerm (k + 1) =
      mahlerLiftPerm k (mahlerParityPerm k) *
      mahlerFiberSwap k (Finset.univ.filter (fun x : Fin (2 ^ k) => mahlerIter k x.val % 2 = 1)) := by
  have hpos : 0 < 2 ^ k := pow_pos (by norm_num) k
  set S : Finset (Fin (2 ^ k)) :=
    Finset.univ.filter (fun x : Fin (2 ^ k) => mahlerIter k x.val % 2 = 1)
  ext z
  change mahlerParityCode (k + 1) z.val =
    (mahlerLiftFun k (mahlerParityPerm k) (mahlerFiberSwapFun k S z)).val
  have hqlt : z.val / 2 ^ k < 2 := div_pow_two_lt_two k z
  have hq : z.val / 2 ^ k = 0 ∨ z.val / 2 ^ k = 1 := by
    have := Nat.zero_le (z.val / 2 ^ k); omega
  have hdecomp : z.val = (lowMod k z).val + 2 ^ k * (z.val / 2 ^ k) := by
    change z.val = z.val % 2 ^ k + 2 ^ k * (z.val / 2 ^ k)
    have := Nat.mod_add_div z.val (2 ^ k); linarith
  have h3odd_all : ∀ n : ℕ, 3 ^ n % 2 = 1 := fun n => by
    induction n with
    | zero => rfl
    | succ m ihm => rw [pow_succ', Nat.mul_mod, ihm]
  have h3odd : 3 ^ k % 2 = 1 := h3odd_all k
  have hLHS : mahlerParityCode (k + 1) z.val =
      mahlerParityCode k (lowMod k z).val +
        ((mahlerIter k (lowMod k z).val + z.val / 2 ^ k) % 2) * 2 ^ k := by
    rw [mahlerParityCode_succ]
    have hcode : mahlerParityCode k z.val = mahlerParityCode k (lowMod k z).val :=
      (mahlerParityCode_mod k z.val).symm
    have hiter : mahlerIter k z.val =
        mahlerIter k (lowMod k z).val + 3 ^ k * (z.val / 2 ^ k) := by
      conv_lhs => rw [hdecomp]
      exact mahlerIter_add_pow_two_mul k (lowMod k z).val (z.val / 2 ^ k)
    rw [hcode, hiter]
    have hpar : (mahlerIter k (lowMod k z).val + 3 ^ k * (z.val / 2 ^ k)) % 2 =
        (mahlerIter k (lowMod k z).val + z.val / 2 ^ k) % 2 := by
      rcases hq with hq0 | hq1
      · simp [hq0]
      · simp only [hq1, mul_one]; omega
    rw [hpar]
  rw [hLHS]
  by_cases hS : lowMod k z ∈ S
  · have hodd : mahlerIter k (lowMod k z).val % 2 = 1 := (Finset.mem_filter.mp hS).2
    have hswap : mahlerFiberSwapFun k S z =
        ⟨(lowMod k z).val + (1 - z.val / 2 ^ k) * 2 ^ k, by
          have hr := (lowMod k z).isLt
          have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := pow_succ 2 k
          have : 1 - z.val / 2 ^ k ≤ 1 := Nat.sub_le _ _
          nlinarith⟩ := by
      unfold mahlerFiberSwapFun; simp only [hS, ↓reduceIte]
    have hmod : (mahlerFiberSwapFun k S z).val % 2 ^ k = (lowMod k z).val := by
      rw [hswap]
      exact (Nat.add_mul_mod_self_right _ _ _).trans (Nat.mod_eq_of_lt (lowMod k z).isLt)
    have hdiv : (mahlerFiberSwapFun k S z).val / 2 ^ k = 1 - z.val / 2 ^ k := by
      rw [hswap]
      change ((lowMod k z).val + (1 - z.val / 2 ^ k) * 2 ^ k) / 2 ^ k = 1 - z.val / 2 ^ k
      rw [Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt (lowMod k z).isLt, zero_add]
    have hr' : lowMod k (mahlerFiberSwapFun k S z) = lowMod k z := Fin.ext hmod
    dsimp only [mahlerLiftFun]
    rw [hr', hdiv, mahlerParityPerm_val]
    have htop : (mahlerIter k (lowMod k z).val + z.val / 2 ^ k) % 2 = 1 - z.val / 2 ^ k := by omega
    rw [htop]
  · have heven : mahlerIter k (lowMod k z).val % 2 = 0 := by
      have : ¬ mahlerIter k (lowMod k z).val % 2 = 1 :=
        fun h => hS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      omega
    have hswap : mahlerFiberSwapFun k S z = z := by
      unfold mahlerFiberSwapFun; simp only [hS, ↓reduceIte]
    rw [hswap]
    dsimp only [mahlerLiftFun]
    rw [mahlerParityPerm_val]
    have htop : (mahlerIter k (lowMod k z).val + z.val / 2 ^ k) % 2 = z.val / 2 ^ k := by omega
    rw [htop]

private lemma card_even_of_fpf_involution {n : ℕ} (S : Finset (Fin n)) (ι : Fin n → Fin n)
    (hinv : ∀ x, ι (ι x) = x) (hfpf : ∀ x ∈ S, ι x ≠ x) (hmem : ∀ x ∈ S, ι x ∈ S) :
    Even S.card := by
  let Slt := S.filter (fun x => x.val < (ι x).val)
  let Sgt := S.filter (fun x => ¬ x.val < (ι x).val)
  have hsplit : Slt.card + Sgt.card = S.card :=
    Finset.card_filter_add_card_filter_not (s := S) (p := fun x => x.val < (ι x).val)
  have hbij : Slt.card = Sgt.card := by
    refine Finset.card_bij (fun x _ => ι x) ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter] at hx ⊢
      refine ⟨hmem x hx.1, ?_⟩
      rw [hinv x]
      omega
    · intro x _ y _ hxy
      have := congrArg ι hxy
      simpa [hinv] using this
    · intro y hy
      rw [Finset.mem_filter] at hy
      refine ⟨ι y, ?_, hinv y⟩
      rw [Finset.mem_filter]
      refine ⟨hmem y hy.1, ?_⟩
      rw [hinv y]
      have hne : ι y ≠ y := hfpf y hy.1
      have hvalne : (ι y).val ≠ y.val := fun h => hne (Fin.ext h)
      omega
  exact ⟨Slt.card, by omega⟩

/-- **Universal Even Sign Theorem**: for EVERY `k : ℕ`, the Mahler `2`-adic parity permutation
`mahlerParityPerm k` is an EVEN permutation (`Equiv.Perm.sign (mahlerParityPerm k) = 1`). -/
theorem mahlerParityPerm_sign_one (k : ℕ) :
    Equiv.Perm.sign (mahlerParityPerm k) = 1 := by
  cases k with
  | zero =>
    have h1 : mahlerParityPerm 0 = 1 := by
      ext x
      have hx := x.isLt
      have hval := (mahlerParityPerm 0 x).isLt
      simp only [pow_zero] at hx hval
      simp only [Equiv.Perm.coe_one, id_eq]
      omega
    rw [h1, map_one]
  | succ k =>
    rw [mahlerParityPerm_succ_eq k, map_mul, mahlerLiftPerm_sign, one_mul, mahlerFiberSwap_sign]
    set S : Finset (Fin (2 ^ k)) :=
      Finset.univ.filter (fun x : Fin (2 ^ k) => mahlerIter k x.val % 2 = 1)
    have hcard_even : Even S.card := by
      cases k with
      | zero =>
        have hS0 : S = ∅ := by
          ext x
          have hx : x.val = 0 := by have := x.isLt; simp at this; omega
          simp [S, mahlerIter_zero]
        rw [hS0, Finset.card_empty]
        exact ⟨0, rfl⟩
      | succ m =>
        let ι : Fin (2 ^ (m + 1)) → Fin (2 ^ (m + 1)) :=
          fun x => ⟨2 ^ (m + 1) - 1 - x.val, by have := x.isLt; omega⟩
        refine card_even_of_fpf_involution S ι ?_ ?_ ?_
        · intro x
          apply Fin.ext
          change 2 ^ (m + 1) - 1 - (2 ^ (m + 1) - 1 - x.val) = x.val
          have := x.isLt
          omega
        · intro x _ h
          have hval : 2 ^ (m + 1) - 1 - x.val = x.val := congrArg Fin.val h
          have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
          have hpos : 1 ≤ 2 ^ m := Nat.one_le_pow _ _ (by norm_num)
          have := x.isLt
          omega
        · intro x hx
          rw [Finset.mem_filter] at hx ⊢
          refine ⟨Finset.mem_univ _, ?_⟩
          have hcomp := mahlerIter_complement_sum (m + 1) (m + 1) x.val le_rfl x.isLt
          simp only [Nat.sub_self, pow_zero, mul_one] at hcomp
          have h3odd : 3 ^ (m + 1) % 2 = 1 := by
            clear hcomp hx
            induction m + 1 with
            | zero => rfl
            | succ t iht => rw [pow_succ']; omega
          have h3pos : 1 ≤ 3 ^ (m + 1) := Nat.one_le_pow _ _ (by norm_num)
          change mahlerIter (m + 1) (2 ^ (m + 1) - 1 - x.val) % 2 = 1
          omega
    obtain ⟨m, hm⟩ := hcard_even
    rw [hm, ← two_mul, pow_mul]
    simp

end MahlerMapAndSign

/-!
## §2. Mahler (1968) `Z`-Numbers: Base-`3/2` Telescoping, Uniqueness, Countability, & Minimal Forbidden Words `F_5`
-/

section MahlerZNumbers

/-- A real number `ξ > 0` is a Mahler `Z`-number if `Int.fract (ξ * (3/2)^n) < 1/2`
for every `n : ℕ`. -/
def IsMahlerZNumber (ξ : ℝ) : Prop :=
  0 < ξ ∧ ∀ n : ℕ, Int.fract (ξ * (3 / 2 : ℝ) ^ n) < 1 / 2

/-- The `n`-th integer part `g_n = ⌊ξ * (3/2)^n⌋` along the base-`3/2` orbit. -/
noncomputable def mahlerZFloor (ξ : ℝ) (n : ℕ) : ℕ :=
  Nat.floor (ξ * (3 / 2 : ℝ) ^ n)

/-- The `n`-th fractional part `r_n = Int.fract (ξ * (3/2)^n)` along the base-`3/2` orbit. -/
noncomputable def mahlerZFract (ξ : ℝ) (n : ℕ) : ℝ :=
  Int.fract (ξ * (3 / 2 : ℝ) ^ n)

theorem mahlerZFloor_add_fract (ξ : ℝ) (hpos : 0 ≤ ξ) (n : ℕ) :
    (mahlerZFloor ξ n : ℝ) + mahlerZFract ξ n = ξ * (3 / 2 : ℝ) ^ n := by
  have hx : 0 ≤ ξ * (3 / 2 : ℝ) ^ n := mul_nonneg hpos (by positivity)
  have hcast : (mahlerZFloor ξ n : ℝ) = (⌊ξ * (3 / 2 : ℝ) ^ n⌋ : ℝ) := by
    unfold mahlerZFloor
    exact_mod_cast (Int.natCast_floor_eq_floor hx)
  rw [hcast, mahlerZFract, Int.fract]
  ring

theorem mahlerZFract_nonneg (ξ : ℝ) (n : ℕ) : 0 ≤ mahlerZFract ξ n :=
  Int.fract_nonneg _

theorem mahlerZFract_lt_half (ξ : ℝ) (hξ : IsMahlerZNumber ξ) (n : ℕ) :
    mahlerZFract ξ n < 1 / 2 :=
  hξ.2 n

/-- Exact integer-part step and fractional-part recurrence for every Mahler `Z`-number. -/
theorem mahlerZ_floor_succ_and_fract_rec (ξ : ℝ) (hξ : IsMahlerZNumber ξ) (n : ℕ) :
    mahlerZFloor ξ (n + 1) = mahlerStep (mahlerZFloor ξ n) ∧
    mahlerZFract ξ n =
      (1 / 3 : ℝ) * ((mahlerZFloor ξ n % 2 : ℕ) : ℝ) + (2 / 3 : ℝ) * mahlerZFract ξ (n + 1) := by
  have hpos : 0 ≤ ξ := le_of_lt hξ.1
  have hdecomp0 := mahlerZFloor_add_fract ξ hpos n
  have hdecomp1 := mahlerZFloor_add_fract ξ hpos (n + 1)
  have hr0_lo : 0 ≤ mahlerZFract ξ n := mahlerZFract_nonneg ξ n
  have hr0_hi : mahlerZFract ξ n < 1 / 2 := mahlerZFract_lt_half ξ hξ n
  have hr1_lo : 0 ≤ mahlerZFract ξ (n + 1) := mahlerZFract_nonneg ξ (n + 1)
  have hr1_hi : mahlerZFract ξ (n + 1) < 1 / 2 := mahlerZFract_lt_half ξ hξ (n + 1)
  have hstepR :
      (mahlerZFloor ξ (n + 1) : ℝ) + mahlerZFract ξ (n + 1) =
        (3 / 2 : ℝ) * ((mahlerZFloor ξ n : ℝ) + mahlerZFract ξ n) := by
    rw [hdecomp0, hdecomp1, pow_succ]
    ring
  set g := mahlerZFloor ξ n
  have htwo : 2 * mahlerStep g = 3 * g + g % 2 := mahlerStep_mul_two g
  have htwoR : (2 : ℝ) * (mahlerStep g : ℝ) = 3 * (g : ℝ) + ((g % 2 : ℕ) : ℝ) := by
    exact_mod_cast htwo
  have hpar : g % 2 = 0 ∨ g % 2 = 1 := Nat.mod_two_eq_zero_or_one g
  have hfloor_eq : mahlerZFloor ξ (n + 1) = mahlerStep g := by
    rcases hpar with h0 | h1
    · have hhalf : (mahlerStep g : ℝ) = (3 / 2 : ℝ) * (g : ℝ) := by
        rw [h0] at htwoR; simp at htwoR; linarith
      have hdiff : ((mahlerZFloor ξ (n + 1) : ℝ) - (mahlerStep g : ℝ)) =
          (3 / 2 : ℝ) * mahlerZFract ξ n - mahlerZFract ξ (n + 1) := by linarith
      have hlt1 : ((mahlerZFloor ξ (n + 1) : ℤ) - (mahlerStep g : ℤ) : ℝ) < 1 := by
        push_cast; linarith
      have hgt1 : (-1 : ℝ) < ((mahlerZFloor ξ (n + 1) : ℤ) - (mahlerStep g : ℤ) : ℝ) := by
        push_cast; linarith
      have hltZ : (mahlerZFloor ξ (n + 1) : ℤ) - (mahlerStep g : ℤ) < 1 := by exact_mod_cast hlt1
      have hgtZ : -1 < (mahlerZFloor ξ (n + 1) : ℤ) - (mahlerStep g : ℤ) := by exact_mod_cast hgt1
      have heqZ : (mahlerZFloor ξ (n + 1) : ℤ) = (mahlerStep g : ℤ) := by omega
      exact_mod_cast heqZ
    · have hhalf : (mahlerStep g : ℝ) = (3 / 2 : ℝ) * (g : ℝ) + 1 / 2 := by
        rw [h1] at htwoR; simp at htwoR; linarith
      have hdiff : ((mahlerZFloor ξ (n + 1) : ℝ) - (mahlerStep g : ℝ)) =
          (3 / 2 : ℝ) * mahlerZFract ξ n - mahlerZFract ξ (n + 1) - 1 / 2 := by linarith
      have hlt1 : ((mahlerZFloor ξ (n + 1) : ℤ) - (mahlerStep g : ℤ) : ℝ) < 1 := by
        push_cast; linarith
      have hgt1 : (-1 : ℝ) < ((mahlerZFloor ξ (n + 1) : ℤ) - (mahlerStep g : ℤ) : ℝ) := by
        push_cast; linarith
      have hltZ : (mahlerZFloor ξ (n + 1) : ℤ) - (mahlerStep g : ℤ) < 1 := by exact_mod_cast hlt1
      have hgtZ : -1 < (mahlerZFloor ξ (n + 1) : ℤ) - (mahlerStep g : ℤ) := by exact_mod_cast hgt1
      have heqZ : (mahlerZFloor ξ (n + 1) : ℤ) = (mahlerStep g : ℤ) := by omega
      exact_mod_cast heqZ
  refine ⟨hfloor_eq, ?_⟩
  rw [hfloor_eq] at hstepR
  linarith

theorem mahlerZ_floor_succ (ξ : ℝ) (hξ : IsMahlerZNumber ξ) (n : ℕ) :
    mahlerZFloor ξ (n + 1) = mahlerStep (mahlerZFloor ξ n) :=
  (mahlerZ_floor_succ_and_fract_rec ξ hξ n).1

theorem mahlerZ_fract_rec (ξ : ℝ) (hξ : IsMahlerZNumber ξ) (n : ℕ) :
    mahlerZFract ξ n =
      (1 / 3 : ℝ) * ((mahlerZFloor ξ n % 2 : ℕ) : ℝ) + (2 / 3 : ℝ) * mahlerZFract ξ (n + 1) :=
  (mahlerZ_floor_succ_and_fract_rec ξ hξ n).2

theorem mahlerZ_floor_eq_iter (ξ : ℝ) (hξ : IsMahlerZNumber ξ) (n : ℕ) :
    mahlerZFloor ξ n = mahlerIter n (Nat.floor ξ) := by
  induction n with
  | zero =>
    simp [mahlerZFloor, mahlerIter_zero]
  | succ n ih =>
    rw [mahlerZ_floor_succ ξ hξ n, ih, mahlerIter_succ]

/-- Exact finite base-`3/2` telescoping identity for every Mahler `Z`-number (zero infinite series). -/
theorem mahlerZ_fract_telescoping (ξ : ℝ) (hξ : IsMahlerZNumber ξ) (n L : ℕ) :
    mahlerZFract ξ n =
      (1 / 3 : ℝ) *
        ∑ j ∈ Finset.range L,
          ((mahlerIter (n + j) (Nat.floor ξ) % 2 : ℕ) : ℝ) * (2 / 3 : ℝ) ^ j +
      (2 / 3 : ℝ) ^ L * mahlerZFract ξ (n + L) := by
  induction L with
  | zero =>
    simp
  | succ L ih =>
    rw [Finset.sum_range_succ, mul_add]
    have hrec := mahlerZ_fract_rec ξ hξ (n + L)
    rw [mahlerZ_floor_eq_iter ξ hξ (n + L)] at hrec
    have hadd : n + (L + 1) = n + L + 1 := by omega
    rw [hadd]
    rw [ih, hrec, pow_succ]
    ring

/-- **Mahler's Uniqueness Theorem (1968)**: at most ONE Mahler `Z`-number can have a given
integer part `Nat.floor ξ`. -/
theorem mahlerZ_unique_of_floor_eq (ξ₁ ξ₂ : ℝ)
    (h₁ : IsMahlerZNumber ξ₁) (h₂ : IsMahlerZNumber ξ₂)
    (hfl : Nat.floor ξ₁ = Nat.floor ξ₂) : ξ₁ = ξ₂ := by
  have hr_eq : mahlerZFract ξ₁ 0 = mahlerZFract ξ₂ 0 := by
    by_contra hne
    have hpos_diff : 0 < |mahlerZFract ξ₁ 0 - mahlerZFract ξ₂ 0| := abs_pos.mpr (sub_ne_zero.mpr hne)
    obtain ⟨L, hL⟩ := exists_pow_lt_of_lt_one hpos_diff (by norm_num : (2 / 3 : ℝ) < 1)
    have ht1 := mahlerZ_fract_telescoping ξ₁ h₁ 0 L
    have ht2 := mahlerZ_fract_telescoping ξ₂ h₂ 0 L
    rw [hfl] at ht1
    have hdiff :
        mahlerZFract ξ₁ 0 - mahlerZFract ξ₂ 0 =
          (2 / 3 : ℝ) ^ L * (mahlerZFract ξ₁ L - mahlerZFract ξ₂ L) := by
      simp only [zero_add] at ht1 ht2
      linarith
    have hbound : |mahlerZFract ξ₁ L - mahlerZFract ξ₂ L| ≤ 1 / 2 := by
      have ha1 := mahlerZFract_nonneg ξ₁ L
      have hb1 := mahlerZFract_lt_half ξ₁ h₁ L
      have ha2 := mahlerZFract_nonneg ξ₂ L
      have hb2 := mahlerZFract_lt_half ξ₂ h₂ L
      rw [abs_le]
      constructor <;> linarith
    have habs : |mahlerZFract ξ₁ 0 - mahlerZFract ξ₂ 0| ≤ (2 / 3 : ℝ) ^ L * (1 / 2) := by
      rw [hdiff, abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left hbound (by positivity)
    have hpow_pos : (0 : ℝ) < (2 / 3 : ℝ) ^ L := by positivity
    linarith
  have h1 := mahlerZFloor_add_fract ξ₁ (le_of_lt h₁.1) 0
  have h2 := mahlerZFloor_add_fract ξ₂ (le_of_lt h₂.1) 0
  simp only [pow_zero, mul_one, mahlerZFloor] at h1 h2
  rw [hfl, hr_eq] at h1
  linarith

/-- **Mahler's Countability Theorem (1968)**: the set of all Mahler `Z`-numbers is countable. -/
theorem mahlerZ_countable : Set.Countable {ξ : ℝ | IsMahlerZNumber ξ} := by
  refine Set.countable_of_injective_of_countable_image
    (f := fun ξ : ℝ => Nat.floor ξ) ?_ (Set.to_countable _)
  intro ξ₁ h₁ ξ₂ h₂ hfl
  exact mahlerZ_unique_of_floor_eq ξ₁ ξ₂ h₁ h₂ hfl

/-- Every Mahler `Z`-number has positive integer part `1 ≤ Nat.floor ξ` (equivalently `1 ≤ ξ`). -/
theorem mahlerZ_floor_pos (ξ : ℝ) (hξ : IsMahlerZNumber ξ) : 1 ≤ Nat.floor ξ := by
  by_contra hlt
  have h0 : Nat.floor ξ = 0 := by omega
  have hpow_gt : ∃ N : ℕ, 1 / ξ < (3 / 2 : ℝ) ^ N := by
    have hinv : 0 < ξ := hξ.1
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hinv (by norm_num : (2 / 3 : ℝ) < 1)
    refine ⟨N, ?_⟩
    have hprod : (2 / 3 : ℝ) ^ N * (3 / 2 : ℝ) ^ N = 1 := by
      rw [← mul_pow]; norm_num
    have hpos3 : (0 : ℝ) < (3 / 2 : ℝ) ^ N := by positivity
    rw [div_lt_iff₀ hinv]
    nlinarith
  obtain ⟨N, hN⟩ := hpow_gt
  have hflN : mahlerZFloor ξ N = 0 := by
    rw [mahlerZ_floor_eq_iter ξ hξ N, h0, mahlerIter_of_zero]
  have hdec := mahlerZFloor_add_fract ξ (le_of_lt hξ.1) N
  rw [hflN] at hdec
  have hrN := mahlerZFract_lt_half ξ hξ N
  have hinv := hξ.1
  have hgt1 : 1 < ξ * (3 / 2 : ℝ) ^ N := by
    rw [div_lt_iff₀ hinv] at hN
    linarith
  simp only [Nat.cast_zero, zero_add] at hdec
  linarith

/-- Pure-`ℕ` weighted parity inequality satisfied by EVERY length-`L` window of EVERY
Mahler `Z`-number's parity orbit. -/
theorem mahlerZ_weighted_sum_lt (ξ : ℝ) (hξ : IsMahlerZNumber ξ) (n L : ℕ) :
    2 * ∑ j ∈ Finset.range L,
        (mahlerIter (n + j) (Nat.floor ξ) % 2) * 2 ^ j * 3 ^ (L - 1 - j) < 3 ^ L := by
  cases L with
  | zero => simp
  | succ L =>
    have htel := mahlerZ_fract_telescoping ξ hξ n (L + 1)
    have hr_hi := mahlerZFract_lt_half ξ hξ n
    have hr_lo := mahlerZFract_nonneg ξ (n + (L + 1))
    have hsum_lt :
        (1 / 3 : ℝ) *
          ∑ j ∈ Finset.range (L + 1),
            ((mahlerIter (n + j) (Nat.floor ξ) % 2 : ℕ) : ℝ) * (2 / 3 : ℝ) ^ j < 1 / 2 := by
      have : (0 : ℝ) ≤ (2 / 3 : ℝ) ^ (L + 1) * mahlerZFract ξ (n + (L + 1)) := by positivity
      linarith
    have h3pos : (0 : ℝ) < (3 : ℝ) ^ (L + 1) := by positivity
    have hmul :
        2 * (3 : ℝ) ^ (L + 1) *
          ((1 / 3 : ℝ) *
            ∑ j ∈ Finset.range (L + 1),
              ((mahlerIter (n + j) (Nat.floor ξ) % 2 : ℕ) : ℝ) * (2 / 3 : ℝ) ^ j) <
          (3 : ℝ) ^ (L + 1) := by
      nlinarith
    have hEq :
        (3 : ℝ) ^ (L + 1) *
          ((1 / 3 : ℝ) *
            ∑ j ∈ Finset.range (L + 1),
              ((mahlerIter (n + j) (Nat.floor ξ) % 2 : ℕ) : ℝ) * (2 / 3 : ℝ) ^ j) =
          ∑ j ∈ Finset.range (L + 1),
            ((mahlerIter (n + j) (Nat.floor ξ) % 2 : ℕ) : ℝ) * (2 : ℝ) ^ j * (3 : ℝ) ^ (L - j) := by
      rw [← mul_assoc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjL : j ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hpow : (3 : ℝ) ^ (L + 1) = 3 * ((3 : ℝ) ^ j * (3 : ℝ) ^ (L - j)) := by
        rw [← pow_add, ← pow_succ']
        congr 1
        omega
      rw [hpow, div_pow]
      field_simp
    have hR :
        ((2 * ∑ j ∈ Finset.range (L + 1),
            (mahlerIter (n + j) (Nat.floor ξ) % 2) * 2 ^ j * 3 ^ (L - j) : ℕ) : ℝ) <
          ((3 ^ (L + 1) : ℕ) : ℝ) := by
      push_cast
      rw [← hEq]
      linarith
    have hN :
        2 * ∑ j ∈ Finset.range (L + 1),
            (mahlerIter (n + j) (Nat.floor ξ) % 2) * 2 ^ j * 3 ^ (L - j) < 3 ^ (L + 1) := by
      exact_mod_cast hR
    simpa [Nat.add_sub_cancel] using hN

/-- Pure-`ℕ` criterion certifying that a binary word `w` cannot appear anywhere in the parity
sequence of any Mahler `Z`-number. -/
theorem mahlerZ_forbids_word (w : List ℕ)
    (hcert : 3 ^ w.length ≤
      2 * ∑ j ∈ Finset.range w.length, w.getD j 0 * 2 ^ j * 3 ^ (w.length - 1 - j))
    (ξ : ℝ) (hξ : IsMahlerZNumber ξ) (n : ℕ) :
    ¬ (∀ j < w.length, mahlerIter (n + j) (Nat.floor ξ) % 2 = w.getD j 0) := by
  intro hmatch
  have hlt := mahlerZ_weighted_sum_lt ξ hξ n w.length
  have hsum_eq :
      ∑ j ∈ Finset.range w.length,
          (mahlerIter (n + j) (Nat.floor ξ) % 2) * 2 ^ j * 3 ^ (w.length - 1 - j) =
      ∑ j ∈ Finset.range w.length,
          w.getD j 0 * 2 ^ j * 3 ^ (w.length - 1 - j) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hmatch j (Finset.mem_range.mp hj)]
  rw [hsum_eq] at hlt
  omega

/-- No Mahler `Z`-number parity sequence contains the word `11`. -/
theorem mahlerZ_forbids_11 (ξ : ℝ) (hξ : IsMahlerZNumber ξ) (n : ℕ) :
    ¬ (mahlerIter n (Nat.floor ξ) % 2 = 1 ∧ mahlerIter (n + 1) (Nat.floor ξ) % 2 = 1) := by
  intro ⟨h0, h1⟩
  refine mahlerZ_forbids_word [1, 1] (by decide) ξ hξ n ?_
  intro j hj
  simp only [List.length_cons, List.length_nil] at hj
  interval_cases j <;> simpa using ‹_›

/-- No Mahler `Z`-number parity sequence contains the word `10101`. -/
theorem mahlerZ_forbids_10101 (ξ : ℝ) (hξ : IsMahlerZNumber ξ) (n : ℕ) :
    ¬ (mahlerIter n (Nat.floor ξ) % 2 = 1 ∧
       mahlerIter (n + 1) (Nat.floor ξ) % 2 = 0 ∧
       mahlerIter (n + 2) (Nat.floor ξ) % 2 = 1 ∧
       mahlerIter (n + 3) (Nat.floor ξ) % 2 = 0 ∧
       mahlerIter (n + 4) (Nat.floor ξ) % 2 = 1) := by
  intro ⟨h0, h1, h2, h3, h4⟩
  refine mahlerZ_forbids_word [1, 0, 1, 0, 1] (by decide) ξ hξ n ?_
  intro j hj
  simp only [List.length_cons, List.length_nil] at hj
  interval_cases j <;> simpa using ‹_›

/-- No Mahler `Z`-number parity sequence contains the word `101001`. -/
theorem mahlerZ_forbids_101001 (ξ : ℝ) (hξ : IsMahlerZNumber ξ) (n : ℕ) :
    ¬ (mahlerIter n (Nat.floor ξ) % 2 = 1 ∧
       mahlerIter (n + 1) (Nat.floor ξ) % 2 = 0 ∧
       mahlerIter (n + 2) (Nat.floor ξ) % 2 = 1 ∧
       mahlerIter (n + 3) (Nat.floor ξ) % 2 = 0 ∧
       mahlerIter (n + 4) (Nat.floor ξ) % 2 = 0 ∧
       mahlerIter (n + 5) (Nat.floor ξ) % 2 = 1) := by
  intro ⟨h0, h1, h2, h3, h4, h5⟩
  refine mahlerZ_forbids_word [1, 0, 1, 0, 0, 1] (by decide) ξ hξ n ?_
  intro j hj
  simp only [List.length_cons, List.length_nil] at hj
  interval_cases j <;> simpa using ‹_›

/-- No Mahler `Z`-number parity sequence contains the word `1010001`. -/
theorem mahlerZ_forbids_1010001 (ξ : ℝ) (hξ : IsMahlerZNumber ξ) (n : ℕ) :
    ¬ (mahlerIter n (Nat.floor ξ) % 2 = 1 ∧
       mahlerIter (n + 1) (Nat.floor ξ) % 2 = 0 ∧
       mahlerIter (n + 2) (Nat.floor ξ) % 2 = 1 ∧
       mahlerIter (n + 3) (Nat.floor ξ) % 2 = 0 ∧
       mahlerIter (n + 4) (Nat.floor ξ) % 2 = 0 ∧
       mahlerIter (n + 5) (Nat.floor ξ) % 2 = 0 ∧
       mahlerIter (n + 6) (Nat.floor ξ) % 2 = 1) := by
  intro ⟨h0, h1, h2, h3, h4, h5, h6⟩
  refine mahlerZ_forbids_word [1, 0, 1, 0, 0, 0, 1] (by decide) ξ hξ n ?_
  intro j hj
  simp only [List.length_cons, List.length_nil] at hj
  interval_cases j <;> simpa using ‹_›

/-- No Mahler `Z`-number parity sequence contains the word `10100001`. -/
theorem mahlerZ_forbids_10100001 (ξ : ℝ) (hξ : IsMahlerZNumber ξ) (n : ℕ) :
    ¬ (mahlerIter n (Nat.floor ξ) % 2 = 1 ∧
       mahlerIter (n + 1) (Nat.floor ξ) % 2 = 0 ∧
       mahlerIter (n + 2) (Nat.floor ξ) % 2 = 1 ∧
       mahlerIter (n + 3) (Nat.floor ξ) % 2 = 0 ∧
       mahlerIter (n + 4) (Nat.floor ξ) % 2 = 0 ∧
       mahlerIter (n + 5) (Nat.floor ξ) % 2 = 0 ∧
       mahlerIter (n + 6) (Nat.floor ξ) % 2 = 0 ∧
       mahlerIter (n + 7) (Nat.floor ξ) % 2 = 1) := by
  intro ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
  refine mahlerZ_forbids_word [1, 0, 1, 0, 0, 0, 0, 1] (by decide) ξ hξ n ?_
  intro j hj
  simp only [List.length_cons, List.length_nil] at hj
  interval_cases j <;> simpa using ‹_›

/-- Bundled exclusion of all five minimal forbidden parity words
`F_5 = {11, 10101, 101001, 1010001, 10100001}` for every Mahler `Z`-number. -/
theorem mahlerZ_forbids_F5 (ξ : ℝ) (hξ : IsMahlerZNumber ξ) (n : ℕ) :
    ¬ (mahlerIter n (Nat.floor ξ) % 2 = 1 ∧ mahlerIter (n + 1) (Nat.floor ξ) % 2 = 1) ∧
    ¬ (mahlerIter n (Nat.floor ξ) % 2 = 1 ∧ mahlerIter (n + 1) (Nat.floor ξ) % 2 = 0 ∧
       mahlerIter (n + 2) (Nat.floor ξ) % 2 = 1 ∧ mahlerIter (n + 3) (Nat.floor ξ) % 2 = 0 ∧
       mahlerIter (n + 4) (Nat.floor ξ) % 2 = 1) ∧
    ¬ (mahlerIter n (Nat.floor ξ) % 2 = 1 ∧ mahlerIter (n + 1) (Nat.floor ξ) % 2 = 0 ∧
       mahlerIter (n + 2) (Nat.floor ξ) % 2 = 1 ∧ mahlerIter (n + 3) (Nat.floor ξ) % 2 = 0 ∧
       mahlerIter (n + 4) (Nat.floor ξ) % 2 = 0 ∧ mahlerIter (n + 5) (Nat.floor ξ) % 2 = 1) ∧
    ¬ (mahlerIter n (Nat.floor ξ) % 2 = 1 ∧ mahlerIter (n + 1) (Nat.floor ξ) % 2 = 0 ∧
       mahlerIter (n + 2) (Nat.floor ξ) % 2 = 1 ∧ mahlerIter (n + 3) (Nat.floor ξ) % 2 = 0 ∧
       mahlerIter (n + 4) (Nat.floor ξ) % 2 = 0 ∧ mahlerIter (n + 5) (Nat.floor ξ) % 2 = 0 ∧
       mahlerIter (n + 6) (Nat.floor ξ) % 2 = 1) ∧
    ¬ (mahlerIter n (Nat.floor ξ) % 2 = 1 ∧ mahlerIter (n + 1) (Nat.floor ξ) % 2 = 0 ∧
       mahlerIter (n + 2) (Nat.floor ξ) % 2 = 1 ∧ mahlerIter (n + 3) (Nat.floor ξ) % 2 = 0 ∧
       mahlerIter (n + 4) (Nat.floor ξ) % 2 = 0 ∧ mahlerIter (n + 5) (Nat.floor ξ) % 2 = 0 ∧
       mahlerIter (n + 6) (Nat.floor ξ) % 2 = 0 ∧ mahlerIter (n + 7) (Nat.floor ξ) % 2 = 1) :=
  ⟨mahlerZ_forbids_11 ξ hξ n, mahlerZ_forbids_10101 ξ hξ n, mahlerZ_forbids_101001 ξ hξ n,
   mahlerZ_forbids_1010001 ξ hξ n, mahlerZ_forbids_10100001 ξ hξ n⟩

end MahlerZNumbers

/-!
## §3. Pure-`ℕ` `8`-State DFA Counting Bound `Z(X) ≤ 16 · X^{587/1000}` & Small-Floor Elimination
-/

section PureNatDFABoundsAndElimination

/-- The finite set of integers `g ∈ [1, X]` realized as `Nat.floor ξ` for some Mahler `Z`-number. -/
noncomputable def mahlerZFloorSet (X : ℕ) : Finset ℕ :=
  (Finset.Icc 1 X).filter (fun g => ∃ ξ : ℝ, IsMahlerZNumber ξ ∧ Nat.floor ξ = g)

/-- Mahler's counting function `Z(X)`: number of Mahler `Z`-numbers with `Nat.floor ξ ≤ X`
(equivalently `ξ < X + 1`). -/
noncomputable def mahlerZCount (X : ℕ) : ℕ :=
  (mahlerZFloorSet X).card

/-- Exact bijection between Mahler `Z`-numbers in `(0, X + 1)` and `mahlerZFloorSet X`. -/
theorem mahlerZ_set_finite_and_ncard (X : ℕ) :
    Set.Finite {ξ : ℝ | IsMahlerZNumber ξ ∧ ξ < (X : ℝ) + 1} ∧
    Set.ncard {ξ : ℝ | IsMahlerZNumber ξ ∧ ξ < (X : ℝ) + 1} = mahlerZCount X := by
  set S : Set ℝ := {ξ : ℝ | IsMahlerZNumber ξ ∧ ξ < (X : ℝ) + 1}
  have hinj : Set.InjOn (fun ξ : ℝ => Nat.floor ξ) S := fun ξ₁ h₁ ξ₂ h₂ hfl =>
    mahlerZ_unique_of_floor_eq ξ₁ ξ₂ h₁.1 h₂.1 hfl
  have himg : (fun ξ : ℝ => Nat.floor ξ) '' S = (mahlerZFloorSet X : Set ℕ) := by
    ext g
    simp only [Set.mem_image, Finset.mem_coe, mahlerZFloorSet, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨ξ, ⟨hξ, hlt⟩, rfl⟩
      refine ⟨⟨mahlerZ_floor_pos ξ hξ, ?_⟩, ξ, hξ, rfl⟩
      have hfl_lt : Nat.floor ξ < X + 1 := (Nat.floor_lt (le_of_lt hξ.1)).2 (by exact_mod_cast hlt)
      omega
    · rintro ⟨⟨_, hgX⟩, ξ, hξ, rfl⟩
      refine ⟨ξ, ⟨hξ, ?_⟩, rfl⟩
      have hlt : ξ < (Nat.floor ξ : ℝ) + 1 := Nat.lt_floor_add_one ξ
      have hcast : (Nat.floor ξ : ℝ) ≤ (X : ℝ) := by exact_mod_cast hgX
      linarith
  have hfin_img : ((fun ξ : ℝ => Nat.floor ξ) '' S).Finite := by
    rw [himg]; exact (mahlerZFloorSet X).finite_toSet
  have hfin : S.Finite := Set.Finite.of_finite_image hfin_img hinj
  refine ⟨hfin, ?_⟩
  rw [← hinj.ncard_image, himg, Set.ncard_coe_finset]
  rfl

/-- LSB-first parity-code recurrence: `mahlerParityCode (k + 1) g = (g % 2) + 2 * mahlerParityCode k (mahlerStep g)`. -/
theorem mahlerParityCode_succ_step (k g : ℕ) :
    mahlerParityCode (k + 1) g = g % 2 + 2 * mahlerParityCode k (mahlerStep g) := by
  unfold mahlerParityCode
  rw [Finset.sum_range_succ']
  simp only [mahlerIter_zero, pow_zero, mul_one, add_comm]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mahlerIter_succ', pow_succ']
  ring

/-! ### Part 3A: `11`-Free Fibonacci Bound (`Z(X) ≤ 4 · X^{7/10}`) -/

/-- The finite set of length-`k` LSB-first binary codes avoiding `11`, starting from
whether the immediately preceding bit was `1` (`lastOne`). -/
def no11CodeSet : Bool → ℕ → Finset ℕ
  | _, 0 => {0}
  | false, k + 1 =>
      (no11CodeSet false k).image (fun c => 2 * c) ∪
      (no11CodeSet true k).image (fun c => 2 * c + 1)
  | true, k + 1 =>
      (no11CodeSet false k).image (fun c => 2 * c)

theorem no11CodeSet_card_fib (k : ℕ) :
    (no11CodeSet false k).card = Nat.fib (k + 2) ∧
    (no11CodeSet true k).card = Nat.fib (k + 1) := by
  induction k with
  | zero =>
    simp [no11CodeSet]
  | succ k ih =>
    have hdisj : Disjoint ((no11CodeSet false k).image (fun c => 2 * c))
        ((no11CodeSet true k).image (fun c => 2 * c + 1)) := by
      rw [Finset.disjoint_left]
      intro x hx hy
      rw [Finset.mem_image] at hx hy
      obtain ⟨a, _, rfl⟩ := hx
      obtain ⟨b, _, hb⟩ := hy
      omega
    have hinj0 : Function.Injective (fun c : ℕ => 2 * c) := fun a b (h : 2 * a = 2 * b) => by omega
    have hinj1 : Function.Injective (fun c : ℕ => 2 * c + 1) :=
      fun a b (h : 2 * a + 1 = 2 * b + 1) => by omega
    constructor
    · simp only [no11CodeSet]
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hinj0,
        Finset.card_image_of_injective _ hinj1, ih.1, ih.2]
      have hfib : Nat.fib (k + 1 + 2) = Nat.fib (k + 1) + Nat.fib (k + 2) := Nat.fib_add_two
      omega
    · simp only [no11CodeSet]
      rw [Finset.card_image_of_injective _ hinj0, ih.1]

/-- Every Mahler `Z`-number's length-`k` parity code avoids `11` and lies in `no11CodeSet false k`. -/
theorem mahlerZ_code_mem_no11 (ξ : ℝ) (hξ : IsMahlerZNumber ξ) (k : ℕ) :
    mahlerParityCode k (Nat.floor ξ) ∈ no11CodeSet false k := by
  have haux : ∀ k n (lastOne : Bool),
      (lastOne = true → 1 ≤ n ∧ mahlerIter (n - 1) (Nat.floor ξ) % 2 = 1) →
      mahlerParityCode k (mahlerIter n (Nat.floor ξ)) ∈ no11CodeSet lastOne k := by
    intro k
    induction k with
    | zero =>
      intro n lastOne _
      simp [mahlerParityCode_zero, no11CodeSet]
    | succ k ih =>
      intro n lastOne hinv
      rw [mahlerParityCode_succ_step, ← mahlerIter_succ]
      have hpar := Nat.mod_two_eq_zero_or_one (mahlerIter n (Nat.floor ξ))
      cases lastOne with
      | false =>
        simp only [no11CodeSet, Finset.mem_union, Finset.mem_image]
        rcases hpar with h0 | h1
        · left
          refine ⟨mahlerParityCode k (mahlerIter (n + 1) (Nat.floor ξ)),
            ih (n + 1) false (by intro h; cases h), by omega⟩
        · right
          refine ⟨mahlerParityCode k (mahlerIter (n + 1) (Nat.floor ξ)),
            ih (n + 1) true (fun _ => ⟨by omega, by simpa using h1⟩), by omega⟩
      | true =>
        simp only [no11CodeSet, Finset.mem_image]
        obtain ⟨hn1, hprev⟩ := hinv rfl
        rcases hpar with h0 | h1
        · refine ⟨mahlerParityCode k (mahlerIter (n + 1) (Nat.floor ξ)),
            ih (n + 1) false (by intro h; cases h), by omega⟩
        · exfalso
          have hn_eq : n - 1 + 1 = n := by omega
          exact mahlerZ_forbids_11 ξ hξ (n - 1) ⟨hprev, by rw [hn_eq]; exact h1⟩
  simpa [mahlerIter_zero] using haux k 0 false (by intro h; cases h)

/-- Pure-`ℕ` sub-eigenvector bound for Fibonacci numbers: `50 * 50^k * Nat.fib (k + 2) ≤ 81 * 81^k`. -/
theorem fib_pure_nat_bound (k : ℕ) :
    50 * 50 ^ k * Nat.fib (k + 2) ≤ 81 * 81 ^ k := by
  have hjoint : ∀ m, 50 * 50 ^ m * Nat.fib (m + 2) ≤ 81 * 81 ^ m ∧
      50 * 50 ^ m * Nat.fib (m + 1) ≤ 50 * 81 ^ m := by
    intro m
    induction m with
    | zero => norm_num
    | succ m ih =>
      obtain ⟨h1, h2⟩ := ih
      constructor
      · have hfib : Nat.fib (m + 3) = Nat.fib (m + 1) + Nat.fib (m + 2) := Nat.fib_add_two
        have hsum : 50 * 50 ^ m * (Nat.fib (m + 1) + Nat.fib (m + 2)) ≤ 131 * 81 ^ m := by
          linarith
        rw [show m + 1 + 2 = m + 3 by omega, hfib]
        calc 50 * 50 ^ (m + 1) * (Nat.fib (m + 1) + Nat.fib (m + 2))
            = 50 * (50 * 50 ^ m * (Nat.fib (m + 1) + Nat.fib (m + 2))) := by rw [pow_succ]; ring
          _ ≤ 50 * (131 * 81 ^ m) := Nat.mul_le_mul_left 50 hsum
          _ = 6550 * 81 ^ m := by ring
          _ ≤ 6561 * 81 ^ m := Nat.mul_le_mul_right _ (by decide)
          _ = 81 * 81 ^ (m + 1) := by rw [pow_succ]; ring
      · rw [show m + 1 + 1 = m + 2 by omega, pow_succ, pow_succ]
        nlinarith
  exact (hjoint k).1

/-! ### Part 3B: `8`-State `F_5`-Avoiding DFA & Pure-`ℕ` Perron–Frobenius Certificates -/

/-- Transition function of the `8`-state `F_5`-avoiding DFA on states
`0=""`, `1="1"`, `2="10"`, `3="101"`, `4="1010"`, `5="10100"`, `6="101000"`, `7="1010000"`. -/
def mahlerDfaStep (s : Fin 8) (b : Bool) : Option (Fin 8) :=
  match s.val, b with
  | 0, false => some ⟨0, by decide⟩
  | 0, true  => some ⟨1, by decide⟩
  | 1, false => some ⟨2, by decide⟩
  | 1, true  => none
  | 2, false => some ⟨0, by decide⟩
  | 2, true  => some ⟨3, by decide⟩
  | 3, false => some ⟨4, by decide⟩
  | 3, true  => none
  | 4, false => some ⟨5, by decide⟩
  | 4, true  => none
  | 5, false => some ⟨6, by decide⟩
  | 5, true  => none
  | 6, false => some ⟨7, by decide⟩
  | 6, true  => none
  | 7, false => some ⟨0, by decide⟩
  | _, _     => none

/-- Finite set of length-`k` LSB-first binary codes accepted by the `8`-state `F_5`-avoiding
DFA starting from state `s`. -/
def mahlerDfaCodeSet (s : Fin 8) : ℕ → Finset ℕ
  | 0 => {0}
  | k + 1 =>
      (match mahlerDfaStep s false with
        | some s0 => (mahlerDfaCodeSet s0 k).image (fun c => 2 * c)
        | none => ∅) ∪
      (match mahlerDfaStep s true with
        | some s1 => (mahlerDfaCodeSet s1 k).image (fun c => 2 * c + 1)
        | none => ∅)

/-- Matrix-vector row sum `(A u)_s` for the `8`-state `F_5`-avoiding DFA. -/
def mahlerDfaRowSum (u : Fin 8 → ℕ) (s : Fin 8) : ℕ :=
  (match mahlerDfaStep s false with | some s0 => u s0 | none => 0) +
  (match mahlerDfaStep s true with | some s1 => u s1 | none => 0)

/-- Exact recurrence for the cardinality of `mahlerDfaCodeSet s k`. -/
theorem mahlerDfaCodeSet_card_succ (s : Fin 8) (k : ℕ) :
    (mahlerDfaCodeSet s (k + 1)).card =
      mahlerDfaRowSum (fun s' => (mahlerDfaCodeSet s' k).card) s := by
  simp only [mahlerDfaCodeSet, mahlerDfaRowSum]
  have hinj0 : Function.Injective (fun c : ℕ => 2 * c) := fun a b (h : 2 * a = 2 * b) => by omega
  have hinj1 : Function.Injective (fun c : ℕ => 2 * c + 1) :=
    fun a b (h : 2 * a + 1 = 2 * b + 1) => by omega
  have hdisj : Disjoint
      (match mahlerDfaStep s false with
        | some s0 => (mahlerDfaCodeSet s0 k).image (fun c => 2 * c)
        | none => ∅)
      (match mahlerDfaStep s true with
        | some s1 => (mahlerDfaCodeSet s1 k).image (fun c => 2 * c + 1)
        | none => ∅) := by
    cases h0 : mahlerDfaStep s false <;> cases h1 : mahlerDfaStep s true
    · exact Finset.disjoint_empty_left _
    · exact Finset.disjoint_empty_left _
    · exact Finset.disjoint_empty_right _
    · rw [Finset.disjoint_left]
      intro x hx hy
      rw [Finset.mem_image] at hx hy
      obtain ⟨a, _, rfl⟩ := hx
      obtain ⟨b, _, hb⟩ := hy
      omega
  rw [Finset.card_union_of_disjoint hdisj]
  congr 1
  · cases mahlerDfaStep s false with
    | none => simp
    | some s0 => exact Finset.card_image_of_injective _ hinj0
  · cases mahlerDfaStep s true with
    | none => simp
    | some s1 => exact Finset.card_image_of_injective _ hinj1

/-- General pure-`ℕ` Perron–Frobenius sub-eigenvector bound for the `8`-state DFA:
if `M ≤ u s` and `Q * (A u)_s ≤ P * u s` for all `s : Fin 8`, then
`M * Q^k * (mahlerDfaCodeSet s k).card ≤ P^k * u s`. -/
theorem mahlerDfaCodeSet_card_le_of_subeig (P Q M : ℕ) (u : Fin 8 → ℕ)
    (hmin : ∀ s : Fin 8, M ≤ u s)
    (hsub : ∀ s : Fin 8, Q * mahlerDfaRowSum u s ≤ P * u s)
    (k : ℕ) (s : Fin 8) :
    M * Q ^ k * (mahlerDfaCodeSet s k).card ≤ P ^ k * u s := by
  induction k generalizing s with
  | zero =>
    simpa [mahlerDfaCodeSet] using hmin s
  | succ k ih =>
    rw [mahlerDfaCodeSet_card_succ]
    have hstep : M * Q ^ k * mahlerDfaRowSum (fun s' => (mahlerDfaCodeSet s' k).card) s ≤
        P ^ k * mahlerDfaRowSum u s := by
      unfold mahlerDfaRowSum
      rw [mul_add, mul_add]
      refine add_le_add ?_ ?_
      · cases mahlerDfaStep s false with
        | none => simp
        | some s0 => exact ih s0
      · cases mahlerDfaStep s true with
        | none => simp
        | some s1 => exact ih s1
    have hsub_s := hsub s
    calc M * Q ^ (k + 1) * mahlerDfaRowSum (fun s' => (mahlerDfaCodeSet s' k).card) s
        = Q * (M * Q ^ k * mahlerDfaRowSum (fun s' => (mahlerDfaCodeSet s' k).card) s) := by
          rw [pow_succ]; ring
      _ ≤ Q * (P ^ k * mahlerDfaRowSum u s) := Nat.mul_le_mul_left Q hstep
      _ = P ^ k * (Q * mahlerDfaRowSum u s) := by ring
      _ ≤ P ^ k * (P * u s) := Nat.mul_le_mul_left (P ^ k) hsub_s
      _ = P ^ (k + 1) * u s := by rw [pow_succ]; ring

/-- First Report AN sub-eigenvector `u₁ = [103, 52, 78, 14, 21, 31, 46, 69]` for `P/Q = 301/200`. -/
def mahlerDfaVec1 (s : Fin 8) : ℕ :=
  match s.val with
  | 0 => 103
  | 1 => 52
  | 2 => 78
  | 3 => 14
  | 4 => 21
  | 5 => 31
  | 6 => 46
  | _ => 69

/-- Second Report AN sub-eigenvector `u₂ = [791, 397, 596, 104, 156, 234, 351, 527]`
for `P/Q = 1502/1000`. -/
def mahlerDfaVec2 (s : Fin 8) : ℕ :=
  match s.val with
  | 0 => 791
  | 1 => 397
  | 2 => 596
  | 3 => 104
  | 4 => 156
  | 5 => 234
  | 6 => 351
  | _ => 527

/-- Pure-`ℕ` `301/200` counting certificate:
`14 * 200^k * (mahlerDfaCodeSet 0 k).card ≤ 103 * 301^k`. -/
theorem mahlerDfaCodeSet_card_bound_301_200 (k : ℕ) :
    14 * 200 ^ k * (mahlerDfaCodeSet 0 k).card ≤ 103 * 301 ^ k := by
  have h := mahlerDfaCodeSet_card_le_of_subeig 301 200 14 mahlerDfaVec1
    (by intro s; fin_cases s <;> decide)
    (by intro s; fin_cases s <;> decide)
    k 0
  simpa [mahlerDfaVec1, mul_comm] using h

/-- Pure-`ℕ` `1502/1000` counting certificate:
`104 * 1000^k * (mahlerDfaCodeSet 0 k).card ≤ 791 * 1502^k`. -/
theorem mahlerDfaCodeSet_card_bound_1502_1000 (k : ℕ) :
    104 * 1000 ^ k * (mahlerDfaCodeSet 0 k).card ≤ 791 * 1502 ^ k := by
  have h := mahlerDfaCodeSet_card_le_of_subeig 1502 1000 104 mahlerDfaVec2
    (by intro s; fin_cases s <;> decide)
    (by intro s; fin_cases s <;> decide)
    k 0
  simpa [mahlerDfaVec2, mul_comm] using h

private def mahlerDfaStateInv (g : ℕ) (n : ℕ) (s : Fin 8) : Prop :=
  match s.val with
  | 0 => True
  | 1 => 1 ≤ n ∧ mahlerIter (n - 1) g % 2 = 1
  | 2 => 2 ≤ n ∧ mahlerIter (n - 2) g % 2 = 1 ∧ mahlerIter (n - 1) g % 2 = 0
  | 3 => 3 ≤ n ∧ mahlerIter (n - 3) g % 2 = 1 ∧ mahlerIter (n - 2) g % 2 = 0 ∧
          mahlerIter (n - 1) g % 2 = 1
  | 4 => 4 ≤ n ∧ mahlerIter (n - 4) g % 2 = 1 ∧ mahlerIter (n - 3) g % 2 = 0 ∧
          mahlerIter (n - 2) g % 2 = 1 ∧ mahlerIter (n - 1) g % 2 = 0
  | 5 => 5 ≤ n ∧ mahlerIter (n - 5) g % 2 = 1 ∧ mahlerIter (n - 4) g % 2 = 0 ∧
          mahlerIter (n - 3) g % 2 = 1 ∧ mahlerIter (n - 2) g % 2 = 0 ∧
          mahlerIter (n - 1) g % 2 = 0
  | 6 => 6 ≤ n ∧ mahlerIter (n - 6) g % 2 = 1 ∧ mahlerIter (n - 5) g % 2 = 0 ∧
          mahlerIter (n - 4) g % 2 = 1 ∧ mahlerIter (n - 3) g % 2 = 0 ∧
          mahlerIter (n - 2) g % 2 = 0 ∧ mahlerIter (n - 1) g % 2 = 0
  | _ => 7 ≤ n ∧ mahlerIter (n - 7) g % 2 = 1 ∧ mahlerIter (n - 6) g % 2 = 0 ∧
          mahlerIter (n - 5) g % 2 = 1 ∧ mahlerIter (n - 4) g % 2 = 0 ∧
          mahlerIter (n - 3) g % 2 = 0 ∧ mahlerIter (n - 2) g % 2 = 0 ∧
          mahlerIter (n - 1) g % 2 = 0

private lemma mahlerDfaStep_of_mahlerZ (ξ : ℝ) (hξ : IsMahlerZNumber ξ) (n : ℕ) (s : Fin 8)
    (hinv : mahlerDfaStateInv (Nat.floor ξ) n s) :
    ∃ s' : Fin 8,
      mahlerDfaStep s (decide (mahlerIter n (Nat.floor ξ) % 2 = 1)) = some s' ∧
      mahlerDfaStateInv (Nat.floor ξ) (n + 1) s' := by
  set g := Nat.floor ξ
  have hpar := Nat.mod_two_eq_zero_or_one (mahlerIter n g)
  fin_cases s
  · -- state 0
    rcases hpar with h0 | h1
    · exact ⟨0, by simp [mahlerDfaStep, h0], by simp [mahlerDfaStateInv]⟩
    · refine ⟨1, by simp [mahlerDfaStep, h1], ?_⟩
      simp only [mahlerDfaStateInv, Fin.val_one]
      exact ⟨by omega, by simpa using h1⟩
  · -- state 1 ("1")
    simp only [mahlerDfaStateInv] at hinv
    obtain ⟨hn1, p1⟩ := hinv
    rcases hpar with h0 | h1
    · refine ⟨2, by simp [mahlerDfaStep, h0], ?_⟩
      simp only [mahlerDfaStateInv]
      exact ⟨by omega, by rwa [show n + 1 - 2 = n - 1 by omega], by simpa using h0⟩
    · exfalso
      have hn : n - 1 + 1 = n := by omega
      exact mahlerZ_forbids_11 ξ hξ (n - 1) ⟨p1, by rwa [hn]⟩
  · -- state 2 ("10")
    simp only [mahlerDfaStateInv] at hinv
    obtain ⟨hn2, p2, p1⟩ := hinv
    rcases hpar with h0 | h1
    · exact ⟨0, by simp [mahlerDfaStep, h0], by simp [mahlerDfaStateInv]⟩
    · refine ⟨3, by simp [mahlerDfaStep, h1], ?_⟩
      simp only [mahlerDfaStateInv]
      exact ⟨by omega,
        by rwa [show n + 1 - 3 = n - 2 by omega],
        by rwa [show n + 1 - 2 = n - 1 by omega],
        by simpa using h1⟩
  · -- state 3 ("101")
    simp only [mahlerDfaStateInv] at hinv
    obtain ⟨hn3, p3, p2, p1⟩ := hinv
    rcases hpar with h0 | h1
    · refine ⟨4, by simp [mahlerDfaStep, h0], ?_⟩
      simp only [mahlerDfaStateInv]
      exact ⟨by omega,
        by rwa [show n + 1 - 4 = n - 3 by omega],
        by rwa [show n + 1 - 3 = n - 2 by omega],
        by rwa [show n + 1 - 2 = n - 1 by omega],
        by simpa using h0⟩
    · exfalso
      have hn : n - 1 + 1 = n := by omega
      exact mahlerZ_forbids_11 ξ hξ (n - 1) ⟨p1, by rwa [hn]⟩
  · -- state 4 ("1010")
    simp only [mahlerDfaStateInv] at hinv
    obtain ⟨hn4, p4, p3, p2, p1⟩ := hinv
    rcases hpar with h0 | h1
    · refine ⟨5, by simp [mahlerDfaStep, h0], ?_⟩
      simp only [mahlerDfaStateInv]
      exact ⟨by omega,
        by rwa [show n + 1 - 5 = n - 4 by omega],
        by rwa [show n + 1 - 4 = n - 3 by omega],
        by rwa [show n + 1 - 3 = n - 2 by omega],
        by rwa [show n + 1 - 2 = n - 1 by omega],
        by simpa using h0⟩
    · exfalso
      exact mahlerZ_forbids_10101 ξ hξ (n - 4)
        ⟨p4,
         by rwa [show n - 4 + 1 = n - 3 by omega],
         by rwa [show n - 4 + 2 = n - 2 by omega],
         by rwa [show n - 4 + 3 = n - 1 by omega],
         by rwa [show n - 4 + 4 = n by omega]⟩
  · -- state 5 ("10100")
    simp only [mahlerDfaStateInv] at hinv
    obtain ⟨hn5, p5, p4, p3, p2, p1⟩ := hinv
    rcases hpar with h0 | h1
    · refine ⟨6, by simp [mahlerDfaStep, h0], ?_⟩
      simp only [mahlerDfaStateInv]
      exact ⟨by omega,
        by rwa [show n + 1 - 6 = n - 5 by omega],
        by rwa [show n + 1 - 5 = n - 4 by omega],
        by rwa [show n + 1 - 4 = n - 3 by omega],
        by rwa [show n + 1 - 3 = n - 2 by omega],
        by rwa [show n + 1 - 2 = n - 1 by omega],
        by simpa using h0⟩
    · exfalso
      exact mahlerZ_forbids_101001 ξ hξ (n - 5)
        ⟨p5,
         by rwa [show n - 5 + 1 = n - 4 by omega],
         by rwa [show n - 5 + 2 = n - 3 by omega],
         by rwa [show n - 5 + 3 = n - 2 by omega],
         by rwa [show n - 5 + 4 = n - 1 by omega],
         by rwa [show n - 5 + 5 = n by omega]⟩
  · -- state 6 ("101000")
    simp only [mahlerDfaStateInv] at hinv
    obtain ⟨hn6, p6, p5, p4, p3, p2, p1⟩ := hinv
    rcases hpar with h0 | h1
    · refine ⟨7, by simp [mahlerDfaStep, h0], ?_⟩
      simp only [mahlerDfaStateInv]
      exact ⟨by omega,
        by rwa [show n + 1 - 7 = n - 6 by omega],
        by rwa [show n + 1 - 6 = n - 5 by omega],
        by rwa [show n + 1 - 5 = n - 4 by omega],
        by rwa [show n + 1 - 4 = n - 3 by omega],
        by rwa [show n + 1 - 3 = n - 2 by omega],
        by rwa [show n + 1 - 2 = n - 1 by omega],
        by simpa using h0⟩
    · exfalso
      exact mahlerZ_forbids_1010001 ξ hξ (n - 6)
        ⟨p6,
         by rwa [show n - 6 + 1 = n - 5 by omega],
         by rwa [show n - 6 + 2 = n - 4 by omega],
         by rwa [show n - 6 + 3 = n - 3 by omega],
         by rwa [show n - 6 + 4 = n - 2 by omega],
         by rwa [show n - 6 + 5 = n - 1 by omega],
         by rwa [show n - 6 + 6 = n by omega]⟩
  · -- state 7 ("1010000")
    simp only [mahlerDfaStateInv] at hinv
    obtain ⟨hn7, p7, p6, p5, p4, p3, p2, p1⟩ := hinv
    rcases hpar with h0 | h1
    · exact ⟨0, by simp [mahlerDfaStep, h0], by simp [mahlerDfaStateInv]⟩
    · exfalso
      exact mahlerZ_forbids_10100001 ξ hξ (n - 7)
        ⟨p7,
         by rwa [show n - 7 + 1 = n - 6 by omega],
         by rwa [show n - 7 + 2 = n - 5 by omega],
         by rwa [show n - 7 + 3 = n - 4 by omega],
         by rwa [show n - 7 + 4 = n - 3 by omega],
         by rwa [show n - 7 + 5 = n - 2 by omega],
         by rwa [show n - 7 + 6 = n - 1 by omega],
         by rwa [show n - 7 + 7 = n by omega]⟩

/-- Every Mahler `Z`-number's length-`k` parity code is accepted by the `8`-state `F_5`-avoiding DFA. -/
theorem mahlerZ_code_mem_dfa (ξ : ℝ) (hξ : IsMahlerZNumber ξ) (k : ℕ) :
    mahlerParityCode k (Nat.floor ξ) ∈ mahlerDfaCodeSet 0 k := by
  have haux : ∀ k n (s : Fin 8),
      mahlerDfaStateInv (Nat.floor ξ) n s →
      mahlerParityCode k (mahlerIter n (Nat.floor ξ)) ∈ mahlerDfaCodeSet s k := by
    intro k
    induction k with
    | zero =>
      intro n s _
      simp [mahlerParityCode_zero, mahlerDfaCodeSet]
    | succ k ih =>
      intro n s hinv
      obtain ⟨s', hstep, hinv'⟩ := mahlerDfaStep_of_mahlerZ ξ hξ n s hinv
      rw [mahlerParityCode_succ_step, ← mahlerIter_succ]
      simp only [mahlerDfaCodeSet, Finset.mem_union]
      have hpar := Nat.mod_two_eq_zero_or_one (mahlerIter n (Nat.floor ξ))
      rcases hpar with h0 | h1
      · left
        have hstep0 : mahlerDfaStep s false = some s' := by simpa [h0] using hstep
        rw [hstep0]
        simp only [Finset.mem_image]
        exact ⟨mahlerParityCode k (mahlerIter (n + 1) (Nat.floor ξ)), ih (n + 1) s' hinv', by omega⟩
      · right
        have hstep1 : mahlerDfaStep s true = some s' := by simpa [h1] using hstep
        rw [hstep1]
        simp only [Finset.mem_image]
        exact ⟨mahlerParityCode k (mahlerIter (n + 1) (Nat.floor ξ)), ih (n + 1) s' hinv', by omega⟩
  simpa [mahlerIter_zero] using haux k 0 0 (by simp [mahlerDfaStateInv])

private lemma mahlerZCount_le_card_of_code_subset (X k : ℕ) (hXlt : X < 2 ^ k)
    (T : Finset ℕ) (hmem : ∀ ξ : ℝ, IsMahlerZNumber ξ → mahlerParityCode k (Nat.floor ξ) ∈ T) :
    mahlerZCount X ≤ T.card := by
  unfold mahlerZCount
  refine Finset.card_le_card_of_injOn (fun g => mahlerParityCode k g) ?_ ?_
  · intro g hg
    rw [Finset.mem_coe, mahlerZFloorSet, Finset.mem_filter] at hg
    obtain ⟨_, ξ, hξ, rfl⟩ := hg
    exact Finset.mem_coe.mpr (hmem ξ hξ)
  · intro g₁ hg₁ g₂ hg₂ heq
    rw [Finset.mem_coe, mahlerZFloorSet, Finset.mem_filter, Finset.mem_Icc] at hg₁ hg₂
    exact mahlerParityCode_injective_on_lt k g₁ g₂ (by omega) (by omega) heq

private lemma mahlerZCount_rpow_of_rational_bound (X P Q M C₀ d n : ℕ) (α : ℝ)
    (hX : 1 ≤ X) (hQ : 0 < Q) (hM : 0 < M) (hd : 0 < d)
    (hpow_nat : P ^ d ≤ Q ^ d * 2 ^ n)
    (hα_lo : (n : ℝ) / (d : ℝ) ≤ α) (hα_hi : α ≤ 1)
    (hT : ∃ T : Finset ℕ,
      (∀ ξ : ℝ, IsMahlerZNumber ξ → mahlerParityCode (Nat.log 2 X + 1) (Nat.floor ξ) ∈ T) ∧
      M * Q ^ (Nat.log 2 X + 1) * T.card ≤ C₀ * P ^ (Nat.log 2 X + 1)) :
    (mahlerZCount X : ℝ) ≤ (2 * (C₀ : ℝ) / (M : ℝ)) * (X : ℝ) ^ α := by
  set k := Nat.log 2 X + 1
  have hXlt : X < 2 ^ k := Nat.lt_pow_succ_log_self (by norm_num) X
  have h2k_le : 2 ^ k ≤ 2 * X := by
    have hlog : 2 ^ Nat.log 2 X ≤ X := Nat.pow_log_le_self 2 (by omega)
    have : 2 ^ k = 2 ^ Nat.log 2 X * 2 := pow_succ 2 (Nat.log 2 X)
    omega
  obtain ⟨T, hmem, hcard_nat⟩ := hT
  have hZle : mahlerZCount X ≤ T.card := mahlerZCount_le_card_of_code_subset X k hXlt T hmem
  have hZnat : M * Q ^ k * mahlerZCount X ≤ C₀ * P ^ k :=
    le_trans (Nat.mul_le_mul_left (M * Q ^ k) hZle) hcard_nat
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hPQ_nonneg : (0 : ℝ) ≤ (P : ℝ) / (Q : ℝ) := by positivity
  have hPQ_le : (P : ℝ) / (Q : ℝ) ≤ (2 : ℝ) ^ α := by
    have hpow_r : ((P : ℝ) / (Q : ℝ)) ^ d ≤ ((2 : ℝ) ^ ((n : ℝ) / (d : ℝ))) ^ d := by
      have h1 : ((P : ℝ) / (Q : ℝ)) ^ d ≤ (2 : ℝ) ^ n := by
        rw [div_pow, div_le_iff₀ (by positivity)]
        have hcast : ((P ^ d : ℕ) : ℝ) ≤ ((Q ^ d * 2 ^ n : ℕ) : ℝ) := by exact_mod_cast hpow_nat
        push_cast at hcast
        linarith
      have h2 : ((2 : ℝ) ^ ((n : ℝ) / (d : ℝ))) ^ d = (2 : ℝ) ^ n := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ ((n : ℝ) / (d : ℝ))) d,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hd
        rw [div_mul_cancel₀ _ hd0, Real.rpow_natCast]
      linarith
    have hle_nd : (P : ℝ) / (Q : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) / (d : ℝ)) := by
      by_contra hgt
      push Not at hgt
      have hstrict : ((2 : ℝ) ^ ((n : ℝ) / (d : ℝ))) ^ d < ((P : ℝ) / (Q : ℝ)) ^ d :=
        pow_lt_pow_left₀ hgt (by positivity) (Nat.ne_of_gt hd)
      linarith
    exact le_trans hle_nd (Real.rpow_le_rpow_of_exponent_le (by norm_num) hα_lo)
  have hZreal : (mahlerZCount X : ℝ) ≤ ((C₀ : ℝ) / (M : ℝ)) * ((P : ℝ) / (Q : ℝ)) ^ k := by
    have hcast : ((M * Q ^ k * mahlerZCount X : ℕ) : ℝ) ≤ ((C₀ * P ^ k : ℕ) : ℝ) := by
      exact_mod_cast hZnat
    push_cast at hcast
    rw [div_pow, div_mul_div_comm, le_div_iff₀ (by positivity)]
    nlinarith
  have hpow_le : ((P : ℝ) / (Q : ℝ)) ^ k ≤ ((2 : ℝ) ^ α) ^ k :=
    pow_le_pow_left₀ hPQ_nonneg hPQ_le k
  have h2k_rpow : ((2 : ℝ) ^ α) ^ k = ((2 ^ k : ℕ) : ℝ) ^ α := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ α) k, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      mul_comm α (k : ℝ), Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
    push_cast
    rfl
  have hα_nonneg : 0 ≤ α := le_trans (by positivity) hα_lo
  have h2k_le_r : ((2 ^ k : ℕ) : ℝ) ^ α ≤ (2 * (X : ℝ)) ^ α := by
    refine Real.rpow_le_rpow (by positivity) ?_ hα_nonneg
    exact_mod_cast h2k_le
  have h2X_split : (2 * (X : ℝ)) ^ α = (2 : ℝ) ^ α * (X : ℝ) ^ α :=
    Real.mul_rpow (by norm_num) (by positivity)
  have h2α_le : (2 : ℝ) ^ α ≤ 2 := by
    calc (2 : ℝ) ^ α ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hα_hi
      _ = 2 := Real.rpow_one 2
  calc (mahlerZCount X : ℝ)
      ≤ ((C₀ : ℝ) / (M : ℝ)) * ((P : ℝ) / (Q : ℝ)) ^ k := hZreal
    _ ≤ ((C₀ : ℝ) / (M : ℝ)) * ((2 : ℝ) ^ α) ^ k :=
        mul_le_mul_of_nonneg_left hpow_le (by positivity)
    _ = ((C₀ : ℝ) / (M : ℝ)) * ((2 ^ k : ℕ) : ℝ) ^ α := by rw [h2k_rpow]
    _ ≤ ((C₀ : ℝ) / (M : ℝ)) * (2 * (X : ℝ)) ^ α :=
        mul_le_mul_of_nonneg_left h2k_le_r (by positivity)
    _ = ((C₀ : ℝ) / (M : ℝ)) * ((2 : ℝ) ^ α * (X : ℝ) ^ α) := by rw [h2X_split]
    _ ≤ ((C₀ : ℝ) / (M : ℝ)) * (2 * (X : ℝ) ^ α) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2α_le (by positivity)) (by positivity)
    _ = (2 * (C₀ : ℝ) / (M : ℝ)) * (X : ℝ) ^ α := by ring

/-- `11`-free Fibonacci counting bound: `Z(X) ≤ 4 · X^{7/10}` for all `X ≥ 1`. -/
theorem mahlerZCount_le_fib_070 (X : ℕ) (hX : 1 ≤ X) :
    (mahlerZCount X : ℝ) ≤ 4 * (X : ℝ) ^ (7 / 10 : ℝ) := by
  have h := mahlerZCount_rpow_of_rational_bound X 81 50 50 81 10 7 (7 / 10 : ℝ)
    hX (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨no11CodeSet false (Nat.log 2 X + 1),
     fun ξ hξ => mahlerZ_code_mem_no11 ξ hξ _,
     by rw [(no11CodeSet_card_fib _).1]; exact fib_pure_nat_bound _⟩
  have hcoeff : (2 * (81 : ℝ) / (50 : ℝ)) ≤ 4 := by norm_num
  exact le_trans h (mul_le_mul_of_nonneg_right hcoeff (by positivity))

/-- `8`-state DFA counting bound via `u₁` (`301/200`): `Z(X) ≤ 16 · X^{59/100}` for all `X ≥ 1`. -/
theorem mahlerZCount_le_dfa_059 (X : ℕ) (hX : 1 ≤ X) :
    (mahlerZCount X : ℝ) ≤ 16 * (X : ℝ) ^ (59 / 100 : ℝ) := by
  have h := mahlerZCount_rpow_of_rational_bound X 301 200 14 103 100 59 (59 / 100 : ℝ)
    hX (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨mahlerDfaCodeSet 0 (Nat.log 2 X + 1),
     fun ξ hξ => mahlerZ_code_mem_dfa ξ hξ _,
     mahlerDfaCodeSet_card_bound_301_200 _⟩
  have hcoeff : (2 * (103 : ℝ) / (14 : ℝ)) ≤ 16 := by norm_num
  exact le_trans h (mul_le_mul_of_nonneg_right hcoeff (by positivity))

/-- **Main `8`-state `F_5`-DFA Counting Theorem (`u₂`, `1502/1000`)**:
`Z(X) ≤ 16 · X^{587/1000}` for every `X ≥ 1` — smashing Mahler (1968)'s `0.70` exponent
by over `0.113` and coming within `0.0019` of `log_2(3/2)`! -/
theorem mahlerZCount_le_dfa_0587 (X : ℕ) (hX : 1 ≤ X) :
    (mahlerZCount X : ℝ) ≤ 16 * (X : ℝ) ^ (587 / 1000 : ℝ) := by
  have h := mahlerZCount_rpow_of_rational_bound X 1502 1000 104 791 46 27 (587 / 1000 : ℝ)
    hX (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨mahlerDfaCodeSet 0 (Nat.log 2 X + 1),
     fun ξ hξ => mahlerZ_code_mem_dfa ξ hξ _,
     mahlerDfaCodeSet_card_bound_1502_1000 _⟩
  have hcoeff : (2 * (791 : ℝ) / (104 : ℝ)) ≤ 16 := by norm_num
  exact le_trans h (mul_le_mul_of_nonneg_right hcoeff (by positivity))

/-! ### Part 3C: Kernel-Verified Elimination of Small Floors `1 ≤ ⌊ξ⌋ ≤ 1024` -/

/-- Run the `8`-state `F_5`-avoiding DFA for `fuel` steps along the `mahlerStep` orbit starting
at integer `g` in state `s`. Returns `none` as soon as a forbidden word in `F_5` is hit. -/
def mahlerDfaRunOrbit : ℕ → Fin 8 → ℕ → Option (Fin 8)
  | 0, s, _ => some s
  | fuel + 1, s, g =>
      match mahlerDfaStep s (decide (g % 2 = 1)) with
      | some s' => mahlerDfaRunOrbit fuel s' (mahlerStep g)
      | none => none

/-- Any Mahler `Z`-number survives `mahlerDfaRunOrbit` for EVERY `fuel : ℕ`. -/
theorem mahlerZ_dfaRunOrbit_isSome (ξ : ℝ) (hξ : IsMahlerZNumber ξ) (fuel : ℕ) :
    (mahlerDfaRunOrbit fuel 0 (Nat.floor ξ)).isSome = true := by
  have haux : ∀ fuel n (s : Fin 8),
      mahlerDfaStateInv (Nat.floor ξ) n s →
      (mahlerDfaRunOrbit fuel s (mahlerIter n (Nat.floor ξ))).isSome = true := by
    intro fuel
    induction fuel with
    | zero =>
      intro n s _
      rfl
    | succ fuel ih =>
      intro n s hinv
      obtain ⟨s', hstep, hinv'⟩ := mahlerDfaStep_of_mahlerZ ξ hξ n s hinv
      simp only [mahlerDfaRunOrbit, hstep, ← mahlerIter_succ]
      exact ih (n + 1) s' hinv'
  simpa [mahlerIter_zero] using haux fuel 0 0 (by simp [mahlerDfaStateInv])

/-- Binary-tree boolean verifier (depth `d`) checking that every integer `g ∈ [lo, lo + 2^d)`
is rejected by `mahlerDfaRunOrbit` within `fuel` steps. -/
def mahlerDfaRejectsBlock (fuel : ℕ) : ℕ → ℕ → Bool
  | 0, lo => (mahlerDfaRunOrbit fuel 0 lo).isNone
  | d + 1, lo =>
      mahlerDfaRejectsBlock fuel d lo &&
      mahlerDfaRejectsBlock fuel d (lo + 2 ^ d)

theorem mahlerDfaRejectsBlock_spec (fuel d lo : ℕ)
    (hrej : mahlerDfaRejectsBlock fuel d lo = true)
    (g : ℕ) (hlo : lo ≤ g) (hhi : g < lo + 2 ^ d) :
    (mahlerDfaRunOrbit fuel 0 g).isNone = true := by
  induction d generalizing lo with
  | zero =>
    have hg : g = lo := by omega
    simpa [mahlerDfaRejectsBlock, hg] using hrej
  | succ d ih =>
    simp only [mahlerDfaRejectsBlock, Bool.and_eq_true] at hrej
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; ring
    by_cases hlt : g < lo + 2 ^ d
    · exact ih lo hrej.1 hlo hlt
    · exact ih (lo + 2 ^ d) hrej.2 (by omega) (by omega)

theorem mahlerZ_floor_gt_of_rejectsBlock (fuel d : ℕ)
    (hrej : mahlerDfaRejectsBlock fuel d 1 = true)
    (ξ : ℝ) (hξ : IsMahlerZNumber ξ) : 2 ^ d < Nat.floor ξ := by
  by_contra hle
  have hpos := mahlerZ_floor_pos ξ hξ
  have hnone := mahlerDfaRejectsBlock_spec fuel d 1 hrej (Nat.floor ξ) hpos (by omega)
  have hsome := mahlerZ_dfaRunOrbit_isSome ξ hξ fuel
  cases h : mahlerDfaRunOrbit fuel 0 (Nat.floor ξ) <;> simp [h] at hnone hsome

/-- Kernel-verified elimination of ALL floors `⌊ξ⌋ ∈ [1, 1024]` (`mahlerZCount 1024 = 0`). -/
theorem mahlerZ_no_floor_le_1024 (ξ : ℝ) (hξ : IsMahlerZNumber ξ) : 1024 < Nat.floor ξ := by
  have h := mahlerZ_floor_gt_of_rejectsBlock 30 10 (by decide) ξ hξ
  omega

/-- Kernel-verified elimination of ALL floors `⌊ξ⌋ ∈ [1, 1000]` (`mahlerZCount 1000 = 0`). -/
theorem mahlerZ_no_floor_le_1000 (ξ : ℝ) (hξ : IsMahlerZNumber ξ) : 1000 < Nat.floor ξ := by
  have h := mahlerZ_no_floor_le_1024 ξ hξ
  omega

/-- Kernel-verified elimination of ALL floors `⌊ξ⌋ ∈ [1, 100]` (`mahlerZCount 100 = 0`). -/
theorem mahlerZ_no_floor_le_100 (ξ : ℝ) (hξ : IsMahlerZNumber ξ) : 100 < Nat.floor ξ := by
  have h := mahlerZ_no_floor_le_1024 ξ hξ
  omega

theorem mahlerZCount_100_eq_zero : mahlerZCount 100 = 0 := by
  unfold mahlerZCount mahlerZFloorSet
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro g hg
  rw [Finset.mem_Icc] at hg
  rintro ⟨ξ, hξ, rfl⟩
  have := mahlerZ_no_floor_le_100 ξ hξ
  omega

theorem mahlerZCount_1000_eq_zero : mahlerZCount 1000 = 0 := by
  unfold mahlerZCount mahlerZFloorSet
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro g hg
  rw [Finset.mem_Icc] at hg
  rintro ⟨ξ, hξ, rfl⟩
  have := mahlerZ_no_floor_le_1000 ξ hξ
  omega

theorem mahlerZCount_1024_eq_zero : mahlerZCount 1024 = 0 := by
  unfold mahlerZCount mahlerZFloorSet
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro g hg
  rw [Finset.mem_Icc] at hg
  rintro ⟨ξ, hξ, rfl⟩
  have := mahlerZ_no_floor_le_1024 ξ hξ
  omega

end PureNatDFABoundsAndElimination

/-!
## §4. General Flatto–Lagarias–Pollington (1995) Theorem & Strict `p < q^2` Upgrade
-/

section GeneralFlattoLagariasPollington

/-- The `n`-th orbit point `ξ * (p / q)^n`. -/
noncomputable def flpOrbit (p q : ℕ) (ξ : ℝ) (n : ℕ) : ℝ :=
  ξ * ((p : ℝ) / (q : ℝ)) ^ n

/-- The `n`-th integer part `⌊ξ * (p / q)^n⌋` along the base-`p/q` orbit. -/
noncomputable def flpFloor (p q : ℕ) (ξ : ℝ) (n : ℕ) : ℕ :=
  Nat.floor (flpOrbit p q ξ n)

/-- The `n`-th fractional part `Int.fract (ξ * (p / q)^n)` along the base-`p/q` orbit. -/
noncomputable def flpFract (p q : ℕ) (ξ : ℝ) (n : ℕ) : ℝ :=
  Int.fract (flpOrbit p q ξ n)

/-- The `n`-th base-`q` residue digit `⌊ξ * (p / q)^n⌋ % q`. -/
noncomputable def flpDigit (p q : ℕ) (ξ : ℝ) (n : ℕ) : ℕ :=
  flpFloor p q ξ n % q

/-- The `n`-th integer carry `g_{n+1} - p * (g_n / q)`. -/
noncomputable def flpCarry (p q : ℕ) (ξ : ℝ) (n : ℕ) : ℤ :=
  (flpFloor p q ξ (n + 1) : ℤ) - (p : ℤ) * ((flpFloor p q ξ n / q : ℕ) : ℤ)

private lemma flpFloor_add_fract (p q : ℕ) (ξ : ℝ) (hξ : 0 < ξ) (n : ℕ) :
    (flpFloor p q ξ n : ℝ) + flpFract p q ξ n = flpOrbit p q ξ n := by
  have hx : 0 ≤ flpOrbit p q ξ n := by
    unfold flpOrbit
    positivity
  have hcast : (flpFloor p q ξ n : ℝ) = (⌊flpOrbit p q ξ n⌋ : ℝ) := by
    unfold flpFloor
    exact_mod_cast (Int.natCast_floor_eq_floor hx)
  rw [hcast, flpFract, Int.fract]
  ring

private lemma flpCarry_identity (p q : ℕ) (hq : 0 < q) (ξ : ℝ) (hξ : 0 < ξ) (n : ℕ) :
    (q : ℝ) * (flpCarry p q ξ n : ℝ) =
      (p : ℝ) * (flpDigit p q ξ n : ℝ) + (p : ℝ) * flpFract p q ξ n -
      (q : ℝ) * flpFract p q ξ (n + 1) := by
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hq
  have h0 := flpFloor_add_fract p q ξ hξ n
  have h1 := flpFloor_add_fract p q ξ hξ (n + 1)
  have hstep : (q : ℝ) * flpOrbit p q ξ (n + 1) = (p : ℝ) * flpOrbit p q ξ n := by
    unfold flpOrbit
    rw [pow_succ]
    field_simp
  have hdivmod : (flpFloor p q ξ n : ℝ) =
      (q : ℝ) * ((flpFloor p q ξ n / q : ℕ) : ℝ) + (flpDigit p q ξ n : ℝ) := by
    have hnat : q * (flpFloor p q ξ n / q) + flpDigit p q ξ n = flpFloor p q ξ n := by
      unfold flpDigit
      exact Nat.div_add_mod _ _
    exact_mod_cast hnat.symm
  rw [← h0, ← h1, hdivmod] at hstep
  unfold flpCarry
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast]
  linarith

private lemma flpFloor_step_int (p q : ℕ) (ξ : ℝ) (n : ℕ) :
    (q : ℤ) * (flpFloor p q ξ (n + 1) : ℤ) =
      (p : ℤ) * (flpFloor p q ξ n : ℤ) +
      ((q : ℤ) * flpCarry p q ξ n - (p : ℤ) * (flpDigit p q ξ n : ℤ)) := by
  have hnat : q * (flpFloor p q ξ n / q) + flpDigit p q ξ n = flpFloor p q ξ n := by
    unfold flpDigit
    exact Nat.div_add_mod _ _
  have hint : (q : ℤ) * ((flpFloor p q ξ n / q : ℕ) : ℤ) + (flpDigit p q ξ n : ℤ) =
      (flpFloor p q ξ n : ℤ) := by
    exact_mod_cast hnat
  rw [← hint]
  unfold flpCarry
  ring

/-- Carry uniqueness: whenever `b - a ≤ 1 / p` (with `2 ≤ q < p`), the integer carry
`flpCarry p q ξ n` is uniquely determined by the base-`q` residue digit `flpDigit p q ξ n`. -/
private lemma flp_carry_unique_of_le_inv_p (p q : ℕ) (hq : 2 ≤ q) (hqp : q < p)
    (ξ a b : ℝ) (hξ : 0 < ξ)
    (hab : ∀ n : ℕ, a ≤ flpFract p q ξ n ∧ flpFract p q ξ n ≤ b)
    (hba : b - a ≤ 1 / (p : ℝ))
    (m n : ℕ) (hdig : flpDigit p q ξ m = flpDigit p q ξ n) :
    flpCarry p q ξ m = flpCarry p q ξ n := by
  have hqpos : 0 < q := by omega
  have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hqposR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqpos
  have hm := flpCarry_identity p q hqpos ξ hξ m
  have hn := flpCarry_identity p q hqpos ξ hξ n
  rw [hdig] at hm
  have hdiff : (q : ℝ) * ((flpCarry p q ξ m - flpCarry p q ξ n : ℤ) : ℝ) =
      (p : ℝ) * (flpFract p q ξ m - flpFract p q ξ n) -
      (q : ℝ) * (flpFract p q ξ (m + 1) - flpFract p q ξ (n + 1)) := by
    push_cast
    linarith
  have hrm : |flpFract p q ξ m - flpFract p q ξ n| ≤ b - a := by
    rw [abs_le]
    exact ⟨by linarith [(hab m).1, (hab n).2], by linarith [(hab m).2, (hab n).1]⟩
  have hrm1 : |flpFract p q ξ (m + 1) - flpFract p q ξ (n + 1)| ≤ b - a := by
    rw [abs_le]
    exact ⟨by linarith [(hab (m + 1)).1, (hab (n + 1)).2],
           by linarith [(hab (m + 1)).2, (hab (n + 1)).1]⟩
  have habs_le : (q : ℝ) * |((flpCarry p q ξ m - flpCarry p q ξ n : ℤ) : ℝ)| ≤
      ((p : ℝ) + (q : ℝ)) * (b - a) := by
    have htri : |(p : ℝ) * (flpFract p q ξ m - flpFract p q ξ n) -
        (q : ℝ) * (flpFract p q ξ (m + 1) - flpFract p q ξ (n + 1))| ≤
        |(p : ℝ) * (flpFract p q ξ m - flpFract p q ξ n)| +
        |(q : ℝ) * (flpFract p q ξ (m + 1) - flpFract p q ξ (n + 1))| :=
      abs_sub _ _
    have hmul : |(q : ℝ) * ((flpCarry p q ξ m - flpCarry p q ξ n : ℤ) : ℝ)| =
        (q : ℝ) * |((flpCarry p q ξ m - flpCarry p q ξ n : ℤ) : ℝ)| := by
      rw [abs_mul, abs_of_pos hqposR]
    rw [← hmul, hdiff]
    calc |(p : ℝ) * (flpFract p q ξ m - flpFract p q ξ n) -
            (q : ℝ) * (flpFract p q ξ (m + 1) - flpFract p q ξ (n + 1))|
        ≤ |(p : ℝ) * (flpFract p q ξ m - flpFract p q ξ n)| +
          |(q : ℝ) * (flpFract p q ξ (m + 1) - flpFract p q ξ (n + 1))| := htri
      _ = (p : ℝ) * |flpFract p q ξ m - flpFract p q ξ n| +
          (q : ℝ) * |flpFract p q ξ (m + 1) - flpFract p q ξ (n + 1)| := by
          rw [abs_mul, abs_mul, abs_of_pos hppos, abs_of_pos hqposR]
      _ ≤ (p : ℝ) * (b - a) + (q : ℝ) * (b - a) := by
          gcongr
      _ = ((p : ℝ) + (q : ℝ)) * (b - a) := by ring
  have hpq_lt : (p : ℝ) + (q : ℝ) < (p : ℝ) * (q : ℝ) := by
    have hnat : p + q < p * q := by nlinarith
    exact_mod_cast hnat
  have hlt_q : (q : ℝ) * |((flpCarry p q ξ m - flpCarry p q ξ n : ℤ) : ℝ)| < (q : ℝ) := by
    have h1 : ((p : ℝ) + (q : ℝ)) * (b - a) ≤ ((p : ℝ) + (q : ℝ)) * (1 / (p : ℝ)) :=
      mul_le_mul_of_nonneg_left hba (by positivity)
    have h2 : ((p : ℝ) + (q : ℝ)) * (1 / (p : ℝ)) < (q : ℝ) := by
      rw [mul_one_div, div_lt_iff₀ hppos]
      linarith
    linarith
  have hlt1 : |((flpCarry p q ξ m - flpCarry p q ξ n : ℤ) : ℝ)| < 1 := by
    nlinarith
  have hltZ : |flpCarry p q ξ m - flpCarry p q ξ n| < 1 := by
    have hcast : ((|flpCarry p q ξ m - flpCarry p q ξ n| : ℤ) : ℝ) < (1 : ℤ) := by
      simpa using hlt1
    exact_mod_cast hcast
  rw [abs_lt] at hltZ
  omega

/-- Canonical digit-indexed carry map `cFun d` when `b - a ≤ 1 / p`. -/
private noncomputable def flpCarryOfDigit (p q : ℕ) (ξ : ℝ) (d : ℕ) : ℤ :=
  if h : ∃ n : ℕ, flpDigit p q ξ n = d then flpCarry p q ξ (Classical.choose h) else 0

/-- Canonical digit shift `γ(d) = (q * c(d) - p * d) / p`. -/
private noncomputable def flpGammaOfDigit (p q : ℕ) (ξ : ℝ) (d : ℕ) : ℝ :=
  ((q : ℝ) * (flpCarryOfDigit p q ξ d : ℝ) - (p : ℝ) * (d : ℝ)) / (p : ℝ)

private lemma flpCarry_eq_ofDigit (p q : ℕ) (hq : 2 ≤ q) (hqp : q < p)
    (ξ a b : ℝ) (hξ : 0 < ξ)
    (hab : ∀ n : ℕ, a ≤ flpFract p q ξ n ∧ flpFract p q ξ n ≤ b)
    (hba : b - a ≤ 1 / (p : ℝ)) (n : ℕ) :
    flpCarry p q ξ n = flpCarryOfDigit p q ξ (flpDigit p q ξ n) := by
  have hex : ∃ m : ℕ, flpDigit p q ξ m = flpDigit p q ξ n := ⟨n, rfl⟩
  unfold flpCarryOfDigit
  simp only [hex, ↓reduceDIte]
  exact flp_carry_unique_of_le_inv_p p q hq hqp ξ a b hξ hab hba n (Classical.choose hex)
    (Classical.choose_spec hex).symm

private lemma flpFract_eq_gamma_add (p q : ℕ) (hq : 2 ≤ q) (hqp : q < p)
    (ξ a b : ℝ) (hξ : 0 < ξ)
    (hab : ∀ n : ℕ, a ≤ flpFract p q ξ n ∧ flpFract p q ξ n ≤ b)
    (hba : b - a ≤ 1 / (p : ℝ)) (n : ℕ) :
    flpFract p q ξ n =
      flpGammaOfDigit p q ξ (flpDigit p q ξ n) +
      ((q : ℝ) / (p : ℝ)) * flpFract p q ξ (n + 1) := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  have hid := flpCarry_identity p q (by omega) ξ hξ n
  rw [flpCarry_eq_ofDigit p q hq hqp ξ a b hξ hab hba n] at hid
  unfold flpGammaOfDigit
  field_simp
  linarith

private lemma flpFract_telescoping (p q : ℕ) (hq : 2 ≤ q) (hqp : q < p)
    (ξ a b : ℝ) (hξ : 0 < ξ)
    (hab : ∀ n : ℕ, a ≤ flpFract p q ξ n ∧ flpFract p q ξ n ≤ b)
    (hba : b - a ≤ 1 / (p : ℝ)) (n k : ℕ) :
    flpFract p q ξ n =
      (∑ j ∈ Finset.range k,
        ((q : ℝ) / (p : ℝ)) ^ j * flpGammaOfDigit p q ξ (flpDigit p q ξ (n + j))) +
      ((q : ℝ) / (p : ℝ)) ^ k * flpFract p q ξ (n + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hstep := flpFract_eq_gamma_add p q hq hqp ξ a b hξ hab hba (n + k)
    have hadd : n + (k + 1) = n + k + 1 := by omega
    rw [hadd, ih, hstep, pow_succ]
    ring

private lemma flpGamma_sep_ge_inv_p (p q : ℕ) (hq : 2 ≤ q) (hqp : q < p) (hcop : Nat.Coprime p q)
    (ξ : ℝ) (d₁ d₂ : ℕ) (hd₁ : d₁ < q) (hd₂ : d₂ < q) (hne : d₁ ≠ d₂) :
    1 / (p : ℝ) ≤ |flpGammaOfDigit p q ξ d₁ - flpGammaOfDigit p q ξ d₂| := by
  have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  let N : ℤ := (q : ℤ) * (flpCarryOfDigit p q ξ d₁ - flpCarryOfDigit p q ξ d₂) -
      (p : ℤ) * ((d₁ : ℤ) - (d₂ : ℤ))
  have hN_ne : N ≠ 0 := by
    intro h0
    have heq : (q : ℤ) * (flpCarryOfDigit p q ξ d₁ - flpCarryOfDigit p q ξ d₂) =
        (p : ℤ) * ((d₁ : ℤ) - (d₂ : ℤ)) := by
      dsimp only [N] at h0; linarith
    have hdvd : (q : ℤ) ∣ (p : ℤ) * ((d₁ : ℤ) - (d₂ : ℤ)) := ⟨_, heq.symm⟩
    have hcopZ : IsCoprime (q : ℤ) (p : ℤ) := by exact_mod_cast hcop.symm.isCoprime
    obtain ⟨m, hm⟩ := hcopZ.dvd_of_dvd_mul_left hdvd
    have hlt1 : (d₁ : ℤ) - (d₂ : ℤ) < (q : ℤ) := by omega
    have hlt2 : -(q : ℤ) < (d₁ : ℤ) - (d₂ : ℤ) := by omega
    have hqposZ : (0 : ℤ) < (q : ℤ) := by omega
    have hm0 : m = 0 := by nlinarith
    rw [hm0, mul_zero] at hm
    exact hne (by omega)
  have hN_abs : (1 : ℝ) ≤ |(N : ℝ)| := by
    have h1Z : (1 : ℤ) ≤ |N| := by
      rcases lt_or_gt_of_ne hN_ne with h | h
      · rw [abs_of_neg h]; omega
      · rw [abs_of_pos h]; omega
    have h1R : ((1 : ℤ) : ℝ) ≤ ((|N| : ℤ) : ℝ) := by exact_mod_cast h1Z
    simpa using h1R
  have hdiff : flpGammaOfDigit p q ξ d₁ - flpGammaOfDigit p q ξ d₂ = (N : ℝ) / (p : ℝ) := by
    unfold flpGammaOfDigit
    dsimp only [N]
    push_cast
    ring
  rw [hdiff, abs_div, abs_of_pos hppos]
  exact div_le_div_of_nonneg_right hN_abs (le_of_lt hppos)

/-- Whenever `b - a ≤ 1 / p` (with coprime `2 ≤ q < p`), at most TWO distinct residue digits
`mod q` occur along the orbit. -/
private lemma flp_at_most_two_digits_of_le_inv_p (p q : ℕ) (hq : 2 ≤ q) (hqp : q < p)
    (hcop : Nat.Coprime p q) (ξ a b : ℝ) (hξ : 0 < ξ)
    (hab : ∀ n : ℕ, a ≤ flpFract p q ξ n ∧ flpFract p q ξ n ≤ b)
    (hba : b - a ≤ 1 / (p : ℝ)) :
    ∃ d₀ d₁ : ℕ,
      (∀ n : ℕ, flpDigit p q ξ n = d₀ ∨ flpDigit p q ξ n = d₁) ∧
      (d₀ ≠ d₁ →
        (∃ n, flpDigit p q ξ n = d₀) ∧ (∃ n, flpDigit p q ξ n = d₁) ∧
        flpGammaOfDigit p q ξ d₀ < flpGammaOfDigit p q ξ d₁ ∧
        1 / (p : ℝ) ≤ flpGammaOfDigit p q ξ d₁ - flpGammaOfDigit p q ξ d₀) := by
  have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hqposR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hqpR : (q : ℝ) < (p : ℝ) := by exact_mod_cast hqp
  have hgamma_range : ∀ m n : ℕ,
      |flpGammaOfDigit p q ξ (flpDigit p q ξ m) - flpGammaOfDigit p q ξ (flpDigit p q ξ n)| <
        2 / (p : ℝ) := by
    intro m n
    have hm := flpFract_eq_gamma_add p q hq hqp ξ a b hξ hab hba m
    have hn := flpFract_eq_gamma_add p q hq hqp ξ a b hξ hab hba n
    have hdiff : flpGammaOfDigit p q ξ (flpDigit p q ξ m) -
        flpGammaOfDigit p q ξ (flpDigit p q ξ n) =
        (flpFract p q ξ m - flpFract p q ξ n) -
        ((q : ℝ) / (p : ℝ)) * (flpFract p q ξ (m + 1) - flpFract p q ξ (n + 1)) := by linarith
    have h1 : |flpFract p q ξ m - flpFract p q ξ n| ≤ b - a := by
      rw [abs_le]
      exact ⟨by linarith [(hab m).1, (hab n).2], by linarith [(hab m).2, (hab n).1]⟩
    have h2 : |flpFract p q ξ (m + 1) - flpFract p q ξ (n + 1)| ≤ b - a := by
      rw [abs_le]
      exact ⟨by linarith [(hab (m + 1)).1, (hab (n + 1)).2],
             by linarith [(hab (m + 1)).2, (hab (n + 1)).1]⟩
    have hqp_lt1 : (q : ℝ) / (p : ℝ) < 1 := (div_lt_one hppos).2 hqpR
    have habs : |flpGammaOfDigit p q ξ (flpDigit p q ξ m) -
        flpGammaOfDigit p q ξ (flpDigit p q ξ n)| ≤ (1 + (q : ℝ) / (p : ℝ)) * (b - a) := by
      rw [hdiff]
      calc |(flpFract p q ξ m - flpFract p q ξ n) -
              ((q : ℝ) / (p : ℝ)) * (flpFract p q ξ (m + 1) - flpFract p q ξ (n + 1))|
          ≤ |flpFract p q ξ m - flpFract p q ξ n| +
            |((q : ℝ) / (p : ℝ)) * (flpFract p q ξ (m + 1) - flpFract p q ξ (n + 1))| :=
            abs_sub _ _
        _ = |flpFract p q ξ m - flpFract p q ξ n| +
            ((q : ℝ) / (p : ℝ)) * |flpFract p q ξ (m + 1) - flpFract p q ξ (n + 1)| := by
            rw [abs_mul, abs_of_pos (div_pos hqposR hppos)]
        _ ≤ (b - a) + ((q : ℝ) / (p : ℝ)) * (b - a) := by gcongr
        _ = (1 + (q : ℝ) / (p : ℝ)) * (b - a) := by ring
    have hle2 : (1 + (q : ℝ) / (p : ℝ)) * (b - a) ≤ (1 + (q : ℝ) / (p : ℝ)) * (1 / (p : ℝ)) :=
      mul_le_mul_of_nonneg_left hba (by positivity)
    have hlt2 : (1 + (q : ℝ) / (p : ℝ)) * (1 / (p : ℝ)) < 2 / (p : ℝ) := by
      have : 1 + (q : ℝ) / (p : ℝ) < 2 := by linarith
      have hpos_inv : (0 : ℝ) < 1 / (p : ℝ) := by positivity
      calc (1 + (q : ℝ) / (p : ℝ)) * (1 / (p : ℝ))
          < 2 * (1 / (p : ℝ)) := mul_lt_mul_of_pos_right this hpos_inv
        _ = 2 / (p : ℝ) := by ring
    linarith
  set dA := flpDigit p q ξ 0
  by_cases hconst : ∀ n : ℕ, flpDigit p q ξ n = dA
  · exact ⟨dA, dA, fun n => Or.inl (hconst n), fun h => (h rfl).elim⟩
  · push Not at hconst
    obtain ⟨nB, hnB⟩ := hconst
    set dB := flpDigit p q ξ nB
    have hAB : dA ≠ dB := hnB.symm
    have hdig_lt : ∀ n : ℕ, flpDigit p q ξ n < q := fun n => Nat.mod_lt _ (by omega)
    have hall : ∀ n : ℕ, flpDigit p q ξ n = dA ∨ flpDigit p q ξ n = dB := by
      intro n
      by_contra hneither
      push Not at hneither
      obtain ⟨hneqA, hneqB⟩ := hneither
      set dC := flpDigit p q ξ n
      have sAB := flpGamma_sep_ge_inv_p p q hq hqp hcop ξ dA dB (hdig_lt 0) (hdig_lt nB) hAB
      have sAC := flpGamma_sep_ge_inv_p p q hq hqp hcop ξ dA dC (hdig_lt 0) (hdig_lt n) hneqA.symm
      have sBC := flpGamma_sep_ge_inv_p p q hq hqp hcop ξ dB dC (hdig_lt nB) (hdig_lt n) hneqB.symm
      have rAB := hgamma_range 0 nB
      have rAC := hgamma_range 0 n
      have rBC := hgamma_range nB n
      set gA := flpGammaOfDigit p q ξ dA
      set gB := flpGammaOfDigit p q ξ dB
      set gC := flpGammaOfDigit p q ξ dC
      have hord : ∀ u v w : ℝ, u ≤ v → v ≤ w →
          1 / (p : ℝ) ≤ |u - v| → 1 / (p : ℝ) ≤ |v - w| → |u - w| < 2 / (p : ℝ) → False := by
        intro u v w huv hvw h1 h2 h3
        have h2p : 2 / (p : ℝ) = 1 / (p : ℝ) + 1 / (p : ℝ) := by ring
        rw [abs_of_nonpos (by linarith)] at h1 h2 h3
        linarith
      have hsym : ∀ u v : ℝ, |u - v| = |v - u| := abs_sub_comm
      rcases le_total gA gB with hAB' | hBA'
      · rcases le_total gB gC with hBC' | hCB'
        · exact hord gA gB gC hAB' hBC' sAB sBC rAC
        · rcases le_total gA gC with hAC' | hCA'
          · exact hord gA gC gB hAC' hCB' sAC (by rw [hsym]; exact sBC) rAB
          · exact hord gC gA gB hCA' hAB' (by rw [hsym]; exact sAC) sAB (by rw [hsym]; exact rBC)
      · rcases le_total gA gC with hAC' | hCA'
        · exact hord gB gA gC hBA' hAC' (by rw [hsym]; exact sAB) sAC rBC
        · rcases le_total gB gC with hBC' | hCB'
          · exact hord gB gC gA hBC' hCA' sBC (by rw [hsym]; exact sAC) (by rw [hsym]; exact rAB)
          · exact hord gC gB gA hCB' hBA' (by rw [hsym]; exact sBC) (by rw [hsym]; exact sAB)
              (by rw [hsym]; exact rAC)
    have hsepAB := flpGamma_sep_ge_inv_p p q hq hqp hcop ξ dA dB (hdig_lt 0) (hdig_lt nB) hAB
    rcases le_total (flpGammaOfDigit p q ξ dA) (flpGammaOfDigit p q ξ dB) with hle | hle
    · refine ⟨dA, dB, hall, fun _ => ⟨⟨0, rfl⟩, ⟨nB, rfl⟩, ?_, ?_⟩⟩
      · have : 1 / (p : ℝ) ≤ flpGammaOfDigit p q ξ dB - flpGammaOfDigit p q ξ dA := by
          rwa [abs_of_nonpos (by linarith), neg_sub] at hsepAB
        linarith [div_pos (one_pos : (0 : ℝ) < 1) hppos]
      · rwa [abs_of_nonpos (by linarith), neg_sub] at hsepAB
    · refine ⟨dB, dA, fun n => (hall n).symm, fun _ => ⟨⟨nB, rfl⟩, ⟨0, rfl⟩, ?_, ?_⟩⟩
      · have : 1 / (p : ℝ) ≤ flpGammaOfDigit p q ξ dA - flpGammaOfDigit p q ξ dB := by
          rwa [abs_of_nonneg (by linarith)] at hsepAB
        linarith [div_pos (one_pos : (0 : ℝ) < 1) hppos]
      · rwa [abs_of_nonneg (by linarith)] at hsepAB

/-- No base-`p/q` orbit (`coprime 2 ≤ q < p`, `ξ > 0`) can have an eventually periodic
`(digit, carry)` sequence. -/
private lemma flp_not_eventually_periodic (p q : ℕ) (hq : 2 ≤ q) (hqp : q < p)
    (hcop : Nat.Coprime p q) (ξ : ℝ) (hξ : 0 < ξ)
    (N₀ L : ℕ) (hL : 1 ≤ L)
    (hper_d : ∀ n ≥ N₀, flpDigit p q ξ (n + L) = flpDigit p q ξ n)
    (hper_c : ∀ n ≥ N₀, flpCarry p q ξ (n + L) = flpCarry p q ξ n) : False := by
  let e : ℕ → ℤ := fun n => (q : ℤ) * flpCarry p q ξ n - (p : ℤ) * (flpDigit p q ξ n : ℤ)
  have he_per : ∀ n ≥ N₀, e (n + L) = e n := by
    intro n hn
    dsimp only [e]
    rw [hper_c n hn, hper_d n hn]
  have he_shift : ∀ m j : ℕ, e (N₀ + m * L + j) = e (N₀ + j) := by
    intro m
    induction m with
    | zero => intro j; simp
    | succ m ih =>
      intro j
      have hidx : N₀ + (m + 1) * L + j = (N₀ + m * L + j) + L := by ring
      rw [hidx, he_per _ (by omega), ih j]
  have hL_step : ∃ A : ℤ, ∀ m : ℕ,
      (q : ℤ) ^ L * (flpFloor p q ξ (N₀ + (m + 1) * L) : ℤ) =
        (p : ℤ) ^ L * (flpFloor p q ξ (N₀ + m * L) : ℤ) + A := by
    have haux : ∀ t : ℕ, ∃ A : ℤ, ∀ m : ℕ,
        (q : ℤ) ^ t * (flpFloor p q ξ (N₀ + m * L + t) : ℤ) =
          (p : ℤ) ^ t * (flpFloor p q ξ (N₀ + m * L) : ℤ) + A := by
      intro t
      induction t with
      | zero => exact ⟨0, fun m => by simp⟩
      | succ t ih =>
        obtain ⟨A, hA⟩ := ih
        refine ⟨(p : ℤ) * A + (q : ℤ) ^ t * e (N₀ + t), fun m => ?_⟩
        have hstep := flpFloor_step_int p q ξ (N₀ + m * L + t)
        have he_eq : (q : ℤ) * flpCarry p q ξ (N₀ + m * L + t) -
            (p : ℤ) * (flpDigit p q ξ (N₀ + m * L + t) : ℤ) = e (N₀ + t) := by
          exact he_shift m t
        rw [he_eq] at hstep
        have hidx : N₀ + m * L + (t + 1) = N₀ + m * L + t + 1 := by omega
        rw [hidx]
        calc (q : ℤ) ^ (t + 1) * (flpFloor p q ξ (N₀ + m * L + t + 1) : ℤ)
            = (q : ℤ) ^ t * ((q : ℤ) * (flpFloor p q ξ (N₀ + m * L + t + 1) : ℤ)) := by
              rw [pow_succ]; ring
          _ = (q : ℤ) ^ t * ((p : ℤ) * (flpFloor p q ξ (N₀ + m * L + t) : ℤ) + e (N₀ + t)) := by
              rw [hstep]
          _ = (p : ℤ) * ((q : ℤ) ^ t * (flpFloor p q ξ (N₀ + m * L + t) : ℤ)) +
              (q : ℤ) ^ t * e (N₀ + t) := by ring
          _ = (p : ℤ) * ((p : ℤ) ^ t * (flpFloor p q ξ (N₀ + m * L) : ℤ) + A) +
              (q : ℤ) ^ t * e (N₀ + t) := by rw [hA m]
          _ = (p : ℤ) ^ (t + 1) * (flpFloor p q ξ (N₀ + m * L) : ℤ) +
              ((p : ℤ) * A + (q : ℤ) ^ t * e (N₀ + t)) := by rw [pow_succ]; ring
    obtain ⟨A, hA⟩ := haux L
    refine ⟨A, fun m => ?_⟩
    have hidx : N₀ + (m + 1) * L = N₀ + m * L + L := by ring
    rw [hidx]
    exact hA m
  obtain ⟨A, hA⟩ := hL_step
  let B : ℕ → ℤ := fun m => ((p : ℤ) ^ L - (q : ℤ) ^ L) * (flpFloor p q ξ (N₀ + m * L) : ℤ) + A
  have hB_rec : ∀ m : ℕ, (q : ℤ) ^ L * B (m + 1) = (p : ℤ) ^ L * B m := by
    intro m
    dsimp only [B]
    have hAm := hA m
    calc (q : ℤ) ^ L * (((p : ℤ) ^ L - (q : ℤ) ^ L) * (flpFloor p q ξ (N₀ + (m + 1) * L) : ℤ) + A)
        = ((p : ℤ) ^ L - (q : ℤ) ^ L) * ((q : ℤ) ^ L * (flpFloor p q ξ (N₀ + (m + 1) * L) : ℤ)) +
          (q : ℤ) ^ L * A := by ring
      _ = ((p : ℤ) ^ L - (q : ℤ) ^ L) * ((p : ℤ) ^ L * (flpFloor p q ξ (N₀ + m * L) : ℤ) + A) +
          (q : ℤ) ^ L * A := by rw [hAm]
      _ = (p : ℤ) ^ L * (((p : ℤ) ^ L - (q : ℤ) ^ L) * (flpFloor p q ξ (N₀ + m * L) : ℤ) + A) := by
          ring
  have hB_pow : ∀ m : ℕ, ((q : ℤ) ^ L) ^ m * B m = ((p : ℤ) ^ L) ^ m * B 0 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      calc ((q : ℤ) ^ L) ^ (m + 1) * B (m + 1)
          = ((q : ℤ) ^ L) ^ m * ((q : ℤ) ^ L * B (m + 1)) := by rw [pow_succ]; ring
        _ = ((q : ℤ) ^ L) ^ m * ((p : ℤ) ^ L * B m) := by rw [hB_rec m]
        _ = (p : ℤ) ^ L * (((q : ℤ) ^ L) ^ m * B m) := by ring
        _ = (p : ℤ) ^ L * (((p : ℤ) ^ L) ^ m * B 0) := by rw [ih]
        _ = ((p : ℤ) ^ L) ^ (m + 1) * B 0 := by rw [pow_succ]; ring
  have hB0_zero : B 0 = 0 := by
    by_contra hne
    have hqL_ge2 : (2 : ℤ) ≤ (q : ℤ) ^ L := by
      have hnat : 2 ≤ q ^ L := le_trans hq (Nat.le_self_pow (by omega) q)
      exact_mod_cast hnat
    let k : ℕ := (B 0).natAbs
    have hdvd : ((q : ℤ) ^ L) ^ k ∣ B 0 := by
      have hmul : ((q : ℤ) ^ L) ^ k ∣ ((p : ℤ) ^ L) ^ k * B 0 := ⟨B k, (hB_pow k).symm⟩
      have hcop_nat : Nat.Coprime ((q ^ L) ^ k) ((p ^ L) ^ k) :=
        ((hcop.symm.pow L L).pow k k)
      have hcopZ : IsCoprime (((q : ℤ) ^ L) ^ k) (((p : ℤ) ^ L) ^ k) := by
        exact_mod_cast hcop_nat.isCoprime
      exact hcopZ.dvd_of_dvd_mul_left hmul
    have hle_abs : ((q : ℤ) ^ L) ^ k ≤ |B 0| := by
      have hdvd_abs : ((q : ℤ) ^ L) ^ k ∣ |B 0| := by
        rcases le_or_gt 0 (B 0) with h | h
        · rw [abs_of_nonneg h]; exact hdvd
        · rw [abs_of_neg h]; exact dvd_neg.mpr hdvd
      exact Int.le_of_dvd (abs_pos.mpr hne) hdvd_abs
    have hpow_gt : (k : ℤ) < ((q : ℤ) ^ L) ^ k := by
      have h2 : k < 2 ^ k := Nat.lt_two_pow_self
      have hmono : (2 : ℤ) ^ k ≤ ((q : ℤ) ^ L) ^ k := pow_le_pow_left₀ (by norm_num) hqL_ge2 k
      have h2Z : (k : ℤ) < (2 : ℤ) ^ k := by exact_mod_cast h2
      linarith
    have hk_eq : (k : ℤ) = |B 0| := Int.natCast_natAbs (B 0)
    linarith
  have hB_all_zero : ∀ m : ℕ, B m = 0 := by
    intro m
    have h := hB_pow m
    rw [hB0_zero, mul_zero] at h
    have hqpos : ((q : ℤ) ^ L) ^ m ≠ 0 := by positivity
    exact (mul_eq_zero.mp h).resolve_left hqpos
  have hdiff_pos : (0 : ℤ) < (p : ℤ) ^ L - (q : ℤ) ^ L := by
    have hlt : q ^ L < p ^ L := Nat.pow_lt_pow_left hqp (by omega)
    have hltZ : (q : ℤ) ^ L < (p : ℤ) ^ L := by exact_mod_cast hlt
    linarith
  have hfloor_const : ∀ m : ℕ, flpFloor p q ξ (N₀ + m * L) = flpFloor p q ξ N₀ := by
    intro m
    have hm := hB_all_zero m
    have h0 := hB_all_zero 0
    simp only [B, zero_mul, add_zero] at hm h0
    have hmul : ((p : ℤ) ^ L - (q : ℤ) ^ L) * (flpFloor p q ξ (N₀ + m * L) : ℤ) =
        ((p : ℤ) ^ L - (q : ℤ) ^ L) * (flpFloor p q ξ N₀ : ℤ) := by linarith
    have heqZ : (flpFloor p q ξ (N₀ + m * L) : ℤ) = (flpFloor p q ξ N₀ : ℤ) :=
      mul_left_cancel₀ (ne_of_gt hdiff_pos) hmul
    exact_mod_cast heqZ
  -- Contradict unboundedness of `ξ * (p / q)^(N₀ + m * L)`
  have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hqposR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hqp_lt1 : (q : ℝ) / (p : ℝ) < 1 := (div_lt_one hppos).2 (by exact_mod_cast hqp)
  let M : ℝ := (flpFloor p q ξ N₀ : ℝ) + 1
  have hMpos : 0 < M := by positivity
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (div_pos hξ hMpos) hqp_lt1
  have hle_exp : m ≤ N₀ + m * L := by
    have : m ≤ m * L := Nat.le_mul_of_pos_right m (by omega)
    omega
  have hpow_le : ((q : ℝ) / (p : ℝ)) ^ (N₀ + m * L) ≤ ((q : ℝ) / (p : ℝ)) ^ m :=
    pow_le_pow_of_le_one (by positivity) (le_of_lt hqp_lt1) hle_exp
  have hpow_lt : ((q : ℝ) / (p : ℝ)) ^ (N₀ + m * L) < ξ / M := lt_of_le_of_lt hpow_le hm
  have hprod1 : ((q : ℝ) / (p : ℝ)) ^ (N₀ + m * L) * ((p : ℝ) / (q : ℝ)) ^ (N₀ + m * L) = 1 := by
    rw [← mul_pow]
    have : ((q : ℝ) / (p : ℝ)) * ((p : ℝ) / (q : ℝ)) = 1 := by field_simp
    rw [this, one_pow]
  have hgtM : M < flpOrbit p q ξ (N₀ + m * L) := by
    unfold flpOrbit
    have hpos_pq : 0 < ((p : ℝ) / (q : ℝ)) ^ (N₀ + m * L) := by positivity
    rw [lt_div_iff₀ hMpos] at hpow_lt
    have hmul := mul_lt_mul_of_pos_right hpow_lt hpos_pq
    have hLHS : ((q : ℝ) / (p : ℝ)) ^ (N₀ + m * L) * M * ((p : ℝ) / (q : ℝ)) ^ (N₀ + m * L) = M := by
      calc ((q : ℝ) / (p : ℝ)) ^ (N₀ + m * L) * M * ((p : ℝ) / (q : ℝ)) ^ (N₀ + m * L)
          = M * (((q : ℝ) / (p : ℝ)) ^ (N₀ + m * L) * ((p : ℝ) / (q : ℝ)) ^ (N₀ + m * L)) := by ring
        _ = M * 1 := by rw [hprod1]
        _ = M := mul_one M
    linarith
  have hltM : flpOrbit p q ξ (N₀ + m * L) < M := by
    have hlt := Nat.lt_floor_add_one (flpOrbit p q ξ (N₀ + m * L))
    change flpOrbit p q ξ (N₀ + m * L) < (flpFloor p q ξ (N₀ + m * L) : ℝ) + 1 at hlt
    rw [hfloor_const m] at hlt
    exact hlt
  linarith

/-- Length-`k` digit word `j ↦ flpDigit p q ξ (n + j)` taking values in `Fin q`. -/
private noncomputable def flpWord (p q : ℕ) (hq : 0 < q) (ξ : ℝ) (k n : ℕ) : Fin k → Fin q :=
  fun j => ⟨flpDigit p q ξ (n + j.val), Nat.mod_lt _ hq⟩

/-- Finite set of all length-`k` digit words appearing along the base-`p/q` orbit of `ξ`. -/
private noncomputable def flpWordSet (p q : ℕ) (hq : 0 < q) (ξ : ℝ) (k : ℕ) :
    Finset (Fin k → Fin q) :=
  Finset.univ.filter (fun w => ∃ n : ℕ, flpWord p q hq ξ k n = w)

/-- **General Flatto–Lagarias–Pollington Theorem (1995)**:
for EVERY coprime pair `p > q ≥ 2`, EVERY `ξ > 0`, and EVERY interval `[a, b]` containing
`{Int.fract (ξ * (p / q)^n) | n : ℕ}`, we have **`1 / p ≤ b - a`**. -/
theorem flp_range_ge_inv_p (p q : ℕ) (hq : 2 ≤ q) (hqp : q < p) (hcop : Nat.Coprime p q)
    (ξ a b : ℝ) (hξ : 0 < ξ)
    (hab : ∀ n : ℕ, a ≤ Int.fract (ξ * ((p : ℝ) / (q : ℝ)) ^ n) ∧
                    Int.fract (ξ * ((p : ℝ) / (q : ℝ)) ^ n) ≤ b) :
    1 / (p : ℝ) ≤ b - a := by
  by_contra hlt
  push Not at hlt
  have hba : b - a ≤ 1 / (p : ℝ) := le_of_lt hlt
  have hqpos : 0 < q := by omega
  have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hqposR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqpos
  have hab' : ∀ n : ℕ, a ≤ flpFract p q ξ n ∧ flpFract p q ξ n ≤ b := hab
  obtain ⟨d₀, d₁, hall, hsep⟩ :=
    flp_at_most_two_digits_of_le_inv_p p q hq hqp hcop ξ a b hξ hab' hba
  by_cases heq : d₀ = d₁
  · -- At most 1 digit occurs: orbit is periodic with period `L = 1`
    have hconst_d : ∀ n : ℕ, flpDigit p q ξ n = d₀ := fun n => by
      rcases hall n with h | h <;> omega
    exact flp_not_eventually_periodic p q hq hqp hcop ξ hξ 0 1 le_rfl
      (fun n _ => by rw [hconst_d (n + 1), hconst_d n])
      (fun n _ => flp_carry_unique_of_le_inv_p p q hq hqp ξ a b hξ hab' hba (n + 1) n
        (by rw [hconst_d (n + 1), hconst_d n]))
  · -- Exactly 2 digits `d₀ ≠ d₁` with `γ(d₁) - γ(d₀) ≥ 1 / p`
    obtain ⟨_, _, _, hgam⟩ := hsep heq
    let η : ℝ := ((p : ℝ) / (q : ℝ)) * (1 / (p : ℝ) - (b - a))
    have hη_pos : 0 < η := mul_pos (div_pos hppos hqposR) (by linarith)
    have hba_nonneg : 0 ≤ b - a := by linarith [(hab' 0).1, (hab' 0).2]
    have hqp_lt1 : (q : ℝ) / (p : ℝ) < 1 := (div_lt_one hppos).2 (by exact_mod_cast hqp)
    obtain ⟨k₀, hk₀⟩ := exists_pow_lt_of_lt_one (div_pos hη_pos (by linarith : (0 : ℝ) < b - a + 1)) hqp_lt1
    let k : ℕ := k₀ + 1
    have hk_bound : ((q : ℝ) / (p : ℝ)) ^ k * (b - a) < η := by
      have hpow_le : ((q : ℝ) / (p : ℝ)) ^ k ≤ ((q : ℝ) / (p : ℝ)) ^ k₀ :=
        pow_le_pow_of_le_one (by positivity) (le_of_lt hqp_lt1) (Nat.le_succ k₀)
      have h1 : ((q : ℝ) / (p : ℝ)) ^ k < η / (b - a + 1) := lt_of_le_of_lt hpow_le hk₀
      have h2 : ((q : ℝ) / (p : ℝ)) ^ k * (b - a + 1) < η :=
        (lt_div_iff₀ (by linarith : (0 : ℝ) < b - a + 1)).mp h1
      have hpow_pos : 0 < ((q : ℝ) / (p : ℝ)) ^ k := by positivity
      nlinarith
    -- Every length-`k` word has at most ONE left-extension
    let dropFirst : (Fin (k + 1) → Fin q) → (Fin k → Fin q) := fun w j => w j.succ
    let dropLast : (Fin (k + 1) → Fin q) → (Fin k → Fin q) := fun w j => w j.castSucc
    have hdropFirst_maps : ∀ w ∈ flpWordSet p q hqpos ξ (k + 1),
        dropFirst w ∈ flpWordSet p q hqpos ξ k := by
      intro w hw
      rw [flpWordSet, Finset.mem_filter] at hw ⊢
      obtain ⟨_, n, rfl⟩ := hw
      refine ⟨Finset.mem_univ _, n + 1, ?_⟩
      funext j
      apply Fin.ext
      change flpDigit p q ξ (n + 1 + j.val) = flpDigit p q ξ (n + (j.val + 1))
      rw [show n + 1 + j.val = n + (j.val + 1) by omega]
    have hdropFirst_inj : Set.InjOn dropFirst (flpWordSet p q hqpos ξ (k + 1) : Set _) := by
      intro w₁ hw₁ w₂ hw₂ hdrop
      rw [Finset.mem_coe, flpWordSet, Finset.mem_filter] at hw₁ hw₂
      obtain ⟨_, n, rfl⟩ := hw₁
      obtain ⟨_, m, rfl⟩ := hw₂
      have hsame_tail : ∀ j < k, flpDigit p q ξ (n + 1 + j) = flpDigit p q ξ (m + 1 + j) := by
        intro j hj
        have := congrArg (fun f => (f ⟨j, hj⟩).val) hdrop
        simpa [dropFirst, flpWord, add_assoc, add_comm, add_left_comm] using this
      have hsame_first : flpDigit p q ξ n = flpDigit p q ξ m := by
        by_contra hneq
        have ht1 := flpFract_telescoping p q hq hqp ξ a b hξ hab' hba (n + 1) k
        have ht2 := flpFract_telescoping p q hq hqp ξ a b hξ hab' hba (m + 1) k
        have hsum_eq :
            ∑ j ∈ Finset.range k,
              ((q : ℝ) / (p : ℝ)) ^ j * flpGammaOfDigit p q ξ (flpDigit p q ξ (n + 1 + j)) =
            ∑ j ∈ Finset.range k,
              ((q : ℝ) / (p : ℝ)) ^ j * flpGammaOfDigit p q ξ (flpDigit p q ξ (m + 1 + j)) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [hsame_tail j (Finset.mem_range.mp hj)]
        have habs_tail : |flpFract p q ξ (n + 1) - flpFract p q ξ (m + 1)| < η := by
          have hsub : flpFract p q ξ (n + 1) - flpFract p q ξ (m + 1) =
              ((q : ℝ) / (p : ℝ)) ^ k * (flpFract p q ξ (n + 1 + k) - flpFract p q ξ (m + 1 + k)) := by
            linarith
          have hfr : |flpFract p q ξ (n + 1 + k) - flpFract p q ξ (m + 1 + k)| ≤ b - a := by
            rw [abs_le]
            exact ⟨by linarith [(hab' (n + 1 + k)).1, (hab' (m + 1 + k)).2],
                   by linarith [(hab' (n + 1 + k)).2, (hab' (m + 1 + k)).1]⟩
          rw [hsub, abs_mul, abs_of_pos (by positivity)]
          exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hfr (by positivity)) hk_bound
        have hsep_pair : ∀ u v : ℕ, flpDigit p q ξ u = d₀ → flpDigit p q ξ v = d₁ →
            η ≤ flpFract p q ξ (u + 1) - flpFract p q ξ (v + 1) := by
          intro u v hu hv
          have hru := flpFract_eq_gamma_add p q hq hqp ξ a b hξ hab' hba u
          have hrv := flpFract_eq_gamma_add p q hq hqp ξ a b hξ hab' hba v
          rw [hu] at hru; rw [hv] at hrv
          have hsub : ((q : ℝ) / (p : ℝ)) * (flpFract p q ξ (u + 1) - flpFract p q ξ (v + 1)) =
              (flpFract p q ξ u - flpFract p q ξ v) +
              (flpGammaOfDigit p q ξ d₁ - flpGammaOfDigit p q ξ d₀) := by linarith
          have hge : 1 / (p : ℝ) - (b - a) ≤
              ((q : ℝ) / (p : ℝ)) * (flpFract p q ξ (u + 1) - flpFract p q ξ (v + 1)) := by
            linarith [(hab' u).1, (hab' v).2]
          dsimp only [η]
          have hmul := mul_le_mul_of_nonneg_left hge (le_of_lt (div_pos hppos hqposR))
          have hcancel : ((p : ℝ) / (q : ℝ)) *
              (((q : ℝ) / (p : ℝ)) * (flpFract p q ξ (u + 1) - flpFract p q ξ (v + 1))) =
              flpFract p q ξ (u + 1) - flpFract p q ξ (v + 1) := by field_simp
          linarith
        rcases hall n with hn0 | hn1 <;> rcases hall m with hm0 | hm1
        · exact hneq (by omega)
        · have hge := hsep_pair n m hn0 hm1
          have hle := (abs_lt.mp habs_tail).2
          linarith
        · have hge := hsep_pair m n hm0 hn1
          have hle := (abs_lt.mp habs_tail).1
          linarith
        · exact hneq (by omega)
      funext j
      cases j using Fin.cases with
      | zero => exact Fin.ext hsame_first
      | succ j => exact congrFun hdrop j
    have hcard_le : (flpWordSet p q hqpos ξ (k + 1)).card ≤ (flpWordSet p q hqpos ξ k).card :=
      Finset.card_le_card_of_injOn dropFirst
        (fun w hw => Finset.mem_coe.mpr (hdropFirst_maps w (Finset.mem_coe.mp hw)))
        hdropFirst_inj
    have himg_eq : (flpWordSet p q hqpos ξ (k + 1)).image dropLast = flpWordSet p q hqpos ξ k := by
      ext w
      simp only [Finset.mem_image, flpWordSet, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨w', ⟨n, rfl⟩, rfl⟩
        exact ⟨n, by funext j; rfl⟩
      · rintro ⟨n, rfl⟩
        exact ⟨flpWord p q hqpos ξ (k + 1) n, ⟨n, rfl⟩, by funext j; rfl⟩
    have hdropLast_inj : Set.InjOn dropLast (flpWordSet p q hqpos ξ (k + 1) : Set _) := by
      have hcard_img : ((flpWordSet p q hqpos ξ (k + 1)).image dropLast).card =
          (flpWordSet p q hqpos ξ (k + 1)).card := by
        have hle := Finset.card_image_le (f := dropLast) (s := flpWordSet p q hqpos ξ (k + 1))
        rw [himg_eq] at hle ⊢
        omega
      exact Finset.card_image_iff.mp hcard_img
    -- Deterministic right-extension on `flpWord k`
    have hdet : ∀ n m : ℕ,
        flpWord p q hqpos ξ k n = flpWord p q hqpos ξ k m →
        flpWord p q hqpos ξ k (n + 1) = flpWord p q hqpos ξ k (m + 1) := by
      intro n m hw
      have h1 : flpWord p q hqpos ξ (k + 1) n ∈ flpWordSet p q hqpos ξ (k + 1) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, n, rfl⟩
      have h2 : flpWord p q hqpos ξ (k + 1) m ∈ flpWordSet p q hqpos ξ (k + 1) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, m, rfl⟩
      have hlast : dropLast (flpWord p q hqpos ξ (k + 1) n) =
          dropLast (flpWord p q hqpos ξ (k + 1) m) := hw
      have hfull := hdropLast_inj (Finset.mem_coe.mpr h1) (Finset.mem_coe.mpr h2) hlast
      funext j
      have := congrFun hfull j.succ
      apply Fin.ext
      have hval := congrArg Fin.val this
      change flpDigit p q ξ (n + (j.val + 1)) = flpDigit p q ξ (m + (j.val + 1)) at hval
      change flpDigit p q ξ (n + 1 + j.val) = flpDigit p q ξ (m + 1 + j.val)
      rw [show n + 1 + j.val = n + (j.val + 1) by omega,
          show m + 1 + j.val = m + (j.val + 1) by omega]
      exact hval
    -- Pigeonhole on `ℕ → (Fin k → Fin q)` produces eventual periodicity
    obtain ⟨n₁, n₂, hne_n, hweq⟩ :=
      Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => flpWord p q hqpos ξ k n)
    have hex_lt : ∃ N₀ L : ℕ, 1 ≤ L ∧
        flpWord p q hqpos ξ k N₀ = flpWord p q hqpos ξ k (N₀ + L) := by
      rcases lt_or_gt_of_ne hne_n with hlt12 | hgt12
      · exact ⟨n₁, n₂ - n₁, by omega, by rwa [Nat.add_sub_cancel' (le_of_lt hlt12)]⟩
      · exact ⟨n₂, n₁ - n₂, by omega, by rw [Nat.add_sub_cancel' (le_of_lt hgt12)]; exact hweq.symm⟩
    obtain ⟨N₀, L, hL, hbase⟩ := hex_lt
    have hword_per : ∀ t : ℕ,
        flpWord p q hqpos ξ k (N₀ + t + L) = flpWord p q hqpos ξ k (N₀ + t) := by
      intro t
      induction t with
      | zero => simpa using hbase.symm
      | succ t ih =>
        have h1 : N₀ + (t + 1) + L = (N₀ + t + L) + 1 := by omega
        have h2 : N₀ + (t + 1) = (N₀ + t) + 1 := by omega
        rw [h1, h2]
        exact hdet _ _ ih
    have hper_d : ∀ n ≥ N₀, flpDigit p q ξ (n + L) = flpDigit p q ξ n := by
      intro n hn
      have h := hword_per (n - N₀)
      have hidx1 : N₀ + (n - N₀) + L = n + L := by omega
      have hidx2 : N₀ + (n - N₀) = n := by omega
      rw [hidx1, hidx2] at h
      have h0 := congrArg (fun f => (f ⟨0, Nat.succ_pos k₀⟩).val) h
      simpa [flpWord] using h0
    exact flp_not_eventually_periodic p q hq hqp hcop ξ hξ N₀ L hL hper_d
      (fun n hn => flp_carry_unique_of_le_inv_p p q hq hqp ξ a b hξ hab' hba (n + L) n
        (hper_d n hn))

/-- **Eventual (`limsup - liminf`) General Flatto–Lagarias–Pollington Theorem**:
if `a ≤ Int.fract (ξ * (p / q)^n) ≤ b` holds eventually (`∀ᶠ n in Filter.atTop`),
then `1 / p ≤ b - a`. -/
theorem flp_eventually_range_ge_inv_p (p q : ℕ) (hq : 2 ≤ q) (hqp : q < p)
    (hcop : Nat.Coprime p q) (ξ a b : ℝ) (hξ : 0 < ξ)
    (hab : ∀ᶠ n in Filter.atTop,
      a ≤ Int.fract (ξ * ((p : ℝ) / (q : ℝ)) ^ n) ∧
      Int.fract (ξ * ((p : ℝ) / (q : ℝ)) ^ n) ≤ b) :
    1 / (p : ℝ) ≤ b - a := by
  rw [Filter.eventually_atTop] at hab
  obtain ⟨N₀, hN₀⟩ := hab
  let ξ' : ℝ := ξ * ((p : ℝ) / (q : ℝ)) ^ N₀
  have hξ' : 0 < ξ' := by
    have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
    have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    positivity
  refine flp_range_ge_inv_p p q hq hqp hcop ξ' a b hξ' fun n => ?_
  have heq : ξ' * ((p : ℝ) / (q : ℝ)) ^ n = ξ * ((p : ℝ) / (q : ℝ)) ^ (N₀ + n) := by
    dsimp only [ξ']
    rw [pow_add, mul_assoc]
  rw [heq]
  exact hN₀ (N₀ + n) (Nat.le_add_right N₀ n)

/-- **Strict General Flatto–Lagarias–Pollington Upgrade (`p < q^2`)**:
for EVERY coprime pair `p > q ≥ 2` with `p < q^2`, EVERY `ξ > 0`, and EVERY interval `[a, b]`
containing `{Int.fract (ξ * (p / q)^n) | n : ℕ}`, we have the STRICT inequality
**`1 / p < b - a`**! -/
theorem flp_range_gt_inv_p_of_lt_sq (p q : ℕ) (hq : 2 ≤ q) (hqp : q < p)
    (hcop : Nat.Coprime p q) (hpq2 : p < q * q)
    (ξ a b : ℝ) (hξ : 0 < ξ)
    (hab : ∀ n : ℕ, a ≤ Int.fract (ξ * ((p : ℝ) / (q : ℝ)) ^ n) ∧
                    Int.fract (ξ * ((p : ℝ) / (q : ℝ)) ^ n) ≤ b) :
    1 / (p : ℝ) < b - a := by
  by_contra hle
  push Not at hle
  have hba : b - a ≤ 1 / (p : ℝ) := hle
  have hqpos : 0 < q := by omega
  have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hqposR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqpos
  have hab' : ∀ n : ℕ, a ≤ flpFract p q ξ n ∧ flpFract p q ξ n ≤ b := hab
  obtain ⟨d₀, d₁, hall, hsep⟩ :=
    flp_at_most_two_digits_of_le_inv_p p q hq hqp hcop ξ a b hξ hab' hba
  by_cases heq : d₀ = d₁
  · have hconst_d : ∀ n : ℕ, flpDigit p q ξ n = d₀ := fun n => by
      rcases hall n with h | h <;> omega
    exact flp_not_eventually_periodic p q hq hqp hcop ξ hξ 0 1 le_rfl
      (fun n _ => by rw [hconst_d (n + 1), hconst_d n])
      (fun n _ => flp_carry_unique_of_le_inv_p p q hq hqp ξ a b hξ hab' hba (n + 1) n
        (by rw [hconst_d (n + 1), hconst_d n]))
  · obtain ⟨⟨_, _⟩, ⟨_, _⟩, _, hgam⟩ := hsep heq
    -- Step 1: Strict monotone word separation for ALL `k : ℕ`
    have hword_sep : ∀ k : ℕ, ∀ u v : Fin k → Fin q, u ≠ v →
        (∀ n m : ℕ, flpWord p q hqpos ξ k n = u → flpWord p q hqpos ξ k m = v →
          flpFract p q ξ n < flpFract p q ξ m) ∨
        (∀ n m : ℕ, flpWord p q hqpos ξ k n = u → flpWord p q hqpos ξ k m = v →
          flpFract p q ξ m < flpFract p q ξ n) := by
      intro k
      induction k with
      | zero =>
        intro u v huv
        exfalso
        exact huv (funext fun j => Fin.elim0 j)
      | succ k ih =>
        intro u v huv
        by_cases h0 : (u 0).val = (v 0).val
        · -- Same first digit: reduce to `k`-tails
          let u' : Fin k → Fin q := fun j => u j.succ
          let v' : Fin k → Fin q := fun j => v j.succ
          have huv' : u' ≠ v' := by
            intro h
            apply huv
            funext j
            cases j using Fin.cases with
            | zero => exact Fin.ext h0
            | succ j => exact congrFun h j
          have htail_lt : ∀ n m : ℕ,
              flpWord p q hqpos ξ (k + 1) n = u → flpWord p q hqpos ξ (k + 1) m = v →
              (flpFract p q ξ (n + 1) < flpFract p q ξ (m + 1) →
                flpFract p q ξ n < flpFract p q ξ m) ∧
              (flpFract p q ξ (m + 1) < flpFract p q ξ (n + 1) →
                flpFract p q ξ m < flpFract p q ξ n) := by
            intro n m hn hm
            have hdn : flpDigit p q ξ n = (u 0).val := by
              have := congrArg (fun f => (f 0).val) hn; simpa [flpWord] using this
            have hdm : flpDigit p q ξ m = (v 0).val := by
              have := congrArg (fun f => (f 0).val) hm; simpa [flpWord] using this
            have hrn := flpFract_eq_gamma_add p q hq hqp ξ a b hξ hab' hba n
            have hrm := flpFract_eq_gamma_add p q hq hqp ξ a b hξ hab' hba m
            rw [hdn, h0] at hrn; rw [hdm] at hrm
            have hqp_pos : (0 : ℝ) < (q : ℝ) / (p : ℝ) := div_pos hqposR hppos
            constructor <;> intro hlt <;> nlinarith
          have htail_word : ∀ n : ℕ, ∀ w : Fin (k + 1) → Fin q,
              flpWord p q hqpos ξ (k + 1) n = w →
              flpWord p q hqpos ξ k (n + 1) = (fun j => w j.succ) := by
            intro n w hw
            funext j
            have := congrArg (fun f => (f j.succ).val) hw
            apply Fin.ext
            change flpDigit p q ξ (n + 1 + j.val) = (w j.succ).val
            rw [show n + 1 + j.val = n + (j.val + 1) by omega]
            exact this
          rcases ih u' v' huv' with hlt | hgt
          · left
            intro n m hn hm
            exact (htail_lt n m hn hm).1 (hlt (n + 1) (m + 1) (htail_word n u hn) (htail_word m v hm))
          · right
            intro n m hn hm
            exact (htail_lt n m hn hm).2 (hgt (n + 1) (m + 1) (htail_word n u hn) (htail_word m v hm))
        · -- Distinct first digits: `r_n < r_m` strictly by `(p - q) / p^2 > 0`
          have hpair_lt : ∀ n m : ℕ, flpDigit p q ξ n = d₀ → flpDigit p q ξ m = d₁ →
              flpFract p q ξ n < flpFract p q ξ m := by
            intro n m hdn hdm
            have hrn := flpFract_eq_gamma_add p q hq hqp ξ a b hξ hab' hba n
            have hrm := flpFract_eq_gamma_add p q hq hqp ξ a b hξ hab' hba m
            rw [hdn] at hrn; rw [hdm] at hrm
            have hfr : flpFract p q ξ (n + 1) - flpFract p q ξ (m + 1) ≤ b - a := by
              linarith [(hab' (n + 1)).2, (hab' (m + 1)).1]
            have hqp_lt1 : (q : ℝ) / (p : ℝ) < 1 := (div_lt_one hppos).2 (by exact_mod_cast hqp)
            have hqp_pos : (0 : ℝ) < (q : ℝ) / (p : ℝ) := div_pos hqposR hppos
            have h1 : ((q : ℝ) / (p : ℝ)) * (flpFract p q ξ (n + 1) - flpFract p q ξ (m + 1)) ≤
                ((q : ℝ) / (p : ℝ)) * (1 / (p : ℝ)) :=
              le_trans (mul_le_mul_of_nonneg_left hfr (le_of_lt hqp_pos))
                (mul_le_mul_of_nonneg_left hba (le_of_lt hqp_pos))
            have h2 : ((q : ℝ) / (p : ℝ)) * (1 / (p : ℝ)) < 1 / (p : ℝ) := by
              nlinarith [div_pos (one_pos : (0 : ℝ) < 1) hppos]
            linarith
          by_cases hu0 : (u 0).val = d₀
          · left
            intro n m hn hm
            have hdn : flpDigit p q ξ n = d₀ := by
              have := congrArg (fun f => (f 0).val) hn; simpa [flpWord, hu0] using this
            have hdm : flpDigit p q ξ m = d₁ := by
              have hmv : flpDigit p q ξ m = (v 0).val := by
                have := congrArg (fun f => (f 0).val) hm; simpa [flpWord] using this
              rcases hall m with h | h <;> omega
            exact hpair_lt n m hdn hdm
          · right
            intro n m hn hm
            have hnv : flpDigit p q ξ n = (u 0).val := by
              have := congrArg (fun f => (f 0).val) hn; simpa [flpWord] using this
            have hdn : flpDigit p q ξ n = d₁ := by
              rcases hall n with h | h <;> omega
            have hmv : flpDigit p q ξ m = (v 0).val := by
              have := congrArg (fun f => (f 0).val) hm; simpa [flpWord] using this
            have hdm : flpDigit p q ξ m = d₀ := by
              rcases hall m with h | h <;> omega
            exact hpair_lt m n hdm hdn
    -- Step 2: Complexity bound `|W_k| ≤ k + 1` for EVERY `k ≥ 1`
    have hcard_le_succ : ∀ k : ℕ, 1 ≤ k →
        (flpWordSet p q hqpos ξ k).card ≤ k + 1 := by
      intro k hk
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      induction m with
      | zero =>
        -- `k = 1`: at most 2 words (determined by digit in `{d₀, d₁}`)
        have hsub : (flpWordSet p q hqpos ξ 1).image (fun w => (w 0).val) ⊆ {d₀, d₁} := by
          intro x hx
          rw [Finset.mem_image] at hx
          obtain ⟨w, hw, rfl⟩ := hx
          rw [flpWordSet, Finset.mem_filter] at hw
          obtain ⟨_, n, rfl⟩ := hw
          simp only [Finset.mem_insert, Finset.mem_singleton]
          exact hall n
        have hinj : Set.InjOn (fun w : Fin 1 → Fin q => (w 0).val)
            (flpWordSet p q hqpos ξ 1 : Set _) := by
          intro w₁ _ w₂ _ h
          funext j
          have hj : j = 0 := Fin.eq_zero j
          rw [hj]
          exact Fin.ext h
        calc (flpWordSet p q hqpos ξ 1).card
            = ((flpWordSet p q hqpos ξ 1).image (fun w => (w 0).val)).card :=
              (Finset.card_image_of_injOn hinj).symm
          _ ≤ ({d₀, d₁} : Finset ℕ).card := Finset.card_le_card hsub
          _ ≤ 2 := Finset.card_le_two
      | succ m ih =>
        set k' := m + 1
        let dropFirst : (Fin (k' + 1) → Fin q) → (Fin k' → Fin q) := fun w j => w j.succ
        let A := (flpWordSet p q hqpos ξ (k' + 1)).filter (fun w => (w 0).val = d₀)
        let B := (flpWordSet p q hqpos ξ (k' + 1)).filter (fun w => (w 0).val = d₁)
        have hcover : flpWordSet p q hqpos ξ (k' + 1) ⊆ A ∪ B := by
          intro w hw
          rw [Finset.mem_union]
          have hw' := hw
          rw [flpWordSet, Finset.mem_filter] at hw'
          obtain ⟨_, n, rfl⟩ := hw'
          rcases hall n with h0 | h1
          · left; exact Finset.mem_filter.mpr ⟨hw, h0⟩
          · right; exact Finset.mem_filter.mpr ⟨hw, h1⟩
        have hinjA : Set.InjOn dropFirst (A : Set _) := by
          intro w₁ hw₁ w₂ hw₂ hd
          have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hw₁)).2
          have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hw₂)).2
          funext j
          cases j using Fin.cases with
          | zero => exact Fin.ext (by omega)
          | succ j => exact congrFun hd j
        have hinjB : Set.InjOn dropFirst (B : Set _) := by
          intro w₁ hw₁ w₂ hw₂ hd
          have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hw₁)).2
          have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hw₂)).2
          funext j
          cases j using Fin.cases with
          | zero => exact Fin.ext (by omega)
          | succ j => exact congrFun hd j
        have himg_sub : A.image dropFirst ∪ B.image dropFirst ⊆ flpWordSet p q hqpos ξ k' := by
          intro u hu
          have hmap : ∀ w ∈ flpWordSet p q hqpos ξ (k' + 1),
              dropFirst w ∈ flpWordSet p q hqpos ξ k' := by
            intro w hw
            rw [flpWordSet, Finset.mem_filter] at hw ⊢
            obtain ⟨_, n, rfl⟩ := hw
            refine ⟨Finset.mem_univ _, n + 1, ?_⟩
            funext j
            apply Fin.ext
            change flpDigit p q ξ (n + 1 + j.val) = flpDigit p q ξ (n + (j.val + 1))
            rw [show n + 1 + j.val = n + (j.val + 1) by omega]
          rw [Finset.mem_union, Finset.mem_image, Finset.mem_image] at hu
          rcases hu with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
          · exact hmap w (Finset.mem_filter.mp hw).1
          · exact hmap w (Finset.mem_filter.mp hw).1
        -- At most ONE word lies in `(A.image dropFirst) ∩ (B.image dropFirst)`
        have hinter_le1 : (A.image dropFirst ∩ B.image dropFirst).card ≤ 1 := by
          rw [Finset.card_le_one]
          intro u hu v hv
          by_contra huv
          have hgetA : ∀ w ∈ A.image dropFirst ∩ B.image dropFirst,
              ∃ n : ℕ, flpDigit p q ξ n = d₀ ∧ flpWord p q hqpos ξ k' (n + 1) = w := by
            intro w hw
            have hA := (Finset.mem_inter.mp hw).1
            rw [Finset.mem_image] at hA
            obtain ⟨w', hw', rfl⟩ := hA
            rw [Finset.mem_filter, flpWordSet, Finset.mem_filter] at hw'
            obtain ⟨⟨_, n, rfl⟩, hd0⟩ := hw'
            refine ⟨n, by simpa [flpWord] using hd0, ?_⟩
            funext j; apply Fin.ext
            change flpDigit p q ξ (n + 1 + j.val) = flpDigit p q ξ (n + (j.val + 1))
            rw [show n + 1 + j.val = n + (j.val + 1) by omega]
          have hgetB : ∀ w ∈ A.image dropFirst ∩ B.image dropFirst,
              ∃ n : ℕ, flpDigit p q ξ n = d₁ ∧ flpWord p q hqpos ξ k' (n + 1) = w := by
            intro w hw
            have hB := (Finset.mem_inter.mp hw).2
            rw [Finset.mem_image] at hB
            obtain ⟨w', hw', rfl⟩ := hB
            rw [Finset.mem_filter, flpWordSet, Finset.mem_filter] at hw'
            obtain ⟨⟨_, n, rfl⟩, hd1⟩ := hw'
            refine ⟨n, by simpa [flpWord] using hd1, ?_⟩
            funext j; apply Fin.ext
            change flpDigit p q ξ (n + 1 + j.val) = flpDigit p q ξ (n + (j.val + 1))
            rw [show n + 1 + j.val = n + (j.val + 1) by omega]
          have hcontra : ∀ n₀ n₁ : ℕ, flpDigit p q ξ n₀ = d₀ → flpDigit p q ξ n₁ = d₁ →
              flpFract p q ξ (n₀ + 1) < flpFract p q ξ (n₁ + 1) → False := by
            intro n₀ n₁ hd0 hd1 hlt
            have hr0 := flpFract_eq_gamma_add p q hq hqp ξ a b hξ hab' hba n₀
            have hr1 := flpFract_eq_gamma_add p q hq hqp ξ a b hξ hab' hba n₁
            rw [hd0] at hr0; rw [hd1] at hr1
            have hqp_pos : (0 : ℝ) < (q : ℝ) / (p : ℝ) := div_pos hqposR hppos
            have hlt_scaled : ((q : ℝ) / (p : ℝ)) * flpFract p q ξ (n₀ + 1) <
                ((q : ℝ) / (p : ℝ)) * flpFract p q ξ (n₁ + 1) :=
              mul_lt_mul_of_pos_left hlt hqp_pos
            linarith [(hab' n₀).1, (hab' n₁).2]
          rcases hword_sep k' u v huv with hlt | hgt
          · obtain ⟨n₀, hd0, hu0⟩ := hgetA u hu
            obtain ⟨n₁, hd1, hv1⟩ := hgetB v hv
            exact hcontra n₀ n₁ hd0 hd1 (hlt (n₀ + 1) (n₁ + 1) hu0 hv1)
          · obtain ⟨n₀, hd0, hv0⟩ := hgetA v hv
            obtain ⟨n₁, hd1, hu1⟩ := hgetB u hu
            exact hcontra n₀ n₁ hd0 hd1 (hgt (n₁ + 1) (n₀ + 1) hu1 hv0)
        have hstep_card : (flpWordSet p q hqpos ξ (k' + 1)).card ≤
            (flpWordSet p q hqpos ξ k').card + 1 := by
          have h1 : (flpWordSet p q hqpos ξ (k' + 1)).card ≤ A.card + B.card :=
            le_trans (Finset.card_le_card hcover) (Finset.card_union_le A B)
          have h2 : A.card = (A.image dropFirst).card := (Finset.card_image_of_injOn hinjA).symm
          have h3 : B.card = (B.image dropFirst).card := (Finset.card_image_of_injOn hinjB).symm
          have h4 := Finset.card_union_add_card_inter (A.image dropFirst) (B.image dropFirst)
          have h5 : (A.image dropFirst ∪ B.image dropFirst).card ≤ (flpWordSet p q hqpos ξ k').card :=
            Finset.card_le_card himg_sub
          omega
        have ih' := ih (Nat.succ_pos m)
        omega
    -- Step 3: `q`-adic pigeonhole contradiction using `p < q^2` and §1's `genMahlerOrbit_word_injective`
    have hqp_lt1 : (q : ℝ) / (p : ℝ) < 1 := (div_lt_one hppos).2 (by exact_mod_cast hqp)
    have hpq_sub_pos : (0 : ℝ) < (p : ℝ) - (q : ℝ) := by
      have : (q : ℝ) < (p : ℝ) := by exact_mod_cast hqp
      linarith
    -- Pick `n₀` with `flpOrbit n₀ ≥ 2 * q / (p - q)`, so `t ↦ flpFloor (n₀ + t)` is strictly increasing
    let thresh : ℝ := 2 * (q : ℝ) / ((p : ℝ) - (q : ℝ))
    have hthresh_pos : 0 < thresh := by positivity
    obtain ⟨n₀, hn₀⟩ := exists_pow_lt_of_lt_one (div_pos hξ hthresh_pos) hqp_lt1
    have horb_n₀ : thresh < flpOrbit p q ξ n₀ := by
      unfold flpOrbit
      have hpos_pq : 0 < ((p : ℝ) / (q : ℝ)) ^ n₀ := by positivity
      have hprod1 : ((q : ℝ) / (p : ℝ)) ^ n₀ * ((p : ℝ) / (q : ℝ)) ^ n₀ = 1 := by
        rw [← mul_pow]
        have : ((q : ℝ) / (p : ℝ)) * ((p : ℝ) / (q : ℝ)) = 1 := by field_simp
        rw [this, one_pow]
      rw [lt_div_iff₀ hthresh_pos] at hn₀
      have hmul := mul_lt_mul_of_pos_right hn₀ hpos_pq
      have hLHS : ((q : ℝ) / (p : ℝ)) ^ n₀ * thresh * ((p : ℝ) / (q : ℝ)) ^ n₀ = thresh := by
        calc ((q : ℝ) / (p : ℝ)) ^ n₀ * thresh * ((p : ℝ) / (q : ℝ)) ^ n₀
            = thresh * (((q : ℝ) / (p : ℝ)) ^ n₀ * ((p : ℝ) / (q : ℝ)) ^ n₀) := by ring
          _ = thresh * 1 := by rw [hprod1]
          _ = thresh := mul_one thresh
      linarith
    have hfloor_strictMono : StrictMono (fun t : ℕ => flpFloor p q ξ (n₀ + t)) := by
      refine strictMono_nat_of_lt_succ fun t => ?_
      have horb_mono : flpOrbit p q ξ n₀ ≤ flpOrbit p q ξ (n₀ + t) := by
        unfold flpOrbit
        have hge1 : (1 : ℝ) ≤ ((p : ℝ) / (q : ℝ)) ^ t :=
          one_le_pow₀ ((one_le_div hqposR).2 (le_of_lt (by exact_mod_cast hqp)))
        rw [pow_add, ← mul_assoc]
        exact le_mul_of_one_le_right (by positivity) hge1
      have hdiff2 : 2 ≤ flpOrbit p q ξ (n₀ + (t + 1)) - flpOrbit p q ξ (n₀ + t) := by
        have hstep : flpOrbit p q ξ (n₀ + (t + 1)) - flpOrbit p q ξ (n₀ + t) =
            (((p : ℝ) - (q : ℝ)) / (q : ℝ)) * flpOrbit p q ξ (n₀ + t) := by
          unfold flpOrbit
          rw [show n₀ + (t + 1) = (n₀ + t) + 1 by omega, pow_succ]
          field_simp
        rw [hstep]
        have h1 : thresh ≤ flpOrbit p q ξ (n₀ + t) := le_trans (le_of_lt horb_n₀) horb_mono
        have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ ((p : ℝ) - (q : ℝ)) / (q : ℝ))
        have hcancel : (((p : ℝ) - (q : ℝ)) / (q : ℝ)) * thresh = 2 := by
          dsimp only [thresh]; field_simp
        linarith
      have hlt_orb : (flpFloor p q ξ (n₀ + t) : ℝ) + 1 < flpOrbit p q ξ (n₀ + (t + 1)) := by
        have h0 : (flpFloor p q ξ (n₀ + t) : ℝ) ≤ flpOrbit p q ξ (n₀ + t) :=
          Nat.floor_le (by unfold flpOrbit; positivity)
        linarith
      have hlt_cast : (flpFloor p q ξ (n₀ + t) : ℝ) < (flpFloor p q ξ (n₀ + (t + 1)) : ℝ) := by
        have h1 : flpOrbit p q ξ (n₀ + (t + 1)) < (flpFloor p q ξ (n₀ + (t + 1)) : ℝ) + 1 :=
          Nat.lt_floor_add_one _
        linarith
      exact_mod_cast hlt_cast
    -- Since `p < q^2`, choose `k ≥ 1` with `flpFloor (n₀ + k + 1) < q^k`
    have hpq2_lt1 : (p : ℝ) / ((q : ℝ) * (q : ℝ)) < 1 := by
      rw [div_lt_one (by positivity)]
      exact_mod_cast hpq2
    let X₀ : ℝ := flpOrbit p q ξ n₀ * ((p : ℝ) / (q : ℝ))
    have hX₀_pos : 0 < X₀ := by
      dsimp only [X₀, flpOrbit]; positivity
    obtain ⟨k₀, hk₀⟩ := exists_pow_lt_of_lt_one (div_pos one_pos (by linarith : (0 : ℝ) < X₀ + 1)) hpq2_lt1
    let k : ℕ := k₀ + 1
    have hpow_q_gt : flpOrbit p q ξ (n₀ + (k + 1)) < (q : ℝ) ^ k := by
      have hpow_le : ((p : ℝ) / ((q : ℝ) * (q : ℝ))) ^ k ≤ ((p : ℝ) / ((q : ℝ) * (q : ℝ))) ^ k₀ :=
        pow_le_pow_of_le_one (by positivity) (le_of_lt hpq2_lt1) (Nat.le_succ k₀)
      have h1 : ((p : ℝ) / ((q : ℝ) * (q : ℝ))) ^ k < 1 / (X₀ + 1) := lt_of_le_of_lt hpow_le hk₀
      have h2 : X₀ * ((p : ℝ) / ((q : ℝ) * (q : ℝ))) ^ k < 1 := by
        have hmul : ((p : ℝ) / ((q : ℝ) * (q : ℝ))) ^ k * (X₀ + 1) < 1 :=
          (lt_div_iff₀ (by linarith : (0 : ℝ) < X₀ + 1)).mp h1
        have hpos_pow : 0 < ((p : ℝ) / ((q : ℝ) * (q : ℝ))) ^ k := by positivity
        nlinarith
      have hmul_qk := mul_lt_mul_of_pos_right h2 (by positivity : (0 : ℝ) < (q : ℝ) ^ k)
      have hLHS : X₀ * ((p : ℝ) / ((q : ℝ) * (q : ℝ))) ^ k * (q : ℝ) ^ k =
          flpOrbit p q ξ (n₀ + (k + 1)) := by
        have hfrac : ((p : ℝ) / ((q : ℝ) * (q : ℝ))) ^ k * (q : ℝ) ^ k =
            ((p : ℝ) / (q : ℝ)) ^ k := by
          rw [← mul_pow]
          congr 1
          field_simp
        dsimp only [X₀, flpOrbit]
        rw [mul_assoc, hfrac, show n₀ + (k + 1) = n₀ + 1 + k by omega, pow_add, pow_add, pow_one]
        ring
      linarith
    have hfloor_lt_qk : ∀ t ∈ Finset.range (k + 2), flpFloor p q ξ (n₀ + t) < q ^ k := by
      intro t ht
      have htle : t ≤ k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
      have hle_fl : flpFloor p q ξ (n₀ + t) ≤ flpFloor p q ξ (n₀ + (k + 1)) :=
        hfloor_strictMono.monotone htle
      have hfl_le_orb : (flpFloor p q ξ (n₀ + (k + 1)) : ℝ) ≤ flpOrbit p q ξ (n₀ + (k + 1)) :=
        Nat.floor_le (by unfold flpOrbit; positivity)
      have hltR : ((flpFloor p q ξ (n₀ + t) : ℕ) : ℝ) < ((q ^ k : ℕ) : ℝ) := by
        have hcast_le : (flpFloor p q ξ (n₀ + t) : ℝ) ≤ (flpFloor p q ξ (n₀ + (k + 1)) : ℝ) := by
          exact_mod_cast hle_fl
        push_cast
        linarith
      exact_mod_cast hltR
    -- Inject `Finset.range (k + 2)` into `flpWordSet k` via §1's `genMahlerOrbit_word_injective`
    have hinj_words : Set.InjOn (fun t : ℕ => flpWord p q hqpos ξ k (n₀ + t))
        (Finset.range (k + 2) : Set ℕ) := by
      intro t₁ ht₁ t₂ ht₂ hweq
      let eFun : ℤ → ℤ := fun r => (q : ℤ) * flpCarryOfDigit p q ξ r.toNat - (p : ℤ) * r
      have horb_step : ∀ m j : ℕ,
          (q : ℤ) * (flpFloor p q ξ (m + (j + 1)) : ℤ) =
            (p : ℤ) * (flpFloor p q ξ (m + j) : ℤ) +
            eFun ((flpFloor p q ξ (m + j) : ℤ) % (q : ℤ)) := by
        intro m j
        have hs := flpFloor_step_int p q ξ (m + j)
        rw [flpCarry_eq_ofDigit p q hq hqp ξ a b hξ hab' hba (m + j)] at hs
        have hmod : (flpFloor p q ξ (m + j) : ℤ) % (q : ℤ) = (flpDigit p q ξ (m + j) : ℤ) := by
          unfold flpDigit; exact_mod_cast rfl
        have htoNat : ((flpFloor p q ξ (m + j) : ℤ) % (q : ℤ)).toNat = flpDigit p q ξ (m + j) := by
          rw [hmod]; exact Int.toNat_natCast _
        dsimp only [eFun]
        rw [htoNat, hmod, show m + (j + 1) = m + j + 1 by omega]
        exact hs
      have hsame_mod : ∀ j < k,
          (flpFloor p q ξ (n₀ + t₁ + j) : ℤ) % (q : ℤ) =
          (flpFloor p q ξ (n₀ + t₂ + j) : ℤ) % (q : ℤ) := by
        intro j hj
        have h := congrArg (fun f => (f ⟨j, hj⟩).val) hweq
        change flpDigit p q ξ (n₀ + t₁ + j) = flpDigit p q ξ (n₀ + t₂ + j) at h
        unfold flpDigit at h
        exact_mod_cast h
      have hu0 : 0 ≤ (flpFloor p q ξ (n₀ + t₁) : ℤ) ∧
          (flpFloor p q ξ (n₀ + t₁) : ℤ) < (q : ℤ) ^ k :=
        ⟨Nat.cast_nonneg _, by exact_mod_cast hfloor_lt_qk t₁ (Finset.mem_coe.mp ht₁)⟩
      have hv0 : 0 ≤ (flpFloor p q ξ (n₀ + t₂) : ℤ) ∧
          (flpFloor p q ξ (n₀ + t₂) : ℤ) < (q : ℤ) ^ k :=
        ⟨Nat.cast_nonneg _, by exact_mod_cast hfloor_lt_qk t₂ (Finset.mem_coe.mp ht₂)⟩
      have heq_int : (flpFloor p q ξ (n₀ + t₁) : ℤ) = (flpFloor p q ξ (n₀ + t₂) : ℤ) :=
        genMahlerOrbit_word_injective p q hcop eFun
          (fun j => (flpFloor p q ξ (n₀ + t₁ + j) : ℤ))
          (fun j => (flpFloor p q ξ (n₀ + t₂ + j) : ℤ)) k
          (fun j _ => horb_step (n₀ + t₁) j)
          (fun j _ => horb_step (n₀ + t₂) j)
          hu0 hv0 hsame_mod
      exact hfloor_strictMono.injective (by exact_mod_cast heq_int)
    have hcard_ge : k + 2 ≤ (flpWordSet p q hqpos ξ k).card := by
      have hmaps : Set.MapsTo (fun t : ℕ => flpWord p q hqpos ξ k (n₀ + t))
          (Finset.range (k + 2) : Set ℕ) (flpWordSet p q hqpos ξ k : Set _) :=
        fun t _ => Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, n₀ + t, rfl⟩)
      have hle := Finset.card_le_card_of_injOn (fun t : ℕ => flpWord p q hqpos ξ k (n₀ + t))
        hmaps hinj_words
      simpa [Finset.card_range] using hle
    have hcard_le := hcard_le_succ k (Nat.succ_pos k₀)
    omega

/-- Eventual (`limsup - liminf`) strict Flatto–Lagarias–Pollington upgrade for ALL coprime
`p > q ≥ 2` with `p < q^2`: `1 / p < b - a` strictly. -/
theorem flp_eventually_range_gt_inv_p_of_lt_sq (p q : ℕ) (hq : 2 ≤ q) (hqp : q < p)
    (hcop : Nat.Coprime p q) (hpq2 : p < q * q) (ξ a b : ℝ) (hξ : 0 < ξ)
    (hab : ∀ᶠ n in Filter.atTop,
      a ≤ Int.fract (ξ * ((p : ℝ) / (q : ℝ)) ^ n) ∧
      Int.fract (ξ * ((p : ℝ) / (q : ℝ)) ^ n) ≤ b) :
    1 / (p : ℝ) < b - a := by
  rw [Filter.eventually_atTop] at hab
  obtain ⟨N₀, hN₀⟩ := hab
  let ξ' : ℝ := ξ * ((p : ℝ) / (q : ℝ)) ^ N₀
  have hξ' : 0 < ξ' := by
    have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
    have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    positivity
  refine flp_range_gt_inv_p_of_lt_sq p q hq hqp hcop hpq2 ξ' a b hξ' fun n => ?_
  have heq : ξ' * ((p : ℝ) / (q : ℝ)) ^ n = ξ * ((p : ℝ) / (q : ℝ)) ^ (N₀ + n) := by
    dsimp only [ξ']
    rw [pow_add, mul_assoc]
  rw [heq]
  exact hN₀ (N₀ + n) (Nat.le_add_right N₀ n)

/-- Strict `3/2` corollary (`p = 3 < 2^2 = 4`): for every `ξ > 0` and every `[a, b]`
containing `{Int.fract (ξ * (3/2)^n)}`, strictly **`1 / 3 < b - a`**. -/
theorem flp_three_halves_strict_gt_one_third (ξ a b : ℝ) (hξ : 0 < ξ)
    (hab : ∀ n : ℕ, a ≤ Int.fract (ξ * (3 / 2 : ℝ) ^ n) ∧
                    Int.fract (ξ * (3 / 2 : ℝ) ^ n) ≤ b) :
    (1 / 3 : ℝ) < b - a := by
  have h := flp_range_gt_inv_p_of_lt_sq 3 2 le_rfl (by decide) (by decide) (by decide) ξ a b hξ
    (by simpa using hab)
  norm_num at h
  exact h

/-- Eventual strict `3/2` corollary (`limsup - liminf > 1/3`): for every `ξ > 0`,
if `a ≤ Int.fract (ξ * (3/2)^n) ≤ b` eventually, then strictly **`1 / 3 < b - a`**. -/
theorem flp_three_halves_eventually_strict_gt_one_third (ξ a b : ℝ) (hξ : 0 < ξ)
    (hab : ∀ᶠ n in Filter.atTop,
      a ≤ Int.fract (ξ * (3 / 2 : ℝ) ^ n) ∧
      Int.fract (ξ * (3 / 2 : ℝ) ^ n) ≤ b) :
    (1 / 3 : ℝ) < b - a := by
  have h := flp_eventually_range_gt_inv_p_of_lt_sq 3 2 le_rfl (by decide) (by decide) (by decide)
    ξ a b hξ (by simpa using hab)
  norm_num at h
  exact h

/-- **Capstone Synthesis (`mahler_flp_master`)**:
bundles the universal even-sign theorem for `mahlerParityPerm k`, Mahler `Z`-number uniqueness,
countability, `F_5` exclusion, the `8`-state DFA counting bound `Z(X) ≤ 16 · X^{587/1000}`,
explicit small-floor elimination `Z(1024) = 0`, the general Flatto–Lagarias–Pollington
theorem `1 / p ≤ b - a` for all coprime `p > q ≥ 2`, and the strict `1 / p < b - a` upgrade
for all `p < q^2` (including `1 / 3 < b - a` for `3/2`). -/
theorem mahler_flp_master :
    (∀ k : ℕ, Function.Bijective (mahlerParityPerm k) ∧ Equiv.Perm.sign (mahlerParityPerm k) = 1) ∧
    (Set.Countable {ξ : ℝ | IsMahlerZNumber ξ}) ∧
    (∀ X : ℕ, 1 ≤ X → (mahlerZCount X : ℝ) ≤ 16 * (X : ℝ) ^ (587 / 1000 : ℝ)) ∧
    (mahlerZCount 1024 = 0) ∧
    (∀ p q : ℕ, 2 ≤ q → q < p → Nat.Coprime p q → ∀ ξ a b : ℝ, 0 < ξ →
      (∀ n : ℕ, a ≤ Int.fract (ξ * ((p : ℝ) / (q : ℝ)) ^ n) ∧
                Int.fract (ξ * ((p : ℝ) / (q : ℝ)) ^ n) ≤ b) →
      1 / (p : ℝ) ≤ b - a) ∧
    (∀ p q : ℕ, 2 ≤ q → q < p → Nat.Coprime p q → p < q * q → ∀ ξ a b : ℝ, 0 < ξ →
      (∀ n : ℕ, a ≤ Int.fract (ξ * ((p : ℝ) / (q : ℝ)) ^ n) ∧
                Int.fract (ξ * ((p : ℝ) / (q : ℝ)) ^ n) ≤ b) →
      1 / (p : ℝ) < b - a) :=
  ⟨fun k => ⟨mahlerParityPerm_bijective k, mahlerParityPerm_sign_one k⟩,
   mahlerZ_countable,
   mahlerZCount_le_dfa_0587,
   mahlerZCount_1024_eq_zero,
   fun p q hq hqp hcop ξ a b hξ hab => flp_range_ge_inv_p p q hq hqp hcop ξ a b hξ hab,
   fun p q hq hqp hcop hpq2 ξ a b hξ hab =>
     flp_range_gt_inv_p_of_lt_sq p q hq hqp hcop hpq2 ξ a b hξ hab⟩

end GeneralFlattoLagariasPollington



