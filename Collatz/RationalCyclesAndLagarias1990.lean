module

public import Collatz.Basic
public import Collatz.Core
public import Collatz.IntegerCollatzAnd3nPlusD
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius

import Mathlib.Data.Nat.Totient
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Böhm–Sontacchi (1978) & Lagarias (1990): Complete Theory of Rational Periodic Orbits (`ℚ_odd`)

This standalone module develops the complete elementary theory of compressed Collatz dynamics on
the `2`-local rationals `ℚ_odd = {q : ℚ | Odd q.den}`, completely unconditionally with strictly
standard Lean foundations (`{propext, Classical.choice, Quot.sound}`):

1. **§1 Exact `ℚ_odd` Dynamics & `3n + d` Conjugacy (Lagarias 1990)**:
   - `IsOddDen`, `collatzQ`, `collatzQIter`, `collatzQBit`, `collatzQWord`.
   - `collatzQ_den_dvd` & `collatzQ_isOddDen`: denominators NEVER grow under `collatzQ`, and are
     constant along every rational periodic orbit (`collatzQ_periodic_den_const`).
   - `collatzQ_div_eq_genCompStep` & `collatzQIter_div_eq_genCompIter`: exact conjugacy between
     `collatzQ` on `ℤ / d` (odd `d ≥ 1`) and `genCompStep d` (`3n + d`) in `IntegerCollatzAnd3nPlusD`,
     plus agreement on `ℤ` (`compStepInt`) and `ℕ` (`compStep`).
2. **§2 Böhm–Sontacchi (1978) Formula, Exact `2^S` Bijection, & Moreau Minimal-Period Counting**:
   - `bsWordWeight`, `bsNum`, `bsRat`, `two_pow_ne_three_pow_int`, `collatzQIter_affine`.
   - `collatzQ_periodic_equiv_words`: exact bijection `(Fin S → Bool) ≃ {q : ℚ // IsOddDen q ∧ collatzQIter S q = q}`
     for every `S ≥ 1`, proving `collatzQ_periodic_card` (`= 2 ^ S`).
   - `IsMinimalPeriodQ`, `collatzQ_minimalPeriod_ncard_moebius` (Moreau/Witt Möbius inversion
     `∑_{d ∣ p} μ(p / d) · 2^d`), and `collatzQ_minimalPeriod_dvd_ncard` (`p ∣ card`).
3. **§3 Exact Sign Trichotomy & Sharp Extremal Rational-Cycle Sandwich**:
   - `bsRat_sign_trichotomy`, `bsRat_all_true` (`= -1`).
   - `bsNum_extremal_sandwich` (`3^k - 2^k ≤ bsNum w ≤ 2^(S - k) * (3^k - 2^k)` with exact attainment
     at `bsWordMin` and `bsWordMax`), `bsRat_pos_sandwich`, `bsRat_neg_sandwich`.
   - Immediate integer-cycle eliminations: `no_int_cycle_of_weight_one_ge_three`,
     `no_int_cycle_of_sparse_slope`, and `bsRat_neg_le_neg_one` (with equality iff `k = S`).
4. **§4 Lagarias (1990) Denominator Structure & Universal `gcd(d, 6) = 1` Divisibility**:
   - `collatzQ_periodic_den_coprime_six`: every rational periodic point has `Nat.Coprime q.den 6`
     and `(q.den : ℤ) ∣ |(2 : ℤ)^S - (3 : ℤ)^k|`.
   - `exists_pos_rat_cycle_den_dvd`: for **every** `d ≥ 1` with `Nat.Coprime d 6`, explicit
     Euler-totient flipped-word construction of a positive rational cycle point `q > 0` with `d ∣ q.den`.
   - `exists_pos_rat_cycle_den_eq_le_35`: exact primitive denominator realizability `q.den = d`
     for ALL `1 ≤ d ≤ 35` with `Nat.Coprime d 6`, plus the exact `ℚ_odd` equivalence
     `no_nontrivial_pos_compCycle_iff_bsRat_den_gt_one`.
-/

@[expose] public section

open scoped BigOperators

/-!
## §1. Exact `ℚ_odd` Dynamics & `3n + d` Conjugacy (Lagarias 1990)
-/

section RationalDynamics

/-- A rational number lies in `ℚ_odd = ℤ_{(2)} ∩ ℚ` iff its reduced denominator is odd. -/
def IsOddDen (q : ℚ) : Prop :=
  Odd q.den

/-- Compressed Collatz step on `ℚ`: `q / 2` if `q.num` is even, `(3 * q + 1) / 2` if `q.num` is odd. -/
def collatzQ (q : ℚ) : ℚ :=
  if Even q.num then q / 2 else (3 * q + 1) / 2

/-- `k`-th iterate of `collatzQ` on `ℚ`. -/
def collatzQIter (k : ℕ) (q : ℚ) : ℚ :=
  (collatzQ^[k]) q

/-- Parity bit of a rational number (`true` iff its reduced numerator is odd). -/
def collatzQBit (q : ℚ) : Bool :=
  decide (Odd q.num)

/-- The `S`-step parity word of `q` under `collatzQ`. -/
def collatzQWord (S : ℕ) (q : ℚ) : Fin S → Bool :=
  fun i => collatzQBit (collatzQIter i.val q)

theorem collatzQIter_zero (q : ℚ) : collatzQIter 0 q = q := rfl

theorem collatzQIter_succ (k : ℕ) (q : ℚ) :
    collatzQIter (k + 1) q = collatzQIter k (collatzQ q) :=
  Function.iterate_succ_apply collatzQ k q

theorem collatzQIter_succ' (k : ℕ) (q : ℚ) :
    collatzQIter (k + 1) q = collatzQ (collatzQIter k q) :=
  Function.iterate_succ_apply' collatzQ k q

theorem collatzQIter_add (a b : ℕ) (q : ℚ) :
    collatzQIter (a + b) q = collatzQIter a (collatzQIter b q) :=
  Function.iterate_add_apply collatzQ a b q

/-- For any integer `a` and nonzero integer `b`, the reduced denominator of `(a : ℚ) / b` divides `b.natAbs`,
and satisfies `q.num * b = a * q.den`. -/
theorem rat_div_int_den_dvd (a : ℤ) {b : ℤ} (hb : b ≠ 0) :
    let q : ℚ := (a : ℚ) / (b : ℚ)
    q.den ∣ b.natAbs ∧ q.num * b = a * (q.den : ℤ) := by
  intro q
  have hbQ : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb
  have hdQ : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hmulQ : (q.num : ℚ) * (b : ℚ) = (a : ℚ) * (q.den : ℚ) := by
    have hq := Rat.num_div_den q
    have hq' : (q.num : ℚ) / (q.den : ℚ) = (a : ℚ) / (b : ℚ) := hq
    exact (div_eq_div_iff hdQ hbQ).mp hq'
  have hmulZ : q.num * b = a * (q.den : ℤ) := by exact_mod_cast hmulQ
  refine ⟨?_, hmulZ⟩
  have hnat : q.num.natAbs * b.natAbs = a.natAbs * q.den := by
    have h := congrArg Int.natAbs hmulZ
    simpa [Int.natAbs_mul] using h
  have hdvd : q.den ∣ q.num.natAbs * b.natAbs := ⟨a.natAbs, by linarith⟩
  exact (q.reduced.symm).dvd_of_dvd_mul_left hdvd

/-- Fundamental `ℚ_odd` fraction lemma: for any `a : ℤ` and odd `d : ℕ`, `q = (a : ℚ) / d`
satisfies `q.den ∣ d`, `IsOddDen q`, and `Even q.num ↔ Even a`. -/
theorem rat_div_odd_props (a : ℤ) {d : ℕ} (hd : Odd d) :
    let q : ℚ := (a : ℚ) / (d : ℚ)
    q.den ∣ d ∧ IsOddDen q ∧ (Even q.num ↔ Even a) := by
  have hd_pos : 0 < d := by rcases hd with ⟨m, rfl⟩; omega
  have hd_ne : (d : ℤ) ≠ 0 := by omega
  have h := rat_div_int_den_dvd a hd_ne
  dsimp only at h ⊢
  have hdvd : ((a : ℚ) / (d : ℚ)).den ∣ d := by
    simpa [Int.natAbs_natCast] using h.1
  have hodd_den : Odd ((a : ℚ) / (d : ℚ)).den := Odd.of_dvd_nat hd hdvd
  refine ⟨hdvd, hodd_den, ?_⟩
  have hmul := h.2
  push_cast at hmul
  rcases hd with ⟨m, rfl⟩
  rcases hodd_den with ⟨k, hk⟩
  rw [hk] at hmul
  have hpar : ((a : ℚ) / ((2 * m + 1 : ℕ) : ℚ)).num % 2 = a % 2 := by
    have hdiff : ((a : ℚ) / ((2 * m + 1 : ℕ) : ℚ)).num - a =
        2 * (a * (k : ℤ) - ((a : ℚ) / ((2 * m + 1 : ℕ) : ℚ)).num * (m : ℤ)) := by
      push_cast at hmul ⊢; linarith
    omega
  rw [Int.even_iff, Int.even_iff, hpar]

/-- **Lagarias (1990) Exact `3n + d` Conjugacy (One Step)**:
for every odd `d : ℕ` and every `a : ℤ`,
`collatzQ ((a : ℚ) / d) = ((genCompStep (d : ℤ) a : ℤ) : ℚ) / d`. -/
theorem collatzQ_div_eq_genCompStep {d : ℕ} (hd : Odd d) (a : ℤ) :
    collatzQ ((a : ℚ) / (d : ℚ)) = ((genCompStep (d : ℤ) a : ℤ) : ℚ) / (d : ℚ) := by
  have hd_pos : 0 < d := by rcases hd with ⟨m, rfl⟩; omega
  have hdQ : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpar := (rat_div_odd_props a hd).2.2
  have hd_mod : (d : ℤ) % 2 = 1 := by rcases hd with ⟨m, rfl⟩; push_cast; omega
  unfold collatzQ genCompStep
  by_cases ha : a % 2 = 0
  · have hev : Even ((a : ℚ) / (d : ℚ)).num := hpar.mpr (Int.even_iff.mpr ha)
    simp only [hev, ha, ↓reduceIte]
    have h2a : (2 : ℤ) * (a / 2) = a := by omega
    have h2Q : (a : ℚ) = 2 * ((a / 2 : ℤ) : ℚ) := by exact_mod_cast h2a.symm
    rw [h2Q]; ring
  · have hnev : ¬ Even ((a : ℚ) / (d : ℚ)).num := by
      intro h; exact ha (Int.even_iff.mp (hpar.mp h))
    simp only [hnev, ha, ↓reduceIte]
    have h2a : (2 : ℤ) * ((3 * a + (d : ℤ)) / 2) = 3 * a + (d : ℤ) := by omega
    have h2Q : (3 : ℚ) * (a : ℚ) + (d : ℚ) = 2 * (((3 * a + (d : ℤ)) / 2 : ℤ) : ℚ) := by
      exact_mod_cast h2a.symm
    field_simp [hdQ]
    linarith

/-- **Lagarias (1990) Exact `3n + d` Conjugacy (Arbitrary Iterates)**:
for every odd `d : ℕ`, `k : ℕ`, and `a : ℤ`,
`collatzQIter k ((a : ℚ) / d) = ((genCompIter (d : ℤ) k a : ℤ) : ℚ) / d`. -/
theorem collatzQIter_div_eq_genCompIter {d : ℕ} (hd : Odd d) (k : ℕ) (a : ℤ) :
    collatzQIter k ((a : ℚ) / (d : ℚ)) = ((genCompIter (d : ℤ) k a : ℤ) : ℚ) / (d : ℚ) := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    rw [collatzQIter_succ, collatzQ_div_eq_genCompStep hd a, ih]
    rfl

/-- Denominators NEVER grow under `collatzQ` on `ℚ_odd`: `(collatzQ q).den ∣ q.den`. -/
theorem collatzQ_den_dvd {q : ℚ} (hq : IsOddDen q) : (collatzQ q).den ∣ q.den := by
  have hqeq : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
  conv_lhs => rw [hqeq, collatzQ_div_eq_genCompStep hq q.num]
  exact (rat_div_odd_props (genCompStep (q.den : ℤ) q.num) hq).1

/-- `collatzQ` maps `ℚ_odd` into `ℚ_odd`. -/
theorem collatzQ_isOddDen {q : ℚ} (hq : IsOddDen q) : IsOddDen (collatzQ q) := by
  have hqeq : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
  rw [hqeq, collatzQ_div_eq_genCompStep hq q.num]
  exact (rat_div_odd_props (genCompStep (q.den : ℤ) q.num) hq).2.1

/-- Iterated denominator monotonicity on `ℚ_odd`: `(collatzQIter k q).den ∣ q.den`. -/
theorem collatzQIter_den_dvd (k : ℕ) {q : ℚ} (hq : IsOddDen q) :
    (collatzQIter k q).den ∣ q.den := by
  induction k generalizing q with
  | zero => exact dvd_refl _
  | succ k ih =>
    rw [collatzQIter_succ]
    exact dvd_trans (ih (collatzQ_isOddDen hq)) (collatzQ_den_dvd hq)

/-- Iterated closure of `ℚ_odd` under `collatzQIter`. -/
theorem collatzQIter_isOddDen (k : ℕ) {q : ℚ} (hq : IsOddDen q) :
    IsOddDen (collatzQIter k q) := by
  induction k generalizing q with
  | zero => exact hq
  | succ k ih =>
    rw [collatzQIter_succ]
    exact ih (collatzQ_isOddDen hq)

private theorem collatzQIter_mul_of_fixed {S : ℕ} {q : ℚ} (hper : collatzQIter S q = q) (m : ℕ) :
    collatzQIter (m * S) q = q := by
  induction m with
  | zero => simp [collatzQIter_zero]
  | succ m ih => rw [Nat.succ_mul, collatzQIter_add, hper, ih]

/-- Every point on a `ℚ_odd` periodic orbit has the exact same reduced denominator `q.den`. -/
theorem collatzQ_periodic_den_const {q : ℚ} (hq : IsOddDen q) {S : ℕ} (hS : 0 < S)
    (hper : collatzQIter S q = q) (k : ℕ) :
    (collatzQIter k q).den = q.den := by
  have hdiv1 : (collatzQIter k q).den ∣ q.den := collatzQIter_den_dvd k hq
  have hlt : k ≤ (k + 1) * S := by nlinarith
  have hback : collatzQIter ((k + 1) * S - k) (collatzQIter k q) = q := by
    rw [← collatzQIter_add, Nat.sub_add_cancel hlt, collatzQIter_mul_of_fixed hper (k + 1)]
  have hdiv2 : q.den ∣ (collatzQIter k q).den := by
    conv_lhs => rw [← hback]
    exact collatzQIter_den_dvd _ (collatzQIter_isOddDen k hq)
  exact Nat.dvd_antisymm hdiv1 hdiv2

/-- Agreement of `collatzQ` with `compStepInt` on `ℤ`. -/
theorem collatzQ_intCast (n : ℤ) : collatzQ (n : ℚ) = (compStepInt n : ℚ) := by
  have h := collatzQ_div_eq_genCompStep (d := 1) odd_one n
  simpa [genCompStep_one] using h

/-- Agreement of `collatzQIter` with `compIterInt` on `ℤ`. -/
theorem collatzQIter_intCast (k : ℕ) (n : ℤ) :
    collatzQIter k (n : ℚ) = (compIterInt k n : ℚ) := by
  have h := collatzQIter_div_eq_genCompIter (d := 1) odd_one k n
  simpa [genCompIter_one] using h

/-- Agreement of `collatzQ` with `compStep` on `ℕ`. -/
theorem collatzQ_natCast (n : ℕ) : collatzQ (n : ℚ) = (compStep n : ℚ) := by
  have h := collatzQ_intCast (n : ℤ)
  rw [compStepInt_ofNat] at h
  exact_mod_cast h

/-- Agreement of `collatzQIter` with `compIter` on `ℕ`. -/
theorem collatzQIter_natCast (k n : ℕ) :
    collatzQIter k (n : ℚ) = (compIter k n : ℚ) := by
  have h := collatzQIter_intCast k (n : ℤ)
  rw [compIterInt_ofNat] at h
  exact_mod_cast h

end RationalDynamics

/-!
## §2. Böhm–Sontacchi (1978) Formula, Exact `2^S` Bijection, & Moreau Minimal-Period Counting
-/

section BohmSontacchiAndMoreau

/-- Hamming weight (number of odd / `true` steps) of a binary parity word `w : Fin S → Bool`. -/
def bsWordWeight {S : ℕ} (w : Fin S → Bool) : ℕ :=
  (Finset.univ.filter (fun i : Fin S => w i = true)).card

/-- Böhm–Sontacchi (1978) numerator `∑_{i < S, w i} 3^{#{j > i | w j}} · 2^i`. -/
def bsNum {S : ℕ} (w : Fin S → Bool) : ℕ :=
  ∑ i : Fin S,
    if w i then
      3 ^ ((Finset.univ.filter (fun j : Fin S => i.val < j.val ∧ w j = true)).card) * 2 ^ i.val
    else 0

/-- Unique rational cycle point `bsRat w = bsNum w / (2^S - 3^(bsWordWeight w))` associated to `w`. -/
def bsRat {S : ℕ} (w : Fin S → Bool) : ℚ :=
  (bsNum w : ℚ) / ((2 : ℚ) ^ S - (3 : ℚ) ^ (bsWordWeight w))

/-- For every `S ≥ 1` and `k : ℕ`, `(2 : ℤ)^S ≠ (3 : ℤ)^k` (parity separation). -/
theorem two_pow_ne_three_pow_int {S : ℕ} (hS : 1 ≤ S) (k : ℕ) :
    (2 : ℤ) ^ S ≠ (3 : ℤ) ^ k := by
  intro h
  have h2 : (2 : ℤ) ∣ (2 : ℤ) ^ S := dvd_pow_self 2 (by omega)
  rw [h] at h2
  have hodd : Odd ((3 : ℤ) ^ k) := Odd.pow (by decide : Odd (3 : ℤ))
  rcases hodd with ⟨m, hm⟩
  rcases h2 with ⟨t, ht⟩
  omega

/-- Rational denominator `(2 : ℚ)^S - 3^k` is nonzero whenever `S ≥ 1`. -/
theorem two_pow_sub_three_pow_ne_zero_rat {S : ℕ} (hS : 1 ≤ S) (k : ℕ) :
    (2 : ℚ) ^ S - (3 : ℚ) ^ k ≠ 0 := by
  intro h
  have heq : (2 : ℚ) ^ S = (3 : ℚ) ^ k := sub_eq_zero.mp h
  have heqZ : (2 : ℤ) ^ S = (3 : ℤ) ^ k := by exact_mod_cast heq
  exact two_pow_ne_three_pow_int hS k heqZ

/-- Parity of `(2 : ℤ)^S - (3 : ℤ)^k` is always odd for `S ≥ 1`. -/
theorem odd_natAbs_two_pow_sub_three_pow {S : ℕ} (hS : 1 ≤ S) (k : ℕ) :
    Odd ((2 : ℤ) ^ S - (3 : ℤ) ^ k).natAbs := by
  have h2 : (2 : ℤ) ∣ (2 : ℤ) ^ S := dvd_pow_self 2 (by omega)
  have h3 : Odd ((3 : ℤ) ^ k) := Odd.pow (by decide : Odd (3 : ℤ))
  have hoddZ : Odd ((2 : ℤ) ^ S - (3 : ℤ) ^ k) := by
    rcases h2 with ⟨a, ha⟩
    rcases h3 with ⟨b, hb⟩
    refine ⟨a - b - 1, ?_⟩
    omega
  rw [← Nat.not_even_iff_odd, even_iff_two_dvd, ← Int.natCast_dvd]
  intro hdvd
  have hev : Even ((2 : ℤ) ^ S - (3 : ℤ) ^ k) := even_iff_two_dvd.mpr hdvd
  exact (Int.not_even_iff_odd.mpr hoddZ) hev

/-- Every Böhm–Sontacchi rational point `bsRat w` (`S ≥ 1`) lies in `ℚ_odd` and its reduced
denominator divides `|(2 : ℤ)^S - (3 : ℤ)^(bsWordWeight w)|`. -/
theorem bsRat_isOddDen {S : ℕ} (hS : 1 ≤ S) (w : Fin S → Bool) :
    IsOddDen (bsRat w) ∧ (bsRat w).den ∣ ((2 : ℤ) ^ S - (3 : ℤ) ^ (bsWordWeight w)).natAbs := by
  set D : ℤ := (2 : ℤ) ^ S - (3 : ℤ) ^ (bsWordWeight w)
  have hD_ne : D ≠ 0 := sub_ne_zero.mpr (two_pow_ne_three_pow_int hS (bsWordWeight w))
  have hD_odd : Odd D.natAbs := odd_natAbs_two_pow_sub_three_pow hS (bsWordWeight w)
  have hrat : bsRat w = ((bsNum w : ℤ) : ℚ) / (D : ℚ) := by
    unfold bsRat D; push_cast; rfl
  have hdvd : (bsRat w).den ∣ D.natAbs := by
    rw [hrat]
    exact (rat_div_int_den_dvd (bsNum w : ℤ) hD_ne).1
  exact ⟨Odd.of_dvd_nat hD_odd hdvd, hdvd⟩

/-- Snoc recursion for `bsWordWeight` on `Fin (S + 1) → Bool`. -/
private theorem bsWordWeight_snoc {S : ℕ} (w : Fin (S + 1) → Bool) :
    bsWordWeight w =
      bsWordWeight (fun i : Fin S => w i.castSucc) + (if w (Fin.last S) then 1 else 0) := by
  unfold bsWordWeight
  have hsum : ∀ {n : ℕ} (v : Fin n → Bool),
      (Finset.univ.filter (fun i : Fin n => v i = true)).card =
        ∑ i : Fin n, if v i then 1 else 0 := by
    intro n v
    rw [Finset.sum_boole]
    simp
  rw [hsum w, hsum (fun i : Fin S => w i.castSucc), Fin.sum_univ_castSucc]

/-- Snoc recursion for `bsNum` on `Fin (S + 1) → Bool`:
- if `w (Fin.last S) = false`, `bsNum w = bsNum w_init`;
- if `w (Fin.last S) = true`, `bsNum w = 3 * bsNum w_init + 2 ^ S`. -/
private theorem bsNum_snoc {S : ℕ} (w : Fin (S + 1) → Bool) :
    bsNum w =
      if w (Fin.last S) then
        3 * bsNum (fun i : Fin S => w i.castSucc) + 2 ^ S
      else
        bsNum (fun i : Fin S => w i.castSucc) := by
  unfold bsNum
  rw [Fin.sum_univ_castSucc]
  have hlast_empty :
      (Finset.univ.filter (fun j : Fin (S + 1) => (Fin.last S).val < j.val ∧ w j = true)) = ∅ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_and]
    intro hlt
    have := j.isLt
    simp only [Fin.val_last] at hlt
    omega
  have hcount : ∀ i : Fin S,
      (Finset.univ.filter (fun j : Fin (S + 1) => i.castSucc.val < j.val ∧ w j = true)).card =
        (Finset.univ.filter (fun j : Fin S => i.val < j.val ∧ w j.castSucc = true)).card +
          (if w (Fin.last S) then 1 else 0) := by
    intro i
    have hsum1 :
        (Finset.univ.filter (fun j : Fin (S + 1) => i.castSucc.val < j.val ∧ w j = true)).card =
          ∑ j : Fin (S + 1), if (i.castSucc.val < j.val ∧ w j = true) then 1 else 0 := by
      rw [Finset.sum_boole]; simp
    have hsum2 :
        (Finset.univ.filter (fun j : Fin S => i.val < j.val ∧ w j.castSucc = true)).card =
          ∑ j : Fin S, if (i.val < j.val ∧ w j.castSucc = true) then 1 else 0 := by
      rw [Finset.sum_boole]; simp
    rw [hsum1, hsum2, Fin.sum_univ_castSucc]
    congr 1
    simp only [Fin.val_castSucc, Fin.val_last, i.isLt, true_and]
  cases hlast : w (Fin.last S)
  · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [hcount i, hlast]
    simp
  · simp only [↓reduceIte, Fin.val_last]
    have hlast_empty' :
        (Finset.univ.filter (fun j : Fin (S + 1) => S < j.val ∧ w j = true)) = ∅ := by
      simpa only [Fin.val_last] using hlast_empty
    rw [hlast_empty', Finset.card_empty, pow_zero, one_mul, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [hcount i, hlast]
    simp only [↓reduceIte, Fin.val_castSucc]
    cases w i.castSucc
    · simp
    · simp only [↓reduceIte, pow_succ']; ring

/-- **Exact `S`-Step Böhm–Sontacchi Affine Identity**:
for every `q : ℚ` and `S : ℕ`,
`2^S * collatzQIter S q = 3^(bsWordWeight (collatzQWord S q)) * q + bsNum (collatzQWord S q)`. -/
theorem collatzQIter_affine (S : ℕ) (q : ℚ) :
    (2 : ℚ) ^ S * collatzQIter S q =
      (3 : ℚ) ^ (bsWordWeight (collatzQWord S q)) * q + (bsNum (collatzQWord S q) : ℚ) := by
  induction S with
  | zero =>
    unfold bsWordWeight bsNum
    simp [collatzQIter_zero]
  | succ S ih =>
    have hinit : (fun i : Fin S => collatzQWord (S + 1) q i.castSucc) = collatzQWord S q := by
      funext i; rfl
    have hlast : collatzQWord (S + 1) q (Fin.last S) = collatzQBit (collatzQIter S q) := rfl
    have hwt := bsWordWeight_snoc (collatzQWord (S + 1) q)
    have hnum := bsNum_snoc (collatzQWord (S + 1) q)
    rw [hinit, hlast] at hwt hnum
    rw [collatzQIter_succ', hwt, hnum]
    unfold collatzQBit collatzQ
    by_cases hev : Even (collatzQIter S q).num
    · have hnotodd : ¬ Odd (collatzQIter S q).num := Int.not_odd_iff_even.mpr hev
      simp only [hev, hnotodd, decide_false, Bool.false_eq_true, ↓reduceIte, add_zero]
      calc
        (2 : ℚ) ^ (S + 1) * (collatzQIter S q / 2) = (2 : ℚ) ^ S * collatzQIter S q := by
          rw [pow_succ]; ring
        _ = _ := ih
    · have hodd : Odd (collatzQIter S q).num := Int.not_even_iff_odd.mp hev
      simp only [hev, hodd, decide_true, ↓reduceIte]
      push_cast
      calc
        (2 : ℚ) ^ (S + 1) * ((3 * collatzQIter S q + 1) / 2)
            = 3 * ((2 : ℚ) ^ S * collatzQIter S q) + (2 : ℚ) ^ S := by rw [pow_succ]; ring
        _ = 3 * ((3 : ℚ) ^ bsWordWeight (collatzQWord S q) * q + (bsNum (collatzQWord S q) : ℚ)) +
              (2 : ℚ) ^ S := by rw [ih]
        _ = (3 : ℚ) ^ (bsWordWeight (collatzQWord S q) + 1) * q +
              (3 * (bsNum (collatzQWord S q) : ℚ) + (2 : ℚ) ^ S) := by rw [pow_succ']; ring

/-- Cyclic left shift of a binary parity word `w : Fin S → Bool` by 1 step. -/
def bsRot1 {S : ℕ} (w : Fin S → Bool) : Fin S → Bool :=
  fun i => w ⟨(i.val + 1) % S, Nat.mod_lt _ (Nat.pos_of_ne_zero (fun h => by
    have := i.isLt; omega))⟩

private theorem bsWordWeight_bsRot1 {S : ℕ} (w : Fin S → Bool) :
    bsWordWeight (bsRot1 w) = bsWordWeight w := by
  by_cases hS : S = 0
  · subst hS; unfold bsWordWeight; simp
  have hSpos : 0 < S := Nat.pos_of_ne_zero hS
  let e : Fin S ≃ Fin S :=
    { toFun := fun i => ⟨(i.val + 1) % S, Nat.mod_lt _ hSpos⟩
      invFun := fun i => ⟨(i.val + S - 1) % S, Nat.mod_lt _ hSpos⟩
      left_inv := fun i => by
        ext; dsimp only
        have hi := i.isLt
        by_cases h : i.val + 1 = S
        · rw [h, Nat.mod_self, zero_add]
          have hi' : S - 1 = i.val := by omega
          rw [hi']; exact Nat.mod_eq_of_lt hi
        · have hlt : i.val + 1 < S := by omega
          rw [Nat.mod_eq_of_lt hlt]
          have : i.val + 1 + S - 1 = i.val + S := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
      right_inv := fun i => by
        ext; dsimp only
        have hi := i.isLt
        by_cases h0 : i.val = 0
        · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega : S - 1 < S),
              show S - 1 + 1 = S by omega, Nat.mod_self]
        · have : i.val + S - 1 = (i.val - 1) + S := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : i.val - 1 < S),
              show i.val - 1 + 1 = i.val by omega, Nat.mod_eq_of_lt hi] }
  unfold bsWordWeight
  have hsum : ∀ v : Fin S → Bool,
      (Finset.univ.filter (fun i : Fin S => v i = true)).card = ∑ i : Fin S, if v i then 1 else 0 := by
    intro v; rw [Finset.sum_boole]; simp
  rw [hsum, hsum]
  exact Equiv.sum_comp e (fun i => if w i then 1 else 0)

/-- Parity of `bsNum w`: `Odd (bsNum w) ↔ w ⟨0, hS⟩ = true`. -/
private theorem odd_bsNum_iff {S : ℕ} (hS : 0 < S) (w : Fin S → Bool) :
    Odd (bsNum w) ↔ w ⟨0, hS⟩ = true := by
  obtain ⟨m, rfl⟩ : ∃ m, S = m + 1 := ⟨S - 1, by omega⟩
  unfold bsNum
  rw [Fin.sum_univ_succ]
  have heven_tail :
      Even (∑ i : Fin m,
        if w i.succ then
          3 ^ (Finset.univ.filter (fun j : Fin (m + 1) => i.succ.val < j.val ∧ w j = true)).card *
            2 ^ i.succ.val
        else 0) := by
    have h2dvd : ∀ i : Fin m,
        2 ∣ (if w i.succ then
          3 ^ (Finset.univ.filter (fun j : Fin (m + 1) => i.succ.val < j.val ∧ w j = true)).card *
            2 ^ i.succ.val
        else 0) := by
      intro i
      split_ifs
      · exact dvd_mul_of_dvd_right (dvd_pow_self 2 (by simp)) _
      · exact dvd_zero 2
    exact even_iff_two_dvd.mpr (Finset.dvd_sum (fun i _ => h2dvd i))
  have h0_eq : (0 : Fin (m + 1)) = ⟨0, hS⟩ := rfl
  rw [h0_eq]
  cases h0 : w ⟨0, hS⟩
  · simp only [Bool.false_eq_true, ↓reduceIte, zero_add, iff_false]
    exact Nat.not_odd_iff_even.mpr heven_tail
  · simp only [↓reduceIte, pow_zero, mul_one, iff_true]
    have hodd3 : Odd (3 ^ (Finset.univ.filter (fun j : Fin (m + 1) => 0 < j.val ∧ w j = true)).card) :=
      Odd.pow (by decide)
    exact hodd3.add_even heven_tail

/-- Exact `bsNum` cyclic-shift identity in `ℤ`:
- if `w 0 = false`, `2 * bsNum (bsRot1 w) = bsNum w`;
- if `w 0 = true`, `2 * bsNum (bsRot1 w) = 3 * bsNum w + (2^S - 3^(bsWordWeight w))`. -/
private theorem two_mul_bsNum_bsRot1 {S : ℕ} (hS : 0 < S) (w : Fin S → Bool) :
    (2 : ℤ) * (bsNum (bsRot1 w) : ℤ) =
      if w ⟨0, hS⟩ then
        3 * (bsNum w : ℤ) + ((2 : ℤ) ^ S - (3 : ℤ) ^ (bsWordWeight w))
      else
        (bsNum w : ℤ) := by
  obtain ⟨m, rfl⟩ : ∃ m, S = m + 1 := ⟨S - 1, by omega⟩
  have hrot_cast : ∀ i : Fin m, bsRot1 w i.castSucc = w i.succ := by
    intro i; unfold bsRot1; congr 1; ext; dsimp only
    rw [Fin.val_castSucc, Fin.val_succ]
    exact Nat.mod_eq_of_lt (by have := i.isLt; omega)
  have hrot_last : bsRot1 w (Fin.last m) = w ⟨0, hS⟩ := by
    unfold bsRot1; congr 1; ext; dsimp only; exact Nat.mod_self (m + 1)
  -- Compare tail of `bsNum w` with init of `bsNum (bsRot1 w)`.
  have htail_count : ∀ i : Fin m,
      (Finset.univ.filter (fun j : Fin (m + 1) => i.succ.val < j.val ∧ w j = true)).card =
        (Finset.univ.filter (fun j : Fin m => i.val < j.val ∧ w j.succ = true)).card := by
    intro i
    have hsum1 :
        (Finset.univ.filter (fun j : Fin (m + 1) => i.succ.val < j.val ∧ w j = true)).card =
          ∑ j : Fin (m + 1), if (i.succ.val < j.val ∧ w j = true) then 1 else 0 := by
      rw [Finset.sum_boole]; simp
    have hsum2 :
        (Finset.univ.filter (fun j : Fin m => i.val < j.val ∧ w j.succ = true)).card =
          ∑ j : Fin m, if (i.val < j.val ∧ w j.succ = true) then 1 else 0 := by
      rw [Finset.sum_boole]; simp
    rw [hsum1, hsum2, Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ, Nat.not_lt_zero, false_and, ↓reduceIte, zero_add]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have : i.val + 1 < j.val + 1 ↔ i.val < j.val := by omega
    simp only [this]
  have hbs_tail :
      bsNum w =
        (if w ⟨0, hS⟩ then 3 ^ (bsWordWeight w - 1) else 0) +
          2 * bsNum (fun i : Fin m => w i.succ) := by
    have h0_eq : (0 : Fin (m + 1)) = ⟨0, hS⟩ := rfl
    unfold bsNum
    rw [Fin.sum_univ_succ, h0_eq, Finset.mul_sum]
    congr 1
    · cases h0 : w ⟨0, hS⟩
      · simp
      · simp only [↓reduceIte, pow_zero, mul_one]
        congr 1
        have hwt_eq : bsWordWeight w =
            (Finset.univ.filter (fun j : Fin (m + 1) => 0 < j.val ∧ w j = true)).card + 1 := by
          unfold bsWordWeight
          have hsum1 : (Finset.univ.filter (fun j : Fin (m + 1) => w j = true)).card =
              ∑ j : Fin (m + 1), if w j then 1 else 0 := by rw [Finset.sum_boole]; simp
          have hsum2 :
              (Finset.univ.filter (fun j : Fin (m + 1) => 0 < j.val ∧ w j = true)).card =
                ∑ j : Fin (m + 1), if (0 < j.val ∧ w j = true) then 1 else 0 := by
            rw [Finset.sum_boole]; simp
          rw [hsum1, hsum2, Fin.sum_univ_succ, Fin.sum_univ_succ, h0_eq, h0]
          simp only [↓reduceIte, lt_self_iff_false, false_and, zero_add,
            Fin.val_succ, Nat.succ_pos, true_and]
          ring
        omega
    · refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [htail_count i]
      cases hw : w i.succ
      · simp [hw]
      · simp only [hw, ↓reduceIte, Fin.val_succ, pow_succ]; ring
  have hsnoc := bsNum_snoc (bsRot1 w)
  have hrot_init : (fun i : Fin m => bsRot1 w i.castSucc) = (fun i : Fin m => w i.succ) :=
    funext hrot_cast
  rw [hrot_init, hrot_last] at hsnoc
  cases h0 : w ⟨0, hS⟩
  · simp only [h0, Bool.false_eq_true, ↓reduceIte, zero_add] at hbs_tail hsnoc ⊢
    exact_mod_cast (by linarith : 2 * bsNum (bsRot1 w) = bsNum w)
  · simp only [h0, ↓reduceIte] at hbs_tail hsnoc ⊢
    have hwt_pos : 1 ≤ bsWordWeight w := by
      unfold bsWordWeight
      exact Finset.card_pos.mpr ⟨⟨0, hS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩⟩
    have h3pow : 3 * 3 ^ (bsWordWeight w - 1) = 3 ^ bsWordWeight w := by
      calc
        3 * 3 ^ (bsWordWeight w - 1) = 3 ^ ((bsWordWeight w - 1) + 1) := (pow_succ' 3 _).symm
        _ = 3 ^ bsWordWeight w := by congr 1; omega
    have hnat : 2 * bsNum (bsRot1 w) + 3 ^ bsWordWeight w = 3 * bsNum w + 2 ^ (m + 1) := by
      have h2m : 2 * 2 ^ m = 2 ^ (m + 1) := by rw [pow_succ']
      linarith
    have hZ : (2 : ℤ) * (bsNum (bsRot1 w) : ℤ) + (3 : ℤ) ^ (bsWordWeight w) =
        3 * (bsNum w : ℤ) + (2 : ℤ) ^ (m + 1) := by exact_mod_cast hnat
    linarith

/-- Parity bit of `bsRat w` equals the first bit `w ⟨0, hS⟩`. -/
theorem collatzQBit_bsRat {S : ℕ} (hS : 0 < S) (w : Fin S → Bool) :
    collatzQBit (bsRat w) = w ⟨0, hS⟩ := by
  set D : ℤ := (2 : ℤ) ^ S - (3 : ℤ) ^ (bsWordWeight w)
  have hD_ne : D ≠ 0 := sub_ne_zero.mpr (two_pow_ne_three_pow_int hS (bsWordWeight w))
  have hD_odd : Odd D.natAbs := odd_natAbs_two_pow_sub_three_pow hS (bsWordWeight w)
  have hrat : bsRat w = ((bsNum w : ℤ) : ℚ) / (D : ℚ) := by
    unfold bsRat D; push_cast; rfl
  have hmul : (bsRat w).num * D = (bsNum w : ℤ) * ((bsRat w).den : ℤ) := by
    rw [hrat]; exact (rat_div_int_den_dvd (bsNum w : ℤ) hD_ne).2
  have hqden_odd : Odd (bsRat w).den := (bsRat_isOddDen hS w).1
  have hD_oddZ : Odd D := by
    rw [← Int.not_even_iff_odd]
    intro hev
    have h2 : 2 ∣ D.natAbs := Int.natCast_dvd.mp (even_iff_two_dvd.mp hev)
    exact (Nat.not_even_iff_odd.mpr hD_odd) (even_iff_two_dvd.mpr h2)
  rcases hD_oddZ with ⟨m, hm⟩
  rcases hqden_odd with ⟨k, hk⟩
  rw [hm, hk] at hmul
  have hpar : (bsRat w).num % 2 = (bsNum w : ℤ) % 2 := by
    have hdiff : (bsRat w).num - (bsNum w : ℤ) =
        2 * ((bsNum w : ℤ) * (k : ℤ) - (bsRat w).num * m) := by
      push_cast at hmul; linarith
    omega
  have hodd_iff : Odd (bsRat w).num ↔ Odd (bsNum w) := by
    rw [Int.odd_iff, hpar, Nat.odd_iff]; omega
  unfold collatzQBit
  rw [Bool.eq_iff_iff, decide_eq_true_iff, hodd_iff, odd_bsNum_iff hS w]

/-- One step of `collatzQ` on `bsRat w` is exact cyclic left rotation `bsRat (bsRot1 w)`. -/
theorem collatzQ_bsRat {S : ℕ} (hS : 0 < S) (w : Fin S → Bool) :
    collatzQ (bsRat w) = bsRat (bsRot1 w) := by
  have hbit := collatzQBit_bsRat hS w
  have hrot := two_mul_bsNum_bsRot1 hS w
  have hwt : bsWordWeight (bsRot1 w) = bsWordWeight w := bsWordWeight_bsRot1 w
  have hden_ne : (2 : ℚ) ^ S - (3 : ℚ) ^ (bsWordWeight w) ≠ 0 :=
    two_pow_sub_three_pow_ne_zero_rat hS (bsWordWeight w)
  unfold collatzQ
  cases h0 : w ⟨0, hS⟩
  · rw [h0] at hbit hrot
    simp only [Bool.false_eq_true, ↓reduceIte] at hrot
    have hev : Even (bsRat w).num := by
      unfold collatzQBit at hbit
      exact Int.not_odd_iff_even.mp (of_decide_eq_false hbit)
    simp only [hev, ↓reduceIte]
    unfold bsRat
    rw [hwt]
    have hrotQ : (2 : ℚ) * (bsNum (bsRot1 w) : ℚ) = (bsNum w : ℚ) := by exact_mod_cast hrot
    field_simp [hden_ne]
    linarith
  · rw [h0] at hbit hrot
    simp only [↓reduceIte] at hrot
    have hodd : Odd (bsRat w).num := by
      unfold collatzQBit at hbit
      exact of_decide_eq_true hbit
    have hnev : ¬ Even (bsRat w).num := Int.not_even_iff_odd.mpr hodd
    simp only [hnev, ↓reduceIte]
    unfold bsRat
    rw [hwt]
    have hrotQ : (2 : ℚ) * (bsNum (bsRot1 w) : ℚ) =
        3 * (bsNum w : ℚ) + ((2 : ℚ) ^ S - (3 : ℚ) ^ (bsWordWeight w)) := by
      exact_mod_cast hrot
    field_simp [hden_ne]
    linarith

/-- Iterated cyclic shift formula: `((bsRot1^[t]) w) i = w ⟨(i.val + t) % S, _⟩`. -/
private theorem bsRot1_iterate {S : ℕ} (hS : 0 < S) (t : ℕ) (w : Fin S → Bool) (i : Fin S) :
    ((bsRot1^[t]) w) i = w ⟨(i.val + t) % S, Nat.mod_lt _ hS⟩ := by
  induction t generalizing w with
  | zero =>
    simp only [Function.iterate_zero, id_eq, add_zero]
    congr 1; ext; exact (Nat.mod_eq_of_lt i.isLt).symm
  | succ t ih =>
    rw [Function.iterate_succ_apply, ih (bsRot1 w)]
    unfold bsRot1
    congr 1; ext; dsimp only
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]

/-- Every `bsRat w` (`S ≥ 1`) is `S`-periodic under `collatzQ` and its `S`-step parity word is `w`. -/
theorem collatzQIter_bsRat {S : ℕ} (hS : 0 < S) (t : ℕ) (w : Fin S → Bool) :
    collatzQIter t (bsRat w) = bsRat ((bsRot1^[t]) w) := by
  induction t generalizing w with
  | zero => rfl
  | succ t ih =>
    rw [collatzQIter_succ, collatzQ_bsRat hS w, ih (bsRot1 w), ← Function.iterate_succ_apply]

theorem collatzQIter_period_bsRat {S : ℕ} (hS : 0 < S) (w : Fin S → Bool) :
    collatzQIter S (bsRat w) = bsRat w := by
  rw [collatzQIter_bsRat hS S w]
  congr 1; funext i
  rw [bsRot1_iterate hS S w i]
  congr 1; ext; dsimp only
  rw [Nat.add_mod_right]
  exact Nat.mod_eq_of_lt i.isLt

theorem collatzQWord_bsRat {S : ℕ} (hS : 0 < S) (w : Fin S → Bool) :
    collatzQWord S (bsRat w) = w := by
  funext i
  unfold collatzQWord
  rw [collatzQIter_bsRat hS i.val w, collatzQBit_bsRat hS, bsRot1_iterate hS i.val w ⟨0, hS⟩]
  simp only [zero_add]
  congr 1; ext; exact Nat.mod_eq_of_lt i.isLt

theorem bsRat_collatzQWord_of_periodic {S : ℕ} (hS : 0 < S) {q : ℚ}
    (hper : collatzQIter S q = q) :
    bsRat (collatzQWord S q) = q := by
  have haff := collatzQIter_affine S q
  rw [hper] at haff
  have hden_ne : (2 : ℚ) ^ S - (3 : ℚ) ^ (bsWordWeight (collatzQWord S q)) ≠ 0 :=
    two_pow_sub_three_pow_ne_zero_rat hS _
  unfold bsRat
  rw [div_eq_iff hden_ne]
  linarith

/-- **Theorem 2.1 (Böhm–Sontacchi 1978 Exact Bijection)**:
for every `S ≥ 1`, `w ↦ bsRat w` is an exact bijection between binary words `Fin S → Bool`
and `S`-periodic points of `collatzQ` in `ℚ_odd`. -/
def collatzQ_periodic_equiv_words {S : ℕ} (hS : 0 < S) :
    (Fin S → Bool) ≃ {q : ℚ // IsOddDen q ∧ collatzQIter S q = q} where
  toFun w := ⟨bsRat w, (bsRat_isOddDen hS w).1, collatzQIter_period_bsRat hS w⟩
  invFun q := collatzQWord S q.1
  left_inv w := collatzQWord_bsRat hS w
  right_inv q := Subtype.ext (bsRat_collatzQWord_of_periodic hS q.2.2)

/-- Exact count of `S`-periodic points in `ℚ_odd`: `= 2 ^ S` for every `S ≥ 1`. -/
theorem collatzQ_periodic_ncard {S : ℕ} (hS : 0 < S) :
    {q : ℚ | IsOddDen q ∧ collatzQIter S q = q}.Finite ∧
      {q : ℚ | IsOddDen q ∧ collatzQIter S q = q}.ncard = 2 ^ S := by
  let e := collatzQ_periodic_equiv_words hS
  have : Fintype {q : ℚ // IsOddDen q ∧ collatzQIter S q = q} := Fintype.ofEquiv _ e
  have hfin : {q : ℚ | IsOddDen q ∧ collatzQIter S q = q}.Finite := Set.toFinite _
  refine ⟨hfin, ?_⟩
  rw [Set.ncard_eq_toFinset_card _ hfin, ← Fintype.card_coe]
  let e2 : {q // q ∈ hfin.toFinset} ≃ (Fin S → Bool) :=
    (Equiv.subtypeEquivRight (fun _ => hfin.mem_toFinset)).trans e.symm
  rw [Fintype.card_congr e2, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- Minimal period `p ≥ 1` of a `ℚ_odd` periodic point under `collatzQ`. -/
def IsMinimalPeriodQ (p : ℕ) (q : ℚ) : Prop :=
  0 < p ∧ IsOddDen q ∧ collatzQIter p q = q ∧ ∀ d : ℕ, 0 < d → d < p → collatzQIter d q ≠ q

private theorem isMinimalPeriodQ_dvd {p S : ℕ} {q : ℚ} (hmin : IsMinimalPeriodQ p q)
    (hfix : collatzQIter S q = q) : p ∣ S := by
  by_contra hndvd
  set r := S % p
  have hr_pos : 0 < r := Nat.pos_of_ne_zero (fun h => hndvd (Nat.dvd_of_mod_eq_zero h))
  have hr_lt : r < p := Nat.mod_lt S hmin.1
  have hS_eq : r + (S / p) * p = S := by
    have hdm := Nat.div_add_mod S p
    have hcomm := mul_comm p (S / p)
    omega
  have hr_fix : collatzQIter r q = q := by
    calc
      collatzQIter r q = collatzQIter r (collatzQIter ((S / p) * p) q) := by
        rw [collatzQIter_mul_of_fixed hmin.2.2.1]
      _ = collatzQIter (r + (S / p) * p) q := (collatzQIter_add _ _ _).symm
      _ = collatzQIter S q := by rw [hS_eq]
      _ = q := hfix
  exact hmin.2.2.2 r hr_pos hr_lt hr_fix

/-- Divisor sum identity: `∑_{d ∣ p} |{q ∈ ℚ_odd : minimalPeriod q = d}| = 2 ^ p` for every `p ≥ 1`. -/
theorem collatzQ_minimalPeriod_divisor_sum {p : ℕ} (hp : 0 < p) :
    ∑ d ∈ p.divisors, {q : ℚ | IsMinimalPeriodQ d q}.ncard = 2 ^ p := by
  have hper_fin := (collatzQ_periodic_ncard hp).1
  have hper_card := (collatzQ_periodic_ncard hp).2
  have hsub : ∀ d ∈ p.divisors,
      {q : ℚ | IsMinimalPeriodQ d q} ⊆ {q : ℚ | IsOddDen q ∧ collatzQIter p q = q} := by
    intro d hd q hq
    rcases (Nat.mem_divisors.mp hd).1 with ⟨t, rfl⟩
    refine ⟨hq.2.1, ?_⟩
    rw [mul_comm]; exact collatzQIter_mul_of_fixed hq.2.2.1 t
  have hunion :
      (⋃ d ∈ p.divisors, {q : ℚ | IsMinimalPeriodQ d q}) =
        {q : ℚ | IsOddDen q ∧ collatzQIter p q = q} := by
    ext q
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨d, hd, hq⟩; exact hsub d hd hq
    · rintro ⟨hodd, hfix⟩
      have hex : ∃ d : ℕ, 0 < d ∧ collatzQIter d q = q := ⟨p, hp, hfix⟩
      classical
      let d := Nat.find hex
      have hd_spec : 0 < d ∧ collatzQIter d q = q := Nat.find_spec hex
      have hmin : IsMinimalPeriodQ d q :=
        ⟨hd_spec.1, hodd, hd_spec.2, fun k hk hlt hkf => Nat.find_min hex hlt ⟨hk, hkf⟩⟩
      exact ⟨d, Nat.mem_divisors.mpr ⟨isMinimalPeriodQ_dvd hmin hfix, hp.ne'⟩, hmin⟩
  classical
  let Sd : ℕ → Finset ℚ := fun d => hper_fin.toFinset.filter (fun q => IsMinimalPeriodQ d q)
  have hSd_card : ∀ d ∈ p.divisors, (Sd d).card = {q : ℚ | IsMinimalPeriodQ d q}.ncard := by
    intro d hd
    have heq : (Sd d : Set ℚ) = {q : ℚ | IsMinimalPeriodQ d q} := by
      ext q
      simp only [Sd, Finset.coe_filter, Set.mem_ofPred_eq, Set.Finite.mem_toFinset]
      exact ⟨fun h => h.2, fun h => ⟨hsub d hd h, h⟩⟩
    rw [← heq, Set.ncard_coe_finset]
  have hdisjF : (p.divisors : Set ℕ).PairwiseDisjoint Sd := by
    intro d₁ _ d₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro q h1 h2
    have h1' : IsMinimalPeriodQ d₁ q := (Finset.mem_filter.mp h1).2
    have h2' : IsMinimalPeriodQ d₂ q := (Finset.mem_filter.mp h2).2
    exact hne (Nat.dvd_antisymm (isMinimalPeriodQ_dvd h1' h2'.2.2.1) (isMinimalPeriodQ_dvd h2' h1'.2.2.1))
  have hbiUnion : p.divisors.biUnion Sd = hper_fin.toFinset := by
    ext q
    simp only [Finset.mem_biUnion, Sd, Finset.mem_filter, Set.Finite.mem_toFinset]
    constructor
    · rintro ⟨d, _, hq, _⟩; exact hq
    · intro hq
      have hmem : q ∈ ⋃ d ∈ p.divisors, {r : ℚ | IsMinimalPeriodQ d r} := by
        rw [hunion]; exact hq
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hmem
      rcases hmem with ⟨d, hd, hmin⟩
      exact ⟨d, hd, hq, hmin⟩
  calc
    ∑ d ∈ p.divisors, {q : ℚ | IsMinimalPeriodQ d q}.ncard
        = ∑ d ∈ p.divisors, (Sd d).card :=
          Finset.sum_congr rfl (fun d hd => (hSd_card d hd).symm)
    _ = (p.divisors.biUnion Sd).card := (Finset.card_biUnion hdisjF).symm
    _ = hper_fin.toFinset.card := by rw [hbiUnion]
    _ = {q : ℚ | IsOddDen q ∧ collatzQIter p q = q}.ncard :=
          (Set.ncard_eq_toFinset_card _ hper_fin).symm
    _ = 2 ^ p := hper_card

/-- **Theorem 2.2 (Exact Moreau / Witt Möbius Inversion for Primitive Rational Orbits)**:
for every `p ≥ 1`, the number of `ℚ_odd` points of exact minimal period `p` under `collatzQ` is
`∑ d ∈ p.divisors, μ(p / d) · 2^d`. -/
theorem collatzQ_minimalPeriod_ncard_moebius {p : ℕ} (hp : 0 < p) :
    ({q : ℚ | IsMinimalPeriodQ p q}.ncard : ℤ) =
      ∑ d ∈ p.divisors, (ArithmeticFunction.moebius (p / d) : ℤ) * (2 ^ d : ℤ) := by
  let f : ℕ → ℤ := fun n => if n = 0 then 0 else ({q : ℚ | IsMinimalPeriodQ n q}.ncard : ℤ)
  let g : ℕ → ℤ := fun n => if n = 0 then 0 else (2 ^ n : ℤ)
  have hfg : ∀ n > 0, ∑ d ∈ n.divisors, f d = g n := by
    intro n hn
    have hsum : ∑ d ∈ n.divisors, f d =
        ((∑ d ∈ n.divisors, {q : ℚ | IsMinimalPeriodQ d q}.ncard : ℕ) : ℤ) := by
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl (fun d hd => ?_)
      have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
      simp [f, hd0]
    rw [hsum, collatzQ_minimalPeriod_divisor_sum hn]
    simp [g, hn.ne']
  have hinv := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (R := ℤ) (f := f) (g := g)).mp hfg p hp
  have hfp : f p = ({q : ℚ | IsMinimalPeriodQ p q}.ncard : ℤ) := by simp [f, hp.ne']
  rw [← hfp, ← hinv]
  simp only [Int.cast_id]
  rw [Nat.sum_divisorsAntidiagonal' (f := fun a b => (ArithmeticFunction.moebius a : ℤ) * g b)]
  refine Finset.sum_congr rfl (fun d hd => ?_)
  have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
  simp [g, hd0]

/-- `collatzQ` preserves minimal period `p` and acts bijectively on `{q | IsMinimalPeriodQ p q}`. -/
private theorem isMinimalPeriodQ_collatzQ {p : ℕ} {q : ℚ} (h : IsMinimalPeriodQ p q) :
    IsMinimalPeriodQ p (collatzQ q) := by
  refine ⟨h.1, collatzQ_isOddDen h.2.1, ?_, ?_⟩
  · rw [← collatzQIter_succ, collatzQIter_succ', h.2.2.1]
  · intro d hd hlt hfix
    have hstep : collatzQIter (p - 1) (collatzQIter d (collatzQ q)) = collatzQIter (p - 1) (collatzQ q) :=
      congrArg (collatzQIter (p - 1)) hfix
    have hback : collatzQIter (p - 1) (collatzQ q) = q := by
      rw [← collatzQIter_succ, show p - 1 + 1 = p by omega, h.2.2.1]
    have hlhs : collatzQIter (p - 1) (collatzQIter d (collatzQ q)) = collatzQIter d q := by
      rw [← collatzQIter_add, ← collatzQIter_succ,
          show p - 1 + d + 1 = d + p by omega, collatzQIter_add, h.2.2.1]
    rw [hlhs, hback] at hstep
    exact h.2.2.2 d hd hlt hstep

/-- Every primitive `ℚ_odd` orbit of minimal period `p` has exact cardinality `p`, so `p` divides
`{q | IsMinimalPeriodQ p q}.ncard` (giving the exact integer Moreau necklace count `M(p) = ncard / p`). -/
theorem collatzQ_minimalPeriod_dvd_ncard {p : ℕ} (hp : 0 < p) :
    p ∣ {q : ℚ | IsMinimalPeriodQ p q}.ncard := by
  classical
  have hper_fin := (collatzQ_periodic_ncard hp).1
  let M : Finset ℚ := hper_fin.toFinset.filter (fun q => IsMinimalPeriodQ p q)
  have hM_card : M.card = {q : ℚ | IsMinimalPeriodQ p q}.ncard := by
    have heq : (M : Set ℚ) = {q : ℚ | IsMinimalPeriodQ p q} := by
      ext q
      simp only [M, Finset.coe_filter, Set.mem_ofPred_eq, Set.Finite.mem_toFinset]
      exact ⟨fun h => h.2, fun h => ⟨⟨h.2.1, h.2.2.1⟩, h⟩⟩
    rw [← heq, Set.ncard_coe_finset]
  rw [← hM_card]
  have hinv_M : ∀ q ∈ M, collatzQ q ∈ M := by
    intro q hq
    have hmin := (Finset.mem_filter.mp hq).2
    have hmin' := isMinimalPeriodQ_collatzQ hmin
    exact Finset.mem_filter.mpr ⟨hper_fin.mem_toFinset.mpr ⟨hmin'.2.1, hmin'.2.2.1⟩, hmin'⟩
  have hinj_M : ∀ q₁ ∈ M, ∀ q₂ ∈ M, collatzQ q₁ = collatzQ q₂ → q₁ = q₂ := by
    intro q₁ h1 q₂ h2 heq
    have hm1 := (Finset.mem_filter.mp h1).2
    have hm2 := (Finset.mem_filter.mp h2).2
    have hstep := congrArg (collatzQIter (p - 1)) heq
    rw [← collatzQIter_succ, ← collatzQIter_succ, show p - 1 + 1 = p by omega,
        hm1.2.2.1, hm2.2.2.1] at hstep
    exact hstep
  suffices hgen : ∀ n : ℕ, ∀ A : Finset ℚ, A.card = n → A ⊆ M → (∀ q ∈ A, collatzQ q ∈ A) → p ∣ A.card by
    exact hgen M.card M rfl (Finset.Subset.refl M) hinv_M
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro A hcard hsub hinv
    rcases A.eq_empty_or_nonempty with rfl | ⟨q₀, hq₀⟩
    · simp
    · let O : Finset ℚ := Finset.univ.image (fun r : Fin p => collatzQIter r.val q₀)
      have hmin0 : IsMinimalPeriodQ p q₀ := (Finset.mem_filter.mp (hsub hq₀)).2
      have hO_sub : O ⊆ A := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨r, _, rfl⟩
        have hiter : ∀ k : ℕ, collatzQIter k q₀ ∈ A := by
          intro k
          induction k with
          | zero => exact hq₀
          | succ k ihk => rw [collatzQIter_succ']; exact hinv _ ihk
        exact hiter r.val
      have hO_card : O.card = p := by
        have hinj : Function.Injective (fun r : Fin p => collatzQIter r.val q₀) := by
          intro r₁ r₂ heq
          by_contra hne
          have hne_val : r₁.val ≠ r₂.val := fun h => hne (Fin.ext h)
          have hpair : ∀ a b : ℕ, a < b → b < p → collatzQIter a q₀ = collatzQIter b q₀ → False := by
            intro a b hab hbp hEq
            have hstep := congrArg (collatzQIter (p - b)) hEq
            rw [← collatzQIter_add, ← collatzQIter_add, Nat.sub_add_cancel (le_of_lt hbp),
                hmin0.2.2.1] at hstep
            exact hmin0.2.2.2 (p - b + a) (by omega) (by omega) hstep
          rcases lt_or_gt_of_ne hne_val with hlt | hgt
          · exact hpair r₁.val r₂.val hlt r₂.isLt heq
          · exact hpair r₂.val r₁.val hgt r₁.isLt heq.symm
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
      have hO_inv : ∀ x ∈ O, collatzQ x ∈ O := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨r, _, rfl⟩
        rw [← collatzQIter_succ']
        by_cases hlast : r.val + 1 = p
        · rw [hlast, hmin0.2.2.1]
          exact Finset.mem_image.mpr ⟨⟨0, hp⟩, Finset.mem_univ _, rfl⟩
        · exact Finset.mem_image.mpr ⟨⟨r.val + 1, by have := r.isLt; omega⟩, Finset.mem_univ _, rfl⟩
      have hdiff_inv : ∀ q ∈ A \ O, collatzQ q ∈ A \ O := by
        intro q hq
        rcases Finset.mem_sdiff.mp hq with ⟨hqA, hqO⟩
        refine Finset.mem_sdiff.mpr ⟨hinv q hqA, fun hmem => hqO ?_⟩
        rcases Finset.mem_image.mp hmem with ⟨r, _, hr⟩
        have hpre_mem : collatzQIter (if r.val = 0 then p - 1 else r.val - 1) q₀ ∈ O := by
          split_ifs with h0
          · exact Finset.mem_image.mpr ⟨⟨p - 1, by omega⟩, Finset.mem_univ _, rfl⟩
          · exact Finset.mem_image.mpr ⟨⟨r.val - 1, by have := r.isLt; omega⟩, Finset.mem_univ _, rfl⟩
        have hpre_img : collatzQ (collatzQIter (if r.val = 0 then p - 1 else r.val - 1) q₀) = collatzQ q := by
          rw [← collatzQIter_succ', ← hr]
          split_ifs with h0
          · rw [show p - 1 + 1 = p by omega, h0, hmin0.2.2.1]; rfl
          · rw [show r.val - 1 + 1 = r.val by omega]
        have heq_q := hinj_M _ (hsub (hO_sub hpre_mem)) q (hsub hqA) hpre_img
        rwa [← heq_q]
      have hcard_eq : (A \ O).card + p = A.card := by
        rw [← hO_card, Finset.card_sdiff_add_card_eq_card hO_sub]
      have hlt : (A \ O).card < n := by omega
      have hdvd_diff : p ∣ (A \ O).card :=
        ih (A \ O).card hlt (A \ O) rfl (Finset.Subset.trans Finset.sdiff_subset hsub) hdiff_inv
      rw [← hcard_eq]
      exact dvd_add hdvd_diff (dvd_refl p)

end BohmSontacchiAndMoreau


/-!
## §3. Exact Sign Trichotomy & Sharp Extremal Rational-Cycle Sandwich
-/

section SignTrichotomyAndSandwich

/-- Exact geometric-sum identity: `∑ j : Fin k, 3^(k - 1 - j) * 2^j = 3^k - 2^k`. -/
private theorem sum_three_pow_two_pow (k : ℕ) :
    ∑ j : Fin k, 3 ^ (k - 1 - j.val) * 2 ^ j.val = 3 ^ k - 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
    have hsplit :
        ∑ j : Fin k, 3 ^ (k - j.val) * 2 ^ j.val =
          3 * ∑ j : Fin k, 3 ^ (k - 1 - j.val) * 2 ^ j.val := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      have hj := j.isLt
      have hexp : k - j.val = (k - 1 - j.val) + 1 := by omega
      rw [hexp, pow_succ']; ring
    rw [hsplit, ih]
    have hle : 2 ^ k ≤ 3 ^ k := Nat.pow_le_pow_left (by decide) k
    have h3 : 3 * (3 ^ k - 2 ^ k) + 2 ^ k = 3 ^ (k + 1) - 2 ^ (k + 1) := by
      have h1 : 3 ^ (k + 1) = 3 * 3 ^ k := pow_succ' 3 k
      have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
      omega
    exact h3

/-- Exact geometric-sum identity for `(4, 3)`: `∑ j : Fin k, 3^(k - 1 - j) * 4^j = 4^k - 3^k`. -/
private theorem sum_three_pow_four_pow (k : ℕ) :
    ∑ j : Fin k, 3 ^ (k - 1 - j.val) * 4 ^ j.val = 4 ^ k - 3 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
    have hsplit :
        ∑ j : Fin k, 3 ^ (k - j.val) * 4 ^ j.val =
          3 * ∑ j : Fin k, 3 ^ (k - 1 - j.val) * 4 ^ j.val := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      have hj := j.isLt
      have hexp : k - j.val = (k - 1 - j.val) + 1 := by omega
      rw [hexp, pow_succ']; ring
    rw [hsplit, ih]
    have hle : 3 ^ k ≤ 4 ^ k := Nat.pow_le_pow_left (by decide) k
    have h4 : 4 ^ (k + 1) = 4 * 4 ^ k := pow_succ' 4 k
    have h3 : 3 ^ (k + 1) = 3 * 3 ^ k := pow_succ' 3 k
    omega

/-- **Universal Ordered-Position Representation of `bsNum`**:
if `pos : Fin k → Fin S` is strictly monotone and its image is `{i | w i = true}`, then
`bsWordWeight w = k` and `bsNum w = ∑ j : Fin k, 3^(k - 1 - j) * 2^(pos j)`. -/
private theorem bsNum_eq_sum_of_strictMono {S k : ℕ} (w : Fin S → Bool)
    (pos : Fin k → Fin S) (hmono : StrictMono pos)
    (himg : Finset.univ.filter (fun i : Fin S => w i = true) = Finset.univ.image pos) :
    bsWordWeight w = k ∧
      bsNum w = ∑ j : Fin k, 3 ^ (k - 1 - j.val) * 2 ^ (pos j).val := by
  have hwt : bsWordWeight w = k := by
    unfold bsWordWeight
    rw [himg, Finset.card_image_of_injective _ hmono.injective, Finset.card_univ, Fintype.card_fin]
  refine ⟨hwt, ?_⟩
  unfold bsNum
  rw [← Finset.sum_filter, himg, Finset.sum_image (fun a _ b _ h => hmono.injective h)]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  congr 2
  have hflt :
      Finset.univ.filter (fun t : Fin S => (pos j).val < t.val ∧ w t = true) =
        (Finset.univ.filter (fun j' : Fin k => j.val < j'.val)).image pos := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨hlt, hwt_t⟩
      have ht_mem : t ∈ Finset.univ.image pos := by
        rw [← himg]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ t, hwt_t⟩
      rcases Finset.mem_image.mp ht_mem with ⟨j', _, rfl⟩
      refine ⟨j', ?_, rfl⟩
      exact hmono.lt_iff_lt.mp hlt
    · rintro ⟨j', hlt, rfl⟩
      refine ⟨hmono hlt, ?_⟩
      have hmem : pos j' ∈ Finset.univ.filter (fun i : Fin S => w i = true) := by
        rw [himg]; exact Finset.mem_image.mpr ⟨j', Finset.mem_univ _, rfl⟩
      exact (Finset.mem_filter.mp hmem).2
  rw [hflt, Finset.card_image_of_injective _ hmono.injective]
  let e : Fin (k - 1 - j.val) ≃ {j' : Fin k // j.val < j'.val} :=
    { toFun := fun r => ⟨⟨j.val + 1 + r.val, by have := r.isLt; have := j.isLt; omega⟩, by dsimp; omega⟩
      invFun := fun j' => ⟨j'.1.val - j.val - 1, by have := j'.1.isLt; have := j'.2; omega⟩
      left_inv := fun r => by ext; dsimp; omega
      right_inv := fun j' => by ext; dsimp; have := j'.2; omega }
  have hcard :
      (Finset.univ.filter (fun j' : Fin k => j.val < j'.val)).card =
        Fintype.card {j' : Fin k // j.val < j'.val} := by
    rw [Fintype.card_subtype]
  rw [hcard, ← Fintype.card_congr e, Fintype.card_fin]

/-- Strictly monotone maps `Fin k → Fin S` satisfy `j ≤ (pos j) ≤ j + (S - k)`. -/
private theorem strictMono_fin_bounds {k S : ℕ} (pos : Fin k → Fin S) (hmono : StrictMono pos)
    (j : Fin k) :
    j.val ≤ (pos j).val ∧ (pos j).val ≤ j.val + (S - k) := by
  have hlb : ∀ m : ℕ, ∀ (hm : m < k), m ≤ (pos ⟨m, hm⟩).val := by
    intro m
    induction m with
    | zero => intro _; exact Nat.zero_le _
    | succ m ih =>
      intro hm
      have hlt : pos ⟨m, by omega⟩ < pos ⟨m + 1, hm⟩ := hmono (by show m < m + 1; omega)
      have := ih (by omega)
      have hlt' : (pos ⟨m, by omega⟩).val < (pos ⟨m + 1, hm⟩).val := hlt
      omega
  have hub : ∀ d : ℕ, ∀ (hd : d < k), (pos ⟨k - 1 - d, by omega⟩).val + d ≤ S - 1 := by
    intro d
    induction d with
    | zero =>
      intro hd
      have := (pos ⟨k - 1 - 0, by omega⟩).isLt
      omega
    | succ d ih =>
      intro hd
      have hlt : pos ⟨k - 1 - (d + 1), by omega⟩ < pos ⟨k - 1 - d, by omega⟩ :=
        hmono (by show k - 1 - (d + 1) < k - 1 - d; omega)
      have hlt' : (pos ⟨k - 1 - (d + 1), by omega⟩).val < (pos ⟨k - 1 - d, by omega⟩).val := hlt
      have := ih (by omega)
      omega
  refine ⟨hlb j.val j.isLt, ?_⟩
  have h2 := hub (k - 1 - j.val) (by omega)
  have heq : (⟨k - 1 - (k - 1 - j.val), by omega⟩ : Fin k) = j := by ext; dsimp; omega
  rw [heq] at h2
  have hkS : k ≤ S := by
    have h1 := hlb (k - 1) (by omega)
    have h3 := (pos ⟨k - 1, by omega⟩).isLt
    omega
  omega

/-- `bsNum w = 0 ↔ bsWordWeight w = 0`. -/
theorem bsNum_eq_zero_iff {S : ℕ} (w : Fin S → Bool) :
    bsNum w = 0 ↔ bsWordWeight w = 0 := by
  constructor
  · intro h0
    unfold bsNum at h0
    rw [Finset.sum_eq_zero_iff] at h0
    unfold bsWordWeight
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _
    have hi := h0 i (Finset.mem_univ i)
    cases hw : w i
    · simp
    · simp only [hw, ↓reduceIte] at hi
      have hpos : 0 < 3 ^ (Finset.univ.filter (fun j : Fin S => i.val < j.val ∧ w j = true)).card *
          2 ^ i.val := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
      omega
  · intro hwt
    unfold bsWordWeight at hwt
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hwt
    unfold bsNum
    apply Finset.sum_eq_zero
    intro i _
    have hne : w i ≠ true := hwt (Finset.mem_univ i)
    simp [hne]

/-- `bsNum w > 0 ↔ 1 ≤ bsWordWeight w`. -/
theorem bsNum_pos_iff {S : ℕ} (w : Fin S → Bool) :
    0 < bsNum w ↔ 1 ≤ bsWordWeight w := by
  have h := bsNum_eq_zero_iff w
  omega

/-- **Theorem 3.1 (Exact Sign Trichotomy of Rational Periodic Points `bsRat w`)**:
for every `S ≥ 1` and `w : Fin S → Bool` with `k = bsWordWeight w`:
- `bsRat w = 0 ↔ k = 0`,
- `0 < bsRat w ↔ 1 ≤ k ∧ 3 ^ k < 2 ^ S`,
- `bsRat w < 0 ↔ 2 ^ S < 3 ^ k`. -/
theorem bsRat_sign_trichotomy {S : ℕ} (hS : 1 ≤ S) (w : Fin S → Bool) :
    (bsRat w = 0 ↔ bsWordWeight w = 0) ∧
    (0 < bsRat w ↔ 1 ≤ bsWordWeight w ∧ 3 ^ bsWordWeight w < 2 ^ S) ∧
    (bsRat w < 0 ↔ 2 ^ S < 3 ^ bsWordWeight w) := by
  set k := bsWordWeight w
  have hden_ne : (2 : ℚ) ^ S - (3 : ℚ) ^ k ≠ 0 := two_pow_sub_three_pow_ne_zero_rat hS k
  have hneN : 2 ^ S ≠ 3 ^ k := by
    intro h; exact two_pow_ne_three_pow_int hS k (by exact_mod_cast h)
  refine ⟨?_, ?_, ?_⟩
  · unfold bsRat
    rw [div_eq_zero_iff]
    have hden' : (2 : ℚ) ^ S - (3 : ℚ) ^ bsWordWeight w ≠ 0 := hden_ne
    simp only [hden', or_false, Nat.cast_eq_zero]
    exact bsNum_eq_zero_iff w
  · constructor
    · intro hpos
      have hnum_ne : bsNum w ≠ 0 := by
        intro h0
        unfold bsRat at hpos; rw [h0, Nat.cast_zero, zero_div] at hpos; exact lt_irrefl 0 hpos
      have hk1 : 1 ≤ k := (bsNum_pos_iff w).mp (Nat.pos_of_ne_zero hnum_ne)
      have hnum_pos : (0 : ℚ) < (bsNum w : ℚ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hnum_ne)
      have hden_pos : (0 : ℚ) < (2 : ℚ) ^ S - (3 : ℚ) ^ k := by
        unfold bsRat at hpos
        exact (div_pos_iff_of_pos_left hnum_pos).mp hpos
      have hltQ : (3 : ℚ) ^ k < (2 : ℚ) ^ S := sub_pos.mp hden_pos
      exact ⟨hk1, by exact_mod_cast hltQ⟩
    · rintro ⟨hk1, hlt⟩
      have hnum_pos : (0 : ℚ) < (bsNum w : ℚ) := Nat.cast_pos.mpr ((bsNum_pos_iff w).mpr hk1)
      have hden_pos : (0 : ℚ) < (2 : ℚ) ^ S - (3 : ℚ) ^ k :=
        sub_pos.mpr (by exact_mod_cast hlt)
      exact div_pos hnum_pos hden_pos
  · constructor
    · intro hneg
      have hnum_ne : bsNum w ≠ 0 := by
        intro h0
        unfold bsRat at hneg; rw [h0, Nat.cast_zero, zero_div] at hneg; exact lt_irrefl 0 hneg
      have hnum_pos : (0 : ℚ) < (bsNum w : ℚ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hnum_ne)
      have hden_neg : (2 : ℚ) ^ S - (3 : ℚ) ^ k < 0 := by
        unfold bsRat at hneg
        by_contra hge
        have hpos := div_pos hnum_pos (lt_of_le_of_ne (not_lt.mp hge) (Ne.symm hden_ne))
        linarith
      have hltQ : (2 : ℚ) ^ S < (3 : ℚ) ^ k := sub_neg.mp hden_neg
      exact_mod_cast hltQ
    · intro hlt
      have hk1 : 1 ≤ k := by
        by_contra h0
        have hk0 : k = 0 := by omega
        rw [hk0, pow_zero] at hlt
        have : 2 ≤ 2 ^ S := by
          calc 2 = 2 ^ 1 := (pow_one 2).symm
            _ ≤ 2 ^ S := Nat.pow_le_pow_right (by decide) hS
        omega
      have hnum_pos : (0 : ℚ) < (bsNum w : ℚ) := Nat.cast_pos.mpr ((bsNum_pos_iff w).mpr hk1)
      have hden_neg : (2 : ℚ) ^ S - (3 : ℚ) ^ k < 0 := sub_neg.mpr (by exact_mod_cast hlt)
      exact div_neg_of_pos_of_neg hnum_pos hden_neg

/-- The all-odd word `1^S` produces the exact fixed point `bsRat (fun _ => true) = -1`. -/
theorem bsRat_all_true {S : ℕ} (hS : 1 ≤ S) :
    bsRat (fun _ : Fin S => true) = -1 := by
  have hrep := bsNum_eq_sum_of_strictMono (fun _ : Fin S => true) (fun j : Fin S => j)
    (fun _ _ h => h) (by ext i; simp)
  rw [sum_three_pow_two_pow] at hrep
  have hden_ne : (2 : ℚ) ^ S - (3 : ℚ) ^ S ≠ 0 := two_pow_sub_three_pow_ne_zero_rat hS S
  have hle : 2 ^ S ≤ 3 ^ S := Nat.pow_le_pow_left (by decide) S
  unfold bsRat
  rw [hrep.1, hrep.2, Nat.cast_sub hle]
  push_cast
  field_simp [hden_ne]
  ring

/-- Extremal minimal-numerator word `1^k 0^{S - k}` of length `S` and weight `k ≤ S`. -/
def bsWordMin (S k : ℕ) : Fin S → Bool :=
  fun i => decide (i.val < k)

/-- Extremal maximal-numerator word `0^{S - k} 1^k` of length `S` and weight `k ≤ S`. -/
def bsWordMax (S k : ℕ) : Fin S → Bool :=
  fun i => decide (S - k ≤ i.val)

/-- **Theorem 3.2 (Sharp Extremal Numerator Sandwich & Exact Attainment)**:
for every `w : Fin S → Bool` with `k = bsWordWeight w`,
`3^k - 2^k ≤ bsNum w ≤ 2^(S - k) * (3^k - 2^k)`,
with exact attainment at `bsWordMin S k` and `bsWordMax S k`. -/
theorem bsNum_extremal_sandwich {S : ℕ} (w : Fin S → Bool) :
    3 ^ bsWordWeight w - 2 ^ bsWordWeight w ≤ bsNum w ∧
      bsNum w ≤ 2 ^ (S - bsWordWeight w) * (3 ^ bsWordWeight w - 2 ^ bsWordWeight w) := by
  set k := bsWordWeight w
  let T : Finset (Fin S) := Finset.univ.filter (fun i : Fin S => w i = true)
  have hT_card : T.card = k := rfl
  let pos : Fin k ↪o Fin S := T.orderEmbOfFin hT_card
  have himg : T = Finset.univ.image pos := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro hx
      have hmem : x ∈ Set.range pos := by
        rw [Finset.range_orderEmbOfFin]; exact hx
      rcases hmem with ⟨j, rfl⟩
      exact ⟨j, rfl⟩
    · rintro ⟨j, rfl⟩
      exact Finset.orderEmbOfFin_mem T hT_card j
  have hrep := (bsNum_eq_sum_of_strictMono w pos pos.strictMono himg).2
  rw [hrep, ← sum_three_pow_two_pow k, Finset.mul_sum]
  constructor
  · refine Finset.sum_le_sum (fun j _ => ?_)
    have hlb := (strictMono_fin_bounds pos pos.strictMono j).1
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hlb)
  · refine Finset.sum_le_sum (fun j _ => ?_)
    have hub := (strictMono_fin_bounds pos pos.strictMono j).2
    calc
      3 ^ (k - 1 - j.val) * 2 ^ (pos j).val
          ≤ 3 ^ (k - 1 - j.val) * 2 ^ (j.val + (S - k)) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hub)
      _ = 2 ^ (S - k) * (3 ^ (k - 1 - j.val) * 2 ^ j.val) := by
            rw [pow_add]; ring

theorem bsNum_bsWordMin {S k : ℕ} (hk : k ≤ S) :
    bsWordWeight (bsWordMin S k) = k ∧ bsNum (bsWordMin S k) = 3 ^ k - 2 ^ k := by
  let pos : Fin k → Fin S := fun j => ⟨j.val, by have := j.isLt; omega⟩
  have hmono : StrictMono pos := fun a b hab => hab
  have himg : Finset.univ.filter (fun i : Fin S => bsWordMin S k i = true) = Finset.univ.image pos := by
    ext i
    simp only [bsWordMin, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
      Finset.mem_image]
    constructor
    · intro hi; exact ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
    · rintro ⟨j, rfl⟩; exact j.isLt
  have hrep := bsNum_eq_sum_of_strictMono (bsWordMin S k) pos hmono himg
  refine ⟨hrep.1, ?_⟩
  rw [hrep.2]
  exact sum_three_pow_two_pow k

theorem bsNum_bsWordMax {S k : ℕ} (hk : k ≤ S) :
    bsWordWeight (bsWordMax S k) = k ∧
      bsNum (bsWordMax S k) = 2 ^ (S - k) * (3 ^ k - 2 ^ k) := by
  let pos : Fin k → Fin S := fun j => ⟨S - k + j.val, by have := j.isLt; omega⟩
  have hmono : StrictMono pos := fun a b hab => by
    show S - k + a.val < S - k + b.val
    have : a.val < b.val := hab
    omega
  have himg : Finset.univ.filter (fun i : Fin S => bsWordMax S k i = true) = Finset.univ.image pos := by
    ext i
    simp only [bsWordMax, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
      Finset.mem_image]
    constructor
    · intro hi
      exact ⟨⟨i.val - (S - k), by have := i.isLt; omega⟩, Fin.ext (by dsimp [pos]; omega)⟩
    · rintro ⟨j, rfl⟩; dsimp [pos]; omega
  have hrep := bsNum_eq_sum_of_strictMono (bsWordMax S k) pos hmono himg
  refine ⟨hrep.1, ?_⟩
  rw [hrep.2, ← sum_three_pow_two_pow k, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  dsimp only [pos]
  rw [pow_add]; ring

/-- **Theorem 3.3 (Sharp Positive Rational-Cycle Sandwich)**:
for every positive rational cycle word (`1 ≤ k` and `3^k < 2^S`),
`(3^k - 2^k) / (2^S - 3^k) ≤ bsRat w ≤ 2^(S - k) * (3^k - 2^k) / (2^S - 3^k)`. -/
theorem bsRat_pos_sandwich {S : ℕ} (w : Fin S → Bool)
    (hlt : 3 ^ bsWordWeight w < 2 ^ S) :
    (((3 ^ bsWordWeight w - 2 ^ bsWordWeight w : ℕ) : ℚ) /
        ((2 : ℚ) ^ S - (3 : ℚ) ^ bsWordWeight w)) ≤ bsRat w ∧
      bsRat w ≤
        (((2 ^ (S - bsWordWeight w) * (3 ^ bsWordWeight w - 2 ^ bsWordWeight w) : ℕ) : ℚ) /
          ((2 : ℚ) ^ S - (3 : ℚ) ^ bsWordWeight w)) := by
  have hden_pos : (0 : ℚ) < (2 : ℚ) ^ S - (3 : ℚ) ^ bsWordWeight w :=
    sub_pos.mpr (by exact_mod_cast hlt)
  have hsand := bsNum_extremal_sandwich w
  unfold bsRat
  exact ⟨div_le_div_of_nonneg_right (by exact_mod_cast hsand.1) (le_of_lt hden_pos),
    div_le_div_of_nonneg_right (by exact_mod_cast hsand.2) (le_of_lt hden_pos)⟩

/-- **Theorem 3.4 (Sharp Negative Rational-Cycle Sandwich)**:
for every negative rational cycle word (`2^S < 3^k`),
`-2^(S - k) * (3^k - 2^k) / (3^k - 2^S) ≤ bsRat w ≤ -(3^k - 2^k) / (3^k - 2^S)`. -/
theorem bsRat_neg_sandwich {S : ℕ} (w : Fin S → Bool)
    (hlt : 2 ^ S < 3 ^ bsWordWeight w) :
    -(((2 ^ (S - bsWordWeight w) * (3 ^ bsWordWeight w - 2 ^ bsWordWeight w) : ℕ) : ℚ) /
        ((3 : ℚ) ^ bsWordWeight w - (2 : ℚ) ^ S)) ≤ bsRat w ∧
      bsRat w ≤
        -(((3 ^ bsWordWeight w - 2 ^ bsWordWeight w : ℕ) : ℚ) /
          ((3 : ℚ) ^ bsWordWeight w - (2 : ℚ) ^ S)) := by
  have hden_pos : (0 : ℚ) < (3 : ℚ) ^ bsWordWeight w - (2 : ℚ) ^ S :=
    sub_pos.mpr (by exact_mod_cast hlt)
  have hsand := bsNum_extremal_sandwich w
  have hrew : bsRat w = -((bsNum w : ℚ) / ((3 : ℚ) ^ bsWordWeight w - (2 : ℚ) ^ S)) := by
    unfold bsRat
    have hne : (3 : ℚ) ^ bsWordWeight w - (2 : ℚ) ^ S ≠ 0 := ne_of_gt hden_pos
    have hne' : (2 : ℚ) ^ S - (3 : ℚ) ^ bsWordWeight w ≠ 0 := by linarith
    field_simp [hne, hne']
    ring
  rw [hrew]
  exact ⟨neg_le_neg (div_le_div_of_nonneg_right (by exact_mod_cast hsand.2) (le_of_lt hden_pos)),
    neg_le_neg (div_le_div_of_nonneg_right (by exact_mod_cast hsand.1) (le_of_lt hden_pos))⟩

/-- Every negative rational cycle satisfies `bsRat w ≤ -1`, with equality iff `bsWordWeight w = S`. -/
theorem bsRat_neg_le_neg_one {S : ℕ} (hS : 1 ≤ S) (w : Fin S → Bool)
    (hlt : 2 ^ S < 3 ^ bsWordWeight w) :
    bsRat w ≤ -1 ∧ (bsRat w = -1 ↔ bsWordWeight w = S) := by
  set k := bsWordWeight w
  have hkS : k ≤ S := by
    have := Finset.card_filter_le (Finset.univ : Finset (Fin S)) (fun i => w i = true)
    simpa [k, bsWordWeight] using this
  have hden_pos : (0 : ℚ) < (3 : ℚ) ^ k - (2 : ℚ) ^ S := sub_pos.mpr (by exact_mod_cast hlt)
  have h2le : 2 ^ k ≤ 2 ^ S := Nat.pow_le_pow_right (by decide) hkS
  have h3ge : 2 ^ k ≤ 3 ^ k := Nat.pow_le_pow_left (by decide) k
  have hsand := (bsRat_neg_sandwich w hlt).2
  have hle1 : -(((3 ^ k - 2 ^ k : ℕ) : ℚ) / ((3 : ℚ) ^ k - (2 : ℚ) ^ S)) ≤ -1 := by
    rw [neg_le_neg_iff, one_le_div hden_pos, Nat.cast_sub h3ge]
    push_cast
    have h2leQ : (2 : ℚ) ^ k ≤ (2 : ℚ) ^ S := by exact_mod_cast h2le
    linarith
  refine ⟨le_trans hsand hle1, ⟨?_, ?_⟩⟩
  · intro heq
    by_contra hne
    have hklt : k < S := lt_of_le_of_ne hkS hne
    have h2lt : 2 ^ k < 2 ^ S := Nat.pow_lt_pow_right (by decide) hklt
    have hlt1 : -(((3 ^ k - 2 ^ k : ℕ) : ℚ) / ((3 : ℚ) ^ k - (2 : ℚ) ^ S)) < -1 := by
      rw [neg_lt_neg_iff, one_lt_div hden_pos, Nat.cast_sub h3ge]
      push_cast
      have h2ltQ : (2 : ℚ) ^ k < (2 : ℚ) ^ S := by exact_mod_cast h2lt
      linarith
    linarith
  · intro hk_eq
    have hall : w = fun _ => true := by
      funext i
      by_contra hfalse
      have hlt_card : (Finset.univ.filter (fun j : Fin S => w j = true)).card <
          (Finset.univ : Finset (Fin S)).card := by
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.filter_subset _ _, fun hEq => hfalse ?_⟩
        have hi : i ∈ Finset.univ.filter (fun j : Fin S => w j = true) := by
          rw [hEq]; exact Finset.mem_univ i
        exact (Finset.mem_filter.mp hi).2
      simp only [Finset.card_univ, Fintype.card_fin] at hlt_card
      change bsWordWeight w < S at hlt_card
      omega
    rw [hall]
    exact bsRat_all_true hS

/-- **Sparse-Slope Rational-Cycle Elimination**:
whenever `1 ≤ k` and `3^k * (2^(S - k) + 1) < 2^(S + 1)`, EVERY rational cycle of parameters
`(S, k)` satisfies `0 < bsRat w < 1`, eliminating all positive integer cycles of `(S, k)`! -/
theorem no_int_cycle_of_sparse_slope {S : ℕ} (hS : 1 ≤ S) (w : Fin S → Bool)
    (hk1 : 1 ≤ bsWordWeight w)
    (hsparse : 3 ^ bsWordWeight w * (2 ^ (S - bsWordWeight w) + 1) < 2 ^ (S + 1)) :
    0 < bsRat w ∧ bsRat w < 1 ∧ ∀ n : ℤ, bsRat w ≠ (n : ℚ) := by
  set k := bsWordWeight w
  have hkS : k ≤ S := by
    have := Finset.card_filter_le (Finset.univ : Finset (Fin S)) (fun i => w i = true)
    simpa [k, bsWordWeight] using this
  have h2pow : 2 ^ (S - k) * 2 ^ k = 2 ^ S := by
    rw [← pow_add, Nat.sub_add_cancel hkS]
  have h3lt2 : 3 ^ k < 2 ^ S := by
    have h1 : 1 ≤ 2 ^ (S - k) := Nat.one_le_pow _ 2 (by decide)
    have h2 : 2 * 3 ^ k ≤ 3 ^ k * (2 ^ (S - k) + 1) := by
      calc
        2 * 3 ^ k = 3 ^ k * (1 + 1) := by ring
        _ ≤ 3 ^ k * (2 ^ (S - k) + 1) := Nat.mul_le_mul_left _ (by omega)
    have h2S : 2 ^ (S + 1) = 2 * 2 ^ S := pow_succ' 2 S
    omega
  have hpos : 0 < bsRat w := ((bsRat_sign_trichotomy hS w).2.1).mpr ⟨hk1, h3lt2⟩
  have hub := (bsRat_pos_sandwich w h3lt2).2
  have hden_pos : (0 : ℚ) < (2 : ℚ) ^ S - (3 : ℚ) ^ k := sub_pos.mpr (by exact_mod_cast h3lt2)
  have hlt1 :
      (((2 ^ (S - k) * (3 ^ k - 2 ^ k) : ℕ) : ℚ) / ((2 : ℚ) ^ S - (3 : ℚ) ^ k)) < 1 := by
    rw [div_lt_one hden_pos]
    have hle : 2 ^ k ≤ 3 ^ k := Nat.pow_le_pow_left (by decide) k
    have hnat : 2 ^ (S - k) * (3 ^ k - 2 ^ k) + 3 ^ k < 2 ^ S := by
      have hmul : 2 ^ (S - k) * (3 ^ k - 2 ^ k) = 2 ^ (S - k) * 3 ^ k - 2 ^ S := by
        rw [Nat.mul_sub, h2pow]
      have h2S : 2 ^ (S + 1) = 2 * 2 ^ S := pow_succ' 2 S
      have hdist : 3 ^ k * (2 ^ (S - k) + 1) = 2 ^ (S - k) * 3 ^ k + 3 ^ k := by ring
      have hge2S : 2 ^ S ≤ 2 ^ (S - k) * 3 ^ k := by
        calc
          2 ^ S = 2 ^ (S - k) * 2 ^ k := h2pow.symm
          _ ≤ 2 ^ (S - k) * 3 ^ k := Nat.mul_le_mul_left _ hle
      omega
    have hQ : ((2 ^ (S - k) * (3 ^ k - 2 ^ k) : ℕ) : ℚ) + (3 : ℚ) ^ k < (2 : ℚ) ^ S := by
      exact_mod_cast hnat
    linarith
  have hbs_lt1 : bsRat w < 1 := lt_of_le_of_lt hub hlt1
  refine ⟨hpos, hbs_lt1, fun n heq => ?_⟩
  rw [heq] at hpos hbs_lt1
  have hn0 : (0 : ℤ) < n := by exact_mod_cast hpos
  have hn1 : n < (1 : ℤ) := by exact_mod_cast hbs_lt1
  omega

/-- Every `k = 1, S ≥ 3` rational cycle satisfies `0 < bsRat w < 1` (eliminating all `k = 1, S ≥ 3`
positive integer cycles in 3 lines!). -/
theorem no_int_cycle_of_weight_one_ge_three {S : ℕ} (hS : 3 ≤ S) (w : Fin S → Bool)
    (hk1 : bsWordWeight w = 1) :
    0 < bsRat w ∧ bsRat w < 1 ∧ ∀ n : ℤ, bsRat w ≠ (n : ℚ) := by
  apply no_int_cycle_of_sparse_slope (by omega) w (by omega)
  rw [hk1, pow_one]
  have h2pow : 4 * 2 ^ (S - 1) = 2 ^ (S + 1) := by
    calc
      4 * 2 ^ (S - 1) = 2 ^ 2 * 2 ^ (S - 1) := by norm_num
      _ = 2 ^ (2 + (S - 1)) := (pow_add 2 2 (S - 1)).symm
      _ = 2 ^ (S + 1) := by congr 1; omega
  have hge4 : 4 ≤ 2 ^ (S - 1) := by
    calc
      4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (S - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

end SignTrichotomyAndSandwich

/-!
## §4. Lagarias (1990) Denominator Structure, Universal `gcd(d, 6) = 1` Divisibility, & Exact Realizability
-/

section LagariasDenominatorTheory

/-- **Theorem 4.1 (Lagarias 1990 Denominator Coprimality & Divisibility)**:
every `ℚ_odd` periodic point `q` (`collatzQIter S q = q`, `S ≥ 1`) satisfies
`Nat.Coprime q.den 6` AND `(q.den : ℤ) ∣ |(2 : ℤ)^S - (3 : ℤ)^(bsWordWeight (collatzQWord S q))|`. -/
theorem collatzQ_periodic_den_coprime_six {S : ℕ} (hS : 1 ≤ S) {q : ℚ}
    (hper : collatzQIter S q = q) :
    Nat.Coprime q.den 6 ∧
      (q.den : ℤ) ∣ |(2 : ℤ) ^ S - (3 : ℤ) ^ (bsWordWeight (collatzQWord S q))| := by
  set w := collatzQWord S q
  set k := bsWordWeight w
  have hq_eq : q = bsRat w := (bsRat_collatzQWord_of_periodic hS hper).symm
  have hodd_dvd := bsRat_isOddDen hS w
  rw [← hq_eq] at hodd_dvd
  have hdvdZ : (q.den : ℤ) ∣ |(2 : ℤ) ^ S - (3 : ℤ) ^ k| := by
    rw [← Int.natCast_natAbs]
    exact Int.natCast_dvd_natCast.mpr hodd_dvd.2
  have hcop2 : Nat.Coprime q.den 2 := by
    rw [Nat.coprime_comm, Nat.prime_two.coprime_iff_not_dvd]
    intro h2
    exact (Nat.not_even_iff_odd.mpr hodd_dvd.1) (even_iff_two_dvd.mpr h2)
  have hcop3 : Nat.Coprime q.den 3 := by
    by_cases hk0 : k = 0
    · have hq0 : q = 0 := by rw [hq_eq]; exact ((bsRat_sign_trichotomy hS w).1).mpr hk0
      rw [hq0]; decide
    · rw [Nat.coprime_comm, Nat.prime_three.coprime_iff_not_dvd]
      intro h3
      have h3D : 3 ∣ ((2 : ℤ) ^ S - (3 : ℤ) ^ k).natAbs := dvd_trans h3 hodd_dvd.2
      have h3Z : (3 : ℤ) ∣ (2 : ℤ) ^ S - (3 : ℤ) ^ k := Int.natCast_dvd.mpr h3D
      have h3pow : (3 : ℤ) ∣ (3 : ℤ) ^ k := dvd_pow_self 3 hk0
      have h3two : (3 : ℤ) ∣ (2 : ℤ) ^ S := by
        have := dvd_add h3Z h3pow
        simpa using this
      have h3twoN : 3 ∣ 2 ^ S := by exact_mod_cast h3two
      have h3_dvd_2 : 3 ∣ 2 := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h3twoN
      omega
  have hcop6 : Nat.Coprime q.den 6 := by
    rw [show (6 : ℕ) = 2 * 3 by norm_num]
    exact hcop2.mul_right hcop3
  exact ⟨hcop6, hdvdZ⟩

/-- Explicit flipped alternating word of length `2 * k` (`k ≥ 2`) with odd steps at
`0, 3, 4, 6, 8, ..., 2 * k - 2`, giving `bsNum = (4^k - 3^k) + 4 * 3^(k - 2)`. -/
def lagariasFlippedWord (k : ℕ) : Fin (2 * k) → Bool :=
  fun i => decide (i.val = 0 ∨ i.val = 3 ∨ (4 ≤ i.val ∧ i.val % 2 = 0))

theorem lagariasFlippedWord_bsNum {k : ℕ} (hk : 2 ≤ k) :
    bsWordWeight (lagariasFlippedWord k) = k ∧
      bsNum (lagariasFlippedWord k) = (4 ^ k - 3 ^ k) + 4 * 3 ^ (k - 2) := by
  let pos : Fin k → Fin (2 * k) := fun j =>
    ⟨if j.val = 1 then 3 else 2 * j.val, by have := j.isLt; split_ifs <;> omega⟩
  have hmono : StrictMono pos := by
    intro a b hab
    have hlt : a.val < b.val := hab
    show (pos a).val < (pos b).val
    dsimp only [pos]
    split_ifs <;> omega
  have himg :
      Finset.univ.filter (fun i : Fin (2 * k) => lagariasFlippedWord k i = true) =
        Finset.univ.image pos := by
    ext i
    simp only [lagariasFlippedWord, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
      Finset.mem_image]
    constructor
    · rintro (h0 | h3 | ⟨h4, hev⟩)
      · exact ⟨⟨0, by omega⟩, Fin.ext (by dsimp [pos]; omega)⟩
      · exact ⟨⟨1, by omega⟩, Fin.ext (by dsimp [pos]; omega)⟩
      · refine ⟨⟨i.val / 2, by have := i.isLt; omega⟩, Fin.ext ?_⟩
        dsimp only [pos]
        have hne1 : i.val / 2 ≠ 1 := by omega
        simp only [hne1, ↓reduceIte]
        omega
    · rintro ⟨j, rfl⟩
      dsimp only [pos]
      by_cases hj0 : j.val = 0
      · simp [hj0]
      · by_cases hj1 : j.val = 1
        · simp [hj1]
        · right; right; simp only [hj1, ↓reduceIte]; omega
  have hrep := bsNum_eq_sum_of_strictMono (lagariasFlippedWord k) pos hmono himg
  refine ⟨hrep.1, ?_⟩
  rw [hrep.2, ← sum_three_pow_four_pow k]
  let j₁ : Fin k := ⟨1, by omega⟩
  have hterm : ∀ j : Fin k,
      3 ^ (k - 1 - j.val) * 2 ^ (pos j).val =
        3 ^ (k - 1 - j.val) * 4 ^ j.val + if j = j₁ then 4 * 3 ^ (k - 2) else 0 := by
    intro j
    by_cases hj : j = j₁
    · subst hj
      simp only [↓reduceIte, j₁, pos, pow_one]
      have hexp : k - 1 - 1 = k - 2 := by omega
      rw [hexp]; ring
    · have hj1 : j.val ≠ 1 := fun h => hj (Fin.ext h)
      simp only [hj, ↓reduceIte, pos, hj1, add_zero]
      have h4 : 2 ^ (2 * j.val) = 4 ^ j.val := by rw [pow_mul]; norm_num
      rw [h4]
  calc
    ∑ j : Fin k, 3 ^ (k - 1 - j.val) * 2 ^ (pos j).val
        = ∑ j : Fin k, (3 ^ (k - 1 - j.val) * 4 ^ j.val + if j = j₁ then 4 * 3 ^ (k - 2) else 0) :=
          Finset.sum_congr rfl (fun j _ => hterm j)
    _ = (∑ j : Fin k, 3 ^ (k - 1 - j.val) * 4 ^ j.val) +
          ∑ j : Fin k, (if j = j₁ then 4 * 3 ^ (k - 2) else 0) := Finset.sum_add_distrib
    _ = (∑ j : Fin k, 3 ^ (k - 1 - j.val) * 4 ^ j.val) + 4 * 3 ^ (k - 2) := by
          simp

/-- **Theorem 4.2 (Universal `gcd(d, 6) = 1` Positive Rational-Cycle Denominator Divisibility)**:
for EVERY `d ≥ 1` with `Nat.Coprime d 6`, there exists an explicit positive rational periodic point
`q > 0` (`IsOddDen q`, `collatzQIter S q = q` for `S ≥ 1`) whose reduced denominator is divisible by `d`! -/
theorem exists_pos_rat_cycle_den_dvd {d : ℕ} (hd : 1 ≤ d) (hcop : Nat.Coprime d 6) :
    ∃ q : ℚ, 0 < q ∧ IsOddDen q ∧ d ∣ q.den ∧ ∃ S : ℕ, 1 ≤ S ∧ collatzQIter S q = q := by
  by_cases hd1 : d = 1
  · subst hd1
    refine ⟨1, one_pos, odd_one, one_dvd _, 2, by omega, ?_⟩
    have h := collatzQIter_natCast 2 1
    simpa [compIter, compStep] using h
  · have hcop2 : Nat.Coprime d 2 := hcop.coprime_dvd_right (by decide : 2 ∣ 6)
    have hcop3 : Nat.Coprime d 3 := hcop.coprime_dvd_right (by decide : 3 ∣ 6)
    have hd5 : 5 ≤ d := by
      have hnd2 : ¬ 2 ∣ d := (Nat.prime_two.coprime_iff_not_dvd.mp hcop2.symm)
      have hnd3 : ¬ 3 ∣ d := (Nat.prime_three.coprime_iff_not_dvd.mp hcop3.symm)
      omega
    set k := Nat.totient d
    have hk_pos : 0 < k := Nat.totient_pos.mpr (by omega)
    have hk_even : Even k := Nat.totient_even (by omega)
    have hk2 : 2 ≤ k := by rcases hk_even with ⟨m, hm⟩; omega
    set w := lagariasFlippedWord k
    set q := bsRat w
    have hw := lagariasFlippedWord_bsNum hk2
    have hS_pos : 1 ≤ 2 * k := by omega
    have h4eq : (2 : ℕ) ^ (2 * k) = 4 ^ k := by rw [pow_mul]; norm_num
    have h3lt4 : 3 ^ k < 4 ^ k := Nat.pow_lt_pow_left (by decide) (by omega)
    have h3lt2S : 3 ^ bsWordWeight w < 2 ^ (2 * k) := by rw [hw.1, h4eq]; exact h3lt4
    have hq_pos : 0 < q := ((bsRat_sign_trichotomy hS_pos w).2.1).mpr ⟨by rw [hw.1]; omega, h3lt2S⟩
    have hq_odd : IsOddDen q := (bsRat_isOddDen hS_pos w).1
    have hq_per : collatzQIter (2 * k) q = q := collatzQIter_period_bsRat hS_pos w
    -- Euler's theorem: `4^k ≡ 1 [MOD d]` and `3^k ≡ 1 [MOD d]`, hence `d ∣ (4^k - 3^k)`.
    have hcop4 : Nat.Coprime 4 d := by
      rw [show (4 : ℕ) = 2 * 2 by norm_num]
      exact hcop2.symm.mul_left hcop2.symm
    have h4mod : 4 ^ k ≡ 1 [MOD d] := Nat.ModEq.pow_totient hcop4
    have h3mod : 3 ^ k ≡ 1 [MOD d] := Nat.ModEq.pow_totient hcop3.symm
    have h43_mod : 4 ^ k ≡ 3 ^ k [MOD d] := h4mod.trans h3mod.symm
    have hd_dvd_den : d ∣ 4 ^ k - 3 ^ k :=
      (Nat.modEq_iff_dvd' (le_of_lt h3lt4)).mp h43_mod.symm
    -- Coprimality of `d` with `bsNum w = (4^k - 3^k) + 4 * 3^(k - 2)`.
    have hcop_num : Nat.Coprime d (bsNum w) := by
      rw [hw.2]
      have hcop_extra : Nat.Coprime d (4 * 3 ^ (k - 2)) :=
        hcop4.symm.mul_right (hcop3.pow_right (k - 2))
      rcases hd_dvd_den with ⟨t, ht⟩
      rw [ht, Nat.coprime_mul_left_add_right]
      exact hcop_extra
    -- From `q = bsNum w / (4^k - 3^k)` we get `d ∣ bsNum w * q.den`, hence `d ∣ q.den`!
    have hden_ne : ((4 ^ k - 3 ^ k : ℕ) : ℤ) ≠ 0 := by omega
    have hq_frac : q = ((bsNum w : ℤ) : ℚ) / (((4 ^ k - 3 ^ k : ℕ) : ℤ) : ℚ) := by
      unfold q bsRat
      rw [hw.1, Nat.cast_sub (le_of_lt h3lt4)]
      have h2Q : (2 : ℚ) ^ (2 * k) = (4 : ℚ) ^ k := by exact_mod_cast h4eq
      rw [h2Q]; push_cast; rfl
    have hmul := (rat_div_int_den_dvd (bsNum w : ℤ) hden_ne).2
    rw [← hq_frac] at hmul
    have hmulN : q.num.natAbs * (4 ^ k - 3 ^ k) = bsNum w * q.den := by
      have h := congrArg Int.natAbs hmul
      simpa [Int.natAbs_mul] using h
    have hd_dvd_prod : d ∣ bsNum w * q.den := by
      rw [← hmulN]
      exact dvd_mul_of_dvd_right hd_dvd_den _
    have hd_dvd_qden : d ∣ q.den := hcop_num.dvd_of_dvd_mul_left hd_dvd_prod
    exact ⟨q, hq_pos, hq_odd, hd_dvd_qden, 2 * k, hS_pos, hq_per⟩

/-- Helper to certify an exact primitive positive rational cycle `a / d` of period `S` via pure kernel
reduction on `genCompIter d S a = a`. -/
private theorem rat_cycle_cert {a d S : ℕ} (ha : 0 < a) (hd : Odd d) (hcop : Nat.Coprime a d)
    (hS : 1 ≤ S) (hiter : genCompIter (d : ℤ) S (a : ℤ) = (a : ℤ)) :
    ∃ q : ℚ, 0 < q ∧ IsOddDen q ∧ q.den = d ∧ ∃ T : ℕ, 1 ≤ T ∧ collatzQIter T q = q := by
  have hd_pos : 0 < d := by rcases hd with ⟨m, rfl⟩; omega
  let q : ℚ := (a : ℚ) / (d : ℚ)
  have hq_pos : 0 < q := div_pos (Nat.cast_pos.mpr ha) (Nat.cast_pos.mpr hd_pos)
  have hq_odd : IsOddDen q := (rat_div_odd_props (a : ℤ) hd).2.1
  have hq_den : q.den = d := by
    have h1 := (rat_div_odd_props (a : ℤ) hd).1
    have hmul := (rat_div_int_den_dvd (a : ℤ) (b := (d : ℤ)) (by omega)).2
    have hnat : q.num.natAbs * d = a * q.den := by
      have h := congrArg Int.natAbs hmul
      simpa [q, Int.natAbs_mul] using h
    have h2 : d ∣ q.den := hcop.symm.dvd_of_dvd_mul_left ⟨q.num.natAbs, by linarith⟩
    exact Nat.dvd_antisymm h1 h2
  have hq_per : collatzQIter S q = q := by
    have h := collatzQIter_div_eq_genCompIter hd S (a : ℤ)
    rw [hiter] at h
    simpa [q] using h
  exact ⟨q, hq_pos, hq_odd, hq_den, S, hS, hq_per⟩

/-- **Theorem 4.3 (Exact Primitive Denominator Realizability for ALL `1 ≤ d ≤ 35`, `gcd(d, 6) = 1`)**:
every `d ∈ {1, 5, 7, 11, 13, 17, 19, 23, 25, 29, 31, 35}` is the **exact** reduced denominator
`q.den = d` of an explicit positive rational `collatzQ`-cycle (verified purely via `rfl` / `decide`). -/
theorem exists_pos_rat_cycle_den_eq_le_35 {d : ℕ} (hd1 : 1 ≤ d) (hd35 : d ≤ 35)
    (hcop : Nat.Coprime d 6) :
    ∃ q : ℚ, 0 < q ∧ IsOddDen q ∧ q.den = d ∧ ∃ S : ℕ, 1 ≤ S ∧ collatzQIter S q = q := by
  have hcases : d = 1 ∨ d = 5 ∨ d = 7 ∨ d = 11 ∨ d = 13 ∨ d = 17 ∨ d = 19 ∨
      d = 23 ∨ d = 25 ∨ d = 29 ∨ d = 31 ∨ d = 35 := by
    have h2 : ¬ 2 ∣ d := Nat.prime_two.coprime_iff_not_dvd.mp
      (hcop.coprime_dvd_right (by decide : 2 ∣ 6)).symm
    have h3 : ¬ 3 ∣ d := Nat.prime_three.coprime_iff_not_dvd.mp
      (hcop.coprime_dvd_right (by decide : 3 ∣ 6)).symm
    omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rat_cycle_cert (a := 1) (d := 1) (S := 2) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact rat_cycle_cert (a := 1) (d := 5) (S := 3) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact rat_cycle_cert (a := 5) (d := 7) (S := 4) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact rat_cycle_cert (a := 1) (d := 11) (S := 6) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact rat_cycle_cert (a := 1) (d := 13) (S := 4) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact rat_cycle_cert (a := 1) (d := 17) (S := 7) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact rat_cycle_cert (a := 5) (d := 19) (S := 11) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact rat_cycle_cert (a := 5) (d := 23) (S := 5) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact rat_cycle_cert (a := 7) (d := 25) (S := 16) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact rat_cycle_cert (a := 1) (d := 29) (S := 5) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact rat_cycle_cert (a := 13) (d := 31) (S := 23) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact rat_cycle_cert (a := 13) (d := 35) (S := 8) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- **Theorem 4.4 (Exact `ℚ_odd` Reformulation of the Positive Collatz Cycle Conjecture)**:
there are no nontrivial positive integer compressed Collatz cycles (`compIter S n = n` ⇒ `n ∈ {1, 2}`)
**if and only if** every positive Böhm–Sontacchi rational point `bsRat w` (`1 ≤ k, 3^k < 2^S`)
is either `1`, `2`, or strictly non-integral (`1 < (bsRat w).den`)! -/
theorem no_nontrivial_pos_compCycle_iff_bsRat_den_gt_one :
    (∀ S n : ℕ, 1 ≤ S → 1 ≤ n → compIter S n = n → n = 1 ∨ n = 2) ↔
      (∀ (S : ℕ), 1 ≤ S → ∀ (w : Fin S → Bool),
        1 ≤ bsWordWeight w → 3 ^ bsWordWeight w < 2 ^ S →
          bsRat w = 1 ∨ bsRat w = 2 ∨ 1 < (bsRat w).den) := by
  constructor
  · intro hno S hS w hk1 hlt
    by_cases hden : (bsRat w).den = 1
    · have hpos : 0 < bsRat w := ((bsRat_sign_trichotomy hS w).2.1).mpr ⟨hk1, hlt⟩
      have hnum_pos : 0 < (bsRat w).num := Rat.num_pos.mpr hpos
      have hq_int : bsRat w = ((bsRat w).num : ℚ) := by
        have := (Rat.num_div_den (bsRat w)).symm
        rw [hden, Nat.cast_one, div_one] at this
        exact this
      set n : ℕ := (bsRat w).num.toNat
      have hn_pos : 1 ≤ n := by omega
      have hq_nat : bsRat w = (n : ℚ) := by
        rw [hq_int]
        have : ((n : ℕ) : ℤ) = (bsRat w).num := Int.toNat_of_nonneg (le_of_lt hnum_pos)
        exact_mod_cast this.symm
      have hper := collatzQIter_period_bsRat hS w
      rw [hq_nat, collatzQIter_natCast] at hper
      have hcomp : compIter S n = n := by exact_mod_cast hper
      rcases hno S n hS hn_pos hcomp with h1 | h2
      · left; rw [hq_nat, h1]; norm_num
      · right; left; rw [hq_nat, h2]; norm_num
    · right; right
      have hpos_den : 0 < (bsRat w).den := (bsRat w).den_pos
      omega
  · intro hbs S n hS hn hcomp
    set q : ℚ := (n : ℚ)
    have hper : collatzQIter S q = q := by
      dsimp only [q]
      rw [collatzQIter_natCast, hcomp]
    set w := collatzQWord S q
    have hq_eq : bsRat w = q := bsRat_collatzQWord_of_periodic hS hper
    have hq_pos : 0 < bsRat w := by rw [hq_eq]; exact Nat.cast_pos.mpr hn
    have hsign := ((bsRat_sign_trichotomy hS w).2.1).mp hq_pos
    rcases hbs S hS w hsign.1 hsign.2 with h1 | h2 | hgt
    · rw [hq_eq] at h1; dsimp only [q] at h1; left; exact_mod_cast h1
    · rw [hq_eq] at h2; dsimp only [q] at h2; right; exact_mod_cast h2
    · rw [hq_eq] at hgt; simp [q] at hgt

/-- **Master `↔` Characterization of Divisors of Positive Rational-Cycle Denominators (Lagarias 1990)**:
a positive integer `d ≥ 1` divides the reduced denominator of some positive rational `collatzQ`-cycle
**if and only if** `Nat.Coprime d 6`! -/
theorem exists_pos_rat_cycle_den_dvd_iff {d : ℕ} (hd : 1 ≤ d) :
    (∃ q : ℚ, 0 < q ∧ IsOddDen q ∧ d ∣ q.den ∧ ∃ S : ℕ, 1 ≤ S ∧ collatzQIter S q = q) ↔
      Nat.Coprime d 6 := by
  constructor
  · rintro ⟨q, _, _, hdvd, S, hS, hper⟩
    exact (collatzQ_periodic_den_coprime_six hS hper).1.coprime_dvd_left hdvd
  · exact exists_pos_rat_cycle_den_dvd hd

end LagariasDenominatorTheory
