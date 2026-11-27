module

public import Collatz.FrancoPomeranceCrandall
public import Collatz.RationalCyclesAndLagarias1990
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lifting the Exponent, Bang–Zsigmondy Primitive Primes, Elementary `S`-Unit Gap `|2^S - 3^k| ≥ 25`,
# & Global Strong Connectivity of the Modular Collatz Transfer Graph `Γ_m`

This standalone module develops four foundational pillars of Diophantine and modular Collatz cycle
theory using strictly standard Lean foundations (`{propext, Classical.choice, Quot.sound}`):

1. **§1 — Lifting the Exponent (LTE) for Odd and Even Primes**:
   - Complete self-contained proofs of `lte_odd_prime` (`padicValNat p (a^n - b^n) = padicValNat p (a - b) + padicValNat p n`
     for every odd prime `p ∣ a - b`, `p ∤ a`, `p ∤ b`) and `lte_two_even` (`padicValNat 2 (a^n - b^n) =
     padicValNat 2 (a^2 - b^2) + padicValNat 2 n - 1` for odd `a > b` and even `n > 0`), specialized
     to `2^n - 1`, `3^n - 2^n`, and `3^n - 1`.
2. **§2 — Bang's Theorem (1886) for `2^n - 1` & Zsigmondy's Theorem (1892) for `3^n - 2^n`**:
   - Homogeneous cyclotomic integers `homCyclotomic n a b`, exact factorization
     `∏_{d ∣ n} homCyclotomic d a b = a^n - b^n`, elementary Möbius product representation, and
     complex-free Weierstrass lower bounds `4 * homCyclotomic n 2 1 > 2^φ(n)` and
     `20 * homCyclotomic n 3 2 > 3^φ(n)`.
   - **Bang's Theorem (`bang_two_pow_sub_one`)**: for every `n ≥ 2`, `n ≠ 6`, there exists an odd
     prime `p` with `orderOf (2 : ZMod p) = n` (and exact sole exception `n = 6`, `2^6 - 1 = 63`).
   - **Full Zsigmondy's Theorem (`zsigmondy_three_two`)**: for EVERY `n ≥ 2` (zero exceptions!),
     there exists a prime `p ≥ 5` with `orderOf ((3 : ZMod p) * (2 : ZMod p)⁻¹) = n`.
   - **Direct Collatz & Franco–Pomerance Corollaries**: exact Steiner `1`-cycle Zsigmondy divisibility
     (`steiner_one_cycle_zsigmondy_divisibility`), and infinitely many distinct primes `r` such that
     `p * r` is a Wieferich & Strong Crandall number for EVERY odd prime `p`
     (`infinitely_many_wieferich_primes_for_odd_prime`).
3. **§3 — Levi ben Gerson (1343) & Complete Elementary Classification of ALL `|2^S - 3^k| < 25`**:
   - Elementary proofs of Levi ben Gerson's equations `2^S - 3^k = ±1` and unit-denominator
     rational-cycle rigidity bridging `Collatz.RationalCyclesAndLagarias1990`.
   - Complete elementary modular-covering + difference-of-squares + Fermat-prime (`5, 17, 257`)
     classification of all 16 equations `2^S - 3^k = ±d` (`d ∈ {1, 5, 7, 11, 13, 17, 19, 23}`),
     plus the Master `S`-Unit Gap Theorem `two_pow_sub_three_pow_ge_25`.
4. **§4 — Exact Modular Collatz Transfer Graph `Γ_m` on `ℤ/mℤ` (`Nat.Coprime m 6`)**:
   - Bijectivity (`modStep0Equiv`, `modStep1Equiv`), exact `2`-in-regularity and `2`-out-regularity,
     exact Böhm–Sontacchi word-iteration affine identity `modWordIter_affine`, fixed-point
     characterization `modWordIter_fixed_iff`, and global strong connectivity + Eulerian transitivity
     of `Γ_m` for EVERY `m` coprime to `6`.
-/

@[expose] public section

open scoped BigOperators Classical

/-!
## §1. Lifting the Exponent (LTE) for Odd and Even Primes
-/

section LiftingTheExponent

/-- Geometric sum `∑_{j = 0}^{n - 1} a^j * b^{n - 1 - j}` over `ℕ`. -/
def geomSumNat (a b n : ℕ) : ℕ :=
  ∑ j ∈ Finset.range n, a ^ j * b ^ (n - 1 - j)

theorem geomSumNat_zero (a b : ℕ) : geomSumNat a b 0 = 0 := rfl

theorem geomSumNat_one (a b : ℕ) : geomSumNat a b 1 = 1 := by
  simp [geomSumNat]

theorem geomSumNat_succ (a b n : ℕ) :
    geomSumNat a b (n + 1) = a ^ n + b * geomSumNat a b n := by
  unfold geomSumNat
  rw [Finset.sum_range_succ, show n + 1 - 1 - n = 0 by omega, pow_zero, mul_one, add_comm,
      Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjlt : j < n := Finset.mem_range.mp hj
  have hsub : n - j = (n - 1 - j) + 1 := by omega
  rw [show n + 1 - 1 - j = n - j by omega, hsub, pow_succ]
  ring

theorem mul_geomSumNat {a b : ℕ} (hba : b ≤ a) (n : ℕ) :
    (a - b) * geomSumNat a b n = a ^ n - b ^ n := by
  induction n with
  | zero => simp [geomSumNat]
  | succ n ih =>
    have hpow : b ^ n ≤ a ^ n := Nat.pow_le_pow_left hba n
    have hpow1 : b ^ (n + 1) ≤ a ^ (n + 1) := Nat.pow_le_pow_left hba (n + 1)
    rw [geomSumNat_succ, mul_add]
    have h2 : (a - b) * (b * geomSumNat a b n) = b * (a ^ n - b ^ n) := by
      calc (a - b) * (b * geomSumNat a b n)
          = b * ((a - b) * geomSumNat a b n) := by ring
        _ = b * (a ^ n - b ^ n) := by rw [ih]
    rw [h2]
    zify [hba, hpow, hpow1]
    ring

theorem geomSumNat_pos {a b n : ℕ} (ha : 0 < a) (hn : 0 < n) :
    0 < geomSumNat a b n := by
  cases n with
  | zero => omega
  | succ n =>
    rw [geomSumNat_succ]
    have h1 : 0 < a ^ n := Nat.pow_pos ha
    omega

theorem geomSumNat_zmod_eq_mul {m a b n : ℕ} (hba : b ≤ a) (hdvd : m ∣ a - b) :
    (geomSumNat a b n : ZMod m) = (n : ZMod m) * (b : ZMod m) ^ (n - 1) := by
  have hab : (a : ZMod m) = (b : ZMod m) := by
    rcases hdvd with ⟨t, ht⟩
    have ha : a = b + m * t := by omega
    rw [ha, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero]
  cases n with
  | zero => simp [geomSumNat]
  | succ n =>
    unfold geomSumNat
    push_cast
    have hterm : ∀ j ∈ Finset.range (n + 1),
        (a : ZMod m) ^ j * (b : ZMod m) ^ (n - j) = (b : ZMod m) ^ n := fun j hj => by
      have hjlt : j < n + 1 := Finset.mem_range.mp hj
      rw [hab, ← pow_add, show j + (n - j) = n by omega]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast; rfl

theorem geomSumNat_zmod_sq_prime {p a b : ℕ} (hp : Nat.Prime p) (hp_odd : Odd p)
    (hba : b ≤ a) (hdvd : p ∣ a - b) :
    (geomSumNat a b p : ZMod (p ^ 2)) = (p : ZMod (p ^ 2)) * (b : ZMod (p ^ 2)) ^ (p - 1) := by
  set d := a - b
  have ha_eq : a = b + d := by omega
  have hd_sq : (d : ZMod (p ^ 2)) ^ 2 = 0 := by
    rcases hdvd with ⟨t, ht⟩
    have hcast : ((d : ZMod (p ^ 2)) ^ 2) = (((p ^ 2 * t ^ 2 : ℕ) : ZMod (p ^ 2))) := by
      have hnat : d ^ 2 = p ^ 2 * t ^ 2 := by rw [ht]; ring
      rw [← hnat]; push_cast; rfl
    rw [hcast, Nat.cast_mul, ZMod.natCast_self, zero_mul]
  have hpow_lin : ∀ j : ℕ,
      (a : ZMod (p ^ 2)) ^ j =
        (b : ZMod (p ^ 2)) ^ j +
          (j : ZMod (p ^ 2)) * (d : ZMod (p ^ 2)) * (b : ZMod (p ^ 2)) ^ (j - 1) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ (a : ZMod (p ^ 2)) j, ih, ha_eq, Nat.cast_add]
      cases j with
      | zero => simp
      | succ j =>
        have hstep : ((b : ZMod (p ^ 2)) ^ (j + 1) +
            ((j + 1 : ℕ) : ZMod (p ^ 2)) * (d : ZMod (p ^ 2)) * (b : ZMod (p ^ 2)) ^ j) *
            ((b : ZMod (p ^ 2)) + (d : ZMod (p ^ 2))) =
            (b : ZMod (p ^ 2)) ^ (j + 2) +
              ((j + 2 : ℕ) : ZMod (p ^ 2)) * (d : ZMod (p ^ 2)) * (b : ZMod (p ^ 2)) ^ (j + 1) +
              ((j + 1 : ℕ) : ZMod (p ^ 2)) * ((d : ZMod (p ^ 2)) ^ 2) * (b : ZMod (p ^ 2)) ^ j := by
          push_cast; ring
        have hsub1 : j + 1 - 1 = j := by omega
        have hsub2 : j + 1 + 1 - 1 = j + 1 := by omega
        rw [hsub1, hsub2, hstep, hd_sq, mul_zero, zero_mul, add_zero]
  have hp2 : 2 ≤ p := hp.two_le
  unfold geomSumNat
  push_cast
  have hterm : ∀ j ∈ Finset.range p,
      (a : ZMod (p ^ 2)) ^ j * (b : ZMod (p ^ 2)) ^ (p - 1 - j) =
        (b : ZMod (p ^ 2)) ^ (p - 1) +
          (j : ZMod (p ^ 2)) * (d : ZMod (p ^ 2)) * (b : ZMod (p ^ 2)) ^ (p - 2) := by
    intro j hj
    have hjlt : j < p := Finset.mem_range.mp hj
    rw [hpow_lin j, add_mul, ← pow_add, show j + (p - 1 - j) = p - 1 by omega]
    congr 1
    cases j with
    | zero => simp
    | succ j =>
      rw [mul_assoc, mul_assoc, ← pow_add, show j + 1 - 1 + (p - 1 - (j + 1)) = p - 2 by omega]
      ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
  have hsum_j : (∑ j ∈ Finset.range p, (j : ZMod (p ^ 2)) * (d : ZMod (p ^ 2)) *
      (b : ZMod (p ^ 2)) ^ (p - 2)) = 0 := by
    rw [← Finset.sum_mul, ← Finset.sum_mul]
    have htri : ∑ j ∈ Finset.range p, (j : ZMod (p ^ 2)) = ((p * (p - 1) / 2 : ℕ) : ZMod (p ^ 2)) := by
      have hnat := Finset.sum_range_id p
      rw [← hnat]; push_cast; rfl
    rw [htri]
    rcases hp_odd with ⟨m, hm⟩
    rcases hdvd with ⟨t, ht⟩
    have hmul_eq : (p * (p - 1) / 2) * d = p ^ 2 * (m * t) := by
      have h1 : p * (p - 1) / 2 = p * m := by
        rw [hm, show 2 * m + 1 - 1 = 2 * m by omega,
            show (2 * m + 1) * (2 * m) = 2 * ((2 * m + 1) * m) by ring,
            Nat.mul_div_cancel_left _ (by decide)]
      rw [h1, ht]; ring
    have hzero : ((p * (p - 1) / 2 : ℕ) : ZMod (p ^ 2)) * (d : ZMod (p ^ 2)) = 0 := by
      rw [← Nat.cast_mul, hmul_eq, Nat.cast_mul, ZMod.natCast_self, zero_mul]
    rw [hzero, zero_mul]
  rw [hsum_j, add_zero]

/-! ### Prime-Valuation Helper Bridges (`padicValNat` ↔ `Nat.factorization`) -/

theorem padicValNat_eq_factorization {p : ℕ} (hp : Nat.Prime p) (n : ℕ) :
    padicValNat p n = n.factorization p := by
  rw [Nat.factorization_def n hp, Nat.padicValNat_def]

theorem padicValNat_mul_prime {p a b : ℕ} (hp : Nat.Prime p) (ha : a ≠ 0) (hb : b ≠ 0) :
    padicValNat p (a * b) = padicValNat p a + padicValNat p b := by
  rw [padicValNat_eq_factorization hp, padicValNat_eq_factorization hp,
      padicValNat_eq_factorization hp, Nat.factorization_mul ha hb, Finsupp.add_apply]

theorem padicValNat_eq_zero_of_not_dvd_prime {p n : ℕ} (hp : Nat.Prime p) (hndvd : ¬ p ∣ n) :
    padicValNat p n = 0 := by
  rw [padicValNat_eq_factorization hp]
  exact Nat.factorization_eq_zero_of_not_dvd hndvd

theorem pow_dvd_iff_le_padicValNat_prime {p k n : ℕ} (hp : Nat.Prime p) (hn : n ≠ 0) :
    p ^ k ∣ n ↔ k ≤ padicValNat p n := by
  rw [padicValNat_eq_factorization hp]
  exact hp.pow_dvd_iff_le_factorization hn

theorem padicValNat_eq_one_of_dvd_not_sq {p n : ℕ} (hp : Nat.Prime p) (hn : n ≠ 0)
    (h1 : p ∣ n) (h2 : ¬ p ^ 2 ∣ n) :
    padicValNat p n = 1 := by
  have hge : 1 ≤ padicValNat p n := (pow_dvd_iff_le_padicValNat_prime hp hn).mp (by simpa using h1)
  have hlt : ¬ 2 ≤ padicValNat p n := fun h => h2 ((pow_dvd_iff_le_padicValNat_prime hp hn).mpr h)
  omega

theorem padicValNat_geomSumNat_prime {p a b : ℕ} (hp : Nat.Prime p) (hp_odd : Odd p)
    (hba : b < a) (hdvd : p ∣ a - b) (hnb : ¬ p ∣ b) :
    padicValNat p (geomSumNat a b p) = 1 := by
  have hpos : 0 < geomSumNat a b p := geomSumNat_pos (by omega) hp.pos
  have hmod := geomSumNat_zmod_sq_prime hp hp_odd hba.le hdvd
  have h1 : p ∣ geomSumNat a b p := by
    have hz : (geomSumNat a b p : ZMod p) = 0 := by
      rw [geomSumNat_zmod_eq_mul hba.le hdvd, ZMod.natCast_self, zero_mul]
    exact (ZMod.natCast_eq_zero_iff _ _).mp hz
  have h2 : ¬ p ^ 2 ∣ geomSumNat a b p := by
    intro hsq
    have hz : (geomSumNat a b p : ZMod (p ^ 2)) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hsq
    rw [hz] at hmod
    have hp2_dvd : p ^ 2 ∣ p * b ^ (p - 1) := by
      refine (ZMod.natCast_eq_zero_iff (p * b ^ (p - 1)) (p ^ 2)).mp ?_
      push_cast; exact hmod.symm
    have hp_dvd_bpow : p ∣ b ^ (p - 1) := by
      rw [sq] at hp2_dvd
      exact (Nat.mul_dvd_mul_iff_left hp.pos).mp hp2_dvd
    exact hnb (hp.dvd_of_dvd_pow hp_dvd_bpow)
  exact padicValNat_eq_one_of_dvd_not_sq hp hpos.ne' h1 h2

theorem padicValNat_pow_prime_sub_pow_prime {p a b : ℕ} (hp : Nat.Prime p) (hp_odd : Odd p)
    (hba : b < a) (hdvd : p ∣ a - b) (hnb : ¬ p ∣ b) :
    padicValNat p (a ^ p - b ^ p) = padicValNat p (a - b) + 1 := by
  rw [← mul_geomSumNat hba.le p,
      padicValNat_mul_prime hp (by omega) (geomSumNat_pos (by omega) hp.pos).ne',
      padicValNat_geomSumNat_prime hp hp_odd hba hdvd hnb]

theorem padicValNat_pow_sub_pow_of_not_dvd {p a b m : ℕ} (hp : Nat.Prime p)
    (hba : b < a) (hm : 0 < m) (hdvd : p ∣ a - b) (hnb : ¬ p ∣ b) (hnm : ¬ p ∣ m) :
    padicValNat p (a ^ m - b ^ m) = padicValNat p (a - b) := by
  rw [← mul_geomSumNat hba.le m,
      padicValNat_mul_prime hp (by omega) (geomSumNat_pos (by omega) hm).ne']
  have hndvd_sum : ¬ p ∣ geomSumNat a b m := by
    intro hdiv
    have hz : (geomSumNat a b m : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdiv
    rw [geomSumNat_zmod_eq_mul hba.le hdvd] at hz
    have hmul : p ∣ m * b ^ (m - 1) := by
      refine (ZMod.natCast_eq_zero_iff _ _).mp ?_
      push_cast; exact hz
    rcases hp.dvd_mul.mp hmul with hm_d | hb_d
    · exact hnm hm_d
    · exact hnb (hp.dvd_of_dvd_pow hb_d)
  rw [padicValNat_eq_zero_of_not_dvd_prime hp hndvd_sum, add_zero]

/-- **Theorem 1.1 (`lte_odd_prime`) — Lifting the Exponent Lemma for Odd Primes**:
for every odd prime `p`, `b < a`, `p ∣ a - b`, `¬ p ∣ b`, and `n > 0`,
`padicValNat p (a ^ n - b ^ n) = padicValNat p (a - b) + padicValNat p n`. -/
theorem lte_odd_prime {p a b n : ℕ} (hp : Nat.Prime p) (hp_odd : Odd p)
    (hba : b < a) (hn : 0 < n) (hdvd : p ∣ a - b) (hnb : ¬ p ∣ b) :
    padicValNat p (a ^ n - b ^ n) = padicValNat p (a - b) + padicValNat p n := by
  have hsplit := Nat.ordProj_mul_ordCompl_eq_self n p
  set r := n.factorization p
  set m := n / p ^ r
  have hm_pos : 0 < m :=
    Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hsplit; omega
  have hnm : ¬ p ∣ m := Nat.not_dvd_ordCompl hp hn.ne'
  have hr_eq : padicValNat p n = r := padicValNat_eq_factorization hp n
  rw [hr_eq]
  have hn_eq : n = m * p ^ r := by rw [mul_comm]; exact hsplit.symm
  rw [hn_eq]
  have hiter : ∀ k : ℕ, ∀ x y : ℕ, y < x → p ∣ x - y → ¬ p ∣ y →
      padicValNat p (x ^ (p ^ k) - y ^ (p ^ k)) = padicValNat p (x - y) + k := by
    intro k
    induction k with
    | zero => intro x y _ _ _; simp
    | succ k ih =>
      intro x y hyx hxy hny
      rw [pow_succ', pow_mul, pow_mul]
      have hpow_lt : y ^ p < x ^ p := Nat.pow_lt_pow_left hyx hp.ne_zero
      have hpow_dvd : p ∣ x ^ p - y ^ p := by
        rw [← mul_geomSumNat hyx.le p]
        exact dvd_mul_of_dvd_left hxy _
      have hpow_ny : ¬ p ∣ y ^ p := fun h => hny (hp.dvd_of_dvd_pow h)
      rw [ih (x ^ p) (y ^ p) hpow_lt hpow_dvd hpow_ny,
          padicValNat_pow_prime_sub_pow_prime hp hp_odd hyx hxy hny]
      omega
  rw [pow_mul, pow_mul]
  have ham_lt : b ^ m < a ^ m := Nat.pow_lt_pow_left hba hm_pos.ne'
  have ham_dvd : p ∣ a ^ m - b ^ m := by
    rw [← mul_geomSumNat hba.le m]
    exact dvd_mul_of_dvd_left hdvd _
  have ham_nb : ¬ p ∣ b ^ m := fun h => hnb (hp.dvd_of_dvd_pow h)
  rw [hiter r (a ^ m) (b ^ m) ham_lt ham_dvd ham_nb,
      padicValNat_pow_sub_pow_of_not_dvd hp hba hm_pos hdvd hnb hnm]

/-- Doubling step for `p = 2` LTE when `4 ∣ a - b` and `a, b` are odd:
`padicValNat 2 (a ^ 2 - b ^ 2) = padicValNat 2 (a - b) + 1`. -/
theorem padicValNat_two_sq_sub_sq_of_four_dvd {a b : ℕ} (hba : b < a)
    (ha : Odd a) (h4 : 4 ∣ a - b) :
    padicValNat 2 (a ^ 2 - b ^ 2) = padicValNat 2 (a - b) + 1 := by
  have hfact : a ^ 2 - b ^ 2 = (a - b) * (a + b) := by
    zify [hba.le, Nat.pow_le_pow_left hba.le 2]; ring
  rw [hfact, padicValNat_mul_prime Nat.prime_two (by omega) (by omega)]
  have hval_add : padicValNat 2 (a + b) = 1 := by
    rcases ha with ⟨k, rfl⟩
    rcases h4 with ⟨t, ht⟩
    have h2 : 2 ∣ (2 * k + 1) + b := by omega
    have h4n : ¬ 2 ^ 2 ∣ (2 * k + 1) + b := by omega
    exact padicValNat_eq_one_of_dvd_not_sq Nat.prime_two (by omega) h2 h4n
  rw [hval_add]

/-- Lifting the Exponent Lemma for `p = 2` when `4 ∣ a - b`:
`padicValNat 2 (a ^ n - b ^ n) = padicValNat 2 (a - b) + padicValNat 2 n`. -/
theorem lte_two_of_four_dvd {a b n : ℕ} (hba : b < a) (hn : 0 < n)
    (ha : Odd a) (hb : Odd b) (h4 : 4 ∣ a - b) :
    padicValNat 2 (a ^ n - b ^ n) = padicValNat 2 (a - b) + padicValNat 2 n := by
  have hsplit := Nat.ordProj_mul_ordCompl_eq_self n 2
  set r := n.factorization 2
  set m := n / 2 ^ r
  have hm_pos : 0 < m :=
    Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hsplit; omega
  have hnm : ¬ 2 ∣ m := Nat.not_dvd_ordCompl Nat.prime_two hn.ne'
  have hr_eq : padicValNat 2 n = r := padicValNat_eq_factorization Nat.prime_two n
  rw [hr_eq, show n = m * 2 ^ r by rw [mul_comm]; exact hsplit.symm, pow_mul, pow_mul]
  have hiter : ∀ k : ℕ, ∀ x y : ℕ, y < x → Odd x → 4 ∣ x - y →
      padicValNat 2 (x ^ (2 ^ k) - y ^ (2 ^ k)) = padicValNat 2 (x - y) + k := by
    intro k
    induction k with
    | zero => intro x y _ _ _; simp
    | succ k ih =>
      intro x y hyx hx hxy
      rw [pow_succ', pow_mul, pow_mul]
      have hlt2 : y ^ 2 < x ^ 2 := Nat.pow_lt_pow_left hyx (by decide)
      have hx2 : Odd (x ^ 2) := hx.pow
      have h4_2 : 4 ∣ x ^ 2 - y ^ 2 := by
        have hfact : x ^ 2 - y ^ 2 = (x - y) * (x + y) := by
          zify [hyx.le, Nat.pow_le_pow_left hyx.le 2]; ring
        rw [hfact]; exact dvd_mul_of_dvd_left hxy _
      rw [ih (x ^ 2) (y ^ 2) hlt2 hx2 h4_2,
          padicValNat_two_sq_sub_sq_of_four_dvd hyx hx hxy]
      omega
  have ham_lt : b ^ m < a ^ m := Nat.pow_lt_pow_left hba hm_pos.ne'
  have ham_odd : Odd (a ^ m) := ha.pow
  have ham_4 : 4 ∣ a ^ m - b ^ m := by
    rw [← mul_geomSumNat hba.le m]; exact dvd_mul_of_dvd_left h4 _
  have hnb : ¬ 2 ∣ b := fun h => by rcases hb with ⟨k, rfl⟩; omega
  have h2dvd : 2 ∣ a - b := dvd_trans (by decide : 2 ∣ 4) h4
  rw [hiter r (a ^ m) (b ^ m) ham_lt ham_odd ham_4,
      padicValNat_pow_sub_pow_of_not_dvd Nat.prime_two hba hm_pos h2dvd hnb hnm]

/-- **Theorem 1.2 (`lte_two_even`) — Lifting the Exponent Lemma for `p = 2` and Even `n`**:
for all odd `a > b` and positive even `n`,
`padicValNat 2 (a ^ n - b ^ n) = padicValNat 2 (a ^ 2 - b ^ 2) + padicValNat 2 n - 1`. -/
theorem lte_two_even {a b n : ℕ} (hba : b < a) (hn : 0 < n) (heven : Even n)
    (ha : Odd a) (hb : Odd b) :
    padicValNat 2 (a ^ n - b ^ n) = padicValNat 2 (a ^ 2 - b ^ 2) + padicValNat 2 n - 1 := by
  rcases heven with ⟨t, ht⟩
  have ht_pos : 0 < t := by omega
  have hn_eq : n = 2 * t := by omega
  rw [hn_eq, pow_mul, pow_mul]
  have h4 : 4 ∣ a ^ 2 - b ^ 2 := by
    rcases ha with ⟨ka, rfl⟩
    rcases hb with ⟨kb, rfl⟩
    have hdiff : (2 * ka + 1) ^ 2 - (2 * kb + 1) ^ 2 = 4 * (ka * (ka + 1) - kb * (kb + 1)) := by
      have hle : kb ≤ ka := by omega
      have hsq : (2 * kb + 1) ^ 2 ≤ (2 * ka + 1) ^ 2 := Nat.pow_le_pow_left hba.le 2
      have hkm : kb * (kb + 1) ≤ ka * (ka + 1) := Nat.mul_le_mul hle (by omega)
      zify [hsq, hkm]; ring
    rw [hdiff]; exact dvd_mul_right 4 _
  rw [lte_two_of_four_dvd (Nat.pow_lt_pow_left hba (by decide)) ht_pos ha.pow hb.pow h4,
      padicValNat_mul_prime Nat.prime_two (by decide) ht_pos.ne']
  have hv2 : padicValNat 2 2 = 1 := by
    rw [padicValNat_eq_factorization Nat.prime_two, Nat.Prime.factorization_self Nat.prime_two]
  omega

/-- LTE specialization to `2^n - 1`: for any odd prime `p ∣ 2^d - 1` and `d, m > 0`,
`padicValNat p (2^(d * m) - 1) = padicValNat p (2^d - 1) + padicValNat p m`. -/
theorem lte_two_pow_sub_one {p d m : ℕ} (hp : Nat.Prime p) (hp_odd : Odd p)
    (hd : 0 < d) (hm : 0 < m) (hdvd : p ∣ 2 ^ d - 1) :
    padicValNat p (2 ^ (d * m) - 1) = padicValNat p (2 ^ d - 1) + padicValNat p m := by
  have h1lt : 1 < 2 ^ d := Nat.one_lt_pow hd.ne' (by decide)
  have hnp1 : ¬ p ∣ 1 := fun h => by have := hp.two_le; have := Nat.le_of_dvd (by decide) h; omega
  simpa [pow_mul, one_pow] using lte_odd_prime hp hp_odd h1lt hm hdvd hnp1

/-- LTE specialization to `3^n - 2^n`: for any odd prime `p ∣ 3^d - 2^d` and `d, m > 0`,
`padicValNat p (3^(d * m) - 2^(d * m)) = padicValNat p (3^d - 2^d) + padicValNat p m`. -/
theorem lte_three_pow_sub_two_pow {p d m : ℕ} (hp : Nat.Prime p) (hp_odd : Odd p)
    (hd : 0 < d) (hm : 0 < m) (hdvd : p ∣ 3 ^ d - 2 ^ d) :
    padicValNat p (3 ^ (d * m) - 2 ^ (d * m)) =
      padicValNat p (3 ^ d - 2 ^ d) + padicValNat p m := by
  have hlt : 2 ^ d < 3 ^ d := Nat.pow_lt_pow_left (by decide) hd.ne'
  have hnb : ¬ p ∣ 2 ^ d := fun h => by
    have h2 := hp.dvd_of_dvd_pow h
    have hp2 := hp.two_le
    have hle := Nat.le_of_dvd (by decide) h2
    rcases hp_odd with ⟨k, rfl⟩; omega
  simpa [pow_mul] using lte_odd_prime hp hp_odd hlt hm hdvd hnb

/-- LTE specialization to `3^n - 1` at `p = 2`: for every positive even `n`,
`padicValNat 2 (3^n - 1) = padicValNat 2 n + 2`. -/
theorem lte_two_three_pow_sub_one {n : ℕ} (hn : 0 < n) (heven : Even n) :
    padicValNat 2 (3 ^ n - 1) = padicValNat 2 n + 2 := by
  have h := lte_two_even (a := 3) (b := 1) (by decide) hn heven (by decide) (by decide)
  have hv8 : padicValNat 2 (3 ^ 2 - 1) = 3 := by
    rw [show 3 ^ 2 - 1 = 2 ^ 3 by decide, padicValNat_eq_factorization Nat.prime_two,
        Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]
  simp only [one_pow, hv8] at h
  omega

end LiftingTheExponent

/-!
## §2. Bang's Theorem (1886) for `2^n - 1`, Zsigmondy's Theorem (1892) for `3^n - 2^n`,
## & Direct Collatz / Franco–Pomerance Corollaries
-/

section BangAndZsigmondy

/-- Homogeneous `n`-th cyclotomic integer `Φ_n(a, b) = b^{φ(n)} · Φ_n(a / b) ∈ ℤ`. -/
noncomputable def homCyclotomic (n : ℕ) (a b : ℤ) : ℤ :=
  ∑ i ∈ Finset.range (Nat.totient n + 1),
    (Polynomial.cyclotomic n ℤ).coeff i * a ^ i * b ^ (Nat.totient n - i)

theorem homCyclotomic_rat (n : ℕ) (a b : ℤ) (hb : b ≠ 0) :
    (homCyclotomic n a b : ℚ) =
      (b : ℚ) ^ Nat.totient n * (Polynomial.cyclotomic n ℚ).eval ((a : ℚ) / (b : ℚ)) := by
  have hhb : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb
  have hdeg : (Polynomial.cyclotomic n ℚ).natDegree = Nat.totient n :=
    Polynomial.natDegree_cyclotomic n ℚ
  have hmap : (Polynomial.cyclotomic n ℤ).map (Int.castRingHom ℚ) = Polynomial.cyclotomic n ℚ :=
    Polynomial.map_cyclotomic n (Int.castRingHom ℚ)
  rw [Polynomial.eval_eq_sum_range, hdeg, Finset.mul_sum]
  unfold homCyclotomic
  push_cast
  refine Finset.sum_congr rfl fun i hi => ?_
  have hilt : i ≤ Nat.totient n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hcoeff : (Polynomial.cyclotomic n ℚ).coeff i = ((Polynomial.cyclotomic n ℤ).coeff i : ℚ) := by
    rw [← hmap, Polynomial.coeff_map]; rfl
  rw [hcoeff, div_pow]
  have hsplit : (b : ℚ) ^ Nat.totient n = (b : ℚ) ^ (Nat.totient n - i) * (b : ℚ) ^ i := by
    rw [← pow_add, Nat.sub_add_cancel hilt]
  rw [hsplit]
  field_simp [hhb]

/-- **Exact Homogeneous Cyclotomic Factorization**: for every `n ≥ 1` and `b ≠ 0`,
`∏_{d ∣ n} homCyclotomic d a b = a ^ n - b ^ n`. -/
theorem prod_homCyclotomic_eq_pow_sub_pow {n : ℕ} (hn : 0 < n) (a b : ℤ) (hb : b ≠ 0) :
    ∏ d ∈ n.divisors, homCyclotomic d a b = a ^ n - b ^ n := by
  have hhb : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb
  suffices hQ : ((∏ d ∈ n.divisors, homCyclotomic d a b : ℤ) : ℚ) = ((a ^ n - b ^ n : ℤ) : ℚ) by
    exact_mod_cast hQ
  push_cast
  have h1 : ∏ d ∈ n.divisors, (homCyclotomic d a b : ℚ) =
      (∏ d ∈ n.divisors, (b : ℚ) ^ Nat.totient d) *
        ∏ d ∈ n.divisors, (Polynomial.cyclotomic d ℚ).eval ((a : ℚ) / (b : ℚ)) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun d _ => homCyclotomic_rat d a b hb
  rw [h1, Finset.prod_pow_eq_pow_sum, Nat.sum_totient n]
  have hpoly : ∏ d ∈ n.divisors, (Polynomial.cyclotomic d ℚ).eval ((a : ℚ) / (b : ℚ)) =
      ((a : ℚ) / (b : ℚ)) ^ n - 1 := by
    rw [← Polynomial.eval_prod, Polynomial.prod_cyclotomic_eq_X_pow_sub_one hn ℚ]
    simp
  rw [hpoly, div_pow]
  field_simp [hhb]

private lemma homCyclotomic_ne_zero_of_lt {n : ℕ} (hn : 0 < n) {a b : ℤ}
    (hb : 1 ≤ b) (hba : b < a) :
    homCyclotomic n a b ≠ 0 := by
  have hprod := prod_homCyclotomic_eq_pow_sub_pow hn a b (by omega)
  have hne : a ^ n - b ^ n ≠ 0 := by
    have hlt : b ^ n < a ^ n := by
      have ha_nat : b.toNat < a.toNat := by omega
      have hpow : b.toNat ^ n < a.toNat ^ n := Nat.pow_lt_pow_left ha_nat hn.ne'
      have hb_eq : (b.toNat : ℤ) = b := Int.toNat_of_nonneg (by omega)
      have ha_eq : (a.toNat : ℤ) = a := Int.toNat_of_nonneg (by omega)
      have : ((b.toNat ^ n : ℕ) : ℤ) < ((a.toNat ^ n : ℕ) : ℤ) := by exact_mod_cast hpow
      simpa [hb_eq, ha_eq] using this
    omega
  intro h0
  rw [← hprod] at hne
  exact hne (Finset.prod_eq_zero (Nat.mem_divisors.mpr ⟨dvd_refl n, hn.ne'⟩) h0)

private lemma moebius_sum_divisors_eq_ite {k : ℕ} (_hk : 0 < k) :
    ∑ d ∈ k.divisors, (ArithmeticFunction.moebius d : ℤ) = if k = 1 then 1 else 0 := by
  have h : (ArithmeticFunction.moebius * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) k =
      ∑ d ∈ k.divisors, (ArithmeticFunction.moebius d : ℤ) :=
    ArithmeticFunction.coe_mul_zeta_apply
  rw [ArithmeticFunction.moebius_mul_coe_zeta] at h
  have h1 : (1 : ArithmeticFunction ℤ) k = if k = 1 then 1 else 0 := by
    simp [ArithmeticFunction.one_apply]
  rw [h1] at h
  exact h.symm

private lemma moebius_inv_totient {n : ℕ} (hn : 0 < n) :
    ∑ d ∈ n.divisors, (ArithmeticFunction.moebius (n / d) : ℤ) * (d : ℤ) = (Nat.totient n : ℤ) := by
  have hstep : ∑ d ∈ n.divisors, (ArithmeticFunction.moebius (n / d) : ℤ) * (d : ℤ) =
      ∑ d ∈ n.divisors, (ArithmeticFunction.moebius (n / d) : ℤ) *
        (∑ e ∈ d.divisors, (Nat.totient e : ℤ)) := by
    refine Finset.sum_congr rfl fun d _ => ?_
    congr 1
    exact_mod_cast (Nat.sum_totient d).symm
  rw [hstep]
  simp_rw [Finset.mul_sum]
  have hswap :
      ∑ d ∈ n.divisors, ∑ e ∈ d.divisors, (ArithmeticFunction.moebius (n / d) : ℤ) * (Nat.totient e : ℤ) =
      ∑ e ∈ n.divisors, (∑ d ∈ n.divisors.filter (fun d => e ∣ d),
        (ArithmeticFunction.moebius (n / d) : ℤ)) * (Nat.totient e : ℤ) := by
    have h1 : ∀ d ∈ n.divisors,
        ∑ e ∈ d.divisors, (ArithmeticFunction.moebius (n / d) : ℤ) * (Nat.totient e : ℤ) =
        ∑ e ∈ n.divisors, if e ∣ d then (ArithmeticFunction.moebius (n / d) : ℤ) * (Nat.totient e : ℤ) else 0 := by
      intro d hd
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext e
      simp only [Nat.mem_divisors, Finset.mem_filter]
      have hd_dvd : d ∣ n := (Nat.mem_divisors.mp hd).1
      have hd_ne : d ≠ 0 := fun h0 => by rw [h0, zero_dvd_iff] at hd_dvd; omega
      exact ⟨fun ⟨hed, _⟩ => ⟨⟨dvd_trans hed hd_dvd, hn.ne'⟩, hed⟩, fun ⟨_, hed⟩ => ⟨hed, hd_ne⟩⟩
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← Finset.sum_filter, Finset.sum_mul]
  rw [hswap]
  have hinner : ∀ e ∈ n.divisors,
      (∑ d ∈ n.divisors.filter (fun d => e ∣ d), (ArithmeticFunction.moebius (n / d) : ℤ)) =
        if e = n then 1 else 0 := by
    intro e he
    rcases Nat.mem_divisors.mp he with ⟨hen, _⟩
    have he_pos : 0 < e := Nat.pos_of_dvd_of_pos hen hn
    have hq_pos : 0 < n / e := Nat.div_pos (Nat.le_of_dvd hn hen) he_pos
    have hbij : ∑ d ∈ n.divisors.filter (fun d => e ∣ d), (ArithmeticFunction.moebius (n / d) : ℤ) =
        ∑ t ∈ (n / e).divisors, (ArithmeticFunction.moebius t : ℤ) := by
      refine Finset.sum_bij (fun d _ => n / d) ?_ ?_ ?_ fun _ _ => rfl
      · intro d hd
        simp only [Finset.mem_filter, Nat.mem_divisors] at hd
        refine Nat.mem_divisors.mpr ⟨?_, hq_pos.ne'⟩
        rcases hd.2 with ⟨c, rfl⟩
        rcases hd.1.1 with ⟨t, ht⟩
        have hne : n / (e * c) = t := by
          have hcp : 0 < c := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero, zero_mul] at ht; omega
          rw [ht, Nat.mul_div_cancel_left _ (Nat.mul_pos he_pos hcp)]
        have hq : n / e = c * t := by
          rw [ht, mul_assoc, Nat.mul_div_cancel_left _ he_pos]
        rw [hne, hq]; exact dvd_mul_left t c
      · intro d₁ hd₁ d₂ hd₂ heq
        simp only [Finset.mem_filter, Nat.mem_divisors] at hd₁ hd₂
        have hd₁_pos : 0 < d₁ := Nat.pos_of_dvd_of_pos hd₁.1.1 hn
        have hd₂_pos : 0 < d₂ := Nat.pos_of_dvd_of_pos hd₂.1.1 hn
        have hq1_pos : 0 < n / d₁ := Nat.div_pos (Nat.le_of_dvd hn hd₁.1.1) hd₁_pos
        have h1 := Nat.mul_div_cancel' hd₁.1.1
        have h2 := Nat.mul_div_cancel' hd₂.1.1
        rw [heq] at h1
        exact Nat.eq_of_mul_eq_mul_right (by rw [← heq]; exact hq1_pos) (h1.trans h2.symm)
      · intro t ht
        rcases Nat.mem_divisors.mp ht with ⟨htq, _⟩
        have ht_pos : 0 < t := Nat.pos_of_dvd_of_pos htq hq_pos
        have ht_dvd_n : t ∣ n := dvd_trans htq (Nat.div_dvd_of_dvd hen)
        refine ⟨n / t, ?_, ?_⟩
        · simp only [Finset.mem_filter, Nat.mem_divisors]
          refine ⟨⟨Nat.div_dvd_of_dvd ht_dvd_n, hn.ne'⟩, ?_⟩
          rcases htq with ⟨c, hc⟩
          have hn_eq : n = e * (t * c) := by rw [← hc, Nat.mul_div_cancel' hen]
          have hnt : n / t = e * c := by
            rw [show n = t * (e * c) by rw [hn_eq]; ring, Nat.mul_div_cancel_left _ ht_pos]
          rw [hnt]; exact dvd_mul_right e c
        · exact Nat.div_div_self ht_dvd_n hn.ne'
    rw [hbij, moebius_sum_divisors_eq_ite hq_pos]
    by_cases h : e = n
    · subst h; simp [Nat.div_self hn]
    · have hne1 : n / e ≠ 1 := by
        intro h1
        have := Nat.mul_div_cancel' hen
        rw [h1, mul_one] at this; exact h this
      simp [h, hne1]
  have hfin : ∑ e ∈ n.divisors,
      (∑ d ∈ n.divisors.filter (fun d => e ∣ d), (ArithmeticFunction.moebius (n / d) : ℤ)) *
        (Nat.totient e : ℤ) =
      ∑ e ∈ n.divisors, if e = n then (Nat.totient e : ℤ) else 0 := by
    refine Finset.sum_congr rfl fun e he => ?_
    rw [hinner e he]; split_ifs <;> simp
  rw [hfin, Finset.sum_ite_eq']
  simp [Nat.mem_divisors.mpr ⟨dvd_refl n, hn.ne'⟩]

private lemma moebius_values (k : ℕ) :
    ArithmeticFunction.moebius k = 1 ∨ ArithmeticFunction.moebius k = -1 ∨ ArithmeticFunction.moebius k = 0 := by
  by_cases hsf : Squarefree k
  · rw [ArithmeticFunction.moebius_apply_of_squarefree hsf]
    rcases Nat.even_or_odd (ArithmeticFunction.cardFactors k) with he | ho
    · left; exact Even.neg_one_pow he
    · right; left; exact Odd.neg_one_pow ho
  · right; right; exact ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf

/-- **Exact Möbius Product Formula for `homCyclotomic n a b`**:
for every `n ≥ 1` and `1 ≤ b < a`,
`homCyclotomic n a b = ∏_{d ∣ n} (a^d - b^d)^{μ(n / d)}` in `ℚ`. -/
theorem homCyclotomic_eq_moebius_zpow {n : ℕ} (hn : 0 < n) {a b : ℤ}
    (hb : 1 ≤ b) (hba : b < a) :
    (homCyclotomic n a b : ℚ) =
      ∏ d ∈ n.divisors, ((a ^ d - b ^ d : ℤ) : ℚ) ^ (ArithmeticFunction.moebius (n / d) : ℤ) := by
  have hsub : ∀ d ∈ n.divisors,
      ((a ^ d - b ^ d : ℤ) : ℚ) ^ (ArithmeticFunction.moebius (n / d) : ℤ) =
      ∏ e ∈ d.divisors, (homCyclotomic e a b : ℚ) ^ (ArithmeticFunction.moebius (n / d) : ℤ) := by
    intro d hd
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 hn
    rw [← prod_homCyclotomic_eq_pow_sub_pow hd_pos a b (by omega)]
    push_cast
    rw [Finset.prod_zpow]
  rw [Finset.prod_congr rfl hsub]
  have h1 : ∀ d ∈ n.divisors,
      ∏ e ∈ d.divisors, (homCyclotomic e a b : ℚ) ^ (ArithmeticFunction.moebius (n / d) : ℤ) =
      ∏ e ∈ n.divisors, if e ∣ d then (homCyclotomic e a b : ℚ) ^ (ArithmeticFunction.moebius (n / d) : ℤ) else 1 := by
    intro d hd
    rw [← Finset.prod_filter]
    refine Finset.prod_congr ?_ fun _ _ => rfl
    ext e
    simp only [Nat.mem_divisors, Finset.mem_filter]
    have hd_dvd : d ∣ n := (Nat.mem_divisors.mp hd).1
    have hd_ne : d ≠ 0 := fun h0 => by rw [h0, zero_dvd_iff] at hd_dvd; omega
    exact ⟨fun ⟨hed, _⟩ => ⟨⟨dvd_trans hed hd_dvd, hn.ne'⟩, hed⟩, fun ⟨_, hed⟩ => ⟨hed, hd_ne⟩⟩
  rw [Finset.prod_congr rfl h1, Finset.prod_comm]
  have hinner : ∀ e ∈ n.divisors,
      (∏ d ∈ n.divisors, if e ∣ d then (homCyclotomic e a b : ℚ) ^ (ArithmeticFunction.moebius (n / d) : ℤ) else 1) =
        if e = n then (homCyclotomic e a b : ℚ) else 1 := by
    intro e he
    rcases Nat.mem_divisors.mp he with ⟨hen, _⟩
    have he_pos : 0 < e := Nat.pos_of_dvd_of_pos hen hn
    have hq_pos : 0 < n / e := Nat.div_pos (Nat.le_of_dvd hn hen) he_pos
    have hne : (homCyclotomic e a b : ℚ) ≠ 0 :=
      Int.cast_ne_zero.mpr (homCyclotomic_ne_zero_of_lt he_pos hb hba)
    rw [← Finset.prod_filter]
    have hprod_zpow : ∀ s : Finset ℕ, ∀ f : ℕ → ℤ,
        ∏ d ∈ s, (homCyclotomic e a b : ℚ) ^ f d = (homCyclotomic e a b : ℚ) ^ (∑ d ∈ s, f d) := by
      intro s f
      induction s using Finset.cons_induction with
      | empty => simp
      | cons x s hx ih =>
        rw [Finset.prod_cons, Finset.sum_cons, ih, zpow_add₀ hne]
    rw [hprod_zpow]
    have hbij : ∑ d ∈ n.divisors.filter (fun d => e ∣ d), (ArithmeticFunction.moebius (n / d) : ℤ) =
        ∑ t ∈ (n / e).divisors, (ArithmeticFunction.moebius t : ℤ) := by
      refine Finset.sum_bij (fun d _ => n / d) ?_ ?_ ?_ fun _ _ => rfl
      · intro d hd
        simp only [Finset.mem_filter, Nat.mem_divisors] at hd
        refine Nat.mem_divisors.mpr ⟨?_, hq_pos.ne'⟩
        rcases hd.2 with ⟨c, rfl⟩
        rcases hd.1.1 with ⟨t, ht⟩
        have hcp : 0 < c := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero, zero_mul] at ht; omega
        have hne_d : n / (e * c) = t := by
          rw [ht, Nat.mul_div_cancel_left _ (Nat.mul_pos he_pos hcp)]
        have hq : n / e = c * t := by rw [ht, mul_assoc, Nat.mul_div_cancel_left _ he_pos]
        rw [hne_d, hq]; exact dvd_mul_left t c
      · intro d₁ hd₁ d₂ hd₂ heq
        simp only [Finset.mem_filter, Nat.mem_divisors] at hd₁ hd₂
        have hd₁_pos : 0 < d₁ := Nat.pos_of_dvd_of_pos hd₁.1.1 hn
        have hq1_pos : 0 < n / d₁ := Nat.div_pos (Nat.le_of_dvd hn hd₁.1.1) hd₁_pos
        have h1 := Nat.mul_div_cancel' hd₁.1.1
        have h2 := Nat.mul_div_cancel' hd₂.1.1
        rw [heq] at h1
        exact Nat.eq_of_mul_eq_mul_right (by rw [← heq]; exact hq1_pos) (h1.trans h2.symm)
      · intro t ht
        rcases Nat.mem_divisors.mp ht with ⟨htq, _⟩
        have ht_pos : 0 < t := Nat.pos_of_dvd_of_pos htq hq_pos
        have ht_dvd_n : t ∣ n := dvd_trans htq (Nat.div_dvd_of_dvd hen)
        refine ⟨n / t, ?_, Nat.div_div_self ht_dvd_n hn.ne'⟩
        simp only [Finset.mem_filter, Nat.mem_divisors]
        refine ⟨⟨Nat.div_dvd_of_dvd ht_dvd_n, hn.ne'⟩, ?_⟩
        rcases htq with ⟨c, hc⟩
        have hn_eq : n = e * (t * c) := by rw [← hc, Nat.mul_div_cancel' hen]
        have hnt : n / t = e * c := by
          rw [show n = t * (e * c) by rw [hn_eq]; ring, Nat.mul_div_cancel_left _ ht_pos]
        rw [hnt]; exact dvd_mul_right e c
    rw [hbij, moebius_sum_divisors_eq_ite hq_pos]
    by_cases h : e = n
    · subst h; simp [Nat.div_self hn]
    · have hne1 : n / e ≠ 1 := by
        intro h1; have := Nat.mul_div_cancel' hen; rw [h1, mul_one] at this; exact h this
      simp [h, hne1]
  rw [Finset.prod_congr rfl hinner, Finset.prod_ite_eq']
  simp [Nat.mem_divisors.mpr ⟨dvd_refl n, hn.ne'⟩]

/-- Positivity of `homCyclotomic n a b` for all `n ≥ 1` and `1 ≤ b < a` (100% elementary, zero complex analysis!). -/
theorem homCyclotomic_pos {n : ℕ} (hn : 0 < n) {a b : ℤ} (hb : 1 ≤ b) (hba : b < a) :
    0 < homCyclotomic n a b := by
  suffices hQ : (0 : ℚ) < (homCyclotomic n a b : ℚ) by exact_mod_cast hQ
  rw [homCyclotomic_eq_moebius_zpow hn hb hba]
  refine Finset.prod_pos fun d hd => ?_
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 hn
  have hdiff_pos : (0 : ℚ) < ((a ^ d - b ^ d : ℤ) : ℚ) := by
    have hlt : (b : ℚ) < (a : ℚ) := by exact_mod_cast hba
    have hb0 : (0 : ℚ) ≤ (b : ℚ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ b)
    have hpow : (b : ℚ) ^ d < (a : ℚ) ^ d := by gcongr
    push_cast; linarith
  exact zpow_pos hdiff_pos _

/-- **Elementary Universal Weierstrass Lower Bound on `homCyclotomic n a b`**:
for every `n ≥ 1` and `1 ≤ b < a`,
`a ^ φ(n) * ∏_{k = 1}^n (1 - (b/a)^k) ≤ homCyclotomic n a b`. -/
theorem homCyclotomic_ge_weierstrass {n : ℕ} (hn : 0 < n) {a b : ℤ} (hb : 1 ≤ b) (hba : b < a) :
    (a : ℚ) ^ Nat.totient n * ∏ k ∈ Finset.Icc 1 n, (1 - ((b : ℚ) / (a : ℚ)) ^ k) ≤
      (homCyclotomic n a b : ℚ) := by
  have ha_pos : (0 : ℚ) < (a : ℚ) := by exact_mod_cast (by omega : (0 : ℤ) < a)
  have hb_pos : (0 : ℚ) < (b : ℚ) := by exact_mod_cast (by omega : (0 : ℤ) < b)
  have hbaQ : (b : ℚ) < (a : ℚ) := by exact_mod_cast hba
  set r : ℚ := (b : ℚ) / (a : ℚ)
  have hr_pos : 0 < r := div_pos hb_pos ha_pos
  have hr_lt1 : r < 1 := (div_lt_one ha_pos).mpr hbaQ
  rw [homCyclotomic_eq_moebius_zpow hn hb hba]
  have hsplit_term : ∀ d ∈ n.divisors,
      ((a ^ d - b ^ d : ℤ) : ℚ) ^ (ArithmeticFunction.moebius (n / d) : ℤ) =
        ((a : ℚ) ^ ((ArithmeticFunction.moebius (n / d) : ℤ) * (d : ℤ))) *
          (1 - r ^ d) ^ (ArithmeticFunction.moebius (n / d) : ℤ) := by
    intro d _
    have hfact : ((a ^ d - b ^ d : ℤ) : ℚ) = (a : ℚ) ^ d * (1 - r ^ d) := by
      dsimp only [r]; rw [div_pow]; push_cast; field_simp [ha_pos.ne']
    rw [hfact, mul_zpow, ← zpow_natCast (a : ℚ) d, ← zpow_mul, mul_comm (d : ℤ)]
  rw [Finset.prod_congr rfl hsplit_term, Finset.prod_mul_distrib]
  have ha_prod : ∏ d ∈ n.divisors, (a : ℚ) ^ ((ArithmeticFunction.moebius (n / d) : ℤ) * (d : ℤ)) =
      (a : ℚ) ^ Nat.totient n := by
    have hprod_zpow : ∀ s : Finset ℕ, ∀ f : ℕ → ℤ,
        ∏ d ∈ s, (a : ℚ) ^ f d = (a : ℚ) ^ (∑ d ∈ s, f d) := by
      intro s f
      induction s using Finset.cons_induction with
      | empty => simp
      | cons x s hx ih => rw [Finset.prod_cons, Finset.sum_cons, ih, zpow_add₀ ha_pos.ne']
    rw [hprod_zpow, moebius_inv_totient hn, zpow_natCast]
  rw [ha_prod]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg ha_pos.le _)
  have hfactor_ge : ∀ d ∈ n.divisors,
      (if ArithmeticFunction.moebius (n / d) = 1 then 1 - r ^ d else 1) ≤
        (1 - r ^ d) ^ (ArithmeticFunction.moebius (n / d) : ℤ) := by
    intro d hd
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 hn
    have hrd_lt1 : r ^ d < 1 := pow_lt_one₀ hr_pos.le hr_lt1 hd_pos.ne'
    have h1r_pos : 0 < 1 - r ^ d := by linarith
    have h1r_le1 : 1 - r ^ d ≤ 1 := by have : 0 < r ^ d := pow_pos hr_pos d; linarith
    rcases moebius_values (n / d) with h1 | hm1 | h0
    · simp [h1]
    · simp only [hm1, show (-1 : ℤ) ≠ 1 by decide, ↓reduceIte, zpow_neg_one]
      exact (one_le_inv₀ h1r_pos).mpr h1r_le1
    · simp [h0]
  have hprod_le_rat : ∀ (s : Finset ℕ) (f g : ℕ → ℚ),
      (∀ x ∈ s, 0 ≤ f x) → (∀ x ∈ s, f x ≤ g x) → ∏ x ∈ s, f x ≤ ∏ x ∈ s, g x := by
    intro s f g hf0 hfg
    induction s using Finset.cons_induction with
    | empty => simp
    | cons x s hx ih =>
      rw [Finset.prod_cons, Finset.prod_cons]
      have hfx : 0 ≤ f x := hf0 x (Finset.mem_cons_self x s)
      have hgx : 0 ≤ g x := le_trans hfx (hfg x (Finset.mem_cons_self x s))
      have hps : 0 ≤ ∏ y ∈ s, f y := Finset.prod_nonneg fun y hy => hf0 y (Finset.mem_cons_of_mem hy)
      have hih := ih (fun y hy => hf0 y (Finset.mem_cons_of_mem hy))
        (fun y hy => hfg y (Finset.mem_cons_of_mem hy))
      exact mul_le_mul (hfg x (Finset.mem_cons_self x s)) hih hps hgx
  have hstep1 :
      ∏ d ∈ n.divisors.filter (fun d => ArithmeticFunction.moebius (n / d) = 1), (1 - r ^ d) ≤
        ∏ d ∈ n.divisors, (1 - r ^ d) ^ (ArithmeticFunction.moebius (n / d) : ℤ) := by
    rw [Finset.prod_filter]
    refine hprod_le_rat _ _ _ (fun d hd => ?_) hfactor_ge
    split_ifs
    · have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 hn
      have : r ^ d < 1 := pow_lt_one₀ hr_pos.le hr_lt1 hd_pos.ne'
      linarith
    · exact zero_le_one
  have hsub_icc : n.divisors.filter (fun d => ArithmeticFunction.moebius (n / d) = 1) ⊆ Finset.Icc 1 n := by
    intro d hd
    have hd_mem := (Finset.mem_filter.mp hd).1
    have hd_dvd := (Nat.mem_divisors.mp hd_mem).1
    exact Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hd_dvd hn, Nat.le_of_dvd hn hd_dvd⟩
  have hstep2 :
      ∏ k ∈ Finset.Icc 1 n, (1 - r ^ k) ≤
        ∏ d ∈ n.divisors.filter (fun d => ArithmeticFunction.moebius (n / d) = 1), (1 - r ^ d) := by
    have hsplit_s := Finset.prod_sdiff hsub_icc (f := fun k => 1 - r ^ k)
    rw [← hsplit_s]
    have hsdiff_le1 : ∏ k ∈ Finset.Icc 1 n \ n.divisors.filter (fun d => ArithmeticFunction.moebius (n / d) = 1),
        (1 - r ^ k) ≤ 1 := by
      simpa using hprod_le_rat
        (Finset.Icc 1 n \ n.divisors.filter (fun d => ArithmeticFunction.moebius (n / d) = 1))
        (fun k => 1 - r ^ k) (fun _ => 1)
        (fun k hk => by
          have hk1 : 1 ≤ k := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hk).1).1
          have : r ^ k < 1 := pow_lt_one₀ hr_pos.le hr_lt1 (by omega)
          linarith)
        (fun k _ => by have : 0 ≤ r ^ k := pow_nonneg hr_pos.le k; linarith)
    have hfilt_nonneg : 0 ≤ ∏ d ∈ n.divisors.filter (fun d => ArithmeticFunction.moebius (n / d) = 1),
        (1 - r ^ d) := by
      refine Finset.prod_nonneg fun d hd => ?_
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp (hsub_icc hd)).1
      have : r ^ d < 1 := pow_lt_one₀ hr_pos.le hr_lt1 (by omega)
      linarith
    calc (∏ x ∈ Finset.Icc 1 n \ n.divisors.filter (fun d => ArithmeticFunction.moebius (n / d) = 1), (1 - r ^ x)) *
          (∏ d ∈ n.divisors.filter (fun d => ArithmeticFunction.moebius (n / d) = 1), (1 - r ^ d))
        ≤ 1 * (∏ d ∈ n.divisors.filter (fun d => ArithmeticFunction.moebius (n / d) = 1), (1 - r ^ d)) :=
          mul_le_mul_of_nonneg_right hsdiff_le1 hfilt_nonneg
      _ = _ := one_mul _
  exact le_trans hstep2 hstep1

private lemma weierstrass_prod_ge_one_sub_sum {s : Finset ℕ} {f : ℕ → ℚ}
    (hf0 : ∀ k ∈ s, 0 ≤ f k) (hf1 : ∀ k ∈ s, f k ≤ 1) :
    1 - ∑ k ∈ s, f k ≤ ∏ k ∈ s, (1 - f k) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.prod_cons]
    have ha0 : 0 ≤ f a := hf0 a (Finset.mem_cons_self a s)
    have ha1 : f a ≤ 1 := hf1 a (Finset.mem_cons_self a s)
    have hih := ih (fun k hk => hf0 k (Finset.mem_cons_of_mem hk))
                   (fun k hk => hf1 k (Finset.mem_cons_of_mem hk))
    have hsum0 : 0 ≤ ∑ k ∈ s, f k := Finset.sum_nonneg fun k hk => hf0 k (Finset.mem_cons_of_mem hk)
    have hmul : (1 - f a) * (1 - ∑ k ∈ s, f k) ≤ (1 - f a) * ∏ k ∈ s, (1 - f k) :=
      mul_le_mul_of_nonneg_left hih (by linarith)
    nlinarith

private lemma weierstrass_half_gt_quarter (n : ℕ) :
    (1 / 4 : ℚ) < ∏ k ∈ Finset.Icc 1 n, (1 - (1 / 2 : ℚ) ^ k) := by
  cases n with
  | zero => norm_num
  | succ m =>
    have hsplit : Finset.Icc 1 (m + 1) = insert 1 (Finset.Icc 2 (m + 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have h1not : 1 ∉ Finset.Icc 2 (m + 1) := by simp
    rw [hsplit, Finset.prod_insert h1not]
    have htail : (1 / 2 : ℚ) < ∏ k ∈ Finset.Icc 2 (m + 1), (1 - (1 / 2 : ℚ) ^ k) := by
      have hw := weierstrass_prod_ge_one_sub_sum (s := Finset.Icc 2 (m + 1))
        (f := fun k => (1 / 2 : ℚ) ^ k)
        (fun k _ => by positivity)
        (fun k _ => pow_le_one₀ (by norm_num) (by norm_num))
      have hgeom : ∑ k ∈ Finset.Icc 2 (m + 1), (1 / 2 : ℚ) ^ k = (1 / 2 : ℚ) - (1 / 2 : ℚ) ^ (m + 1) := by
        clear hw hsplit h1not
        induction m with
        | zero => simp
        | succ m ih =>
          rw [show Finset.Icc 2 (m + 1 + 1) = insert (m + 2) (Finset.Icc 2 (m + 1)) by
                ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
              Finset.sum_insert (by simp), ih, pow_succ]
          ring
      have hpow_pos : (0 : ℚ) < (1 / 2 : ℚ) ^ (m + 1) := by positivity
      linarith
    norm_num at *
    linarith

private lemma weierstrass_two_thirds_gt_inv20 (n : ℕ) :
    (1 / 20 : ℚ) < ∏ k ∈ Finset.Icc 1 n, (1 - (2 / 3 : ℚ) ^ k) := by
  by_cases hn3 : n ≤ 3
  · interval_cases n <;> norm_num [Finset.prod_Icc_succ_top]
  · have hn4 : 4 ≤ n := by omega
    have hsplit : Finset.Icc 1 n = Finset.Icc 1 3 ∪ Finset.Icc 4 n := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 3) (Finset.Icc 4 n) := by
      rw [Finset.disjoint_left]; intro k hk1 hk2; simp only [Finset.mem_Icc] at hk1 hk2; omega
    rw [hsplit, Finset.prod_union hdisj]
    have hhead : ∏ k ∈ Finset.Icc 1 3, (1 - (2 / 3 : ℚ) ^ k) = 95 / 729 := by
      norm_num [Finset.prod_Icc_succ_top]
    have htail : (11 / 27 : ℚ) < ∏ k ∈ Finset.Icc 4 n, (1 - (2 / 3 : ℚ) ^ k) := by
      have hw := weierstrass_prod_ge_one_sub_sum (s := Finset.Icc 4 n)
        (f := fun k => (2 / 3 : ℚ) ^ k)
        (fun k _ => by positivity)
        (fun k _ => pow_le_one₀ (by norm_num) (by norm_num))
      have hgeom : ∑ k ∈ Finset.Icc 4 n, (2 / 3 : ℚ) ^ k = (16 / 27 : ℚ) - 2 * (2 / 3 : ℚ) ^ n := by
        clear hw hsplit hdisj hhead
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
        clear hn3 hn4
        induction m with
        | zero => norm_num
        | succ m ih =>
          rw [show Finset.Icc 4 (m + 1 + 4) = insert (m + 5) (Finset.Icc 4 (m + 4)) by
                ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
              Finset.sum_insert (by simp), ih]
          rw [show m + 1 + 4 = (m + 4) + 1 by omega, show m + 5 = (m + 4) + 1 by omega, pow_succ]
          ring
      have hpow_pos : (0 : ℚ) < 2 * (2 / 3 : ℚ) ^ n := by positivity
      linarith
    rw [hhead]
    nlinarith

/-- Elementary lower bound for `2^n - 1`: `2 ^ φ(n) < 4 * homCyclotomic n 2 1` for EVERY `n ≥ 1`. -/
theorem homCyclotomic_two_one_lower {n : ℕ} (hn : 0 < n) :
    (2 : ℤ) ^ Nat.totient n < 4 * homCyclotomic n 2 1 := by
  have h1 := homCyclotomic_ge_weierstrass hn (a := 2) (b := 1) (by decide) (by decide)
  have h2 := weierstrass_half_gt_quarter n
  have hpow_pos : (0 : ℚ) < (2 : ℚ) ^ Nat.totient n := by positivity
  have hQ : (2 : ℚ) ^ Nat.totient n < 4 * (homCyclotomic n 2 1 : ℚ) := by
    have hmul : (2 : ℚ) ^ Nat.totient n * (1 / 4 : ℚ) <
        (2 : ℚ) ^ Nat.totient n * ∏ k ∈ Finset.Icc 1 n, (1 - ((1 : ℚ) / 2) ^ k) :=
      mul_lt_mul_of_pos_left h2 hpow_pos
    have hle : (2 : ℚ) ^ Nat.totient n * (1 / 4 : ℚ) < (homCyclotomic n 2 1 : ℚ) := by
      simpa using lt_of_lt_of_le hmul h1
    linarith
  exact_mod_cast hQ

/-- Elementary lower bound for `3^n - 2^n`: `3 ^ φ(n) < 20 * homCyclotomic n 3 2` for EVERY `n ≥ 1`. -/
theorem homCyclotomic_three_two_lower {n : ℕ} (hn : 0 < n) :
    (3 : ℤ) ^ Nat.totient n < 20 * homCyclotomic n 3 2 := by
  have h1 := homCyclotomic_ge_weierstrass hn (a := 3) (b := 2) (by decide) (by decide)
  have h2 := weierstrass_two_thirds_gt_inv20 n
  have hpow_pos : (0 : ℚ) < (3 : ℚ) ^ Nat.totient n := by positivity
  have hQ : (3 : ℚ) ^ Nat.totient n < 20 * (homCyclotomic n 3 2 : ℚ) := by
    have hmul : (3 : ℚ) ^ Nat.totient n * (1 / 20 : ℚ) <
        (3 : ℚ) ^ Nat.totient n * ∏ k ∈ Finset.Icc 1 n, (1 - ((2 : ℚ) / 3) ^ k) :=
      mul_lt_mul_of_pos_left h2 hpow_pos
    have hle : (3 : ℚ) ^ Nat.totient n * (1 / 20 : ℚ) < (homCyclotomic n 3 2 : ℚ) := by
      simpa using lt_of_lt_of_le hmul h1
    linarith
  exact_mod_cast hQ

/-- Elementary universal totient bound `n ≤ 2 * (Nat.totient n)^2` for EVERY `n ≥ 1`. -/
theorem le_two_mul_totient_sq {n : ℕ} (hn : 0 < n) :
    n ≤ 2 * Nat.totient n ^ 2 := by
  have hodd : ∀ m : ℕ, 0 < m → Odd m → m ≤ Nat.totient m ^ 2 := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm_pos hm_odd
      by_cases hm1 : m = 1
      · subst hm1; decide
      · set p := m.minFac
        have hp : Nat.Prime p := Nat.minFac_prime hm1
        have hp_dvd : p ∣ m := Nat.minFac_dvd m
        have hp3 : 3 ≤ p := by
          have hp2 := hp.two_le
          have hne2 : p ≠ 2 := by
            intro h2; rw [h2] at hp_dvd; rcases hm_odd with ⟨k, rfl⟩; omega
          omega
        set e := m.factorization p
        have he_pos : 0 < e := Nat.Prime.factorization_pos_of_dvd hp hm_pos.ne' hp_dvd
        set r := m / p ^ e
        have hsplit : p ^ e * r = m := Nat.ordProj_mul_ordCompl_eq_self m p
        have hcop : Nat.Coprime (p ^ e) r :=
          Nat.Coprime.pow_left e (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hp hm_pos.ne'))
        have hr_pos : 0 < r :=
          Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hsplit; omega
        have hr_lt : r < m := by
          have hpe_gt1 : 1 < p ^ e := Nat.one_lt_pow he_pos.ne' hp.one_lt
          nlinarith
        have hr_odd : Odd r := by
          rcases Nat.even_or_odd r with ⟨t, ht⟩ | hod
          · exfalso; rcases hm_odd with ⟨k, hk⟩
            have h2m : 2 ∣ m := by
              rw [← hsplit]; exact dvd_mul_of_dvd_right ⟨t, by omega⟩ _
            omega
          · exact hod
        have hih := ih r hr_lt hr_pos hr_odd
        have hpe_le : p ^ e ≤ Nat.totient (p ^ e) ^ 2 := by
          rw [Nat.totient_prime_pow hp he_pos]
          have hsq : p ≤ (p - 1) ^ 2 := by zify [show 1 ≤ p by omega]; nlinarith
          have hexp : e ≤ 2 * (e - 1) + 1 := by omega
          calc p ^ e ≤ p ^ (2 * (e - 1) + 1) := Nat.pow_le_pow_right hp.pos hexp
            _ = (p ^ (e - 1)) ^ 2 * p := by rw [pow_succ, mul_comm 2 (e - 1), pow_mul]
            _ ≤ (p ^ (e - 1)) ^ 2 * (p - 1) ^ 2 := Nat.mul_le_mul_left _ hsq
            _ = (p ^ (e - 1) * (p - 1)) ^ 2 := (mul_pow _ _ 2).symm
        rw [← hsplit, Nat.totient_mul hcop, mul_pow]
        exact Nat.mul_le_mul hpe_le hih
  set e := n.factorization 2
  set m := n / 2 ^ e
  have hsplit : 2 ^ e * m = n := Nat.ordProj_mul_ordCompl_eq_self n 2
  have hcop : Nat.Coprime (2 ^ e) m :=
    Nat.Coprime.pow_left e (Nat.prime_two.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl Nat.prime_two hn.ne'))
  have hm_pos : 0 < m :=
    Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hsplit; omega
  have hm_odd : Odd m := by
    have hndvd : ¬ 2 ∣ m := Nat.not_dvd_ordCompl Nat.prime_two hn.ne'
    rcases Nat.even_or_odd m with ⟨t, ht⟩ | hod
    · exact absurd ⟨t, by omega⟩ hndvd
    · exact hod
  have hm_le := hodd m hm_pos hm_odd
  cases he : e with
  | zero =>
    rw [he, pow_zero, one_mul] at hsplit
    rw [← hsplit]; omega
  | succ e' =>
    have h2e : 2 ^ (e' + 1) ≤ 2 * Nat.totient (2 ^ (e' + 1)) ^ 2 := by
      rw [Nat.totient_prime_pow Nat.prime_two (Nat.succ_pos e')]
      simp only [show 2 - 1 = 1 by decide, mul_one]
      have hle : e' + 1 ≤ 2 * e' + 1 := by omega
      calc 2 ^ (e' + 1) ≤ 2 ^ (2 * e' + 1) := Nat.pow_le_pow_right (by decide) hle
        _ = 2 * (2 ^ e') ^ 2 := by rw [pow_succ, mul_comm 2 e', pow_mul]; ring
    rw [he] at hsplit hcop
    rw [← hsplit, Nat.totient_mul hcop, mul_pow]
    calc 2 ^ (e' + 1) * m ≤ (2 * Nat.totient (2 ^ (e' + 1)) ^ 2) * Nat.totient m ^ 2 :=
          Nat.mul_le_mul h2e hm_le
      _ = 2 * (Nat.totient (2 ^ (e' + 1)) ^ 2 * Nat.totient m ^ 2) := by ring

/-- For any proper divisor `d ∣ n` (`0 < d < n`), `homCyclotomic n a b` divides the quotient
`geomSumNat (a^d) (b^d) (n / d)` in `ℕ` (via `(homCyclotomic n a b).toNat`). -/
theorem homCyclotomic_dvd_geomSumNat_of_proper_dvd {n d a b : ℕ}
    (hd : 0 < d) (hdn : d ∣ n) (hdt : d < n) (hb : 1 ≤ b) (hba : b < a) :
    (homCyclotomic n a b).toNat ∣ geomSumNat (a ^ d) (b ^ d) (n / d) := by
  have hn : 0 < n := lt_trans hd hdt
  have hsub : d.divisors ⊆ n.divisors := Nat.divisors_subset_of_dvd hn.ne' hdn
  have hn_mem : n ∈ n.divisors \ d.divisors := by
    rw [Finset.mem_sdiff, Nat.mem_divisors, Nat.mem_divisors]
    refine ⟨⟨dvd_refl n, hn.ne'⟩, fun ⟨hnd, _⟩ => ?_⟩
    have := Nat.le_of_dvd hd hnd; omega
  have hprod_n := prod_homCyclotomic_eq_pow_sub_pow hn (a : ℤ) (b : ℤ) (by omega)
  have hprod_d := prod_homCyclotomic_eq_pow_sub_pow hd (a : ℤ) (b : ℤ) (by omega)
  have hsplit : (a : ℤ) ^ n - (b : ℤ) ^ n =
      ((a : ℤ) ^ d - (b : ℤ) ^ d) * homCyclotomic n a b *
        ∏ e ∈ (n.divisors \ d.divisors).erase n, homCyclotomic e a b := by
    rw [← hprod_n, ← hprod_d, ← Finset.prod_sdiff hsub,
        ← Finset.mul_prod_erase _ _ hn_mem]
    ring
  have hquot_Z : (a : ℤ) ^ n - (b : ℤ) ^ n =
      ((a : ℤ) ^ d - (b : ℤ) ^ d) * (geomSumNat (a ^ d) (b ^ d) (n / d) : ℤ) := by
    have hnat := mul_geomSumNat (Nat.pow_le_pow_left hba.le d) (n / d)
    have hmul : d * (n / d) = n := Nat.mul_div_cancel' hdn
    rw [← pow_mul, ← pow_mul, hmul] at hnat
    have hle1 : b ^ d ≤ a ^ d := Nat.pow_le_pow_left hba.le d
    have hle2 : b ^ n ≤ a ^ n := Nat.pow_le_pow_left hba.le n
    have hcast := congrArg (Int.cast (R := ℤ)) (congrArg Nat.cast hnat)
    zify [hle1, hle2] at hnat
    exact hnat.symm
  have hdiff_ne : (a : ℤ) ^ d - (b : ℤ) ^ d ≠ 0 := by
    have hlt : b ^ d < a ^ d := Nat.pow_lt_pow_left hba hd.ne'
    have : ((b ^ d : ℕ) : ℤ) < ((a ^ d : ℕ) : ℤ) := by exact_mod_cast hlt
    push_cast at this; omega
  have hdiv_Z : (homCyclotomic n a b : ℤ) ∣ (geomSumNat (a ^ d) (b ^ d) (n / d) : ℤ) := by
    refine ⟨∏ e ∈ (n.divisors \ d.divisors).erase n, homCyclotomic e a b, ?_⟩
    apply mul_left_cancel₀ hdiff_ne
    rw [← hquot_Z, hsplit, mul_assoc]
  have hphi_pos : 0 < homCyclotomic n a b := homCyclotomic_pos hn (by exact_mod_cast hb) (by exact_mod_cast hba)
  have htoNat : ((homCyclotomic n a b).toNat : ℤ) = homCyclotomic n a b := Int.toNat_of_nonneg hphi_pos.le
  rw [← htoNat] at hdiv_Z
  exact Int.ofNat_dvd.mp hdiv_Z

/-- **Master Primitive-Prime Dichotomy (`homCyclotomic_le_of_no_primitive_prime`)**:
for any `1 ≤ b < a` with `Nat.Coprime a b`, `n ≥ 2`, and `Odd (a ^ n - b ^ n)`, if `a ^ n - b ^ n`
has NO primitive prime divisor (`∀ p, p.Prime → p ∣ a^n - b^n → ∃ m, 1 ≤ m ∧ m < n ∧ p ∣ a^m - b^m`),
then `(homCyclotomic n a b).toNat ≤ n`! -/
theorem homCyclotomic_le_of_no_primitive_prime {n a b : ℕ}
    (hn : 2 ≤ n) (hb : 1 ≤ b) (hba : b < a) (hcop : Nat.Coprime a b)
    (hodd : Odd (a ^ n - b ^ n))
    (hnoprim : ∀ p : ℕ, Nat.Prime p → p ∣ a ^ n - b ^ n →
      ∃ m : ℕ, 1 ≤ m ∧ m < n ∧ p ∣ a ^ m - b ^ m) :
    (homCyclotomic n a b).toNat ≤ n := by
  have hn_pos : 0 < n := by omega
  set Φ := (homCyclotomic n a b).toNat
  have hΦ_pos : 0 < Φ := by
    have := homCyclotomic_pos hn_pos (a := (a : ℤ)) (b := (b : ℤ)) (by exact_mod_cast hb) (by exact_mod_cast hba)
    omega
  have hΦ_dvd_an : Φ ∣ a ^ n - b ^ n := by
    have hd1 := homCyclotomic_dvd_geomSumNat_of_proper_dvd (n := n) (d := 1) (by decide)
      (one_dvd n) (by omega) hb hba
    have hmul := mul_geomSumNat hba.le n
    rw [pow_one, pow_one, Nat.div_one] at hd1
    rw [← hmul]; exact dvd_mul_of_dvd_right hd1 _
  -- Every prime p ∣ Φ is odd, divides n, is ≥ every prime factor of n, and has padicValNat p Φ = 1.
  have hprime_props : ∀ p : ℕ, Nat.Prime p → p ∣ Φ →
      p ∣ n ∧ (∀ q : ℕ, Nat.Prime q → q ∣ n → q ≤ p) ∧ padicValNat p Φ = 1 := by
    intro p hp hpΦ
    have hp_an : p ∣ a ^ n - b ^ n := dvd_trans hpΦ hΦ_dvd_an
    have hp_odd : Odd p := Odd.of_dvd_nat hodd hp_an
    have hp_nb : ¬ p ∣ b := by
      intro hpb
      have hpa : p ∣ a := by
        have hsub_le : b ^ n ≤ a ^ n := Nat.pow_le_pow_left hba.le n
        have hpb_n : p ∣ b ^ n := dvd_pow hpb hn_pos.ne'
        have hpa_n : p ∣ a ^ n := by
          have : a ^ n = (a ^ n - b ^ n) + b ^ n := (Nat.sub_add_cancel hsub_le).symm
          rw [this]; exact dvd_add hp_an hpb_n
        exact hp.dvd_of_dvd_pow hpa_n
      have h1 : p ∣ 1 := by
        have := Nat.dvd_gcd hpa hpb; rwa [hcop.gcd_eq_one] at this
      have := hp.two_le; have := Nat.le_of_dvd (by decide) h1; omega
    have : Fact p.Prime := ⟨hp⟩
    have hb_ne : (b : ZMod p) ≠ 0 := fun hz => hp_nb ((ZMod.natCast_eq_zero_iff b p).mp hz)
    set u : ZMod p := (a : ZMod p) * (b : ZMod p)⁻¹
    have hu_pow_iff : ∀ m : ℕ, u ^ m = 1 ↔ p ∣ a ^ m - b ^ m := fun m => by
      have hbm_ne : (b : ZMod p) ^ m ≠ 0 := pow_ne_zero m hb_ne
      rw [mul_pow, inv_pow, mul_inv_eq_iff_eq_mul₀ hbm_ne, one_mul]
      have hle : b ^ m ≤ a ^ m := Nat.pow_le_pow_left hba.le m
      constructor
      · intro heq
        refine (ZMod.natCast_eq_zero_iff (a ^ m - b ^ m) p).mp ?_
        rw [Nat.cast_sub hle, Nat.cast_pow, Nat.cast_pow, heq, sub_self]
      · intro hd
        have hz : ((a ^ m - b ^ m : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
        rw [Nat.cast_sub hle, Nat.cast_pow, Nat.cast_pow] at hz
        exact sub_eq_zero.mp hz
    have hun : u ^ n = 1 := (hu_pow_iff n).mpr hp_an
    set d := orderOf u
    have hd_dvd_n : d ∣ n := orderOf_dvd_of_pow_eq_one hun
    have hd_pos : 0 < d := orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn_pos, hun⟩)
    have hd_lt_n : d < n := by
      rcases hnoprim p hp hp_an with ⟨m, hm1, hmn, hpm⟩
      have hdm : d ∣ m := orderOf_dvd_of_pow_eq_one ((hu_pow_iff m).mpr hpm)
      exact lt_of_le_of_lt (Nat.le_of_dvd (by omega) hdm) hmn
    have hd_dvd_p1 : d ∣ p - 1 := by
      have hu_ne : u ≠ 0 := fun h0 => by
        rw [h0, zero_pow hn_pos.ne'] at hun; exact zero_ne_one hun
      have hflt : u ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hu_ne
      exact orderOf_dvd_of_pow_eq_one hflt
    have hd_lt_p : d < p := lt_of_le_of_lt (Nat.le_of_dvd (by have := hp.two_le; omega) hd_dvd_p1)
      (by have := hp.two_le; omega)
    have hpd : p ∣ a ^ d - b ^ d := (hu_pow_iff d).mp (pow_orderOf_eq_one u)
    -- Any proper divisor e ∣ n with d ∣ e forces p ∣ n / e!
    have hp_dvd_quot_of_d_dvd : ∀ e : ℕ, 0 < e → e ∣ n → e < n → d ∣ e → p ∣ n / e := by
      intro e he hen het hde
      have hp_geom : p ∣ geomSumNat (a ^ e) (b ^ e) (n / e) :=
        dvd_trans hpΦ (homCyclotomic_dvd_geomSumNat_of_proper_dvd he hen het hb hba)
      have hpe : p ∣ a ^ e - b ^ e := by
        rw [← hu_pow_iff]; rcases hde with ⟨c, rfl⟩; rw [pow_mul, pow_orderOf_eq_one, one_pow]
      have hz : (geomSumNat (a ^ e) (b ^ e) (n / e) : ZMod p) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).mpr hp_geom
      rw [geomSumNat_zmod_eq_mul (Nat.pow_le_pow_left hba.le e) hpe] at hz
      have hbe_ne : ((b ^ e : ℕ) : ZMod p) ^ (n / e - 1) ≠ 0 := by
        rw [Nat.cast_pow]; exact pow_ne_zero _ (pow_ne_zero _ hb_ne)
      have hq0 : ((n / e : ℕ) : ZMod p) = 0 := (mul_eq_zero.mp hz).resolve_right hbe_ne
      exact (ZMod.natCast_eq_zero_iff _ _).mp hq0
    have hp_dvd_n : p ∣ n := dvd_trans (hp_dvd_quot_of_d_dvd d hd_pos hd_dvd_n hd_lt_n (dvd_refl d))
      (Nat.div_dvd_of_dvd hd_dvd_n)
    have hq_le_p : ∀ q : ℕ, Nat.Prime q → q ∣ n → q ≤ p := by
      intro q hq hqn
      by_contra hgt
      have hpq : p < q := by omega
      have hq_ndvd_d : ¬ q ∣ d := fun hqd => by
        have := Nat.le_of_dvd hd_pos hqd; omega
      have hd_dvd_nq : d ∣ n / q := by
        rcases hqn with ⟨t, ht⟩
        have hqt : n / q = t := by rw [ht, Nat.mul_div_cancel_left _ hq.pos]
        rw [hqt]
        have hcop_qd : Nat.Coprime q d := hq.coprime_iff_not_dvd.mpr hq_ndvd_d
        exact hcop_qd.symm.dvd_of_dvd_mul_left (ht ▸ hd_dvd_n)
      have hnq_pos : 0 < n / q := Nat.div_pos (Nat.le_of_dvd hn_pos hqn) hq.pos
      have hnq_lt : n / q < n := Nat.div_lt_self hn_pos hq.one_lt
      have hp_dvd_q : p ∣ q := by
        have h := hp_dvd_quot_of_d_dvd (n / q) hnq_pos (Nat.div_dvd_of_dvd hqn) hnq_lt hd_dvd_nq
        rwa [Nat.div_div_self hqn hn_pos.ne'] at h
      have := (Nat.prime_dvd_prime_iff_eq hp hq).mp hp_dvd_q
      omega
    have hval1 : padicValNat p Φ = 1 := by
      have hp_ndvd_d : ¬ p ∣ d := fun h => by have := Nat.le_of_dvd hd_pos h; omega
      have hd_dvd_np : d ∣ n / p := by
        rcases hp_dvd_n with ⟨t, ht⟩
        have hpt : n / p = t := by rw [ht, Nat.mul_div_cancel_left _ hp.pos]
        rw [hpt]
        exact (hp.coprime_iff_not_dvd.mpr hp_ndvd_d).symm.dvd_of_dvd_mul_left (ht ▸ hd_dvd_n)
      have hnp_pos : 0 < n / p := Nat.div_pos (Nat.le_of_dvd hn_pos hp_dvd_n) hp.pos
      have hnp_lt : n / p < n := Nat.div_lt_self hn_pos hp.one_lt
      have hp_np : p ∣ a ^ (n / p) - b ^ (n / p) := by
        rw [← hu_pow_iff]; rcases hd_dvd_np with ⟨c, hc⟩; rw [hc, pow_mul, pow_orderOf_eq_one, one_pow]
      have hΦ_dvd_q : Φ ∣ geomSumNat (a ^ (n / p)) (b ^ (n / p)) p := by
        have h := homCyclotomic_dvd_geomSumNat_of_proper_dvd hnp_pos (Nat.div_dvd_of_dvd hp_dvd_n) hnp_lt hb hba
        rwa [Nat.div_div_self hp_dvd_n hn_pos.ne'] at h
      have hq_val1 : padicValNat p (geomSumNat (a ^ (n / p)) (b ^ (n / p)) p) = 1 :=
        padicValNat_geomSumNat_prime hp hp_odd (Nat.pow_lt_pow_left hba hnp_pos.ne') hp_np
          (fun h => hp_nb (hp.dvd_of_dvd_pow h))
      have hq_pos : 0 < geomSumNat (a ^ (n / p)) (b ^ (n / p)) p :=
        geomSumNat_pos (Nat.pow_pos (by omega)) hp.pos
      have hge1 : 1 ≤ padicValNat p Φ := (pow_dvd_iff_le_padicValNat_prime hp hΦ_pos.ne').mp (by simpa using hpΦ)
      have hle1 : padicValNat p Φ ≤ 1 := by
        rw [← hq_val1]
        exact (pow_dvd_iff_le_padicValNat_prime hp hq_pos.ne').mp
          (dvd_trans ((pow_dvd_iff_le_padicValNat_prime hp hΦ_pos.ne').mpr le_rfl) hΦ_dvd_q)
      omega
    exact ⟨hp_dvd_n, hq_le_p, hval1⟩
  by_cases hΦ1 : Φ = 1
  · omega
  · set p := Φ.minFac
    have hp : Nat.Prime p := Nat.minFac_prime hΦ1
    have hpΦ : p ∣ Φ := Nat.minFac_dvd Φ
    rcases hprime_props p hp hpΦ with ⟨hp_dvd_n, hp_max, hp_val1⟩
    have hΦ_eq_p : Φ = p := by
      have hpow_dvd : p ^ 1 ∣ Φ := by simpa using hpΦ
      set r := Φ / p
      have hmul : p * r = Φ := Nat.mul_div_cancel' hpΦ
      have hr_pos : 0 < r :=
        Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hmul; omega
      have hr1 : r = 1 := by
        by_contra hr_ne1
        set q := r.minFac
        have hq : Nat.Prime q := Nat.minFac_prime hr_ne1
        have hqr : q ∣ r := Nat.minFac_dvd r
        have hqΦ : q ∣ Φ := dvd_trans hqr (by rw [← hmul]; exact dvd_mul_left r p)
        rcases hprime_props q hq hqΦ with ⟨hq_dvd_n, hq_max, _⟩
        have hqp : q = p := le_antisymm (hp_max q hq hq_dvd_n) (hq_max p hp hp_dvd_n)
        rw [hqp] at hqr
        have hpsq : p ^ 2 ∣ Φ := by
          rw [← hmul, sq]; exact mul_dvd_mul_left p hqr
        have h2le : 2 ≤ padicValNat p Φ := (pow_dvd_iff_le_padicValNat_prime hp hΦ_pos.ne').mp hpsq
        omega
      rw [hr1, mul_one] at hmul; exact hmul.symm
    rw [hΦ_eq_p]
    exact Nat.le_of_dvd hn_pos hp_dvd_n

private lemma orderOf_two_mod_prime_eq {p n : ℕ} (hp : Nat.Prime p) (_hp_odd : Odd p)
    (hn : 0 < n) (hdvd : p ∣ 2 ^ n - 1) (hmin : ∀ m : ℕ, 1 ≤ m → m < n → ¬ p ∣ 2 ^ m - 1) :
    orderOf (2 : ZMod p) = n := by
  have : Fact p.Prime := ⟨hp⟩
  refine (orderOf_eq_iff hn).mpr ⟨?_, fun m hmn hm0 => ?_⟩
  · have hz : ((2 ^ n - 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    rw [Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at hz
    exact sub_eq_zero.mp hz
  · intro hpow
    have hz : ((2 ^ m - 1 : ℕ) : ZMod p) = 0 := by
      rw [Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, hpow, sub_self]
    exact hmin m hm0 hmn ((ZMod.natCast_eq_zero_iff _ _).mp hz)

private lemma orderOf_three_div_two_mod_prime_eq {p n : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p)
    (hn : 0 < n) (hdvd : p ∣ 3 ^ n - 2 ^ n) (hmin : ∀ m : ℕ, 1 ≤ m → m < n → ¬ p ∣ 3 ^ m - 2 ^ m) :
    orderOf ((3 : ZMod p) * (2 : ZMod p)⁻¹) = n := by
  have : Fact p.Prime := ⟨hp⟩
  have h2ne : (2 : ZMod p) ≠ 0 := fun hz => by
    have := (ZMod.natCast_eq_zero_iff 2 p).mp hz
    have := Nat.le_of_dvd (by decide) this; omega
  have hiff : ∀ m : ℕ, ((3 : ZMod p) * (2 : ZMod p)⁻¹) ^ m = 1 ↔ p ∣ 3 ^ m - 2 ^ m := fun m => by
    have h2m : (2 : ZMod p) ^ m ≠ 0 := pow_ne_zero m h2ne
    rw [mul_pow, inv_pow, mul_inv_eq_iff_eq_mul₀ h2m, one_mul]
    have hle : 2 ^ m ≤ 3 ^ m := Nat.pow_le_pow_left (by decide) m
    constructor
    · intro h
      refine (ZMod.natCast_eq_zero_iff _ _).mp ?_
      rw [Nat.cast_sub hle, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat, h, sub_self]
    · intro h
      have hz := (ZMod.natCast_eq_zero_iff _ _).mpr h
      rw [Nat.cast_sub hle, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat] at hz
      exact sub_eq_zero.mp hz
  exact (orderOf_eq_iff hn).mpr ⟨(hiff n).mpr hdvd, fun m hmn hm0 h => hmin m hm0 hmn ((hiff m).mp h)⟩

private lemma dvd_sub_pow_iff_powMod_eq {a b m p : ℕ} (hba : b ≤ a) :
    p ∣ a ^ m - b ^ m ↔ powMod a m p = powMod b m p := by
  rw [powMod_eq_mod, powMod_eq_mod]
  have hle : b ^ m ≤ a ^ m := Nat.pow_le_pow_left hba m
  constructor
  · intro h
    rcases h with ⟨t, ht⟩
    have ha : a ^ m = b ^ m + p * t := by omega
    rw [ha, Nat.add_mul_mod_self_left]
  · intro hmod
    have hd : a ^ m % p = b ^ m % p := hmod
    have hsub : (a ^ m - b ^ m) % p = 0 := by
      have h1 := Nat.div_add_mod (a ^ m) p
      have h2 := Nat.div_add_mod (b ^ m) p
      have hq : b ^ m / p ≤ a ^ m / p := Nat.div_le_div_right hle
      have heq : a ^ m - b ^ m = p * (a ^ m / p - b ^ m / p) := by
        zify [hle, hq] at *; linarith
      rw [heq, Nat.mul_mod_right]
    exact Nat.dvd_of_mod_eq_zero hsub

private lemma prim_prime_two_witness {n p : ℕ} (hp : Nat.Prime p) (hodd : Odd p)
    (hdvd : powMod 2 n p = 1 % p)
    (hmin : ∀ m : Fin n, 1 ≤ m.val → powMod 2 m.val p ≠ 1 % p) :
    ∃ q : ℕ, Nat.Prime q ∧ Odd q ∧ q ∣ 2 ^ n - 1 ∧
      (∀ m : ℕ, 1 ≤ m → m < n → ¬ q ∣ 2 ^ m - 1) := by
  have h1 : ∀ m, powMod 1 m p = 1 % p := fun m => by rw [powMod_eq_mod, one_pow]
  refine ⟨p, hp, hodd, ?_, fun m hm1 hmn => ?_⟩
  · have := (dvd_sub_pow_iff_powMod_eq (a := 2) (b := 1) (m := n) (p := p) (by decide)).mpr
      (by rwa [h1])
    simpa [one_pow] using this
  · intro hd
    have heq := (dvd_sub_pow_iff_powMod_eq (a := 2) (b := 1) (m := m) (p := p) (by decide)).mp
      (by simpa [one_pow] using hd)
    rw [h1] at heq
    exact hmin ⟨m, hmn⟩ hm1 heq

private lemma prim_prime_three_two_witness {n p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p)
    (hdvd : powMod 3 n p = powMod 2 n p)
    (hmin : ∀ m : Fin n, 1 ≤ m.val → powMod 3 m.val p ≠ powMod 2 m.val p) :
    ∃ q : ℕ, Nat.Prime q ∧ 5 ≤ q ∧ q ∣ 3 ^ n - 2 ^ n ∧
      (∀ m : ℕ, 1 ≤ m → m < n → ¬ q ∣ 3 ^ m - 2 ^ m) := by
  refine ⟨p, hp, hp5,
    (dvd_sub_pow_iff_powMod_eq (a := 3) (b := 2) (m := n) (p := p) (by decide)).mpr hdvd,
    fun m hm1 hmn hd => hmin ⟨m, hmn⟩ hm1
      ((dvd_sub_pow_iff_powMod_eq (a := 3) (b := 2) (m := m) (p := p) (by decide)).mp hd)⟩

private lemma two_pow_ge_eight_mul_sq {k : ℕ} (hk : 10 ≤ k) :
    8 * k ^ 2 ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    calc 8 * (k + 1) ^ 2 ≤ 2 * (8 * k ^ 2) := by nlinarith
      _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (k + 1) := (pow_succ' 2 k).symm

private lemma three_pow_ge_forty_mul_sq {k : ℕ} (hk : 7 ≤ k) :
    40 * k ^ 2 ≤ 3 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    calc 40 * (k + 1) ^ 2 ≤ 3 * (40 * k ^ 2) := by nlinarith
      _ ≤ 3 * 3 ^ k := Nat.mul_le_mul_left 3 ih
      _ = 3 ^ (k + 1) := (pow_succ' 3 k).symm

private def phiPowFast (p e : ℕ) : ℕ :=
  if e = 0 then 1 else p ^ (e - 1) * (p - 1)

private lemma totient_prime_pow_eq_phiPowFast {p : ℕ} (hp : Nat.Prime p) (e : ℕ) :
    Nat.totient (p ^ e) = phiPowFast p e := by
  cases e with
  | zero => simp [phiPowFast]
  | succ e => simp [phiPowFast, Nat.totient_prime_pow hp (Nat.succ_pos e)]

private lemma smooth7_factor_of_totient_le_nine {n : ℕ} (hn : 2 ≤ n) (hφ : Nat.totient n ≤ 9) :
    ∃ a b c d : ℕ, a < 5 ∧ b < 3 ∧ c < 2 ∧ d < 2 ∧
      n = 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d ∧
      Nat.totient n = phiPowFast 2 a * phiPowFast 3 b * phiPowFast 5 c * phiPowFast 7 d := by
  have hn_pos : 0 < n := by omega
  have hdiv_phi : ∀ m : ℕ, m ∣ n → Nat.totient m ≤ 9 := fun m hmn =>
    le_trans (Nat.le_of_dvd (Nat.totient_pos.mpr hn_pos) (Nat.totient_dvd_of_dvd hmn)) hφ
  set a := n.factorization 2
  set n1 := n / 2 ^ a
  set b := n1.factorization 3
  set n2 := n1 / 3 ^ b
  set c := n2.factorization 5
  set n3 := n2 / 5 ^ c
  set d := n3.factorization 7
  set n4 := n3 / 7 ^ d
  have h1 : 2 ^ a * n1 = n := Nat.ordProj_mul_ordCompl_eq_self n 2
  have h2 : 3 ^ b * n2 = n1 := Nat.ordProj_mul_ordCompl_eq_self n1 3
  have h3 : 5 ^ c * n3 = n2 := Nat.ordProj_mul_ordCompl_eq_self n2 5
  have h4 : 7 ^ d * n4 = n3 := Nat.ordProj_mul_ordCompl_eq_self n3 7
  have hn1_pos : 0 < n1 := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at h1; omega
  have hn2_pos : 0 < n2 := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at h2; omega
  have hn3_pos : 0 < n3 := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at h3; omega
  have hn4_pos : 0 < n4 := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at h4; omega
  have hfull : n = 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d * n4 := by
    calc n = 2 ^ a * n1 := h1.symm
      _ = 2 ^ a * (3 ^ b * n2) := by rw [← h2]
      _ = 2 ^ a * 3 ^ b * (5 ^ c * n3) := by rw [← h3]; ring
      _ = 2 ^ a * 3 ^ b * 5 ^ c * (7 ^ d * n4) := by rw [← h4]; ring
      _ = 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d * n4 := by ring
  have hnd2 : ¬ 2 ∣ n1 := Nat.not_dvd_ordCompl Nat.prime_two hn_pos.ne'
  have hnd3 : ¬ 3 ∣ n2 := Nat.not_dvd_ordCompl Nat.prime_three hn1_pos.ne'
  have hnd5 : ¬ 5 ∣ n3 := Nat.not_dvd_ordCompl (by decide) hn2_pos.ne'
  have hnd7 : ¬ 7 ∣ n4 := Nat.not_dvd_ordCompl (by decide) hn3_pos.ne'
  have hn4_eq1 : n4 = 1 := by
    by_contra hne1
    set q := n4.minFac
    have hq : Nat.Prime q := Nat.minFac_prime hne1
    have hqn4 : q ∣ n4 := Nat.minFac_dvd n4
    have hqn3 : q ∣ n3 := dvd_trans hqn4 (by rw [← h4]; exact dvd_mul_left n4 _)
    have hqn2 : q ∣ n2 := dvd_trans hqn3 (by rw [← h3]; exact dvd_mul_left n3 _)
    have hqn1 : q ∣ n1 := dvd_trans hqn2 (by rw [← h2]; exact dvd_mul_left n2 _)
    have hqn : q ∣ n := dvd_trans hqn1 (by rw [← h1]; exact dvd_mul_left n1 _)
    have hq_le10 : q ≤ 10 := by
      have := hdiv_phi q hqn; rw [Nat.totient_prime hq] at this; omega
    have hq_ge2 := hq.two_le
    have hq_ne2 : q ≠ 2 := fun h => hnd2 (h ▸ hqn1)
    have hq_ne3 : q ≠ 3 := fun h => hnd3 (h ▸ hqn2)
    have hq_ne5 : q ≠ 5 := fun h => hnd5 (h ▸ hqn3)
    have hq_ne7 : q ≠ 7 := fun h => hnd7 (h ▸ hqn4)
    interval_cases q <;> contradiction
  rw [hn4_eq1, mul_one] at hfull
  have ha5 : a < 5 := by
    by_contra hge
    have hd : 2 ^ 5 ∣ n := dvd_trans (Nat.pow_dvd_pow 2 (by omega : 5 ≤ a))
      (by rw [hfull]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _)
    have := hdiv_phi (2 ^ 5) hd
    rw [show Nat.totient (2 ^ 5) = 16 by decide] at this; omega
  have hb3 : b < 3 := by
    by_contra hge
    have hd : 3 ^ 3 ∣ n := dvd_trans (Nat.pow_dvd_pow 3 (by omega : 3 ≤ b))
      (by rw [hfull]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _)
    have := hdiv_phi (3 ^ 3) hd
    rw [show Nat.totient (3 ^ 3) = 18 by decide] at this; omega
  have hc2 : c < 2 := by
    by_contra hge
    have hd : 5 ^ 2 ∣ n := dvd_trans (Nat.pow_dvd_pow 5 (by omega : 2 ≤ c))
      (by rw [hfull]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
    have := hdiv_phi (5 ^ 2) hd
    rw [show Nat.totient (5 ^ 2) = 20 by decide] at this; omega
  have hd2 : d < 2 := by
    by_contra hge
    have hd : 7 ^ 2 ∣ n := dvd_trans (Nat.pow_dvd_pow 7 (by omega : 2 ≤ d))
      (by rw [hfull]; exact dvd_mul_left _ _)
    have := hdiv_phi (7 ^ 2) hd
    rw [show Nat.totient (7 ^ 2) = 42 by decide] at this; omega
  have hcop23 : Nat.Coprime (2 ^ a) (3 ^ b) := Nat.Coprime.pow a b (by decide)
  have hcop23_5 : Nat.Coprime (2 ^ a * 3 ^ b) (5 ^ c) :=
    Nat.Coprime.mul_left (Nat.Coprime.pow a c (by decide)) (Nat.Coprime.pow b c (by decide))
  have hcop235_7 : Nat.Coprime (2 ^ a * 3 ^ b * 5 ^ c) (7 ^ d) :=
    Nat.Coprime.mul_left
      (Nat.Coprime.mul_left (Nat.Coprime.pow a d (by decide)) (Nat.Coprime.pow b d (by decide)))
      (Nat.Coprime.pow c d (by decide))
  have hφ_eq : Nat.totient n =
      phiPowFast 2 a * phiPowFast 3 b * phiPowFast 5 c * phiPowFast 7 d := by
    rw [hfull, Nat.totient_mul hcop235_7, Nat.totient_mul hcop23_5, Nat.totient_mul hcop23,
        totient_prime_pow_eq_phiPowFast Nat.prime_two,
        totient_prime_pow_eq_phiPowFast Nat.prime_three,
        totient_prime_pow_eq_phiPowFast (by decide),
        totient_prime_pow_eq_phiPowFast (by decide)]
  exact ⟨a, b, c, d, ha5, hb3, hc2, hd2, hfull, hφ_eq⟩

private lemma nat_mem_small_of_totient_le_nine {n : ℕ} (hn : 2 ≤ n) (hφ : Nat.totient n ≤ 9) :
    n ∈ ({2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 18, 20, 24, 30} : Finset ℕ) := by
  rcases smooth7_factor_of_totient_le_nine hn hφ with ⟨a, b, c, d, ha, hb, hc, hd, hn_eq, hφ_eq⟩
  have hcheck : ∀ (a : Fin 5) (b : Fin 3) (c : Fin 2) (d : Fin 2),
      2 ≤ 2 ^ a.val * 3 ^ b.val * 5 ^ c.val * 7 ^ d.val →
      phiPowFast 2 a.val * phiPowFast 3 b.val * phiPowFast 5 c.val * phiPowFast 7 d.val ≤ 9 →
      2 ^ a.val * 3 ^ b.val * 5 ^ c.val * 7 ^ d.val ∈
        ({2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 15, 16, 18, 20, 24, 30} : Finset ℕ) := by
    decide
  rw [hn_eq]
  exact hcheck ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨d, hd⟩ (by simpa [← hn_eq] using hn) (by simpa [← hφ_eq] using hφ)

private lemma nat_mem_small_of_totient_le_six {n : ℕ} (hn : 2 ≤ n) (hφ : Nat.totient n ≤ 6) :
    n ∈ ({2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 18} : Finset ℕ) := by
  rcases smooth7_factor_of_totient_le_nine hn (by omega) with ⟨a, b, c, d, ha, hb, hc, hd, hn_eq, hφ_eq⟩
  have hcheck : ∀ (a : Fin 5) (b : Fin 3) (c : Fin 2) (d : Fin 2),
      2 ≤ 2 ^ a.val * 3 ^ b.val * 5 ^ c.val * 7 ^ d.val →
      phiPowFast 2 a.val * phiPowFast 3 b.val * phiPowFast 5 c.val * phiPowFast 7 d.val ≤ 6 →
      2 ^ a.val * 3 ^ b.val * 5 ^ c.val * 7 ^ d.val ∈
        ({2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 18} : Finset ℕ) := by
    decide
  rw [hn_eq]
  exact hcheck ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨d, hd⟩ (by simpa [← hn_eq] using hn) (by simpa [← hφ_eq] using hφ)

/-- **Theorem 2.1 (`bang_two_pow_sub_one`) — Bang's Theorem (1886)**:
for EVERY `n ≥ 2` with `n ≠ 6`, there exists an odd prime `p` with `orderOf (2 : ZMod p) = n`
(equivalently `p ∣ 2^n - 1` and `∀ m, 1 ≤ m → m < n → ¬ p ∣ 2^m - 1`). -/
theorem bang_two_pow_sub_one {n : ℕ} (hn : 2 ≤ n) (hne6 : n ≠ 6) :
    ∃ p : ℕ, Nat.Prime p ∧ Odd p ∧ p ∣ 2 ^ n - 1 ∧
      (∀ m : ℕ, 1 ≤ m → m < n → ¬ p ∣ 2 ^ m - 1) ∧
      orderOf (2 : ZMod p) = n := by
  suffices hex : ∃ p : ℕ, Nat.Prime p ∧ Odd p ∧ p ∣ 2 ^ n - 1 ∧
      (∀ m : ℕ, 1 ≤ m → m < n → ¬ p ∣ 2 ^ m - 1) by
    rcases hex with ⟨p, hp, hodd, hdvd, hmin⟩
    exact ⟨p, hp, hodd, hdvd, hmin, orderOf_two_mod_prime_eq hp hodd (by omega) hdvd hmin⟩
  by_cases hφ : 10 ≤ Nat.totient n
  · by_contra hno
    push Not at hno
    have hodd_2n : Odd (2 ^ n - 1) := by
      rcases dvd_pow_self 2 (by omega : n ≠ 0) with ⟨k, hk⟩
      have hk1 : 1 ≤ k := Nat.pos_of_ne_zero fun h0 => by
        rw [h0, mul_zero] at hk
        exact (Nat.pow_pos (a := 2) (n := n) (by decide)).ne' hk
      exact ⟨k - 1, by omega⟩
    have hnoprim : ∀ p : ℕ, Nat.Prime p → p ∣ 2 ^ n - 1 →
        ∃ m : ℕ, 1 ≤ m ∧ m < n ∧ p ∣ 2 ^ m - 1 := fun p hp hd =>
      hno p hp (Odd.of_dvd_nat hodd_2n hd) hd
    have hle := homCyclotomic_le_of_no_primitive_prime (n := n) (a := 2) (b := 1) hn (by decide)
      (by decide) (by decide) (by simpa using hodd_2n) (by simpa using hnoprim)
    have hlow := homCyclotomic_two_one_lower (by omega : 0 < n)
    have hphi_pos := homCyclotomic_pos (by omega : 0 < n) (a := 2) (b := 1) (by decide) (by decide)
    have h4n : 4 * n ≤ 2 ^ Nat.totient n := by
      calc 4 * n ≤ 4 * (2 * Nat.totient n ^ 2) := Nat.mul_le_mul_left 4 (le_two_mul_totient_sq (by omega))
        _ = 8 * Nat.totient n ^ 2 := by ring
        _ ≤ 2 ^ Nat.totient n := two_pow_ge_eight_mul_sq hφ
    have htoNat : ((homCyclotomic n 2 1).toNat : ℤ) = homCyclotomic n 2 1 := Int.toNat_of_nonneg hphi_pos.le
    have h4nZ : (4 * n : ℤ) ≤ (2 : ℤ) ^ Nat.totient n := by exact_mod_cast h4n
    have hleZ : homCyclotomic n 2 1 ≤ (n : ℤ) := by rw [← htoNat]; exact_mod_cast hle
    linarith
  · have hmem := nat_mem_small_of_totient_le_nine hn (by omega)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prim_prime_two_witness (p := 3) (by norm_num) (by decide) (by decide) (by decide)
    · exact prim_prime_two_witness (p := 7) (by norm_num) (by decide) (by decide) (by decide)
    · exact prim_prime_two_witness (p := 5) (by norm_num) (by decide) (by decide) (by decide)
    · exact prim_prime_two_witness (p := 31) (by norm_num) (by decide) (by decide) (by decide)
    · exact absurd rfl hne6
    · exact prim_prime_two_witness (p := 127) (by norm_num) (by decide) (by decide) (by decide)
    · exact prim_prime_two_witness (p := 17) (by norm_num) (by decide) (by decide) (by decide)
    · exact prim_prime_two_witness (p := 73) (by norm_num) (by decide) (by decide) (by decide)
    · exact prim_prime_two_witness (p := 11) (by norm_num) (by decide) (by decide) (by decide)
    · exact prim_prime_two_witness (p := 13) (by norm_num) (by decide) (by decide) (by decide)
    · exact prim_prime_two_witness (p := 43) (by norm_num) (by decide) (by decide) (by decide)
    · exact prim_prime_two_witness (p := 151) (by norm_num) (by decide) (by decide) (by decide)
    · exact prim_prime_two_witness (p := 257) (by norm_num) (by decide) (by decide) (by decide)
    · exact prim_prime_two_witness (p := 19) (by norm_num) (by decide) (by decide) (by decide)
    · exact prim_prime_two_witness (p := 41) (by norm_num) (by decide) (by decide) (by decide)
    · exact prim_prime_two_witness (p := 241) (by norm_num) (by decide) (by decide) (by decide)
    · exact prim_prime_two_witness (p := 331) (by norm_num) (by decide) (by decide) (by decide)

/-- **Exact Sole Exception of Bang's Theorem (`n = 6`)**:
`2 ^ 6 - 1 = 63 = 3^2 * 7` has NO primitive prime divisor (`3 ∣ 2^2 - 1` and `7 ∣ 2^3 - 1`). -/
theorem bang_exception_six :
    ¬ ∃ p : ℕ, Nat.Prime p ∧ p ∣ 2 ^ 6 - 1 ∧ ∀ m : ℕ, 1 ≤ m → m < 6 → ¬ p ∣ 2 ^ m - 1 := by
  rintro ⟨p, hp, hdvd, hmin⟩
  have h63 : p ∣ 3 * (3 * 7) := by simpa using hdvd
  rcases hp.dvd_mul.mp h63 with h3 | h21
  · have hp3 : p = 3 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h3
    subst hp3; exact hmin 2 (by decide) (by decide) (by decide)
  · rcases hp.dvd_mul.mp h21 with h3 | h7
    · have hp3 : p = 3 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h3
      subst hp3; exact hmin 2 (by decide) (by decide) (by decide)
    · have hp7 : p = 7 := (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h7
      subst hp7; exact hmin 3 (by decide) (by decide) (by decide)

/-- **Theorem 2.2 (`zsigmondy_three_two`) — Full Zsigmondy's Theorem (1892) for `3^n - 2^n` (ZERO Exceptions!)**:
for EVERY `n ≥ 2`, there exists a prime `p ≥ 5` such that `p ∣ 3^n - 2^n`,
`∀ m, 1 ≤ m → m < n → ¬ p ∣ 3^m - 2^m`, and `orderOf ((3 : ZMod p) * (2 : ZMod p)⁻¹) = n`. -/
theorem zsigmondy_three_two {n : ℕ} (hn : 2 ≤ n) :
    ∃ p : ℕ, Nat.Prime p ∧ 5 ≤ p ∧ p ∣ 3 ^ n - 2 ^ n ∧
      (∀ m : ℕ, 1 ≤ m → m < n → ¬ p ∣ 3 ^ m - 2 ^ m) ∧
      orderOf ((3 : ZMod p) * (2 : ZMod p)⁻¹) = n := by
  suffices hex : ∃ p : ℕ, Nat.Prime p ∧ 5 ≤ p ∧ p ∣ 3 ^ n - 2 ^ n ∧
      (∀ m : ℕ, 1 ≤ m → m < n → ¬ p ∣ 3 ^ m - 2 ^ m) by
    rcases hex with ⟨p, hp, hp5, hdvd, hmin⟩
    exact ⟨p, hp, hp5, hdvd, hmin, orderOf_three_div_two_mod_prime_eq hp hp5 (by omega) hdvd hmin⟩
  by_cases hφ : 7 ≤ Nat.totient n
  · by_contra hno
    push Not at hno
    have hodd_32 : Odd (3 ^ n - 2 ^ n) := by
      have h3odd : Odd (3 ^ n) := Odd.pow (by decide)
      have h2dvd : 2 ∣ 2 ^ n := dvd_pow_self 2 (by omega)
      have hle : 2 ^ n ≤ 3 ^ n := Nat.pow_le_pow_left (by decide) n
      rcases h3odd with ⟨k, hk⟩
      rcases h2dvd with ⟨t, ht⟩
      exact ⟨k - t, by omega⟩
    have hnoprim : ∀ p : ℕ, Nat.Prime p → p ∣ 3 ^ n - 2 ^ n →
        ∃ m : ℕ, 1 ≤ m ∧ m < n ∧ p ∣ 3 ^ m - 2 ^ m := fun p hp hd => by
      have hp5 : 5 ≤ p := by
        have hne2 : p ≠ 2 := fun h2 => by
          rw [h2] at hd; rcases hodd_32 with ⟨k, hk⟩; omega
        have hne3 : p ≠ 3 := fun h3 => by
          rw [h3] at hd
          have h3_dvd_3n : 3 ∣ 3 ^ n := dvd_pow_self 3 (by omega)
          have h3_dvd_2n : 3 ∣ 2 ^ n := by
            have hle : 2 ^ n ≤ 3 ^ n := Nat.pow_le_pow_left (by decide) n
            have : 2 ^ n = 3 ^ n - (3 ^ n - 2 ^ n) := (Nat.sub_sub_self hle).symm
            rw [this]; exact Nat.dvd_sub h3_dvd_3n hd
          have h32 : 3 ∣ 2 := Nat.prime_three.dvd_of_dvd_pow h3_dvd_2n
          omega
        have hp2 := hp.two_le
        have hne4 : p ≠ 4 := fun h4 => by rw [h4] at hp; exact absurd hp (by decide)
        omega
      exact hno p hp hp5 hd
    have hle := homCyclotomic_le_of_no_primitive_prime (n := n) (a := 3) (b := 2) hn (by decide)
      (by decide) (by decide) hodd_32 hnoprim
    have hlow := homCyclotomic_three_two_lower (by omega : 0 < n)
    have hphi_pos := homCyclotomic_pos (by omega : 0 < n) (a := 3) (b := 2) (by decide) (by decide)
    have h20n : 20 * n ≤ 3 ^ Nat.totient n := by
      calc 20 * n ≤ 20 * (2 * Nat.totient n ^ 2) := Nat.mul_le_mul_left 20 (le_two_mul_totient_sq (by omega))
        _ = 40 * Nat.totient n ^ 2 := by ring
        _ ≤ 3 ^ Nat.totient n := three_pow_ge_forty_mul_sq hφ
    have htoNat : ((homCyclotomic n 3 2).toNat : ℤ) = homCyclotomic n 3 2 := Int.toNat_of_nonneg hphi_pos.le
    have h20nZ : (20 * n : ℤ) ≤ (3 : ℤ) ^ Nat.totient n := by exact_mod_cast h20n
    have hleZ : homCyclotomic n 3 2 ≤ (n : ℤ) := by rw [← htoNat]; exact_mod_cast hle
    linarith
  · have hmem := nat_mem_small_of_totient_le_six hn (by omega)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prim_prime_three_two_witness (p := 5) (by norm_num) (by decide) (by decide) (by decide)
    · exact prim_prime_three_two_witness (p := 19) (by norm_num) (by decide) (by decide) (by decide)
    · exact prim_prime_three_two_witness (p := 13) (by norm_num) (by decide) (by decide) (by decide)
    · exact prim_prime_three_two_witness (p := 211) (by norm_num) (by decide) (by decide) (by decide)
    · exact prim_prime_three_two_witness (p := 7) (by norm_num) (by decide) (by decide) (by decide)
    · exact prim_prime_three_two_witness (p := 29) (by norm_num) (by decide) (by decide) (by decide)
    · exact prim_prime_three_two_witness (p := 97) (by norm_num) (by decide) (by decide) (by decide)
    · exact prim_prime_three_two_witness (p := 1009) (by norm_num) (by decide) (by decide) (by decide)
    · exact prim_prime_three_two_witness (p := 11) (by norm_num) (by decide) (by decide) (by decide)
    · exact prim_prime_three_two_witness (p := 61) (by norm_num) (by decide) (by decide) (by decide)
    · exact prim_prime_three_two_witness (p := 463) (by norm_num) (by decide) (by decide) (by decide)
    · exact prim_prime_three_two_witness (p := 577) (by norm_num) (by decide) (by decide) (by decide)

/-! ### Direct Collatz Steiner `1`-Cycle & Franco–Pomerance Corollaries -/

/-- Exact Steiner / `1`-cycle gcd identity:
`Nat.gcd (3^k - 2^k) (2^(k + l) - 3^k) = Nat.gcd (3^k - 2^k) (2^l - 1)` whenever `3^k ≤ 2^(k + l)`
and `k ≥ 1`. -/
theorem gcd_three_pow_sub_two_pow_cycle {k l : ℕ} (hk : 1 ≤ k) (hle : 3 ^ k ≤ 2 ^ (k + l)) :
    Nat.gcd (3 ^ k - 2 ^ k) (2 ^ (k + l) - 3 ^ k) = Nat.gcd (3 ^ k - 2 ^ k) (2 ^ l - 1) := by
  have hle23 : 2 ^ k ≤ 3 ^ k := Nat.pow_le_pow_left (by decide) k
  have hsum : (2 ^ (k + l) - 3 ^ k) + (3 ^ k - 2 ^ k) = 2 ^ k * (2 ^ l - 1) := by
    have h1 : 1 ≤ 2 ^ l := Nat.one_le_two_pow
    zify [hle, hle23, h1]; rw [pow_add]; ring
  have hgcd_add : Nat.gcd (3 ^ k - 2 ^ k) (2 ^ (k + l) - 3 ^ k) =
      Nat.gcd (3 ^ k - 2 ^ k) (2 ^ k * (2 ^ l - 1)) := by
    rw [← hsum, Nat.gcd_add_self_right]
  have hcop : Nat.Coprime (3 ^ k - 2 ^ k) (2 ^ k) := by
    refine Nat.Coprime.pow_right k ?_
    have hodd : Odd (3 ^ k - 2 ^ k) := by
      rcases Odd.pow (by decide : Odd 3) (n := k) with ⟨a, ha⟩
      rcases dvd_pow_self 2 (by omega : k ≠ 0) with ⟨b, hb⟩
      exact ⟨a - b, by omega⟩
    exact (Nat.prime_two.coprime_iff_not_dvd.mpr fun h => by
      rcases hodd with ⟨a, ha⟩; omega).symm
  rw [hgcd_add, Nat.gcd_comm (3 ^ k - 2 ^ k) _, hcop.symm.gcd_mul_left_cancel, Nat.gcd_comm]

/-- **Steiner / `1`-Cycle Zsigmondy Divisibility Theorem**:
for ANY `1`-cycle equation `n * (2^(k + l) - 3^k) = d * (3^k - 2^k)` (`k ≥ 2`, `3^k ≤ 2^(k + l)`),
the Zsigmondy primitive prime `p ≥ 5` of `3^k - 2^k` satisfies `p ≡ 1 [MOD k]` and either
`p ∣ d * n` OR (`p ∣ 2^l - 1` and `orderOf (2 : ZMod p) ∣ l`)! -/
theorem steiner_one_cycle_zsigmondy_divisibility {k l n d : ℕ} (hk : 2 ≤ k)
    (hle : 3 ^ k ≤ 2 ^ (k + l)) (heq : n * (2 ^ (k + l) - 3 ^ k) = d * (3 ^ k - 2 ^ k)) :
    ∃ p : ℕ, Nat.Prime p ∧ 5 ≤ p ∧ p ∣ 3 ^ k - 2 ^ k ∧
      p ≡ 1 [MOD k] ∧
      (p ∣ d * n ∨ (p ∣ 2 ^ l - 1 ∧ orderOf (2 : ZMod p) ∣ l)) := by
  rcases zsigmondy_three_two hk with ⟨p, hp, hp5, hp_dvd, _, hord⟩
  have : Fact p.Prime := ⟨hp⟩
  have hu_ne : (3 : ZMod p) * (2 : ZMod p)⁻¹ ≠ 0 := by
    have h3ne : (3 : ZMod p) ≠ 0 := fun hz => by
      have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 3 p).mp hz); omega
    have h2ne : (2 : ZMod p) ≠ 0 := fun hz => by
      have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp hz); omega
    exact mul_ne_zero h3ne (inv_ne_zero h2ne)
  have hk_dvd_p1 : k ∣ p - 1 := by
    rw [← hord]
    exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hu_ne)
  have hp_mod : p ≡ 1 [MOD k] := by
    rcases hk_dvd_p1 with ⟨t, ht⟩
    have : p = 1 + k * t := by omega
    rw [Nat.ModEq, this, Nat.add_mul_mod_self_left]
  refine ⟨p, hp, hp5, hp_dvd, hp_mod, ?_⟩
  have hp_lhs : p ∣ n * (2 ^ (k + l) - 3 ^ k) := by
    rw [heq]; exact dvd_mul_of_dvd_right hp_dvd d
  rcases hp.dvd_mul.mp hp_lhs with hpn | hp_cyc
  · left; exact dvd_mul_of_dvd_right hpn d
  · right
    have hgcd : p ∣ Nat.gcd (3 ^ k - 2 ^ k) (2 ^ (k + l) - 3 ^ k) := Nat.dvd_gcd hp_dvd hp_cyc
    rw [gcd_three_pow_sub_two_pow_cycle (by omega) hle] at hgcd
    have hp_2l : p ∣ 2 ^ l - 1 := dvd_trans hgcd (Nat.gcd_dvd_right _ _)
    exact ⟨hp_2l, dvd_two_pow_sub_one_iff_orderOf_dvd.mp hp_2l⟩

/-- **Strong Crandall Density-`0` Property**: the positive integers reaching `1` under `qx + 1`
have natural asymptotic density `0`. -/
def IsStrongCrandall (q : ℕ) : Prop :=
  Filter.Tendsto
    (fun X : ℕ => (((Finset.Icc 1 X).filter (qCollatzReachesOne q)).card : ℝ) / (X : ℝ))
    Filter.atTop (nhds 0)

theorem isStrongCrandall_of_wieferich {q : ℕ} (hw : IsWieferichNumber q) :
    IsStrongCrandall q :=
  wieferich_reachesOne_density_zero hw

/-- **Bang → Strong Crandall / Wieferich Family Bridge**:
for EVERY odd prime `p` and EVERY `m ≥ 1` with `p * m ≠ 6`, Bang's Theorem produces an odd prime
`r > p * m` with `orderOf (2 : ZMod r) = p * m`, hence `IsWieferichNumber (p * r)` AND
`IsStrongCrandall (p * r)`! -/
theorem bang_prime_mul_wieferich_and_strong_crandall {p m : ℕ}
    (hp : Nat.Prime p) (hp_odd : Odd p) (hm : 1 ≤ m) (hne6 : p * m ≠ 6) :
    ∃ r : ℕ, Nat.Prime r ∧ p * m < r ∧ orderOf (2 : ZMod r) = p * m ∧
      IsWieferichNumber (p * r) ∧ IsStrongCrandall (p * r) := by
  have hpm2 : 2 ≤ p * m := by
    have hp2 := hp.two_le; nlinarith
  rcases bang_two_pow_sub_one hpm2 hne6 with ⟨r, hr, hr_odd, _, _, hord⟩
  have hpm_dvd_r1 : p * m ∣ r - 1 := by
    have h := orderOf_two_dvd_totient hr_odd
    rwa [hord, Nat.totient_prime hr] at h
  have hpm_lt_r : p * m < r := by
    have hr2 := hr.two_le
    have hle := Nat.le_of_dvd (by omega) hpm_dvd_r1
    omega
  have hp_ndvd_r : ¬ p ∣ r := by
    intro hpr
    have heq := (Nat.prime_dvd_prime_iff_eq hp hr).mp hpr
    have : p ≤ p * m := Nat.le_mul_of_pos_right p (by omega)
    omega
  have hw : IsWieferichNumber (p * r) := by
    have h := isWieferichNumber_of_prime_pow_dvd_order (p := p) (e := 1) (m := r)
      hp hp_odd le_rfl hr_odd hp_ndvd_r (by rw [pow_one, hord]; exact dvd_mul_right p m)
    simpa [pow_one] using h
  exact ⟨r, hr, hpm_lt_r, hord, hw, isStrongCrandall_of_wieferich hw⟩

/-- **Infinitely Many Strong Crandall / Wieferich Primes for EVERY Odd Prime `p`**:
for EVERY odd prime `p`, there exist infinitely many distinct primes `r` such that `p * r` is BOTH
a Wieferich number and Strong Crandall! -/
theorem infinitely_many_wieferich_primes_for_odd_prime {p : ℕ} (hp : Nat.Prime p) (hp_odd : Odd p) :
    Set.Infinite {r : ℕ | Nat.Prime r ∧ IsWieferichNumber (p * r) ∧ IsStrongCrandall (p * r)} := by
  refine Set.infinite_of_not_bddAbove ?_
  rintro ⟨N, hN⟩
  have hp3 : 3 ≤ p := by
    have hp2 := hp.two_le; rcases hp_odd with ⟨k, rfl⟩; omega
  have hne6 : p * (N + 3) ≠ 6 := by nlinarith
  rcases bang_prime_mul_wieferich_and_strong_crandall hp hp_odd (by omega : 1 ≤ N + 3) hne6 with
    ⟨r, hr, hgt, _, hw, hsc⟩
  have hle : r ≤ N := hN ⟨hr, hw, hsc⟩
  nlinarith

end BangAndZsigmondy

/-!
## §3. Levi ben Gerson (1343) & Complete Elementary Herschfeld–Pillai Classification of `|2^S - 3^k| < 25`
-/

section LeviBenGersonAndSUnitGap25

/-- For every `S ≥ 1` and `k ≥ 1`, `(2 : ℤ)^S - 3^k` is coprime to `6` (neither `2` nor `3` divides it). -/
theorem two_pow_sub_three_pow_coprime_six {S k : ℕ} (hS : 1 ≤ S) (hk : 1 ≤ k) :
    Nat.Coprime ((2 : ℤ) ^ S - 3 ^ k).natAbs 6 := by
  have h2ndvd : ¬ (2 : ℤ) ∣ (2 : ℤ) ^ S - 3 ^ k := by
    intro h2
    have h2S : (2 : ℤ) ∣ (2 : ℤ) ^ S := dvd_pow_self 2 (by omega)
    have h23 : (2 : ℤ) ∣ (3 : ℤ) ^ k := by
      have : (3 : ℤ) ^ k = (2 : ℤ) ^ S - ((2 : ℤ) ^ S - 3 ^ k) := by ring
      rw [this]; exact dvd_sub h2S h2
    have hodd : Odd ((3 : ℤ) ^ k) := Odd.pow (by decide)
    rcases h23 with ⟨t, ht⟩; rcases hodd with ⟨m, hm⟩; omega
  have h3ndvd : ¬ (3 : ℤ) ∣ (2 : ℤ) ^ S - 3 ^ k := by
    intro h3
    have h3k : (3 : ℤ) ∣ (3 : ℤ) ^ k := dvd_pow_self 3 (by omega)
    have h32 : (3 : ℤ) ∣ (2 : ℤ) ^ S := by
      have : (2 : ℤ) ^ S = ((2 : ℤ) ^ S - 3 ^ k) + (3 : ℤ) ^ k := by ring
      rw [this]; exact dvd_add h3 h3k
    have hN : 3 ∣ 2 ^ S := by
      have := Int.natCast_dvd.mp h32; simpa using this
    have := Nat.prime_three.dvd_of_dvd_pow hN; omega
  have hc2 : Nat.Coprime ((2 : ℤ) ^ S - 3 ^ k).natAbs 2 :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr fun h => h2ndvd (Int.natCast_dvd.mpr h)).symm
  have hc3 : Nat.Coprime ((2 : ℤ) ^ S - 3 ^ k).natAbs 3 :=
    (Nat.prime_three.coprime_iff_not_dvd.mpr fun h => h3ndvd (Int.natCast_dvd.mpr h)).symm
  exact hc2.mul_right hc3

/-! ### Three Universal Elementary Engines (Mod `8`, Difference of Squares, & Fermat Primes `5, 17, 257`) -/

private lemma three_pow_mod_eight (k : ℕ) :
    (3 : ℤ) ^ k % 8 = 1 ∨ (3 : ℤ) ^ k % 8 = 3 := by
  induction k with
  | zero => left; decide
  | succ k ih =>
    rw [pow_succ, Int.mul_emod]
    rcases ih with h | h <;> rw [h] <;> decide

/-- **Engine 1 (Mod-`8` Exclusion)**: whenever `D % 8 ∈ {1, 3}`, `(2 : ℤ)^S - 3^k = D` forces `S < 3`. -/
private lemma s_lt_three_of_mod_eight {S k : ℕ} {D : ℤ}
    (heq : (2 : ℤ) ^ S - 3 ^ k = D) (hD : D % 8 = 1 ∨ D % 8 = 3) :
    S < 3 := by
  by_contra hge
  have hS3 : 3 ≤ S := by omega
  have h8_dvd : (8 : ℤ) ∣ (2 : ℤ) ^ S := by
    have hnat : 2 ^ 3 ∣ 2 ^ S := Nat.pow_dvd_pow 2 hS3
    have := Int.ofNat_dvd.mpr hnat
    simpa using this
  have hmod2 : (2 : ℤ) ^ S % 8 = 0 := Int.emod_eq_zero_of_dvd h8_dvd
  have hmodD : D % 8 = ((2 : ℤ) ^ S % 8 - (3 : ℤ) ^ k % 8) % 8 := by
    rw [← heq, Int.sub_emod]
  rw [hmod2] at hmodD
  rcases three_pow_mod_eight k with h3 | h3 <;> rw [h3] at hmodD <;> omega

private lemma even_of_two_pow_mod_three {S : ℕ} (h : (2 : ℤ) ^ S % 3 = 1) : Even S := by
  rcases Nat.even_or_odd S with hev | ⟨t, rfl⟩
  · exact hev
  · exfalso
    have hpow : (2 : ℤ) ^ (2 * t + 1) % 3 = 2 := by
      clear h
      induction t with
      | zero => decide
      | succ t ih =>
        rw [show 2 * (t + 1) + 1 = (2 * t + 1) + 2 by omega, pow_add, Int.mul_emod, ih]
        decide
    rw [hpow] at h; omega

private lemma even_of_three_pow_mod_four {k : ℕ} (h : (3 : ℤ) ^ k % 4 = 1) : Even k := by
  rcases Nat.even_or_odd k with hev | ⟨t, rfl⟩
  · exact hev
  · exfalso
    have hpow : (3 : ℤ) ^ (2 * t + 1) % 4 = 3 := by
      clear h
      induction t with
      | zero => decide
      | succ t ih =>
        rw [show 2 * (t + 1) + 1 = (2 * t + 1) + 2 by omega, pow_add, Int.mul_emod, ih]
        decide
    rw [hpow] at h; omega

/-- **Engine 2 (Difference-of-Squares Prime Factorization)**:
whenever `D % 3 = 1`, `(-D) % 4 = 1`, and `D.natAbs` is prime, every solution `(S, k)` with
`S ≥ 2, k ≥ 1` has `S = 2a`, `k = 2b`, `2^a + 3^b = D.natAbs`, and `|(2 : ℤ)^a - 3^b| = 1`. -/
private lemma diff_sq_prime_of_mod_twelve {S k : ℕ} {D : ℤ}
    (hS : 2 ≤ S) (hk : 1 ≤ k) (heq : (2 : ℤ) ^ S - 3 ^ k = D)
    (hD3 : D % 3 = 1) (hD4 : (-D) % 4 = 1) (hprime : Nat.Prime D.natAbs) :
    ∃ a b : ℕ, S = 2 * a ∧ k = 2 * b ∧ 1 ≤ a ∧ 1 ≤ b ∧
      2 ^ a + 3 ^ b = D.natAbs ∧ |(2 : ℤ) ^ a - 3 ^ b| = 1 := by
  have h2S_mod3 : (2 : ℤ) ^ S % 3 = 1 := by
    have h3k : (3 : ℤ) ∣ (3 : ℤ) ^ k := dvd_pow_self 3 (by omega)
    have hsub : (2 : ℤ) ^ S = D + (3 : ℤ) ^ k := by omega
    rw [hsub, Int.add_emod, Int.emod_eq_zero_of_dvd h3k, add_zero, Int.emod_emod, hD3]
  have h3k_mod4 : (3 : ℤ) ^ k % 4 = 1 := by
    have h4S : (4 : ℤ) ∣ (2 : ℤ) ^ S := by
      have := Int.ofNat_dvd.mpr (Nat.pow_dvd_pow 2 hS); simpa using this
    have hsub : (3 : ℤ) ^ k = (2 : ℤ) ^ S + (-D) := by omega
    rw [hsub, Int.add_emod, Int.emod_eq_zero_of_dvd h4S, zero_add, Int.emod_emod, hD4]
  rcases even_of_two_pow_mod_three h2S_mod3 with ⟨a, ha⟩
  rcases even_of_three_pow_mod_four h3k_mod4 with ⟨b, hb⟩
  have hS_eq : S = 2 * a := by omega
  have hk_eq : k = 2 * b := by omega
  have ha1 : 1 ≤ a := by omega
  have hb1 : 1 ≤ b := by omega
  have hfactZ : ((2 : ℤ) ^ a - 3 ^ b) * ((2 : ℤ) ^ a + 3 ^ b) = D := by
    rw [← heq, hS_eq, hk_eq]; ring
  have hfactN : ((2 : ℤ) ^ a - 3 ^ b).natAbs * (2 ^ a + 3 ^ b) = D.natAbs := by
    have h := congrArg Int.natAbs hfactZ
    rw [Int.natAbs_mul] at h
    have hpos : ((2 : ℤ) ^ a + 3 ^ b).natAbs = 2 ^ a + 3 ^ b := by
      have : (2 : ℤ) ^ a + 3 ^ b = ((2 ^ a + 3 ^ b : ℕ) : ℤ) := by push_cast; rfl
      rw [this, Int.natAbs_natCast]
    rwa [hpos] at h
  have hsum_gt1 : 1 < 2 ^ a + 3 ^ b := by
    have h2 : 2 ≤ 2 ^ a := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) ha1)
    have h3 : 3 ≤ 3 ^ b := le_trans (by decide : 3 ≤ 3 ^ 1) (Nat.pow_le_pow_right (by decide) hb1)
    omega
  have hsum_dvd : (2 ^ a + 3 ^ b) ∣ D.natAbs := ⟨((2 : ℤ) ^ a - 3 ^ b).natAbs, by linarith⟩
  have hsum_eq : 2 ^ a + 3 ^ b = D.natAbs :=
    (hprime.eq_one_or_self_of_dvd _ hsum_dvd).resolve_left (by omega)
  have hdiff_nat : ((2 : ℤ) ^ a - 3 ^ b).natAbs = 1 := by
    rw [hsum_eq] at hfactN
    have hdp : 0 < D.natAbs := hprime.pos
    nlinarith
  have hdiff_abs : |(2 : ℤ) ^ a - 3 ^ b| = 1 := by
    rw [← Int.natCast_natAbs, hdiff_nat]; rfl
  exact ⟨a, b, hS_eq, hk_eq, ha1, hb1, hsum_eq, hdiff_abs⟩

private lemma zmod_pow_eq_powMod (a n m : ℕ) :
    ((a : ZMod m) ^ n) = ((powMod a n m : ℕ) : ZMod m) := by
  rw [powMod_eq_mod, ← Nat.cast_pow, ZMod.natCast_mod]

/-- **Engine 3 (Universal Fermat-Prime Modular Covering)**:
for any `D : ℤ`, cutoff `S0`, period `per ≥ 1`, unique residue `r < per`, modulus `q`, and
exponent `e2` satisfying:
- `3^per ≡ 1 (mod 2^S0)` and `3^per ≡ 1 (mod q)`,
- `r` is the UNIQUE residue in `Fin per` with `3^r + D ≡ 0 (mod 2^S0)`,
- `2^e2 ≡ 1 (mod q)` while `(3^r + D)^e2 ≢ 1 (mod q)`,
every solution `(S, k)` of `(2 : ℤ)^S - 3^k = D` satisfies **`S < S0`**! -/
private lemma s_lt_of_fermat_covering {S k S0 per r q e2 : ℕ} {D : ℤ}
    (hper : 0 < per) (hq : 0 < q)
    (heq : (2 : ℤ) ^ S - 3 ^ k = D)
    (h3_2S0 : powMod 3 per (2 ^ S0) = 1 % (2 ^ S0))
    (huniq : ∀ j : Fin per,
      ((powMod 3 j.val (2 ^ S0) : ℤ) + D) % (2 ^ S0 : ℤ) = 0 → j.val = r)
    (h3_q : powMod 3 per q = 1 % q)
    (h2_q : powMod 2 e2 q = 1 % q)
    (hobs : powMod ((((powMod 3 r q : ℤ) + D) % (q : ℤ)).toNat) e2 q ≠ 1 % q) :
    S < S0 := by
  by_contra hge
  have hS0 : S0 ≤ S := by omega
  have h3_pow_2S0 : (3 : ZMod (2 ^ S0)) ^ per = 1 := by
    have h := zmod_pow_eq_powMod 3 per (2 ^ S0)
    rw [h3_2S0, ZMod.natCast_mod, Nat.cast_one] at h
    simpa only [Nat.cast_ofNat] using h
  have h3_pow_q : (3 : ZMod q) ^ per = 1 := by
    have h := zmod_pow_eq_powMod 3 per q
    rw [h3_q, ZMod.natCast_mod, Nat.cast_one] at h
    simpa only [Nat.cast_ofNat] using h
  have h2_pow_q : (2 : ZMod q) ^ e2 = 1 := by
    have h := zmod_pow_eq_powMod 2 e2 q
    rw [h2_q, ZMod.natCast_mod, Nat.cast_one] at h
    simpa only [Nat.cast_ofNat] using h
  have hdiv_k : k = per * (k / per) + k % per := (Nat.div_add_mod k per).symm
  have h3k_2S0 : (3 : ZMod (2 ^ S0)) ^ k = (3 : ZMod (2 ^ S0)) ^ (k % per) := by
    conv_lhs => rw [hdiv_k, pow_add, pow_mul, h3_pow_2S0, one_pow, one_mul]
  have h2S_zero : (2 : ZMod (2 ^ S0)) ^ S = 0 := by
    have hdvd : 2 ^ S0 ∣ 2 ^ S := Nat.pow_dvd_pow 2 hS0
    have hz := (ZMod.natCast_eq_zero_iff (2 ^ S) (2 ^ S0)).mpr hdvd
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using hz
  have hcong_2S0 : (3 : ZMod (2 ^ S0)) ^ (k % per) + (D : ZMod (2 ^ S0)) = 0 := by
    have hZ : ((3 : ℤ) ^ k + D) = (2 : ℤ) ^ S := by omega
    have hzm := congrArg (Int.cast (R := ZMod (2 ^ S0))) hZ
    push_cast at hzm
    rw [h3k_2S0, h2S_zero] at hzm
    exact hzm
  have hk_rem : k % per = r := by
    apply huniq ⟨k % per, Nat.mod_lt k hper⟩
    have hzm : (((powMod 3 (k % per) (2 ^ S0) : ℤ) + D : ℤ) : ZMod (2 ^ S0)) = 0 := by
      push_cast
      have hpm : ((powMod 3 (k % per) (2 ^ S0) : ℕ) : ZMod (2 ^ S0)) = (3 : ZMod (2 ^ S0)) ^ (k % per) := by
        simpa only [Nat.cast_ofNat] using (zmod_pow_eq_powMod 3 (k % per) (2 ^ S0)).symm
      rw [hpm]
      exact hcong_2S0
    have hdvd : ((2 ^ S0 : ℕ) : ℤ) ∣ ((powMod 3 (k % per) (2 ^ S0) : ℤ) + D) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hzm
    simpa using Int.emod_eq_zero_of_dvd hdvd
  have h3k_q : (3 : ZMod q) ^ k = ((powMod 3 r q : ℕ) : ZMod q) := by
    conv_lhs => rw [hdiv_k, pow_add, pow_mul, h3_pow_q, one_pow, one_mul, hk_rem]
    simpa only [Nat.cast_ofNat] using zmod_pow_eq_powMod 3 r q
  have h2S_q : (2 : ZMod q) ^ S = ((powMod 3 r q : ℕ) : ZMod q) + (D : ZMod q) := by
    have hZ : (2 : ℤ) ^ S = (3 : ℤ) ^ k + D := by omega
    have hzm := congrArg (Int.cast (R := ZMod q)) hZ
    push_cast at hzm
    rwa [h3k_q] at hzm
  set c : ℕ := (((powMod 3 r q : ℤ) + D) % (q : ℤ)).toNat
  have hc_nonneg : 0 ≤ ((powMod 3 r q : ℤ) + D) % (q : ℤ) :=
    Int.emod_nonneg _ (Int.natCast_ne_zero.mpr hq.ne')
  have hc_cast : (c : ZMod q) = ((powMod 3 r q : ℕ) : ZMod q) + (D : ZMod q) := by
    have hZ : (c : ℤ) = ((powMod 3 r q : ℤ) + D) % (q : ℤ) := Int.toNat_of_nonneg hc_nonneg
    have hzm := congrArg (Int.cast (R := ZMod q)) hZ
    rw [ZMod.intCast_mod] at hzm
    simpa using hzm
  have hc_pow : (c : ZMod q) ^ e2 = 1 := by
    rw [hc_cast, ← h2S_q, ← pow_mul, mul_comm S e2, pow_mul, h2_pow_q, one_pow]
  have hpm_eq : ((powMod c e2 q : ℕ) : ZMod q) = ((1 % q : ℕ) : ZMod q) := by
    rw [← zmod_pow_eq_powMod, hc_pow, ZMod.natCast_mod, Nat.cast_one]
  have hmod_eq : powMod c e2 q % q = (1 % q) % q :=
    (ZMod.natCast_eq_natCast_iff' _ _ q).mp hpm_eq
  rw [powMod_eq_mod, Nat.mod_mod, Nat.mod_mod] at hmod_eq
  rw [powMod_eq_mod] at hobs
  exact hobs hmod_eq

private def checkRangePow2 (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, lo => f lo
  | k + 1, lo => checkRangePow2 f k lo && checkRangePow2 f k (lo + 2 ^ k)

private lemma checkRangePow2_sound {f : ℕ → Bool} {k lo : ℕ}
    (h : checkRangePow2 f k lo = true) :
    ∀ j : ℕ, j < 2 ^ k → f (lo + j) = true := by
  induction k generalizing lo with
  | zero =>
    intro j hj
    have hj0 : j = 0 := by omega
    subst hj0; simpa [checkRangePow2] using h
  | succ k ih =>
    simp only [checkRangePow2, Bool.and_eq_true] at h
    intro j hj
    by_cases hlt : j < 2 ^ k
    · exact ih h.1 j hlt
    · have hj' : j - 2 ^ k < 2 ^ k := by rw [pow_succ'] at hj; omega
      have := ih h.2 (j - 2 ^ k) hj'
      rwa [add_assoc, Nat.add_sub_cancel' (by omega : 2 ^ k ≤ j)] at this

private lemma a_lt_of_two_pow_add_eq {a b N A : ℕ} (hsum : 2 ^ a + 3 ^ b = N) (hN : N < 2 ^ A) :
    a < A := by
  by_contra hge
  have h1 : 2 ^ A ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) (by omega)
  exact not_le_of_gt hN (hsum ▸ le_trans h1 (Nat.le_add_right _ _))

private lemma b_lt_of_two_pow_add_eq {a b N B : ℕ} (hsum : 2 ^ a + 3 ^ b = N) (hN : N < 3 ^ B) :
    b < B := by
  by_contra hge
  have h1 : 3 ^ B ≤ 3 ^ b := Nat.pow_le_pow_right (by decide) (by omega)
  exact not_le_of_gt hN (hsum ▸ le_trans h1 (Nat.le_add_left _ _))

private lemma check_small_box (P : ℕ → ℕ → Prop) [∀ a b, Decidable (P a b)]
    {S k S0 K0 : ℕ} {D : ℤ}
    (hS1 : 1 ≤ S) (hk1 : 1 ≤ k) (hS : S < S0) (hk : k < K0) (heq : (2 : ℤ) ^ S - 3 ^ k = D)
    (hchk : ∀ a : Fin S0, ∀ b : Fin K0, 1 ≤ a.val → 1 ≤ b.val →
      (2 : ℤ) ^ a.val - 3 ^ b.val = D → P a.val b.val) :
    P S k :=
  hchk ⟨S, hS⟩ ⟨k, hk⟩ hS1 hk1 heq

private lemma k_lt_of_two_pow_sub_eq {S k S0 K0 : ℕ} {D : ℤ}
    (hS : S < S0) (heq : (2 : ℤ) ^ S - 3 ^ k = D)
    (hbound : (2 : ℤ) ^ S0 - D ≤ (3 : ℤ) ^ K0) :
    k < K0 := by
  by_contra hge
  have hk_ge : K0 ≤ k := by omega
  have h2lt : (2 : ℤ) ^ S < (2 : ℤ) ^ S0 := by
    have : 2 ^ S < 2 ^ S0 := Nat.pow_lt_pow_right (by decide) hS
    exact_mod_cast this
  have h3le : (3 : ℤ) ^ K0 ≤ (3 : ℤ) ^ k := by
    have : 3 ^ K0 ≤ 3 ^ k := Nat.pow_le_pow_right (by decide) hk_ge
    exact_mod_cast this
  omega

/-! ### Levi ben Gerson's Theorem (1343) & Unit-Denominator Rational-Cycle Rigidity -/

/-- **Theorem 3.1a (`levi_ben_gerson_pos`) — Levi ben Gerson (1343), Positive Case**:
for `S, k ≥ 1`, `(2 : ℤ)^S - 3^k = 1 ↔ S = 2 ∧ k = 1`. -/
theorem levi_ben_gerson_pos {S k : ℕ} (hS : 1 ≤ S) (hk : 1 ≤ k) :
    (2 : ℤ) ^ S - 3 ^ k = 1 ↔ S = 2 ∧ k = 1 := by
  constructor
  · intro heq
    have hSlt : S < 3 := s_lt_three_of_mod_eight heq (Or.inl (by decide))
    have hklt : k < 2 := k_lt_of_two_pow_sub_eq hSlt heq (by decide)
    exact check_small_box (fun a b => a = 2 ∧ b = 1) hS hk hSlt hklt heq (by decide)
  · rintro ⟨rfl, rfl⟩; decide

/-- **Theorem 3.1b (`levi_ben_gerson_neg`) — Levi ben Gerson (1343), Negative Case**:
for `S, k ≥ 1`, `(3 : ℤ)^k - 2^S = 1 ↔ (S = 1 ∧ k = 1) ∨ (S = 3 ∧ k = 2)`. -/
theorem levi_ben_gerson_neg {S k : ℕ} (hS : 1 ≤ S) (hk : 1 ≤ k) :
    (3 : ℤ) ^ k - 2 ^ S = 1 ↔ (S = 1 ∧ k = 1) ∨ (S = 3 ∧ k = 2) := by
  constructor
  · intro heq0
    have heq : (2 : ℤ) ^ S - 3 ^ k = -1 := by omega
    have hSlt : S < 4 := s_lt_of_fermat_covering (S0 := 4) (per := 4) (r := 0) (q := 5) (e2 := 4)
      (by decide) (by decide) heq (by decide) (by decide) (by decide) (by decide) (by decide)
    have hklt : k < 3 := k_lt_of_two_pow_sub_eq hSlt heq (by decide)
    exact check_small_box (fun a b => (a = 1 ∧ b = 1) ∨ (a = 3 ∧ b = 2)) hS hk hSlt hklt heq (by decide)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide

/-- **Unit-Denominator Rational-Cycle Rigidity** (bridging `Collatz.RationalCyclesAndLagarias1990`):
among all binary parity words `w : Fin S → Bool` with `1 ≤ S` and `1 ≤ bsWordWeight w`:
- Raw denominator `2^S - 3^k = 1` occurs ONLY at `(S, k) = (2, 1)`, yielding ONLY the trivial
  cycle `{1, 2}` (`bsRat w = 1 ∨ bsRat w = 2`).
- Raw denominator `2^S - 3^k = -1` occurs ONLY at `(S, k) = (1, 1)` (the fixed point `bsRat w = -1`)
  and `(S, k) = (3, 2)` (the cycle `{-5, -7, -10}`). -/
theorem unit_denom_rational_cycle_rigidity {S : ℕ} (hS : 1 ≤ S) (w : Fin S → Bool)
    (hk : 1 ≤ bsWordWeight w) :
    ((2 : ℤ) ^ S - (3 : ℤ) ^ (bsWordWeight w) = 1 →
      S = 2 ∧ bsWordWeight w = 1 ∧ (bsRat w = 1 ∨ bsRat w = 2)) ∧
    ((2 : ℤ) ^ S - (3 : ℤ) ^ (bsWordWeight w) = -1 →
      (S = 1 ∧ bsWordWeight w = 1 ∧ bsRat w = -1) ∨
      (S = 3 ∧ bsWordWeight w = 2 ∧ (bsRat w = -5 ∨ bsRat w = -7 ∨ bsRat w = -10))) := by
  constructor
  · intro hpos
    rcases (levi_ben_gerson_pos hS hk).mp hpos with ⟨rfl, hwt⟩
    refine ⟨rfl, hwt, ?_⟩
    have hnum : bsNum w = 1 ∨ bsNum w = 2 := by
      have hchk : ∀ v : Fin 2 → Bool, bsWordWeight v = 1 → bsNum v = 1 ∨ bsNum v = 2 := by decide
      exact hchk w hwt
    unfold bsRat
    rw [hwt]
    rcases hnum with h1 | h2
    · left; rw [h1]; norm_num
    · right; rw [h2]; norm_num
  · intro hneg
    have hneg' : (3 : ℤ) ^ (bsWordWeight w) - 2 ^ S = 1 := by omega
    rcases (levi_ben_gerson_neg hS hk).mp hneg' with ⟨rfl, hwt⟩ | ⟨rfl, hwt⟩
    · left
      refine ⟨rfl, hwt, ?_⟩
      have hnum : bsNum w = 1 := by
        have hchk : ∀ v : Fin 1 → Bool, bsWordWeight v = 1 → bsNum v = 1 := by decide
        exact hchk w hwt
      unfold bsRat; rw [hwt, hnum]; norm_num
    · right
      refine ⟨rfl, hwt, ?_⟩
      have hnum : bsNum w = 5 ∨ bsNum w = 7 ∨ bsNum w = 10 := by
        have hchk : ∀ v : Fin 3 → Bool, bsWordWeight v = 2 →
            bsNum v = 5 ∨ bsNum v = 7 ∨ bsNum v = 10 := by decide
        exact hchk w hwt
      unfold bsRat; rw [hwt]
      rcases hnum with h5 | h7 | h10
      · left; rw [h5]; norm_num
      · right; left; rw [h7]; norm_num
      · right; right; rw [h10]; norm_num

/-! ### Complete Elementary Classification of All 16 Equations `2^S - 3^k = ±d` (`d ∈ {1, 5, 7, 11, 13, 17, 19, 23}`) -/

theorem sunit_eq_pos_1 {S k : ℕ} (hS : 1 ≤ S) (hk : 1 ≤ k) :
    (2 : ℤ) ^ S - 3 ^ k = 1 ↔ S = 2 ∧ k = 1 :=
  levi_ben_gerson_pos hS hk

theorem sunit_eq_neg_1 {S k : ℕ} (hS : 1 ≤ S) (hk : 1 ≤ k) :
    (2 : ℤ) ^ S - 3 ^ k = -1 ↔ (S = 1 ∧ k = 1) ∨ (S = 3 ∧ k = 2) := by
  rw [show ((2 : ℤ) ^ S - 3 ^ k = -1) ↔ ((3 : ℤ) ^ k - 2 ^ S = 1) by omega]
  exact levi_ben_gerson_neg hS hk

theorem sunit_eq_pos_5 {S k : ℕ} (hS : 1 ≤ S) (hk : 1 ≤ k) :
    (2 : ℤ) ^ S - 3 ^ k = 5 ↔ (S = 3 ∧ k = 1) ∨ (S = 5 ∧ k = 3) := by
  constructor
  · intro heq
    have hSlt : S < 6 := s_lt_of_fermat_covering (S0 := 6) (per := 16) (r := 11) (q := 17) (e2 := 8)
      (by decide) (by decide) heq (by decide) (by decide) (by decide) (by decide) (by decide)
    have hklt : k < 4 := k_lt_of_two_pow_sub_eq hSlt heq (by decide)
    exact check_small_box (fun a b => (a = 3 ∧ b = 1) ∨ (a = 5 ∧ b = 3)) hS hk hSlt hklt heq (by decide)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide

theorem sunit_eq_neg_5 {S k : ℕ} (hS : 1 ≤ S) (hk : 1 ≤ k) :
    (2 : ℤ) ^ S - 3 ^ k = -5 ↔ S = 2 ∧ k = 2 := by
  constructor
  · intro heq
    by_cases hS1 : S = 1
    · subst hS1
      have hklt : k < 3 := k_lt_of_two_pow_sub_eq (S0 := 2) (by decide) heq (by decide)
      exact check_small_box (fun a b => a = 2 ∧ b = 2) (S0 := 2) (by decide) hk (by decide) hklt heq (by decide)
    · rcases diff_sq_prime_of_mod_twelve (by omega) hk heq (by decide) (by decide) (by norm_num) with
        ⟨a, b, rfl, rfl, ha1, hb1, hsum, _⟩
      norm_num at hsum
      have ha3 : a < 3 := a_lt_of_two_pow_add_eq hsum (by decide)
      have hb2 : b < 2 := b_lt_of_two_pow_add_eq hsum (by decide)
      interval_cases a <;> interval_cases b <;> omega
  · rintro ⟨rfl, rfl⟩; decide

theorem sunit_eq_pos_7 {S k : ℕ} (hS : 1 ≤ S) (hk : 1 ≤ k) :
    (2 : ℤ) ^ S - 3 ^ k = 7 ↔ S = 4 ∧ k = 2 := by
  constructor
  · intro heq
    by_cases hS1 : S = 1
    · subst hS1
      have : (3 : ℤ) ^ k ≥ 3 := by
        have := Nat.pow_le_pow_right (by decide : 0 < 3) hk; exact_mod_cast this
      omega
    · rcases diff_sq_prime_of_mod_twelve (by omega) hk heq (by decide) (by decide) (by norm_num) with
        ⟨a, b, rfl, rfl, ha1, hb1, hsum, _⟩
      norm_num at hsum
      have ha3 : a < 3 := a_lt_of_two_pow_add_eq hsum (by decide)
      have hb2 : b < 2 := b_lt_of_two_pow_add_eq hsum (by decide)
      interval_cases a <;> interval_cases b <;> omega
  · rintro ⟨rfl, rfl⟩; decide

theorem sunit_eq_neg_7 {S k : ℕ} (hS : 1 ≤ S) (hk : 1 ≤ k) :
    (2 : ℤ) ^ S - 3 ^ k = -7 ↔ S = 1 ∧ k = 2 := by
  constructor
  · intro heq
    have hSlt : S < 3 := s_lt_three_of_mod_eight heq (Or.inl (by decide))
    have hklt : k < 3 := k_lt_of_two_pow_sub_eq hSlt heq (by decide)
    exact check_small_box (fun a b => a = 1 ∧ b = 2) hS hk hSlt hklt heq (by decide)
  · rintro ⟨rfl, rfl⟩; decide

theorem sunit_eq_pos_11 {S k : ℕ} (hS : 1 ≤ S) (hk : 1 ≤ k) :
    (2 : ℤ) ^ S - 3 ^ k ≠ 11 := by
  intro heq
  have hSlt : S < 3 := s_lt_three_of_mod_eight heq (Or.inr (by decide))
  have hklt : k < 2 := k_lt_of_two_pow_sub_eq hSlt heq (by decide)
  exact check_small_box (fun _ _ => False) hS hk hSlt hklt heq (by decide)

theorem sunit_eq_neg_11 {S k : ℕ} (hS : 1 ≤ S) (hk : 1 ≤ k) :
    (2 : ℤ) ^ S - 3 ^ k = -11 ↔ S = 4 ∧ k = 3 := by
  constructor
  · intro heq
    have hSlt : S < 6 := s_lt_of_fermat_covering (S0 := 6) (per := 16) (r := 7) (q := 17) (e2 := 8)
      (by decide) (by decide) heq (by decide) (by decide) (by decide) (by decide) (by decide)
    have hklt : k < 4 := k_lt_of_two_pow_sub_eq hSlt heq (by decide)
    exact check_small_box (fun a b => a = 4 ∧ b = 3) hS hk hSlt hklt heq (by decide)
  · rintro ⟨rfl, rfl⟩; decide

theorem sunit_eq_pos_13 {S k : ℕ} (hS : 1 ≤ S) (hk : 1 ≤ k) :
    (2 : ℤ) ^ S - 3 ^ k = 13 ↔ (S = 4 ∧ k = 1) ∨ (S = 8 ∧ k = 5) := by
  constructor
  · intro heq
    have huniq13 : ∀ j : Fin 256,
        ((powMod 3 j.val (2 ^ 10) : ℤ) + 13) % (2 ^ 10 : ℤ) = 0 → j.val = 69 := by
      have hchk : checkRangePow2
          (fun j => decide ((powMod 3 j 1024 + 13) % 1024 = 0 → j = 69)) 8 0 = true := rfl
      intro j hj
      have hspec := checkRangePow2_sound hchk j.val j.isLt
      simp only [zero_add, decide_eq_true_eq] at hspec
      change ((powMod 3 j.val 1024 : ℤ) + 13) % 1024 = 0 at hj
      exact hspec (by omega)
    have hSlt : S < 10 := s_lt_of_fermat_covering (S0 := 10) (per := 256) (r := 69) (q := 257) (e2 := 16)
      (by decide) (by decide) heq (by decide) huniq13 (by decide) (by decide) (by decide)
    have hklt : k < 7 := k_lt_of_two_pow_sub_eq hSlt heq (by decide)
    exact check_small_box (fun a b => (a = 4 ∧ b = 1) ∨ (a = 8 ∧ b = 5)) hS hk hSlt hklt heq (by decide)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide

theorem sunit_eq_neg_13 {S k : ℕ} (hS : 1 ≤ S) (hk : 1 ≤ k) :
    (2 : ℤ) ^ S - 3 ^ k ≠ -13 := by
  intro heq
  have hSlt : S < 3 := s_lt_three_of_mod_eight heq (Or.inr (by decide))
  have hklt : k < 3 := k_lt_of_two_pow_sub_eq hSlt heq (by decide)
  exact check_small_box (fun _ _ => False) hS hk hSlt hklt heq (by decide)

theorem sunit_eq_pos_17 {S k : ℕ} (hS : 1 ≤ S) (hk : 1 ≤ k) :
    (2 : ℤ) ^ S - 3 ^ k ≠ 17 := by
  intro heq
  have hSlt : S < 3 := s_lt_three_of_mod_eight heq (Or.inl (by decide))
  have hklt : k < 2 := k_lt_of_two_pow_sub_eq hSlt heq (by decide)
  exact check_small_box (fun _ _ => False) hS hk hSlt hklt heq (by decide)

theorem sunit_eq_neg_17 {S k : ℕ} (hS : 1 ≤ S) (hk : 1 ≤ k) :
    (2 : ℤ) ^ S - 3 ^ k = -17 ↔ S = 6 ∧ k = 4 := by
  constructor
  · intro heq
    by_cases hS1 : S = 1
    · subst hS1
      have hklt : k < 3 := k_lt_of_two_pow_sub_eq (S0 := 2) (by decide) heq (by decide)
      exact check_small_box (fun a b => a = 6 ∧ b = 4) (S0 := 2) (by decide) hk (by decide) hklt heq (by decide)
    · rcases diff_sq_prime_of_mod_twelve (by omega) hk heq (by decide) (by decide) (by norm_num) with
        ⟨a, b, rfl, rfl, ha1, hb1, hsum, _⟩
      norm_num at hsum
      have ha5 : a < 5 := a_lt_of_two_pow_add_eq hsum (by decide)
      have hb3 : b < 3 := b_lt_of_two_pow_add_eq hsum (by decide)
      interval_cases a <;> interval_cases b <;> omega
  · rintro ⟨rfl, rfl⟩; decide

theorem sunit_eq_pos_19 {S k : ℕ} (hS : 1 ≤ S) (hk : 1 ≤ k) :
    (2 : ℤ) ^ S - 3 ^ k ≠ 19 := by
  intro heq
  by_cases hS1 : S = 1
  · subst hS1
    have : (3 : ℤ) ^ k ≥ 3 := by
      have := Nat.pow_le_pow_right (by decide : 0 < 3) hk; exact_mod_cast this
    omega
  · rcases diff_sq_prime_of_mod_twelve (by omega) hk heq (by decide) (by decide) (by norm_num) with
      ⟨a, b, rfl, rfl, ha1, hb1, hsum, _⟩
    norm_num at hsum
    have ha5 : a < 5 := a_lt_of_two_pow_add_eq hsum (by decide)
    have hb3 : b < 3 := b_lt_of_two_pow_add_eq hsum (by decide)
    interval_cases a <;> interval_cases b <;> omega

theorem sunit_eq_neg_19 {S k : ℕ} (hS : 1 ≤ S) (hk : 1 ≤ k) :
    (2 : ℤ) ^ S - 3 ^ k = -19 ↔ S = 3 ∧ k = 3 := by
  constructor
  · intro heq
    have hSlt : S < 6 := s_lt_of_fermat_covering (S0 := 6) (per := 16) (r := 13) (q := 17) (e2 := 8)
      (by decide) (by decide) heq (by decide) (by decide) (by decide) (by decide) (by decide)
    have hklt : k < 5 := k_lt_of_two_pow_sub_eq hSlt heq (by decide)
    exact check_small_box (fun a b => a = 3 ∧ b = 3) hS hk hSlt hklt heq (by decide)
  · rintro ⟨rfl, rfl⟩; decide

theorem sunit_eq_pos_23 {S k : ℕ} (hS : 1 ≤ S) (hk : 1 ≤ k) :
    (2 : ℤ) ^ S - 3 ^ k = 23 ↔ S = 5 ∧ k = 2 := by
  constructor
  · intro heq
    have hSlt : S < 6 := s_lt_of_fermat_covering (S0 := 6) (per := 16) (r := 10) (q := 17) (e2 := 8)
      (by decide) (by decide) heq (by decide) (by decide) (by decide) (by decide) (by decide)
    have hklt : k < 4 := k_lt_of_two_pow_sub_eq hSlt heq (by decide)
    exact check_small_box (fun a b => a = 5 ∧ b = 2) hS hk hSlt hklt heq (by decide)
  · rintro ⟨rfl, rfl⟩; decide

theorem sunit_eq_neg_23 {S k : ℕ} (hS : 1 ≤ S) (hk : 1 ≤ k) :
    (2 : ℤ) ^ S - 3 ^ k = -23 ↔ S = 2 ∧ k = 3 := by
  constructor
  · intro heq
    have hSlt : S < 3 := s_lt_three_of_mod_eight heq (Or.inl (by decide))
    have hklt : k < 4 := k_lt_of_two_pow_sub_eq hSlt heq (by decide)
    exact check_small_box (fun a b => a = 2 ∧ b = 3) hS hk hSlt hklt heq (by decide)
  · rintro ⟨rfl, rfl⟩; decide

/-! ### Master `S`-Unit Gap Theorem (`|2^S - 3^k| ≥ 25`) & Rational-Cycle Denominator Consequence -/

/-- Exact complete 15-element list of all `(S, k)` with `S, k ≥ 1` and `|(2 : ℤ)^S - 3^k| < 25`. -/
def sUnitGap25Solutions : Finset (ℕ × ℕ) :=
  {(1, 1), (1, 2), (2, 1), (2, 2), (2, 3), (3, 1), (3, 2), (3, 3),
   (4, 1), (4, 2), (4, 3), (5, 2), (5, 3), (6, 4), (8, 5)}

/-- **Complete Classification of `|(2 : ℤ)^S - 3^k| < 25`**:
for every `S, k ≥ 1`, `|(2 : ℤ)^S - 3^k| < 25` holds IF AND ONLY IF `(S, k) ∈ sUnitGap25Solutions`! -/
theorem two_pow_sub_three_pow_lt_25_iff {S k : ℕ} (hS : 1 ≤ S) (hk : 1 ≤ k) :
    |(2 : ℤ) ^ S - 3 ^ k| < 25 ↔ (S, k) ∈ sUnitGap25Solutions := by
  constructor
  · intro hlt
    set D : ℤ := (2 : ℤ) ^ S - 3 ^ k
    have hcop : Nat.Coprime D.natAbs 6 := two_pow_sub_three_pow_coprime_six hS hk
    have hD_lo : -24 ≤ D := by linarith [(abs_lt.mp hlt).1]
    have hD_hi : D ≤ 24 := by linarith [(abs_lt.mp hlt).2]
    have hcop_vals : D = -23 ∨ D = -19 ∨ D = -17 ∨ D = -13 ∨ D = -11 ∨ D = -7 ∨ D = -5 ∨ D = -1 ∨
        D = 1 ∨ D = 5 ∨ D = 7 ∨ D = 11 ∨ D = 13 ∨ D = 17 ∨ D = 19 ∨ D = 23 := by
      interval_cases D <;> first | exact absurd hcop (by decide) | decide
    rcases hcop_vals with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · rcases (sunit_eq_neg_23 hS hk).mp h with ⟨rfl, rfl⟩; decide
    · rcases (sunit_eq_neg_19 hS hk).mp h with ⟨rfl, rfl⟩; decide
    · rcases (sunit_eq_neg_17 hS hk).mp h with ⟨rfl, rfl⟩; decide
    · exact absurd h (sunit_eq_neg_13 hS hk)
    · rcases (sunit_eq_neg_11 hS hk).mp h with ⟨rfl, rfl⟩; decide
    · rcases (sunit_eq_neg_7 hS hk).mp h with ⟨rfl, rfl⟩; decide
    · rcases (sunit_eq_neg_5 hS hk).mp h with ⟨rfl, rfl⟩; decide
    · rcases (sunit_eq_neg_1 hS hk).mp h with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide
    · rcases (sunit_eq_pos_1 hS hk).mp h with ⟨rfl, rfl⟩; decide
    · rcases (sunit_eq_pos_5 hS hk).mp h with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide
    · rcases (sunit_eq_pos_7 hS hk).mp h with ⟨rfl, rfl⟩; decide
    · exact absurd h (sunit_eq_pos_11 hS hk)
    · rcases (sunit_eq_pos_13 hS hk).mp h with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide
    · exact absurd h (sunit_eq_pos_17 hS hk)
    · exact absurd h (sunit_eq_pos_19 hS hk)
    · rcases (sunit_eq_pos_23 hS hk).mp h with ⟨rfl, rfl⟩; decide
  · intro hmem
    simp only [sUnitGap25Solutions, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

/-- **Theorem 3.2 (`two_pow_sub_three_pow_ge_25`) — Master Elementary `S`-Unit Gap Theorem**:
every pair `(S, k) ≥ (1, 1)` outside the 15 explicit pairs in `sUnitGap25Solutions` satisfies
`25 ≤ |(2 : ℤ)^S - 3^k|`! -/
theorem two_pow_sub_three_pow_ge_25 {S k : ℕ} (hS : 1 ≤ S) (hk : 1 ≤ k)
    (hnot : (S, k) ∉ sUnitGap25Solutions) :
    25 ≤ |(2 : ℤ) ^ S - 3 ^ k| := by
  by_contra hlt
  exact hnot ((two_pow_sub_three_pow_lt_25_iff hS hk).mp (by omega))

/-- **Direct Rational-Cycle Raw-Denominator Classification (`bsRat_raw_denom_lt_25_iff`)**:
for every binary parity word `w : Fin S → Bool` (`S ≥ 1`, `bsWordWeight w ≥ 1`), the raw
Böhm–Sontacchi denominator `|(2 : ℤ)^S - 3^(bsWordWeight w)|` lies in `[1, 24]` IF AND ONLY IF
`(S, bsWordWeight w) ∈ sUnitGap25Solutions` (in particular every word with `S ≥ 9` or
`bsWordWeight w ≥ 6` has raw denominator `≥ 25`!). -/
theorem bsRat_raw_denom_lt_25_iff {S : ℕ} (hS : 1 ≤ S) (w : Fin S → Bool)
    (hk : 1 ≤ bsWordWeight w) :
    |(2 : ℤ) ^ S - (3 : ℤ) ^ (bsWordWeight w)| < 25 ↔
      (S, bsWordWeight w) ∈ sUnitGap25Solutions :=
  two_pow_sub_three_pow_lt_25_iff hS hk

theorem bsRat_raw_denom_ge_25_of_nine_le {S : ℕ} (hS : 9 ≤ S) (w : Fin S → Bool)
    (hk : 1 ≤ bsWordWeight w) :
    25 ≤ |(2 : ℤ) ^ S - (3 : ℤ) ^ (bsWordWeight w)| := by
  refine two_pow_sub_three_pow_ge_25 (by omega) hk ?_
  intro hmem
  simp only [sUnitGap25Solutions, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ |
    ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ |
    ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega

end LeviBenGersonAndSUnitGap25

/-!
## §4. Exact Modular Collatz Transfer Graph `Γ_m` on `ℤ/mℤ` (`Nat.Coprime m 6`)
-/

section ModularCollatzTransferGraph

theorem neZero_of_coprime_six {m : ℕ} (hm : Nat.Coprime m 6) : NeZero m :=
  ⟨fun h0 => by rw [h0] at hm; exact absurd hm (by decide)⟩

theorem isUnit_two_zmod_of_coprime_six {m : ℕ} (hm : Nat.Coprime m 6) :
    IsUnit (2 : ZMod m) := by
  have hcop2 : Nat.Coprime 2 m := (Nat.Coprime.coprime_dvd_right (by decide : 2 ∣ 6) hm).symm
  exact ⟨ZMod.unitOfCoprime 2 hcop2, rfl⟩

theorem isUnit_three_zmod_of_coprime_six {m : ℕ} (hm : Nat.Coprime m 6) :
    IsUnit (3 : ZMod m) := by
  have hcop3 : Nat.Coprime 3 m := (Nat.Coprime.coprime_dvd_right (by decide : 3 ∣ 6) hm).symm
  exact ⟨ZMod.unitOfCoprime 3 hcop3, rfl⟩

theorem two_mul_inv_zmod {m : ℕ} (hm : Nat.Coprime m 6) :
    (2 : ZMod m) * (2 : ZMod m)⁻¹ = 1 :=
  ZMod.mul_inv_of_unit 2 (isUnit_two_zmod_of_coprime_six hm)

theorem inv_mul_two_zmod {m : ℕ} (hm : Nat.Coprime m 6) :
    (2 : ZMod m)⁻¹ * (2 : ZMod m) = 1 := by
  rw [mul_comm]; exact two_mul_inv_zmod hm

theorem three_mul_inv_zmod {m : ℕ} (hm : Nat.Coprime m 6) :
    (3 : ZMod m) * (3 : ZMod m)⁻¹ = 1 :=
  ZMod.mul_inv_of_unit 3 (isUnit_three_zmod_of_coprime_six hm)

theorem inv_mul_three_zmod {m : ℕ} (hm : Nat.Coprime m 6) :
    (3 : ZMod m)⁻¹ * (3 : ZMod m) = 1 := by
  rw [mul_comm]; exact three_mul_inv_zmod hm

/-- Even-branch modular Collatz transition `x ↦ 2⁻¹ * x` on `ZMod m`. -/
def modStep0 (m : ℕ) (x : ZMod m) : ZMod m :=
  (2 : ZMod m)⁻¹ * x

/-- Odd-branch modular Collatz transition `x ↦ 2⁻¹ * (3 * x + 1)` on `ZMod m`. -/
def modStep1 (m : ℕ) (x : ZMod m) : ZMod m :=
  (2 : ZMod m)⁻¹ * (3 * x + 1)

/-- Labeled modular Collatz transition (`false ↦ modStep0`, `true ↦ modStep1`). -/
def modStep (m : ℕ) (b : Bool) (x : ZMod m) : ZMod m :=
  if b then modStep1 m x else modStep0 m x

/-- Exact permutation equivalence for `modStep0 m` when `Nat.Coprime m 6`. -/
def modStep0Equiv {m : ℕ} (hm : Nat.Coprime m 6) : Equiv.Perm (ZMod m) where
  toFun := modStep0 m
  invFun := fun y => 2 * y
  left_inv := fun x => by
    dsimp only [modStep0]
    rw [← mul_assoc, two_mul_inv_zmod hm, one_mul]
  right_inv := fun y => by
    dsimp only [modStep0]
    rw [← mul_assoc, inv_mul_two_zmod hm, one_mul]

/-- Exact permutation equivalence for `modStep1 m` when `Nat.Coprime m 6`. -/
def modStep1Equiv {m : ℕ} (hm : Nat.Coprime m 6) : Equiv.Perm (ZMod m) where
  toFun := modStep1 m
  invFun := fun y => (3 : ZMod m)⁻¹ * (2 * y - 1)
  left_inv := fun x => by
    dsimp only [modStep1]
    rw [← mul_assoc, two_mul_inv_zmod hm, one_mul, add_sub_cancel_right, ← mul_assoc,
        inv_mul_three_zmod hm, one_mul]
  right_inv := fun y => by
    dsimp only [modStep1]
    rw [← mul_assoc, three_mul_inv_zmod hm, one_mul, sub_add_cancel, ← mul_assoc,
        inv_mul_two_zmod hm, one_mul]

/-- Both modular Collatz transitions `modStep0 m` and `modStep1 m` are bijections on `ZMod m`. -/
theorem modStep0_bijective {m : ℕ} (hm : Nat.Coprime m 6) :
    Function.Bijective (modStep0 m) :=
  (modStep0Equiv hm).bijective

theorem modStep1_bijective {m : ℕ} (hm : Nat.Coprime m 6) :
    Function.Bijective (modStep1 m) :=
  (modStep1Equiv hm).bijective

theorem modStep_bijective {m : ℕ} (hm : Nat.Coprime m 6) (b : Bool) :
    Function.Bijective (modStep m b) := by
  cases b
  · exact modStep0_bijective hm
  · exact modStep1_bijective hm

/-- **Exact `2`-In-Regular & `2`-Out-Regular Degree Theorem (`modCollatzGraph_two_regular`)**:
in the labeled directed Collatz transfer graph `Γ_m` (vertex set `ZMod m`, labeled directed edges
`(b, x) : Bool × ZMod m` from `x` to `modStep m b x`), EVERY vertex has exact out-degree `2` AND
exact in-degree `2`! -/
theorem modCollatzGraph_two_regular {m : ℕ} (hm : Nat.Coprime m 6) :
    have : NeZero m := neZero_of_coprime_six hm
    (∀ x : ZMod m, ((Finset.univ : Finset (Bool × ZMod m)).filter (fun e => e.2 = x)).card = 2) ∧
    (∀ y : ZMod m, ((Finset.univ : Finset (Bool × ZMod m)).filter (fun e => modStep m e.1 e.2 = y)).card = 2) := by
  have : NeZero m := neZero_of_coprime_six hm
  constructor
  · intro x
    have hset : (Finset.univ : Finset (Bool × ZMod m)).filter (fun e => e.2 = x) =
        {(false, x), (true, x)} := by
      ext ⟨b, z⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq]
      cases b <;> simp
    have hne : ((false, x) : Bool × ZMod m) ≠ (true, x) := fun h =>
      Bool.false_ne_true (congrArg Prod.fst h)
    rw [hset, Finset.card_pair hne]
  · intro y
    have hset : (Finset.univ : Finset (Bool × ZMod m)).filter (fun e => modStep m e.1 e.2 = y) =
        {(false, (modStep0Equiv hm).symm y), (true, (modStep1Equiv hm).symm y)} := by
      ext ⟨b, z⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq]
      cases b
      · simp only [modStep, Bool.false_eq_true, ↓reduceIte, true_and, false_and, or_false]
        exact (modStep0Equiv hm).eq_symm_apply.symm
      · simp only [modStep, ↓reduceIte, Bool.true_eq_false, false_and, true_and, false_or]
        exact (modStep1Equiv hm).eq_symm_apply.symm
    have hne : ((false, (modStep0Equiv hm).symm y) : Bool × ZMod m) ≠ (true, (modStep1Equiv hm).symm y) :=
      fun h => Bool.false_ne_true (congrArg Prod.fst h)
    rw [hset, Finset.card_pair hne]

/-! ### Word Iteration `modWordIter` & Exact Böhm–Sontacchi Affine Formula in `ZMod m` -/

/-- Iterated modular Collatz transition along a finite parity word `w : Fin S → Bool`. -/
def modWordIter (m : ℕ) : ∀ {S : ℕ}, (Fin S → Bool) → ZMod m → ZMod m
  | 0, _, x => x
  | _ + 1, w, x => modWordIter m (fun i => w i.succ) (modStep m (w 0) x)

theorem modWordIter_zero (m : ℕ) (w : Fin 0 → Bool) (x : ZMod m) :
    modWordIter m w x = x := rfl

theorem modWordIter_succ (m : ℕ) {S : ℕ} (w : Fin (S + 1) → Bool) (x : ZMod m) :
    modWordIter m w x = modWordIter m (fun i => w i.succ) (modStep m (w 0) x) := rfl

private lemma bsWordWeight_succ {S : ℕ} (w : Fin (S + 1) → Bool) :
    bsWordWeight w = (if w 0 then 1 else 0) + bsWordWeight (fun i => w i.succ) := by
  unfold bsWordWeight
  have hcard : (Finset.univ.filter (fun i : Fin (S + 1) => w i = true)).card =
      ∑ i : Fin (S + 1), if w i = true then 1 else 0 := by
    rw [Finset.sum_boole, Nat.cast_id]
  have hcard' : (Finset.univ.filter (fun i : Fin S => w i.succ = true)).card =
      ∑ i : Fin S, if w i.succ = true then 1 else 0 := by
    rw [Finset.sum_boole, Nat.cast_id]
  rw [hcard, hcard', Fin.sum_univ_succ]

private lemma bsNum_succ {S : ℕ} (w : Fin (S + 1) → Bool) :
    bsNum w = (if w 0 then 3 ^ bsWordWeight (fun i => w i.succ) else 0) +
      2 * bsNum (fun i => w i.succ) := by
  unfold bsNum
  rw [Fin.sum_univ_succ, Finset.mul_sum]
  congr 1
  · cases hw0 : w 0
    · simp
    · simp only [↓reduceIte, Fin.val_zero, pow_zero, mul_one]
      congr 1
      unfold bsWordWeight
      refine Finset.card_bij
        (fun j (hj : j ∈ Finset.univ.filter (fun j : Fin (S + 1) => 0 < j.val ∧ w j = true)) =>
          j.pred (fun h0 => by
            have := (Finset.mem_filter.mp hj).2.1
            subst h0; simp at this))
        ?_ ?_ ?_
      · intro j hj
        have hj' := (Finset.mem_filter.mp hj).2
        have hj0 : j ≠ 0 := fun h0 => by subst h0; simp at hj'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [Fin.succ_pred j hj0]
        exact hj'.2
      · intro j₁ hj₁ j₂ hj₂ heq
        have h1 : j₁ ≠ 0 := fun h0 => by have := (Finset.mem_filter.mp hj₁).2.1; subst h0; simp at this
        have h2 : j₂ ≠ 0 := fun h0 => by have := (Finset.mem_filter.mp hj₂).2.1; subst h0; simp at this
        have := congrArg Fin.succ heq
        rwa [Fin.succ_pred j₁ h1, Fin.succ_pred j₂ h2] at this
      · intro i hi
        have hi' := (Finset.mem_filter.mp hi).2
        refine ⟨i.succ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.succ_pos _, hi'⟩, Fin.pred_succ i⟩
  · refine Finset.sum_congr rfl fun i _ => ?_
    cases hwi : w i.succ
    · simp [hwi]
    · simp only [hwi, ↓reduceIte, Fin.val_succ, pow_succ']
      have hcnt : (Finset.univ.filter (fun j : Fin (S + 1) => i.val + 1 < j.val ∧ w j = true)).card =
          (Finset.univ.filter (fun j : Fin S => i.val < j.val ∧ w j.succ = true)).card := by
        refine Finset.card_bij
          (fun j (hj : j ∈ Finset.univ.filter (fun j : Fin (S + 1) => i.val + 1 < j.val ∧ w j = true)) =>
            j.pred (fun h0 => by
              have := (Finset.mem_filter.mp hj).2.1
              subst h0; simp at this))
          ?_ ?_ ?_
        · intro j hj
          have hj' := (Finset.mem_filter.mp hj).2
          have hj0 : j ≠ 0 := fun h0 => by subst h0; simp at hj'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨by rw [Fin.val_pred]; omega, ?_⟩
          rw [Fin.succ_pred j hj0]
          exact hj'.2
        · intro j₁ hj₁ j₂ hj₂ heq
          have h1 : j₁ ≠ 0 := fun h0 => by have := (Finset.mem_filter.mp hj₁).2.1; subst h0; simp at this
          have h2 : j₂ ≠ 0 := fun h0 => by have := (Finset.mem_filter.mp hj₂).2.1; subst h0; simp at this
          have := congrArg Fin.succ heq
          rwa [Fin.succ_pred j₁ h1, Fin.succ_pred j₂ h2] at this
        · intro j hj
          have hj' := (Finset.mem_filter.mp hj).2
          refine ⟨j.succ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hj'.1], hj'.2⟩, Fin.pred_succ j⟩
      rw [hcnt]; ring

/-- Exact numerator-cleared affine identity for `modWordIter` in `ZMod m`:
`2^S * modWordIter m w x = 3^(bsWordWeight w) * x + bsNum w`. -/
theorem two_pow_mul_modWordIter {m : ℕ} (hm : Nat.Coprime m 6) :
    ∀ {S : ℕ} (w : Fin S → Bool) (x : ZMod m),
      (2 : ZMod m) ^ S * modWordIter m w x =
        (3 : ZMod m) ^ (bsWordWeight w) * x + (bsNum w : ZMod m)
  | 0, w, x => by
    have hw : bsWordWeight w = 0 := by simp [bsWordWeight]
    have hn : bsNum w = 0 := by simp [bsNum]
    rw [modWordIter_zero, hw, hn]; simp
  | S + 1, w, x => by
    rw [modWordIter_succ, pow_succ', mul_assoc, two_pow_mul_modWordIter hm (fun i => w i.succ)]
    rw [bsWordWeight_succ, bsNum_succ]
    cases hw0 : w 0
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_add, modStep, modStep0, Nat.cast_mul, Nat.cast_ofNat]
      calc (2 : ZMod m) * ((3 : ZMod m) ^ bsWordWeight (fun i => w i.succ) * ((2 : ZMod m)⁻¹ * x) +
              (bsNum (fun i => w i.succ) : ZMod m))
          = (3 : ZMod m) ^ bsWordWeight (fun i => w i.succ) * (((2 : ZMod m) * (2 : ZMod m)⁻¹) * x) +
              2 * (bsNum (fun i => w i.succ) : ZMod m) := by ring
        _ = (3 : ZMod m) ^ bsWordWeight (fun i => w i.succ) * x +
              2 * (bsNum (fun i => w i.succ) : ZMod m) := by rw [two_mul_inv_zmod hm, one_mul]
    · simp only [↓reduceIte, modStep, modStep1, Nat.cast_add, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat]
      calc (2 : ZMod m) * ((3 : ZMod m) ^ bsWordWeight (fun i => w i.succ) * ((2 : ZMod m)⁻¹ * (3 * x + 1)) +
              (bsNum (fun i => w i.succ) : ZMod m))
          = (3 : ZMod m) ^ bsWordWeight (fun i => w i.succ) * (((2 : ZMod m) * (2 : ZMod m)⁻¹) * (3 * x + 1)) +
              2 * (bsNum (fun i => w i.succ) : ZMod m) := by ring
        _ = (3 : ZMod m) ^ bsWordWeight (fun i => w i.succ) * (3 * x + 1) +
              2 * (bsNum (fun i => w i.succ) : ZMod m) := by rw [two_mul_inv_zmod hm, one_mul]
        _ = (3 : ZMod m) ^ (1 + bsWordWeight (fun i => w i.succ)) * x +
              ((3 : ZMod m) ^ bsWordWeight (fun i => w i.succ) + 2 * (bsNum (fun i => w i.succ) : ZMod m)) := by
            rw [pow_add, pow_one]; ring

/-- **Theorem 4.1 (`modWordIter_affine`) — Exact Modular Böhm–Sontacchi Affine Identity**:
`modWordIter m w x = ((2 : ZMod m) ^ S)⁻¹ * (3^(bsWordWeight w) * x + bsNum w)`. -/
theorem modWordIter_affine {m : ℕ} (hm : Nat.Coprime m 6) {S : ℕ} (w : Fin S → Bool) (x : ZMod m) :
    modWordIter m w x =
      ((2 : ZMod m) ^ S)⁻¹ * ((3 : ZMod m) ^ (bsWordWeight w) * x + (bsNum w : ZMod m)) := by
  have hu : IsUnit ((2 : ZMod m) ^ S) := (isUnit_two_zmod_of_coprime_six hm).pow S
  have hinv : ((2 : ZMod m) ^ S)⁻¹ * (2 : ZMod m) ^ S = 1 := by
    rw [mul_comm]; exact ZMod.mul_inv_of_unit _ hu
  calc modWordIter m w x
      = (((2 : ZMod m) ^ S)⁻¹ * (2 : ZMod m) ^ S) * modWordIter m w x := by rw [hinv, one_mul]
    _ = ((2 : ZMod m) ^ S)⁻¹ * ((2 : ZMod m) ^ S * modWordIter m w x) := by ring
    _ = ((2 : ZMod m) ^ S)⁻¹ * ((3 : ZMod m) ^ (bsWordWeight w) * x + (bsNum w : ZMod m)) := by
        rw [two_pow_mul_modWordIter hm]

/-- **Theorem 4.2 (`modWordIter_fixed_iff`) — Exact Modular Cycle Equation**:
`modWordIter m w x = x ↔ ((2 : ZMod m)^S - 3^(bsWordWeight w)) * x = bsNum w`. -/
theorem modWordIter_fixed_iff {m : ℕ} (hm : Nat.Coprime m 6) {S : ℕ} (w : Fin S → Bool) (x : ZMod m) :
    modWordIter m w x = x ↔
      ((2 : ZMod m) ^ S - (3 : ZMod m) ^ (bsWordWeight w)) * x = (bsNum w : ZMod m) := by
  have hu : IsUnit ((2 : ZMod m) ^ S) := (isUnit_two_zmod_of_coprime_six hm).pow S
  have hmul_iff : modWordIter m w x = x ↔ (2 : ZMod m) ^ S * modWordIter m w x = (2 : ZMod m) ^ S * x := by
    constructor
    · intro h; rw [h]
    · intro h
      have hinv : ((2 : ZMod m) ^ S)⁻¹ * (2 : ZMod m) ^ S = 1 := by
        rw [mul_comm]; exact ZMod.mul_inv_of_unit _ hu
      have := congrArg (((2 : ZMod m) ^ S)⁻¹ * ·) h
      simpa only [← mul_assoc, hinv, one_mul] using this
  rw [hmul_iff, two_pow_mul_modWordIter hm]
  constructor
  · intro h; linear_combination -h
  · intro h; linear_combination -h

/-- **Modular Cycle Divisibility Obstruction**: if `m ∣ |(2 : ℤ)^S - 3^(bsWordWeight w)|` and
`modWordIter m w` fixes some `x ∈ ZMod m`, then `m ∣ bsNum w`. -/
theorem modWordIter_fixed_dvd_bsNum {m : ℕ} (hm : Nat.Coprime m 6) {S : ℕ} (w : Fin S → Bool)
    (hdvd : m ∣ ((2 : ℤ) ^ S - (3 : ℤ) ^ (bsWordWeight w)).natAbs)
    (hfix : ∃ x : ZMod m, modWordIter m w x = x) :
    m ∣ bsNum w := by
  rcases hfix with ⟨x, hx⟩
  have heq := (modWordIter_fixed_iff hm w x).mp hx
  have hzero : (2 : ZMod m) ^ S - (3 : ZMod m) ^ (bsWordWeight w) = 0 := by
    have hdZ : (m : ℤ) ∣ ((2 : ℤ) ^ S - (3 : ℤ) ^ (bsWordWeight w)) := Int.natCast_dvd.mpr hdvd
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mpr hdZ
    simpa only [Int.cast_sub, Int.cast_pow, Int.cast_ofNat] using hz
  rw [hzero, zero_mul] at heq
  exact (ZMod.natCast_eq_zero_iff (bsNum w) m).mp heq.symm

/-- **Unique Modular Fixed Point for Coprime Denominator**: whenever `m` is coprime to
`|(2 : ℤ)^S - 3^(bsWordWeight w)|`, `modWordIter m w` has a UNIQUE fixed point in `ZMod m`. -/
theorem modWordIter_existsUnique_fixed_of_coprime {m : ℕ} (hm : Nat.Coprime m 6) {S : ℕ}
    (w : Fin S → Bool) (hcop : Nat.Coprime m ((2 : ℤ) ^ S - (3 : ℤ) ^ (bsWordWeight w)).natAbs) :
    ∃! x : ZMod m, modWordIter m w x = x := by
  set D : ℤ := (2 : ℤ) ^ S - (3 : ℤ) ^ (bsWordWeight w)
  have hD_unit : IsUnit ((2 : ZMod m) ^ S - (3 : ZMod m) ^ (bsWordWeight w)) := by
    have hD_cast : (D : ZMod m) = (2 : ZMod m) ^ S - (3 : ZMod m) ^ (bsWordWeight w) := by
      dsimp only [D]; push_cast; rfl
    rw [← hD_cast]
    have hnat_u : IsUnit (D.natAbs : ZMod m) := ⟨ZMod.unitOfCoprime D.natAbs hcop.symm, rfl⟩
    rcases Int.natAbs_eq D with hpos | hneg
    · rw [hpos, Int.cast_natCast]; exact hnat_u
    · rw [hneg, Int.cast_neg, Int.cast_natCast]; exact hnat_u.neg
  rcases hD_unit with ⟨u, hu⟩
  refine ⟨((u⁻¹ : (ZMod m)ˣ) : ZMod m) * (bsNum w : ZMod m), ?_, ?_⟩
  · dsimp only
    rw [modWordIter_fixed_iff hm, ← hu, ← mul_assoc]
    have hmul : ((u : (ZMod m)ˣ) : ZMod m) * ((u⁻¹ : (ZMod m)ˣ) : ZMod m) = 1 :=
      Units.mul_inv u
    rw [hmul, one_mul]
  · intro y hy
    have h := (modWordIter_fixed_iff hm w y).mp hy
    rw [← hu] at h
    have hmul : ((u⁻¹ : (ZMod m)ˣ) : ZMod m) * ((u : (ZMod m)ˣ) : ZMod m) = 1 :=
      Units.inv_mul u
    have := congrArg (fun z : ZMod m => ((u⁻¹ : (ZMod m)ˣ) : ZMod m) * z) h
    rw [← mul_assoc, hmul, one_mul] at this
    exact this

/-! ### Transition Subgroup `⟨modStep0, modStep1⟩ ≤ Equiv.Perm (ZMod m)`, Orbit Closure, & Global Strong Connectivity -/

/-- Exact permutation induced by a finite parity word `w : Fin S → Bool` on `ZMod m`. -/
def modWordEquiv {m : ℕ} (hm : Nat.Coprime m 6) : ∀ {S : ℕ}, (Fin S → Bool) → Equiv.Perm (ZMod m)
  | 0, _ => 1
  | _ + 1, w => modWordEquiv hm (fun i => w i.succ) * (if w 0 then modStep1Equiv hm else modStep0Equiv hm)

theorem modWordEquiv_apply {m : ℕ} (hm : Nat.Coprime m 6) :
    ∀ {S : ℕ} (w : Fin S → Bool) (x : ZMod m),
      modWordEquiv hm w x = modWordIter m w x
  | 0, _, _ => rfl
  | _ + 1, w, x => by
    rw [modWordEquiv, Equiv.Perm.coe_mul, Function.comp_apply, modWordEquiv_apply hm, modWordIter_succ]
    cases hw0 : w 0 <;> simp [modStep, modStep0Equiv, modStep1Equiv]

/-- The modular Collatz transition subgroup `⟨modStep0Equiv hm, modStep1Equiv hm⟩ ≤ Equiv.Perm (ZMod m)`. -/
def modCollatzSubgroup {m : ℕ} (hm : Nat.Coprime m 6) : Subgroup (Equiv.Perm (ZMod m)) :=
  Subgroup.closure {modStep0Equiv hm, modStep1Equiv hm}

/-- The forward modular Collatz transition submonoid `⟨modStep0Equiv hm, modStep1Equiv hm⟩_mon`. -/
def modCollatzSubmonoid {m : ℕ} (hm : Nat.Coprime m 6) : Submonoid (Equiv.Perm (ZMod m)) :=
  Submonoid.closure {modStep0Equiv hm, modStep1Equiv hm}

private lemma mem_submonoid_exists_word {m : ℕ} (hm : Nat.Coprime m 6)
    {g : Equiv.Perm (ZMod m)} (hg : g ∈ modCollatzSubmonoid hm) :
    ∃ (S : ℕ) (w : Fin S → Bool), modWordEquiv hm w = g := by
  induction hg using Submonoid.closure_induction with
  | mem x hx =>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · refine ⟨1, fun _ => false, ?_⟩
      ext z; simp [modWordEquiv, modStep0Equiv]
    · refine ⟨1, fun _ => true, ?_⟩
      ext z; simp [modWordEquiv, modStep1Equiv]
  | one => exact ⟨0, Fin.elim0, rfl⟩
  | mul g₁ g₂ _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨S₁, w₁, rfl⟩
    rcases ih₂ with ⟨S₂, w₂, rfl⟩
    -- Note: (modWordEquiv hm w₁ * modWordEquiv hm w₂) x = modWordIter m w₁ (modWordIter m w₂ x),
    -- so w₂ runs first, then w₁!
    let w : Fin (S₂ + S₁) → Bool := fun i =>
      if h : i.val < S₂ then w₂ ⟨i.val, h⟩ else w₁ ⟨i.val - S₂, by omega⟩
    refine ⟨S₂ + S₁, w, ?_⟩
    have hcomp : ∀ (a b : ℕ) (u : Fin a → Bool) (v : Fin b → Bool) (z : ZMod m),
        modWordIter m (fun i : Fin (a + b) =>
          if h : i.val < a then u ⟨i.val, h⟩ else v ⟨i.val - a, by omega⟩) z =
        modWordIter m v (modWordIter m u z) := by
      intro a
      induction a with
      | zero =>
        intro b u v z
        have hfun : (fun i : Fin (0 + b) =>
            if h : i.val < 0 then u ⟨i.val, h⟩ else v ⟨i.val - 0, by omega⟩) =
            (fun i : Fin (0 + b) => v ⟨i.val, by omega⟩) := by
          funext i; simp
        rw [modWordIter_zero]
        have hcast : ∀ (n₁ n₂ : ℕ) (hn : n₁ = n₂) (f : Fin n₁ → Bool) (g : Fin n₂ → Bool),
            (∀ i : Fin n₁, f i = g ⟨i.val, by omega⟩) → modWordIter m f z = modWordIter m g z := by
          intro n₁ n₂ hn; subst hn; intro f g hfg
          have : f = g := funext fun i => hfg i
          rw [this]
        exact hcast (0 + b) b (Nat.zero_add b) _ v fun i => by simp
      | succ a ih =>
        intro b u v z
        have hrew : ∀ (n₁ n₂ : ℕ) (hn : n₁ = n₂) (f : Fin n₁ → Bool) (g : Fin n₂ → Bool),
            (∀ i : Fin n₁, f i = g ⟨i.val, by omega⟩) → modWordIter m f z = modWordIter m g z := by
          intro n₁ n₂ hn; subst hn; intro f g hfg
          have : f = g := funext fun i => hfg i
          rw [this]
        have h1 : modWordIter m (fun i : Fin (a + 1 + b) =>
              if h : i.val < a + 1 then u ⟨i.val, h⟩ else v ⟨i.val - (a + 1), by omega⟩) z =
            modWordIter m (fun i : Fin ((a + b) + 1) =>
              if h : i.val < a + 1 then u ⟨i.val, h⟩ else v ⟨i.val - (a + 1), by omega⟩) z :=
          hrew _ _ (by omega) _ _ fun i => rfl
        rw [h1, modWordIter_succ, modWordIter_succ]
        simp only [Fin.val_zero, Nat.succ_pos, ↓reduceDIte]
        have htail : (fun i : Fin (a + b) =>
            if h : i.succ.val < a + 1 then u ⟨i.succ.val, h⟩ else v ⟨i.succ.val - (a + 1), by omega⟩) =
            (fun i : Fin (a + b) =>
              if h : i.val < a then (fun j : Fin a => u j.succ) ⟨i.val, h⟩
              else v ⟨i.val - a, by omega⟩) := by
          funext i
          by_cases hi : i.val < a
          · have hi' : i.succ.val < a + 1 := by simp [hi]
            simp only [hi, hi', ↓reduceDIte]; rfl
          · have hi' : ¬ i.succ.val < a + 1 := by simp [hi]
            simp only [hi, hi', ↓reduceDIte]
            congr 1; apply Fin.ext; simp
        rw [htail]
        exact ih b (fun j => u j.succ) v (modStep m (u 0) z)
    ext z
    rw [modWordEquiv_apply, Equiv.Perm.coe_mul, Function.comp_apply,
        modWordEquiv_apply, modWordEquiv_apply]
    exact hcomp S₂ S₁ w₂ w₁ z

/-- **Forward Monoid = Full Subgroup (`mem_modCollatzSubmonoid_of_mem_subgroup`)**:
since `Equiv.Perm (ZMod m)` is finite, every element of `modCollatzSubgroup hm` is already a
forward word in `modCollatzSubmonoid hm`! -/
theorem mem_modCollatzSubmonoid_of_mem_subgroup {m : ℕ} (hm : Nat.Coprime m 6)
    {g : Equiv.Perm (ZMod m)} (hg : g ∈ modCollatzSubgroup hm) :
    g ∈ modCollatzSubmonoid hm := by
  have : NeZero m := neZero_of_coprime_six hm
  refine Subgroup.closure_induction (p := fun g _ => g ∈ modCollatzSubmonoid hm)
    (fun x hx => Submonoid.subset_closure hx)
    (Submonoid.one_mem _)
    (fun _ _ _ _ ha hb => Submonoid.mul_mem _ ha hb)
    (fun x _ hx => ?_) hg
  have hfin : IsOfFinOrder x := isOfFinOrder_of_finite x
  have hord_pos : 0 < orderOf x := orderOf_pos_iff.mpr hfin
  have hinv_eq : x⁻¹ = x ^ (orderOf x - 1) := by
    apply mul_left_cancel (a := x)
    rw [mul_inv_cancel, ← pow_succ', Nat.sub_add_cancel hord_pos, pow_orderOf_eq_one]
  rw [hinv_eq]
  exact Submonoid.pow_mem _ hx (orderOf x - 1)

/-- **Exact Word-Orbit Periodicity (`modWordIter_periodic`)**:
every parity word `w : Fin S → Bool` has a finite positive period `N ≥ 1` on ALL of `ZMod m`
(`((modWordIter m w)^[N]) x = x` for every `x : ZMod m`). -/
theorem modWordIter_periodic {m : ℕ} (hm : Nat.Coprime m 6) {S : ℕ} (w : Fin S → Bool) :
    ∃ N : ℕ, 0 < N ∧ ∀ x : ZMod m, ((modWordIter m w)^[N]) x = x := by
  have : NeZero m := neZero_of_coprime_six hm
  set g : Equiv.Perm (ZMod m) := modWordEquiv hm w
  have hord_pos : 0 < orderOf g := orderOf_pos_iff.mpr (isOfFinOrder_of_finite g)
  refine ⟨orderOf g, hord_pos, fun x => ?_⟩
  have hiter : ∀ k : ℕ, ((modWordIter m w)^[k]) x = (g ^ k) x := fun k => by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, pow_succ', Equiv.Perm.coe_mul, Function.comp_apply,
          modWordEquiv_apply]
  rw [hiter, pow_orderOf_eq_one]; rfl

/-- **Unit Translation Containment (`modCollatzSubgroup_contains_add_one`)**:
the unit shift `x ↦ x + 1` lies in `modCollatzSubgroup hm` (explicitly constructed as
`((modStep0⁻¹ * modStep1) * (modStep1 * modStep0⁻¹)⁻¹)^2`)! -/
theorem modCollatzSubgroup_contains_add_one {m : ℕ} (hm : Nat.Coprime m 6) :
    ∃ τ : Equiv.Perm (ZMod m), τ ∈ modCollatzSubgroup hm ∧ ∀ x : ZMod m, τ x = x + 1 := by
  let g0 := modStep0Equiv hm
  let g1 := modStep1Equiv hm
  have hg0 : g0 ∈ modCollatzSubgroup hm := Subgroup.subset_closure (Set.mem_insert _ _)
  have hg1 : g1 ∈ modCollatzSubgroup hm :=
    Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  let A : Equiv.Perm (ZMod m) := g0⁻¹ * g1
  let B : Equiv.Perm (ZMod m) := g1 * g0⁻¹
  have hA_mem : A ∈ modCollatzSubgroup hm := Subgroup.mul_mem _ (Subgroup.inv_mem _ hg0) hg1
  have hB_mem : B ∈ modCollatzSubgroup hm := Subgroup.mul_mem _ hg1 (Subgroup.inv_mem _ hg0)
  have hA_apply : ∀ x : ZMod m, A x = 3 * x + 1 := fun x => by
    change (2 : ZMod m) * ((2 : ZMod m)⁻¹ * (3 * x + 1)) = 3 * x + 1
    rw [← mul_assoc, two_mul_inv_zmod hm, one_mul]
  have hB_apply : ∀ x : ZMod m, B x = 3 * x + (2 : ZMod m)⁻¹ := fun x => by
    change (2 : ZMod m)⁻¹ * (3 * (2 * x) + 1) = 3 * x + (2 : ZMod m)⁻¹
    calc (2 : ZMod m)⁻¹ * (3 * (2 * x) + 1)
        = ((2 : ZMod m)⁻¹ * 2) * (3 * x) + (2 : ZMod m)⁻¹ := by ring
      _ = 3 * x + (2 : ZMod m)⁻¹ := by rw [inv_mul_two_zmod hm, one_mul]
  let T : Equiv.Perm (ZMod m) := A * B⁻¹
  have hT_mem : T ∈ modCollatzSubgroup hm := Subgroup.mul_mem _ hA_mem (Subgroup.inv_mem _ hB_mem)
  have hT_apply : ∀ y : ZMod m, T y = y + (2 : ZMod m)⁻¹ := fun y => by
    obtain ⟨x, rfl⟩ := B.surjective y
    have hBx : (A * B⁻¹) (B x) = A x := by
      change A (B.symm (B x)) = A x; rw [B.symm_apply_apply]
    rw [show T (B x) = (A * B⁻¹) (B x) from rfl, hBx, hA_apply, hB_apply]
    have hhalf : (2 : ZMod m)⁻¹ + (2 : ZMod m)⁻¹ = 1 := by
      calc (2 : ZMod m)⁻¹ + (2 : ZMod m)⁻¹ = 2 * (2 : ZMod m)⁻¹ := by ring
        _ = 1 := two_mul_inv_zmod hm
    linear_combination -hhalf
  refine ⟨T ^ 2, Subgroup.pow_mem _ hT_mem 2, fun x => ?_⟩
  rw [sq, Equiv.Perm.coe_mul, Function.comp_apply, hT_apply, hT_apply]
  have hhalf : (2 : ZMod m)⁻¹ + (2 : ZMod m)⁻¹ = 1 := by
    calc (2 : ZMod m)⁻¹ + (2 : ZMod m)⁻¹ = 2 * (2 : ZMod m)⁻¹ := by ring
      _ = 1 := two_mul_inv_zmod hm
  linear_combination hhalf

/-- **Theorem 4.3 (`modCollatzGraph_stronglyConnected`) — Global Strong Connectivity & Eulerian
Transitivity of `Γ_m`**:
for EVERY `m` with `Nat.Coprime m 6` and EVERY pair of residues `x, y : ZMod m`, there exists a
finite parity word `w : Fin S → Bool` driving `x` to `y`: `modWordIter m w x = y`! -/
theorem modCollatzGraph_stronglyConnected {m : ℕ} (hm : Nat.Coprime m 6) (x y : ZMod m) :
    ∃ (S : ℕ) (w : Fin S → Bool), modWordIter m w x = y := by
  have : NeZero m := neZero_of_coprime_six hm
  rcases modCollatzSubgroup_contains_add_one hm with ⟨τ, hτ_mem, hτ_add⟩
  set k : ℕ := (y - x).val
  have hτ_pow : ∀ n : ℕ, ∀ z : ZMod m, (τ ^ n) z = z + (n : ZMod m) := by
    intro n
    induction n with
    | zero => intro z; simp
    | succ n ih =>
      intro z
      rw [pow_succ', Equiv.Perm.coe_mul, Function.comp_apply, ih, hτ_add, Nat.cast_succ]
      ring
  have hg_mem : τ ^ k ∈ modCollatzSubmonoid hm :=
    mem_modCollatzSubmonoid_of_mem_subgroup hm (Subgroup.pow_mem _ hτ_mem k)
  rcases mem_submonoid_exists_word hm hg_mem with ⟨S, w, hw⟩
  refine ⟨S, w, ?_⟩
  rw [← modWordEquiv_apply hm, hw, hτ_pow]
  dsimp only [k]
  rw [ZMod.natCast_zmod_val, add_sub_cancel]

/-- Directed reachability in `Γ_m` is symmetric (every directed path has a directed return path). -/
theorem modCollatzGraph_reach_symm {m : ℕ} (hm : Nat.Coprime m 6) {x y : ZMod m}
    (_h : ∃ (S : ℕ) (w : Fin S → Bool), modWordIter m w x = y) :
    ∃ (S' : ℕ) (w' : Fin S' → Bool), modWordIter m w' y = x :=
  modCollatzGraph_stronglyConnected hm y x

/-- **Master Summary Theorem (`sunit_zsigmondy_transfer_master`)**:
unifies all four pillars of this module:
(1) Bang's Theorem (`2^n - 1`, `n ≥ 2, n ≠ 6`),
(2) Zsigmondy's Theorem (`3^n - 2^n`, ALL `n ≥ 2`, zero exceptions),
(3) Master Elementary `S`-Unit Gap (`|(2 : ℤ)^S - 3^k| ≥ 25` outside the exact 15-element set `sUnitGap25Solutions`),
(4) Global strong connectivity & exact `2`-regularity of the modular Collatz transfer graph `Γ_m`
for EVERY `m` coprime to `6`! -/
theorem sunit_zsigmondy_transfer_master :
    (∀ n : ℕ, 2 ≤ n → n ≠ 6 → ∃ p : ℕ, Nat.Prime p ∧ Odd p ∧ orderOf (2 : ZMod p) = n) ∧
    (∀ n : ℕ, 2 ≤ n → ∃ p : ℕ, Nat.Prime p ∧ 5 ≤ p ∧ orderOf ((3 : ZMod p) * (2 : ZMod p)⁻¹) = n) ∧
    (∀ S k : ℕ, 1 ≤ S → 1 ≤ k → (S, k) ∉ sUnitGap25Solutions → 25 ≤ |(2 : ℤ) ^ S - 3 ^ k|) ∧
    (∀ m : ℕ, Nat.Coprime m 6 → ∀ x y : ZMod m, ∃ (S : ℕ) (w : Fin S → Bool), modWordIter m w x = y) :=
  ⟨fun _ hn hne6 => by
      rcases bang_two_pow_sub_one hn hne6 with ⟨p, hp, hodd, _, _, hord⟩
      exact ⟨p, hp, hodd, hord⟩,
   fun _ hn => by
      rcases zsigmondy_three_two hn with ⟨p, hp, hp5, _, _, hord⟩
      exact ⟨p, hp, hp5, hord⟩,
   fun _ _ hS hk hnot => two_pow_sub_three_pow_ge_25 hS hk hnot,
   fun _ hm x y => modCollatzGraph_stronglyConnected hm x y⟩

end ModularCollatzTransferGraph

end
