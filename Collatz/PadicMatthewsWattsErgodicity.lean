module

public import Collatz.MatthewsWattsMaps
public import Collatz.TwoAdicErgodicity
public import Collatz.MonksYazinskiAutoconjugacy
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.Data.Set.Card

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Universal `p`-Adic Dynamics, Conjugacy Isometry `Φ_M`, Devaney Chaos, Rational Periodic Orbits,
# & Exact `S_p` (`p!`) Isometric Autoconjugacy Rigidity for Coprime Matthews–Watts Maps

Generalizing `Collatz.TwoAdic`, `Collatz.TwoAdicErgodicity`, and `Collatz.MonksYazinskiAutoconjugacy`
from `p = 2` to **EVERY prime `p ≥ 2`** (`[Fact (Nat.Prime p)]`) and **EVERY coprime `p`-branch
Matthews–Watts map** (`M : MatthewsWattsMap`, `M.d = p`, `M.IsCoprime`), using strictly standard
Lean foundations (`{propext, Classical.choice, Quot.sound}`), this module establishes:

1. **§1 Exact `p`-Adic Lift `mwPadic M hdp : ℤ_[p] → ℤ_[p]` & Shift Map `padicShift p`**:
   - `padicDigit p`, `padicShift p` (`p * padicShift p x + padicDigit p x = x`), and
     `mwPadic M hdp` satisfying `p * mwPadic M hdp x = M.m i * x - M.r i` where `i = mwBranchPadic M hdp x`.
   - Exact agreement with `mwStep M` and `mwIter M` on `ℤ`, continuity `continuous_mwPadic`, exact
     `p`-to-`1` surjectivity, and `p`-adic Haar measure preservation on clopen cylinders `mod p^k`.
2. **§2 Universal `p`-Adic Conjugacy Isometry `mwPadicConj M hdp : ℤ_[p] ≃ ℤ_[p]`**:
   - Projective-limit conjugacy `mwPadicConj` and explicit inverse `mwPadicConjInv` bridging directly
     to `MatthewsWattsMaps.mwWordEquiv`.
   - `mwPadicConj_isometry` (`‖Φ(x) - Φ(y)‖ = ‖x - y‖`), `mwPadicConj_bijective`,
     `mwPadicConj_semiconj` (`Φ(T(x)) = padicShift p (Φ(x))`), and `mwPadicConj_homeomorph`.
3. **§3 Universal `p`-Adic Devaney Chaos, Exact `k`-Mixing, Continuous Ergodicity, & Moreau/Witt Orbits**:
   - Exact finite-time topological mixing (`mwPadic_exact_mixing`), clopen cylinder mixing,
     constructive `p`-ary Champernowne dense orbit (`mwPadic_exists_dense_orbit`), exact periodic
     count `p^n` (`mwPadic_periodic_ncard`), Moreau/Witt Möbius formula (`mwPadic_minimalPeriod_moebius`),
     dense periodic points (`mwPadic_periodic_dense`), sensitivity `δ = 1` (`mwPadic_sensitive_dependence`),
     Devaney chaos (`mwPadic_devaney_chaos`), and continuous ergodicity (`mwPadic_continuous_ergodic`).
4. **§4 Universal `p`-Adic Rationality of ALL Periodic Orbits (`ℚ ∩ ℤ_[p]`)**:
   - Exact global `ℤ_[p]` `k`-step affine identity `mwPadic_iter_affine` and `mwPadic_periodic_is_rational`:
     every `n`-periodic point `x ∈ ℤ_[p]` (`n ≥ 1`) equals the `p`-adic embedding of the unique
     `p`-local rational `q = mwConst M w / (p^n - mwProd M w) ∈ ℚ` with `¬ p ∣ q.den`.
5. **§5 Universal `S_p` (`p!`) Isometric Autoconjugacy Rigidity Theorem**:
   - Digit-permutation symmetries `digitPermPadic p σ` and conjugated autoconjugacies
     `mwAutoconj M hdp hcop σ` forming an injective group homomorphism from `Equiv.Perm (Fin p)`.
   - Universal Rigidity (`mwPadic_isometric_autoconjugacy_equiv_perm`,
     `mwPadic_isometric_autoconjugacy_card`): EVERY `p`-adic isometry commuting with `mwPadic M hdp`
     equals `mwAutoconj M hdp hcop σ` for a UNIQUE `σ : Equiv.Perm (Fin p)` (`p!` symmetries total,
     recovering Monks–Yazinski `2! = 2` for `collatzMW`, non-abelian `S_3` (`6`) for
     `matthewsWattsContractive3` & `matthewsLupei3`, and non-abelian `S_p` for every odd prime `p ≥ 3`).
-/

@[expose] public section

open scoped BigOperators Classical

/-!
## §1. Exact `p`-Adic Lift `mwPadic M hdp` & Unilateral Shift `padicShift p`
-/

section PadicLiftAndShift

variable {p : ℕ} [Fact (Nat.Prime p)]

theorem prime_ge_two_padic : 2 ≤ p := (Fact.out : Nat.Prime p).two_le

theorem prime_pos_padic : 0 < p := (Fact.out : Nat.Prime p).pos

theorem prime_ne_zero_padic : (p : ℤ_[p]) ≠ 0 := by
  intro h
  have hnorm := congrArg norm h
  rw [norm_zero, PadicInt.norm_p] at hnorm
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr prime_pos_padic
  have hinv : ((p : ℝ)⁻¹) ≠ 0 := inv_ne_zero hp_pos.ne'
  exact hinv hnorm

/-- Exact division by `p` on multiples of `p` in `ℤ_[p]` (`0` elsewhere). -/
noncomputable def divP (p : ℕ) [Fact (Nat.Prime p)] (y : ℤ_[p]) : ℤ_[p] :=
  if h : (p : ℤ_[p]) ∣ y then Classical.choose h else 0

theorem p_mul_divP {y : ℤ_[p]} (h : (p : ℤ_[p]) ∣ y) : (p : ℤ_[p]) * divP p y = y := by
  unfold divP
  simp only [h, ↓reduceDIte]
  exact (Classical.choose_spec h).symm

theorem divP_eq_of_p_mul {y w : ℤ_[p]} (hw : (p : ℤ_[p]) * w = y) : divP p y = w := by
  have hdvd : (p : ℤ_[p]) ∣ y := ⟨w, hw.symm⟩
  exact mul_left_cancel₀ prime_ne_zero_padic ((p_mul_divP hdvd).trans hw.symm)

theorem p_pow_dvd_iff_toZModPow {k : ℕ} {x y : ℤ_[p]} :
    (p : ℤ_[p]) ^ k ∣ (x - y) ↔ PadicInt.toZModPow k x = PadicInt.toZModPow k y := by
  rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZModPow,
    Ideal.mem_span_singleton]

theorem p_pow_dvd_sub_appr (x : ℤ_[p]) (k : ℕ) :
    (p : ℤ_[p]) ^ k ∣ (x - (x.appr k : ℤ_[p])) := by
  have h := PadicInt.appr_spec k x
  rw [Ideal.mem_span_singleton] at h
  exact h

theorem toZModPow_appr_p (x : ℤ_[p]) (k : ℕ) :
    PadicInt.toZModPow k x = (x.appr k : ZMod (p ^ k)) := by
  rw [← map_natCast (PadicInt.toZModPow k), ← p_pow_dvd_iff_toZModPow]
  exact p_pow_dvd_sub_appr x k

theorem appr_eq_iff_toZModPow_p {k : ℕ} {x y : ℤ_[p]} :
    x.appr k = y.appr k ↔ PadicInt.toZModPow k x = PadicInt.toZModPow k y := by
  rw [toZModPow_appr_p x k, toZModPow_appr_p y k]
  constructor
  · intro h; rw [h]
  · intro h
    have hm := (ZMod.natCast_eq_natCast_iff' (x.appr k) (y.appr k) (p ^ k)).mp h
    rw [Nat.mod_eq_of_lt (PadicInt.appr_lt x k), Nat.mod_eq_of_lt (PadicInt.appr_lt y k)] at hm
    exact hm

/-- Exact closed `p`-adic ball characterization:
`‖x - y‖ ≤ p^(-m) ↔ PadicInt.toZModPow m x = PadicInt.toZModPow m y`. -/
theorem norm_sub_le_p_pow_iff (m : ℕ) (x y : ℤ_[p]) :
    ‖x - y‖ ≤ (p : ℝ) ^ (-(m : ℤ)) ↔ PadicInt.toZModPow m x = PadicInt.toZModPow m y := by
  have h1 : ‖x - y‖ ≤ (p : ℝ) ^ (-(m : ℤ)) ↔ (p : ℤ_[p]) ^ m ∣ (x - y) := by
    have h := PadicInt.norm_le_pow_iff_mem_span_pow (p := p) (x - y) m
    rw [Ideal.mem_span_singleton] at h
    exact h
  rw [h1, p_pow_dvd_iff_toZModPow]

/-- Unit criterion in `ℤ_[p]`: any integer coprime to `p` casts to a unit in `ℤ_[p]`. -/
theorem isUnit_intCast_of_coprime_p {a : ℤ} (hcop : Nat.Coprime a.natAbs p) :
    IsUnit (a : ℤ_[p]) := by
  rw [PadicInt.isUnit_iff]
  have hndvd : ¬ (p : ℤ_[p]) ∣ (a : ℤ_[p]) := by
    intro hd
    have hZ : (p : ℤ) ∣ a := by
      have := (PadicInt.pow_p_dvd_int_iff (p := p) 1 a).mp (by simpa only [pow_one] using hd)
      simpa only [pow_one] using this
    have hN : p ∣ a.natAbs := Int.natCast_dvd.mp hZ
    have h1 : p ∣ 1 := by
      have := Nat.dvd_gcd hN (dvd_refl p)
      rwa [hcop.gcd_eq_one] at this
    have hp2 := prime_ge_two_padic (p := p)
    have hle := Nat.le_of_dvd (by decide) h1
    omega
  have ha0 : (a : ℤ_[p]) ≠ 0 := fun h0 => hndvd (h0 ▸ dvd_zero _)
  have hv0 : (a : ℤ_[p]).valuation = 0 := by
    by_contra hne
    have hle1 : 1 ≤ (a : ℤ_[p]).valuation := Nat.pos_of_ne_zero hne
    have hnorm : ‖(a : ℤ_[p])‖ ≤ (p : ℝ) ^ (-(1 : ℤ)) := by
      rw [PadicInt.norm_eq_zpow_neg_valuation ha0]
      have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by have := prime_ge_two_padic (p := p); omega : 1 ≤ p)
      exact zpow_le_zpow_right₀ hp1 (by omega)
    have hd : (p : ℤ_[p]) ∣ (a : ℤ_[p]) := by
      have := (norm_sub_le_p_pow_iff 1 (a : ℤ_[p]) 0).mp (by simpa using hnorm)
      have := (p_pow_dvd_iff_toZModPow (k := 1) (x := (a : ℤ_[p])) (y := 0)).mpr this
      simpa using this
    exact hndvd hd
  rw [PadicInt.norm_eq_zpow_neg_valuation ha0, hv0]
  simp

/-- The least-significant base-`p` digit of `x : ℤ_[p]` as an element of `Fin p`. -/
noncomputable def padicDigit (p : ℕ) [Fact (Nat.Prime p)] (x : ℤ_[p]) : Fin p :=
  ⟨x.appr 1, by simpa only [pow_one] using PadicInt.appr_lt x 1⟩

theorem p_dvd_sub_padicDigit (x : ℤ_[p]) :
    (p : ℤ_[p]) ∣ (x - ((padicDigit p x).val : ℤ_[p])) := by
  simpa only [padicDigit, pow_one] using p_pow_dvd_sub_appr x 1

theorem padicDigit_eq_of_dvd {x : ℤ_[p]} {a : Fin p}
    (h : (p : ℤ_[p]) ∣ (x - (a.val : ℤ_[p]))) :
    padicDigit p x = a := by
  have hx := p_dvd_sub_padicDigit x
  have hsub : (p : ℤ_[p]) ∣ (((padicDigit p x).val : ℤ) - (a.val : ℤ) : ℤ) := by
    have heq : ((((padicDigit p x).val : ℤ) - (a.val : ℤ) : ℤ) : ℤ_[p]) =
        (x - (a.val : ℤ_[p])) - (x - ((padicDigit p x).val : ℤ_[p])) := by push_cast; ring
    rw [heq]; exact dvd_sub h hx
  have hZ : (p : ℤ) ∣ ((padicDigit p x).val : ℤ) - (a.val : ℤ) := by
    have := (PadicInt.pow_p_dvd_int_iff (p := p) 1 (((padicDigit p x).val : ℤ) - (a.val : ℤ))).mp
      (by simpa only [pow_one] using hsub)
    simpa only [pow_one] using this
  rcases hZ with ⟨q, hq⟩
  have hlt1 : (padicDigit p x).val < p := (padicDigit p x).isLt
  have hlt2 : a.val < p := a.isLt
  have hq0 : q = 0 := by nlinarith
  subst hq0
  simp only [mul_zero] at hq
  apply Fin.ext
  omega

theorem padicDigit_eq_iff (x y : ℤ_[p]) :
    padicDigit p x = padicDigit p y ↔ (p : ℤ_[p]) ∣ (x - y) := by
  constructor
  · intro heq
    have hx := p_dvd_sub_padicDigit x
    have hy := p_dvd_sub_padicDigit y
    rw [heq] at hx
    have hsub : x - y = (x - ((padicDigit p y).val : ℤ_[p])) - (y - ((padicDigit p y).val : ℤ_[p])) := by ring
    rw [hsub]; exact dvd_sub hx hy
  · intro hd
    apply padicDigit_eq_of_dvd
    have hy := p_dvd_sub_padicDigit y
    have hadd : x - ((padicDigit p y).val : ℤ_[p]) = (x - y) + (y - ((padicDigit p y).val : ℤ_[p])) := by ring
    rw [hadd]; exact dvd_add hd hy

theorem padicDigit_intCast (n : ℤ) :
    (padicDigit p (n : ℤ_[p])).val = (n % (p : ℤ)).toNat := by
  have hp_pos : (0 : ℤ) < (p : ℤ) := Nat.cast_pos.mpr prime_pos_padic
  have h0 : 0 ≤ n % (p : ℤ) := Int.emod_nonneg n hp_pos.ne'
  have hlt : n % (p : ℤ) < (p : ℤ) := Int.emod_lt_of_pos n hp_pos
  let a : Fin p := ⟨(n % (p : ℤ)).toNat, by omega⟩
  have hEq : padicDigit p (n : ℤ_[p]) = a := by
    apply padicDigit_eq_of_dvd
    have hd : (p : ℤ) ∣ (n - (a.val : ℤ)) := by
      have ha : (a.val : ℤ) = n % (p : ℤ) := Int.toNat_of_nonneg h0
      rw [ha]
      exact ⟨n / (p : ℤ), by linarith [Int.emod_add_mul_ediv n (p : ℤ)]⟩
    rcases hd with ⟨q, hq⟩
    refine ⟨(q : ℤ_[p]), ?_⟩
    have hq' : (n : ℤ_[p]) - (a.val : ℤ_[p]) = ((n - (a.val : ℤ) : ℤ) : ℤ_[p]) := by push_cast; rfl
    rw [hq', hq]; push_cast; ring
  exact congrArg Fin.val hEq

/-- The unilateral `p`-adic shift map `padicShift p : ℤ_[p] → ℤ_[p]` stripping the base-`p` unit digit. -/
noncomputable def padicShift (p : ℕ) [Fact (Nat.Prime p)] (x : ℤ_[p]) : ℤ_[p] :=
  divP p (x - ((padicDigit p x).val : ℤ_[p]))

/-- Fundamental 1-step shift identity: `p * padicShift p x + padicDigit p x = x`. -/
theorem p_mul_padicShift_add_digit (x : ℤ_[p]) :
    (p : ℤ_[p]) * padicShift p x + ((padicDigit p x).val : ℤ_[p]) = x := by
  unfold padicShift
  rw [p_mul_divP (p_dvd_sub_padicDigit x)]
  ring

theorem padicDigit_add_p_mul (a : Fin p) (u : ℤ_[p]) :
    padicDigit p ((a.val : ℤ_[p]) + (p : ℤ_[p]) * u) = a := by
  apply padicDigit_eq_of_dvd
  refine ⟨u, by ring⟩

theorem padicShift_add_p_mul (a : Fin p) (u : ℤ_[p]) :
    padicShift p ((a.val : ℤ_[p]) + (p : ℤ_[p]) * u) = u := by
  apply mul_left_cancel₀ prime_ne_zero_padic
  have h := p_mul_padicShift_add_digit ((a.val : ℤ_[p]) + (p : ℤ_[p]) * u)
  rw [padicDigit_add_p_mul] at h
  linear_combination h

/-- Shifting `(a : ℤ_[p]) + p^n * u` by `n` steps strips any prefix `a < p^n` and lands on `u`. -/
theorem padicShift_iter_nat_add_p_pow_mul (n a : ℕ) (ha : a < p ^ n) (u : ℤ_[p]) :
    ((padicShift p)^[n]) ((a : ℤ_[p]) + (p : ℤ_[p]) ^ n * u) = u := by
  induction n generalizing a with
  | zero =>
    have ha0 : a = 0 := by simp only [pow_zero] at ha; omega
    subst ha0; simp
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    let d : Fin p := ⟨a % p, Nat.mod_lt a prime_pos_padic⟩
    have hsplit : (a : ℤ_[p]) + (p : ℤ_[p]) ^ (n + 1) * u =
        (d.val : ℤ_[p]) + (p : ℤ_[p]) * (((a / p : ℕ) : ℤ_[p]) + (p : ℤ_[p]) ^ n * u) := by
      have hnat : a = a % p + p * (a / p) := by rw [Nat.mod_add_div]
      have hcast : (a : ℤ_[p]) = (d.val : ℤ_[p]) + (p : ℤ_[p]) * ((a / p : ℕ) : ℤ_[p]) := by
        exact_mod_cast hnat
      rw [hcast, pow_succ']; ring
    rw [hsplit, padicShift_add_p_mul]
    have hdiv_lt : a / p < p ^ n := by
      rw [pow_succ'] at ha
      exact Nat.div_lt_of_lt_mul ha
    exact ih (a / p) hdiv_lt

/-- Exact `k`-step shift decomposition: `p^k * ((padicShift p)^[k] x) + x.appr k = x`. -/
theorem p_pow_mul_padicShift_iter_add_appr (x : ℤ_[p]) (k : ℕ) :
    (p : ℤ_[p]) ^ k * ((padicShift p)^[k] x) + (x.appr k : ℤ_[p]) = x := by
  have hdvd := p_pow_dvd_sub_appr x k
  rcases hdvd with ⟨u, hu⟩
  have hxeq : x = (x.appr k : ℤ_[p]) + (p : ℤ_[p]) ^ k * u := by linear_combination hu
  have hsh : ((padicShift p)^[k]) x = u := by
    rw [hxeq]
    exact padicShift_iter_nat_add_p_pow_mul k (x.appr k) (PadicInt.appr_lt x k) u
  rw [hsh]; linear_combination hxeq.symm

theorem padicShift_iter_add_p_pow_mul (n : ℕ) (u v : ℤ_[p]) :
    ((padicShift p)^[n]) (u + (p : ℤ_[p]) ^ n * v) = ((padicShift p)^[n]) u + v := by
  have hdecomp := p_pow_mul_padicShift_iter_add_appr u n
  have hrew : u + (p : ℤ_[p]) ^ n * v =
      (u.appr n : ℤ_[p]) + (p : ℤ_[p]) ^ n * (((padicShift p)^[n]) u + v) := by
    calc u + (p : ℤ_[p]) ^ n * v
        = ((p : ℤ_[p]) ^ n * ((padicShift p)^[n]) u + (u.appr n : ℤ_[p])) + (p : ℤ_[p]) ^ n * v := by
          rw [hdecomp]
      _ = (u.appr n : ℤ_[p]) + (p : ℤ_[p]) ^ n * (((padicShift p)^[n]) u + v) := by ring
  rw [hrew]
  exact padicShift_iter_nat_add_p_pow_mul n (u.appr n) (PadicInt.appr_lt u n) (((padicShift p)^[n]) u + v)

theorem appr_padicShift_iter (y : ℤ_[p]) (k m : ℕ) :
    (((padicShift p)^[k]) y).appr m = y.appr (k + m) / p ^ k := by
  have h1 := p_pow_mul_padicShift_iter_add_appr y (k + m)
  have h2 := p_pow_mul_padicShift_iter_add_appr (((padicShift p)^[k]) y) m
  have h3 := p_pow_mul_padicShift_iter_add_appr y k
  have hcomb : (p : ℤ_[p]) ^ (k + m) * ((padicShift p)^[k + m]) y +
      ((y.appr k + p ^ k * (((padicShift p)^[k]) y).appr m : ℕ) : ℤ_[p]) = y := by
    have hiter : ((padicShift p)^[k + m]) y = ((padicShift p)^[m]) (((padicShift p)^[k]) y) := by
      rw [add_comm, Function.iterate_add_apply]
    rw [hiter, pow_add, Nat.cast_add, Nat.cast_mul, Nat.cast_pow]
    calc (p : ℤ_[p]) ^ k * (p : ℤ_[p]) ^ m * ((padicShift p)^[m]) (((padicShift p)^[k]) y) +
          ((y.appr k : ℤ_[p]) + (p : ℤ_[p]) ^ k * ((((padicShift p)^[k]) y).appr m : ℤ_[p]))
        = (p : ℤ_[p]) ^ k * ((p : ℤ_[p]) ^ m * ((padicShift p)^[m]) (((padicShift p)^[k]) y) +
            ((((padicShift p)^[k]) y).appr m : ℤ_[p])) + (y.appr k : ℤ_[p]) := by ring
      _ = (p : ℤ_[p]) ^ k * ((padicShift p)^[k]) y + (y.appr k : ℤ_[p]) := by rw [h2]
      _ = y := h3
  have heq_pad : ((y.appr (k + m) : ℕ) : ℤ_[p]) =
      ((y.appr k + p ^ k * (((padicShift p)^[k]) y).appr m : ℕ) : ℤ_[p]) :=
    add_left_cancel (h1.trans hcomb.symm)
  have heq : y.appr (k + m) = y.appr k + p ^ k * (((padicShift p)^[k]) y).appr m :=
    Nat.cast_injective heq_pad
  rw [heq, Nat.add_mul_div_left _ _ (Nat.pow_pos prime_pos_padic),
      Nat.div_eq_of_lt (PadicInt.appr_lt y k), zero_add]

theorem padicDigit_padicShift_iter_eq_appr (y : ℤ_[p]) {k j : ℕ} (hjk : j < k) :
    (padicDigit p (((padicShift p)^[j]) y)).val = (y.appr k / p ^ j) % p := by
  have h1 := appr_padicShift_iter y j 1
  change (padicDigit p (((padicShift p)^[j]) y)).val = (y.appr k / p ^ j) % p
  unfold padicDigit
  dsimp only
  rw [h1]
  have hdvd : p ^ (j + 1) ∣ y.appr k - y.appr (j + 1) :=
    PadicInt.dvd_appr_sub_appr y (j + 1) k (by omega)
  have hmono : y.appr (j + 1) ≤ y.appr k := PadicInt.appr_mono y (by omega)
  rcases hdvd with ⟨q, hq⟩
  have hsum : y.appr k = y.appr (j + 1) + p ^ j * (p * q) := by
    have hpow : p ^ (j + 1) = p ^ j * p := pow_succ p j
    rw [hpow] at hq
    have : p ^ j * p * q = p ^ j * (p * q) := by ring
    omega
  rw [hsum, Nat.add_mul_div_left _ _ (Nat.pow_pos prime_pos_padic), Nat.add_mul_mod_self_left]
  have hlt : y.appr (j + 1) / p ^ j < p := by
    have h1 := PadicInt.appr_lt y (j + 1)
    rw [pow_succ] at h1
    exact Nat.div_lt_of_lt_mul (by linarith)
  exact (Nat.mod_eq_of_lt hlt).symm

/-- Exact `p`-adic branch selector `Fin M.d` for `M` with `M.d = p`. -/
noncomputable def mwBranchPadic (M : MatthewsWattsMap) {p : ℕ} [Fact (Nat.Prime p)]
    (hdp : M.d = p) (x : ℤ_[p]) : Fin M.d :=
  Fin.cast hdp.symm (padicDigit p x)

/-- **Exact `p`-Adic Matthews–Watts Lift `mwPadic M hdp : ℤ_[p] → ℤ_[p]`**:
for `i = mwBranchPadic M hdp x`, `(p : ℤ_[p]) * mwPadic M hdp x = M.m i * x - M.r i`. -/
noncomputable def mwPadic (M : MatthewsWattsMap) {p : ℕ} [Fact (Nat.Prime p)]
    (hdp : M.d = p) (x : ℤ_[p]) : ℤ_[p] :=
  let i := mwBranchPadic M hdp x
  divP p ((M.m i : ℤ_[p]) * x - (M.r i : ℤ_[p]))

private theorem p_dvd_mwPadic_num (M : MatthewsWattsMap) (hdp : M.d = p) (x : ℤ_[p]) :
    (p : ℤ_[p]) ∣ (M.m (mwBranchPadic M hdp x) : ℤ_[p]) * x - (M.r (mwBranchPadic M hdp x) : ℤ_[p]) := by
  set i := mwBranchPadic M hdp x
  have hval : i.val = (padicDigit p x).val := rfl
  have hx := p_dvd_sub_padicDigit x
  rw [← hval] at hx
  rcases hx with ⟨u, hu⟩
  have hcong : (M.m i * (i.val : ℤ) - M.r i) % (p : ℤ) = 0 := by
    have h0 := M.hcong i
    have hdpZ : (M.d : ℤ) = (p : ℤ) := by exact_mod_cast hdp
    exact hdpZ ▸ h0
  rcases Int.dvd_of_emod_eq_zero hcong with ⟨q, hq⟩
  refine ⟨(q : ℤ_[p]) + (M.m i : ℤ_[p]) * u, ?_⟩
  have h1 : x = (i.val : ℤ_[p]) + (p : ℤ_[p]) * u := by linear_combination hu
  have hq' : (M.m i : ℤ_[p]) * (i.val : ℤ_[p]) - (M.r i : ℤ_[p]) = (p : ℤ_[p]) * (q : ℤ_[p]) := by
    have : ((M.m i * (i.val : ℤ) - M.r i : ℤ) : ℤ_[p]) = (((p : ℤ) * q : ℤ) : ℤ_[p]) :=
      congrArg Int.cast hq
    simpa only [Int.cast_sub, Int.cast_mul, Int.cast_natCast] using this
  rw [h1]
  linear_combination hq'

/-- **Fundamental 1-Step `p`-Adic Affine Identity**:
`(p : ℤ_[p]) * mwPadic M hdp x = M.m i * x - M.r i` where `i = mwBranchPadic M hdp x`. -/
theorem p_mul_mwPadic (M : MatthewsWattsMap) (hdp : M.d = p) (x : ℤ_[p]) :
    (p : ℤ_[p]) * mwPadic M hdp x =
      (M.m (mwBranchPadic M hdp x) : ℤ_[p]) * x - (M.r (mwBranchPadic M hdp x) : ℤ_[p]) :=
  p_mul_divP (p_dvd_mwPadic_num M hdp x)

theorem mwBranchPadic_intCast (M : MatthewsWattsMap) (hdp : M.d = p) (n : ℤ) :
    mwBranchPadic M hdp (n : ℤ_[p]) = mwBranch M n := by
  apply Fin.ext
  change (padicDigit p (n : ℤ_[p])).val = (n % (M.d : ℤ)).toNat
  rw [padicDigit_intCast, hdp]

/-- Exact compatibility of `mwPadic` with `mwStep` on `ℤ`: `mwPadic M hdp (n : ℤ_[p]) = (mwStep M n : ℤ_[p])`. -/
theorem mwPadic_intCast (M : MatthewsWattsMap) (hdp : M.d = p) (n : ℤ) :
    mwPadic M hdp (n : ℤ_[p]) = (mwStep M n : ℤ_[p]) := by
  apply mul_left_cancel₀ prime_ne_zero_padic
  rw [p_mul_mwPadic, mwBranchPadic_intCast]
  have hmul := mwStep_mul_d M n
  rw [hdp] at hmul
  have hcast : (((p : ℤ) * mwStep M n : ℤ) : ℤ_[p]) =
      ((M.m (mwBranch M n) * n - M.r (mwBranch M n) : ℤ) : ℤ_[p]) :=
    congrArg Int.cast hmul
  simpa only [Int.cast_mul, Int.cast_sub, Int.cast_natCast] using hcast.symm

/-- Exact compatibility of iterates of `mwPadic` with `mwIter` on `ℤ`. -/
theorem mwPadic_iter_intCast (M : MatthewsWattsMap) (hdp : M.d = p) (k : ℕ) (n : ℤ) :
    ((mwPadic M hdp)^[k]) (n : ℤ_[p]) = (mwIter M k n : ℤ_[p]) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, mwPadic_intCast, ih, mwIter_succ]

/-- `1`-step Lipschitz / `p^k`-congruence contraction of `mwPadic`:
`p^(k + 1) ∣ (x - y) → p^k ∣ (mwPadic M hdp x - mwPadic M hdp y)`. -/
theorem mwPadic_congr_pow (M : MatthewsWattsMap) (hdp : M.d = p) {k : ℕ} {x y : ℤ_[p]}
    (h : (p : ℤ_[p]) ^ (k + 1) ∣ (x - y)) :
    (p : ℤ_[p]) ^ k ∣ (mwPadic M hdp x - mwPadic M hdp y) := by
  have hp_dvd : (p : ℤ_[p]) ∣ (x - y) := dvd_trans ⟨(p : ℤ_[p]) ^ k, by ring⟩ h
  have hbr : mwBranchPadic M hdp x = mwBranchPadic M hdp y := by
    apply Fin.ext
    change (padicDigit p x).val = (padicDigit p y).val
    exact congrArg Fin.val ((padicDigit_eq_iff x y).mpr hp_dvd)
  have hmul : (p : ℤ_[p]) ^ (k + 1) ∣ (p : ℤ_[p]) * (mwPadic M hdp x - mwPadic M hdp y) := by
    have heq : (p : ℤ_[p]) * (mwPadic M hdp x - mwPadic M hdp y) =
        (M.m (mwBranchPadic M hdp y) : ℤ_[p]) * (x - y) := by
      rw [mul_sub, p_mul_mwPadic, p_mul_mwPadic, hbr]; ring
    rw [heq]
    exact dvd_mul_of_dvd_right h _
  rcases hmul with ⟨c, hc⟩
  refine ⟨c, ?_⟩
  apply mul_left_cancel₀ prime_ne_zero_padic
  calc (p : ℤ_[p]) * (mwPadic M hdp x - mwPadic M hdp y)
      = (p : ℤ_[p]) ^ (k + 1) * c := hc
    _ = (p : ℤ_[p]) * ((p : ℤ_[p]) ^ k * c) := by ring

theorem mwPadic_iter_congr_pow (M : MatthewsWattsMap) (hdp : M.d = p) (j k : ℕ) {x y : ℤ_[p]}
    (h : (p : ℤ_[p]) ^ (j + k) ∣ (x - y)) :
    (p : ℤ_[p]) ^ k ∣ (((mwPadic M hdp)^[j]) x - ((mwPadic M hdp)^[j]) y) := by
  induction j generalizing x y with
  | zero => simpa using h
  | succ j ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    exact ih (mwPadic_congr_pow M hdp (by rwa [show j + k + 1 = j + 1 + k by omega]))

/-- **Continuity of `mwPadic M hdp` on `ℤ_[p]`** (balls of radius `p^{-(k+1)}` map into balls of
radius `p^{-k}`). -/
theorem continuous_mwPadic (M : MatthewsWattsMap) (hdp : M.d = p) :
    Continuous (mwPadic M hdp) := by
  rw [Metric.continuous_iff]
  intro x ε hε
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr prime_pos_padic
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by have := prime_ge_two_padic (p := p); omega : 1 < p)
  have hinv_lt1 : (1 / (p : ℝ)) < 1 := (div_lt_one hp_pos).mpr hp_gt1
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (p : ℝ) ^ (-(k : ℤ)) < ε := by
    have htend : Filter.Tendsto (fun k : ℕ => ((1 / (p : ℝ)) ^ k)) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hinv_lt1
    rw [Metric.tendsto_atTop] at htend
    rcases htend ε hε with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hspec := hk k le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hspec
    have hpow : (p : ℝ) ^ (-(k : ℤ)) = (1 / (p : ℝ)) ^ k := by
      rw [zpow_neg, zpow_natCast, one_div, inv_pow]
    rwa [hpow]
  refine ⟨(p : ℝ) ^ (-((k + 1 : ℕ) : ℤ)), by positivity, fun y hy => ?_⟩
  rw [dist_eq_norm] at hy ⊢
  have hdvd : (p : ℤ_[p]) ^ (k + 1) ∣ (y - x) := by
    rw [p_pow_dvd_iff_toZModPow, ← norm_sub_le_p_pow_iff]
    exact le_of_lt hy
  have hstep := mwPadic_congr_pow M hdp hdvd
  have hle : ‖mwPadic M hdp y - mwPadic M hdp x‖ ≤ (p : ℝ) ^ (-(k : ℤ)) := by
    rw [norm_sub_le_p_pow_iff, ← p_pow_dvd_iff_toZModPow]
    exact hstep
  exact lt_of_le_of_lt hle hk

/-- **Exact `p`-to-`1` Preimage Structure & Surjectivity of `mwPadic M hdp`** (for every coprime `M`):
for every `y : ℤ_[p]` and every branch `i : Fin M.d`, there exists a UNIQUE `x : ℤ_[p]` with
`mwBranchPadic M hdp x = i` and `mwPadic M hdp x = y`. -/
theorem mwPadic_existsUnique_branch_preimage (M : MatthewsWattsMap) (hdp : M.d = p)
    (hcop : M.IsCoprime) (y : ℤ_[p]) (i : Fin M.d) :
    ∃! x : ℤ_[p], mwBranchPadic M hdp x = i ∧ mwPadic M hdp x = y := by
  have hcop_i : Nat.Coprime (M.m i).natAbs p := by
    rw [← hdp]; exact M.coprime_natAbs hcop i
  have hu : IsUnit (M.m i : ℤ_[p]) := isUnit_intCast_of_coprime_p hcop_i
  let mInv : ℤ_[p] := ((hu.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p])
  have hmInv_mul : (M.m i : ℤ_[p]) * mInv = 1 := by
    change ((hu.unit : ℤ_[p]ˣ) : ℤ_[p]) * ((hu.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) = 1
    exact Units.mul_inv hu.unit
  let x : ℤ_[p] := mInv * ((p : ℤ_[p]) * y + (M.r i : ℤ_[p]))
  have hmx : (M.m i : ℤ_[p]) * x = (p : ℤ_[p]) * y + (M.r i : ℤ_[p]) := by
    dsimp only [x]; rw [← mul_assoc, hmInv_mul, one_mul]
  have hbr : mwBranchPadic M hdp x = i := by
    have hcong : (M.m i * (i.val : ℤ) - M.r i) % (p : ℤ) = 0 := by
      have h0 := M.hcong i
      have hdpZ : (M.d : ℤ) = (p : ℤ) := by exact_mod_cast hdp
      exact hdpZ ▸ h0
    rcases Int.dvd_of_emod_eq_zero hcong with ⟨q, hq⟩
    have hq' : (M.m i : ℤ_[p]) * (i.val : ℤ_[p]) - (M.r i : ℤ_[p]) = (p : ℤ_[p]) * (q : ℤ_[p]) := by
      have : ((M.m i * (i.val : ℤ) - M.r i : ℤ) : ℤ_[p]) = (((p : ℤ) * q : ℤ) : ℤ_[p]) :=
        congrArg Int.cast hq
      simpa only [Int.cast_sub, Int.cast_mul, Int.cast_natCast] using this
    have hdiff : (p : ℤ_[p]) ∣ (x - (i.val : ℤ_[p])) := by
      refine ⟨mInv * (y - (q : ℤ_[p])), ?_⟩
      have hmul_eq : (M.m i : ℤ_[p]) * (x - (i.val : ℤ_[p])) = (p : ℤ_[p]) * (y - (q : ℤ_[p])) := by
        linear_combination hmx - hq'
      calc x - (i.val : ℤ_[p])
          = mInv * ((M.m i : ℤ_[p]) * (x - (i.val : ℤ_[p]))) := by
            rw [← mul_assoc, mul_comm mInv, hmInv_mul, one_mul]
        _ = mInv * ((p : ℤ_[p]) * (y - (q : ℤ_[p]))) := by rw [hmul_eq]
        _ = (p : ℤ_[p]) * (mInv * (y - (q : ℤ_[p]))) := by ring
    apply Fin.ext
    change (padicDigit p x).val = i.val
    have hdig : padicDigit p x = Fin.cast hdp i := padicDigit_eq_of_dvd hdiff
    exact congrArg Fin.val hdig
  refine ⟨x, ⟨hbr, ?_⟩, ?_⟩
  · apply mul_left_cancel₀ prime_ne_zero_padic
    rw [p_mul_mwPadic, hbr, hmx]; ring
  · rintro x' ⟨hbr', hstep'⟩
    have hmx' : (M.m i : ℤ_[p]) * x' = (p : ℤ_[p]) * y + (M.r i : ℤ_[p]) := by
      have h1 := p_mul_mwPadic M hdp x'
      rw [hbr', hstep'] at h1
      linear_combination -h1
    calc x' = mInv * ((M.m i : ℤ_[p]) * x') := by rw [← mul_assoc, mul_comm mInv, hmInv_mul, one_mul]
      _ = mInv * ((p : ℤ_[p]) * y + (M.r i : ℤ_[p])) := by rw [hmx']

/-- Exact `p`-to-`1` preimage cardinality: `{x : ℤ_[p] | mwPadic M hdp x = y}.ncard = p`. -/
theorem mwPadic_preimage_ncard (M : MatthewsWattsMap) (hdp : M.d = p)
    (hcop : M.IsCoprime) (y : ℤ_[p]) :
    {x : ℤ_[p] | mwPadic M hdp x = y}.Finite ∧
      {x : ℤ_[p] | mwPadic M hdp x = y}.ncard = p := by
  let f : Fin M.d → ℤ_[p] := fun i =>
    Classical.choose (mwPadic_existsUnique_branch_preimage M hdp hcop y i)
  have hf_spec : ∀ i : Fin M.d, mwBranchPadic M hdp (f i) = i ∧ mwPadic M hdp (f i) = y := fun i =>
    (Classical.choose_spec (mwPadic_existsUnique_branch_preimage M hdp hcop y i)).1
  have hinj : Function.Injective f := fun i₁ i₂ h => by
    have := congrArg (mwBranchPadic M hdp) h
    rwa [(hf_spec i₁).1, (hf_spec i₂).1] at this
  have hrange : Set.range f = {x : ℤ_[p] | mwPadic M hdp x = y} := by
    ext x; simp only [Set.mem_range, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨i, rfl⟩; exact (hf_spec i).2
    · intro hx
      refine ⟨mwBranchPadic M hdp x, ?_⟩
      exact ((Classical.choose_spec (mwPadic_existsUnique_branch_preimage M hdp hcop y
        (mwBranchPadic M hdp x))).2 x ⟨rfl, hx⟩).symm
  rw [← hrange]
  refine ⟨Set.finite_range f, ?_⟩
  rw [← Set.image_univ, Set.ncard_image_of_injective Set.univ hinj, Set.ncard_univ, Nat.card_fin, hdp]

theorem mwPadic_surjective (M : MatthewsWattsMap) (hdp : M.d = p) (hcop : M.IsCoprime) :
    Function.Surjective (mwPadic M hdp) := fun y => by
  rcases mwPadic_existsUnique_branch_preimage M hdp hcop y ⟨0, M.d_pos⟩ with ⟨x, ⟨_, hxy⟩, _⟩
  exact ⟨x, hxy⟩

end PadicLiftAndShift

/-!
## §2. Universal `p`-Adic Conjugacy Isometry `mwPadicConj M hdp : ℤ_[p] ≃ ℤ_[p]`
-/

section UniversalPadicConjugacy

variable {p : ℕ} [Fact (Nat.Prime p)]

/-- Base-`p` digit packing of a finite digit word `w : Fin k → Fin p` into `ℕ`. -/
def packDigits (p k : ℕ) (w : Fin k → Fin p) : ℕ :=
  ∑ j : Fin k, (w j).val * p ^ j.val

omit [Fact (Nat.Prime p)] in
theorem packDigits_lt (k : ℕ) (w : Fin k → Fin p) : packDigits p k w < p ^ k := by
  induction k with
  | zero => simp [packDigits]
  | succ k ih =>
    unfold packDigits
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have hih : (∑ i : Fin k, (w i.castSucc).val * p ^ i.val) < p ^ k := ih (fun i => w i.castSucc)
    have hlast : (w (Fin.last k)).val + 1 ≤ p := (w (Fin.last k)).isLt
    have hmul : ((w (Fin.last k)).val + 1) * p ^ k ≤ p * p ^ k := Nat.mul_le_mul_right _ hlast
    rw [add_mul, one_mul] at hmul
    rw [pow_succ']
    omega

theorem packDigits_injective (k : ℕ) : Function.Injective (packDigits p k) := by
  induction k with
  | zero =>
    intro w₁ w₂ _; funext i; exact Fin.elim0 i
  | succ k ih =>
    intro w₁ w₂ heq
    unfold packDigits at heq
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at heq
    simp only [Fin.val_castSucc, Fin.val_last] at heq
    have hlt1 : (∑ i : Fin k, (w₁ i.castSucc).val * p ^ i.val) < p ^ k :=
      packDigits_lt k (fun i => w₁ i.castSucc)
    have hlt2 : (∑ i : Fin k, (w₂ i.castSucc).val * p ^ i.val) < p ^ k :=
      packDigits_lt k (fun i => w₂ i.castSucc)
    have hdiv := congrArg (· / p ^ k) heq
    rw [Nat.add_mul_div_right _ _ (Nat.pow_pos prime_pos_padic),
        Nat.add_mul_div_right _ _ (Nat.pow_pos prime_pos_padic),
        Nat.div_eq_of_lt hlt1, Nat.div_eq_of_lt hlt2, zero_add, zero_add] at hdiv
    have hlast : w₁ (Fin.last k) = w₂ (Fin.last k) := Fin.ext hdiv
    have hinit : packDigits p k (fun i => w₁ i.castSucc) = packDigits p k (fun i => w₂ i.castSucc) := by
      unfold packDigits; dsimp only; rw [hlast] at heq; omega
    have hfun := ih hinit
    funext i
    refine Fin.lastCases hlast (fun j => congrFun hfun j) i

theorem packDigits_unpack (k n : ℕ) (hn : n < p ^ k) :
    packDigits p k (fun i => ⟨(n / p ^ i.val) % p, Nat.mod_lt _ prime_pos_padic⟩) = n := by
  induction k generalizing n with
  | zero => simp only [pow_zero] at hn; simp [packDigits]; omega
  | succ k ih =>
    unfold packDigits
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have hmod_lt : n % p ^ k < p ^ k := Nat.mod_lt n (Nat.pow_pos prime_pos_padic)
    have hdiv_lt : n / p ^ k < p := by
      rw [pow_succ] at hn; exact Nat.div_lt_of_lt_mul (by linarith)
    have hprefix :
        (∑ i : Fin k, ((n / p ^ i.val) % p) * p ^ i.val) = n % p ^ k := by
      have hih := ih (n % p ^ k) hmod_lt
      unfold packDigits at hih
      rw [← hih]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      have hdvd : p ^ i.val * p ∣ p ^ k := by
        refine ⟨p ^ (k - i.val - 1), ?_⟩
        have hk1 : k = i.val + 1 + (k - i.val - 1) := by omega
        conv_lhs => rw [hk1, pow_add, pow_add, pow_one]
      rcases hdvd with ⟨t, ht⟩
      have hdm := (Nat.mod_add_div n (p ^ k)).symm
      have heq : n = n % p ^ k + p ^ i.val * (p * (t * (n / p ^ k))) := by
        calc n = n % p ^ k + p ^ k * (n / p ^ k) := hdm
          _ = n % p ^ k + (p ^ i.val * p * t) * (n / p ^ k) := by rw [ht]
          _ = n % p ^ k + p ^ i.val * (p * (t * (n / p ^ k))) := by ring
      have h1 : n / p ^ i.val = (n % p ^ k) / p ^ i.val + p * (t * (n / p ^ k)) := by
        conv_lhs => rw [heq]
        exact Nat.add_mul_div_left _ _ (Nat.pow_pos prime_pos_padic)
      rw [h1, Nat.add_mul_mod_self_left]
    rw [hprefix, Nat.mod_eq_of_lt hdiv_lt, mul_comm (n / p ^ k), Nat.mod_add_div]

/-- `k`-digit prefix integer of an infinite base-`p` digit sequence `d : ℕ → Fin p`. -/
def digitsPrefixNat (p : ℕ) (d : ℕ → Fin p) (k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range k, (d j).val * p ^ j

omit [Fact (Nat.Prime p)] in
theorem digitsPrefixNat_lt (d : ℕ → Fin p) (k : ℕ) : digitsPrefixNat p d k < p ^ k := by
  have heq : digitsPrefixNat p d k = packDigits p k (fun j => d j.val) := by
    unfold digitsPrefixNat packDigits
    exact (Fin.sum_univ_eq_sum_range (fun j => (d j).val * p ^ j) k).symm
  rw [heq]; exact packDigits_lt k _

omit [Fact (Nat.Prime p)] in
theorem digitsPrefixNat_dvd (d : ℕ → Fin p) (k : ℕ) :
    (p : ℤ) ^ k ∣ (digitsPrefixNat p d (k + 1) : ℤ) - (digitsPrefixNat p d k : ℤ) := by
  unfold digitsPrefixNat
  rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_mul, Nat.cast_pow]
  exact ⟨((d k).val : ℤ), by ring⟩

/-- The `p`-adic integer with infinite base-`p` digit sequence `d : ℕ → Fin p`. -/
noncomputable def padicOfDigits (p : ℕ) [Fact (Nat.Prime p)] (d : ℕ → Fin p) : ℤ_[p] :=
  PadicInt.ofIntSeq (fun k => (digitsPrefixNat p d k : ℤ))
    (PadicInt.isCauSeq_padicNorm_of_pow_dvd_sub (fun k => (digitsPrefixNat p d k : ℤ)) p
      (digitsPrefixNat_dvd d))

theorem toZModPow_padicOfDigits (d : ℕ → Fin p) (k : ℕ) :
    PadicInt.toZModPow k (padicOfDigits p d) = (digitsPrefixNat p d k : ZMod (p ^ k)) := by
  unfold padicOfDigits
  have h := PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub
    (fun k => (digitsPrefixNat p d k : ℤ)) p (digitsPrefixNat_dvd d) k
  simpa using h

theorem appr_padicOfDigits (d : ℕ → Fin p) (k : ℕ) :
    (padicOfDigits p d).appr k = digitsPrefixNat p d k := by
  have hmod := toZModPow_padicOfDigits d k
  rw [toZModPow_appr_p] at hmod
  have h := (ZMod.natCast_eq_natCast_iff' ((padicOfDigits p d).appr k) (digitsPrefixNat p d k) (p ^ k)).mp hmod
  rw [Nat.mod_eq_of_lt (PadicInt.appr_lt _ k), Nat.mod_eq_of_lt (digitsPrefixNat_lt d k)] at h
  exact h

theorem padicDigit_padicShift_iter_padicOfDigits (d : ℕ → Fin p) (j : ℕ) :
    padicDigit p (((padicShift p)^[j]) (padicOfDigits p d)) = d j := by
  apply Fin.ext
  rw [padicDigit_padicShift_iter_eq_appr (padicOfDigits p d) (Nat.lt_succ_self j),
      appr_padicOfDigits]
  unfold digitsPrefixNat
  have hlt : ∑ x ∈ Finset.range j, (d x).val * p ^ x < p ^ j := digitsPrefixNat_lt d j
  rw [Finset.sum_range_succ, Nat.add_mul_div_right _ _ (Nat.pow_pos prime_pos_padic),
      Nat.div_eq_of_lt hlt, zero_add, Nat.mod_eq_of_lt (d j).isLt]

/-- The `j`-th base-`p` orbit digit of `x : ℤ_[p]` under `mwPadic M hdp`. -/
noncomputable def mwOrbitDigit (M : MatthewsWattsMap) {p : ℕ} [Fact (Nat.Prime p)]
    (hdp : M.d = p) (x : ℤ_[p]) (j : ℕ) : Fin p :=
  padicDigit p (((mwPadic M hdp)^[j]) x)

/-- **Universal `p`-Adic Conjugacy Map `mwPadicConj M hdp : ℤ_[p] → ℤ_[p]`**:
sends `x ∈ ℤ_[p]` to the `p`-adic integer whose `j`-th base-`p` digit is
`padicDigit p ((mwPadic M hdp)^[j] x)`. -/
noncomputable def mwPadicConj (M : MatthewsWattsMap) {p : ℕ} [Fact (Nat.Prime p)]
    (hdp : M.d = p) (x : ℤ_[p]) : ℤ_[p] :=
  padicOfDigits p (mwOrbitDigit M hdp x)

theorem mwOrbitDigit_eq_mwWord_appr (M : MatthewsWattsMap) (hdp : M.d = p)
    {x : ℤ_[p]} {k j : ℕ} (hj : j < k) :
    mwOrbitDigit M hdp x j = Fin.cast hdp (mwWord M k (x.appr k : ℤ) ⟨j, hj⟩) := by
  have hsub : (p : ℤ_[p]) ^ (j + 1) ∣ (x - (x.appr k : ℤ_[p])) :=
    dvd_trans (pow_dvd_pow (p : ℤ_[p]) (by omega : j + 1 ≤ k)) (p_pow_dvd_sub_appr x k)
  have hiter := mwPadic_iter_congr_pow M hdp j 1 hsub
  rw [pow_one] at hiter
  have hint : ((x.appr k : ℕ) : ℤ_[p]) = ((x.appr k : ℤ) : ℤ_[p]) := by simp
  rw [hint, mwPadic_iter_intCast] at hiter
  have hdig : padicDigit p (((mwPadic M hdp)^[j]) x) =
      padicDigit p ((mwIter M j (x.appr k : ℤ) : ℤ) : ℤ_[p]) :=
    (padicDigit_eq_iff _ _).mpr hiter
  apply Fin.ext
  change (padicDigit p (((mwPadic M hdp)^[j]) x)).val = (mwBranch M (mwIter M j (x.appr k : ℤ))).val
  rw [hdig, padicDigit_intCast]
  unfold mwBranch
  simp [hdp]

theorem appr_mwPadicConj_eq_packDigits (M : MatthewsWattsMap) (hdp : M.d = p)
    (x : ℤ_[p]) (k : ℕ) :
    (mwPadicConj M hdp x).appr k =
      packDigits p k (fun j => Fin.cast hdp (mwWord M k (x.appr k : ℤ) j)) := by
  unfold mwPadicConj
  rw [appr_padicOfDigits]
  unfold digitsPrefixNat packDigits
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mwOrbitDigit_eq_mwWord_appr M hdp j.isLt]

/-- **Exact Mod-`p^k` Congruence Equivalence of `mwPadicConj`**:
`(p : ℤ_[p])^k ∣ (Φ_M(x) - Φ_M(y)) ↔ (p : ℤ_[p])^k ∣ (x - y)` for EVERY `k : ℕ`. -/
theorem mwPadicConj_dvd_iff (M : MatthewsWattsMap) (hdp : M.d = p) (hcop : M.IsCoprime)
    (k : ℕ) (x y : ℤ_[p]) :
    (p : ℤ_[p]) ^ k ∣ (mwPadicConj M hdp x - mwPadicConj M hdp y) ↔
      (p : ℤ_[p]) ^ k ∣ (x - y) := by
  rw [p_pow_dvd_iff_toZModPow, p_pow_dvd_iff_toZModPow,
      ← appr_eq_iff_toZModPow_p, ← appr_eq_iff_toZModPow_p,
      appr_mwPadicConj_eq_packDigits, appr_mwPadicConj_eq_packDigits]
  constructor
  · intro hpack
    have hvec := packDigits_injective k hpack
    have hword : mwWord M k (x.appr k : ℤ) = mwWord M k (y.appr k : ℤ) := by
      funext j
      have hj := congrFun hvec j
      exact Fin.ext (by simpa using congrArg Fin.val hj)
    let rx : Fin (M.d ^ k) := ⟨x.appr k, by rw [hdp]; exact PadicInt.appr_lt x k⟩
    let ry : Fin (M.d ^ k) := ⟨y.appr k, by rw [hdp]; exact PadicInt.appr_lt y k⟩
    have hfin : rx = ry := (mwWord_bijective_mod_pow M hcop k).1 hword
    exact congrArg Fin.val hfin
  · intro happr; rw [happr]

/-- **Universal `p`-Adic Norm Preservation**: `‖Φ_M(x) - Φ_M(y)‖ = ‖x - y‖` for ALL `x, y : ℤ_[p]`. -/
theorem norm_mwPadicConj_sub (M : MatthewsWattsMap) (hdp : M.d = p) (hcop : M.IsCoprime)
    (x y : ℤ_[p]) :
    ‖mwPadicConj M hdp x - mwPadicConj M hdp y‖ = ‖x - y‖ := by
  have hle_iff : ∀ k : ℕ, ‖mwPadicConj M hdp x - mwPadicConj M hdp y‖ ≤ (p : ℝ) ^ (-k : ℤ) ↔
      ‖x - y‖ ≤ (p : ℝ) ^ (-k : ℤ) := fun k => by
    rw [norm_sub_le_p_pow_iff, norm_sub_le_p_pow_iff, ← p_pow_dvd_iff_toZModPow,
        ← p_pow_dvd_iff_toZModPow]
    exact mwPadicConj_dvd_iff M hdp hcop k x y
  by_cases hxy : x - y = 0
  · have hxy' : x = y := sub_eq_zero.mp hxy
    subst hxy'; simp
  · have hPxy : mwPadicConj M hdp x - mwPadicConj M hdp y ≠ 0 := by
      intro h0
      have hdvd : ∀ k, (p : ℤ_[p]) ^ k ∣ (x - y) := fun k => by
        rw [← mwPadicConj_dvd_iff M hdp hcop, h0]; exact dvd_zero _
      have hxy0 : x = y := PadicInt.ext_of_toZModPow.mp fun k =>
        p_pow_dvd_iff_toZModPow.mp (hdvd k)
      exact hxy (sub_eq_zero.mpr hxy0)
    rw [PadicInt.norm_eq_zpow_neg_valuation hPxy, PadicInt.norm_eq_zpow_neg_valuation hxy]
    have hv1 : (x - y).valuation ≤ (mwPadicConj M hdp x - mwPadicConj M hdp y).valuation := by
      have hle : ‖x - y‖ ≤ (p : ℝ) ^ (-(x - y).valuation : ℤ) := by
        rw [PadicInt.norm_eq_zpow_neg_valuation hxy]
      have hleP := (hle_iff (x - y).valuation).mpr hle
      exact (PadicInt.norm_le_pow_iff_le_valuation _ hPxy _).mp (by simpa using hleP)
    have hv2 : (mwPadicConj M hdp x - mwPadicConj M hdp y).valuation ≤ (x - y).valuation := by
      have hleP : ‖mwPadicConj M hdp x - mwPadicConj M hdp y‖ ≤
          (p : ℝ) ^ (-(mwPadicConj M hdp x - mwPadicConj M hdp y).valuation : ℤ) := by
        rw [PadicInt.norm_eq_zpow_neg_valuation hPxy]
      have hle := (hle_iff _).mp hleP
      exact (PadicInt.norm_le_pow_iff_le_valuation _ hxy _).mp (by simpa using hle)
    rw [le_antisymm hv2 hv1]

/-- **Theorem 2.1 (`mwPadicConj_isometry`)**: `mwPadicConj M hdp : ℤ_[p] → ℤ_[p]` is a `p`-adic isometry. -/
theorem mwPadicConj_isometry (M : MatthewsWattsMap) (hdp : M.d = p) (hcop : M.IsCoprime) :
    Isometry (mwPadicConj M hdp) :=
  Isometry.of_dist_eq fun x y => by
    rw [dist_eq_norm, dist_eq_norm]
    exact norm_mwPadicConj_sub M hdp hcop x y

/-- Finite-precision inverse residue `invResMW M hdp hcop z k : Fin (M.d ^ k)` via `mwWordEquiv`. -/
noncomputable def invResMW (M : MatthewsWattsMap) {p : ℕ} [Fact (Nat.Prime p)]
    (hdp : M.d = p) (hcop : M.IsCoprime) (z : ℤ_[p]) (k : ℕ) : Fin (M.d ^ k) :=
  (mwWordEquiv M hcop k).symm (fun i =>
    Fin.cast hdp.symm ⟨(z.appr k / p ^ i.val) % p, Nat.mod_lt _ prime_pos_padic⟩)

theorem invResMW_spec (M : MatthewsWattsMap) (hdp : M.d = p) (hcop : M.IsCoprime)
    (z : ℤ_[p]) (k : ℕ) :
    mwWord M k ((invResMW M hdp hcop z k).val : ℤ) =
      fun i => Fin.cast hdp.symm ⟨(z.appr k / p ^ i.val) % p, Nat.mod_lt _ prime_pos_padic⟩ := by
  exact (mwWordEquiv M hcop k).apply_symm_apply _

theorem invResMW_dvd (M : MatthewsWattsMap) (hdp : M.d = p) (hcop : M.IsCoprime)
    (z : ℤ_[p]) (k : ℕ) :
    (p : ℤ) ^ k ∣ ((invResMW M hdp hcop z (k + 1)).val : ℤ) - ((invResMW M hdp hcop z k).val : ℤ) := by
  have hdpk : M.d ^ k = p ^ k := congrArg (· ^ k) hdp
  have hmod : (invResMW M hdp hcop z (k + 1)).val % p ^ k = (invResMW M hdp hcop z k).val := by
    let r₁ : Fin (M.d ^ k) :=
      ⟨(invResMW M hdp hcop z (k + 1)).val % p ^ k, hdpk.symm ▸ Nat.mod_lt _ (Nat.pow_pos prime_pos_padic)⟩
    have hword : mwWord M k (r₁.val : ℤ) = mwWord M k ((invResMW M hdp hcop z k).val : ℤ) := by
      have hmod_int : (r₁.val : ℤ) % (M.d : ℤ) ^ k = ((invResMW M hdp hcop z (k + 1)).val : ℤ) % (M.d : ℤ) ^ k := by
        dsimp only [r₁]
        have hdpkZ : (M.d : ℤ) ^ k = (p : ℤ) ^ k := by exact_mod_cast hdpk
        rw [hdpkZ]; exact_mod_cast Nat.mod_mod _ (p ^ k)
      rw [(mwWord_eq_iff_mod_pow M hcop k _ _).mpr hmod_int]
      funext i
      have h1 := congrFun (invResMW_spec M hdp hcop z (k + 1)) i.castSucc
      have h2 := congrFun (invResMW_spec M hdp hcop z k) i
      change mwWord M (k + 1) ((invResMW M hdp hcop z (k + 1)).val : ℤ) i.castSucc = _
      rw [h1, h2]
      apply Fin.ext
      change (z.appr (k + 1) / p ^ i.val) % p = (z.appr k / p ^ i.val) % p
      have hdvd : p ^ k ∣ z.appr (k + 1) - z.appr k :=
        PadicInt.dvd_appr_sub_appr z k (k + 1) (Nat.le_succ k)
      have hmono : z.appr k ≤ z.appr (k + 1) := PadicInt.appr_mono z (Nat.le_succ k)
      rcases hdvd with ⟨q, hq⟩
      have hsum : z.appr (k + 1) = z.appr k + p ^ k * q := by omega
      have hdivp : p ^ i.val * p ∣ p ^ k := by
        refine ⟨p ^ (k - i.val - 1), ?_⟩
        have hk1 : k = i.val + 1 + (k - i.val - 1) := by omega
        conv_lhs => rw [hk1, pow_add, pow_add, pow_one]
      rcases hdivp with ⟨t, ht⟩
      have hqeq : z.appr (k + 1) / p ^ i.val = z.appr k / p ^ i.val + p * (t * q) := by
        rw [hsum, ht, show z.appr k + p ^ i.val * p * t * q = z.appr k + p ^ i.val * (p * (t * q)) by ring,
            Nat.add_mul_div_left _ _ (Nat.pow_pos prime_pos_padic)]
      rw [hqeq, Nat.add_mul_mod_self_left]
    have hfin : r₁ = invResMW M hdp hcop z k := (mwWord_bijective_mod_pow M hcop k).1 hword
    exact congrArg Fin.val hfin
  have hdm := Nat.mod_add_div (invResMW M hdp hcop z (k + 1)).val (p ^ k)
  rw [hmod] at hdm
  refine ⟨((invResMW M hdp hcop z (k + 1)).val / p ^ k : ℤ), ?_⟩
  have hdmZ : ((invResMW M hdp hcop z k).val : ℤ) +
      (p : ℤ) ^ k * ((invResMW M hdp hcop z (k + 1)).val / p ^ k : ℤ) =
      ((invResMW M hdp hcop z (k + 1)).val : ℤ) := by exact_mod_cast hdm
  linarith

/-- Explicit projective-limit inverse `mwPadicConjInv M hdp hcop : ℤ_[p] → ℤ_[p]` of `mwPadicConj`. -/
noncomputable def mwPadicConjInv (M : MatthewsWattsMap) {p : ℕ} [Fact (Nat.Prime p)]
    (hdp : M.d = p) (hcop : M.IsCoprime) (z : ℤ_[p]) : ℤ_[p] :=
  PadicInt.ofIntSeq (fun k => ((invResMW M hdp hcop z k).val : ℤ))
    (PadicInt.isCauSeq_padicNorm_of_pow_dvd_sub (fun k => ((invResMW M hdp hcop z k).val : ℤ)) p
      (invResMW_dvd M hdp hcop z))

theorem mwPadicConj_comp_inv (M : MatthewsWattsMap) (hdp : M.d = p) (hcop : M.IsCoprime)
    (z : ℤ_[p]) :
    mwPadicConj M hdp (mwPadicConjInv M hdp hcop z) = z := by
  apply PadicInt.ext_of_toZModPow.mp
  intro k
  have hInv_mod : PadicInt.toZModPow k (mwPadicConjInv M hdp hcop z) =
      ((invResMW M hdp hcop z k).val : ZMod (p ^ k)) := by
    unfold mwPadicConjInv
    have h := PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub
      (fun k => ((invResMW M hdp hcop z k).val : ℤ)) p (invResMW_dvd M hdp hcop z) k
    simpa using h
  have hInv_appr : (mwPadicConjInv M hdp hcop z).appr k = (invResMW M hdp hcop z k).val := by
    rw [toZModPow_appr_p] at hInv_mod
    have hm := (ZMod.natCast_eq_natCast_iff' ((mwPadicConjInv M hdp hcop z).appr k)
      (invResMW M hdp hcop z k).val (p ^ k)).mp hInv_mod
    have hlt : (invResMW M hdp hcop z k).val < p ^ k :=
      (congrArg (· ^ k) hdp) ▸ (invResMW M hdp hcop z k).isLt
    rw [Nat.mod_eq_of_lt (PadicInt.appr_lt _ k), Nat.mod_eq_of_lt hlt] at hm
    exact hm
  rw [toZModPow_appr_p, appr_mwPadicConj_eq_packDigits, hInv_appr, invResMW_spec]
  have hcast_eq : (fun j : Fin k => Fin.cast hdp (Fin.cast hdp.symm
      (⟨(z.appr k / p ^ j.val) % p, Nat.mod_lt _ prime_pos_padic⟩ : Fin p))) =
      fun j : Fin k => ⟨(z.appr k / p ^ j.val) % p, Nat.mod_lt _ prime_pos_padic⟩ := by
    funext j; exact Fin.ext rfl
  rw [hcast_eq, packDigits_unpack k (z.appr k) (PadicInt.appr_lt z k), ← toZModPow_appr_p]

/-- **Theorem 2.2 (`mwPadicConj_bijective`)**: `mwPadicConj M hdp : ℤ_[p] → ℤ_[p]` is a bijection. -/
theorem mwPadicConj_bijective (M : MatthewsWattsMap) (hdp : M.d = p) (hcop : M.IsCoprime) :
    Function.Bijective (mwPadicConj M hdp) :=
  ⟨(mwPadicConj_isometry M hdp hcop).injective,
   fun z => ⟨mwPadicConjInv M hdp hcop z, mwPadicConj_comp_inv M hdp hcop z⟩⟩

theorem mwPadicConjInv_comp (M : MatthewsWattsMap) (hdp : M.d = p) (hcop : M.IsCoprime)
    (x : ℤ_[p]) :
    mwPadicConjInv M hdp hcop (mwPadicConj M hdp x) = x :=
  (mwPadicConj_bijective M hdp hcop).1 (mwPadicConj_comp_inv M hdp hcop (mwPadicConj M hdp x))

theorem norm_mwPadicConjInv_sub (M : MatthewsWattsMap) (hdp : M.d = p) (hcop : M.IsCoprime)
    (z₁ z₂ : ℤ_[p]) :
    ‖mwPadicConjInv M hdp hcop z₁ - mwPadicConjInv M hdp hcop z₂‖ = ‖z₁ - z₂‖ := by
  rw [← norm_mwPadicConj_sub M hdp hcop, mwPadicConj_comp_inv, mwPadicConj_comp_inv]

theorem mwPadicConjInv_isometry (M : MatthewsWattsMap) (hdp : M.d = p) (hcop : M.IsCoprime) :
    Isometry (mwPadicConjInv M hdp hcop) :=
  Isometry.of_dist_eq fun z₁ z₂ => by
    rw [dist_eq_norm, dist_eq_norm]; exact norm_mwPadicConjInv_sub M hdp hcop z₁ z₂

/-- **Theorem 2.3 (`mwPadicConj_semiconj`) — Universal `p`-Adic Topological Conjugacy to the
Bernoulli Shift**: `mwPadicConj M hdp (mwPadic M hdp x) = padicShift p (mwPadicConj M hdp x)`. -/
theorem mwPadicConj_semiconj (M : MatthewsWattsMap) (hdp : M.d = p) (x : ℤ_[p]) :
    mwPadicConj M hdp (mwPadic M hdp x) = padicShift p (mwPadicConj M hdp x) := by
  have hmain : (p : ℤ_[p]) * mwPadicConj M hdp (mwPadic M hdp x) +
      ((mwOrbitDigit M hdp x 0).val : ℤ_[p]) = mwPadicConj M hdp x := by
    apply PadicInt.ext_of_toZModPow.mp
    intro k
    rw [map_add, map_mul, map_natCast, map_natCast]
    unfold mwPadicConj
    rw [toZModPow_padicOfDigits, toZModPow_padicOfDigits]
    have hshift : digitsPrefixNat p (mwOrbitDigit M hdp x) (k + 1) =
        (mwOrbitDigit M hdp x 0).val + p * digitsPrefixNat p (mwOrbitDigit M hdp (mwPadic M hdp x)) k := by
      unfold digitsPrefixNat
      rw [Finset.sum_range_succ']
      simp only [pow_zero, mul_one]
      have htail :
          (∑ j ∈ Finset.range k, (mwOrbitDigit M hdp x (j + 1)).val * p ^ (j + 1)) =
            p * ∑ j ∈ Finset.range k, (mwOrbitDigit M hdp (mwPadic M hdp x) j).val * p ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hd : mwOrbitDigit M hdp x (j + 1) = mwOrbitDigit M hdp (mwPadic M hdp x) j := by
          unfold mwOrbitDigit; rw [Function.iterate_succ_apply]
        rw [hd, pow_succ']; ring
      rw [htail]; ring
    have hcong : (digitsPrefixNat p (mwOrbitDigit M hdp x) (k + 1) : ZMod (p ^ k)) =
        (digitsPrefixNat p (mwOrbitDigit M hdp x) k : ZMod (p ^ k)) := by
      unfold digitsPrefixNat
      rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero]
    rw [← hcong, hshift]
    push_cast; ring
  have hdig : padicDigit p (mwPadicConj M hdp x) = mwOrbitDigit M hdp x 0 := by
    apply padicDigit_eq_of_dvd
    refine ⟨mwPadicConj M hdp (mwPadic M hdp x), ?_⟩
    linear_combination -hmain
  apply mul_left_cancel₀ prime_ne_zero_padic
  have hsh := p_mul_padicShift_add_digit (mwPadicConj M hdp x)
  rw [hdig] at hsh
  linear_combination hmain - hsh

/-- Iterated universal conjugacy: `Φ_M((mwPadic M hdp)^[k] x) = (padicShift p)^[k] (Φ_M x)`. -/
theorem mwPadicConj_semiconj_iter (M : MatthewsWattsMap) (hdp : M.d = p) (k : ℕ) (x : ℤ_[p]) :
    mwPadicConj M hdp (((mwPadic M hdp)^[k]) x) = ((padicShift p)^[k]) (mwPadicConj M hdp x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, mwPadicConj_semiconj]

/-- **Theorem 2.4 (`mwPadicConj_homeomorph`)**: bundled `p`-adic isometric `Homeomorph ℤ_[p] ℤ_[p]`. -/
noncomputable def mwPadicConj_homeomorph (M : MatthewsWattsMap) {p : ℕ} [Fact (Nat.Prime p)]
    (hdp : M.d = p) (hcop : M.IsCoprime) : ℤ_[p] ≃ₜ ℤ_[p] where
  toFun := mwPadicConj M hdp
  invFun := mwPadicConjInv M hdp hcop
  left_inv := mwPadicConjInv_comp M hdp hcop
  right_inv := mwPadicConj_comp_inv M hdp hcop
  continuous_toFun := (mwPadicConj_isometry M hdp hcop).continuous
  continuous_invFun := (mwPadicConjInv_isometry M hdp hcop).continuous

/-- Depth-`m` clopen cylinder set in `ℤ_[p]` cut out by `S ⊆ ZMod (p^m)`. -/
def cylinderSetP (p : ℕ) [Fact (Nat.Prime p)] (m : ℕ) (S : Finset (ZMod (p ^ m))) : Set ℤ_[p] :=
  {x : ℤ_[p] | PadicInt.toZModPow m x ∈ S}

/-- Exact rational `p`-adic Haar measure of a depth-`m` clopen cylinder: `S.card / p^m`. -/
def haarClopenP (p m : ℕ) (S : Finset (ZMod (p ^ m))) : ℚ :=
  (S.card : ℚ) / (p ^ m : ℚ)

/-- Induced bijection on `ZMod (p^m)` from `mwPadicConj M hdp`. -/
noncomputable def mwConjPermMod (M : MatthewsWattsMap) {p : ℕ} [Fact (Nat.Prime p)]
    (hdp : M.d = p) (hcop : M.IsCoprime) (m : ℕ) : ZMod (p ^ m) ≃ ZMod (p ^ m) :=
  letI : NeZero (p ^ m) := ⟨(Nat.pow_pos prime_pos_padic).ne'⟩
  { toFun := fun r => PadicInt.toZModPow m (mwPadicConj M hdp (r.val : ℤ_[p]))
    invFun := fun s => PadicInt.toZModPow m (mwPadicConjInv M hdp hcop (s.val : ℤ_[p]))
    left_inv := fun r => by
      dsimp only
      have h1 : PadicInt.toZModPow m (mwPadicConj M hdp (r.val : ℤ_[p])) =
          PadicInt.toZModPow m (((PadicInt.toZModPow m (mwPadicConj M hdp (r.val : ℤ_[p]))).val : ℕ) : ℤ_[p]) := by
        rw [map_natCast, ZMod.natCast_zmod_val]
      have h2 := (mwPadicConj_dvd_iff M hdp hcop m
        (mwPadicConjInv M hdp hcop (((PadicInt.toZModPow m (mwPadicConj M hdp (r.val : ℤ_[p]))).val : ℕ) : ℤ_[p]))
        (r.val : ℤ_[p])).mp
        (by rw [mwPadicConj_comp_inv, p_pow_dvd_iff_toZModPow]; exact h1.symm)
      rw [p_pow_dvd_iff_toZModPow] at h2
      rw [h2, map_natCast, ZMod.natCast_zmod_val]
    right_inv := fun s => by
      dsimp only
      have h1 : PadicInt.toZModPow m (mwPadicConjInv M hdp hcop (s.val : ℤ_[p])) =
          PadicInt.toZModPow m (((PadicInt.toZModPow m (mwPadicConjInv M hdp hcop (s.val : ℤ_[p]))).val : ℕ) : ℤ_[p]) := by
        rw [map_natCast, ZMod.natCast_zmod_val]
      have h2 := (mwPadicConj_dvd_iff M hdp hcop m
        (((PadicInt.toZModPow m (mwPadicConjInv M hdp hcop (s.val : ℤ_[p]))).val : ℕ) : ℤ_[p])
        (mwPadicConjInv M hdp hcop (s.val : ℤ_[p]))).mpr
        (by rw [p_pow_dvd_iff_toZModPow]; exact h1.symm)
      rw [mwPadicConj_comp_inv, p_pow_dvd_iff_toZModPow] at h2
      rw [h2, map_natCast, ZMod.natCast_zmod_val] }

theorem mwConjPermMod_toZModPow (M : MatthewsWattsMap) (hdp : M.d = p) (hcop : M.IsCoprime)
    (m : ℕ) (x : ℤ_[p]) :
    mwConjPermMod M hdp hcop m (PadicInt.toZModPow m x) =
      PadicInt.toZModPow m (mwPadicConj M hdp x) := by
  have : NeZero (p ^ m) := ⟨(Nat.pow_pos prime_pos_padic).ne'⟩
  dsimp only [mwConjPermMod, Equiv.coe_fn_mk]
  rw [← p_pow_dvd_iff_toZModPow, mwPadicConj_dvd_iff M hdp hcop, p_pow_dvd_iff_toZModPow,
      map_natCast, ZMod.natCast_zmod_val]

/-- Exact `p`-adic Haar measure preservation of `mwPadic M hdp` on every clopen cylinder `mod p^m`. -/
theorem mwPadic_preserves_haarClopenP (M : MatthewsWattsMap) (hdp : M.d = p) (hcop : M.IsCoprime)
    (m : ℕ) (S : Finset (ZMod (p ^ m))) :
    ∃ S' : Finset (ZMod (p ^ (m + 1))),
      mwPadic M hdp ⁻¹' cylinderSetP p m S = cylinderSetP p (m + 1) S' ∧
      haarClopenP p (m + 1) S' = haarClopenP p m S := by
  have : NeZero (p ^ (m + 1)) := ⟨(Nat.pow_pos prime_pos_padic).ne'⟩
  have : NeZero (p ^ m) := ⟨(Nat.pow_pos prime_pos_padic).ne'⟩
  let T : Finset (ZMod (p ^ m)) := S.map (mwConjPermMod M hdp hcop m).toEmbedding
  let U : Finset (ZMod (p ^ (m + 1))) :=
    Finset.univ.filter fun r : ZMod (p ^ (m + 1)) => ((r.val / p : ℕ) : ZMod (p ^ m)) ∈ T
  let S' : Finset (ZMod (p ^ (m + 1))) := U.map (mwConjPermMod M hdp hcop (m + 1)).symm.toEmbedding
  have hU_card : U.card = p * T.card := by
    let g : Fin p × ZMod (p ^ m) → ZMod (p ^ (m + 1)) :=
      fun q => ((q.1.val + p * q.2.val : ℕ) : ZMod (p ^ (m + 1)))
    have hlt : ∀ q : Fin p × ZMod (p ^ m), q.1.val + p * q.2.val < p ^ (m + 1) := fun ⟨a, b⟩ => by
      have ha : a.val < p := a.isLt
      have hb : b.val + 1 ≤ p ^ m := ZMod.val_lt b
      rw [pow_succ']
      nlinarith
    have hinj : Function.Injective g := by
      intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ heq
      dsimp only [g] at heq
      have hm := (ZMod.natCast_eq_natCast_iff' _ _ (p ^ (m + 1))).mp heq
      rw [Nat.mod_eq_of_lt (hlt ⟨a₁, b₁⟩), Nat.mod_eq_of_lt (hlt ⟨a₂, b₂⟩)] at hm
      dsimp only at hm
      have hdiv := congrArg (· / p) hm
      rw [Nat.add_mul_div_left _ _ prime_pos_padic, Nat.add_mul_div_left _ _ prime_pos_padic,
          Nat.div_eq_of_lt a₁.isLt, Nat.div_eq_of_lt a₂.isLt, zero_add, zero_add] at hdiv
      have hb : b₁ = b₂ := ZMod.val_injective (p ^ m) hdiv
      subst hb
      exact Prod.ext (Fin.ext (Nat.add_right_cancel hm)) rfl
    have himg : ((Finset.univ : Finset (Fin p)) ×ˢ T).image g = U := by
      ext r
      simp only [Finset.mem_image, Finset.mem_product, Finset.mem_univ, true_and, U, Finset.mem_filter]
      constructor
      · rintro ⟨⟨a, b⟩, hbT, rfl⟩
        dsimp only [g]
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (hlt ⟨a, b⟩),
            Nat.add_mul_div_left _ _ prime_pos_padic, Nat.div_eq_of_lt a.isLt, zero_add,
            ZMod.natCast_zmod_val]
        exact hbT
      · intro hr
        let a : Fin p := ⟨r.val % p, Nat.mod_lt _ prime_pos_padic⟩
        let b : ZMod (p ^ m) := ((r.val / p : ℕ) : ZMod (p ^ m))
        have hdiv_lt : r.val / p < p ^ m :=
          Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (ZMod.val_lt r) (pow_succ' p m))
        have hb_val : b.val = r.val / p := by
          dsimp only [b]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hdiv_lt]
        refine ⟨(a, b), hr, ?_⟩
        dsimp only [g, a]; rw [hb_val, Nat.mod_add_div, ZMod.natCast_zmod_val]
    rw [← himg, Finset.card_image_of_injective _ hinj, Finset.card_product, Finset.card_univ, Fintype.card_fin]
  refine ⟨S', ?_, ?_⟩
  · ext x
    simp only [Set.mem_preimage, cylinderSetP, Set.mem_ofPred_eq, S',
      Finset.mem_map, Equiv.coe_toEmbedding]
    have hleft : PadicInt.toZModPow m (mwPadic M hdp x) ∈ S ↔
        PadicInt.toZModPow m (padicShift p (mwPadicConj M hdp x)) ∈ T := by
      rw [← mwPadicConj_semiconj, ← mwConjPermMod_toZModPow M hdp hcop m]
      simp only [T, Finset.mem_map, Equiv.coe_toEmbedding]
      exact ⟨fun h => ⟨_, h, rfl⟩, fun ⟨a, ha, heq⟩ => ((mwConjPermMod M hdp hcop m).injective heq) ▸ ha⟩
    rw [hleft]
    have hshift_iff : PadicInt.toZModPow m (padicShift p (mwPadicConj M hdp x)) ∈ T ↔
        PadicInt.toZModPow (m + 1) (mwPadicConj M hdp x) ∈ U := by
      simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
      have hval : (PadicInt.toZModPow (m + 1) (mwPadicConj M hdp x)).val =
          (mwPadicConj M hdp x).appr (m + 1) := by
        rw [toZModPow_appr_p, ZMod.val_natCast, Nat.mod_eq_of_lt (PadicInt.appr_lt _ _)]
      have hap := appr_padicShift_iter (mwPadicConj M hdp x) 1 m
      simp only [Function.iterate_one, pow_one, add_comm 1 m] at hap
      rw [hval, ← hap, ← toZModPow_appr_p]
    rw [hshift_iff]
    constructor
    · intro hU
      refine ⟨PadicInt.toZModPow (m + 1) (mwPadicConj M hdp x), hU, ?_⟩
      rw [← mwConjPermMod_toZModPow M hdp hcop (m + 1), Equiv.symm_apply_apply]
    · rintro ⟨a, haU, haeq⟩
      have hPhi_eq : PadicInt.toZModPow (m + 1) (mwPadicConj M hdp x) = a := by
        rw [← mwConjPermMod_toZModPow M hdp hcop (m + 1), ← haeq, Equiv.apply_symm_apply]
      rwa [hPhi_eq]
  · unfold haarClopenP
    simp only [S', U, T, Finset.card_map, hU_card]
    rw [pow_succ']
    have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr prime_pos_padic.ne'
    push_cast
    field_simp [hp_ne]

end UniversalPadicConjugacy

/-!
## §3. Universal `p`-Adic Devaney Chaos, Exact `k`-Mixing, Continuous Ergodicity, & Moreau/Witt Orbits
-/

section PadicChaosMixingAndMoreau

variable {p : ℕ} [Fact (Nat.Prime p)]

/-- **Theorem 3.1 (`mwPadic_exact_mixing`) — Exact Finite-Time Topological Mixing**:
for every `x, y : ℤ_[p]` and every `m ≤ n`, there exists `z ∈ Metric.closedBall x (p^(-m))`
mapping EXACTLY onto `y` at step `n`: `((mwPadic M hdp)^[n]) z = y`! -/
theorem mwPadic_exact_mixing (M : MatthewsWattsMap) (hdp : M.d = p) (hcop : M.IsCoprime)
    (x y : ℤ_[p]) (m n : ℕ) (hmn : m ≤ n) :
    ∃ z ∈ Metric.closedBall x ((p : ℝ) ^ (-(m : ℤ))),
      ((mwPadic M hdp)^[n]) z = y := by
  let a : ℕ := (mwPadicConj M hdp x).appr m
  let w : ℤ_[p] := (a : ℤ_[p]) + (p : ℤ_[p]) ^ n * mwPadicConj M hdp y
  let z : ℤ_[p] := mwPadicConjInv M hdp hcop w
  have ha_lt : a < p ^ n := lt_of_lt_of_le (PadicInt.appr_lt (mwPadicConj M hdp x) m)
    (Nat.pow_le_pow_right prime_pos_padic hmn)
  have hz_ball : z ∈ Metric.closedBall x ((p : ℝ) ^ (-(m : ℤ))) := by
    rw [Metric.mem_closedBall, dist_eq_norm, ← norm_mwPadicConj_sub M hdp hcop,
        mwPadicConj_comp_inv, norm_sub_le_p_pow_iff]
    dsimp only [w]
    rw [map_add, map_mul, map_pow, toZModPow_appr_p (mwPadicConj M hdp x) m]
    have hpm_dvd : p ^ m ∣ p ^ n := Nat.pow_dvd_pow p hmn
    have hpn_zero : (PadicInt.toZModPow m (p : ℤ_[p])) ^ n = 0 := by
      have hcast : (PadicInt.toZModPow m (p : ℤ_[p])) ^ n = ((p ^ n : ℕ) : ZMod (p ^ m)) := by
        rw [← map_pow, show (p : ℤ_[p]) ^ n = ((p ^ n : ℕ) : ℤ_[p]) by norm_cast, map_natCast]
      rw [hcast, ZMod.natCast_eq_zero_iff]
      exact hpm_dvd
    rw [hpn_zero, zero_mul, add_zero]
    simp [a]
  have hz_hit : ((mwPadic M hdp)^[n]) z = y := by
    apply (mwPadicConj_bijective M hdp hcop).1
    rw [mwPadicConj_semiconj_iter, mwPadicConj_comp_inv]
    exact padicShift_iter_nat_add_p_pow_mul n a ha_lt (mwPadicConj M hdp y)
  exact ⟨z, hz_ball, hz_hit⟩

/-- Exact `k`-mixing ball surjectivity: `((mwPadic M hdp)^[k])` maps every closed ball of radius
`p^(-k)` surjectively onto ALL of `ℤ_[p]`. -/
theorem mwPadic_ball_surj (M : MatthewsWattsMap) (hdp : M.d = p) (hcop : M.IsCoprime)
    (x : ℤ_[p]) (k : ℕ) :
    Set.SurjOn ((mwPadic M hdp)^[k]) (Metric.closedBall x ((p : ℝ) ^ (-(k : ℤ)))) Set.univ := by
  intro y _
  rcases mwPadic_exact_mixing M hdp hcop x y k k le_rfl with ⟨z, hz, hzy⟩
  exact ⟨z, hz, hzy⟩

/-- **Exact Finite-Time Clopen Strong Mixing on `ℤ_[p]`**:
for every two clopen cylinders `(m₁, S₁)` and `(m₂, S₂)` and every `k ≥ m₁`,
`cylinderSetP p m₁ S₁ ∩ ((mwPadic M hdp)^[k])⁻¹(cylinderSetP p m₂ S₂)` is a depth-`(k + m₂)`
clopen cylinder of exact rational Haar measure `haarClopenP p m₁ S₁ * haarClopenP p m₂ S₂`! -/
theorem mwPadic_clopen_exact_mixing (M : MatthewsWattsMap) (hdp : M.d = p) (hcop : M.IsCoprime)
    (m₁ : ℕ) (S₁ : Finset (ZMod (p ^ m₁))) (m₂ : ℕ) (S₂ : Finset (ZMod (p ^ m₂)))
    (k : ℕ) (hk : m₁ ≤ k) :
    ∃ S_mix : Finset (ZMod (p ^ (k + m₂))),
      cylinderSetP p m₁ S₁ ∩ ((mwPadic M hdp)^[k]) ⁻¹' cylinderSetP p m₂ S₂ =
        cylinderSetP p (k + m₂) S_mix ∧
      haarClopenP p (k + m₂) S_mix = haarClopenP p m₁ S₁ * haarClopenP p m₂ S₂ := by
  have : NeZero (p ^ (k + m₂)) := ⟨(Nat.pow_pos prime_pos_padic).ne'⟩
  have : NeZero (p ^ m₁) := ⟨(Nat.pow_pos prime_pos_padic).ne'⟩
  have : NeZero (p ^ m₂) := ⟨(Nat.pow_pos prime_pos_padic).ne'⟩
  let T₁ : Finset (ZMod (p ^ m₁)) := S₁.map (mwConjPermMod M hdp hcop m₁).toEmbedding
  let T₂ : Finset (ZMod (p ^ m₂)) := S₂.map (mwConjPermMod M hdp hcop m₂).toEmbedding
  let U : Finset (ZMod (p ^ (k + m₂))) :=
    Finset.univ.filter fun r : ZMod (p ^ (k + m₂)) =>
      ((r.val % p ^ m₁ : ℕ) : ZMod (p ^ m₁)) ∈ T₁ ∧
      ((r.val / p ^ k : ℕ) : ZMod (p ^ m₂)) ∈ T₂
  let S_mix : Finset (ZMod (p ^ (k + m₂))) := U.map (mwConjPermMod M hdp hcop (k + m₂)).symm.toEmbedding
  have hsplit_pow : p ^ k = p ^ m₁ * p ^ (k - m₁) := by rw [← pow_add, Nat.add_sub_of_le hk]
  have hU_card : U.card = T₁.card * p ^ (k - m₁) * T₂.card := by
    let g : (ZMod (p ^ m₁) × Fin (p ^ (k - m₁))) × ZMod (p ^ m₂) → ZMod (p ^ (k + m₂)) :=
      fun q => ((q.1.1.val + p ^ m₁ * q.1.2.val + p ^ k * q.2.val : ℕ) : ZMod (p ^ (k + m₂)))
    have hlow_lt : ∀ (a : ZMod (p ^ m₁)) (b : Fin (p ^ (k - m₁))),
        a.val + p ^ m₁ * b.val < p ^ k := fun a b => by
      have ha : a.val < p ^ m₁ := ZMod.val_lt a
      have hb : b.val + 1 ≤ p ^ (k - m₁) := b.isLt
      rw [hsplit_pow]; nlinarith
    have htot_lt : ∀ q : (ZMod (p ^ m₁) × Fin (p ^ (k - m₁))) × ZMod (p ^ m₂),
        q.1.1.val + p ^ m₁ * q.1.2.val + p ^ k * q.2.val < p ^ (k + m₂) := fun ⟨⟨a, b⟩, c⟩ => by
      dsimp only
      have hl := hlow_lt a b
      have hc : c.val + 1 ≤ p ^ m₂ := ZMod.val_lt c
      calc a.val + p ^ m₁ * b.val + p ^ k * c.val
          < p ^ k + p ^ k * c.val := by omega
        _ = p ^ k * (c.val + 1) := by ring
        _ ≤ p ^ k * p ^ m₂ := Nat.mul_le_mul_left _ hc
        _ = p ^ (k + m₂) := (pow_add p k m₂).symm
    have hinj : Function.Injective g := by
      intro ⟨⟨a₁, b₁⟩, c₁⟩ ⟨⟨a₂, b₂⟩, c₂⟩ heq
      dsimp only [g] at heq
      have hm := (ZMod.natCast_eq_natCast_iff' _ _ (p ^ (k + m₂))).mp heq
      rw [Nat.mod_eq_of_lt (htot_lt ⟨⟨a₁, b₁⟩, c₁⟩), Nat.mod_eq_of_lt (htot_lt ⟨⟨a₂, b₂⟩, c₂⟩)] at hm
      dsimp only at hm
      have hc_eq : c₁.val = c₂.val := by
        have hdiv := congrArg (· / p ^ k) hm
        rw [Nat.add_mul_div_left _ _ (Nat.pow_pos prime_pos_padic),
            Nat.add_mul_div_left _ _ (Nat.pow_pos prime_pos_padic),
            Nat.div_eq_of_lt (hlow_lt a₁ b₁), Nat.div_eq_of_lt (hlow_lt a₂ b₂),
            zero_add, zero_add] at hdiv
        exact hdiv
      have hc : c₁ = c₂ := ZMod.val_injective (p ^ m₂) hc_eq
      subst hc
      have hlow_eq : a₁.val + p ^ m₁ * b₁.val = a₂.val + p ^ m₁ * b₂.val := by omega
      have hb_eq : b₁.val = b₂.val := by
        have hdiv := congrArg (· / p ^ m₁) hlow_eq
        rw [Nat.add_mul_div_left _ _ (Nat.pow_pos prime_pos_padic),
            Nat.add_mul_div_left _ _ (Nat.pow_pos prime_pos_padic),
            Nat.div_eq_of_lt (ZMod.val_lt a₁), Nat.div_eq_of_lt (ZMod.val_lt a₂),
            zero_add, zero_add] at hdiv
        exact hdiv
      have hb : b₁ = b₂ := Fin.ext hb_eq
      subst hb
      have ha : a₁ = a₂ := ZMod.val_injective (p ^ m₁) (by omega)
      rw [ha]
    have himg : ((T₁ ×ˢ (Finset.univ : Finset (Fin (p ^ (k - m₁))))) ×ˢ T₂).image g = U := by
      ext r
      simp only [Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true, U,
        Finset.mem_filter, true_and]
      constructor
      · rintro ⟨⟨⟨a, b⟩, c⟩, ⟨haT, hcT⟩, rfl⟩
        dsimp only [g]
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (htot_lt ⟨⟨a, b⟩, c⟩)]
        refine ⟨?_, ?_⟩
        · have hmod : (a.val + p ^ m₁ * b.val + p ^ k * c.val) % p ^ m₁ = a.val := by
            rw [hsplit_pow,
                show a.val + p ^ m₁ * b.val + p ^ m₁ * p ^ (k - m₁) * c.val =
                  a.val + p ^ m₁ * (b.val + p ^ (k - m₁) * c.val) by ring,
                Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt a)]
          rw [hmod, ZMod.natCast_zmod_val]; exact haT
        · rw [Nat.add_mul_div_left _ _ (Nat.pow_pos prime_pos_padic),
              Nat.div_eq_of_lt (hlow_lt a b), zero_add, ZMod.natCast_zmod_val]
          exact hcT
      · rintro ⟨hr1, hr2⟩
        let a : ZMod (p ^ m₁) := ((r.val % p ^ m₁ : ℕ) : ZMod (p ^ m₁))
        let b : Fin (p ^ (k - m₁)) := ⟨(r.val % p ^ k) / p ^ m₁,
          Nat.div_lt_of_lt_mul (hsplit_pow ▸ Nat.mod_lt _ (Nat.pow_pos prime_pos_padic))⟩
        let c : ZMod (p ^ m₂) := ((r.val / p ^ k : ℕ) : ZMod (p ^ m₂))
        have ha_val : a.val = r.val % p ^ m₁ := by
          dsimp only [a]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.mod_lt _ (Nat.pow_pos prime_pos_padic))]
        have hc_val : c.val = r.val / p ^ k := by
          dsimp only [c]
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (ZMod.val_lt r) (pow_add p k m₂)))]
        refine ⟨((a, b), c), ⟨hr1, hr2⟩, ?_⟩
        dsimp only [g, b]
        rw [ha_val, hc_val]
        have hmod1 : (r.val % p ^ k) % p ^ m₁ = r.val % p ^ m₁ :=
          Nat.mod_mod_of_dvd r.val (Nat.pow_dvd_pow p hk)
        have hlow_rec : r.val % p ^ m₁ + p ^ m₁ * ((r.val % p ^ k) / p ^ m₁) = r.val % p ^ k := by
          rw [← hmod1, Nat.mod_add_div]
        rw [hlow_rec, Nat.mod_add_div, ZMod.natCast_zmod_val]
    rw [← himg, Finset.card_image_of_injective _ hinj, Finset.card_product, Finset.card_product,
        Finset.card_univ, Fintype.card_fin]
  refine ⟨S_mix, ?_, ?_⟩
  · ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage, cylinderSetP, Set.mem_ofPred_eq, S_mix,
      Finset.mem_map, Equiv.coe_toEmbedding]
    have h1 : PadicInt.toZModPow m₁ x ∈ S₁ ↔
        PadicInt.toZModPow m₁ (mwPadicConj M hdp x) ∈ T₁ := by
      rw [← mwConjPermMod_toZModPow M hdp hcop m₁]
      simp only [T₁, Finset.mem_map, Equiv.coe_toEmbedding]
      exact ⟨fun h => ⟨_, h, rfl⟩, fun ⟨a, ha, heq⟩ => ((mwConjPermMod M hdp hcop m₁).injective heq) ▸ ha⟩
    have h2 : PadicInt.toZModPow m₂ (((mwPadic M hdp)^[k]) x) ∈ S₂ ↔
        PadicInt.toZModPow m₂ (((padicShift p)^[k]) (mwPadicConj M hdp x)) ∈ T₂ := by
      rw [← mwPadicConj_semiconj_iter, ← mwConjPermMod_toZModPow M hdp hcop m₂]
      simp only [T₂, Finset.mem_map, Equiv.coe_toEmbedding]
      exact ⟨fun h => ⟨_, h, rfl⟩, fun ⟨a, ha, heq⟩ => ((mwConjPermMod M hdp hcop m₂).injective heq) ▸ ha⟩
    rw [h1, h2]
    have hU_iff : (PadicInt.toZModPow m₁ (mwPadicConj M hdp x) ∈ T₁ ∧
        PadicInt.toZModPow m₂ (((padicShift p)^[k]) (mwPadicConj M hdp x)) ∈ T₂) ↔
        PadicInt.toZModPow (k + m₂) (mwPadicConj M hdp x) ∈ U := by
      simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
      have hval : (PadicInt.toZModPow (k + m₂) (mwPadicConj M hdp x)).val =
          (mwPadicConj M hdp x).appr (k + m₂) := by
        rw [toZModPow_appr_p, ZMod.val_natCast, Nat.mod_eq_of_lt (PadicInt.appr_lt _ _)]
      have hap1 : (mwPadicConj M hdp x).appr (k + m₂) % p ^ m₁ = (mwPadicConj M hdp x).appr m₁ := by
        have hdvd := PadicInt.dvd_appr_sub_appr (mwPadicConj M hdp x) m₁ (k + m₂) (by omega)
        have hmono := PadicInt.appr_mono (mwPadicConj M hdp x) (by omega : m₁ ≤ k + m₂)
        rcases hdvd with ⟨q, hq⟩
        have heq : (mwPadicConj M hdp x).appr (k + m₂) = (mwPadicConj M hdp x).appr m₁ + p ^ m₁ * q := by omega
        rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (PadicInt.appr_lt _ _)]
      have hap2 := appr_padicShift_iter (mwPadicConj M hdp x) k m₂
      rw [hval, hap1, ← hap2, ← toZModPow_appr_p, ← toZModPow_appr_p]
    rw [hU_iff]
    constructor
    · intro hU
      refine ⟨PadicInt.toZModPow (k + m₂) (mwPadicConj M hdp x), hU, ?_⟩
      rw [← mwConjPermMod_toZModPow M hdp hcop (k + m₂), Equiv.symm_apply_apply]
    · rintro ⟨a, haU, haeq⟩
      have hPhi_eq : PadicInt.toZModPow (k + m₂) (mwPadicConj M hdp x) = a := by
        rw [← mwConjPermMod_toZModPow M hdp hcop (k + m₂), ← haeq, Equiv.apply_symm_apply]
      rwa [hPhi_eq]
  · unfold haarClopenP
    simp only [S_mix, U, T₁, T₂, Finset.card_map, hU_card]
    have hpk : (p : ℚ) ^ (k + m₂) = (p : ℚ) ^ m₁ * (p : ℚ) ^ (k - m₁) * (p : ℚ) ^ m₂ := by
      rw [← pow_add, Nat.add_sub_of_le hk, ← pow_add]
    have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr prime_pos_padic.ne'
    push_cast
    rw [hpk]
    field_simp [hp_ne]

/-! ### Constructive `p`-Ary Champernowne Dense Orbit -/

/-- Fuel-bounded `p`-ary Champernowne digit evaluator: block `t` has length `t + 1` and lists the
low `t + 1` base-`p` digits of `t`. -/
def champDigitFuel (p : ℕ) [Fact (Nat.Prime p)] : ℕ → ℕ → ℕ → Fin p
  | 0, t, n => ⟨(t / p ^ n) % p, Nat.mod_lt _ prime_pos_padic⟩
  | fuel + 1, t, n =>
    if n < t + 1 then ⟨(t / p ^ n) % p, Nat.mod_lt _ prime_pos_padic⟩
    else champDigitFuel p fuel (t + 1) (n - (t + 1))

/-- Explicit constructive `p`-ary Champernowne digit sequence containing every finite base-`p` block. -/
def champWordP (p : ℕ) [Fact (Nat.Prime p)] (n : ℕ) : Fin p :=
  champDigitFuel p n 0 n

private lemma champDigitFuel_block (t a j : ℕ) (hj : j < a + t + 1) :
    ∀ fuel, t ≤ fuel →
      champDigitFuel p fuel a ((∑ i ∈ Finset.range t, (a + i + 1)) + j) =
        ⟨((a + t) / p ^ j) % p, Nat.mod_lt _ prime_pos_padic⟩ := by
  induction t generalizing a with
  | zero =>
    intro fuel _
    cases fuel with
    | zero => simp [champDigitFuel]
    | succ fuel =>
      simp only [Finset.sum_range_zero, zero_add, champDigitFuel]
      have hj' : j < a + 1 := by omega
      simp [hj']
  | succ t ih =>
    intro fuel htf
    cases fuel with
    | zero => omega
    | succ fuel =>
      simp only [champDigitFuel]
      have hsum_split : (∑ i ∈ Finset.range (t + 1), (a + i + 1)) + j =
          (a + 1) + ((∑ i ∈ Finset.range t, ((a + 1) + i + 1)) + j) := by
        rw [Finset.sum_range_succ']
        have hcongr : ∑ i ∈ Finset.range t, (a + (i + 1) + 1) =
            ∑ i ∈ Finset.range t, ((a + 1) + i + 1) :=
          Finset.sum_congr rfl fun i _ => by omega
        rw [hcongr]; omega
      rw [hsum_split]
      have hge : ¬ ((a + 1) + ((∑ i ∈ Finset.range t, ((a + 1) + i + 1)) + j) < a + 1) := by omega
      simp only [hge, ↓reduceIte, Nat.add_sub_cancel_left]
      have hih := ih (a + 1) (by omega) fuel (by omega)
      have hadd : a + 1 + t = a + (t + 1) := by omega
      rwa [hadd] at hih

private lemma champBlockStart_ge_self (t : ℕ) : t ≤ champBlockStart t := by
  induction t with
  | zero => simp [champBlockStart]
  | succ t ih => unfold champBlockStart at ih ⊢; rw [Finset.sum_range_succ]; omega

theorem champWordP_at_block (t j : ℕ) (hj : j < t + 1) :
    champWordP p (champBlockStart t + j) = ⟨(t / p ^ j) % p, Nat.mod_lt _ prime_pos_padic⟩ := by
  unfold champWordP
  have hge : t ≤ champBlockStart t + j := le_trans (champBlockStart_ge_self t) (Nat.le_add_right _ _)
  have h := champDigitFuel_block (p := p) t 0 j (by omega) (champBlockStart t + j) hge
  have hsum : (∑ i ∈ Finset.range t, (0 + i + 1)) = champBlockStart t := by
    unfold champBlockStart; exact Finset.sum_congr rfl fun i _ => by omega
  rw [hsum, zero_add] at h
  exact h

/-- Explicit constructive `p`-adic Champernowne seed for `mwPadic M hdp`. -/
noncomputable def mwChampSeed (M : MatthewsWattsMap) {p : ℕ} [Fact (Nat.Prime p)]
    (hdp : M.d = p) (hcop : M.IsCoprime) : ℤ_[p] :=
  mwPadicConjInv M hdp hcop (padicOfDigits p (champWordP p))

private lemma nat_digit_add_p_pow {r k j : ℕ} (hj : j < k) :
    ((r + p ^ k) / p ^ j) % p = (r / p ^ j) % p := by
  have hk_split : p ^ k = p ^ j * (p * p ^ (k - j - 1)) := by
    have : k = j + (1 + (k - j - 1)) := by omega
    conv_lhs => rw [this, pow_add, pow_add, pow_one]
  rw [hk_split, Nat.add_mul_div_left _ _ (Nat.pow_pos prime_pos_padic), Nat.add_mul_mod_self_left]

/-- **Theorem 3.2 (`mwPadic_exists_dense_orbit`) — Constructive `p`-Adic Dense Orbit**:
the forward `mwPadic M hdp`-orbit of `mwChampSeed M hdp hcop` is dense in `ℤ_[p]`. -/
theorem mwPadic_exists_dense_orbit (M : MatthewsWattsMap) (hdp : M.d = p) (hcop : M.IsCoprime) :
    Dense (Set.range (fun s : ℕ => ((mwPadic M hdp)^[s]) (mwChampSeed M hdp hcop))) := by
  rw [Metric.dense_iff]
  intro y ε hε
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr prime_pos_padic
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by have := prime_ge_two_padic (p := p); omega : 1 < p)
  have hinv_lt1 : (1 / (p : ℝ)) < 1 := (div_lt_one hp_pos).mpr hp_gt1
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (p : ℝ) ^ (-(k : ℤ)) < ε := by
    have htend : Filter.Tendsto (fun k : ℕ => ((1 / (p : ℝ)) ^ k)) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hinv_lt1
    rw [Metric.tendsto_atTop] at htend
    rcases htend ε hε with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hspec := hk k le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hspec
    have hpow : (p : ℝ) ^ (-(k : ℤ)) = (1 / (p : ℝ)) ^ k := by
      rw [zpow_neg, zpow_natCast, one_div, inv_pow]
    rwa [hpow]
  let r : ℕ := (mwPadicConj M hdp y).appr k
  let t : ℕ := r + p ^ k
  let s : ℕ := champBlockStart t
  have hk_le_pk : k ≤ p ^ k := by
    have h2 : k < 2 ^ k := Nat.lt_two_pow_self
    have hle : 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left prime_ge_two_padic k
    omega
  refine ⟨((mwPadic M hdp)^[s]) (mwChampSeed M hdp hcop), ?_, ⟨s, rfl⟩⟩
  rw [Metric.mem_ball, dist_eq_norm, ← norm_mwPadicConj_sub M hdp hcop,
      mwPadicConj_semiconj_iter, mwChampSeed, mwPadicConj_comp_inv]
  have happr_eq : (((padicShift p)^[s]) (padicOfDigits p (champWordP p))).appr k = r := by
    have hdigits : ∀ j : Fin k,
        (padicDigit p (((padicShift p)^[j.val]) (((padicShift p)^[s]) (padicOfDigits p (champWordP p))))).val =
          (r / p ^ j.val) % p := by
      intro j
      rw [← Function.iterate_add_apply, add_comm j.val s, padicDigit_padicShift_iter_padicOfDigits,
          champWordP_at_block t j.val (by omega)]
      dsimp only [t]
      exact nat_digit_add_p_pow j.isLt
    have hpack : (((padicShift p)^[s]) (padicOfDigits p (champWordP p))).appr k =
        packDigits p k (fun j => ⟨(r / p ^ j.val) % p, Nat.mod_lt _ prime_pos_padic⟩) := by
      rw [← packDigits_unpack k ((((padicShift p)^[s]) (padicOfDigits p (champWordP p))).appr k)
            (PadicInt.appr_lt _ k)]
      congr 1; funext j; apply Fin.ext
      dsimp only
      rw [← padicDigit_padicShift_iter_eq_appr _ j.isLt, hdigits j]
    rw [hpack, packDigits_unpack k r (PadicInt.appr_lt _ k)]
  have hle : ‖((padicShift p)^[s]) (padicOfDigits p (champWordP p)) - mwPadicConj M hdp y‖ ≤
      (p : ℝ) ^ (-(k : ℤ)) := by
    rw [norm_sub_le_p_pow_iff, ← appr_eq_iff_toZModPow_p]
    exact happr_eq
  exact lt_of_le_of_lt hle hk

/-! ### Exact `p^n` Periodic-Point Bijection & Moreau/Witt `p`-Ary Necklace Formula -/

/-- Set of `n`-periodic points of `mwPadic M hdp` in `ℤ_[p]`. -/
def mwPeriodicPoints (M : MatthewsWattsMap) {p : ℕ} [Fact (Nat.Prime p)]
    (hdp : M.d = p) (n : ℕ) : Set ℤ_[p] :=
  {x : ℤ_[p] | ((mwPadic M hdp)^[n]) x = x}

/-- Set of primitive (exact minimal period `n`) periodic points of `mwPadic M hdp` in `ℤ_[p]`. -/
def mwPrimitivePeriodicPoints (M : MatthewsWattsMap) {p : ℕ} [Fact (Nat.Prime p)]
    (hdp : M.d = p) (n : ℕ) : Set ℤ_[p] :=
  {x : ℤ_[p] | IsMinimalPeriod (mwPadic M hdp) n x}

theorem isUnit_one_sub_p_pow {n : ℕ} (hn : 0 < n) :
    IsUnit ((1 : ℤ_[p]) - (p : ℤ_[p]) ^ n) := by
  have hcop : Nat.Coprime ((1 - (p : ℤ) ^ n).natAbs) p := by
    have hpn : 1 ≤ p ^ n := Nat.one_le_pow n p prime_pos_padic
    have habs : (1 - (p : ℤ) ^ n).natAbs = p ^ n - 1 := by
      have hneg : 1 - (p : ℤ) ^ n = -(((p ^ n - 1 : ℕ) : ℤ)) := by
        rw [Nat.cast_sub hpn, Nat.cast_pow, Nat.cast_one]; ring
      rw [hneg, Int.natAbs_neg, Int.natAbs_natCast]
    rw [habs]
    have hcop_sym : Nat.Coprime p (p ^ n - 1) := by
      rw [Nat.coprime_iff_gcd_eq_one]
      have hd : Nat.gcd p (p ^ n - 1) ∣ 1 := by
        have h1 : Nat.gcd p (p ^ n - 1) ∣ p ^ n := dvd_trans (Nat.gcd_dvd_left _ _) (dvd_pow_self p hn.ne')
        have h2 : Nat.gcd p (p ^ n - 1) ∣ p ^ n - 1 := Nat.gcd_dvd_right _ _
        have h3 := Nat.dvd_sub h1 h2
        simpa [Nat.sub_sub_self hpn] using h3
      exact Nat.eq_one_of_dvd_one hd
    exact hcop_sym.symm
  have hcast : ((1 - (p : ℤ) ^ n : ℤ) : ℤ_[p]) = (1 : ℤ_[p]) - (p : ℤ_[p]) ^ n := by push_cast; rfl
  rw [← hcast]
  exact isUnit_intCast_of_coprime_p hcop

/-- Unique `n`-periodic point of `padicShift p` with base-`p` period block `w : Fin n → Fin p`. -/
noncomputable def padicShiftFixedPt (p : ℕ) [Fact (Nat.Prime p)] (n : ℕ) (hn : 0 < n)
    (w : Fin n → Fin p) : ℤ_[p] :=
  (packDigits p n w : ℤ_[p]) * (((isUnit_one_sub_p_pow (p := p) hn).unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p])

theorem padicShiftFixedPt_eq_add_mul {n : ℕ} (hn : 0 < n) (w : Fin n → Fin p) :
    padicShiftFixedPt p n hn w =
      (packDigits p n w : ℤ_[p]) + (p : ℤ_[p]) ^ n * padicShiftFixedPt p n hn w := by
  let hu := isUnit_one_sub_p_pow (p := p) hn
  have hmul : ((1 : ℤ_[p]) - (p : ℤ_[p]) ^ n) * padicShiftFixedPt p n hn w = (packDigits p n w : ℤ_[p]) := by
    unfold padicShiftFixedPt
    have hinv : ((1 : ℤ_[p]) - (p : ℤ_[p]) ^ n) * ((hu.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) = 1 :=
      Units.mul_inv hu.unit
    calc ((1 : ℤ_[p]) - (p : ℤ_[p]) ^ n) * ((packDigits p n w : ℤ_[p]) * ((hu.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p]))
        = (packDigits p n w : ℤ_[p]) * (((1 : ℤ_[p]) - (p : ℤ_[p]) ^ n) * ((hu.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p])) := by ring
      _ = (packDigits p n w : ℤ_[p]) * 1 := by rw [hinv]
      _ = (packDigits p n w : ℤ_[p]) := mul_one _
  linear_combination hmul

theorem padicShiftFixedPt_periodic {n : ℕ} (hn : 0 < n) (w : Fin n → Fin p) :
    ((padicShift p)^[n]) (padicShiftFixedPt p n hn w) = padicShiftFixedPt p n hn w := by
  conv_lhs => rw [padicShiftFixedPt_eq_add_mul hn w]
  exact padicShift_iter_nat_add_p_pow_mul n (packDigits p n w) (packDigits_lt n w) _

theorem padicShiftFixedPt_appr {n : ℕ} (hn : 0 < n) (w : Fin n → Fin p) :
    (padicShiftFixedPt p n hn w).appr n = packDigits p n w := by
  have hmod : PadicInt.toZModPow n (padicShiftFixedPt p n hn w) =
      (packDigits p n w : ZMod (p ^ n)) := by
    rw [← map_natCast (PadicInt.toZModPow n), ← p_pow_dvd_iff_toZModPow]
    refine ⟨padicShiftFixedPt p n hn w, ?_⟩
    linear_combination padicShiftFixedPt_eq_add_mul hn w
  rw [toZModPow_appr_p] at hmod
  have hm := (ZMod.natCast_eq_natCast_iff' ((padicShiftFixedPt p n hn w).appr n) (packDigits p n w) (p ^ n)).mp hmod
  rw [Nat.mod_eq_of_lt (PadicInt.appr_lt _ n), Nat.mod_eq_of_lt (packDigits_lt n w)] at hm
  exact hm

private theorem padicShift_fixed_eq_of_appr_eq {n : ℕ} (hn : 0 < n) {y₁ y₂ : ℤ_[p]}
    (h1 : ((padicShift p)^[n]) y₁ = y₁) (h2 : ((padicShift p)^[n]) y₂ = y₂)
    (happr : y₁.appr n = y₂.appr n) :
    y₁ = y₂ := by
  have hd1 := p_pow_mul_padicShift_iter_add_appr y₁ n
  have hd2 := p_pow_mul_padicShift_iter_add_appr y₂ n
  rw [h1] at hd1; rw [h2] at hd2; rw [happr] at hd1
  have hmul : ((1 : ℤ_[p]) - (p : ℤ_[p]) ^ n) * (y₁ - y₂) = 0 := by
    linear_combination hd2 - hd1
  have hu := isUnit_one_sub_p_pow (p := p) hn
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hu.ne_zero)

/-- **Theorem 3.3 (`mwPadic_periodic_ncard`) — Exact `p^n` Periodic-Point Count**:
for every `n ≥ 1`, `mwPadic M hdp` has finitely many `n`-periodic points in `ℤ_[p]`, and their
EXACT cardinality is `p ^ n`. -/
theorem mwPadic_periodic_ncard (M : MatthewsWattsMap) (hdp : M.d = p) (hcop : M.IsCoprime)
    {n : ℕ} (hn : 0 < n) :
    (mwPeriodicPoints M hdp n).Finite ∧ (mwPeriodicPoints M hdp n).ncard = p ^ n := by
  let emb : (Fin n → Fin p) → ℤ_[p] := fun w => mwPadicConjInv M hdp hcop (padicShiftFixedPt p n hn w)
  have himg : Set.range emb = mwPeriodicPoints M hdp n := by
    ext x
    simp only [Set.mem_range, mwPeriodicPoints, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨w, rfl⟩
      apply (mwPadicConj_bijective M hdp hcop).1
      rw [mwPadicConj_semiconj_iter, mwPadicConj_comp_inv]
      exact padicShiftFixedPt_periodic hn w
    · intro hx
      let w : Fin n → Fin p := fun j =>
        ⟨((mwPadicConj M hdp x).appr n / p ^ j.val) % p, Nat.mod_lt _ prime_pos_padic⟩
      refine ⟨w, ?_⟩
      apply (mwPadicConj_bijective M hdp hcop).1
      rw [mwPadicConj_comp_inv]
      have hsh_x : ((padicShift p)^[n]) (mwPadicConj M hdp x) = mwPadicConj M hdp x := by
        rw [← mwPadicConj_semiconj_iter, hx]
      have happr : (padicShiftFixedPt p n hn w).appr n = (mwPadicConj M hdp x).appr n := by
        rw [padicShiftFixedPt_appr hn w]
        exact packDigits_unpack n ((mwPadicConj M hdp x).appr n) (PadicInt.appr_lt _ n)
      exact padicShift_fixed_eq_of_appr_eq hn (padicShiftFixedPt_periodic hn w) hsh_x happr
  have hinj : Function.Injective emb := by
    intro w₁ w₂ heq
    have h1 : padicShiftFixedPt p n hn w₁ = padicShiftFixedPt p n hn w₂ := by
      have := congrArg (mwPadicConj M hdp) heq
      simpa [emb, mwPadicConj_comp_inv] using this
    have h2 : packDigits p n w₁ = packDigits p n w₂ := by
      rw [← padicShiftFixedPt_appr hn w₁, ← padicShiftFixedPt_appr hn w₂, h1]
    exact packDigits_injective n h2
  rw [← himg]
  refine ⟨Set.finite_range emb, ?_⟩
  rw [← Set.image_univ, Set.ncard_image_of_injective Set.univ hinj, Set.ncard_univ, Nat.card_fun,
      Nat.card_fin, Nat.card_fin]

private lemma minimalPeriod_dvd_of_fixed_p {α : Type*} {f : α → α} {n d : ℕ} {x : α}
    (hmin : IsMinimalPeriod f d x) (hfix : (f^[n]) x = x) : d ∣ n := by
  rcases hmin with ⟨hd_pos, hd_fix, hd_least⟩
  have hmul_fix : ∀ q : ℕ, (f^[q * d]) x = x := fun q => by
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.succ_mul, Function.iterate_add_apply, hd_fix, ih]
  have hrem_fix : (f^[n % d]) x = x := by
    have hdiv : n % d + (n / d) * d = n := by
      have := Nat.div_add_mod n d; rw [mul_comm] at this; omega
    calc (f^[n % d]) x = (f^[n % d]) ((f^[(n / d) * d]) x) := by rw [hmul_fix]
      _ = (f^[n % d + (n / d) * d]) x := (Function.iterate_add_apply _ _ _ _).symm
      _ = (f^[n]) x := by rw [hdiv]
      _ = x := hfix
  by_contra hndvd
  exact hd_least (n % d) (Nat.pos_of_ne_zero fun h => hndvd (Nat.dvd_of_mod_eq_zero h))
    (Nat.mod_lt n hd_pos) hrem_fix

private lemma sum_mwPrimitive_ncard_eq_p_pow (M : MatthewsWattsMap) (hdp : M.d = p)
    (hcop : M.IsCoprime) {n : ℕ} (hn : 0 < n) :
    ∑ d ∈ n.divisors, (mwPrimitivePeriodicPoints M hdp d).ncard = p ^ n := by
  have hpart : mwPeriodicPoints M hdp n = ⋃ d ∈ n.divisors, mwPrimitivePeriodicPoints M hdp d := by
    ext x
    simp only [mwPeriodicPoints, Set.mem_iUnion, mwPrimitivePeriodicPoints, Set.mem_ofPred_eq]
    constructor
    · intro hfix
      have hex : ∃ d : ℕ, 0 < d ∧ ((mwPadic M hdp)^[d]) x = x := ⟨n, hn, hfix⟩
      let d := Nat.find hex
      have ⟨hd_pos, hd_fix⟩ := Nat.find_spec hex
      have hmin : IsMinimalPeriod (mwPadic M hdp) d x :=
        ⟨hd_pos, hd_fix, fun j hj0 hjd hjfix => Nat.find_min hex hjd ⟨hj0, hjfix⟩⟩
      exact ⟨d, Nat.mem_divisors.mpr ⟨minimalPeriod_dvd_of_fixed_p hmin hfix, hn.ne'⟩, hmin⟩
    · rintro ⟨d, hd_mem, hmin⟩
      rcases (Nat.mem_divisors.mp hd_mem).1 with ⟨q, rfl⟩
      have hmul : ∀ m : ℕ, ((mwPadic M hdp)^[m * d]) x = x := fun m => by
        induction m with
        | zero => simp
        | succ m ih => rw [Nat.succ_mul, Function.iterate_add_apply, hmin.2.1, ih]
      rw [mul_comm]; exact hmul q
  have hdisj : Set.PairwiseDisjoint (n.divisors : Set ℕ) (mwPrimitivePeriodicPoints M hdp) := by
    intro d₁ _ d₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro x h1 h2
    exact hne (Nat.dvd_antisymm (minimalPeriod_dvd_of_fixed_p h1 h2.2.1)
      (minimalPeriod_dvd_of_fixed_p h2 h1.2.1))
  have hfin : ∀ d ∈ n.divisors, (mwPrimitivePeriodicPoints M hdp d).Finite := fun d hd =>
    (mwPadic_periodic_ncard M hdp hcop (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 hn)).1.subset
      fun _ hx => hx.2.1
  have hncard_union : (⋃ d ∈ n.divisors, mwPrimitivePeriodicPoints M hdp d).ncard =
      ∑ d ∈ n.divisors, (mwPrimitivePeriodicPoints M hdp d).ncard := by
    have hfin_set : ∀ s : Finset ℕ, (∀ d ∈ s, (mwPrimitivePeriodicPoints M hdp d).Finite) →
        Set.PairwiseDisjoint (s : Set ℕ) (mwPrimitivePeriodicPoints M hdp) →
        (⋃ d ∈ s, mwPrimitivePeriodicPoints M hdp d).ncard =
          ∑ d ∈ s, (mwPrimitivePeriodicPoints M hdp d).ncard := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        intro hf hd
        rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
        have hfa := hf a (Finset.mem_insert_self a s)
        have hfs : ∀ d ∈ s, (mwPrimitivePeriodicPoints M hdp d).Finite :=
          fun d hds => hf d (Finset.mem_insert_of_mem hds)
        have hds := hd.subset fun d h => Finset.mem_insert_of_mem h
        have hdisj_a : Disjoint (mwPrimitivePeriodicPoints M hdp a)
            (⋃ d ∈ s, mwPrimitivePeriodicPoints M hdp d) := by
          rw [Set.disjoint_iUnion_right]; intro d; rw [Set.disjoint_iUnion_right]; intro hdm
          exact hd (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hdm) (fun h => ha (h ▸ hdm))
        rw [Set.ncard_union_eq hdisj_a hfa (s.finite_toSet.biUnion fun d hdm => hfs d hdm), ih hfs hds]
    exact hfin_set n.divisors hfin hdisj
  rw [← hncard_union, ← hpart]
  exact (mwPadic_periodic_ncard M hdp hcop hn).2

/-- **Theorem 3.4 (`mwPadic_minimalPeriod_moebius`) — Universal Moreau/Witt `p`-Ary Necklace Formula**:
for every `n ≥ 1`, the number of primitive period-`n` points of `mwPadic M hdp` in `ℤ_[p]` equals
`∑ d ∈ n.divisors, μ(n / d) * p^d`. -/
theorem mwPadic_minimalPeriod_moebius (M : MatthewsWattsMap) (hdp : M.d = p) (hcop : M.IsCoprime)
    {n : ℕ} (hn : 0 < n) :
    ((mwPrimitivePeriodicPoints M hdp n).ncard : ℤ) =
      ∑ d ∈ n.divisors, (ArithmeticFunction.moebius (n / d) : ℤ) * (p ^ d : ℤ) := by
  have hsum : ∀ k > 0, ∑ d ∈ k.divisors, ((mwPrimitivePeriodicPoints M hdp d).ncard : ℤ) = (p ^ k : ℤ) :=
    fun k hk => by exact_mod_cast sum_mwPrimitive_ncard_eq_p_pow M hdp hcop hk
  have hinv := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (R := ℤ)
    (f := fun d => ((mwPrimitivePeriodicPoints M hdp d).ncard : ℤ))
    (g := fun d => (p ^ d : ℤ))).mp hsum n hn
  simp only [Int.cast_id] at hinv
  rw [← hinv, Nat.sum_divisorsAntidiagonal (f := fun a b => ArithmeticFunction.moebius a * (p ^ b : ℤ))]
  refine Finset.sum_bij (fun d _ => n / d) ?_ ?_ ?_ ?_
  · intro d hd; exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hd).1, hn.ne'⟩
  · intro d₁ hd₁ d₂ hd₂ heq
    have h := congrArg (fun t => n / t) heq
    rwa [Nat.div_div_self (Nat.mem_divisors.mp hd₁).1 hn.ne',
        Nat.div_div_self (Nat.mem_divisors.mp hd₂).1 hn.ne'] at h
  · intro b hb
    exact ⟨n / b, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hb).1, hn.ne'⟩,
      Nat.div_div_self (Nat.mem_divisors.mp hb).1 hn.ne'⟩
  · intro d hd; rw [Nat.div_div_self (Nat.mem_divisors.mp hd).1 hn.ne']

/-- **Moreau/Witt Divisibility**: `n ∣ (mwPrimitivePeriodicPoints M hdp n).ncard` for every `n ≥ 1`. -/
theorem mwPadic_period_dvd_minimalPeriod (M : MatthewsWattsMap) (hdp : M.d = p) (hcop : M.IsCoprime)
    {n : ℕ} (hn : 0 < n) :
    n ∣ (mwPrimitivePeriodicPoints M hdp n).ncard := by
  have hfin : (mwPrimitivePeriodicPoints M hdp n).Finite :=
    (mwPadic_periodic_ncard M hdp hcop hn).1.subset fun _ hx => hx.2.1
  have hstep_mem : ∀ x ∈ mwPrimitivePeriodicPoints M hdp n,
      mwPadic M hdp x ∈ mwPrimitivePeriodicPoints M hdp n := by
    intro x ⟨_, hfix, hleast⟩
    refine ⟨hn, ?_, ?_⟩
    · rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', hfix]
    · intro j hj0 hjn hjfix
      have hback : ((mwPadic M hdp)^[n - 1]) (mwPadic M hdp x) = x := by
        rw [← Function.iterate_succ_apply, show (n - 1).succ = n by omega, hfix]
      have hxfix : ((mwPadic M hdp)^[j]) x = x := by
        calc ((mwPadic M hdp)^[j]) x
            = ((mwPadic M hdp)^[j]) (((mwPadic M hdp)^[n - 1]) (mwPadic M hdp x)) := by rw [hback]
          _ = ((mwPadic M hdp)^[j + (n - 1)]) (mwPadic M hdp x) := (Function.iterate_add_apply _ _ _ _).symm
          _ = ((mwPadic M hdp)^[(n - 1) + j]) (mwPadic M hdp x) := by rw [add_comm]
          _ = ((mwPadic M hdp)^[n - 1]) (((mwPadic M hdp)^[j]) (mwPadic M hdp x)) := Function.iterate_add_apply _ _ _ _
          _ = ((mwPadic M hdp)^[n - 1]) (mwPadic M hdp x) := by rw [hjfix]
          _ = x := hback
      exact hleast j hj0 hjn hxfix
  suffices hall : ∀ s : Finset ℤ_[p],
      (∀ x ∈ s, x ∈ mwPrimitivePeriodicPoints M hdp n) →
      (∀ x ∈ s, mwPadic M hdp x ∈ s) → n ∣ s.card by
    rw [Set.ncard_eq_toFinset_card _ hfin]
    exact hall hfin.toFinset (fun x hx => hfin.mem_toFinset.mp hx)
      (fun x hx => hfin.mem_toFinset.mpr (hstep_mem x (hfin.mem_toFinset.mp hx)))
  intro s
  induction s using Finset.strongInduction with
  | H s ih =>
    intro hprim hinv
    by_cases hemp : s = ∅
    · subst hemp; simp
    · rcases Finset.nonempty_iff_ne_empty.mpr hemp with ⟨x, hxs⟩
      let orb : Finset ℤ_[p] := (Finset.range n).image (fun j => ((mwPadic M hdp)^[j]) x)
      have horb_sub : orb ⊆ s := by
        have hiter_mem : ∀ j : ℕ, ((mwPadic M hdp)^[j]) x ∈ s := fun j => by
          induction j with
          | zero => exact hxs
          | succ j ihj => rw [Function.iterate_succ_apply']; exact hinv _ ihj
        intro y hy; rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩; exact hiter_mem j
      have horb_card : orb.card = n := by
        have hinj : Set.InjOn (fun j => ((mwPadic M hdp)^[j]) x) (Finset.range n : Set ℕ) := by
          intro j₁ hj₁ j₂ hj₂ heq
          dsimp only at heq
          have h1 : j₁ < n := Finset.mem_range.mp hj₁
          have h2 : j₂ < n := Finset.mem_range.mp hj₂
          by_contra hne
          wlog hlt : j₁ < j₂ generalizing j₁ j₂
          · exact this hj₂ hj₁ heq.symm h2 h1 (Ne.symm hne) (by omega)
          · have hmem_j1 := hprim _ (horb_sub (Finset.mem_image.mpr ⟨j₁, hj₁, rfl⟩))
            have hdiff : ((mwPadic M hdp)^[j₂ - j₁]) (((mwPadic M hdp)^[j₁]) x) = ((mwPadic M hdp)^[j₁]) x := by
              rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hlt), ← heq]
            exact hmem_j1.2.2 (j₂ - j₁) (by omega) (by omega) hdiff
        rw [Finset.card_image_of_injOn hinj, Finset.card_range]
      have horb_inv : ∀ y ∈ orb, mwPadic M hdp y ∈ orb := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨j, hj, rfl⟩
        have hjn : j < n := Finset.mem_range.mp hj
        rw [← Function.iterate_succ_apply' (mwPadic M hdp) j x, Nat.succ_eq_add_one]
        by_cases hlast : j + 1 = n
        · rw [hlast, (hprim x hxs).2.1]
          exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hn, rfl⟩
        · exact Finset.mem_image.mpr ⟨j + 1, Finset.mem_range.mpr (by omega), rfl⟩
      have hrem_inv : ∀ y ∈ s \ orb, mwPadic M hdp y ∈ s \ orb := by
        intro y hy
        have ⟨hys, hyno⟩ := Finset.mem_sdiff.mp hy
        rw [Finset.mem_sdiff]
        refine ⟨hinv y hys, fun hstep_in => hyno ?_⟩
        have hback : ((mwPadic M hdp)^[n - 1]) (mwPadic M hdp y) = y := by
          rw [← Function.iterate_succ_apply, show (n - 1).succ = n by omega, (hprim y hys).2.1]
        rw [← hback]; clear hback
        induction (n - 1) with
        | zero => exact hstep_in
        | succ t iht => rw [Function.iterate_succ_apply']; exact horb_inv _ iht
      have hx_orb : x ∈ orb := Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hn, rfl⟩
      have hssub : s \ orb ⊂ s := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.sdiff_subset, fun heq => ?_⟩
        exact (Finset.mem_sdiff.mp (heq.symm ▸ hxs)).2 hx_orb
      have hdvd_rem : n ∣ (s \ orb).card :=
        ih (s \ orb) hssub (fun y hy => hprim y (Finset.mem_sdiff.mp hy).1) hrem_inv
      have hsplit_card : s.card = (s \ orb).card + orb.card := by
        have h := Finset.card_sdiff_add_card_eq_card horb_sub; omega
      rw [hsplit_card, horb_card]
      exact dvd_add hdvd_rem (dvd_refl n)

/-- **Theorem 3.5 (`mwPadic_periodic_dense`)**: periodic points of `mwPadic M hdp` are dense in `ℤ_[p]`. -/
theorem mwPadic_periodic_dense (M : MatthewsWattsMap) (hdp : M.d = p) (hcop : M.IsCoprime) :
    Dense {x : ℤ_[p] | ∃ n : ℕ, 0 < n ∧ ((mwPadic M hdp)^[n]) x = x} := by
  rw [Metric.dense_iff]
  intro y ε hε
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr prime_pos_padic
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by have := prime_ge_two_padic (p := p); omega : 1 < p)
  have hinv_lt1 : (1 / (p : ℝ)) < 1 := (div_lt_one hp_pos).mpr hp_gt1
  obtain ⟨k, hk⟩ : ∃ k : ℕ, 0 < k ∧ (p : ℝ) ^ (-(k : ℤ)) < ε := by
    have htend : Filter.Tendsto (fun k : ℕ => ((1 / (p : ℝ)) ^ k)) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hinv_lt1
    rw [Metric.tendsto_atTop] at htend
    rcases htend ε hε with ⟨k₀, hk₀⟩
    refine ⟨max k₀ 1, by omega, ?_⟩
    have hspec := hk₀ (max k₀ 1) (le_max_left _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hspec
    have hpow : (p : ℝ) ^ (-((max k₀ 1 : ℕ) : ℤ)) = (1 / (p : ℝ)) ^ (max k₀ 1) := by
      rw [zpow_neg, zpow_natCast, one_div, inv_pow]
    rwa [hpow]
  let w : Fin k → Fin p := fun j =>
    ⟨((mwPadicConj M hdp y).appr k / p ^ j.val) % p, Nat.mod_lt _ prime_pos_padic⟩
  let z : ℤ_[p] := mwPadicConjInv M hdp hcop (padicShiftFixedPt p k hk.1 w)
  refine ⟨z, ?_, ⟨k, hk.1, ?_⟩⟩
  · rw [Metric.mem_ball, dist_eq_norm, ← norm_mwPadicConj_sub M hdp hcop, mwPadicConj_comp_inv]
    have hle : ‖padicShiftFixedPt p k hk.1 w - mwPadicConj M hdp y‖ ≤ (p : ℝ) ^ (-(k : ℤ)) := by
      rw [norm_sub_le_p_pow_iff, ← appr_eq_iff_toZModPow_p, padicShiftFixedPt_appr hk.1 w]
      exact packDigits_unpack k ((mwPadicConj M hdp y).appr k) (PadicInt.appr_lt _ k)
    exact lt_of_le_of_lt hle hk.2
  · apply (mwPadicConj_bijective M hdp hcop).1
    rw [mwPadicConj_semiconj_iter, mwPadicConj_comp_inv]
    exact padicShiftFixedPt_periodic hk.1 w

/-- **Sensitive Dependence on Initial Conditions (`δ = 1`)**: for every `x : ℤ_[p]` and `ε > 0`,
there exists `y ∈ Metric.ball x ε` and `m : ℕ` with `‖(mwPadic M hdp)^[m] y - (mwPadic M hdp)^[m] x‖ = 1`. -/
theorem mwPadic_sensitive_dependence (M : MatthewsWattsMap) (hdp : M.d = p) (hcop : M.IsCoprime)
    (x : ℤ_[p]) {ε : ℝ} (hε : 0 < ε) :
    ∃ y ∈ Metric.ball x ε, ∃ m : ℕ, ‖((mwPadic M hdp)^[m]) y - ((mwPadic M hdp)^[m]) x‖ = 1 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr prime_pos_padic
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by have := prime_ge_two_padic (p := p); omega : 1 < p)
  have hinv_lt1 : (1 / (p : ℝ)) < 1 := (div_lt_one hp_pos).mpr hp_gt1
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (p : ℝ) ^ (-(m : ℤ)) < ε := by
    have htend : Filter.Tendsto (fun m : ℕ => ((1 / (p : ℝ)) ^ m)) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hinv_lt1
    rw [Metric.tendsto_atTop] at htend
    rcases htend ε hε with ⟨m, hm⟩
    refine ⟨m, ?_⟩
    have hspec := hm m le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hspec
    have hpow : (p : ℝ) ^ (-(m : ℤ)) = (1 / (p : ℝ)) ^ m := by
      rw [zpow_neg, zpow_natCast, one_div, inv_pow]
    rwa [hpow]
  let y : ℤ_[p] := mwPadicConjInv M hdp hcop (mwPadicConj M hdp x + (p : ℤ_[p]) ^ m)
  have hy_ball : y ∈ Metric.ball x ε := by
    rw [Metric.mem_ball, dist_eq_norm, ← norm_mwPadicConj_sub M hdp hcop,
        mwPadicConj_comp_inv, add_sub_cancel_left]
    have hnorm : ‖(p : ℤ_[p]) ^ m‖ ≤ (p : ℝ) ^ (-(m : ℤ)) := by
      have h0 : PadicInt.toZModPow m ((p : ℤ_[p]) ^ m) = PadicInt.toZModPow m 0 := by
        rw [show (p : ℤ_[p]) ^ m = ((p ^ m : ℕ) : ℤ_[p]) by norm_cast, map_natCast, map_zero,
            ZMod.natCast_self]
      have hle := (norm_sub_le_p_pow_iff m ((p : ℤ_[p]) ^ m) 0).mpr h0
      rwa [sub_zero] at hle
    exact lt_of_le_of_lt hnorm hm
  refine ⟨y, hy_ball, m, ?_⟩
  rw [← norm_mwPadicConj_sub M hdp hcop, mwPadicConj_semiconj_iter, mwPadicConj_semiconj_iter]
  dsimp only [y]
  rw [mwPadicConj_comp_inv]
  have hsh := padicShift_iter_add_p_pow_mul m (mwPadicConj M hdp x) 1
  rw [mul_one] at hsh
  rw [hsh, add_sub_cancel_left, norm_one]

/-- **Theorem 3.6 (`mwPadic_devaney_chaos`) — Universal `p`-Adic Devaney Chaos**:
every coprime `p`-branch Matthews–Watts map `mwPadic M hdp` is Devaney chaotic on `ℤ_[p]`:
continuous, exact finite-time mixing, with an explicit dense orbit, dense periodic points, and
sensitive dependence on initial conditions with maximum constant `δ = 1`. -/
theorem mwPadic_devaney_chaos (M : MatthewsWattsMap) (hdp : M.d = p) (hcop : M.IsCoprime) :
    Continuous (mwPadic M hdp) ∧
    (∀ x y : ℤ_[p], ∀ m n : ℕ, m ≤ n →
      ∃ z ∈ Metric.closedBall x ((p : ℝ) ^ (-(m : ℤ))), ((mwPadic M hdp)^[n]) z = y) ∧
    Dense (Set.range (fun s : ℕ => ((mwPadic M hdp)^[s]) (mwChampSeed M hdp hcop))) ∧
    Dense {x : ℤ_[p] | ∃ n : ℕ, 0 < n ∧ ((mwPadic M hdp)^[n]) x = x} ∧
    (∀ (x : ℤ_[p]) {ε : ℝ}, 0 < ε →
      ∃ y ∈ Metric.ball x ε, ∃ m : ℕ, ‖((mwPadic M hdp)^[m]) y - ((mwPadic M hdp)^[m]) x‖ = 1) :=
  ⟨continuous_mwPadic M hdp,
   mwPadic_exact_mixing M hdp hcop,
   mwPadic_exists_dense_orbit M hdp hcop,
   mwPadic_periodic_dense M hdp hcop,
   fun x _ hε => mwPadic_sensitive_dependence M hdp hcop x hε⟩

/-- **Theorem 3.7 (`mwPadic_continuous_ergodic`) — Universal `p`-Adic Continuous Ergodicity**:
every continuous `mwPadic M hdp`-invariant real function `f : ℤ_[p] → ℝ` is constant! -/
theorem mwPadic_continuous_ergodic (M : MatthewsWattsMap) (hdp : M.d = p) (hcop : M.IsCoprime)
    {f : ℤ_[p] → ℝ} (hf_cont : Continuous f) (hf_inv : ∀ x : ℤ_[p], f (mwPadic M hdp x) = f x) :
    ∀ x y : ℤ_[p], f x = f y := by
  let x₀ := mwChampSeed M hdp hcop
  have hiter_eq : ∀ s : ℕ, f (((mwPadic M hdp)^[s]) x₀) = f x₀ := fun s => by
    induction s with
    | zero => rfl
    | succ s ih => rw [Function.iterate_succ_apply', hf_inv, ih]
  have hconst : ∀ x : ℤ_[p], f x = f x₀ := by
    intro x
    have hdense := mwPadic_exists_dense_orbit M hdp hcop
    have hclosed : IsClosed {y : ℤ_[p] | f y = f x₀} := isClosed_eq hf_cont continuous_const
    have hsub : Set.range (fun s : ℕ => ((mwPadic M hdp)^[s]) x₀) ⊆ {y : ℤ_[p] | f y = f x₀} := by
      rintro _ ⟨s, rfl⟩; exact hiter_eq s
    exact (closure_minimal hsub hclosed) (hdense x)
  intro x y; rw [hconst x, hconst y]

end PadicChaosMixingAndMoreau

/-!
## §4. Universal `p`-Adic Rationality of ALL Periodic Orbits (`ℚ ∩ ℤ_[p]`)
-/

section PadicPeriodicRationality

variable {p : ℕ} [Fact (Nat.Prime p)]

/-- The `k`-step `p`-adic branch word of `x : ℤ_[p]` under `mwPadic M hdp`. -/
noncomputable def mwPadicWord (M : MatthewsWattsMap) {p : ℕ} [Fact (Nat.Prime p)]
    (hdp : M.d = p) (k : ℕ) (x : ℤ_[p]) : Fin k → Fin M.d :=
  fun j => mwBranchPadic M hdp (((mwPadic M hdp)^[j.val]) x)

theorem mwPadicWord_eq_mwWord_appr (M : MatthewsWattsMap) (hdp : M.d = p)
    {k m : ℕ} (hkm : k ≤ m) (x : ℤ_[p]) :
    mwPadicWord M hdp k x = mwWord M k (x.appr m : ℤ) := by
  funext j
  have hdig := mwOrbitDigit_eq_mwWord_appr M hdp (x := x) (k := m) (j := j.val) (lt_of_lt_of_le j.isLt hkm)
  apply Fin.ext
  have hv := congrArg Fin.val hdig
  exact hv

/-- **Global `k`-Step `p`-Adic Affine Identity (`mwPadic_iter_affine`)**:
for EVERY `k : ℕ` and EVERY `x : ℤ_[p]`,
`p^k * ((mwPadic M hdp)^[k] x) = mwProd M (mwPadicWord M hdp k x) * x + mwConst M (mwPadicWord M hdp k x)`. -/
theorem mwPadic_iter_affine (M : MatthewsWattsMap) (hdp : M.d = p) (k : ℕ) (x : ℤ_[p]) :
    (p : ℤ_[p]) ^ k * (((mwPadic M hdp)^[k]) x) =
      (mwProd M (mwPadicWord M hdp k x) : ℤ_[p]) * x +
        (mwConst M (mwPadicWord M hdp k x) : ℤ_[p]) := by
  apply PadicInt.ext_of_toZModPow.mp
  intro m
  rw [← p_pow_dvd_iff_toZModPow]
  have hsub := p_pow_dvd_sub_appr x (k + m)
  have hiter := mwPadic_iter_congr_pow M hdp k m hsub
  have hint : ((x.appr (k + m) : ℕ) : ℤ_[p]) = ((x.appr (k + m) : ℤ) : ℤ_[p]) := by simp
  rw [hint, mwPadic_iter_intCast] at hiter
  have hw : mwPadicWord M hdp k x = mwWord M k (x.appr (k + m) : ℤ) :=
    mwPadicWord_eq_mwWord_appr M hdp (Nat.le_add_right k m) x
  have haffZ := mwIter_affine M k (x.appr (k + m) : ℤ)
  have hdpkZ : (M.d : ℤ) ^ k = (p : ℤ) ^ k := by exact_mod_cast congrArg (· ^ k) hdp
  rw [hdpkZ, ← hw] at haffZ
  have haffP : (p : ℤ_[p]) ^ k * (mwIter M k (x.appr (k + m) : ℤ) : ℤ_[p]) =
      (mwProd M (mwPadicWord M hdp k x) : ℤ_[p]) * ((x.appr (k + m) : ℤ) : ℤ_[p]) +
        (mwConst M (mwPadicWord M hdp k x) : ℤ_[p]) := by
    have := congrArg (Int.cast (R := ℤ_[p])) haffZ
    simpa only [Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_add] using this
  have hsub_m : (p : ℤ_[p]) ^ m ∣ (x - ((x.appr (k + m) : ℤ) : ℤ_[p])) :=
    dvd_trans (pow_dvd_pow (p : ℤ_[p]) (Nat.le_add_left m k)) (hint ▸ hsub)
  have hdiff_eq :
      (p : ℤ_[p]) ^ k * (((mwPadic M hdp)^[k]) x) -
        ((mwProd M (mwPadicWord M hdp k x) : ℤ_[p]) * x + (mwConst M (mwPadicWord M hdp k x) : ℤ_[p])) =
      (p : ℤ_[p]) ^ k * (((mwPadic M hdp)^[k]) x - (mwIter M k (x.appr (k + m) : ℤ) : ℤ_[p])) -
        (mwProd M (mwPadicWord M hdp k x) : ℤ_[p]) * (x - ((x.appr (k + m) : ℤ) : ℤ_[p])) := by
    linear_combination haffP
  rw [hdiff_eq]
  exact dvd_sub (dvd_mul_of_dvd_right hiter _) (dvd_mul_of_dvd_right hsub_m _)

/-- `p`-local rational predicate (`ℚ ∩ ℤ_[p]`): `q.den` is not divisible by `p`. -/
def IsPLocal (p : ℕ) (q : ℚ) : Prop := ¬ p ∣ q.den

/-- Canonical embedding of `p`-local rationals into `ℤ_[p]` (`0` on non-`p`-local rationals). -/
noncomputable def ratToPadicIntP (p : ℕ) [Fact (Nat.Prime p)] (q : ℚ) : ℤ_[p] :=
  if h : IsUnit (q.den : ℤ_[p]) then (q.num : ℤ_[p]) * ((h.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) else 0

theorem isUnit_den_of_isPLocal {q : ℚ} (hq : IsPLocal p q) : IsUnit (q.den : ℤ_[p]) := by
  have hcop : Nat.Coprime ((q.den : ℤ).natAbs) p := by
    rw [Int.natAbs_natCast]
    exact ((Fact.out : Nat.Prime p).coprime_iff_not_dvd.mpr hq).symm
  simpa using isUnit_intCast_of_coprime_p (p := p) hcop

theorem den_mul_ratToPadicIntP {q : ℚ} (hq : IsPLocal p q) :
    (q.den : ℤ_[p]) * ratToPadicIntP p q = (q.num : ℤ_[p]) := by
  have hu := isUnit_den_of_isPLocal (p := p) hq
  unfold ratToPadicIntP
  simp only [hu, ↓reduceDIte]
  have hinv : (q.den : ℤ_[p]) * ((hu.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) = 1 := Units.mul_inv hu.unit
  calc (q.den : ℤ_[p]) * ((q.num : ℤ_[p]) * ((hu.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p]))
      = (q.num : ℤ_[p]) * ((q.den : ℤ_[p]) * ((hu.unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p])) := by ring
    _ = (q.num : ℤ_[p]) * 1 := by rw [hinv]
    _ = (q.num : ℤ_[p]) := mul_one _

theorem ratToPadicIntP_div_int {a b : ℤ} (hb : ¬ (p : ℤ) ∣ b) :
    IsPLocal p ((a : ℚ) / (b : ℚ)) ∧
      (b : ℤ_[p]) * ratToPadicIntP p ((a : ℚ) / (b : ℚ)) = (a : ℤ_[p]) := by
  have hb0 : b ≠ 0 := fun h0 => hb (h0 ▸ dvd_zero _)
  let q : ℚ := (a : ℚ) / (b : ℚ)
  have hmulQ : (q.num : ℚ) * (b : ℚ) = (a : ℚ) * (q.den : ℚ) := by
    have hq := Rat.num_div_den q
    have hq' : (q.num : ℚ) / (q.den : ℚ) = (a : ℚ) / (b : ℚ) := hq
    exact (div_eq_div_iff (Nat.cast_ne_zero.mpr q.den_nz) (Int.cast_ne_zero.mpr hb0)).mp hq'
  have hmulZ : q.num * b = a * (q.den : ℤ) := by exact_mod_cast hmulQ
  have hloc : IsPLocal p q := by
    intro hdvd
    have hnat : q.num.natAbs * b.natAbs = a.natAbs * q.den := by
      have := congrArg Int.natAbs hmulZ; simpa [Int.natAbs_mul] using this
    have hd_q : q.den ∣ q.num.natAbs * b.natAbs := ⟨a.natAbs, by linarith⟩
    have hd_b : q.den ∣ b.natAbs := (q.reduced.symm).dvd_of_dvd_mul_left hd_q
    have hp_b : p ∣ b.natAbs := dvd_trans hdvd hd_b
    exact hb (Int.natCast_dvd.mpr hp_b)
  refine ⟨hloc, ?_⟩
  have hu := isUnit_den_of_isPLocal (p := p) hloc
  have hmulP : (q.num : ℤ_[p]) * (b : ℤ_[p]) = (a : ℤ_[p]) * (q.den : ℤ_[p]) := by
    have := congrArg (Int.cast (R := ℤ_[p])) hmulZ
    simpa only [Int.cast_mul, Int.cast_natCast] using this
  have hden := den_mul_ratToPadicIntP (p := p) hloc
  have heq : (q.den : ℤ_[p]) * ((b : ℤ_[p]) * ratToPadicIntP p q) = (q.den : ℤ_[p]) * (a : ℤ_[p]) := by
    calc (q.den : ℤ_[p]) * ((b : ℤ_[p]) * ratToPadicIntP p q)
        = (b : ℤ_[p]) * ((q.den : ℤ_[p]) * ratToPadicIntP p q) := by ring
      _ = (b : ℤ_[p]) * (q.num : ℤ_[p]) := by rw [hden]
      _ = (q.num : ℤ_[p]) * (b : ℤ_[p]) := by ring
      _ = (a : ℤ_[p]) * (q.den : ℤ_[p]) := hmulP
      _ = (q.den : ℤ_[p]) * (a : ℤ_[p]) := by ring
  exact mul_left_cancel₀ hu.ne_zero heq

theorem ratToPadicIntP_injOn_isPLocal {q₁ q₂ : ℚ} (h₁ : IsPLocal p q₁) (h₂ : IsPLocal p q₂)
    (heq : ratToPadicIntP p q₁ = ratToPadicIntP p q₂) : q₁ = q₂ := by
  have hmulP : (q₁.num : ℤ_[p]) * (q₂.den : ℤ_[p]) = (q₂.num : ℤ_[p]) * (q₁.den : ℤ_[p]) := by
    calc (q₁.num : ℤ_[p]) * (q₂.den : ℤ_[p])
        = ((q₁.den : ℤ_[p]) * ratToPadicIntP p q₁) * (q₂.den : ℤ_[p]) := by rw [den_mul_ratToPadicIntP h₁]
      _ = ((q₂.den : ℤ_[p]) * ratToPadicIntP p q₂) * (q₁.den : ℤ_[p]) := by rw [heq]; ring
      _ = (q₂.num : ℤ_[p]) * (q₁.den : ℤ_[p]) := by rw [den_mul_ratToPadicIntP h₂]
  have hmulZ : q₁.num * (q₂.den : ℤ) = q₂.num * (q₁.den : ℤ) := by
    have hcast : ((q₁.num * (q₂.den : ℤ) : ℤ) : ℤ_[p]) = ((q₂.num * (q₁.den : ℤ) : ℤ) : ℤ_[p]) := by
      simpa only [Int.cast_mul, Int.cast_natCast] using hmulP
    exact Int.cast_injective hcast
  have hmulQ : (q₁.num : ℚ) * (q₂.den : ℚ) = (q₂.num : ℚ) * (q₁.den : ℚ) := by exact_mod_cast hmulZ
  rw [← Rat.num_div_den q₁, ← Rat.num_div_den q₂,
      div_eq_div_iff (Nat.cast_ne_zero.mpr q₁.den_nz) (Nat.cast_ne_zero.mpr q₂.den_nz)]
  exact hmulQ

/-- **Theorem 4.1 (`mwPadic_periodic_is_rational`) — Universal `p`-Adic Rationality of ALL Periodic Orbits**:
for EVERY coprime `p`-branch Matthews–Watts map `M`, EVERY `n ≥ 1`, and EVERY `n`-periodic point
`x ∈ ℤ_[p]` (`((mwPadic M hdp)^[n]) x = x`), `x` equals the `p`-adic embedding of the UNIQUE
`p`-local rational `q = mwConst M w / (p^n - mwProd M w) ∈ ℚ` (with `¬ p ∣ q.den`), where
`w = mwPadicWord M hdp n x`! -/
theorem mwPadic_periodic_is_rational (M : MatthewsWattsMap) (hdp : M.d = p) (hcop : M.IsCoprime)
    {n : ℕ} (hn : 1 ≤ n) {x : ℤ_[p]} (hper : ((mwPadic M hdp)^[n]) x = x) :
    let w := mwPadicWord M hdp n x
    let q : ℚ := (mwConst M w : ℚ) / ((p : ℚ) ^ n - (mwProd M w : ℚ))
    IsPLocal p q ∧ x = ratToPadicIntP p q ∧
      ∀ q' : ℚ, IsPLocal p q' → x = ratToPadicIntP p q' → q' = q := by
  intro w q
  have hcop_prod : Nat.Coprime (mwProd M w).natAbs p := by
    have h1 := mwProd_coprime M hcop w
    have hdpn : M.d ^ n = p ^ n := congrArg (· ^ n) hdp
    rw [hdpn] at h1
    exact Nat.Coprime.coprime_dvd_right (dvd_pow_self p (by omega)) h1
  have hndvd : ¬ (p : ℤ) ∣ ((p : ℤ) ^ n - mwProd M w) := by
    intro hd
    have hpn : (p : ℤ) ∣ (p : ℤ) ^ n := dvd_pow_self (p : ℤ) (by omega)
    have hprod : (p : ℤ) ∣ mwProd M w := by
      have : mwProd M w = (p : ℤ) ^ n - ((p : ℤ) ^ n - mwProd M w) := by ring
      rw [this]; exact dvd_sub hpn hd
    have hN : p ∣ (mwProd M w).natAbs := Int.natCast_dvd.mp hprod
    have h1 : p ∣ 1 := by
      have := Nat.dvd_gcd hN (dvd_refl p); rwa [hcop_prod.gcd_eq_one] at this
    have hp2 := prime_ge_two_padic (p := p)
    have := Nat.le_of_dvd (by decide) h1
    omega
  have hq_eq : q = ((mwConst M w : ℤ) : ℚ) / ((((p : ℤ) ^ n - mwProd M w : ℤ) : ℚ)) := by
    dsimp only [q]; push_cast; rfl
  obtain ⟨hloc, hbmul⟩ := ratToPadicIntP_div_int (p := p) (a := mwConst M w) hndvd
  rw [← hq_eq] at hloc hbmul
  have haff := mwPadic_iter_affine M hdp n x
  rw [hper] at haff
  have hx_mul : (((p : ℤ) ^ n - mwProd M w : ℤ) : ℤ_[p]) * x = (mwConst M w : ℤ_[p]) := by
    push_cast; linear_combination haff
  have hden_ne : (((p : ℤ) ^ n - mwProd M w : ℤ) : ℤ_[p]) ≠ 0 := by
    have hcop_den : Nat.Coprime ((p : ℤ) ^ n - mwProd M w).natAbs p :=
      ((Fact.out : Nat.Prime p).coprime_iff_not_dvd.mpr fun h => hndvd (Int.natCast_dvd.mpr h)).symm
    exact (isUnit_intCast_of_coprime_p (p := p) hcop_den).ne_zero
  have hxeq : x = ratToPadicIntP p q :=
    mul_left_cancel₀ hden_ne (hx_mul.trans hbmul.symm)
  refine ⟨hloc, hxeq, fun q' hloc' hq' => ?_⟩
  exact ratToPadicIntP_injOn_isPLocal hloc' hloc (hq'.symm.trans hxeq)

end PadicPeriodicRationality

/-!
## §5. Universal `S_p` Isometric Autoconjugacy Rigidity & Concrete `p = 2, 3` Instantiations
-/

section UniversalAutoconjugacyRigidity

variable {p : ℕ} [Fact (Nat.Prime p)]

/-- Two `p`-adic integers have equal mod-`p^k` approximations iff their first `k` shifted base-`p`
digits agree. -/
theorem appr_eq_iff_forall_padicDigit (k : ℕ) (x y : ℤ_[p]) :
    x.appr k = y.appr k ↔
      ∀ j : ℕ, j < k → padicDigit p (((padicShift p)^[j]) x) = padicDigit p (((padicShift p)^[j]) y) := by
  constructor
  · intro happr j hjk
    apply Fin.ext
    rw [padicDigit_padicShift_iter_eq_appr x hjk, padicDigit_padicShift_iter_eq_appr y hjk, happr]
  · intro hdig
    rw [← packDigits_unpack k (x.appr k) (PadicInt.appr_lt x k),
        ← packDigits_unpack k (y.appr k) (PadicInt.appr_lt y k)]
    congr 1
    funext j
    apply Fin.ext
    dsimp only
    rw [← padicDigit_padicShift_iter_eq_appr x j.isLt,
        ← padicDigit_padicShift_iter_eq_appr y j.isLt,
        hdig j.val j.isLt]

/-- Extensionality on `ℤ_[p]` via shifted base-`p` digits: two `p`-adic integers whose shifted
digits agree at every index `j : ℕ` are equal. -/
theorem ext_of_padicDigit_padicShift_iter {x y : ℤ_[p]}
    (h : ∀ j : ℕ, padicDigit p (((padicShift p)^[j]) x) = padicDigit p (((padicShift p)^[j]) y)) :
    x = y := by
  apply PadicInt.ext_of_toZModPow.mp
  intro k
  rw [← appr_eq_iff_toZModPow_p]
  exact (appr_eq_iff_forall_padicDigit k x y).mpr fun j _ => h j

/-- The `0`-th `p`-adic digit of a canonical residue `(a.val : ℤ_[p])` (`a : Fin p`) is `a`. -/
theorem padicDigit_natCast_fin (a : Fin p) :
    padicDigit p (a.val : ℤ_[p]) = a :=
  padicDigit_eq_of_dvd (by rw [sub_self]; exact dvd_zero _)

/-- Digit-wise permutation `digitPermPadic p σ : ℤ_[p] → ℤ_[p]` applying `σ : Equiv.Perm (Fin p)`
independently to every base-`p` digit of `x ∈ ℤ_[p]`. -/
noncomputable def digitPermPadic (p : ℕ) [Fact (Nat.Prime p)]
    (σ : Equiv.Perm (Fin p)) (x : ℤ_[p]) : ℤ_[p] :=
  padicOfDigits p (fun j => σ (padicDigit p (((padicShift p)^[j]) x)))

theorem padicDigit_padicShift_iter_digitPermPadic (σ : Equiv.Perm (Fin p)) (x : ℤ_[p]) (j : ℕ) :
    padicDigit p (((padicShift p)^[j]) (digitPermPadic p σ x)) =
      σ (padicDigit p (((padicShift p)^[j]) x)) := by
  unfold digitPermPadic
  exact padicDigit_padicShift_iter_padicOfDigits _ j

theorem padicDigit_digitPermPadic (σ : Equiv.Perm (Fin p)) (x : ℤ_[p]) :
    padicDigit p (digitPermPadic p σ x) = σ (padicDigit p x) := by
  simpa using padicDigit_padicShift_iter_digitPermPadic σ x 0

theorem digitPermPadic_comm_shift (σ : Equiv.Perm (Fin p)) (x : ℤ_[p]) :
    digitPermPadic p σ (padicShift p x) = padicShift p (digitPermPadic p σ x) := by
  apply ext_of_padicDigit_padicShift_iter
  intro j
  rw [padicDigit_padicShift_iter_digitPermPadic, ← Function.iterate_succ_apply,
      ← Function.iterate_succ_apply, padicDigit_padicShift_iter_digitPermPadic]

theorem digitPermPadic_one (x : ℤ_[p]) :
    digitPermPadic p 1 x = x := by
  apply ext_of_padicDigit_padicShift_iter
  intro j
  rw [padicDigit_padicShift_iter_digitPermPadic]
  rfl

theorem digitPermPadic_mul (σ₁ σ₂ : Equiv.Perm (Fin p)) (x : ℤ_[p]) :
    digitPermPadic p (σ₁ * σ₂) x = digitPermPadic p σ₁ (digitPermPadic p σ₂ x) := by
  apply ext_of_padicDigit_padicShift_iter
  intro j
  rw [padicDigit_padicShift_iter_digitPermPadic, padicDigit_padicShift_iter_digitPermPadic,
      padicDigit_padicShift_iter_digitPermPadic]
  rfl

theorem digitPermPadic_appr_eq_iff (σ : Equiv.Perm (Fin p)) (k : ℕ) (x y : ℤ_[p]) :
    (digitPermPadic p σ x).appr k = (digitPermPadic p σ y).appr k ↔ x.appr k = y.appr k := by
  rw [appr_eq_iff_forall_padicDigit, appr_eq_iff_forall_padicDigit]
  constructor
  · intro h j hjk
    have hj := h j hjk
    rw [padicDigit_padicShift_iter_digitPermPadic, padicDigit_padicShift_iter_digitPermPadic] at hj
    exact σ.injective hj
  · intro h j hjk
    rw [padicDigit_padicShift_iter_digitPermPadic, padicDigit_padicShift_iter_digitPermPadic, h j hjk]

theorem norm_digitPermPadic_sub (σ : Equiv.Perm (Fin p)) (x y : ℤ_[p]) :
    ‖digitPermPadic p σ x - digitPermPadic p σ y‖ = ‖x - y‖ := by
  have hle_iff : ∀ k : ℕ,
      ‖digitPermPadic p σ x - digitPermPadic p σ y‖ ≤ (p : ℝ) ^ (-k : ℤ) ↔
      ‖x - y‖ ≤ (p : ℝ) ^ (-k : ℤ) := fun k => by
    rw [norm_sub_le_p_pow_iff, norm_sub_le_p_pow_iff, ← appr_eq_iff_toZModPow_p,
        ← appr_eq_iff_toZModPow_p]
    exact digitPermPadic_appr_eq_iff σ k x y
  by_cases hxy : x - y = 0
  · have hxy' : x = y := sub_eq_zero.mp hxy
    subst hxy'; simp
  · have hSxy : digitPermPadic p σ x - digitPermPadic p σ y ≠ 0 := by
      intro h0
      have hxy_eq : x = y := by
        apply PadicInt.ext_of_toZModPow.mp
        intro k
        rw [← appr_eq_iff_toZModPow_p, ← digitPermPadic_appr_eq_iff σ k x y, sub_eq_zero.mp h0]
      exact hxy (sub_eq_zero.mpr hxy_eq)
    rw [PadicInt.norm_eq_zpow_neg_valuation hSxy, PadicInt.norm_eq_zpow_neg_valuation hxy]
    have hv1 : (x - y).valuation ≤ (digitPermPadic p σ x - digitPermPadic p σ y).valuation := by
      have hle : ‖x - y‖ ≤ (p : ℝ) ^ (-(x - y).valuation : ℤ) := by
        rw [PadicInt.norm_eq_zpow_neg_valuation hxy]
      have hleS := (hle_iff (x - y).valuation).mpr hle
      exact (PadicInt.norm_le_pow_iff_le_valuation _ hSxy _).mp (by simpa using hleS)
    have hv2 : (digitPermPadic p σ x - digitPermPadic p σ y).valuation ≤ (x - y).valuation := by
      have hleS : ‖digitPermPadic p σ x - digitPermPadic p σ y‖ ≤
          (p : ℝ) ^ (-(digitPermPadic p σ x - digitPermPadic p σ y).valuation : ℤ) := by
        rw [PadicInt.norm_eq_zpow_neg_valuation hSxy]
      have hle := (hle_iff _).mp hleS
      exact (PadicInt.norm_le_pow_iff_le_valuation _ hxy _).mp (by simpa using hle)
    rw [le_antisymm hv2 hv1]

theorem digitPermPadic_isometry (σ : Equiv.Perm (Fin p)) :
    Isometry (digitPermPadic p σ) :=
  Isometry.of_dist_eq fun x y => by
    rw [dist_eq_norm, dist_eq_norm]
    exact norm_digitPermPadic_sub σ x y

theorem digitPermPadic_injective :
    Function.Injective (digitPermPadic p) := by
  intro σ₁ σ₂ heq
  ext a
  have h1 := congrArg (fun f => padicDigit p (f (a.val : ℤ_[p]))) heq
  rw [padicDigit_digitPermPadic, padicDigit_digitPermPadic, padicDigit_natCast_fin] at h1
  exact congrArg Fin.val h1

/-- **Universal `p`-Adic Shift Rigidity**: EVERY `p`-adic isometry `g : ℤ_[p] → ℤ_[p]` commuting
with the `p`-adic shift `padicShift p` is `digitPermPadic p σ` for a UNIQUE `σ ∈ Equiv.Perm (Fin p)`. -/
theorem padicShift_isometric_comm_unique {g : ℤ_[p] → ℤ_[p]}
    (hiso : Isometry g) (hcomm : ∀ x : ℤ_[p], g (padicShift p x) = padicShift p (g x)) :
    ∃! σ : Equiv.Perm (Fin p), g = digitPermPadic p σ := by
  have hnorm : ∀ x y : ℤ_[p], ‖g x - g y‖ = ‖x - y‖ := fun x y => by
    have hd := (isometry_iff_dist_eq.mp hiso) x y
    rwa [dist_eq_norm, dist_eq_norm] at hd
  have hdig_iff : ∀ x y : ℤ_[p],
      padicDigit p (g x) = padicDigit p (g y) ↔ padicDigit p x = padicDigit p y := fun x y => by
    rw [padicDigit_eq_iff, padicDigit_eq_iff,
        show (p : ℤ_[p]) = (p : ℤ_[p]) ^ 1 by rw [pow_one],
        p_pow_dvd_iff_toZModPow, p_pow_dvd_iff_toZModPow,
        ← norm_sub_le_p_pow_iff, ← norm_sub_le_p_pow_iff, hnorm]
  let f : Fin p → Fin p := fun a => padicDigit p (g (a.val : ℤ_[p]))
  have hfinj : Function.Injective f := by
    intro a b hab
    have h1 : padicDigit p (a.val : ℤ_[p]) = padicDigit p (b.val : ℤ_[p]) := (hdig_iff _ _).mp hab
    rwa [padicDigit_natCast_fin, padicDigit_natCast_fin] at h1
  let σ : Equiv.Perm (Fin p) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
  have hg_dig : ∀ x : ℤ_[p], padicDigit p (g x) = σ (padicDigit p x) := fun x => by
    have hsame : padicDigit p x = padicDigit p ((padicDigit p x).val : ℤ_[p]) :=
      (padicDigit_natCast_fin (padicDigit p x)).symm
    have h2 := (hdig_iff x ((padicDigit p x).val : ℤ_[p])).mpr hsame
    exact h2
  have hg_iter : ∀ j : ℕ, ∀ x : ℤ_[p], g (((padicShift p)^[j]) x) = ((padicShift p)^[j]) (g x) := by
    intro j
    induction j with
    | zero => intro x; rfl
    | succ j ih =>
      intro x
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hcomm, ih]
  refine ⟨σ, ?_, ?_⟩
  · funext x
    apply ext_of_padicDigit_padicShift_iter
    intro j
    rw [← hg_iter j x, hg_dig, padicDigit_padicShift_iter_digitPermPadic]
  · intro τ hτ
    exact digitPermPadic_injective (hτ.symm.trans (by
      funext x
      apply ext_of_padicDigit_padicShift_iter
      intro j
      rw [← hg_iter j x, hg_dig, padicDigit_padicShift_iter_digitPermPadic]))

/-- Conjugated `S_p` autoconjugacy `mwAutoconj M hdp hcop σ := Φ_M⁻¹ ∘ digitPermPadic p σ ∘ Φ_M`
for any coprime `p`-branch Matthews–Watts map `M` and any digit permutation `σ ∈ Equiv.Perm (Fin p)`. -/
noncomputable def mwAutoconj (M : MatthewsWattsMap) {p : ℕ} [Fact (Nat.Prime p)]
    (hdp : M.d = p) (hcop : M.IsCoprime) (σ : Equiv.Perm (Fin p)) (x : ℤ_[p]) : ℤ_[p] :=
  mwPadicConjInv M hdp hcop (digitPermPadic p σ (mwPadicConj M hdp x))

theorem mwAutoconj_isometry (M : MatthewsWattsMap) (hdp : M.d = p) (hcop : M.IsCoprime)
    (σ : Equiv.Perm (Fin p)) :
    Isometry (mwAutoconj M hdp hcop σ) := by
  exact (mwPadicConjInv_isometry M hdp hcop).comp
    ((digitPermPadic_isometry σ).comp (mwPadicConj_isometry M hdp hcop))

theorem mwAutoconj_comm (M : MatthewsWattsMap) (hdp : M.d = p) (hcop : M.IsCoprime)
    (σ : Equiv.Perm (Fin p)) (x : ℤ_[p]) :
    mwAutoconj M hdp hcop σ (mwPadic M hdp x) = mwPadic M hdp (mwAutoconj M hdp hcop σ x) := by
  apply (mwPadicConj_bijective M hdp hcop).1
  unfold mwAutoconj
  rw [mwPadicConj_comp_inv, mwPadicConj_semiconj, mwPadicConj_semiconj, mwPadicConj_comp_inv,
      digitPermPadic_comm_shift]

theorem mwAutoconj_one (M : MatthewsWattsMap) (hdp : M.d = p) (hcop : M.IsCoprime) :
    mwAutoconj M hdp hcop 1 = id := by
  funext x
  unfold mwAutoconj
  rw [digitPermPadic_one, mwPadicConjInv_comp, id_eq]

theorem mwAutoconj_mul (M : MatthewsWattsMap) (hdp : M.d = p) (hcop : M.IsCoprime)
    (σ₁ σ₂ : Equiv.Perm (Fin p)) :
    mwAutoconj M hdp hcop (σ₁ * σ₂) = mwAutoconj M hdp hcop σ₁ ∘ mwAutoconj M hdp hcop σ₂ := by
  funext x
  simp only [mwAutoconj, Function.comp_apply, mwPadicConj_comp_inv, digitPermPadic_mul]

theorem mwAutoconj_injective (M : MatthewsWattsMap) (hdp : M.d = p) (hcop : M.IsCoprime) :
    Function.Injective (mwAutoconj M hdp hcop) := by
  intro σ₁ σ₂ heq
  apply digitPermPadic_injective
  funext y
  have hx := congrArg (fun f => mwPadicConj M hdp (f (mwPadicConjInv M hdp hcop y))) heq
  dsimp only [mwAutoconj] at hx
  simpa only [mwPadicConj_comp_inv] using hx

/-- **Bundled `S_p` Isometric Autoconjugacy Action (`mwAutoconj_is_isom_autoconjugacy`)**:
for every coprime `p`-branch Matthews–Watts map `M`, `σ ↦ mwAutoconj M hdp hcop σ` is an injective
group action of `S_p = Equiv.Perm (Fin p)` by `p`-adic isometries commuting with `mwPadic M hdp`. -/
theorem mwAutoconj_is_isom_autoconjugacy (M : MatthewsWattsMap) (hdp : M.d = p)
    (hcop : M.IsCoprime) :
    (∀ σ : Equiv.Perm (Fin p), Isometry (mwAutoconj M hdp hcop σ)) ∧
    (∀ σ : Equiv.Perm (Fin p), ∀ x : ℤ_[p],
      mwAutoconj M hdp hcop σ (mwPadic M hdp x) = mwPadic M hdp (mwAutoconj M hdp hcop σ x)) ∧
    mwAutoconj M hdp hcop 1 = id ∧
    (∀ σ₁ σ₂ : Equiv.Perm (Fin p),
      mwAutoconj M hdp hcop (σ₁ * σ₂) = mwAutoconj M hdp hcop σ₁ ∘ mwAutoconj M hdp hcop σ₂) ∧
    Function.Injective (mwAutoconj M hdp hcop) :=
  ⟨mwAutoconj_isometry M hdp hcop,
   mwAutoconj_comm M hdp hcop,
   mwAutoconj_one M hdp hcop,
   mwAutoconj_mul M hdp hcop,
   mwAutoconj_injective M hdp hcop⟩

/-- Type of all `p`-adic isometric autoconjugacies of `mwPadic M hdp` on `ℤ_[p]`. -/
structure IsoAutoconjMW (M : MatthewsWattsMap) {p : ℕ} [Fact (Nat.Prime p)] (hdp : M.d = p) where
  /-- Underlying `p`-adic self-map on `ℤ_[p]`. -/
  toFun : ℤ_[p] → ℤ_[p]
  /-- `toFun` is a `p`-adic isometry. -/
  isometry_toFun : Isometry toFun
  /-- `toFun` commutes with `mwPadic M hdp`. -/
  comm_mwPadic : ∀ x : ℤ_[p], toFun (mwPadic M hdp x) = mwPadic M hdp (toFun x)

@[ext]
theorem IsoAutoconjMW.ext {M : MatthewsWattsMap} {hdp : M.d = p}
    {f g : IsoAutoconjMW M hdp} (h : f.toFun = g.toFun) : f = g := by
  cases f; cases g; cases h; rfl

/-- **Theorem 5.1 (`mwPadic_isometric_autoconjugacy_unique`) — Universal `S_p` Rigidity**:
for EVERY prime `p`, EVERY coprime `p`-branch Matthews–Watts map `M`, and EVERY `p`-adic isometry
`f : ℤ_[p] → ℤ_[p]` commuting with `mwPadic M hdp`, there exists a UNIQUE digit permutation
`σ ∈ Equiv.Perm (Fin p)` such that `f = mwAutoconj M hdp hcop σ`! -/
theorem mwPadic_isometric_autoconjugacy_unique (M : MatthewsWattsMap) (hdp : M.d = p)
    (hcop : M.IsCoprime) {f : ℤ_[p] → ℤ_[p]}
    (hiso : Isometry f) (hcomm : ∀ x : ℤ_[p], f (mwPadic M hdp x) = mwPadic M hdp (f x)) :
    ∃! σ : Equiv.Perm (Fin p), f = mwAutoconj M hdp hcop σ := by
  let g : ℤ_[p] → ℤ_[p] := fun y => mwPadicConj M hdp (f (mwPadicConjInv M hdp hcop y))
  have hg_iso : Isometry g :=
    (mwPadicConj_isometry M hdp hcop).comp (hiso.comp (mwPadicConjInv_isometry M hdp hcop))
  have hg_comm : ∀ y : ℤ_[p], g (padicShift p y) = padicShift p (g y) := fun y => by
    dsimp only [g]
    have hinv_shift : mwPadicConjInv M hdp hcop (padicShift p y) =
        mwPadic M hdp (mwPadicConjInv M hdp hcop y) := by
      apply (mwPadicConj_bijective M hdp hcop).1
      rw [mwPadicConj_comp_inv, mwPadicConj_semiconj, mwPadicConj_comp_inv]
    rw [hinv_shift, hcomm, mwPadicConj_semiconj]
  rcases padicShift_isometric_comm_unique hg_iso hg_comm with ⟨σ, hσ, huniq⟩
  refine ⟨σ, ?_, ?_⟩
  · funext x
    unfold mwAutoconj
    have hgx : g (mwPadicConj M hdp x) = digitPermPadic p σ (mwPadicConj M hdp x) :=
      congrFun hσ (mwPadicConj M hdp x)
    dsimp only [g] at hgx
    rw [mwPadicConjInv_comp] at hgx
    rw [← hgx, mwPadicConjInv_comp]
  · intro τ hτ
    apply huniq τ
    funext y
    dsimp only [g]
    rw [hτ]
    unfold mwAutoconj
    rw [mwPadicConj_comp_inv, mwPadicConj_comp_inv]

/-- Explicit bijection `Equiv.Perm (Fin p) ≃ IsoAutoconjMW M hdp` between the symmetric group `S_p`
and the group of all `p`-adic isometric autoconjugacies of `mwPadic M hdp`. -/
noncomputable def mwPadic_isometric_autoconjugacy_equiv_perm (M : MatthewsWattsMap)
    {p : ℕ} [Fact (Nat.Prime p)] (hdp : M.d = p) (hcop : M.IsCoprime) :
    Equiv.Perm (Fin p) ≃ IsoAutoconjMW M hdp :=
  Equiv.ofBijective
    (fun σ => ⟨mwAutoconj M hdp hcop σ, mwAutoconj_isometry M hdp hcop σ,
      mwAutoconj_comm M hdp hcop σ⟩)
    ⟨fun σ₁ σ₂ heq => mwAutoconj_injective M hdp hcop (congrArg IsoAutoconjMW.toFun heq),
     fun f => by
       rcases mwPadic_isometric_autoconjugacy_unique M hdp hcop f.isometry_toFun f.comm_mwPadic with
         ⟨σ, hσ, _⟩
       exact ⟨σ, IsoAutoconjMW.ext hσ.symm⟩⟩

theorem mwPadic_isometric_autoconjugacy_equiv_perm_apply (M : MatthewsWattsMap)
    (hdp : M.d = p) (hcop : M.IsCoprime) (σ : Equiv.Perm (Fin p)) :
    (mwPadic_isometric_autoconjugacy_equiv_perm M hdp hcop σ).toFun = mwAutoconj M hdp hcop σ :=
  rfl

/-- **Theorem 5.2 (`mwPadic_isometric_autoconjugacy_card`) — Exact `p!` Cardinality**:
for EVERY prime `p` and EVERY coprime `p`-branch Matthews–Watts map `M`, the group of `p`-adic
isometric autoconjugacies of `mwPadic M hdp` has EXACT cardinality `p!`. -/
theorem mwPadic_isometric_autoconjugacy_card (M : MatthewsWattsMap)
    (hdp : M.d = p) (hcop : M.IsCoprime) :
    Nat.card (IsoAutoconjMW M hdp) = Nat.factorial p := by
  rw [← Nat.card_congr (mwPadic_isometric_autoconjugacy_equiv_perm M hdp hcop),
      Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]

/-- **Theorem 5.3 (`mwAutoconj_nonabelian_of_three_le`) — Non-Abelian Rigidity for All Primes `p ≥ 3`**:
whenever `p ≥ 3`, the `p`-adic isometric autoconjugacy group of EVERY coprime `p`-branch
Matthews–Watts map is NON-ABELIAN (explicitly witnessed by the transpositions `(0 1)` and `(1 2)`
in `S_p`). -/
theorem mwAutoconj_nonabelian_of_three_le (M : MatthewsWattsMap)
    (hdp : M.d = p) (hcop : M.IsCoprime) (hp : 3 ≤ p) :
    ∃ f₁ f₂ : IsoAutoconjMW M hdp, f₁.toFun ∘ f₂.toFun ≠ f₂.toFun ∘ f₁.toFun := by
  let a0 : Fin p := ⟨0, by omega⟩
  let a1 : Fin p := ⟨1, by omega⟩
  let a2 : Fin p := ⟨2, by omega⟩
  let σ₁ : Equiv.Perm (Fin p) := Equiv.swap a0 a1
  let σ₂ : Equiv.Perm (Fin p) := Equiv.swap a1 a2
  have hne_perm : σ₁ * σ₂ ≠ σ₂ * σ₁ := by
    intro heq
    have hval := congrArg (fun σ : Equiv.Perm (Fin p) => (σ a0).val) heq
    have hL : ((σ₁ * σ₂) a0).val = 1 := by
      have ha01 : a0 ≠ a1 := by intro h; have := congrArg Fin.val h; simp [a0, a1] at this
      have ha02 : a0 ≠ a2 := by intro h; have := congrArg Fin.val h; simp [a0, a2] at this
      simp only [Equiv.Perm.coe_mul, Function.comp_apply, σ₁, σ₂,
        Equiv.swap_apply_of_ne_of_ne ha01 ha02, Equiv.swap_apply_left, a1]
    have hR : ((σ₂ * σ₁) a0).val = 2 := by
      simp only [Equiv.Perm.coe_mul, Function.comp_apply, σ₁, σ₂,
        Equiv.swap_apply_left, a2]
    omega
  refine ⟨mwPadic_isometric_autoconjugacy_equiv_perm M hdp hcop σ₁,
          mwPadic_isometric_autoconjugacy_equiv_perm M hdp hcop σ₂, ?_⟩
  intro hcomm
  have hmul : mwAutoconj M hdp hcop (σ₁ * σ₂) = mwAutoconj M hdp hcop (σ₂ * σ₁) := by
    rw [mwAutoconj_mul, mwAutoconj_mul]
    exact hcomm
  exact hne_perm (mwAutoconj_injective M hdp hcop hmul)

end UniversalAutoconjugacyRigidity

/-!
### Concrete Instantiations: Collatz (`p = 2`), Matthews–Watts Contractive (`p = 3`), & Matthews–Lupei (`p = 3`)
-/

section ConcretePadicInstantiations

local instance fact_prime_two_mw : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance fact_prime_three_mw : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- **Exact Collatz Bridge (`mwPadic_collatzMW_eq_compStep2`)**:
for `collatzMW` (`p = 2`), `mwPadic collatzMW rfl` agrees identically with `compStep2` on `ℤ_[2]`! -/
theorem mwPadic_collatzMW_eq_compStep2 (x : ℤ_[2]) :
    mwPadic collatzMW (p := 2) rfl x = compStep2 x := by
  have hmul := p_mul_mwPadic collatzMW (p := 2) rfl x
  have hlt : x.appr 1 < 2 := by simpa using PadicInt.appr_lt x 1
  by_cases heven : (2 : ℤ_[2]) ∣ x
  · have ha0 : x.appr 1 = 0 := (two_dvd_iff_appr_one x).mp heven
    have hbr : mwBranchPadic collatzMW (p := 2) rfl x = ⟨0, by decide⟩ := by
      apply Fin.ext; exact ha0
    rw [hbr] at hmul
    have h2 : (2 : ℤ_[2]) * mwPadic collatzMW (p := 2) rfl x = (2 : ℤ_[2]) * compStep2 x := by
      rw [two_mul_compStep2_even heven]
      simpa [collatzMW] using hmul
    exact mul_left_cancel₀ (prime_ne_zero_padic (p := 2)) h2
  · have ha1 : x.appr 1 = 1 := by
      have hne0 : x.appr 1 ≠ 0 := mt (two_dvd_iff_appr_one x).mpr heven
      omega
    have hbr : mwBranchPadic collatzMW (p := 2) rfl x = ⟨1, by decide⟩ := by
      apply Fin.ext; exact ha1
    rw [hbr] at hmul
    have h2 : (2 : ℤ_[2]) * mwPadic collatzMW (p := 2) rfl x = (2 : ℤ_[2]) * compStep2 x := by
      rw [two_mul_compStep2_odd heven]
      have h3 : (collatzMW.m ⟨1, by decide⟩ : ℤ_[2]) * x - (collatzMW.r ⟨1, by decide⟩ : ℤ_[2]) =
          3 * x + 1 := by
        simp [collatzMW]
      rwa [h3] at hmul
    exact mul_left_cancel₀ (prime_ne_zero_padic (p := 2)) h2

/-- **Collatz `S_2` Rigidity (`collatzMW_isometric_autoconjugacy_card`)**:
`collatzMW` (`p = 2`) has EXACTLY `2! = 2` `2`-adic isometric autoconjugacies (`id` and `omegaPadic`),
recovering the Monks–Yazinski classification directly from Universal `S_p` Rigidity. -/
theorem collatzMW_isometric_autoconjugacy_card :
    Nat.card (IsoAutoconjMW collatzMW (p := 2) rfl) = 2 :=
  mwPadic_isometric_autoconjugacy_card collatzMW (p := 2) rfl collatzMW_isCoprime

/-- **Identification of Monks–Yazinski's `omegaPadic` with the Transposition `(0 1) ∈ S_2`**:
`omegaPadic = mwAutoconj collatzMW rfl collatzMW_isCoprime (Equiv.swap 0 1)`. -/
theorem collatzMW_omegaPadic_eq_mwAutoconj_swap :
    omegaPadic =
      mwAutoconj collatzMW (p := 2) rfl collatzMW_isCoprime
        (Equiv.swap ⟨0, by decide⟩ ⟨1, by decide⟩) := by
  have hcomm : ∀ x : ℤ_[2],
      omegaPadic (mwPadic collatzMW (p := 2) rfl x) =
        mwPadic collatzMW (p := 2) rfl (omegaPadic x) := fun x => by
    rw [mwPadic_collatzMW_eq_compStep2, mwPadic_collatzMW_eq_compStep2]
    exact omegaPadic_autoconjugacy x
  rcases mwPadic_isometric_autoconjugacy_unique collatzMW (p := 2) rfl collatzMW_isCoprime
      omegaPadic_isometry hcomm with ⟨σ, hσ, _⟩
  have hne1 : σ ≠ 1 := by
    intro h1
    rw [h1, mwAutoconj_one collatzMW (p := 2) rfl collatzMW_isCoprime] at hσ
    exact omegaPadic_no_fixed_point 0 (congrFun hσ 0)
  have hswap : σ = Equiv.swap ⟨0, by decide⟩ ⟨1, by decide⟩ := by
    let a0 : Fin 2 := ⟨0, by decide⟩
    let a1 : Fin 2 := ⟨1, by decide⟩
    have h0_lt : (σ a0).val < 2 := (σ a0).isLt
    have h1_lt : (σ a1).val < 2 := (σ a1).isLt
    have hne_vals : (σ a0).val ≠ (σ a1).val := fun hv => by
      have := σ.injective (Fin.ext hv)
      exact absurd (congrArg Fin.val this) (by decide)
    have h01 : (σ a0).val = 1 := by
      by_contra hne
      have hv0 : (σ a0).val = 0 := by omega
      have hv1 : (σ a1).val = 1 := by omega
      apply hne1
      ext j
      fin_cases j
      · exact hv0
      · exact hv1
    have h10 : (σ a1).val = 0 := by omega
    ext i
    fin_cases i
    · change (σ a0).val = (Equiv.swap a0 a1 a0).val
      rw [Equiv.swap_apply_left]; exact h01
    · change (σ a1).val = (Equiv.swap a0 a1 a1).val
      rw [Equiv.swap_apply_right]; exact h10
  rwa [hswap] at hσ

/-- **Matthews–Watts 3-Branch Contractive Map (`p = 3`)**: exact `3! = 6` `3`-adic isometric
autoconjugacies forming the non-abelian group `S_3`. -/
theorem matthewsWattsContractive3_isometric_autoconjugacy_card :
    Nat.card (IsoAutoconjMW matthewsWattsContractive3 (p := 3) rfl) = 6 :=
  mwPadic_isometric_autoconjugacy_card matthewsWattsContractive3 (p := 3) rfl
    matthewsWattsContractive3_isCoprime

/-- **Master `3`-Adic Rigidity & Chaos Summary for `matthewsWattsContractive3` (`p = 3`)**:
isometric conjugacy to `padicShift 3`, Devaney chaos, exact `3^n` periodic points, exact `3! = 6`
isometric autoconjugacies, and non-abelian `S_3` symmetry. -/
theorem matthewsWattsContractive3_padic_master :
    Isometry (mwPadicConj matthewsWattsContractive3 (p := 3) rfl) ∧
    Function.Bijective (mwPadicConj matthewsWattsContractive3 (p := 3) rfl) ∧
    (∀ n : ℕ, 0 < n → (mwPeriodicPoints matthewsWattsContractive3 (p := 3) rfl n).ncard = 3 ^ n) ∧
    Nat.card (IsoAutoconjMW matthewsWattsContractive3 (p := 3) rfl) = 6 ∧
    (∃ f₁ f₂ : IsoAutoconjMW matthewsWattsContractive3 (p := 3) rfl,
      f₁.toFun ∘ f₂.toFun ≠ f₂.toFun ∘ f₁.toFun) :=
  ⟨mwPadicConj_isometry matthewsWattsContractive3 (p := 3) rfl matthewsWattsContractive3_isCoprime,
   mwPadicConj_bijective matthewsWattsContractive3 (p := 3) rfl matthewsWattsContractive3_isCoprime,
   fun _ hn => (mwPadic_periodic_ncard matthewsWattsContractive3 (p := 3) rfl
     matthewsWattsContractive3_isCoprime hn).2,
   matthewsWattsContractive3_isometric_autoconjugacy_card,
   mwAutoconj_nonabelian_of_three_le matthewsWattsContractive3 (p := 3) rfl
     matthewsWattsContractive3_isCoprime le_rfl⟩

/-- **Matthews–Lupei 3-Branch Expansive Map (`p = 3`)**: exact `3! = 6` `3`-adic isometric
autoconjugacies forming the non-abelian group `S_3`. -/
theorem matthewsLupei3_isometric_autoconjugacy_card :
    Nat.card (IsoAutoconjMW matthewsLupei3 (p := 3) rfl) = 6 :=
  mwPadic_isometric_autoconjugacy_card matthewsLupei3 (p := 3) rfl matthewsLupei3_isCoprime

/-- **Master `3`-Adic Rigidity & Chaos Summary for `matthewsLupei3` (`p = 3`)**:
isometric conjugacy to `padicShift 3`, exact `3^n` periodic points, exact `3! = 6` isometric
autoconjugacies, and non-abelian `S_3` symmetry. -/
theorem matthewsLupei3_padic_master :
    Isometry (mwPadicConj matthewsLupei3 (p := 3) rfl) ∧
    Function.Bijective (mwPadicConj matthewsLupei3 (p := 3) rfl) ∧
    (∀ n : ℕ, 0 < n → (mwPeriodicPoints matthewsLupei3 (p := 3) rfl n).ncard = 3 ^ n) ∧
    Nat.card (IsoAutoconjMW matthewsLupei3 (p := 3) rfl) = 6 ∧
    (∃ f₁ f₂ : IsoAutoconjMW matthewsLupei3 (p := 3) rfl,
      f₁.toFun ∘ f₂.toFun ≠ f₂.toFun ∘ f₁.toFun) :=
  ⟨mwPadicConj_isometry matthewsLupei3 (p := 3) rfl matthewsLupei3_isCoprime,
   mwPadicConj_bijective matthewsLupei3 (p := 3) rfl matthewsLupei3_isCoprime,
   fun _ hn => (mwPadic_periodic_ncard matthewsLupei3 (p := 3) rfl matthewsLupei3_isCoprime hn).2,
   matthewsLupei3_isometric_autoconjugacy_card,
   mwAutoconj_nonabelian_of_three_le matthewsLupei3 (p := 3) rfl matthewsLupei3_isCoprime le_rfl⟩

end ConcretePadicInstantiations

end
