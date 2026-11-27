module

public import Collatz.FrancoPomeranceCrandall
public import Mathlib.NumberTheory.LSeries.PrimesInAP
public import Mathlib.NumberTheory.NumberField.DedekindZeta
public import Mathlib.NumberTheory.NumberField.Ideal.KummerDedekind
public import Mathlib.NumberTheory.SumPrimeReciprocals

import Mathlib.Algebra.BigOperators.Ring.Nat
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Franco–Pomerance (1995) Theorem 2: Unconditional Density `1` of Strong Crandall / Wieferich Odd Integers

Building directly on the audited LTE / Crandall basin machinery in `Collatz.FrancoPomeranceCrandall`,
this file gives a **100% unconditional, zero-Chebotarev, zero-Artin, zero-GRH** formalization of
**Franco–Pomerance (1995) Theorem 2**: asymptotic natural density `1` (`100%`) of odd integers
`q ≥ 3` are Wieferich numbers (and hence Strong Crandall numbers whose `q x + 1` Collatz analogue
has an `O((log X)²)` density-`0` basin of `1`).

## Architecture (4 Pillars)
1. **§1 — Compact Pure-Kernel `> 10%` Wieferich CRT Certificate & General Odd-CRT Density Engine**:
   - General `powMod` order-divisibility certifier `prime_pow_dvd_orderOf_two_of_powMod_ne_one` and
     pure-kernel certifications for the 13 disjoint witness primes
     `R₃ = {7, 13, 19, 37, 61, 67, 73, 79, 97}` (with `{19, 37, 73}` at `e = 2`) and
     `R₅ = {11, 31, 41, 71}` (at `e = 1`).
   - General odd-integer periodic block density (`oddIcc3_periodic_density_tendsto`) and multi-modulus
     CRT factorization (`range_prod_filter_card_div`), proving an elementary lower density
     `123733317079676804 / 1233581256621752775 > 1 / 10` (`10.0304%`, beating `4 / 63 ≈ 6.35%`).
2. **§2 — Pure Degree-`p` Number Field `K_p = ℚ(2^{1/p})` & Kummer–Dedekind Splitting**:
   - Eisenstein irreducibility of `X^p - 2` at `2`, exact monomial trace calculation proving
     `NumberField.RingOfIntegers.exponent (pureRootInt p) ∣ 2 * p`, and Kummer–Dedekind complete
     splitting into `p` distinct prime ideals of norm `r` whenever `r ∉ {2, p}`, `r ≡ 1 (mod p)`,
     and `¬ p ∣ orderOf (2 : ZMod r)`.
3. **§3 — Zero-Euler-Product Dedekind Zeta Bound & Divergence of Witness Primes**:
   - Finite squarefree ideal product bound `∏_{𝔓 ∈ F} (1 + N(𝔓)^{-s}) ≤ (dedekindZeta K_p s).re`
     combined with `tendsto_sub_one_mul_dedekindZeta_nhdsGT` gives an upper bound
     `(1 / p) log(1 / (s - 1)) + C_bad` on splitting primes.
   - Elementary geometric-grid `Real.add_one_le_exp` telescoping of
     `ArithmeticFunction.vonMangoldt.eqOn_LFunctionResidueClassAux` gives a lower bound
     `((p - 1) (1 + 1 / (2 p)))⁻¹ log(1 / (s - 1)) - C₁` on all primes `r ≡ 1 (mod p)`.
   - Since `(p - 1)(1 + 1 / (2 p)) < p`, subtracting yields divergence of `∑ 1 / r` over witness
     primes `r ≡ 1 (mod p)` with `p ∣ orderOf (2 : ZMod r)` for EVERY odd prime `p`.
4. **§4 — Disjoint Multi-Prime CRT Sieve & Unconditional Franco–Pomerance Theorem 2 (Density `1`)**:
   - Combining `Nat.Primes.not_summable_one_div` with inductive disjoint witness sets `R_p` gives
     odd Wieferich density `≥ 1 - ε` for every `ε > 0`, proving **`franco_pomerance_density_one`**
     and **`franco_pomerance_strong_crandall_density_one`**.
-/

@[expose] public section

open scoped BigOperators Classical

/-!
## §1. Compact `> 10%` Pure-Kernel Wieferich Certificate & General Odd-CRT Density Engine
-/

section CompactWieferichSieve

/-- Odd integers in `[3, X]`. -/
def oddIcc3 (X : ℕ) : Finset ℕ :=
  (Finset.Icc 3 X).filter Odd

theorem mem_oddIcc3 {X q : ℕ} : q ∈ oddIcc3 X ↔ 3 ≤ q ∧ q ≤ X ∧ Odd q := by
  simp only [oddIcc3, Finset.mem_filter, Finset.mem_Icc, and_assoc]

theorem card_oddIcc3_ge (X : ℕ) (hX : 3 ≤ X) :
    (X - 1) / 2 ≤ (oddIcc3 X).card := by
  let f : ℕ → ℕ := fun k => 2 * k + 3
  have hsub : (Finset.range ((X - 1) / 2)).image f ⊆ oddIcc3 X := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨k, hk, rfl⟩
    rw [Finset.mem_range] at hk
    rw [mem_oddIcc3]
    dsimp only [f]
    exact ⟨by omega, by omega, ⟨k + 1, by omega⟩⟩
  have hinj : Function.Injective f := fun a b h => by dsimp only [f] at h; omega
  have hcard := Finset.card_le_card hsub
  rwa [Finset.card_image_of_injective _ hinj, Finset.card_range] at hcard

theorem card_oddIcc3_le (X : ℕ) :
    (oddIcc3 X).card ≤ (X + 1) / 2 := by
  have hsub : oddIcc3 X ⊆ (Finset.range ((X + 1) / 2)).image (fun k => 2 * k + 1) := by
    intro q hq
    rw [mem_oddIcc3] at hq
    rcases hq.2.2 with ⟨k, rfl⟩
    exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), rfl⟩
  have hcard := Finset.card_le_card hsub
  exact le_trans hcard (le_trans Finset.card_image_le (by rw [Finset.card_range]))

/-- Exact `powMod` criterion for `p ^ e ∣ orderOf (2 : ZMod r)`:
if `r` is an odd prime, `p` is prime, `r - 1 = p ^ a * u`, `1 ≤ e`, and
`powMod 2 (p ^ (e - 1) * u) r ≠ 1`, then `p ^ e ∣ orderOf (2 : ZMod r)`. -/
theorem prime_pow_dvd_orderOf_two_of_powMod_ne_one {p r a u e : ℕ}
    (hp : Nat.Prime p) (hr : Nat.Prime r) (hr_odd : Odd r)
    (hfac : p ^ a * u = r - 1) (he1 : 1 ≤ e)
    (hne : powMod 2 (p ^ (e - 1) * u) r ≠ 1) :
    p ^ e ∣ orderOf (2 : ZMod r) := by
  have hord_dvd : orderOf (2 : ZMod r) ∣ p ^ a * u := by
    have h := orderOf_two_dvd_totient hr_odd
    rwa [Nat.totient_prime hr, ← hfac] at h
  have hord_pos : 0 < orderOf (2 : ZMod r) :=
    orderOf_two_pos_of_odd hr_odd hr.one_lt
  by_contra hndvd
  set v := (orderOf (2 : ZMod r)).factorization p
  have hv_lt : v < e := by
    by_contra hge
    push Not at hge
    exact hndvd ((hp.pow_dvd_iff_le_factorization hord_pos.ne').mpr hge)
  have hv_le : v ≤ e - 1 := by omega
  have hv_dvd : p ^ v ∣ orderOf (2 : ZMod r) :=
    (hp.pow_dvd_iff_le_factorization hord_pos.ne').mpr le_rfl
  rcases hv_dvd with ⟨w, hw⟩
  have hw_ndvd : ¬ p ∣ w := by
    intro hpw
    rcases hpw with ⟨t, rfl⟩
    have hpv1 : p ^ (v + 1) ∣ orderOf (2 : ZMod r) := ⟨t, by rw [hw, pow_succ]; ring⟩
    have hle := (hp.pow_dvd_iff_le_factorization hord_pos.ne').mp hpv1
    omega
  have hw_dvd_u : w ∣ u := by
    have hw_dvd : w ∣ p ^ a * u := dvd_trans ⟨p ^ v, by rw [hw, mul_comm]⟩ hord_dvd
    have hcop_w : Nat.Coprime w (p ^ a) :=
      Nat.Coprime.pow_right a (hp.coprime_iff_not_dvd.mpr hw_ndvd).symm
    exact hcop_w.dvd_of_dvd_mul_left hw_dvd
  have hord_dvd_pe1u : orderOf (2 : ZMod r) ∣ p ^ (e - 1) * u := by
    rw [hw]
    exact mul_dvd_mul (Nat.pow_dvd_pow p hv_le) hw_dvd_u
  have hpow1 : (2 : ZMod r) ^ (p ^ (e - 1) * u) = 1 :=
    orderOf_dvd_iff_pow_eq_one.mp hord_dvd_pe1u
  have hmod1 : 2 ^ (p ^ (e - 1) * u) % r = 1 := by
    have hcast : ((2 ^ (p ^ (e - 1) * u) : ℕ) : ZMod r) = ((1 : ℕ) : ZMod r) := by
      simpa using hpow1
    have heq := (ZMod.natCast_eq_natCast_iff' _ _ r).mp hcast
    rwa [Nat.mod_eq_of_lt hr.one_lt] at heq
  rw [powMod_eq_mod] at hne
  exact hne hmod1

/-! ### Pure-Kernel Witness Order Certifications for `R₃` and `R₅` -/

theorem three_dvd_orderOf_two_mod_7 : 3 ∣ orderOf (2 : ZMod 7) := by
  rw [orderOf_two_mod_7]

theorem three_dvd_orderOf_two_mod_13 : 3 ∣ orderOf (2 : ZMod 13) := by
  rw [orderOf_two_mod_13]; decide

theorem nine_dvd_orderOf_two_mod_19 : 9 ∣ orderOf (2 : ZMod 19) := by
  rw [orderOf_two_mod_19]; decide

theorem nine_dvd_orderOf_two_mod_37 : 9 ∣ orderOf (2 : ZMod 37) := by
  have h := prime_pow_dvd_orderOf_two_of_powMod_ne_one (p := 3) (r := 37) (a := 2) (u := 4)
    (e := 2) (by decide) (by decide) ⟨18, rfl⟩ (by decide) (by decide) (by decide)
  simpa using h

theorem three_dvd_orderOf_two_mod_61 : 3 ∣ orderOf (2 : ZMod 61) := by
  have h := prime_pow_dvd_orderOf_two_of_powMod_ne_one (p := 3) (r := 61) (a := 1) (u := 20)
    (e := 1) (by decide) (by decide) ⟨30, rfl⟩ (by decide) le_rfl (by decide)
  simpa using h

theorem three_dvd_orderOf_two_mod_67 : 3 ∣ orderOf (2 : ZMod 67) := by
  have h := prime_pow_dvd_orderOf_two_of_powMod_ne_one (p := 3) (r := 67) (a := 1) (u := 22)
    (e := 1) (by decide) (by decide) ⟨33, rfl⟩ (by decide) le_rfl (by decide)
  simpa using h

theorem nine_dvd_orderOf_two_mod_73 : 9 ∣ orderOf (2 : ZMod 73) := by
  rw [orderOf_two_mod_73]

theorem three_dvd_orderOf_two_mod_79 : 3 ∣ orderOf (2 : ZMod 79) := by
  have h := prime_pow_dvd_orderOf_two_of_powMod_ne_one (p := 3) (r := 79) (a := 1) (u := 26)
    (e := 1) (by decide) (by decide) ⟨39, rfl⟩ (by decide) le_rfl (by decide)
  simpa using h

theorem three_dvd_orderOf_two_mod_97 : 3 ∣ orderOf (2 : ZMod 97) := by
  have h := prime_pow_dvd_orderOf_two_of_powMod_ne_one (p := 3) (r := 97) (a := 1) (u := 32)
    (e := 1) (by decide) (by decide) ⟨48, rfl⟩ (by decide) le_rfl (by decide)
  simpa using h

theorem five_dvd_orderOf_two_mod_11 : 5 ∣ orderOf (2 : ZMod 11) := by
  rw [orderOf_two_mod_11]; decide

theorem five_dvd_orderOf_two_mod_31 : 5 ∣ orderOf (2 : ZMod 31) := by
  have h := prime_pow_dvd_orderOf_two_of_powMod_ne_one (p := 5) (r := 31) (a := 1) (u := 6)
    (e := 1) (by decide) (by decide) ⟨15, rfl⟩ (by decide) le_rfl (by decide)
  simpa using h

theorem five_dvd_orderOf_two_mod_41 : 5 ∣ orderOf (2 : ZMod 41) := by
  have h := prime_pow_dvd_orderOf_two_of_powMod_ne_one (p := 5) (r := 41) (a := 1) (u := 8)
    (e := 1) (by decide) (by decide) ⟨20, rfl⟩ (by decide) le_rfl (by decide)
  simpa using h

theorem five_dvd_orderOf_two_mod_71 : 5 ∣ orderOf (2 : ZMod 71) := by
  have h := prime_pow_dvd_orderOf_two_of_powMod_ne_one (p := 5) (r := 71) (a := 1) (u := 14)
    (e := 1) (by decide) (by decide) ⟨35, rfl⟩ (by decide) le_rfl (by decide)
  simpa using h

/-- Direct corollary of `isWieferichNumber_of_prime_pow_dvd_order`:
if `p` is an odd prime, `q` is odd, `p ^ e ∣ q`, `¬ p ^ (e + 1) ∣ q` (`e ≥ 1`), and there is a
divisor `r ∣ q` coprime to `p` with `p ^ e ∣ orderOf (2 : ZMod r)`, then `IsWieferichNumber q`. -/
theorem isWieferichNumber_of_exact_prime_pow_and_witness {p e r q : ℕ}
    (hp : Nat.Prime p) (hp_odd : Odd p) (he : 1 ≤ e) (hq_odd : Odd q)
    (hpe_dvd : p ^ e ∣ q) (hpe1_ndvd : ¬ p ^ (e + 1) ∣ q)
    (hr_dvd : r ∣ q) (hr_cop : Nat.Coprime p r) (hord : p ^ e ∣ orderOf (2 : ZMod r)) :
    IsWieferichNumber q := by
  rcases hpe_dvd with ⟨m, rfl⟩
  have hm_odd : Odd m := by
    rcases Nat.even_or_odd m with hm_ev | hm_od
    · exfalso
      rcases hm_ev with ⟨t, rfl⟩
      rcases hq_odd with ⟨u, hu⟩
      have h2 : 2 ∣ p ^ e * (t + t) := ⟨p ^ e * t, by ring⟩
      omega
    · exact hm_od
  have hp_ndvd_m : ¬ p ∣ m := by
    intro hpm
    rcases hpm with ⟨t, rfl⟩
    exact hpe1_ndvd ⟨t, by rw [pow_succ]; ring⟩
  have hr_dvd_m : r ∣ m :=
    (Nat.Coprime.pow_left e hr_cop).symm.dvd_of_dvd_mul_left hr_dvd
  have hord_m : p ^ e ∣ orderOf (2 : ZMod m) :=
    dvd_trans hord (orderOf_two_dvd_of_dvd hr_dvd_m)
  exact isWieferichNumber_of_prime_pow_dvd_order hp hp_odd he hm_odd hp_ndvd_m hord_m

/-! ### General Odd-Integer Periodic Block & Multi-Modulus CRT Density Engine (over `Finset.range`) -/

/-- A predicate `P : ℕ → Prop` depends only on `n % M`. -/
def ModPeriodic (M : ℕ) (P : ℕ → Prop) : Prop :=
  ∀ n : ℕ, P n ↔ P (n % M)

theorem modPeriodic_congr {M : ℕ} {P : ℕ → Prop} (hP : ModPeriodic M P)
    {a b : ℕ} (h : a ≡ b [MOD M]) : P a ↔ P b := by
  rw [hP a, hP b, h]

theorem modPeriodic_dvd {d M : ℕ} (hdM : d ∣ M) : ModPeriodic M (fun n => d ∣ n) := by
  intro n; exact (Nat.dvd_mod_iff hdM).symm

theorem modPeriodic_not {M : ℕ} {P : ℕ → Prop} (hP : ModPeriodic M P) :
    ModPeriodic M (fun n => ¬ P n) := fun n => not_congr (hP n)

theorem modPeriodic_and {M : ℕ} {P Q : ℕ → Prop} (hP : ModPeriodic M P) (hQ : ModPeriodic M Q) :
    ModPeriodic M (fun n => P n ∧ Q n) := fun n => and_congr (hP n) (hQ n)

theorem modPeriodic_or {M : ℕ} {P Q : ℕ → Prop} (hP : ModPeriodic M P) (hQ : ModPeriodic M Q) :
    ModPeriodic M (fun n => P n ∨ Q n) := fun n => or_congr (hP n) (hQ n)

theorem modPeriodic_of_dvd {m M : ℕ} {P : ℕ → Prop} (hmM : m ∣ M) (hP : ModPeriodic m P) :
    ModPeriodic M P := by
  intro n
  rw [hP n, hP (n % M), Nat.mod_mod_of_dvd n hmM]

theorem modPeriodic_exists_dvd {S : Finset ℕ} {M : ℕ} (hS : ∀ r ∈ S, r ∣ M) :
    ModPeriodic M (fun x => ∃ r ∈ S, r ∣ x) := by
  intro x
  constructor
  · rintro ⟨r, hr, hd⟩; exact ⟨r, hr, (Nat.dvd_mod_iff (hS r hr)).mpr hd⟩
  · rintro ⟨r, hr, hd⟩; exact ⟨r, hr, (Nat.dvd_mod_iff (hS r hr)).mp hd⟩

/-- Every complete block of `M` consecutive odd integers `{2 * (b * M + j) + 3 | j < M}` hits each
residue class modulo odd `M ≥ 1` exactly once. -/
private theorem card_odd_block_filter_range {M : ℕ} (hM_odd : Odd M) (hM_pos : 0 < M)
    {P : ℕ → Prop} [DecidablePred P] (hP : ModPeriodic M P) (b : ℕ) :
    ((Finset.range M).filter (fun j => P (2 * (b * M + j) + 3))).card =
      ((Finset.range M).filter P).card := by
  have hcop2 : Nat.Coprime 2 M := Nat.coprime_two_left.mpr hM_odd
  let g : ℕ → ℕ := fun j => (2 * (b * M + j) + 3) % M
  refine Finset.card_bij (fun j _ => g j) ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
    exact ⟨Nat.mod_lt _ hM_pos, (hP _).mp hj.2⟩
  · intro j₁ hj₁ j₂ hj₂ heq
    simp only [Finset.mem_filter, Finset.mem_range] at hj₁ hj₂
    have hmod : 2 * (b * M + j₁) + 3 ≡ 2 * (b * M + j₂) + 3 [MOD M] := heq
    have hmod1 : 2 * j₁ + (2 * b * M + 3) ≡ 2 * j₂ + (2 * b * M + 3) [MOD M] := by
      simpa only [mul_add, add_assoc, add_left_comm, mul_assoc] using hmod
    have hmod2 : 2 * j₁ ≡ 2 * j₂ [MOD M] := Nat.ModEq.add_right_cancel' _ hmod1
    have hjmod : j₁ ≡ j₂ [MOD M] := Nat.ModEq.cancel_left_of_coprime hcop2.symm hmod2
    rwa [Nat.ModEq, Nat.mod_eq_of_lt hj₁.1, Nat.mod_eq_of_lt hj₂.1] at hjmod
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_range] at hr
    have : NeZero M := ⟨hM_pos.ne'⟩
    let u2 : (ZMod M)ˣ := ZMod.unitOfCoprime 2 hcop2
    let y : ZMod M := u2⁻¹ * ((r : ZMod M) - 3)
    have hgy_zmod : ((2 * (b * M + y.val) + 3 : ℕ) : ZMod M) = (r : ZMod M) := by
      push_cast
      simp only [ZMod.natCast_self, mul_zero, zero_add, ZMod.natCast_zmod_val]
      have hu2 : (2 : ZMod M) = (u2 : ZMod M) := rfl
      rw [hu2, ← mul_assoc, Units.mul_inv, one_mul, sub_add_cancel]
    have hgy : g y.val = r := by
      have hmod := (ZMod.natCast_eq_natCast_iff' _ _ M).mp hgy_zmod
      rwa [Nat.mod_eq_of_lt hr.1] at hmod
    refine ⟨y.val, ?_, hgy⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨ZMod.val_lt y, (hP _).mpr (by rw [show (2 * (b * M + y.val) + 3) % M = r from hgy]; exact hr.2)⟩

/-- **Exact Odd-Integer Periodic Density Theorem**:
for ANY odd modulus `M ≥ 1` and `M`-periodic predicate `P : ℕ → Prop`, the fraction of odd integers
`q ∈ [3, X]` satisfying `P q` converges to `((Finset.range M).filter P).card / M` as `X → ∞`. -/
theorem oddIcc3_periodic_density_tendsto {M : ℕ} (hM_odd : Odd M) (hM_pos : 0 < M)
    {P : ℕ → Prop} [DecidablePred P] (hP : ModPeriodic M P) :
    Filter.Tendsto
      (fun X : ℕ => ((((oddIcc3 X).filter P).card : ℝ) / ((oddIcc3 X).card : ℝ)))
      Filter.atTop (nhds ((((Finset.range M).filter P).card : ℝ) / (M : ℝ))) := by
  set C := ((Finset.range M).filter P).card
  have hC_le : C ≤ M := le_trans (Finset.card_filter_le _ _) (by rw [Finset.card_range])
  have hcount : ∀ X : ℕ, 3 ≤ X →
      let N := (X - 1) / 2
      (N / M) * C ≤ ((oddIcc3 X).filter P).card ∧
      ((oddIcc3 X).filter P).card ≤ (N / M + 1) * C := by
    intro X hX
    set N := (X - 1) / 2
    have hbij : ((oddIcc3 X).filter P).card =
        ((Finset.range N).filter (fun k => P (2 * k + 3))).card := by
      refine Finset.card_bij (fun q _ => (q - 3) / 2) ?_ ?_ ?_
      · intro q hq
        simp only [Finset.mem_filter, mem_oddIcc3, Finset.mem_range] at hq ⊢
        rcases hq with ⟨⟨hq3, hqX, ⟨t, rfl⟩⟩, hPq⟩
        have hqeq : 2 * ((2 * t + 1 - 3) / 2) + 3 = 2 * t + 1 := by omega
        exact ⟨by omega, by rwa [hqeq]⟩
      · intro q₁ hq₁ q₂ hq₂ heq
        simp only [Finset.mem_filter, mem_oddIcc3] at hq₁ hq₂
        rcases hq₁.1.2.2 with ⟨t₁, rfl⟩
        rcases hq₂.1.2.2 with ⟨t₂, rfl⟩
        omega
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_range] at hk
        refine ⟨2 * k + 3, ?_, by omega⟩
        simp only [Finset.mem_filter, mem_oddIcc3]
        exact ⟨⟨by omega, by omega, ⟨k + 1, by omega⟩⟩, hk.2⟩
    rw [hbij]
    have hblock_sum : ∀ Q : ℕ,
        ((Finset.range (Q * M)).filter (fun k => P (2 * k + 3))).card = Q * C := by
      intro Q
      induction Q with
      | zero => simp
      | succ Q ih =>
        have hsplit : Finset.range ((Q + 1) * M) =
            Finset.range (Q * M) ∪ (Finset.range M).image (fun j => Q * M + j) := by
          ext k
          simp only [Finset.mem_range, Finset.mem_union, Finset.mem_image]
          constructor
          · intro hk
            by_cases hlt : k < Q * M
            · exact Or.inl hlt
            · right
              have hsucc : (Q + 1) * M = Q * M + M := Nat.succ_mul Q M
              exact ⟨k - Q * M, by omega, by omega⟩
          · rintro (hlt | ⟨j, hj, rfl⟩)
            · have : Q * M ≤ (Q + 1) * M := Nat.mul_le_mul_right M (Nat.le_succ Q)
              omega
            · rw [Nat.succ_mul]; omega
        have hdisj : Disjoint (Finset.range (Q * M))
            ((Finset.range M).image (fun j => Q * M + j)) := by
          rw [Finset.disjoint_left]
          intro k hk1 hk2
          rw [Finset.mem_range] at hk1
          rcases Finset.mem_image.mp hk2 with ⟨j, _, rfl⟩
          omega
        rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint
          (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)), ih]
        have htail : (((Finset.range M).image (fun j => Q * M + j)).filter
            (fun k => P (2 * k + 3))).card = C := by
          rw [Finset.filter_image, Finset.card_image_of_injective _ (fun a b h => by omega)]
          exact card_odd_block_filter_range hM_odd hM_pos hP Q
        rw [htail, Nat.succ_mul]
    have hlo : (N / M) * M ≤ N := Nat.div_mul_le_self N M
    have hhi : N ≤ (N / M + 1) * M := by
      have := Nat.lt_div_mul_add (a := N) hM_pos
      rw [Nat.succ_mul]; omega
    constructor
    · rw [← hblock_sum (N / M)]
      exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hlo))
    · rw [← hblock_sum (N / M + 1)]
      exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hhi))
  have hodd_card_eq : ∀ X : ℕ, 3 ≤ X → (oddIcc3 X).card = (X - 1) / 2 := by
    intro X hX
    have h1 := card_oddIcc3_ge X hX
    have h2 : (oddIcc3 X).card ≤ (X - 1) / 2 := by
      have hsub : oddIcc3 X ⊆ (Finset.range ((X - 1) / 2)).image (fun k => 2 * k + 3) := by
        intro q hq
        rw [mem_oddIcc3] at hq
        rcases hq.2.2 with ⟨t, rfl⟩
        exact Finset.mem_image.mpr ⟨t - 1, Finset.mem_range.mpr (by omega), by omega⟩
      exact le_trans (Finset.card_le_card hsub) (le_trans Finset.card_image_le (by rw [Finset.card_range]))
    omega
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := exists_nat_gt ((2 * (M : ℝ)) / ε + 1)
  refine ⟨max 3 (2 * (K * M) + 3), fun X hX => ?_⟩
  have hX3 : 3 ≤ X := le_trans (le_max_left _ _) hX
  have hXK : K * M ≤ (X - 1) / 2 := by
    have h2 : 2 * (K * M) + 3 ≤ X := le_trans (le_max_right _ _) hX
    omega
  set N := (X - 1) / 2
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    have hK1 : 1 ≤ K := by
      have h1K : ((1 : ℕ) : ℝ) < (K : ℝ) := by
        rw [Nat.cast_one]
        linarith only [hK, show (0 : ℝ) < (2 * (M : ℝ)) / ε by positivity]
      exact (Nat.cast_lt.mp h1K).le
    exact Nat.cast_pos.mpr (le_trans (Nat.mul_pos hK1 hM_pos) hXK)
  have hM_posR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  have hNM_ge : (K : ℝ) * (M : ℝ) ≤ (N : ℝ) := by exact_mod_cast hXK
  have hbound : 2 * (M : ℝ) / (N : ℝ) < ε := by
    have hK_gt : (2 * (M : ℝ)) / ε < (K : ℝ) := by linarith only [hK]
    have hKM_gt : (2 * (M : ℝ)) / ε < (N : ℝ) := by
      have h1 : (K : ℝ) ≤ (K : ℝ) * (M : ℝ) := by
        have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_pos
        have hK0 : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
        nlinarith only [hM1, hK0]
      linarith only [hK_gt, h1, hNM_ge]
    rw [div_lt_iff₀ hN_pos]
    have := (div_lt_iff₀ hε).mp hKM_gt
    linarith only [this]
  rcases hcount X hX3 with ⟨hlo, hhi⟩
  rw [hodd_card_eq X hX3, Real.dist_eq, abs_lt]
  have hdiv_lo : (N : ℝ) - (M : ℝ) ≤ ((N / M : ℕ) : ℝ) * (M : ℝ) := by
    have hdm : (N / M) * M + N % M = N := by rw [mul_comm]; exact Nat.div_add_mod N M
    have hlt : N % M < M := Nat.mod_lt N hM_pos
    have hcast : ((N / M : ℕ) : ℝ) * (M : ℝ) + ((N % M : ℕ) : ℝ) = (N : ℝ) := by exact_mod_cast hdm
    have hltR : ((N % M : ℕ) : ℝ) < (M : ℝ) := by exact_mod_cast hlt
    linarith only [hcast, hltR]
  have hdiv_hi : ((N / M : ℕ) : ℝ) * (M : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self N M
  have hloR : (((N / M : ℕ) : ℝ) * (C : ℝ)) / (N : ℝ) ≤
      (((oddIcc3 X).filter P).card : ℝ) / (N : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast hlo) hN_pos.le
  have hhiR : (((oddIcc3 X).filter P).card : ℝ) / (N : ℝ) ≤
      ((((N / M : ℕ) : ℝ) + 1) * (C : ℝ)) / (N : ℝ) := by
    refine div_le_div_of_nonneg_right ?_ hN_pos.le
    have : ((oddIcc3 X).filter P).card ≤ (N / M) * C + C := by
      simpa [Nat.succ_mul] using hhi
    have hcast : (((oddIcc3 X).filter P).card : ℝ) ≤
        ((N / M : ℕ) : ℝ) * (C : ℝ) + (C : ℝ) := by exact_mod_cast this
    linarith only [hcast]
  have hC_leR : (C : ℝ) ≤ (M : ℝ) := by exact_mod_cast hC_le
  have hC_nn : (0 : ℝ) ≤ (C : ℝ) := Nat.cast_nonneg C
  have hlower_gap : (C : ℝ) / (M : ℝ) - (M : ℝ) / (N : ℝ) ≤
      (((N / M : ℕ) : ℝ) * (C : ℝ)) / (N : ℝ) := by
    have h1 : (N : ℝ) * (C : ℝ) - (M : ℝ) * (C : ℝ) ≤ ((N / M : ℕ) : ℝ) * (M : ℝ) * (C : ℝ) := by
      nlinarith only [hdiv_lo, hC_nn]
    have h2 : (M : ℝ) * (C : ℝ) ≤ (M : ℝ) * (M : ℝ) := by nlinarith only [hC_leR, hM_posR]
    have h3 : (N : ℝ) * (C : ℝ) - (M : ℝ) * (M : ℝ) ≤ ((N / M : ℕ) : ℝ) * (C : ℝ) * (M : ℝ) := by
      linarith only [h1, h2]
    rw [sub_le_iff_le_add]
    have hden : 0 < (M : ℝ) * (N : ℝ) := mul_pos hM_posR hN_pos
    rw [show (C : ℝ) / (M : ℝ) = ((N : ℝ) * (C : ℝ)) / ((M : ℝ) * (N : ℝ)) by
          field_simp [hM_posR.ne', hN_pos.ne'],
        show (((N / M : ℕ) : ℝ) * (C : ℝ)) / (N : ℝ) + (M : ℝ) / (N : ℝ) =
          (((N / M : ℕ) : ℝ) * (C : ℝ) * (M : ℝ) + (M : ℝ) * (M : ℝ)) / ((M : ℝ) * (N : ℝ)) by
          field_simp [hM_posR.ne', hN_pos.ne']]
    exact div_le_div_of_nonneg_right (by linarith only [h3]) hden.le
  have hupper_gap : ((((N / M : ℕ) : ℝ) + 1) * (C : ℝ)) / (N : ℝ) ≤
      (C : ℝ) / (M : ℝ) + (M : ℝ) / (N : ℝ) := by
    have h1 : ((N / M : ℕ) : ℝ) * (C : ℝ) * (M : ℝ) ≤ (N : ℝ) * (C : ℝ) := by
      nlinarith only [hdiv_hi, hC_nn]
    have h2 : (C : ℝ) * (M : ℝ) ≤ (M : ℝ) * (M : ℝ) := by nlinarith only [hC_leR, hM_posR]
    have hden : 0 < (M : ℝ) * (N : ℝ) := mul_pos hM_posR hN_pos
    rw [show ((((N / M : ℕ) : ℝ) + 1) * (C : ℝ)) / (N : ℝ) =
          (((N / M : ℕ) : ℝ) * (C : ℝ) * (M : ℝ) + (C : ℝ) * (M : ℝ)) / ((M : ℝ) * (N : ℝ)) by
          field_simp [hM_posR.ne', hN_pos.ne'],
        show (C : ℝ) / (M : ℝ) + (M : ℝ) / (N : ℝ) =
          ((N : ℝ) * (C : ℝ) + (M : ℝ) * (M : ℝ)) / ((M : ℝ) * (N : ℝ)) by
          field_simp [hM_posR.ne', hN_pos.ne']]
    exact div_le_div_of_nonneg_right (by linarith only [h1, h2]) hden.le
  have hM_div_lt : (M : ℝ) / (N : ℝ) < ε := by
    have : 0 < (M : ℝ) / (N : ℝ) := div_pos hM_posR hN_pos
    linarith only [hbound, this, show 2 * (M : ℝ) / (N : ℝ) = 2 * ((M : ℝ) / (N : ℝ)) by ring]
  change -ε < (((oddIcc3 X).filter P).card : ℝ) / (N : ℝ) - (C : ℝ) / (M : ℝ) ∧
    (((oddIcc3 X).filter P).card : ℝ) / (N : ℝ) - (C : ℝ) / (M : ℝ) < ε
  constructor <;> linarith only [hloR, hhiR, hlower_gap, hupper_gap, hM_div_lt]

/-- Two-modulus CRT filter cardinality factorization on `Finset.range (m * n)` for coprime `m, n ≥ 1`
and periodic predicates `P` (mod `m`), `Q` (mod `n`). -/
theorem range_mul_filter_card {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hcop : m.Coprime n)
    {P Q : ℕ → Prop} [DecidablePred P] [DecidablePred Q]
    (hP : ModPeriodic m P) (hQ : ModPeriodic n Q) :
    ((Finset.range (m * n)).filter (fun x => P x ∧ Q x)).card =
      ((Finset.range m).filter P).card * ((Finset.range n).filter Q).card := by
  rw [← Finset.card_product]
  refine Finset.card_bij (fun x _ => (x % m, x % n)) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_product] at hx ⊢
    exact ⟨⟨Nat.mod_lt x hm, (hP x).mp hx.2.1⟩, ⟨Nat.mod_lt x hn, (hQ x).mp hx.2.2⟩⟩
  · intro x₁ hx₁ x₂ hx₂ heq
    simp only [Finset.mem_filter, Finset.mem_range] at hx₁ hx₂
    have h1 : x₁ ≡ x₂ [MOD m] := congrArg Prod.fst heq
    have h2 : x₁ ≡ x₂ [MOD n] := congrArg Prod.snd heq
    have hmn : x₁ ≡ x₂ [MOD m * n] := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨h1, h2⟩
    rwa [Nat.ModEq, Nat.mod_eq_of_lt hx₁.1, Nat.mod_eq_of_lt hx₂.1] at hmn
  · rintro ⟨a, b⟩ hab
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_range] at hab
    let k := Nat.chineseRemainder hcop a b
    refine ⟨k.val % (m * n), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_range]
      have hkm : k.val % (m * n) ≡ a [MOD m] := by
        have h1 : k.val % (m * n) ≡ k.val [MOD m] :=
          Nat.ModEq.of_dvd (dvd_mul_right m n) (Nat.mod_modEq k.val (m * n))
        exact h1.trans k.prop.1
      have hkn : k.val % (m * n) ≡ b [MOD n] := by
        have h2 : k.val % (m * n) ≡ k.val [MOD n] :=
          Nat.ModEq.of_dvd (dvd_mul_left n m) (Nat.mod_modEq k.val (m * n))
        exact h2.trans k.prop.2
      exact ⟨Nat.mod_lt _ (Nat.mul_pos hm hn),
        (modPeriodic_congr hP hkm).mpr hab.1.2, (modPeriodic_congr hQ hkn).mpr hab.2.2⟩
    · have hkm : k.val % (m * n) % m = a := by
        rw [Nat.mod_mod_of_dvd _ (dvd_mul_right m n)]
        have := k.prop.1; rwa [Nat.ModEq, Nat.mod_eq_of_lt hab.1.1] at this
      have hkn : k.val % (m * n) % n = b := by
        rw [Nat.mod_mod_of_dvd _ (dvd_mul_left n m)]
        have := k.prop.2; rwa [Nat.ModEq, Nat.mod_eq_of_lt hab.2.1] at this
      exact Prod.ext hkm hkn

/-- Multi-modulus CRT density factorization over any finite index set `S : Finset ι` of pairwise
coprime positive moduli `m i` and periodic predicates `B i` (mod `m i`). -/
theorem range_prod_filter_card_div {ι : Type*} [DecidableEq ι] (S : Finset ι) (m : ι → ℕ)
    (hpos : ∀ i ∈ S, 0 < m i)
    (hcop : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (m i).Coprime (m j))
    (B : ι → ℕ → Prop) [∀ i, DecidablePred (B i)] (hB : ∀ i ∈ S, ModPeriodic (m i) (B i)) :
    (((Finset.range (∏ i ∈ S, m i)).filter (fun x => ∀ i ∈ S, B i x)).card : ℝ) /
        ((∏ i ∈ S, m i : ℕ) : ℝ) =
      ∏ i ∈ S, ((((Finset.range (m i)).filter (B i)).card : ℝ) / (m i : ℝ)) := by
  induction S using Finset.induction_on with
  | empty =>
    simp
  | @insert a s ha ih =>
    have hpos_a : 0 < m a := hpos a (Finset.mem_insert_self a s)
    have hpos_s : ∀ i ∈ s, 0 < m i := fun i hi => hpos i (Finset.mem_insert_of_mem hi)
    have hpos_prod : 0 < ∏ i ∈ s, m i := Finset.prod_pos hpos_s
    have hcop_s : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (m i).Coprime (m j) :=
      fun i hi j hj hne => hcop i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hne
    have hcop_as : (m a).Coprime (∏ i ∈ s, m i) :=
      Nat.Coprime.prod_right fun i hi =>
        hcop a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi) (fun h => ha (h ▸ hi))
    have hB_a : ModPeriodic (m a) (B a) := hB a (Finset.mem_insert_self a s)
    have hB_s : ∀ i ∈ s, ModPeriodic (m i) (B i) := fun i hi => hB i (Finset.mem_insert_of_mem hi)
    have hB_all : ModPeriodic (∏ i ∈ s, m i) (fun x => ∀ i ∈ s, B i x) := by
      intro x
      exact forall₂_congr fun i hi =>
        modPeriodic_of_dvd (Finset.dvd_prod_of_mem m hi) (hB_s i hi) x
    have hfilt : (Finset.range (m a * ∏ i ∈ s, m i)).filter (fun x => ∀ i ∈ insert a s, B i x) =
        (Finset.range (m a * ∏ i ∈ s, m i)).filter (fun x => B a x ∧ ∀ i ∈ s, B i x) := by
      ext x; simp [Finset.mem_insert, forall_eq_or_imp]
    have hmul := range_mul_filter_card hpos_a hpos_prod hcop_as hB_a hB_all
    have hcard : ((Finset.range (m a * ∏ i ∈ s, m i)).filter
        (fun x => ∀ i ∈ insert a s, B i x)).card =
        ((Finset.range (m a)).filter (B a)).card *
        ((Finset.range (∏ i ∈ s, m i)).filter (fun x => ∀ i ∈ s, B i x)).card := by
      rw [hfilt]; convert hmul
    rw [Finset.prod_insert ha, Finset.prod_insert ha, hcard,
      Nat.cast_mul, Nat.cast_mul, mul_div_mul_comm, ih hpos_s hcop_s hB_s]

/-- Helper: fraction of `Finset.range (∏ r ∈ R, r)` divisible by at least one `r ∈ S` (`S ⊆ R`). -/
theorem range_prod_exists_dvd_density (R S : Finset ℕ) (hSR : S ⊆ R)
    (hR_prime : ∀ r ∈ R, Nat.Prime r) :
    (((Finset.range (∏ r ∈ R, r)).filter (fun y => ∃ r ∈ S, r ∣ y)).card : ℝ) /
        ((∏ r ∈ R, r : ℕ) : ℝ) =
      1 - ∏ r ∈ S, (1 - (1 : ℝ) / (r : ℝ)) := by
  have hR_pos : ∀ r ∈ R, 0 < r := fun r hr => (hR_prime r hr).pos
  have hprod_pos : 0 < ∏ r ∈ R, r := Finset.prod_pos hR_pos
  have hcop_R : ∀ r₁ ∈ R, ∀ r₂ ∈ R, r₁ ≠ r₂ → r₁.Coprime r₂ :=
    fun r₁ hr₁ r₂ hr₂ hne => (Nat.coprime_primes (hR_prime r₁ hr₁) (hR_prime r₂ hr₂)).mpr hne
  let Q : ℕ → Prop := fun y => ∃ r ∈ S, r ∣ y
  let B : ℕ → ℕ → Prop := fun r y => if r ∈ S then ¬ r ∣ y else True
  have hB_per : ∀ r ∈ R, ModPeriodic r (B r) := by
    intro r _ y
    dsimp only [B]; split_ifs
    · exact (Nat.dvd_mod_iff dvd_rfl).symm.not
    · exact Iff.rfl
  have hnotQ_card : ((Finset.range (∏ r ∈ R, r)).filter (fun y => ¬ Q y)).card =
      ((Finset.range (∏ r ∈ R, r)).filter (fun y => ∀ r ∈ R, B r y)).card := by
    congr 1; ext y
    simp only [Finset.mem_filter, Finset.mem_range, Q, B, not_exists, not_and]
    refine and_congr_right fun _ => ⟨fun h r _ => ?_, fun h r hrS => ?_⟩
    · split_ifs with hrS
      exact h r hrS
    · have := h r (hSR hrS); simpa [hrS] using this
  have hB_each : ∀ r ∈ R,
      (((Finset.range r).filter (B r)).card : ℝ) / (r : ℝ) =
        if r ∈ S then 1 - (1 : ℝ) / (r : ℝ) else 1 := by
    intro r hr
    have hr_pos : 0 < r := hR_pos r hr
    have hr_posR : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr_pos
    by_cases hrS : r ∈ S
    · have hcard : ((Finset.range r).filter (B r)).card = ((Finset.range r).erase 0).card := by
        congr 1; ext y
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_erase, B, hrS, ↓reduceIte]
        constructor
        · rintro ⟨hlt, hnd⟩
          exact ⟨fun h0 => hnd (h0 ▸ dvd_zero r), hlt⟩
        · rintro ⟨hne0, hlt⟩
          exact ⟨hlt, fun hd => by have := Nat.le_of_dvd (Nat.pos_of_ne_zero hne0) hd; omega⟩
      simp only [hrS, ↓reduceIte]
      rw [hcard, Finset.card_erase_of_mem (Finset.mem_range.mpr hr_pos), Finset.card_range,
        Nat.cast_sub hr_pos, Nat.cast_one]
      field_simp [hr_posR.ne']
    · have hcard : ((Finset.range r).filter (B r)).card = r := by
        have h1 : (Finset.range r).filter (B r) = Finset.range r := by
          ext y; simp [B, hrS]
        rw [h1, Finset.card_range]
      simp only [hrS, ↓reduceIte, hcard, div_self hr_posR.ne']
  have hprod_ite : ∏ r ∈ R, (if r ∈ S then 1 - (1 : ℝ) / (r : ℝ) else 1) =
      ∏ r ∈ S, (1 - (1 : ℝ) / (r : ℝ)) := by
    rw [← Finset.prod_filter]
    congr 1; ext r; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun h => hSR h
  have hnotQ_div : (((Finset.range (∏ r ∈ R, r)).filter (fun y => ¬ Q y)).card : ℝ) /
      ((∏ r ∈ R, r : ℕ) : ℝ) = ∏ r ∈ S, (1 - (1 : ℝ) / (r : ℝ)) := by
    rw [hnotQ_card]
    have h := range_prod_filter_card_div R id hR_pos hcop_R B hB_per
    rw [show ∏ r ∈ R, id r = ∏ r ∈ R, r from rfl] at h
    calc (((Finset.range (∏ r ∈ R, r)).filter (fun y => ∀ r ∈ R, B r y)).card : ℝ) /
            ((∏ r ∈ R, r : ℕ) : ℝ)
        = ∏ r ∈ R, ((((Finset.range r).filter (B r)).card : ℝ) / (r : ℝ)) := by
            convert h <;> rfl
      _ = ∏ r ∈ R, (if r ∈ S then 1 - (1 : ℝ) / (r : ℝ) else 1) :=
            Finset.prod_congr rfl fun r hr => by convert hB_each r hr
      _ = ∏ r ∈ S, (1 - (1 : ℝ) / (r : ℝ)) := hprod_ite
  have hcompl : ((Finset.range (∏ r ∈ R, r)).filter Q).card +
      ((Finset.range (∏ r ∈ R, r)).filter (fun y => ¬ Q y)).card = ∏ r ∈ R, r := by
    have h := Finset.card_filter_add_card_filter_not (s := Finset.range (∏ r ∈ R, r)) (p := Q)
    rwa [Finset.card_range] at h
  have hcomplR : (((Finset.range (∏ r ∈ R, r)).filter Q).card : ℝ) +
      (((Finset.range (∏ r ∈ R, r)).filter (fun y => ¬ Q y)).card : ℝ) =
      ((∏ r ∈ R, r : ℕ) : ℝ) := by exact_mod_cast hcompl
  have hprod_posR : (0 : ℝ) < ((∏ r ∈ R, r : ℕ) : ℝ) := Nat.cast_pos.mpr hprod_pos
  rw [← hnotQ_div]
  field_simp [hprod_posR.ne']
  linarith only [hcomplR]

/-- Exact density of `q` NOT caught by a single prime `p` (`e = 1`) and a finite set `R` of
distinct primes `r ≠ p` inside `Finset.range (p ^ 2 * ∏ r ∈ R, r)`. -/
theorem range_prime_sq_not_caught_density {p : ℕ} (hp : Nat.Prime p) (R : Finset ℕ)
    (hR_prime : ∀ r ∈ R, Nat.Prime r) (hp_nmem : p ∉ R) :
    let M := p ^ 2 * ∏ r ∈ R, r
    let NotCaught : ℕ → Prop :=
      fun x => ¬ ((p ∣ x ∧ ¬ p ^ 2 ∣ x) ∧ ∃ r ∈ R, r ∣ x)
    (((Finset.range M).filter NotCaught).card : ℝ) / (M : ℝ) =
      1 - (((p - 1 : ℕ) : ℝ) / (p : ℝ) ^ 2) * (1 - ∏ r ∈ R, (1 - (1 : ℝ) / (r : ℝ))) := by
  intro M NotCaught
  have hp2_pos : 0 < p ^ 2 := pow_pos hp.pos 2
  have hprod_pos : 0 < ∏ r ∈ R, r := Finset.prod_pos fun r hr => (hR_prime r hr).pos
  have hM_pos : 0 < M := Nat.mul_pos hp2_pos hprod_pos
  have hcop_pR : (p ^ 2).Coprime (∏ r ∈ R, r) :=
    Nat.Coprime.pow_left 2 <| Nat.Coprime.prod_right fun r hr =>
      (Nat.coprime_primes hp (hR_prime r hr)).mpr (fun h => hp_nmem (h ▸ hr))
  let P1 : ℕ → Prop := fun x => p ∣ x ∧ ¬ p ^ 2 ∣ x
  let Q1 : ℕ → Prop := fun x => ∃ r ∈ R, r ∣ x
  have hP1_per : ModPeriodic (p ^ 2) P1 :=
    modPeriodic_and (modPeriodic_dvd (dvd_pow_self p (by decide))) (modPeriodic_not (modPeriodic_dvd dvd_rfl))
  have hQ1_per : ModPeriodic (∏ r ∈ R, r) Q1 :=
    modPeriodic_exists_dvd fun r hr => Finset.dvd_prod_of_mem _ hr
  have hP1_card : ((Finset.range (p ^ 2)).filter P1).card = p - 1 := by
    have hbij : ((Finset.range (p ^ 2)).filter P1).card = (Finset.Icc 1 (p - 1)).card := by
      refine Finset.card_bij (fun a _ => a / p) ?_ ?_ ?_
      · intro a ha
        simp only [Finset.mem_filter, Finset.mem_range, P1, Finset.mem_Icc] at ha ⊢
        rcases ha.2.1 with ⟨k, hk⟩
        have hk0 : k ≠ 0 := fun h0 => ha.2.2 (by rw [hk, h0, mul_zero]; exact dvd_zero _)
        have hkp : k < p := by
          by_contra hge; push Not at hge
          have : p ^ 2 ≤ p * k := by rw [sq]; exact Nat.mul_le_mul_left p hge
          omega
        have hdiv : a / p = k := by rw [hk, Nat.mul_div_right k hp.pos]
        omega
      · intro a₁ ha₁ a₂ ha₂ heq
        simp only [Finset.mem_filter, Finset.mem_range, P1] at ha₁ ha₂
        have h1 : a₁ = p * (a₁ / p) := (Nat.mul_div_cancel' ha₁.2.1).symm
        have h2 : a₂ = p * (a₂ / p) := (Nat.mul_div_cancel' ha₂.2.1).symm
        rw [h1, h2, heq]
      · intro k hk
        rw [Finset.mem_Icc] at hk
        have hkp : p * k < p ^ 2 := by
          rw [sq]; exact Nat.mul_lt_mul_of_pos_left (by omega) hp.pos
        refine ⟨p * k, ?_, Nat.mul_div_right k hp.pos⟩
        simp only [Finset.mem_filter, Finset.mem_range, P1]
        exact ⟨hkp, dvd_mul_right p k, fun h => by
          have := Nat.le_of_dvd (Nat.mul_pos hp.pos (by omega)) h; omega⟩
    rw [hbij, Nat.card_Icc]; omega
  have hCaught_card : ((Finset.range M).filter (fun x => P1 x ∧ Q1 x)).card =
      (p - 1) * ((Finset.range (∏ r ∈ R, r)).filter Q1).card := by
    dsimp only [M]
    rw [range_mul_filter_card hp2_pos hprod_pos hcop_pR hP1_per hQ1_per, hP1_card]
  have hQ1_div := range_prod_exists_dvd_density R R Finset.Subset.rfl hR_prime
  have hCaught_div : (((Finset.range M).filter (fun x => P1 x ∧ Q1 x)).card : ℝ) / (M : ℝ) =
      (((p - 1 : ℕ) : ℝ) / (p : ℝ) ^ 2) * (1 - ∏ r ∈ R, (1 - (1 : ℝ) / (r : ℝ))) := by
    rw [hCaught_card, Nat.cast_mul, show (M : ℝ) = (p : ℝ) ^ 2 * ((∏ r ∈ R, r : ℕ) : ℝ) by
      dsimp only [M]; push_cast; rfl, mul_div_mul_comm, hQ1_div]
  have hcompl : ((Finset.range M).filter NotCaught).card +
      ((Finset.range M).filter (fun x => P1 x ∧ Q1 x)).card = M := by
    have h := Finset.card_filter_add_card_filter_not (s := Finset.range M) (p := fun x => P1 x ∧ Q1 x)
    rw [Finset.card_range] at h
    simpa [NotCaught, P1, Q1, add_comm] using h
  have hcomplR : (((Finset.range M).filter NotCaught).card : ℝ) +
      (((Finset.range M).filter (fun x => P1 x ∧ Q1 x)).card : ℝ) = (M : ℝ) := by
    exact_mod_cast hcompl
  have hM_posR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  rw [← hCaught_div]
  field_simp [hM_posR.ne']
  linarith only [hcomplR]

/-- The 9 disjoint witness primes for `p = 3` (`e = 1`, with `{19, 37, 73}` also certifying `e = 2`). -/
def certR3 : Finset ℕ := {7, 13, 19, 37, 61, 67, 73, 79, 97}
/-- The 3 witness primes in `certR3` with `9 ∣ orderOf (2 : ZMod r)`. -/
def certR3Sq : Finset ℕ := {19, 37, 73}
/-- The 4 disjoint witness primes for `p = 5` (`e = 1`). -/
def certR5 : Finset ℕ := {11, 31, 41, 71}

private theorem certR3_prime : ∀ r ∈ certR3, Nat.Prime r := by
  intro r hr; simp only [certR3, Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem certR5_prime : ∀ r ∈ certR5, Nat.Prime r := by
  intro r hr; simp only [certR5, Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl <;> decide

private theorem certR3_odd : ∀ r ∈ certR3, Odd r := by
  intro r hr; simp only [certR3, Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact Nat.odd_iff.mpr (by decide)

private theorem certR5_odd : ∀ r ∈ certR5, Odd r := by
  intro r hr; simp only [certR5, Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl <;> exact Nat.odd_iff.mpr (by decide)

private theorem odd_finset_prod {ι : Type*} (S : Finset ι) (f : ι → ℕ)
    (hf : ∀ i ∈ S, Odd (f i)) : Odd (∏ i ∈ S, f i) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0, rfl⟩
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact Odd.mul (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Exact `e ∈ {1, 2}` uncaught density at `p = 3` on `Finset.range (27 * ∏ r ∈ certR3, r)`. -/
private theorem range_cert3_not_caught_density :
    let M3 := 27 * ∏ r ∈ certR3, r
    let NotCaught3 : ℕ → Prop :=
      fun x => ¬ (((3 ∣ x ∧ ¬ 9 ∣ x) ∧ ∃ r ∈ certR3, r ∣ x) ∨
                  ((9 ∣ x ∧ ¬ 27 ∣ x) ∧ ∃ r ∈ certR3Sq, r ∣ x))
    (((Finset.range M3).filter NotCaught3).card : ℝ) / (M3 : ℝ) =
      1 - ((6 : ℝ) / 27) * (1 - ∏ r ∈ certR3, (1 - (1 : ℝ) / (r : ℝ))) -
          ((2 : ℝ) / 27) * (1 - ∏ r ∈ certR3Sq, (1 - (1 : ℝ) / (r : ℝ))) := by
  intro M3 NotCaught3
  have hR3Sq_sub : certR3Sq ⊆ certR3 := by decide
  have hprod_pos : 0 < ∏ r ∈ certR3, r := Finset.prod_pos fun r hr => (certR3_prime r hr).pos
  have h27_pos : (0 : ℕ) < 27 := by decide
  have hM3_pos : 0 < M3 := Nat.mul_pos h27_pos hprod_pos
  have hcop_3R : (27 : ℕ).Coprime (∏ r ∈ certR3, r) := by
    rw [show (27 : ℕ) = 3 ^ 3 by decide]
    refine Nat.Coprime.pow_left 3 <| Nat.Coprime.prod_right fun r hr =>
      (Nat.coprime_primes (by decide) (certR3_prime r hr)).mpr ?_
    intro h3r; subst h3r; exact (by decide : 3 ∉ certR3) hr
  let P1 : ℕ → Prop := fun x => 3 ∣ x ∧ ¬ 9 ∣ x
  let Q1 : ℕ → Prop := fun x => ∃ r ∈ certR3, r ∣ x
  let P2 : ℕ → Prop := fun x => 9 ∣ x ∧ ¬ 27 ∣ x
  let Q2 : ℕ → Prop := fun x => ∃ r ∈ certR3Sq, r ∣ x
  have hP1_per : ModPeriodic 27 P1 :=
    modPeriodic_and (modPeriodic_dvd (by decide)) (modPeriodic_not (modPeriodic_dvd (by decide)))
  have hP2_per : ModPeriodic 27 P2 :=
    modPeriodic_and (modPeriodic_dvd (by decide)) (modPeriodic_not (modPeriodic_dvd dvd_rfl))
  have hQ1_per : ModPeriodic (∏ r ∈ certR3, r) Q1 :=
    modPeriodic_exists_dvd fun r hr => Finset.dvd_prod_of_mem _ hr
  have hQ2_per : ModPeriodic (∏ r ∈ certR3, r) Q2 :=
    modPeriodic_exists_dvd fun r hr => Finset.dvd_prod_of_mem _ (hR3Sq_sub hr)
  have hP1_card : ((Finset.range 27).filter P1).card = 6 := by decide
  have hP2_card : ((Finset.range 27).filter P2).card = 2 := by decide
  have hdisj : Disjoint ((Finset.range M3).filter (fun x => P1 x ∧ Q1 x))
      ((Finset.range M3).filter (fun x => P2 x ∧ Q2 x)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_filter, P1, P2] at hx1 hx2
    exact hx1.2.1.2 hx2.2.1.1
  have hcompl : ((Finset.range M3).filter NotCaught3).card +
      ((Finset.range M3).filter (fun x => P1 x ∧ Q1 x)).card +
      ((Finset.range M3).filter (fun x => P2 x ∧ Q2 x)).card = M3 := by
    have hunion : (Finset.range M3).filter (fun x => (P1 x ∧ Q1 x) ∨ (P2 x ∧ Q2 x)) =
        (Finset.range M3).filter (fun x => P1 x ∧ Q1 x) ∪
        (Finset.range M3).filter (fun x => P2 x ∧ Q2 x) := Finset.filter_or _ _ _
    have h := Finset.card_filter_add_card_filter_not (s := Finset.range M3)
      (p := fun x => (P1 x ∧ Q1 x) ∨ (P2 x ∧ Q2 x))
    rw [Finset.card_range, hunion, Finset.card_union_of_disjoint hdisj] at h
    have hnc : (Finset.range M3).filter (fun x => ¬ ((P1 x ∧ Q1 x) ∨ (P2 x ∧ Q2 x))) =
        (Finset.range M3).filter NotCaught3 := rfl
    rw [hnc] at h; omega
  have hC1_div : (((Finset.range M3).filter (fun x => P1 x ∧ Q1 x)).card : ℝ) / (M3 : ℝ) =
      ((6 : ℝ) / 27) * (1 - ∏ r ∈ certR3, (1 - (1 : ℝ) / (r : ℝ))) := by
    have hmul := range_mul_filter_card h27_pos hprod_pos hcop_3R hP1_per hQ1_per
    rw [show M3 = 27 * ∏ r ∈ certR3, r from rfl, hmul, hP1_card, Nat.cast_mul, Nat.cast_mul,
      mul_div_mul_comm, range_prod_exists_dvd_density certR3 certR3 Finset.Subset.rfl certR3_prime]
    norm_num
  have hC2_div : (((Finset.range M3).filter (fun x => P2 x ∧ Q2 x)).card : ℝ) / (M3 : ℝ) =
      ((2 : ℝ) / 27) * (1 - ∏ r ∈ certR3Sq, (1 - (1 : ℝ) / (r : ℝ))) := by
    have hmul := range_mul_filter_card h27_pos hprod_pos hcop_3R hP2_per hQ2_per
    rw [show M3 = 27 * ∏ r ∈ certR3, r from rfl, hmul, hP2_card, Nat.cast_mul, Nat.cast_mul,
      mul_div_mul_comm, range_prod_exists_dvd_density certR3 certR3Sq hR3Sq_sub certR3_prime]
    norm_num
  have hcomplR : (((Finset.range M3).filter NotCaught3).card : ℝ) +
      (((Finset.range M3).filter (fun x => P1 x ∧ Q1 x)).card : ℝ) +
      (((Finset.range M3).filter (fun x => P2 x ∧ Q2 x)).card : ℝ) = (M3 : ℝ) := by
    exact_mod_cast hcompl
  have hM3_posR : (0 : ℝ) < (M3 : ℝ) := Nat.cast_pos.mpr hM3_pos
  rw [← hC1_div, ← hC2_div]
  field_simp [hM3_posR.ne']
  linarith only [hcomplR]

private theorem range_two_block_caught_density {M1 M2 : ℕ} (hM1 : 0 < M1) (hM2 : 0 < M2)
    (hcop : M1.Coprime M2) {NC1 NC2 : ℕ → Prop} [DecidablePred NC1] [DecidablePred NC2]
    (h1 : ModPeriodic M1 NC1) (h2 : ModPeriodic M2 NC2) :
    (((Finset.range (M1 * M2)).filter (fun x => ¬ (NC1 x ∧ NC2 x))).card : ℝ) /
        ((M1 * M2 : ℕ) : ℝ) =
      1 - ((((Finset.range M1).filter NC1).card : ℝ) / (M1 : ℝ)) *
          ((((Finset.range M2).filter NC2).card : ℝ) / (M2 : ℝ)) := by
  have hM_pos : 0 < M1 * M2 := Nat.mul_pos hM1 hM2
  have hM_posR : (0 : ℝ) < ((M1 * M2 : ℕ) : ℝ) := Nat.cast_pos.mpr hM_pos
  have hcompl : ((Finset.range (M1 * M2)).filter (fun x => ¬ (NC1 x ∧ NC2 x))).card +
      ((Finset.range (M1 * M2)).filter (fun x => NC1 x ∧ NC2 x)).card = M1 * M2 := by
    have h := Finset.card_filter_add_card_filter_not (s := Finset.range (M1 * M2))
      (p := fun x => NC1 x ∧ NC2 x)
    rw [Finset.card_range] at h; omega
  have hcomplR : (((Finset.range (M1 * M2)).filter (fun x => ¬ (NC1 x ∧ NC2 x))).card : ℝ) +
      (((Finset.range (M1 * M2)).filter (fun x => NC1 x ∧ NC2 x)).card : ℝ) =
      ((M1 * M2 : ℕ) : ℝ) := by exact_mod_cast hcompl
  have hprod : (((Finset.range (M1 * M2)).filter (fun x => NC1 x ∧ NC2 x)).card : ℝ) /
      ((M1 * M2 : ℕ) : ℝ) =
      ((((Finset.range M1).filter NC1).card : ℝ) / (M1 : ℝ)) *
      ((((Finset.range M2).filter NC2).card : ℝ) / (M2 : ℝ)) := by
    rw [range_mul_filter_card hM1 hM2 hcop h1 h2, Nat.cast_mul, Nat.cast_mul, mul_div_mul_comm]
  rw [← hprod]
  field_simp [hM_posR.ne']
  linarith only [hcomplR]

/-- **Compact Pure-Kernel `> 10%` Wieferich / Strong Crandall Certificate (Beating `4 / 63 ≈ 6.35%`)**:
using ONLY the 13 disjoint witness primes `R₃ = {7, 13, 19, 37, 61, 67, 73, 79, 97}` and
`R₅ = {11, 31, 41, 71}` (pure finite CRT, zero analytic number theory), eventually for all large `X`,
strictly more than `1 / 10` (`10.0304%`) of odd integers `q ∈ [3, X]` are Wieferich numbers
(and hence Strong Crandall numbers with `O((log X)²)` density-`0` basin of `1`)! -/
theorem wieferich_odd_lower_density_gt_one_tenth :
    ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      (1 : ℝ) / 10 <
        ((((oddIcc3 X).filter IsWieferichNumber).card : ℝ) / ((oddIcc3 X).card : ℝ)) := by
  let M3 := 27 * ∏ r ∈ certR3, r
  let M5 := 5 ^ 2 * ∏ r ∈ certR5, r
  let M := M3 * M5
  have hprod3_pos : 0 < ∏ r ∈ certR3, r := Finset.prod_pos fun r hr => (certR3_prime r hr).pos
  have hprod5_pos : 0 < ∏ r ∈ certR5, r := Finset.prod_pos fun r hr => (certR5_prime r hr).pos
  have hM3_pos : 0 < M3 := Nat.mul_pos (by decide) hprod3_pos
  have hM5_pos : 0 < M5 := Nat.mul_pos (by decide) hprod5_pos
  have hM_pos : 0 < M := Nat.mul_pos hM3_pos hM5_pos
  have hM_odd : Odd M :=
    Odd.mul (Odd.mul ⟨13, rfl⟩ (odd_finset_prod certR3 id certR3_odd))
            (Odd.mul ⟨12, rfl⟩ (odd_finset_prod certR5 id certR5_odd))
  have hcop35 : M3.Coprime M5 := by
    refine Nat.Coprime.mul_left ?_ ?_
    · refine Nat.Coprime.mul_right (by decide) ?_
      rw [show (27 : ℕ) = 3 ^ 3 by decide]
      refine Nat.Coprime.pow_left 3 <| Nat.Coprime.prod_right fun r hr =>
        (Nat.coprime_primes (by decide) (certR5_prime r hr)).mpr ?_
      intro h3r; subst h3r; exact (by decide : 3 ∉ certR5) hr
    · refine Nat.Coprime.mul_right ?_ ?_
      · refine Nat.Coprime.pow_right 2 <| Nat.Coprime.prod_left fun r hr =>
          (Nat.coprime_primes (certR3_prime r hr) (by decide)).mpr ?_
        intro hr5; subst hr5; exact (by decide : 5 ∉ certR3) hr
      · refine Nat.Coprime.prod_left fun r₁ hr₁ => Nat.Coprime.prod_right fun r₂ hr₂ =>
          (Nat.coprime_primes (certR3_prime r₁ hr₁) (certR5_prime r₂ hr₂)).mpr ?_
        intro h; subst h
        exact (Finset.disjoint_left.mp (by decide : Disjoint certR3 certR5)) hr₁ hr₂
  let NotCaught3 : ℕ → Prop :=
    fun x => ¬ (((3 ∣ x ∧ ¬ 9 ∣ x) ∧ ∃ r ∈ certR3, r ∣ x) ∨
                ((9 ∣ x ∧ ¬ 27 ∣ x) ∧ ∃ r ∈ certR3Sq, r ∣ x))
  let NotCaught5 : ℕ → Prop :=
    fun x => ¬ ((5 ∣ x ∧ ¬ 5 ^ 2 ∣ x) ∧ ∃ r ∈ certR5, r ∣ x)
  let Caught : ℕ → Prop := fun x => ¬ (NotCaught3 x ∧ NotCaught5 x)
  have hR3Sq_sub : certR3Sq ⊆ certR3 := by decide
  have hNC3_per : ModPeriodic M3 NotCaught3 := by
    refine modPeriodic_not (modPeriodic_or ?_ ?_)
    · refine modPeriodic_and
        (modPeriodic_and (modPeriodic_dvd (dvd_trans (by decide : 3 ∣ 27) (dvd_mul_right 27 _)))
          (modPeriodic_not (modPeriodic_dvd (dvd_trans (by decide : 9 ∣ 27) (dvd_mul_right 27 _)))))
        (modPeriodic_exists_dvd fun r hr => dvd_trans (Finset.dvd_prod_of_mem _ hr) (dvd_mul_left _ 27))
    · refine modPeriodic_and
        (modPeriodic_and (modPeriodic_dvd (dvd_trans (by decide : 9 ∣ 27) (dvd_mul_right 27 _)))
          (modPeriodic_not (modPeriodic_dvd (dvd_mul_right 27 _))))
        (modPeriodic_exists_dvd fun r hr =>
          dvd_trans (Finset.dvd_prod_of_mem _ (hR3Sq_sub hr)) (dvd_mul_left _ 27))
  have hNC5_per : ModPeriodic M5 NotCaught5 := by
    refine modPeriodic_not (modPeriodic_and
      (modPeriodic_and (modPeriodic_dvd (dvd_trans (by decide : 5 ∣ 5 ^ 2) (dvd_mul_right _ _)))
        (modPeriodic_not (modPeriodic_dvd (dvd_mul_right _ _))))
      (modPeriodic_exists_dvd fun r hr => dvd_trans (Finset.dvd_prod_of_mem _ hr) (dvd_mul_left _ _)))
  have hCaught_per : ModPeriodic M Caught :=
    modPeriodic_not (modPeriodic_and
      (modPeriodic_of_dvd (dvd_mul_right M3 M5) hNC3_per)
      (modPeriodic_of_dvd (dvd_mul_left M5 M3) hNC5_per))
  have hsound : ∀ q : ℕ, Odd q → Caught q → IsWieferichNumber q := by
    intro q hq_odd hc
    dsimp only [Caught, NotCaught3, NotCaught5] at hc
    by_cases h3 : ((3 ∣ q ∧ ¬ 9 ∣ q) ∧ ∃ r ∈ certR3, r ∣ q) ∨
        ((9 ∣ q ∧ ¬ 27 ∣ q) ∧ ∃ r ∈ certR3Sq, r ∣ q)
    · rcases h3 with ⟨⟨h3d, h9n⟩, ⟨r, hr, hrd⟩⟩ | ⟨⟨h9d, h27n⟩, ⟨r, hr, hrd⟩⟩
      · have h3q : 3 ^ 1 ∣ q := by simpa using h3d
        have h9q : ¬ 3 ^ 2 ∣ q := by simpa using h9n
        simp only [certR3, Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact isWieferichNumber_of_exact_prime_pow_and_witness (by decide) ⟨1, rfl⟩ le_rfl
            hq_odd h3q h9q hrd (by decide) (by simpa using three_dvd_orderOf_two_mod_7)
        · exact isWieferichNumber_of_exact_prime_pow_and_witness (by decide) ⟨1, rfl⟩ le_rfl
            hq_odd h3q h9q hrd (by decide) (by simpa using three_dvd_orderOf_two_mod_13)
        · exact isWieferichNumber_of_exact_prime_pow_and_witness (by decide) ⟨1, rfl⟩ le_rfl
            hq_odd h3q h9q hrd (by decide)
            (by simpa using dvd_trans (by decide : 3 ∣ 9) nine_dvd_orderOf_two_mod_19)
        · exact isWieferichNumber_of_exact_prime_pow_and_witness (by decide) ⟨1, rfl⟩ le_rfl
            hq_odd h3q h9q hrd (by decide)
            (by simpa using dvd_trans (by decide : 3 ∣ 9) nine_dvd_orderOf_two_mod_37)
        · exact isWieferichNumber_of_exact_prime_pow_and_witness (by decide) ⟨1, rfl⟩ le_rfl
            hq_odd h3q h9q hrd (by decide) (by simpa using three_dvd_orderOf_two_mod_61)
        · exact isWieferichNumber_of_exact_prime_pow_and_witness (by decide) ⟨1, rfl⟩ le_rfl
            hq_odd h3q h9q hrd (by decide) (by simpa using three_dvd_orderOf_two_mod_67)
        · exact isWieferichNumber_of_exact_prime_pow_and_witness (by decide) ⟨1, rfl⟩ le_rfl
            hq_odd h3q h9q hrd (by decide)
            (by simpa using dvd_trans (by decide : 3 ∣ 9) nine_dvd_orderOf_two_mod_73)
        · exact isWieferichNumber_of_exact_prime_pow_and_witness (by decide) ⟨1, rfl⟩ le_rfl
            hq_odd h3q h9q hrd (by decide) (by simpa using three_dvd_orderOf_two_mod_79)
        · exact isWieferichNumber_of_exact_prime_pow_and_witness (by decide) ⟨1, rfl⟩ le_rfl
            hq_odd h3q h9q hrd (by decide) (by simpa using three_dvd_orderOf_two_mod_97)
      · have h9q : 3 ^ 2 ∣ q := by simpa using h9d
        have h27q : ¬ 3 ^ 3 ∣ q := by simpa using h27n
        simp only [certR3Sq, Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl | rfl
        · exact isWieferichNumber_of_exact_prime_pow_and_witness (by decide) ⟨1, rfl⟩ (by decide)
            hq_odd h9q h27q hrd (by decide) (by simpa using nine_dvd_orderOf_two_mod_19)
        · exact isWieferichNumber_of_exact_prime_pow_and_witness (by decide) ⟨1, rfl⟩ (by decide)
            hq_odd h9q h27q hrd (by decide) (by simpa using nine_dvd_orderOf_two_mod_37)
        · exact isWieferichNumber_of_exact_prime_pow_and_witness (by decide) ⟨1, rfl⟩ (by decide)
            hq_odd h9q h27q hrd (by decide) (by simpa using nine_dvd_orderOf_two_mod_73)
    · have h5 : (5 ∣ q ∧ ¬ 5 ^ 2 ∣ q) ∧ ∃ r ∈ certR5, r ∣ q := by
        by_contra h5; exact hc ⟨h3, h5⟩
      rcases h5 with ⟨⟨h5d, h25n⟩, ⟨r, hr, hrd⟩⟩
      have h5q : 5 ^ 1 ∣ q := by simpa using h5d
      simp only [certR5, Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact isWieferichNumber_of_exact_prime_pow_and_witness (by decide) ⟨2, rfl⟩ le_rfl
          hq_odd h5q h25n hrd (by decide) (by simpa using five_dvd_orderOf_two_mod_11)
      · exact isWieferichNumber_of_exact_prime_pow_and_witness (by decide) ⟨2, rfl⟩ le_rfl
          hq_odd h5q h25n hrd (by decide) (by simpa using five_dvd_orderOf_two_mod_31)
      · exact isWieferichNumber_of_exact_prime_pow_and_witness (by decide) ⟨2, rfl⟩ le_rfl
          hq_odd h5q h25n hrd (by decide) (by simpa using five_dvd_orderOf_two_mod_41)
      · exact isWieferichNumber_of_exact_prime_pow_and_witness (by decide) ⟨2, rfl⟩ le_rfl
          hq_odd h5q h25n hrd (by decide) (by simpa using five_dvd_orderOf_two_mod_71)
  have hCaught_eq := range_two_block_caught_density hM3_pos hM5_pos hcop35 hNC3_per hNC5_per
  have hd3 := range_cert3_not_caught_density
  have hd5 := range_prime_sq_not_caught_density (p := 5) (by decide) certR5 certR5_prime (by decide)
  have hCaught_gt : (1 : ℝ) / 10 < (((Finset.range M).filter Caught).card : ℝ) / (M : ℝ) := by
    have h1 : (((Finset.range M).filter Caught).card : ℝ) / (M : ℝ) =
        1 - ((((Finset.range M3).filter NotCaught3).card : ℝ) / (M3 : ℝ)) *
            ((((Finset.range M5).filter NotCaught5).card : ℝ) / (M5 : ℝ)) := by
      simpa only [M, Caught] using hCaught_eq
    rw [h1, hd3, hd5]
    have hp3 : ∏ r ∈ certR3, (1 - (1 : ℝ) / (r : ℝ)) =
        (1 - 1 / 7) * (1 - 1 / 13) * (1 - 1 / 19) * (1 - 1 / 37) * (1 - 1 / 61) *
        (1 - 1 / 67) * (1 - 1 / 73) * (1 - 1 / 79) * (1 - 1 / 97) := by
      simp [certR3]; ring
    have hp3sq : ∏ r ∈ certR3Sq, (1 - (1 : ℝ) / (r : ℝ)) =
        (1 - 1 / 19) * (1 - 1 / 37) * (1 - 1 / 73) := by
      simp [certR3Sq]; ring
    have hp5 : ∏ r ∈ certR5, (1 - (1 : ℝ) / (r : ℝ)) =
        (1 - 1 / 11) * (1 - 1 / 31) * (1 - 1 / 41) * (1 - 1 / 71) := by
      simp [certR5]; ring
    rw [hp3, hp3sq, hp5]
    norm_num
  have htend := oddIcc3_periodic_density_tendsto hM_odd hM_pos hCaught_per
  have hev := htend.eventually (lt_mem_nhds hCaught_gt)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨X₀, hX₀⟩ := hev
  refine ⟨X₀, fun X hX => lt_of_lt_of_le (hX₀ X hX) ?_⟩
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hsub : (oddIcc3 X).filter Caught ⊆ (oddIcc3 X).filter IsWieferichNumber := by
    intro q hq
    simp only [Finset.mem_filter, mem_oddIcc3] at hq ⊢
    exact ⟨hq.1, hsound q hq.1.2.2 hq.2⟩
  exact_mod_cast Finset.card_le_card hsub

end CompactWieferichSieve

/-!
## §2. Pure Degree-`p` Number Field `K_p = ℚ(2^{1/p})` & Kummer–Dedekind Splitting
-/

section KummerDedekindPureField

open Polynomial NumberField Ideal

/-- Integral defining polynomial `X^p - 2 ∈ ℤ[X]` for the pure degree-`p` field `ℚ(2^{1/p})`. -/
noncomputable def purePolyInt (p : ℕ) : ℤ[X] :=
  X ^ p - C 2

/-- Rational defining polynomial `X^p - 2 ∈ ℚ[X]` for `ℚ(2^{1/p})`. -/
noncomputable def purePolyRat (p : ℕ) : ℚ[X] :=
  X ^ p - C 2

theorem purePolyInt_monic {p : ℕ} (hp : p ≠ 0) : (purePolyInt p).Monic :=
  Polynomial.monic_X_pow_sub_C (2 : ℤ) hp

theorem purePolyRat_monic {p : ℕ} (hp : p ≠ 0) : (purePolyRat p).Monic :=
  Polynomial.monic_X_pow_sub_C (2 : ℚ) hp

theorem purePolyRat_ne_zero {p : ℕ} (hp : p ≠ 0) : purePolyRat p ≠ 0 :=
  (purePolyRat_monic hp).ne_zero

theorem purePolyInt_map_rat (p : ℕ) :
    (purePolyInt p).map (Int.castRingHom ℚ) = purePolyRat p := by
  rw [purePolyInt, purePolyRat, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_C, map_ofNat]

/-- Eisenstein irreducibility of `X^p - 2` over `ℤ` at the prime ideal `(2)` for every prime `p`. -/
theorem purePolyInt_irreducible {p : ℕ} (hp : Nat.Prime p) : Irreducible (purePolyInt p) := by
  have hP : (Ideal.span {(2 : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by norm_num : (2 : ℤ) ≠ 0)).mpr
      (Nat.prime_iff_prime_int.mp Nat.prime_two)
  have hmon : (purePolyInt p).Monic := purePolyInt_monic hp.ne_zero
  have hdeg : (purePolyInt p).degree = (p : WithBot ℕ) :=
    Polynomial.degree_X_pow_sub_C hp.pos (2 : ℤ)
  refine Polynomial.irreducible_of_eisenstein_criterion hP ?_ ?_ ?_ ?_ hmon.isPrimitive
  · rw [hmon.leadingCoeff, Ideal.mem_span_singleton]
    norm_num
  · intro n hn
    rw [hdeg] at hn
    have hnp : n < p := WithBot.coe_lt_coe.mp hn
    rw [purePolyInt, coeff_sub, coeff_X_pow, coeff_C, ite_eq_right hnp.ne]
    by_cases hn0 : n = 0
    · simp only [hn0, ↓reduceIte, zero_sub, Ideal.mem_span_singleton]
      exact ⟨-1, by norm_num⟩
    · simp only [hn0, ↓reduceIte, sub_zero]
      exact Ideal.zero_mem _
  · rw [hdeg]; exact WithBot.coe_pos.mpr hp.pos
  · rw [purePolyInt, coeff_sub, coeff_X_pow, coeff_C, ite_eq_right hp.ne_zero.symm, ite_eq_left rfl,
      zero_sub, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    norm_num

/-- Irreducibility of `X^p - 2` over `ℚ` for every prime `p`. -/
theorem purePolyRat_irreducible {p : ℕ} (hp : Nat.Prime p) : Irreducible (purePolyRat p) := by
  rw [← purePolyInt_map_rat p]
  exact (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast
    (purePolyInt_monic hp.ne_zero).isPrimitive).mp (purePolyInt_irreducible hp)

/-- The pure degree-`p` number field `K_p = ℚ[X] / (X^p - 2) ≅ ℚ(2^{1/p})`. -/
abbrev PureField (p : ℕ) := AdjoinRoot (purePolyRat p)

instance instFactIrreduciblePurePolyRat (p : ℕ) [hp : Fact (Nat.Prime p)] :
    Fact (Irreducible (purePolyRat p)) :=
  ⟨purePolyRat_irreducible hp.out⟩

instance instNumberFieldPureField (p : ℕ) [hp : Fact (Nat.Prime p)] :
    NumberField (PureField p) := by
  have hchar : CharZero (PureField p) :=
    charZero_of_injective_algebraMap (algebraMap ℚ (PureField p)).injective
  have pb := AdjoinRoot.powerBasis (purePolyRat_ne_zero hp.out.ne_zero)
  have hfin : Module.Finite ℚ (PureField p) := Module.Finite.of_basis pb.basis
  exact NumberField.mk

/-- The canonical generator `θ = 2^{1/p} ∈ PureField p`. -/
noncomputable def pureRoot (p : ℕ) : PureField p :=
  AdjoinRoot.root (purePolyRat p)

theorem pureRoot_pow (p : ℕ) : (pureRoot p) ^ p = (2 : PureField p) := by
  have hroot : Polynomial.eval₂ (AdjoinRoot.of (purePolyRat p)) (pureRoot p) (purePolyRat p) = 0 :=
    AdjoinRoot.eval₂_root (purePolyRat p)
  change Polynomial.eval₂ (AdjoinRoot.of (purePolyRat p)) (pureRoot p) (X ^ p - C 2) = 0 at hroot
  rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, map_ofNat] at hroot
  exact sub_eq_zero.mp hroot

theorem pureRoot_isIntegral (p : ℕ) [hp : Fact (Nat.Prime p)] : IsIntegral ℤ (pureRoot p) := by
  refine ⟨purePolyInt p, purePolyInt_monic hp.out.ne_zero, ?_⟩
  rw [purePolyInt, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C,
    map_ofNat, pureRoot_pow, sub_self]

/-- The algebraic integer `θ = 2^{1/p} ∈ 𝓞 (PureField p)`. -/
noncomputable def pureRootInt (p : ℕ) [Fact (Nat.Prime p)] : 𝓞 (PureField p) :=
  ⟨pureRoot p, pureRoot_isIntegral p⟩

theorem minpoly_pureRoot_rat (p : ℕ) [hp : Fact (Nat.Prime p)] :
    minpoly ℚ (pureRoot p) = purePolyRat p := by
  symm
  refine minpoly.eq_of_irreducible_of_monic (purePolyRat_irreducible hp.out) ?_
    (purePolyRat_monic hp.out.ne_zero)
  change Polynomial.eval₂ (AdjoinRoot.of (purePolyRat p)) (pureRoot p) (purePolyRat p) = 0
  exact AdjoinRoot.eval₂_root (purePolyRat p)

theorem minpoly_pureRootInt (p : ℕ) [hp : Fact (Nat.Prime p)] :
    minpoly ℤ (pureRootInt p) = purePolyInt p := by
  have hmap : (minpoly ℤ (pureRootInt p)).map (algebraMap ℤ ℚ) =
      (purePolyInt p).map (algebraMap ℤ ℚ) := by
    have h1 : (minpoly ℤ (pureRootInt p)).map (algebraMap ℤ ℚ) = minpoly ℚ (pureRoot p) := by
      have h2 := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ (pureRoot_isIntegral p)
      have h3 : minpoly ℤ (pureRootInt p) = minpoly ℤ (pureRoot p) :=
        (minpoly.algebraMap_eq RingOfIntegers.coe_injective (pureRootInt p)).symm
      rw [h3, ← h2]
    rw [h1, minpoly_pureRoot_rat, ← purePolyInt_map_rat p]
    rfl
  exact Polynomial.map_injective (algebraMap ℤ ℚ) (FaithfulSMul.algebraMap_injective ℤ ℚ) hmap

/-- Exact trace of monomials `θ^k` (`0 ≤ k < 2 p`) in `K_p / ℚ`:
`Tr(1) = p`, `Tr(θ^k) = 0` for `1 ≤ k < p`, `Tr(θ^p) = 2 p`, and `Tr(θ^k) = 0` for `p < k < 2 p`. -/
theorem trace_pureRoot_pow (p : ℕ) [hp : Fact (Nat.Prime p)] :
    Algebra.trace ℚ (PureField p) (1 : PureField p) = (p : ℚ) ∧
    (∀ k : ℕ, 0 < k → k < p → Algebra.trace ℚ (PureField p) ((pureRoot p) ^ k) = 0) ∧
    Algebra.trace ℚ (PureField p) ((pureRoot p) ^ p) = 2 * (p : ℚ) ∧
    (∀ k : ℕ, p < k → k < 2 * p → Algebra.trace ℚ (PureField p) ((pureRoot p) ^ k) = 0) := by
  let pb := AdjoinRoot.powerBasis (purePolyRat_ne_zero hp.out.ne_zero)
  have hdim : pb.dim = p := by
    dsimp only [pb]
    rw [AdjoinRoot.powerBasis_dim, purePolyRat, Polynomial.natDegree_X_pow_sub_C]
  have hgen : pb.gen = pureRoot p := AdjoinRoot.powerBasis_gen _
  have htr1 : Algebra.trace ℚ (PureField p) (1 : PureField p) = (p : ℚ) := by
    refine (Algebra.trace_eq_matrix_trace (R := ℚ) (S := PureField p) pb.basis 1).trans ?_
    rw [Matrix.trace, map_one]
    simp [hdim]
  have htr_mid : ∀ k : ℕ, 0 < k → k < p →
      Algebra.trace ℚ (PureField p) ((pureRoot p) ^ k) = 0 := by
    intro k hk0 hkp
    refine (Algebra.trace_eq_matrix_trace (R := ℚ) (S := PureField p) pb.basis ((pureRoot p) ^ k)).trans ?_
    rw [Matrix.trace]
    refine Finset.sum_eq_zero fun i _ => ?_
    simp only [Matrix.diag_apply, Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply,
      PowerBasis.basis_eq_pow, hgen]
    change (pb.basis.repr ((pureRoot p) ^ k * (pureRoot p) ^ i.1)) i = 0
    by_cases hlt : i.1 + k < pb.dim
    · let j : Fin pb.dim := ⟨i.1 + k, hlt⟩
      have hmul : (pureRoot p) ^ k * (pureRoot p) ^ i.1 = pb.basis j := by
        rw [PowerBasis.basis_eq_pow, hgen, ← pow_add, add_comm]
      have hne : j ≠ i := fun h => by
        have := congrArg Fin.val h; dsimp only [j] at this; omega
      rw [hmul, pb.basis.repr_self, Finsupp.single_eq_of_ne hne.symm]
    · let j : Fin pb.dim := ⟨i.1 + k - pb.dim, by omega⟩
      have hmul : (pureRoot p) ^ k * (pureRoot p) ^ i.1 = (2 : ℚ) • pb.basis j := by
        rw [PowerBasis.basis_eq_pow, hgen, ← pow_add,
          show k + i.1 = p + (i.1 + k - pb.dim) by omega, pow_add, pureRoot_pow,
          Algebra.smul_def, map_ofNat]
      have hne : j ≠ i := fun h => by
        have := congrArg Fin.val h; dsimp only [j] at this; omega
      rw [hmul, map_smul, pb.basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_of_ne hne.symm,
        smul_zero]
  have htr_p : Algebra.trace ℚ (PureField p) ((pureRoot p) ^ p) = 2 * (p : ℚ) := by
    rw [pureRoot_pow, show (2 : PureField p) = (2 : ℚ) • (1 : PureField p) by
      rw [Algebra.smul_def, mul_one, map_ofNat], map_smul, htr1, smul_eq_mul]
  have htr_hi : ∀ k : ℕ, p < k → k < 2 * p →
      Algebra.trace ℚ (PureField p) ((pureRoot p) ^ k) = 0 := by
    intro k hpk hk2p
    rw [show k = p + (k - p) by omega, pow_add, pureRoot_pow,
      show (2 : PureField p) * (pureRoot p) ^ (k - p) = (2 : ℚ) • ((pureRoot p) ^ (k - p)) by
        rw [Algebra.smul_def, map_ofNat], map_smul, htr_mid (k - p) (by omega) (by omega),
      smul_zero]
  exact ⟨htr1, htr_mid, htr_p, htr_hi⟩

/-- Exact conductor containment: `(2 * p : 𝓞 (PureField p)) ∈ conductor ℤ (pureRootInt p)`,
hence `NumberField.RingOfIntegers.exponent (pureRootInt p) ∣ 2 * p`! -/
theorem exponent_pureRootInt_dvd (p : ℕ) [hp : Fact (Nat.Prime p)] :
    NumberField.RingOfIntegers.exponent (pureRootInt p) ∣ 2 * p := by
  let pb := AdjoinRoot.powerBasis (purePolyRat_ne_zero hp.out.ne_zero)
  have hdim : pb.dim = p := by
    dsimp only [pb]
    rw [AdjoinRoot.powerBasis_dim, purePolyRat, Polynomial.natDegree_X_pow_sub_C]
  have hgen : pb.gen = pureRoot p := AdjoinRoot.powerBasis_gen _
  obtain ⟨htr1, htr_mid, htr_p, htr_hi⟩ := trace_pureRoot_pow p
  have hmem_cond : ((2 * p : ℕ) : 𝓞 (PureField p)) ∈ conductor ℤ (pureRootInt p) := by
    rw [mem_conductor_iff]
    intro y
    let c : Fin pb.dim → ℚ := pb.basis.repr (y : PureField p)
    have hy_repr : (y : PureField p) = ∑ j : Fin pb.dim, c j • (pureRoot p) ^ j.1 := by
      have h := (pb.basis.sum_repr (y : PureField p)).symm
      simpa only [PowerBasis.basis_eq_pow, hgen] using h
    have hcoeff_int : ∀ j : Fin pb.dim, ∃ n : ℤ, (n : ℚ) = (2 * p : ℚ) * c j := by
      intro j
      by_cases hj0 : j.1 = 0
      · have htr_y : Algebra.trace ℚ (PureField p) (y : PureField p) = (p : ℚ) * c j := by
          rw [hy_repr, map_sum]
          have hterm : ∀ i : Fin pb.dim,
              Algebra.trace ℚ (PureField p) (c i • (pureRoot p) ^ i.1) =
                if i = j then (p : ℚ) * c j else 0 := by
            intro i
            rw [map_smul, smul_eq_mul]
            by_cases hij : i = j
            · subst hij
              rw [hj0, pow_zero, htr1, ite_eq_left rfl, mul_comm]
            · have hi_pos : 0 < i.1 := by
                by_contra h0; exact hij (Fin.ext (by omega))
              rw [htr_mid i.1 hi_pos (by omega), mul_zero, ite_eq_right hij]
          simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        have hint : IsIntegral ℤ (Algebra.trace ℚ (PureField p) (y : PureField p)) :=
          Algebra.isIntegral_trace y.2
        obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
        refine ⟨2 * m, ?_⟩
        have hm' : (m : ℚ) = (p : ℚ) * c j := by simpa [htr_y] using hm
        push_cast; linarith only [hm']
      · have hj_pos : 0 < j.1 := Nat.pos_of_ne_zero hj0
        have hjp : j.1 < p := by omega
        have htr_mul : Algebra.trace ℚ (PureField p) ((pureRoot p) ^ (p - j.1) * (y : PureField p)) =
            (2 * p : ℚ) * c j := by
          rw [hy_repr, Finset.mul_sum, map_sum]
          have hterm : ∀ i : Fin pb.dim,
              Algebra.trace ℚ (PureField p) ((pureRoot p) ^ (p - j.1) * (c i • (pureRoot p) ^ i.1)) =
                if i = j then (2 * p : ℚ) * c j else 0 := by
            intro i
            rw [mul_smul_comm, map_smul, smul_eq_mul, ← pow_add]
            by_cases hij : i = j
            · subst hij
              rw [show p - i.1 + i.1 = p by omega, htr_p, ite_eq_left rfl, mul_comm]
            · rw [ite_eq_right hij]
              have hne : p - j.1 + i.1 ≠ p := by
                intro heq; exact hij (Fin.ext (by omega))
              by_cases hlt : p - j.1 + i.1 < p
              · rw [htr_mid _ (by omega) hlt, mul_zero]
              · rw [htr_hi _ (by omega) (by omega), mul_zero]
          simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        have hint : IsIntegral ℤ (Algebra.trace ℚ (PureField p)
            ((pureRoot p) ^ (p - j.1) * (y : PureField p))) :=
          Algebra.isIntegral_trace ((pureRoot_isIntegral p).pow (p - j.1) |>.mul y.2)
        obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
        exact ⟨m, by simpa [htr_mul] using hm⟩
    choose n hn using hcoeff_int
    have heq : ((2 * p : ℕ) : 𝓞 (PureField p)) * y =
        ∑ j : Fin pb.dim, (n j : ℤ) • (pureRootInt p) ^ j.1 := by
      apply RingOfIntegers.coe_injective
      simp only [map_mul, map_natCast, map_sum, map_zsmul, map_pow]
      change ((2 * p : ℕ) : PureField p) * (y : PureField p) =
        ∑ j : Fin pb.dim, (n j : ℤ) • (pureRoot p) ^ j.1
      rw [hy_repr, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show ((2 * p : ℕ) : PureField p) = (2 * p : ℚ) • (1 : PureField p) by
            rw [Algebra.smul_def, mul_one]; push_cast; rfl,
          smul_mul_assoc, one_mul, smul_smul, ← hn j, Algebra.smul_def, map_intCast, zsmul_eq_mul]
    rw [heq]
    refine Subalgebra.sum_mem _ fun j _ => ?_
    rw [zsmul_eq_mul]
    exact Subalgebra.mul_mem _ (Subalgebra.intCast_mem _ _)
      (Subalgebra.pow_mem _ (Algebra.subset_adjoin rfl) _)
  have hmem_under : ((2 * p : ℕ) : ℤ) ∈ Ideal.under ℤ (conductor ℤ (pureRootInt p)) := by
    rw [Ideal.under_def, Ideal.mem_comap]
    simpa using hmem_cond
  rw [← Int.ideal_span_absNorm_eq_self (Ideal.under ℤ (conductor ℤ (pureRootInt p))),
    Ideal.mem_span_singleton, Int.natCast_dvd_natCast] at hmem_under
  exact hmem_under

theorem not_dvd_exponent_pureRootInt {p r : ℕ} [hp : Fact (Nat.Prime p)]
    (hr : Nat.Prime r) (hr2 : r ≠ 2) (hrp : r ≠ p) :
    ¬ r ∣ NumberField.RingOfIntegers.exponent (pureRootInt p) := by
  intro hdvd
  have h2p : r ∣ 2 * p := dvd_trans hdvd (exponent_pureRootInt_dvd p)
  rcases hr.dvd_mul.mp h2p with h2 | hpr
  · exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h2)
  · exact hrp ((Nat.prime_dvd_prime_iff_eq hr hp.out).mp hpr)

/-- **Kummer–Dedekind Complete Splitting in `ℚ(2^{1/p})`**:
for every prime `p` and prime `r ∉ {2, p}` with `r ≡ 1 [MOD p]` and `¬ p ∣ orderOf (2 : ZMod r)`,
the polynomial `X^p - 2` splits into `p` distinct linear factors over `ZMod r`, producing `p`
distinct nonzero prime ideals of `𝓞 (PureField p)` above `span {(r : ℤ)}`, each of `absNorm = r`! -/
theorem pureField_splits_of_not_dvd_order {p r : ℕ} [hp : Fact (Nat.Prime p)] [hr : Fact (Nat.Prime r)]
    (hr2 : r ≠ 2) (hrp : r ≠ p) (hmod : r ≡ 1 [MOD p]) (hndvd : ¬ p ∣ orderOf (2 : ZMod r)) :
    ∃ f : Fin p → Ideal (𝓞 (PureField p)),
      Function.Injective f ∧
      ∀ j : Fin p, (f j).IsPrime ∧ f j ≠ ⊥ ∧ Ideal.absNorm (f j) = r := by
  -- Step 1: `2` is a `p`-th power in `ZMod r`, because `gcd(p, orderOf (2 : ZMod r)) = 1`.
  have h2_ne0 : (2 : ZMod r) ≠ 0 := by
    intro h0
    have h2dvd : r ∣ 2 := (ZMod.natCast_eq_zero_iff 2 r).mp (by simpa using h0)
    exact hr2 ((Nat.prime_dvd_prime_iff_eq hr.out Nat.prime_two).mp h2dvd)
  let u2 : (ZMod r)ˣ := Units.mk0 (2 : ZMod r) h2_ne0
  have hu2_val : (u2 : ZMod r) = 2 := rfl
  have hord_u2 : orderOf u2 = orderOf (2 : ZMod r) := by
    rw [← hu2_val, orderOf_units]
  have hcop_pd : Nat.Coprime p (orderOf u2) :=
    hp.out.coprime_iff_not_dvd.mpr (hord_u2 ▸ hndvd)
  have hord_pos : 0 < orderOf u2 := by
    rw [hord_u2]
    exact orderOf_two_pos_of_odd (hr.out.odd_of_ne_two hr2) hr.out.one_lt
  let k : ℕ := (Nat.gcdA p (orderOf u2) % (orderOf u2 : ℤ)).toNat
  have hpk : p * k ≡ 1 [MOD orderOf u2] := by
    have hbez : (1 : ℤ) = (p : ℤ) * Nat.gcdA p (orderOf u2) +
        (orderOf u2 : ℤ) * Nat.gcdB p (orderOf u2) := by
      have h := Nat.gcd_eq_gcd_ab p (orderOf u2)
      rw [hcop_pd.gcd_eq_one] at h; exact_mod_cast h
    have hmod_nn : 0 ≤ Nat.gcdA p (orderOf u2) % (orderOf u2 : ℤ) :=
      Int.emod_nonneg _ (Int.natCast_ne_zero.mpr hord_pos.ne')
    have hk_eq : (k : ℤ) = Nat.gcdA p (orderOf u2) % (orderOf u2 : ℤ) :=
      Int.toNat_of_nonneg hmod_nn
    have hdvd_Z : ((orderOf u2 : ℕ) : ℤ) ∣ ((p * k : ℕ) : ℤ) - (1 : ℤ) := by
      have hdm := Int.mul_ediv_add_emod (Nat.gcdA p (orderOf u2)) (orderOf u2 : ℤ)
      refine ⟨-Nat.gcdB p (orderOf u2) - (p : ℤ) * (Nat.gcdA p (orderOf u2) / (orderOf u2 : ℤ)), ?_⟩
      push_cast; rw [hk_eq]
      nlinarith only [hbez, hdm]
    have hZ : ((p * k : ℕ) : ℤ) ≡ ((1 : ℕ) : ℤ) [ZMOD (orderOf u2 : ℤ)] :=
      (Int.modEq_iff_dvd).mpr (by simpa using dvd_neg.mpr hdvd_Z)
    exact Int.natCast_modEq_iff.mp hZ
  let a : (ZMod r)ˣ := u2 ^ k
  have ha_pow : a ^ p = u2 := by
    rw [← pow_mul, mul_comm k p]
    have hpow_eq : u2 ^ (p * k) = u2 ^ 1 := by
      rw [pow_eq_pow_iff_modEq]; exact hpk
    simpa using hpow_eq
  -- Step 2: Existence of a primitive `p`-th root of unity `ζ ∈ (ZMod r)ˣ` via Cauchy's theorem.
  have hp_dvd_card : p ∣ Fintype.card (ZMod r)ˣ := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime hr.out]
    have h1 : 1 ≤ r := hr.out.pos
    have hmod' : r % p = 1 % p := hmod
    rw [Nat.mod_eq_of_lt hp.out.one_lt] at hmod'
    have hdm := Nat.div_add_mod r p
    exact ⟨r / p, by omega⟩
  obtain ⟨ζ, hζ_ord⟩ := exists_prime_orderOf_dvd_card (G := (ZMod r)ˣ) p hp_dvd_card
  have hζ_pow : ζ ^ p = 1 := by rw [← hζ_ord, pow_orderOf_eq_one]
  -- Step 3: Build `p` distinct linear monic irreducible factors `X - C (a * ζ^j)` of `X^p - 2 mod r`.
  let rootVal : Fin p → ZMod r := fun j => ((a * ζ ^ j.1 : (ZMod r)ˣ) : ZMod r)
  have hrootVal_inj : Function.Injective rootVal := by
    intro j₁ j₂ h
    have hu : a * ζ ^ j₁.1 = a * ζ ^ j₂.1 := Units.ext h
    have hζeq : ζ ^ j₁.1 = ζ ^ j₂.1 := mul_left_cancel hu
    have hj₁ : j₁.1 ∈ Set.Iio (orderOf ζ) := by rw [hζ_ord]; exact j₁.isLt
    have hj₂ : j₂.1 ∈ Set.Iio (orderOf ζ) := by rw [hζ_ord]; exact j₂.isLt
    exact Fin.ext (pow_injOn_Iio_orderOf hj₁ hj₂ hζeq)
  have hmap_minpoly :
      (minpoly ℤ (pureRootInt p)).map (Int.castRingHom (ZMod r)) = X ^ p - C (2 : ZMod r) := by
    rw [minpoly_pureRootInt, purePolyInt, Polynomial.map_sub, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_C, map_ofNat]
  have hfac_mem : ∀ j : Fin p,
      X - C (rootVal j) ∈ NumberField.RingOfIntegers.monicFactorsMod (pureRootInt p) r := by
    intro j
    rw [NumberField.RingOfIntegers.mem_monicFactorsMod_iff, hmap_minpoly]
    refine ⟨Polynomial.irreducible_X_sub_C _, Polynomial.monic_X_sub_C _, ?_⟩
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C]
    have hpow_u : (a * ζ ^ j.1) ^ p = u2 := by
      rw [mul_pow, ha_pow, ← pow_mul, mul_comm j.1 p, pow_mul, hζ_pow, one_pow, mul_one]
    have hpow_z : (rootVal j) ^ p = (2 : ZMod r) := by
      dsimp only [rootVal]
      rw [← Units.val_pow_eq_pow_val, hpow_u, hu2_val]
    rw [hpow_z, sub_self]
  -- Step 4: Apply Kummer–Dedekind (`primesOverSpanEquivMonicFactorsMod`)!
  have hndvd_exp : ¬ r ∣ NumberField.RingOfIntegers.exponent (pureRootInt p) :=
    not_dvd_exponent_pureRootInt hr.out hr2 hrp
  let eKD := NumberField.Ideal.primesOverSpanEquivMonicFactorsMod (θ := pureRootInt p) (p := r) hndvd_exp
  refine ⟨fun j => (eKD.symm ⟨X - C (rootVal j), hfac_mem j⟩ : Ideal (𝓞 (PureField p))), ?_, ?_⟩
  · intro j₁ j₂ h
    have heq_sub : eKD.symm ⟨X - C (rootVal j₁), hfac_mem j₁⟩ =
        eKD.symm ⟨X - C (rootVal j₂), hfac_mem j₂⟩ := Subtype.ext h
    have hpoly : X - C (rootVal j₁) = X - C (rootVal j₂) :=
      congrArg Subtype.val (eKD.symm.injective heq_sub)
    have hC : C (rootVal j₁) = C (rootVal j₂) := by
      have hsub := congrArg (fun q => X - q) hpoly
      simpa using hsub
    exact hrootVal_inj (Polynomial.C_injective hC)
  · intro j
    set P_sub := eKD.symm ⟨X - C (rootVal j), hfac_mem j⟩
    have hP_prime : (P_sub : Ideal (𝓞 (PureField p))).IsPrime := P_sub.2.1
    have hP_lies : (P_sub : Ideal (𝓞 (PureField p))).LiesOver (Ideal.span {(r : ℤ)}) := P_sub.2.2
    have hP_ne_bot : (P_sub : Ideal (𝓞 (PureField p))) ≠ ⊥ := by
      intro hbot
      have hunder := hP_lies.over
      rw [hbot, Ideal.under_bot] at hunder
      have hr0 : ((r : ℤ)) ∈ (⊥ : Ideal ℤ) := hunder ▸ Ideal.subset_span rfl
      rw [Ideal.mem_bot] at hr0
      exact hr.out.ne_zero (Int.natCast_eq_zero.mp hr0)
    have hinert : (P_sub : Ideal (𝓞 (PureField p))).inertiaDeg ℤ = 1 := by
      dsimp only [P_sub, eKD]
      rw [NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply']
      exact Polynomial.natDegree_X_sub_C _
    have hnorm : Ideal.absNorm (P_sub : Ideal (𝓞 (PureField p))) = r := by
      have h := Ideal.pow_inertiaDeg r (P_sub : Ideal (𝓞 (PureField p)))
      rw [hinert, pow_one] at h
      exact h.symm
    exact ⟨hP_prime, hP_ne_bot, hnorm⟩

end KummerDedekindPureField

/-!
## §3. Zero-Euler-Product Dedekind Zeta Bound & Divergence of Witness Primes

For every odd prime `p`, we prove unconditionally (using only elementary finite-sum
estimates, Dedekind zeta pole bounds, and `PrimesInAP` — no infinite Euler products,
no Chebotarev density theorem, and no measure-theoretic integration or infinite-sum operators) that
`∑_{r prime, r ≡ 1 (mod p), p ∣ orderOf (2 : ZMod r)} 1 / r = ∞`!
-/

section DedekindZetaWitnessDivergence

open Filter NumberField Ideal Complex
open scoped Topology

/-- Elementary inequality `x - x^2 / 2 ≤ Real.log (1 + x)` for all `x ≥ 0`. -/
theorem log_one_add_ge_sub_sq_div_two {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 2 / 2 ≤ Real.log (1 + x) := by
  let g : ℝ → ℝ := fun t => Real.log (1 + t) - t + t ^ 2 / 2
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt g (t ^ 2 / (1 + t)) t := by
    intro t ht
    have h1t : (1 : ℝ) + t ≠ 0 := by linarith only [Set.mem_Ici.mp ht]
    have hlog : HasDerivAt (fun u : ℝ => Real.log (1 + u)) (1 / (1 + t)) t := by
      have h1 : HasDerivAt (fun u : ℝ => 1 + u) 1 t := (hasDerivAt_id t).const_add 1
      simpa using h1.log h1t
    have hsq : HasDerivAt (fun u : ℝ => u ^ 2 / 2) t t := by
      have h2 := (hasDerivAt_pow 2 t).div_const 2
      simpa [show (2 : ℝ) * t ^ (2 - 1) / 2 = t by ring] using h2
    have hcomb := (hlog.sub (hasDerivAt_id t)).add hsq
    have hval : 1 / (1 + t) - 1 + t = t ^ 2 / (1 + t) := by
      field_simp [h1t]; ring
    rw [hval] at hcomb
    exact hcomb
  have hcont : ContinuousOn g (Set.Ici 0) :=
    fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
  have hmono : MonotoneOn g (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont
      (fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => ?_)
    have ht0 : 0 ≤ t := interior_subset ht
    rw [(hderiv t ht0).deriv]
    have h1t : 0 < 1 + t := by linarith only [ht0]
    positivity
  have hg0 : g 0 = 0 := by simp [g]
  have hgx := hmono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hx hx
  rw [hg0] at hgx
  dsimp only [g] at hgx
  linarith only [hgx]

/-- Finite product expansion `∏ x ∈ F, (1 + f x) = ∑ S ∈ F.powerset, ∏ x ∈ S, f x`. -/
private theorem finset_prod_one_add {α : Type*} [DecidableEq α] (F : Finset α) (f : α → ℝ) :
    ∏ x ∈ F, (1 + f x) = ∑ S ∈ F.powerset, ∏ x ∈ S, f x := by
  induction F using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, ih, Finset.powerset_insert, Finset.sum_union]
    · rw [add_mul, one_mul, Finset.mul_sum, Finset.sum_image]
      · congr 1
        refine Finset.sum_congr rfl fun S hS => ?_
        have haS : a ∉ S := fun h => ha (Finset.mem_powerset.mp hS h)
        rw [Finset.prod_insert haS]
      · intro S₁ hS₁ S₂ hS₂ h
        have ha1 : a ∉ S₁ := fun hmem => ha (Finset.mem_powerset.mp hS₁ hmem)
        have ha2 : a ∉ S₂ := fun hmem => ha (Finset.mem_powerset.mp hS₂ hmem)
        rw [← Finset.erase_insert ha1, ← Finset.erase_insert ha2, h]
    · rw [Finset.disjoint_left]
      intro S hS1 hS2
      rcases Finset.mem_image.mp hS2 with ⟨T, _, rfl⟩
      exact ha (Finset.mem_powerset.mp hS1 (Finset.mem_insert_self a T))

/-- Real-part `HasSum` representation of the Dedekind zeta function of any number field `K`
for all real `s > 1`. -/
theorem dedekindZeta_re_hasSum (K : Type*) [Field K] [NumberField K] {s : ℝ} (hs : 1 < s) :
    HasSum (fun n : ℕ => if n = 0 then (0 : ℝ) else
      (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℝ) / (n : ℝ) ^ s)
      (NumberField.dedekindZeta K s).re := by
  let aK : ℕ → ℝ := fun n => (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℝ)
  have hsum_eq : ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, aK k =
      ((Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I ≤ n} : ℕ) - 1 : ℝ) := by
    intro n
    have hnat : (∑ k ∈ Finset.Icc 1 n, Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = k}) + 1 =
        Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I ≤ n} := by
      have h0 : Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = 0} = 1 := by simp
      have hIcc : Finset.Icc 1 n = Finset.Ioc 0 n := Finset.Icc_succ_left_eq_Ioc 0 n
      have hfib : Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I ≤ n} =
          ∑ k ∈ Finset.Icc 0 n, Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = k} := by
        rw [← Finset.card_preimage_eq_sum_card_image_eq
          (fun k _ => Ring.HasFiniteQuotients.finite_absNorm_eq k)]
        simp [Set.coe_eq_subtype]
      rw [hfib, ← Finset.sum_Ioc_add_eq_sum_Icc (Nat.zero_le n), ← hIcc, h0, add_comm]
    have hcast : (∑ k ∈ Finset.Icc 1 n, aK k) + 1 =
        (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I ≤ n} : ℝ) := by
      dsimp only [aK]; exact_mod_cast hnat
    linarith only [hcast]
  have htend_div : Tendsto (fun n : ℕ => (∑ k ∈ Finset.Icc 1 n, aK k) / (n : ℝ)) atTop
      (𝓝 (NumberField.dedekindZeta_residue K)) := by
    refine ((Ideal.tendsto_norm_le_div_atTop₀ K).comp tendsto_natCast_atTop_atTop).congr fun n => ?_
    simp only [Function.comp_apply, hsum_eq]
    rw [Ideal.card_norm_le_eq_card_norm_le_add_one n]
    simp
  have hO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, aK k) =O[atTop] fun n : ℕ => (n : ℝ) ^ (1 : ℝ) := by
    have hO1 := htend_div.isBigO_one ℝ
    rw [Asymptotics.isBigO_iff] at hO1 ⊢
    rcases hO1 with ⟨C, hC⟩
    refine ⟨C, ?_⟩
    filter_upwards [hC, eventually_ge_atTop 1] with n hn hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_one, mul_one, abs_div,
      abs_of_pos hn_pos, div_le_iff₀ hn_pos] at hn
    simpa [Real.rpow_one, Real.norm_eq_abs, abs_of_pos hn_pos] using hn
  have hLS : LSeriesSummable (fun n => (aK n : ℂ)) (s : ℂ) :=
    LSeriesSummable_of_sum_norm_bigO_and_nonneg hO (fun _ => Nat.cast_nonneg _) zero_le_one
      (by simpa using hs)
  have hHS : HasSum (LSeries.term (fun n => (aK n : ℂ)) (s : ℂ))
      (NumberField.dedekindZeta K s) := hLS.LSeriesHasSum
  have hRe := Complex.reCLM.hasSum hHS
  refine hRe.congr_fun fun n => ?_
  symm
  change (LSeries.term (fun k => (aK k : ℂ)) (s : ℂ) n).re = _
  by_cases hn : n = 0
  · simp [hn, LSeries.term]
  · simp only [hn, ↓reduceIte, LSeries.term_of_ne_zero hn]
    have hcpow : ((n : ℂ) ^ (s : ℂ)) = (((n : ℝ) ^ s : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast n, ← Complex.ofReal_cpow (Nat.cast_nonneg n)]
    rw [hcpow, ← Complex.ofReal_div, Complex.ofReal_re]

/-- Uniform upper bound `(dedekindZeta K s).re ≤ C / (s - 1)` for all `s ∈ (1, 2]`. -/
theorem dedekindZeta_re_upper_bound (K : Type*) [Field K] [NumberField K] :
    ∃ C : ℝ, 0 < C ∧ ∀ s ∈ Set.Ioc (1 : ℝ) 2,
      (NumberField.dedekindZeta K s).re ≤ C / (s - 1) := by
  have htend_re : Tendsto (fun s : ℝ => (s - 1) * (NumberField.dedekindZeta K s).re) (𝓝[>] 1)
      (𝓝 (NumberField.dedekindZeta_residue K)) := by
    have h := (Complex.continuous_re.continuousAt.tendsto).comp
      (NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT K)
    refine h.congr fun s => ?_
    simp only [Function.comp_apply, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hev := htend_re.eventually (gt_mem_nhds (lt_add_one (NumberField.dedekindZeta_residue K)))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ_pos, hδ⟩ := hev
  let δ' : ℝ := min δ 1
  have hδ'_pos : 0 < δ' := lt_min hδ_pos zero_lt_one
  have hδ'_le1 : δ' ≤ 1 := min_le_right _ _
  have hanti : ∀ s₁ s₂ : ℝ, 1 < s₁ → s₁ ≤ s₂ →
      (NumberField.dedekindZeta K s₂).re ≤ (NumberField.dedekindZeta K s₁).re := by
    intro s₁ s₂ hs₁ hs₁₂
    refine hasSum_le (fun n => ?_) (dedekindZeta_re_hasSum K (lt_of_lt_of_le hs₁ hs₁₂))
      (dedekindZeta_re_hasSum K hs₁)
    by_cases hn : n = 0
    · simp [hn]
    · simp only [hn, ↓reduceIte]
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (Real.rpow_pos_of_pos (by linarith) _)
        (Real.rpow_le_rpow_of_exponent_le hn1 hs₁₂)
  set C : ℝ := max (NumberField.dedekindZeta_residue K + 1)
    ((NumberField.dedekindZeta K ((1 + δ' / 2 : ℝ) : ℂ)).re + 1)
  have hC_pos : 0 < C :=
    lt_of_lt_of_le (by linarith only [NumberField.dedekindZeta_residue_pos K]) (le_max_left _ _)
  refine ⟨C, hC_pos, fun s hs => ?_⟩
  have hs1 : 0 < s - 1 := sub_pos.mpr hs.1
  rw [le_div_iff₀ hs1, mul_comm]
  by_cases hlt : s < 1 + δ' / 2
  · have hdist : dist s 1 < δ := by
      rw [Real.dist_eq, abs_of_pos hs1]
      have : δ' ≤ δ := min_le_left _ _
      linarith only [hlt, this, hδ'_pos]
    have hbd := hδ hdist hs.1
    exact le_trans hbd.le (le_max_left _ _)
  · push Not at hlt
    have hle_z := hanti (1 + δ' / 2) s (by linarith only [hδ'_pos]) hlt
    have hnn : 0 ≤ (NumberField.dedekindZeta K s).re :=
      (dedekindZeta_re_hasSum K hs.1).nonneg fun n => by split_ifs <;> positivity
    have hs1_le1 : s - 1 ≤ 1 := by linarith only [hs.2]
    calc (s - 1) * (NumberField.dedekindZeta K s).re
        ≤ 1 * (NumberField.dedekindZeta K s).re := mul_le_mul_of_nonneg_right hs1_le1 hnn
      _ ≤ (NumberField.dedekindZeta K ((1 + δ' / 2 : ℝ) : ℂ)).re := by linarith only [hle_z]
      _ ≤ (NumberField.dedekindZeta K ((1 + δ' / 2 : ℝ) : ℂ)).re + 1 := by linarith
      _ ≤ C := le_max_right _ _

private theorem finset_prod_rpow_eq {α : Type*} (S : Finset α) (f : α → ℝ)
    (hf : ∀ x ∈ S, 0 ≤ f x) (s : ℝ) :
    (∏ x ∈ S, f x) ^ s = ∏ x ∈ S, (f x) ^ s := by
  induction S using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, Real.one_rpow]
  | @insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.prod_insert hat,
      Real.mul_rpow (hf a (Finset.mem_insert_self a t))
        (Finset.prod_nonneg fun x hx => hf x (Finset.mem_insert_of_mem hx)),
      ih fun x hx => hf x (Finset.mem_insert_of_mem hx)]

/-- **Zero-Euler-Product Finite Squarefree Ideal Product Bound**:
for ANY finite set `F` of nonzero prime ideals of `𝓞 K` with positive `absNorm` and ANY `s > 1`,
`∏ 𝔓 ∈ F, (1 + ((Ideal.absNorm 𝔓 : ℝ) ^ s)⁻¹) ≤ (NumberField.dedekindZeta K s).re`! -/
theorem prod_one_add_le_dedekindZeta_re (K : Type*) [Field K] [NumberField K]
    (F : Finset (Ideal (𝓞 K))) (hF : ∀ P ∈ F, P.IsPrime ∧ P ≠ ⊥ ∧ 0 < Ideal.absNorm P)
    {s : ℝ} (hs : 1 < s) :
    ∏ P ∈ F, (1 + ((Ideal.absNorm P : ℝ) ^ s)⁻¹) ≤ (NumberField.dedekindZeta K s).re := by
  -- Injectivity of `S ↦ ∏ P ∈ S, P` on `F.powerset` (5-line Dedekind-domain proof!).
  have hprod_inj : Set.InjOn (fun S : Finset (Ideal (𝓞 K)) => ∏ P ∈ S, P) (F.powerset : Set _) := by
    intro S₁ hS₁ S₂ hS₂ heq
    have hsub : ∀ A B : Finset (Ideal (𝓞 K)), A ⊆ F → B ⊆ F →
        (∏ P ∈ A, P) = (∏ P ∈ B, P) → A ⊆ B := by
      intro A B hAF hBF hAB P hPA
      have hP_prime : P.IsPrime := (hF P (hAF hPA)).1
      have hB_le_P : (∏ Q ∈ B, Q) ≤ P := by
        rw [← hAB, ← Finset.mul_prod_erase A (fun Q => Q) hPA]
        exact Ideal.mul_le_left
      obtain ⟨Q, hQB, hQP⟩ := (hP_prime.prod_le).mp hB_le_P
      have hQ_max : Q.IsMaximal := (hF Q (hBF hQB)).1.isMaximal (hF Q (hBF hQB)).2.1
      have hQ_eq_P : Q = P := hQ_max.eq_of_le hP_prime.ne_top hQP
      rwa [← hQ_eq_P]
    exact Finset.Subset.antisymm
      (hsub S₁ S₂ (Finset.mem_powerset.mp hS₁) (Finset.mem_powerset.mp hS₂) heq)
      (hsub S₂ S₁ (Finset.mem_powerset.mp hS₂) (Finset.mem_powerset.mp hS₁) heq.symm)
  have hprod_norm : ∀ S ∈ F.powerset,
      ∏ P ∈ S, ((Ideal.absNorm P : ℝ) ^ s)⁻¹ =
        ((Ideal.absNorm (∏ P ∈ S, P) : ℝ) ^ s)⁻¹ := by
    intro S _
    rw [map_prod, Nat.cast_prod, finset_prod_rpow_eq _ _ (fun _ _ => Nat.cast_nonneg _) s,
      Finset.prod_inv_distrib]
  let Nset : Finset ℕ := F.powerset.image (fun S => Ideal.absNorm (∏ P ∈ S, P))
  have hfib_le : ∀ n ∈ Nset,
      ((F.powerset.filter (fun S => Ideal.absNorm (∏ P ∈ S, P) = n)).card : ℝ) *
        ((n : ℝ) ^ s)⁻¹ ≤
      (if n = 0 then (0 : ℝ) else
        (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℝ) / (n : ℝ) ^ s) := by
    intro n hn
    rcases Finset.mem_image.mp hn with ⟨S₀, hS₀, rfl⟩
    set m := Ideal.absNorm (∏ P ∈ S₀, P)
    have hm_ne0 : m ≠ 0 := by
      dsimp only [m]
      rw [map_prod]
      exact (Finset.prod_pos fun P hP => (hF P (Finset.mem_powerset.mp hS₀ hP)).2.2).ne'
    simp only [hm_ne0, ↓reduceIte, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    let fib := F.powerset.filter (fun S => Ideal.absNorm (∏ P ∈ S, P) = m)
    have : Finite {I : Ideal (𝓞 K) // Ideal.absNorm I = m} :=
      Ring.HasFiniteQuotients.finite_absNorm_eq m
    have hinj : Function.Injective (fun S : fib =>
        (⟨∏ P ∈ S.1, P, (Finset.mem_filter.mp S.2).2⟩ : {I : Ideal (𝓞 K) // Ideal.absNorm I = m})) := by
      intro S₁ S₂ h
      have h1 := (Finset.mem_filter.mp S₁.2).1
      have h2 := (Finset.mem_filter.mp S₂.2).1
      exact Subtype.ext (hprod_inj h1 h2 (congrArg Subtype.val h))
    have hcard : fib.card ≤ Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = m} := by
      have hnat := Nat.card_le_card_of_injective _ hinj
      rwa [Nat.card_eq_fintype_card, Fintype.card_coe] at hnat
    exact_mod_cast hcard
  calc ∏ P ∈ F, (1 + ((Ideal.absNorm P : ℝ) ^ s)⁻¹)
      = ∑ S ∈ F.powerset, ∏ P ∈ S, ((Ideal.absNorm P : ℝ) ^ s)⁻¹ := finset_prod_one_add F _
    _ = ∑ S ∈ F.powerset, ((Ideal.absNorm (∏ P ∈ S, P) : ℝ) ^ s)⁻¹ :=
        Finset.sum_congr rfl hprod_norm
    _ = ∑ n ∈ Nset, ∑ S ∈ F.powerset.filter (fun S => Ideal.absNorm (∏ P ∈ S, P) = n),
          ((Ideal.absNorm (∏ P ∈ S, P) : ℝ) ^ s)⁻¹ :=
        (Finset.sum_fiberwise_of_maps_to (fun S hS => Finset.mem_image_of_mem _ hS) _).symm
    _ = ∑ n ∈ Nset, ((F.powerset.filter (fun S => Ideal.absNorm (∏ P ∈ S, P) = n)).card : ℝ) *
          ((n : ℝ) ^ s)⁻¹ := by
        refine Finset.sum_congr rfl fun n _ => ?_
        calc ∑ S ∈ F.powerset.filter (fun S => Ideal.absNorm (∏ P ∈ S, P) = n),
              ((Ideal.absNorm (∏ P ∈ S, P) : ℝ) ^ s)⁻¹
            = ∑ _S ∈ F.powerset.filter (fun S => Ideal.absNorm (∏ P ∈ S, P) = n),
                ((n : ℝ) ^ s)⁻¹ :=
              Finset.sum_congr rfl fun S hS => by rw [(Finset.mem_filter.mp hS).2]
          _ = _ := by simp
    _ ≤ ∑ n ∈ Nset, (if n = 0 then (0 : ℝ) else
          (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℝ) / (n : ℝ) ^ s) :=
        Finset.sum_le_sum hfib_le
    _ ≤ (NumberField.dedekindZeta K s).re :=
        sum_le_hasSum Nset (fun n _ => by split_ifs <;> positivity) (dedekindZeta_re_hasSum K hs)

/-- **Uniform Upper Bound on Splitting Primes in `ℚ(2^{1/p})`**:
for every prime `p`, there exists `C_bad : ℝ` such that for EVERY `s ∈ (1, 2]` and EVERY finite
set `F_bad` of primes `r ∉ {2, p}` with `r ≡ 1 [MOD p]` and `¬ p ∣ orderOf (2 : ZMod r)`,
`∑ r ∈ F_bad, ((r : ℝ) ^ s)⁻¹ ≤ (1 / p) * Real.log (1 / (s - 1)) + C_bad`! -/
theorem splitting_primes_rpow_sum_upper_bound (p : ℕ) [hp : Fact (Nat.Prime p)] :
    ∃ C_bad : ℝ, ∀ s ∈ Set.Ioc (1 : ℝ) 2, ∀ F_bad : Finset ℕ,
      (∀ r ∈ F_bad, Nat.Prime r ∧ r ≠ 2 ∧ r ≠ p ∧ r ≡ 1 [MOD p] ∧ ¬ p ∣ orderOf (2 : ZMod r)) →
      ∑ r ∈ F_bad, ((r : ℝ) ^ s)⁻¹ ≤ (1 / (p : ℝ)) * Real.log (1 / (s - 1)) + C_bad := by
  obtain ⟨C₂, hC₂_pos, hZeta_bd⟩ := dedekindZeta_re_upper_bound (PureField p)
  obtain ⟨S₂, hS₂⟩ := Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2)
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.out.pos
  refine ⟨Real.log C₂ / (p : ℝ) + S₂, fun s hs F_bad hF_bad => ?_⟩
  -- For each `r ∈ F_bad`, attach its `p` distinct prime ideals above `r` via Kummer–Dedekind.
  have hsplit : ∀ r : ℕ, ∃ f : Fin p → Ideal (𝓞 (PureField p)),
      (r ∈ F_bad → Function.Injective f ∧
        ∀ j : Fin p, (f j).IsPrime ∧ f j ≠ ⊥ ∧ Ideal.absNorm (f j) = r) := by
    intro r
    by_cases hr : r ∈ F_bad
    · rcases hF_bad r hr with ⟨hrP, hr2, hrp, hmod, hndvd⟩
      have : Fact r.Prime := ⟨hrP⟩
      obtain ⟨f, hinj, hprop⟩ := pureField_splits_of_not_dvd_order (p := p) (r := r) hr2 hrp hmod hndvd
      exact ⟨f, fun _ => ⟨hinj, hprop⟩⟩
    · exact ⟨fun _ => ⊥, fun h => absurd h hr⟩
  choose f hf using hsplit
  let F_id : Finset (Ideal (𝓞 (PureField p))) :=
    F_bad.biUnion fun r => Finset.univ.image (f r)
  have hF_id_prime : ∀ P ∈ F_id, P.IsPrime ∧ P ≠ ⊥ ∧ 0 < Ideal.absNorm P := by
    intro P hP
    rcases Finset.mem_biUnion.mp hP with ⟨r, hr, hPr⟩
    rcases Finset.mem_image.mp hPr with ⟨j, _, rfl⟩
    refine ⟨((hf r hr).2 j).1, ((hf r hr).2 j).2.1, ?_⟩
    rw [((hf r hr).2 j).2.2]
    exact (hF_bad r hr).1.pos
  have hdisj : Set.PairwiseDisjoint (F_bad : Set ℕ) (fun r => Finset.univ.image (f r)) := by
    intro r₁ hr₁ r₂ hr₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro P hP1 hP2
    rcases Finset.mem_image.mp hP1 with ⟨j₁, _, rfl⟩
    rcases Finset.mem_image.mp hP2 with ⟨j₂, _, hEq⟩
    have hn1 : Ideal.absNorm (f r₁ j₁) = r₁ := ((hf r₁ hr₁).2 j₁).2.2
    have hn2 : Ideal.absNorm (f r₂ j₂) = r₂ := ((hf r₂ hr₂).2 j₂).2.2
    exact hne (by rw [← hn1, ← hn2, hEq])
  have hprod_eq : ∏ P ∈ F_id, (1 + ((Ideal.absNorm P : ℝ) ^ s)⁻¹) =
      ∏ r ∈ F_bad, (1 + ((r : ℝ) ^ s)⁻¹) ^ p := by
    dsimp only [F_id]
    rw [Finset.prod_biUnion hdisj]
    refine Finset.prod_congr rfl fun r hr => ?_
    rw [Finset.prod_image (fun j₁ _ j₂ _ h => (hf r hr).1 h)]
    calc ∏ j : Fin p, (1 + ((Ideal.absNorm (f r j) : ℝ) ^ s)⁻¹)
        = ∏ _j : Fin p, (1 + ((r : ℝ) ^ s)⁻¹) :=
          Finset.prod_congr rfl fun j _ => by rw [((hf r hr).2 j).2.2]
      _ = (1 + ((r : ℝ) ^ s)⁻¹) ^ p := by simp
  have hprod_le : ∏ r ∈ F_bad, (1 + ((r : ℝ) ^ s)⁻¹) ^ p ≤ C₂ / (s - 1) := by
    rw [← hprod_eq]
    exact le_trans (prod_one_add_le_dedekindZeta_re (PureField p) F_id hF_id_prime hs.1)
      (hZeta_bd s hs)
  have hprod_pos : 0 < ∏ r ∈ F_bad, (1 + ((r : ℝ) ^ s)⁻¹) ^ p :=
    Finset.prod_pos fun r _ => pow_pos (by positivity) p
  have hlog_le := Real.log_le_log hprod_pos hprod_le
  rw [Real.log_prod (f := fun r : ℕ => (1 + ((r : ℝ) ^ s)⁻¹) ^ p)
    (fun r _ => (pow_pos (by positivity : (0 : ℝ) < 1 + ((r : ℝ) ^ s)⁻¹) p).ne')] at hlog_le
  have hlog_lhs : ∑ r ∈ F_bad, Real.log ((1 + ((r : ℝ) ^ s)⁻¹) ^ p) =
      (p : ℝ) * ∑ r ∈ F_bad, Real.log (1 + ((r : ℝ) ^ s)⁻¹) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => Real.log_pow _ p
  have hlog_rhs : Real.log (C₂ / (s - 1)) = Real.log C₂ + Real.log (1 / (s - 1)) := by
    have hs1 : 0 < s - 1 := sub_pos.mpr hs.1
    rw [show C₂ / (s - 1) = C₂ * (1 / (s - 1)) by ring, Real.log_mul hC₂_pos.ne' (by positivity)]
  rw [hlog_lhs, hlog_rhs] at hlog_le
  have hsum_log : ∑ r ∈ F_bad, (((r : ℝ) ^ s)⁻¹ - ((r : ℝ) ^ (2 : ℝ))⁻¹) ≤
      ∑ r ∈ F_bad, Real.log (1 + ((r : ℝ) ^ s)⁻¹) := by
    refine Finset.sum_le_sum fun r hr => ?_
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (hF_bad r hr).1.pos
    have hlog_r := log_one_add_ge_sub_sq_div_two (x := ((r : ℝ) ^ s)⁻¹) (by positivity)
    have hsq_le : (((r : ℝ) ^ s)⁻¹) ^ 2 / 2 ≤ ((r : ℝ) ^ (2 : ℝ))⁻¹ := by
      have hrs : (r : ℝ) ≤ (r : ℝ) ^ s := by
        calc (r : ℝ) = (r : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (r : ℝ) ^ s := Real.rpow_le_rpow_of_exponent_le hr1 hs.1.le
      have hinv : ((r : ℝ) ^ s)⁻¹ ≤ (r : ℝ)⁻¹ :=
        inv_anti₀ (by linarith only [hr1]) hrs
      have hsq1 : (((r : ℝ) ^ s)⁻¹) ^ 2 ≤ ((r : ℝ)⁻¹) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hinv 2
      have hsq2 : ((r : ℝ)⁻¹) ^ 2 = ((r : ℝ) ^ (2 : ℝ))⁻¹ := by
        rw [inv_pow, Real.rpow_two]
      linarith only [hsq1, hsq2, show (0 : ℝ) ≤ (((r : ℝ) ^ s)⁻¹) ^ 2 by positivity]
    linarith only [hlog_r, hsq_le]
  have hsq_sum : ∑ r ∈ F_bad, ((r : ℝ) ^ (2 : ℝ))⁻¹ ≤ S₂ :=
    sum_le_hasSum F_bad (fun _ _ => by positivity) hS₂
  have hstep1 : ∑ r ∈ F_bad, Real.log (1 + ((r : ℝ) ^ s)⁻¹) ≤
      (1 / (p : ℝ)) * Real.log (1 / (s - 1)) + Real.log C₂ / (p : ℝ) := by
    have := (le_div_iff₀' hp_pos).mpr hlog_le
    linarith only [this, show (Real.log C₂ + Real.log (1 / (s - 1))) / (p : ℝ) =
      (1 / (p : ℝ)) * Real.log (1 / (s - 1)) + Real.log C₂ / (p : ℝ) by ring]
  rw [Finset.sum_sub_distrib] at hsum_log
  linarith only [hsum_log, hsq_sum, hstep1]

/-! ### Dirichlet `r ≡ 1 (mod p)` Lower Bound via Elementary Geometric-Grid Telescoping -/

/-- Prime Dirichlet series restricted to `r ≡ 1 (mod p)`: `∑_{r prime, r ≡ 1 (mod p)} r^{-s}`. -/
noncomputable def primeAPSum (p : ℕ) (s : ℝ) : ℝ :=
  (LSeries (fun n : ℕ => if n.Prime ∧ (n : ZMod p) = 1 then (1 : ℂ) else 0) (s : ℂ)).re

theorem primeAPSum_hasSum (p : ℕ) {s : ℝ} (hs : 1 < s) :
    HasSum (fun n : ℕ => if n.Prime ∧ (n : ZMod p) = 1 then ((n : ℝ) ^ s)⁻¹ else 0)
      (primeAPSum p s) := by
  have hsum_real : Summable (fun n : ℕ => ((n : ℝ) ^ s)⁻¹) :=
    Real.summable_nat_rpow_inv.mpr hs
  have hLS : LSeriesSummable (fun n : ℕ => if n.Prime ∧ (n : ZMod p) = 1 then (1 : ℂ) else 0)
      (s : ℂ) := by
    refine Summable.of_norm_bounded (g := fun n : ℕ => ((n : ℝ) ^ s)⁻¹) hsum_real fun n => ?_
    by_cases hn0 : n = 0
    · simp [hn0, LSeries.term]; positivity
    · simp only [LSeries.term_of_ne_zero hn0, norm_div, Complex.norm_natCast_cpow_of_pos
        (Nat.pos_of_ne_zero hn0), Complex.ofReal_re]
      split_ifs
      · simp [div_eq_mul_inv]
      · simp; positivity
  have hRe := Complex.reCLM.hasSum hLS.LSeriesHasSum
  refine hRe.congr_fun fun n => ?_
  symm
  change (LSeries.term (fun k : ℕ => if k.Prime ∧ (k : ZMod p) = 1 then (1 : ℂ) else 0) (s : ℂ) n).re = _
  by_cases hn0 : n = 0
  · simp [hn0, LSeries.term, Nat.not_prime_zero]
  · simp only [LSeries.term_of_ne_zero hn0]
    have hcpow : ((n : ℂ) ^ (s : ℂ)) = (((n : ℝ) ^ s : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast n, ← Complex.ofReal_cpow (Nat.cast_nonneg n)]
    split_ifs
    · rw [hcpow, ← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re, one_div]
    · simp

/-- Lower bound on the prime von Mangoldt Dirichlet series in `r ≡ 1 (mod p)` for all `x ∈ (1, 2]`,
directly from `ArithmeticFunction.vonMangoldt.eqOn_LFunctionResidueClassAux` via `HasSum`. -/
private theorem vonMangoldt_primeAP_lower_bound (p : ℕ) [hp : Fact (Nat.Prime p)] :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ x ∈ Set.Ioc (1 : ℝ) 2, ∃ Lx : ℝ,
      HasSum (fun n : ℕ => if n.Prime ∧ (n : ZMod p) = 1 then Real.log (n : ℝ) / (n : ℝ) ^ x else 0)
        Lx ∧
      ((p - 1 : ℕ) : ℝ)⁻¹ / (x - 1) - C₀ ≤ Lx := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have h1_unit : IsUnit (1 : ZMod p) := isUnit_one
  -- Compactness bound on `LFunctionResidueClassAux (1 : ZMod p)` on `[1, 2]`:
  have hcont : ContinuousOn
      (fun x : ℝ => (ArithmeticFunction.vonMangoldt.LFunctionResidueClassAux (1 : ZMod p) x).re)
      (Set.Icc 1 2) :=
    Complex.continuous_re.continuousOn.comp (t := Set.univ)
      (ArithmeticFunction.vonMangoldt.continuousOn_LFunctionResidueClassAux (1 : ZMod p))
      (fun _ _ => trivial) |>.comp Complex.continuous_ofReal.continuousOn fun x hx => by
        simpa only [Set.mem_ofPred_eq, Complex.ofReal_re] using hx.1
  obtain ⟨B, hB⟩ := bddBelow_def.mp (isCompact_Icc.bddBelow_image hcont)
  have hB_le : ∀ x ∈ Set.Icc (1 : ℝ) 2,
      B ≤ (ArithmeticFunction.vonMangoldt.LFunctionResidueClassAux (1 : ZMod p) x).re :=
    fun x hx => hB _ (Set.mem_image_of_mem _ hx)
  -- Convergent non-prime tail bound `C_np`:
  obtain ⟨C_np, hC_np⟩ :=
    ArithmeticFunction.vonMangoldt.summable_residueClass_non_primes_div (1 : ZMod p)
  set C₀ : ℝ := max 0 (-B + C_np)
  refine ⟨C₀, le_max_left _ _, fun x hx => ?_⟩
  have hLS_all : LSeriesSummable (fun n => (ArithmeticFunction.vonMangoldt.residueClass (1 : ZMod p) n : ℂ))
      (x : ℂ) :=
    LSeriesSummable_of_abscissaOfAbsConv_lt_re <|
      (ArithmeticFunction.vonMangoldt.abscissaOfAbsConv_residueClass_le_one (1 : ZMod p)).trans_lt
        (by rw [Complex.ofReal_re]; exact_mod_cast hx.1)
  have hRe_all : HasSum (fun n : ℕ => ArithmeticFunction.vonMangoldt.residueClass (1 : ZMod p) n /
      (n : ℝ) ^ x)
      (LSeries (fun n => (ArithmeticFunction.vonMangoldt.residueClass (1 : ZMod p) n : ℂ)) (x : ℂ)).re := by
    refine (Complex.reCLM.hasSum hLS_all.LSeriesHasSum).congr_fun fun n => ?_
    symm
    change (LSeries.term _ (x : ℂ) n).re = _
    by_cases hn0 : n = 0
    · simp [hn0, LSeries.term]
    · simp only [LSeries.term_of_ne_zero hn0]
      have hcpow : ((n : ℂ) ^ (x : ℂ)) = (((n : ℝ) ^ x : ℝ) : ℂ) := by
        rw [← Complex.ofReal_natCast n, ← Complex.ofReal_cpow (Nat.cast_nonneg n)]
      rw [hcpow, ← Complex.ofReal_div, Complex.ofReal_re]
  -- Non-prime part at exponent `x > 1` is bounded by `C_np`:
  have hsum_np_x : Summable (fun n : ℕ =>
      (if n.Prime then 0 else ArithmeticFunction.vonMangoldt.residueClass (1 : ZMod p) n) /
        (n : ℝ) ^ x) := by
    refine (ArithmeticFunction.vonMangoldt.summable_residueClass_non_primes_div (1 : ZMod p)).of_nonneg_of_le
      (fun n => by split_ifs <;> positivity [ArithmeticFunction.vonMangoldt.residueClass_nonneg (1 : ZMod p) n])
      (fun n => ?_)
    by_cases hn0 : n = 0
    · simp [hn0]
    · refine div_le_div_of_nonneg_left
        (by split_ifs <;> positivity [ArithmeticFunction.vonMangoldt.residueClass_nonneg (1 : ZMod p) n])
        (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)) ?_
      calc (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (n : ℝ) ^ x := Real.rpow_le_rpow_of_exponent_le
            (by exact_mod_cast Nat.pos_of_ne_zero hn0) hx.1.le
  obtain ⟨S_np, hS_np⟩ := hsum_np_x
  have hS_np_le : S_np ≤ C_np := by
    refine hasSum_le (fun n => ?_) hS_np hC_np
    by_cases hn0 : n = 0
    · simp [hn0]
    · refine div_le_div_of_nonneg_left
        (by split_ifs <;> positivity [ArithmeticFunction.vonMangoldt.residueClass_nonneg (1 : ZMod p) n])
        (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)) ?_
      calc (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (n : ℝ) ^ x := Real.rpow_le_rpow_of_exponent_le
            (by exact_mod_cast Nat.pos_of_ne_zero hn0) hx.1.le
  -- Subtract non-prime sum from total residue-class L-series!
  let Lx := (LSeries (fun n => (ArithmeticFunction.vonMangoldt.residueClass (1 : ZMod p) n : ℂ)) (x : ℂ)).re - S_np
  have hLx_hasSum : HasSum
      (fun n : ℕ => if n.Prime ∧ (n : ZMod p) = 1 then Real.log (n : ℝ) / (n : ℝ) ^ x else 0) Lx := by
    refine (hRe_all.sub hS_np).congr_fun fun n => ?_
    by_cases hpr : n.Prime
    · simp only [hpr, ↓reduceIte, zero_div, sub_zero, true_and]
      by_cases hmod : (n : ZMod p) = 1
      · simp only [hmod, ↓reduceIte, ArithmeticFunction.vonMangoldt.residueClass,
          Set.indicator_of_mem (show n ∈ {k : ℕ | (k : ZMod p) = 1} from hmod),
          ArithmeticFunction.vonMangoldt_apply_prime hpr]
      · simp only [hmod, ↓reduceIte, ArithmeticFunction.vonMangoldt.residueClass,
          Set.indicator_of_notMem (show n ∉ {k : ℕ | (k : ZMod p) = 1} from hmod), zero_div]
    · simp [hpr]
  have hL_eq : (LSeries (fun n => (ArithmeticFunction.vonMangoldt.residueClass (1 : ZMod p) n : ℂ)) (x : ℂ)).re =
      (ArithmeticFunction.vonMangoldt.LFunctionResidueClassAux (1 : ZMod p) x).re +
        ((p - 1 : ℕ) : ℝ)⁻¹ / (x - 1) := by
    have heq := ArithmeticFunction.vonMangoldt.eqOn_LFunctionResidueClassAux h1_unit
      (show (x : ℂ) ∈ {z : ℂ | 1 < z.re} by simpa using hx.1)
    have hre := congrArg Complex.re heq
    simp only [Complex.sub_re, Nat.totient_prime hp.out] at hre
    have hterm_re : ((((p - 1 : ℕ) : ℂ)⁻¹ / ((x : ℂ) - 1))).re = ((p - 1 : ℕ) : ℝ)⁻¹ / (x - 1) := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_one,
        ← Complex.ofReal_sub, ← Complex.ofReal_div, Complex.ofReal_re]
    rw [hterm_re] at hre
    linarith only [hre]
  refine ⟨Lx, hLx_hasSum, ?_⟩
  have hBx := hB_le x (Set.mem_Icc_of_Ioc hx)
  have hC0_ge : -B + C_np ≤ C₀ := le_max_right _ _
  dsimp only [Lx]
  linarith only [hL_eq, hBx, hS_np_le, hC0_ge]

/-- **Elementary Geometric-Grid Lower Bound on `primeAPSum p s` (pure finite telescoping)**:
for every odd prime `p`, with `δ = 1 / (2 p)` (so `(p - 1)(1 + δ) < p`), there exists `C₁ : ℝ`
such that for all `s ∈ (1, 2]`,
`(((p - 1 : ℕ) : ℝ) * (1 + 1 / (2 * p)))⁻¹ * Real.log (1 / (s - 1)) - C₁ ≤ primeAPSum p s`! -/
theorem primeAPSum_lower_bound (p : ℕ) [hp : Fact (Nat.Prime p)] :
    ∃ C₁ : ℝ, ∀ s ∈ Set.Ioc (1 : ℝ) 2,
      (((p - 1 : ℕ) : ℝ) * (1 + 1 / (2 * (p : ℝ))))⁻¹ * Real.log (1 / (s - 1)) - C₁ ≤
        primeAPSum p s := by
  obtain ⟨C₀, hC₀_nn, hVM⟩ := vonMangoldt_primeAP_lower_bound p
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.out.pos
  have hp1_pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by
    have : 0 < p - 1 := Nat.sub_pos_of_lt hp.out.one_lt
    exact Nat.cast_pos.mpr this
  set δ : ℝ := 1 / (2 * (p : ℝ))
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  have hlog_pos : 0 < Real.log (1 + δ) := Real.log_pos (by linarith only [hδ_pos])
  have hlog_le_δ : Real.log (1 + δ) ≤ δ := by
    have h := Real.log_le_sub_one_of_pos (by linarith only [hδ_pos] : (0 : ℝ) < 1 + δ)
    linarith only [h]
  refine ⟨((p - 1 : ℕ) : ℝ)⁻¹ + C₀, fun s hs => ?_⟩
  have hs1 : 0 < s - 1 := sub_pos.mpr hs.1
  have hs1_le1 : s - 1 ≤ 1 := by linarith only [hs.2]
  have hlog_nn : 0 ≤ Real.log (1 / (s - 1)) :=
    Real.log_nonneg ((one_le_div hs1).mpr hs1_le1)
  set M : ℕ := Nat.floor (Real.log (1 / (s - 1)) / Real.log (1 + δ))
  let x : ℕ → ℝ := fun j => 1 + (s - 1) * (1 + δ) ^ j
  have hx_mem : ∀ j ≤ M, x j ∈ Set.Ioc (1 : ℝ) 2 := by
    intro j hj
    dsimp only [x]
    refine ⟨by have : 0 < (s - 1) * (1 + δ) ^ j := by positivity
               linarith only [this], ?_⟩
    have hM_le : (M : ℝ) ≤ Real.log (1 / (s - 1)) / Real.log (1 + δ) :=
      Nat.floor_le (div_nonneg hlog_nn hlog_pos.le)
    have hj_le : (j : ℝ) * Real.log (1 + δ) ≤ Real.log (1 / (s - 1)) := by
      have hjM : (j : ℝ) ≤ (M : ℝ) := by exact_mod_cast hj
      have h1 : (j : ℝ) * Real.log (1 + δ) ≤ (M : ℝ) * Real.log (1 + δ) :=
        mul_le_mul_of_nonneg_right hjM hlog_pos.le
      have h2 := (le_div_iff₀ hlog_pos).mp hM_le
      linarith only [h1, h2]
    have hpow_le : (1 + δ) ^ j ≤ 1 / (s - 1) := by
      calc (1 + δ) ^ j = Real.exp ((j : ℝ) * Real.log (1 + δ)) := by
            rw [Real.exp_nat_mul, Real.exp_log (by linarith only [hδ_pos])]
        _ ≤ Real.exp (Real.log (1 / (s - 1))) := Real.exp_le_exp.mpr hj_le
        _ = 1 / (s - 1) := Real.exp_log (div_pos one_pos hs1)
    have hmul : (s - 1) * (1 + δ) ^ j ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hpow_le hs1.le
      rwa [mul_one_div_cancel hs1.ne'] at this
    linarith only [hmul]
  -- One-step telescoping inequality via `Real.add_one_le_exp`!
  have hstep : ∀ j < M,
      ((p - 1 : ℕ) : ℝ)⁻¹ * (δ / (1 + δ)) - C₀ * (x (j + 1) - x j) ≤
        primeAPSum p (x j) - primeAPSum p (x (j + 1)) := by
    intro j hj
    have hxj := hx_mem j hj.le
    have hxj1 := hx_mem (j + 1) hj
    have hdx_pos : 0 < x (j + 1) - x j := by
      have hrew : x (j + 1) - x j = δ * (s - 1) * (1 + δ) ^ j := by
        dsimp only [x]; rw [pow_succ]; ring
      rw [hrew]; positivity
    obtain ⟨L, hL_sum, hL_lb⟩ := hVM (x (j + 1)) hxj1
    have hdiff_sum : HasSum
        (fun n : ℕ => (if n.Prime ∧ (n : ZMod p) = 1 then ((n : ℝ) ^ x j)⁻¹ else 0) -
          (if n.Prime ∧ (n : ZMod p) = 1 then ((n : ℝ) ^ x (j + 1))⁻¹ else 0))
        (primeAPSum p (x j) - primeAPSum p (x (j + 1))) :=
      (primeAPSum_hasSum p hxj.1).sub (primeAPSum_hasSum p hxj1.1)
    have hpt : ∀ n : ℕ,
        (x (j + 1) - x j) *
          (if n.Prime ∧ (n : ZMod p) = 1 then Real.log (n : ℝ) / (n : ℝ) ^ x (j + 1) else 0) ≤
        (if n.Prime ∧ (n : ZMod p) = 1 then ((n : ℝ) ^ x j)⁻¹ else 0) -
          (if n.Prime ∧ (n : ZMod p) = 1 then ((n : ℝ) ^ x (j + 1))⁻¹ else 0) := by
      intro n
      by_cases hcond : n.Prime ∧ (n : ZMod p) = 1
      · simp only [hcond, and_self, ↓reduceIte]
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hcond.1.pos
        have hexp := Real.add_one_le_exp ((x (j + 1) - x j) * Real.log (n : ℝ))
        have hrpow_eq : Real.exp ((x (j + 1) - x j) * Real.log (n : ℝ)) =
            (n : ℝ) ^ (x (j + 1) - x j) := by
          rw [Real.rpow_def_of_pos hn_pos, mul_comm]
        rw [hrpow_eq] at hexp
        have hden_pos : 0 < (n : ℝ) ^ x (j + 1) := Real.rpow_pos_of_pos hn_pos _
        have hdiv := div_le_div_of_nonneg_right hexp hden_pos.le
        have hratio : (n : ℝ) ^ (x (j + 1) - x j) / (n : ℝ) ^ x (j + 1) = ((n : ℝ) ^ x j)⁻¹ := by
          rw [← Real.rpow_sub hn_pos, show x (j + 1) - x j - x (j + 1) = -(x j) by ring,
            Real.rpow_neg hn_pos.le]
        rw [hratio, add_div, one_div] at hdiv
        linarith only [hdiv, show (x (j + 1) - x j) * (Real.log (n : ℝ) / (n : ℝ) ^ x (j + 1)) =
          (x (j + 1) - x j) * Real.log (n : ℝ) / (n : ℝ) ^ x (j + 1) by ring]
      · simp [hcond]
    have hsum_ineq : (x (j + 1) - x j) * L ≤ primeAPSum p (x j) - primeAPSum p (x (j + 1)) :=
      hasSum_le hpt (hL_sum.mul_left _) hdiff_sum
    have hmul_lb := mul_le_mul_of_nonneg_left hL_lb hdx_pos.le
    have hfrac : (x (j + 1) - x j) * (((p - 1 : ℕ) : ℝ)⁻¹ / (x (j + 1) - 1)) =
        ((p - 1 : ℕ) : ℝ)⁻¹ * (δ / (1 + δ)) := by
      have h1 : x (j + 1) - x j = δ * (s - 1) * (1 + δ) ^ j := by
        dsimp only [x]; rw [pow_succ]; ring
      have h2 : x (j + 1) - 1 = (1 + δ) * ((s - 1) * (1 + δ) ^ j) := by
        dsimp only [x]; rw [pow_succ]; ring
      have hne : (s - 1) * (1 + δ) ^ j ≠ 0 := by positivity
      have h1d : 1 + δ ≠ 0 := by linarith only [hδ_pos]
      rw [h1, h2]
      field_simp [hne, h1d]
    linarith only [hsum_ineq, hmul_lb, hfrac,
      show (x (j + 1) - x j) * (((p - 1 : ℕ) : ℝ)⁻¹ / (x (j + 1) - 1) - C₀) =
        (x (j + 1) - x j) * (((p - 1 : ℕ) : ℝ)⁻¹ / (x (j + 1) - 1)) - C₀ * (x (j + 1) - x j) by ring]
  -- Telescope over `j ∈ Finset.range M`!
  have htele := Finset.sum_le_sum fun j (hj : j ∈ Finset.range M) =>
    hstep j (Finset.mem_range.mp hj)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← Finset.mul_sum, Finset.sum_range_sub (fun j => x j),
    Finset.sum_range_sub' (fun j => primeAPSum p (x j))] at htele
  have hx0 : x 0 = s := by dsimp only [x]; ring
  rw [hx0] at htele
  have hP_xM_nn : 0 ≤ primeAPSum p (x M) :=
    (primeAPSum_hasSum p (hx_mem M le_rfl).1).nonneg fun _ => by split_ifs <;> positivity
  have hxM_sub_le : x M - s ≤ 1 := by
    have h1 := (hx_mem M le_rfl).2
    linarith only [h1, hs.1]
  have hM_gt : Real.log (1 / (s - 1)) / δ - 1 ≤ (M : ℝ) := by
    have hfl : Real.log (1 / (s - 1)) / Real.log (1 + δ) - 1 < (M : ℝ) := Nat.sub_one_lt_floor _
    have hdiv : Real.log (1 / (s - 1)) / δ ≤ Real.log (1 / (s - 1)) / Real.log (1 + δ) :=
      div_le_div_of_nonneg_left hlog_nn hlog_pos hlog_le_δ
    linarith only [hfl, hdiv]
  have hcoef_nn : 0 ≤ ((p - 1 : ℕ) : ℝ)⁻¹ * (δ / (1 + δ)) := by positivity
  have hmain_mul := mul_le_mul_of_nonneg_right hM_gt hcoef_nn
  have hrew : (Real.log (1 / (s - 1)) / δ - 1) * (((p - 1 : ℕ) : ℝ)⁻¹ * (δ / (1 + δ))) =
      (((p - 1 : ℕ) : ℝ) * (1 + δ))⁻¹ * Real.log (1 / (s - 1)) -
        ((p - 1 : ℕ) : ℝ)⁻¹ * (δ / (1 + δ)) := by
    have h1d : 1 + δ ≠ 0 := by linarith only [hδ_pos]
    field_simp [hδ_pos.ne', h1d, hp1_pos.ne']
  have hδ_lt1 : δ / (1 + δ) ≤ 1 := by
    rw [div_le_one (by linarith only [hδ_pos])]; linarith only [hδ_pos]
  have hsub_le : ((p - 1 : ℕ) : ℝ)⁻¹ * (δ / (1 + δ)) ≤ ((p - 1 : ℕ) : ℝ)⁻¹ :=
    mul_le_of_le_one_right (by positivity) hδ_lt1
  have hC0_term : C₀ * (x M - s) ≤ C₀ := mul_le_of_le_one_right hC₀_nn hxM_sub_le
  linarith only [htele, hP_xM_nn, hmain_mul, hrew, hsub_le, hC0_term]

/-- **Unconditional Divergence of Witness Primes for Every Odd Prime `p`** (zero Chebotarev!):
for EVERY odd prime `p`, the sum of `1 / r` over primes `r ≠ 2` with `r ≡ 1 [MOD p]` and
`p ∣ orderOf (2 : ZMod r)` diverges! -/
theorem not_summable_one_div_good_witness_primes {p : ℕ} (hp : Nat.Prime p) (hp_odd : Odd p) :
    ¬ Summable (fun r : {r : ℕ // r.Prime ∧ r ≠ 2 ∧ r ≡ 1 [MOD p] ∧ p ∣ orderOf (2 : ZMod r)} =>
      (1 : ℝ) / (r.1 : ℝ)) := by
  have : Fact p.Prime := ⟨hp⟩
  have hp3 : 3 ≤ p := by rcases hp_odd with ⟨k, rfl⟩; have := hp.two_le; omega
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  intro hSumm
  obtain ⟨S_G, hS_G⟩ := hSumm
  obtain ⟨C_bad, hBad⟩ := splitting_primes_rpow_sum_upper_bound p
  obtain ⟨C₁, hLow⟩ := primeAPSum_lower_bound p
  -- Split `primeAPSum p s` into good witness primes (`≤ S_G`) + splitting primes (`≤ (1/p) log + C_bad`)!
  have hupper_all : ∀ s ∈ Set.Ioc (1 : ℝ) 2,
      primeAPSum p s ≤ (1 / (p : ℝ)) * Real.log (1 / (s - 1)) + (C_bad + S_G) := by
    intro s hs
    refine hasSum_le_of_sum_le (primeAPSum_hasSum p hs.1) (fun (F : Finset ℕ) => ?_)
    let F_good := F.filter (fun r : ℕ => r.Prime ∧ (r : ZMod p) = 1 ∧ p ∣ orderOf (2 : ZMod r))
    let F_bad := F.filter (fun r : ℕ => r.Prime ∧ (r : ZMod p) = 1 ∧ ¬ p ∣ orderOf (2 : ZMod r))
    have hF_split :
        ∑ r ∈ F, (if r.Prime ∧ (r : ZMod p) = 1 then ((r : ℝ) ^ s)⁻¹ else 0) =
          (∑ r ∈ F_good, ((r : ℝ) ^ s)⁻¹) + (∑ r ∈ F_bad, ((r : ℝ) ^ s)⁻¹) := by
      have hdisj : Disjoint F_good F_bad := by
        rw [Finset.disjoint_left]; intro r h1 h2
        simp only [F_good, F_bad, Finset.mem_filter] at h1 h2
        exact h2.2.2.2 h1.2.2.2
      rw [← Finset.sum_union hdisj, ← Finset.sum_filter]
      congr 1
      ext r
      simp only [F_good, F_bad, Finset.mem_filter, Finset.mem_union]
      tauto
    have hF_bad_cond : ∀ r ∈ F_bad,
        Nat.Prime r ∧ r ≠ 2 ∧ r ≠ p ∧ r ≡ 1 [MOD p] ∧ ¬ p ∣ orderOf (2 : ZMod r) := by
      intro r hr
      simp only [F_bad, Finset.mem_filter] at hr
      have hmod : r ≡ 1 [MOD p] := (ZMod.natCast_eq_natCast_iff r 1 p).mp (by simpa using hr.2.2.1)
      have hr2 : r ≠ 2 := by
        intro h2; subst h2
        have hm : 2 % p = 1 % p := hmod
        rw [Nat.mod_eq_of_lt (by omega : 2 < p), Nat.mod_eq_of_lt (by omega : 1 < p)] at hm
        omega
      have hrp : r ≠ p := by
        intro hpeq
        have hm : r % p = 1 % p := hmod
        rw [hpeq, Nat.mod_self, Nat.mod_eq_of_lt (by omega : 1 < p)] at hm
        omega
      exact ⟨hr.2.1, hr2, hrp, hmod, hr.2.2.2⟩
    have hbad_le : ∑ r ∈ F_bad, ((r : ℝ) ^ s)⁻¹ ≤ (1 / (p : ℝ)) * Real.log (1 / (s - 1)) + C_bad :=
      hBad s hs F_bad hF_bad_cond
    have hgood_le : ∑ r ∈ F_good, ((r : ℝ) ^ s)⁻¹ ≤ S_G := by
      have hgood_prop : ∀ r ∈ F_good,
          r.Prime ∧ r ≠ 2 ∧ r ≡ 1 [MOD p] ∧ p ∣ orderOf (2 : ZMod r) := by
        intro r hr
        simp only [F_good, Finset.mem_filter] at hr
        have hmod : r ≡ 1 [MOD p] := (ZMod.natCast_eq_natCast_iff r 1 p).mp (by simpa using hr.2.2.1)
        have hr2 : r ≠ 2 := by
          intro h2; subst h2
          have hm : 2 % p = 1 % p := hmod
          rw [Nat.mod_eq_of_lt (by omega : 2 < p), Nat.mod_eq_of_lt (by omega : 1 < p)] at hm
          omega
        exact ⟨hr.2.1, hr2, hmod, hr.2.2.2⟩
      let ι : {r // r ∈ F_good} →
          {r : ℕ // r.Prime ∧ r ≠ 2 ∧ r ≡ 1 [MOD p] ∧ p ∣ orderOf (2 : ZMod r)} :=
        fun x => ⟨x.1, hgood_prop x.1 x.2⟩
      have hι : Function.Injective ι := fun a b h => Subtype.ext (congrArg (fun z => z.1) h)
      let Ssub := F_good.attach.image ι
      have hle_one_div : ∑ r ∈ F_good, ((r : ℝ) ^ s)⁻¹ ≤
          ∑ x ∈ Ssub, (1 : ℝ) / (x.1 : ℝ) := by
        dsimp only [Ssub]
        rw [Finset.sum_image (fun a _ b _ h => hι h),
          ← Finset.sum_attach F_good (fun r => ((r : ℝ) ^ s)⁻¹)]
        refine Finset.sum_le_sum fun x _ => ?_
        dsimp only [ι]
        rw [one_div]
        have hx1 : (1 : ℝ) ≤ (x.1 : ℝ) := by exact_mod_cast (hgood_prop x.1 x.2).1.pos
        exact inv_anti₀ (by linarith only [hx1]) (by
          calc (x.1 : ℝ) = (x.1 : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
            _ ≤ (x.1 : ℝ) ^ s := Real.rpow_le_rpow_of_exponent_le hx1 hs.1.le)
      exact le_trans hle_one_div (sum_le_hasSum Ssub (fun _ _ => by positivity) hS_G)
    linarith only [hF_split, hbad_le, hgood_le]
  -- Compare coefficients of `Real.log (1 / (s - 1))`: `((p - 1)(1 + 1/(2p)))⁻¹ > 1/p`!
  set gap : ℝ := (((p - 1 : ℕ) : ℝ) * (1 + 1 / (2 * (p : ℝ))))⁻¹ - 1 / (p : ℝ)
  have hgap_pos : 0 < gap := by
    dsimp only [gap]
    have hp1_eq : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub hp.pos, Nat.cast_one]
    have hp_ge3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
    have hden_pos : 0 < ((p - 1 : ℕ) : ℝ) * (1 + 1 / (2 * (p : ℝ))) := by
      rw [hp1_eq]; exact mul_pos (by linarith only [hp_ge3]) (by positivity)
    rw [sub_pos, one_div, inv_lt_inv₀ hp_pos hden_pos, hp1_eq]
    have hrew : ((p : ℝ) - 1) * (1 + 1 / (2 * (p : ℝ))) = (p : ℝ) - 1 / 2 - 1 / (2 * (p : ℝ)) := by
      field_simp [hp_pos.ne']; ring
    rw [hrew]
    have hpos2p : 0 < 1 / (2 * (p : ℝ)) := by positivity
    linarith only [hpos2p]
  -- Pick `s = 1 + min (1/2) (exp (-( (|C₁ + C_bad + S_G| + 1) / gap )))`!
  set L0 : ℝ := (|C₁ + C_bad + S_G| + 1) / gap
  have hL0_pos : 0 < L0 := div_pos (by positivity) hgap_pos
  set s : ℝ := 1 + min (1 / 2) (Real.exp (-L0))
  have hs_mem : s ∈ Set.Ioc (1 : ℝ) 2 := by
    dsimp only [s]
    have hmin_pos : 0 < min (1 / 2 : ℝ) (Real.exp (-L0)) := lt_min (by norm_num) (Real.exp_pos _)
    have hmin_le : min (1 / 2 : ℝ) (Real.exp (-L0)) ≤ 1 / 2 := min_le_left _ _
    exact ⟨by linarith only [hmin_pos], by linarith only [hmin_le]⟩
  have hlog_ge : L0 ≤ Real.log (1 / (s - 1)) := by
    have hs1_eq : s - 1 = min (1 / 2 : ℝ) (Real.exp (-L0)) := by dsimp only [s]; ring
    have hs1_pos : 0 < s - 1 := sub_pos.mpr hs_mem.1
    have hs1_le : s - 1 ≤ Real.exp (-L0) := by rw [hs1_eq]; exact min_le_right _ _
    have hdiv_ge : Real.exp L0 ≤ 1 / (s - 1) := by
      rw [le_div_iff₀ hs1_pos]
      have h1 := mul_le_mul_of_nonneg_left hs1_le (Real.exp_pos L0).le
      rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h1
    calc L0 = Real.log (Real.exp L0) := (Real.log_exp L0).symm
      _ ≤ Real.log (1 / (s - 1)) := Real.log_le_log (Real.exp_pos _) hdiv_ge
  have hcomb : gap * Real.log (1 / (s - 1)) ≤ C₁ + C_bad + S_G := by
    have h1 := hLow s hs_mem
    have h2 := hupper_all s hs_mem
    dsimp only [gap]; linarith only [h1, h2]
  have hcontra : |C₁ + C_bad + S_G| + 1 ≤ gap * Real.log (1 / (s - 1)) := by
    have h1 := mul_le_mul_of_nonneg_left hlog_ge hgap_pos.le
    dsimp only [L0] at h1
    rwa [mul_div_cancel₀ _ hgap_pos.ne'] at h1
  linarith only [hcomb, hcontra, le_abs_self (C₁ + C_bad + S_G)]

private theorem finset_prod_le_prod_of_nonneg {α : Type*} (S : Finset α) (f g : α → ℝ)
    (hf : ∀ x ∈ S, 0 ≤ f x) (hfg : ∀ x ∈ S, f x ≤ g x) :
    ∏ x ∈ S, f x ≤ ∏ x ∈ S, g x := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.prod_insert hat]
    refine mul_le_mul (hfg a (Finset.mem_insert_self a t))
      (ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))
          (fun x hx => hfg x (Finset.mem_insert_of_mem hx)))
      (Finset.prod_nonneg fun x hx => hf x (Finset.mem_insert_of_mem hx))
      (le_trans (hf a (Finset.mem_insert_self a t)) (hfg a (Finset.mem_insert_self a t)))

/-- **Finite-Avoidance Witness Set Builder**:
for every odd prime `p` and every finite exclusion set `Avoid : Finset ℕ`, there exists a finite
set `R_p : Finset ℕ` disjoint from `Avoid`, containing only odd primes `r ≠ p` with
`p ∣ orderOf (2 : ZMod r)`, such that `∏ r ∈ R_p, (1 - 1 / r) ≤ 1 / 2`! -/
theorem exists_disjoint_witness_finset_prod_le_half {p : ℕ} (hp : Nat.Prime p) (hp_odd : Odd p)
    (Avoid : Finset ℕ) :
    ∃ R : Finset ℕ, Disjoint R Avoid ∧
      (∀ r ∈ R, Nat.Prime r ∧ Odd r ∧ r ≠ p ∧ p ∣ orderOf (2 : ZMod r)) ∧
      ∏ r ∈ R, (1 - (1 : ℝ) / (r : ℝ)) ≤ 1 / 2 := by
  let GoodSub := {r : ℕ // r.Prime ∧ r ≠ 2 ∧ r ≡ 1 [MOD p] ∧ p ∣ orderOf (2 : ZMod r)}
  have hnot_sum : ¬ Summable (fun x : GoodSub => if x.1 ∈ Avoid then (0 : ℝ) else (1 : ℝ) / (x.1 : ℝ)) := by
    intro hS
    -- The excluded piece has finite support (bounded by `Avoid`), hence is summable!
    have hfin_supp : (Function.support (fun x : GoodSub =>
        if x.1 ∈ Avoid then (1 : ℝ) / (x.1 : ℝ) else 0)).Finite := by
      refine (Avoid.finite_toSet.preimage (Subtype.val_injective.injOn)).subset fun x hx => ?_
      rw [Function.mem_support] at hx
      by_contra hnm; exact hx (ite_eq_right hnm)
    have hS_avoid : Summable (fun x : GoodSub => if x.1 ∈ Avoid then (1 : ℝ) / (x.1 : ℝ) else 0) :=
      summable_of_ne_finset_zero (s := hfin_supp.toFinset) fun x hx => by
        by_contra hne; exact hx (hfin_supp.mem_toFinset.mpr hne)
    have hS_all : Summable (fun x : GoodSub => (1 : ℝ) / (x.1 : ℝ)) := by
      refine (hS.add hS_avoid).congr fun x => ?_
      by_cases hx : x.1 ∈ Avoid <;> simp [hx]
    exact not_summable_one_div_good_witness_primes hp hp_odd hS_all
  -- By contrapositive of `summable_of_sum_le`, there is a finite subset with sum `≥ 2`!
  have hexists_sum : ∃ S : Finset GoodSub,
      (2 : ℝ) < ∑ x ∈ S, (if x.1 ∈ Avoid then (0 : ℝ) else (1 : ℝ) / (x.1 : ℝ)) := by
    by_contra hle
    push Not at hle
    exact hnot_sum (summable_of_sum_le (fun x => by split_ifs <;> positivity) hle)
  obtain ⟨S, hS⟩ := hexists_sum
  let R : Finset ℕ := (S.filter (fun x => x.1 ∉ Avoid)).image Subtype.val
  have hR_disj : Disjoint R Avoid := by
    rw [Finset.disjoint_left]
    intro r hrR hrA
    rcases Finset.mem_image.mp hrR with ⟨x, hx, rfl⟩
    exact (Finset.mem_filter.mp hx).2 hrA
  have hR_prop : ∀ r ∈ R, Nat.Prime r ∧ Odd r ∧ r ≠ p ∧ p ∣ orderOf (2 : ZMod r) := by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨⟨r, hrP, hr2, hmod, hord⟩, _, rfl⟩
    have hrp : r ≠ p := by
      intro hpeq
      have hm : r % p = 1 % p := hmod
      rw [hpeq, Nat.mod_self, Nat.mod_eq_of_lt hp.one_lt] at hm
      omega
    exact ⟨hrP, hrP.odd_of_ne_two hr2, hrp, hord⟩
  have hsum_R : (2 : ℝ) < ∑ r ∈ R, (1 : ℝ) / (r : ℝ) := by
    have heq : ∑ r ∈ R, (1 : ℝ) / (r : ℝ) =
        ∑ x ∈ S, (if x.1 ∈ Avoid then (0 : ℝ) else (1 : ℝ) / (x.1 : ℝ)) := by
      dsimp only [R]
      rw [Finset.sum_image (fun a _ b _ h => Subtype.ext h), Finset.sum_filter]
      exact Finset.sum_congr rfl fun x _ => by by_cases hx : x.1 ∈ Avoid <;> simp [hx]
    linarith only [hS, heq]
  have hprod_le : ∏ r ∈ R, (1 - (1 : ℝ) / (r : ℝ)) ≤ 1 / 2 := by
    have hpt : ∀ r ∈ R, (1 - (1 : ℝ) / (r : ℝ)) ≤ Real.exp (-((1 : ℝ) / (r : ℝ))) := fun r _ => by
      have := Real.add_one_le_exp (-((1 : ℝ) / (r : ℝ)))
      linarith only [this]
    have hnn : ∀ r ∈ R, (0 : ℝ) ≤ 1 - (1 : ℝ) / (r : ℝ) := fun r hr => by
      have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (hR_prop r hr).1.pos
      have : (1 : ℝ) / (r : ℝ) ≤ 1 := div_le_one_of_le₀ hr1 (by linarith only [hr1])
      linarith only [this]
    calc ∏ r ∈ R, (1 - (1 : ℝ) / (r : ℝ))
        ≤ ∏ r ∈ R, Real.exp (-((1 : ℝ) / (r : ℝ))) :=
          finset_prod_le_prod_of_nonneg R _ _ hnn hpt
      _ = Real.exp (-(∑ r ∈ R, (1 : ℝ) / (r : ℝ))) := by
            rw [← Real.exp_sum, Finset.sum_neg_distrib]
      _ ≤ Real.exp (-2) := Real.exp_le_exp.mpr (by linarith only [hsum_R])
      _ ≤ 1 / 2 := by
            rw [Real.exp_neg]
            have h2le : (2 : ℝ) ≤ Real.exp 2 := by
              have := Real.add_one_le_exp (2 : ℝ); linarith only [this]
            rw [inv_eq_one_div]
            exact div_le_div_of_nonneg_left zero_le_one (by norm_num) h2le
  exact ⟨R, hR_disj, hR_prop, hprod_le⟩

end DedekindZetaWitnessDivergence

/-!
## §4. Disjoint Multi-Prime CRT Sieve & Unconditional Franco–Pomerance (1995) Theorem 2 (Density `1`)
-/

section FrancoPomeranceDensityOne

open Filter
open scoped Topology

/-- From `Nat.Primes.not_summable_one_div`, for every `ε > 0`, there exists a finite set `P` of
odd primes such that `∏ p ∈ P, (1 - (p - 1) / (2 p²)) < ε`! -/
theorem exists_odd_primes_prod_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ P : Finset ℕ, (∀ p ∈ P, Nat.Prime p ∧ Odd p) ∧
      ∏ p ∈ P, (1 - ((p - 1 : ℕ) : ℝ) / (2 * (p : ℝ) ^ 2)) < ε := by
  have hnot_sum : ¬ Summable (fun q : Nat.Primes =>
      if q.1 = 2 then (0 : ℝ) else ((q.1 - 1 : ℕ) : ℝ) / (2 * (q.1 : ℝ) ^ 2)) := by
    intro hS
    have hS3 : Summable (fun q : Nat.Primes =>
        3 * (if q.1 = 2 then (0 : ℝ) else ((q.1 - 1 : ℕ) : ℝ) / (2 * (q.1 : ℝ) ^ 2))) :=
      hS.mul_left 3
    have hS_no2 : Summable (fun q : Nat.Primes => if q.1 = 2 then (0 : ℝ) else (1 : ℝ) / (q.1 : ℝ)) := by
      refine hS3.of_nonneg_of_le (fun q => by split_ifs <;> positivity) fun q => ?_
      by_cases h2 : q.1 = 2
      · simp [h2]
      · simp only [h2, ↓reduceIte]
        have hq3 : 3 ≤ q.1 := by
          have := q.2.two_le; omega
        have hq_pos : (0 : ℝ) < (q.1 : ℝ) := Nat.cast_pos.mpr q.2.pos
        have hq1_eq : ((q.1 - 1 : ℕ) : ℝ) = (q.1 : ℝ) - 1 := by
          rw [Nat.cast_sub q.2.pos, Nat.cast_one]
        have hq3R : (3 : ℝ) ≤ (q.1 : ℝ) := by exact_mod_cast hq3
        rw [hq1_eq, mul_div_assoc', div_le_div_iff₀ hq_pos (by positivity)]
        nlinarith only [hq3R, hq_pos]
    have hS_only2 : Summable (fun q : Nat.Primes => if q.1 = 2 then (1 : ℝ) / (q.1 : ℝ) else 0) := by
      refine summable_of_ne_finset_zero (s := ({⟨2, Nat.prime_two⟩} : Finset Nat.Primes)) fun q hq => ?_
      have hne : q.1 ≠ 2 := fun h => hq (Finset.mem_singleton.mpr (Subtype.ext h))
      simp [hne]
    have hS_all : Summable (fun q : Nat.Primes => (1 : ℝ) / (q.1 : ℝ)) := by
      refine (hS_no2.add hS_only2).congr fun q => ?_
      by_cases h2 : q.1 = 2 <;> simp [h2]
    exact Nat.Primes.not_summable_one_div hS_all
  set B : ℝ := |Real.log ε| + 1
  have hexists_sum : ∃ S : Finset Nat.Primes,
      B < ∑ q ∈ S, (if q.1 = 2 then (0 : ℝ) else ((q.1 - 1 : ℕ) : ℝ) / (2 * (q.1 : ℝ) ^ 2)) := by
    by_contra hle
    push Not at hle
    exact hnot_sum (summable_of_sum_le (fun q => by split_ifs <;> positivity) hle)
  obtain ⟨S, hS⟩ := hexists_sum
  let P : Finset ℕ := (S.filter (fun q : Nat.Primes => (q : ℕ) ≠ 2)).image (fun q : Nat.Primes => (q : ℕ))
  have hP_odd : ∀ p ∈ P, Nat.Prime p ∧ Odd p := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
    exact ⟨q.2, q.2.odd_of_ne_two (Finset.mem_filter.mp hq).2⟩
  have hsum_P : B < ∑ p ∈ P, ((p - 1 : ℕ) : ℝ) / (2 * (p : ℝ) ^ 2) := by
    have heq : ∑ p ∈ P, ((p - 1 : ℕ) : ℝ) / (2 * (p : ℝ) ^ 2) =
        ∑ q ∈ S, (if q.1 = 2 then (0 : ℝ) else ((q.1 - 1 : ℕ) : ℝ) / (2 * (q.1 : ℝ) ^ 2)) := by
      dsimp only [P]
      rw [Finset.sum_image (f := fun p : ℕ => ((p - 1 : ℕ) : ℝ) / (2 * (p : ℝ) ^ 2))
            (g := fun q : Nat.Primes => (q : ℕ)) (fun a _ b _ h => Subtype.ext h),
          Finset.sum_filter]
      exact Finset.sum_congr rfl fun q _ => by by_cases h2 : (q : ℕ) = 2 <;> simp [h2]
    linarith only [hS, heq]
  have hprod_lt : ∏ p ∈ P, (1 - ((p - 1 : ℕ) : ℝ) / (2 * (p : ℝ) ^ 2)) < ε := by
    have hnn : ∀ p ∈ P, (0 : ℝ) ≤ 1 - ((p - 1 : ℕ) : ℝ) / (2 * (p : ℝ) ^ 2) := fun p hp => by
      have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hP_odd p hp).1.pos
      have hsub : ((p - 1 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast Nat.sub_le p 1
      have hdiv : ((p - 1 : ℕ) : ℝ) / (2 * (p : ℝ) ^ 2) ≤ 1 := by
        rw [div_le_one (by positivity)]; nlinarith only [hp1, hsub]
      linarith only [hdiv]
    have hpt : ∀ p ∈ P,
        1 - ((p - 1 : ℕ) : ℝ) / (2 * (p : ℝ) ^ 2) ≤
          Real.exp (-(((p - 1 : ℕ) : ℝ) / (2 * (p : ℝ) ^ 2))) := fun p _ => by
      have := Real.add_one_le_exp (-(((p - 1 : ℕ) : ℝ) / (2 * (p : ℝ) ^ 2)))
      linarith only [this]
    have hexp_lt : Real.exp (-(∑ p ∈ P, ((p - 1 : ℕ) : ℝ) / (2 * (p : ℝ) ^ 2))) < ε := by
      calc Real.exp (-(∑ p ∈ P, ((p - 1 : ℕ) : ℝ) / (2 * (p : ℝ) ^ 2)))
          < Real.exp (-B) := Real.exp_lt_exp.mpr (by linarith only [hsum_P])
        _ ≤ Real.exp (Real.log ε) := Real.exp_le_exp.mpr (by
              dsimp only [B]; linarith only [neg_abs_le (Real.log ε)])
        _ = ε := Real.exp_log hε
    calc ∏ p ∈ P, (1 - ((p - 1 : ℕ) : ℝ) / (2 * (p : ℝ) ^ 2))
        ≤ ∏ p ∈ P, Real.exp (-(((p - 1 : ℕ) : ℝ) / (2 * (p : ℝ) ^ 2))) :=
          finset_prod_le_prod_of_nonneg P _ _ hnn hpt
      _ = Real.exp (-(∑ p ∈ P, ((p - 1 : ℕ) : ℝ) / (2 * (p : ℝ) ^ 2))) := by
          rw [← Real.exp_sum, Finset.sum_neg_distrib]
      _ < ε := hexp_lt
  exact ⟨P, hP_odd, hprod_lt⟩

/-- Inductive construction of pairwise-disjoint finite witness sets `R p` (all disjoint from `P`
and each other) with `∏ r ∈ R p, (1 - 1 / r) ≤ 1 / 2` for every `p ∈ P`. -/
private theorem exists_disjoint_witness_family_aux (S : Finset ℕ)
    (hS : ∀ p ∈ S, Nat.Prime p ∧ Odd p) :
    ∀ Avoid : Finset ℕ,
      ∃ R : ℕ → Finset ℕ,
        (∀ p ∈ S, Disjoint (R p) Avoid) ∧
        (∀ p ∈ S, ∀ q ∈ S, p ≠ q → Disjoint (R p) (R q)) ∧
        (∀ p ∈ S, ∀ r ∈ R p, Nat.Prime r ∧ Odd r ∧ r ≠ p ∧ p ∣ orderOf (2 : ZMod r)) ∧
        (∀ p ∈ S, ∏ r ∈ R p, (1 - (1 : ℝ) / (r : ℝ)) ≤ 1 / 2) := by
  induction S using Finset.induction_on with
  | empty =>
    intro _
    exact ⟨fun _ => ∅, by simp, by simp, by simp, by simp⟩
  | @insert a s ha ih =>
    intro Avoid
    have ha_prop := hS a (Finset.mem_insert_self a s)
    obtain ⟨Ra, hRa_disj, hRa_prop, hRa_prod⟩ :=
      exists_disjoint_witness_finset_prod_le_half ha_prop.1 ha_prop.2 Avoid
    obtain ⟨Rs, hRs_disj, hRs_pair, hRs_prop, hRs_prod⟩ :=
      ih (fun p hp => hS p (Finset.mem_insert_of_mem hp)) (Avoid ∪ Ra)
    let R : ℕ → Finset ℕ := fun x => if x = a then Ra else Rs x
    refine ⟨R, ?_, ?_, ?_, ?_⟩
    · intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hps
      · simp only [R, ↓reduceIte]; exact hRa_disj
      · have hpa : p ≠ a := fun h => ha (h ▸ hps)
        simp only [R, hpa, ↓reduceIte]
        exact (Finset.disjoint_union_right.mp (hRs_disj p hps)).1
    · intro p hp q hq hpq
      rcases Finset.mem_insert.mp hp with rfl | hps <;>
        rcases Finset.mem_insert.mp hq with rfl | hqs
      · exact absurd rfl hpq
      · simp only [R, ↓reduceIte, hpq.symm]
        exact (Finset.disjoint_union_right.mp (hRs_disj q hqs)).2.symm
      · simp only [R, hpq, ↓reduceIte]
        exact (Finset.disjoint_union_right.mp (hRs_disj p hps)).2
      · have hpa : p ≠ a := fun h => ha (h ▸ hps)
        have hqa : q ≠ a := fun h => ha (h ▸ hqs)
        simp only [R, hpa, hqa, ↓reduceIte]
        exact hRs_pair p hps q hqs hpq
    · intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hps
      · simp only [R, ↓reduceIte]; exact hRa_prop
      · have hpa : p ≠ a := fun h => ha (h ▸ hps)
        simp only [R, hpa, ↓reduceIte]; exact hRs_prop p hps
    · intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hps
      · simp only [R, ↓reduceIte]; exact hRa_prod
      · have hpa : p ≠ a := fun h => ha (h ▸ hps)
        simp only [R, hpa, ↓reduceIte]; exact hRs_prod p hps

theorem exists_disjoint_witness_family (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p ∧ Odd p) :
    ∃ R : ℕ → Finset ℕ,
      (∀ p ∈ P, Disjoint (R p) P) ∧
      (∀ p ∈ P, ∀ q ∈ P, p ≠ q → Disjoint (R p) (R q)) ∧
      (∀ p ∈ P, ∀ r ∈ R p, Nat.Prime r ∧ Odd r ∧ r ≠ p ∧ p ∣ orderOf (2 : ZMod r)) ∧
      (∀ p ∈ P, ∏ r ∈ R p, (1 - (1 : ℝ) / (r : ℝ)) ≤ 1 / 2) :=
  exists_disjoint_witness_family_aux P hP P

/-- **Franco–Pomerance (1995) Theorem 2 — Unconditional Density `1` of Wieferich Odd Integers**:
the asymptotic natural density of odd integers `q ∈ [3, X]` that are Wieferich numbers equals
**`1` (`100%`)**! -/
theorem franco_pomerance_density_one :
    Filter.Tendsto
      (fun X : ℕ =>
        ((((oddIcc3 X).filter IsWieferichNumber).card : ℝ) / ((oddIcc3 X).card : ℝ)))
      Filter.atTop (nhds 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨P, hP_odd, hP_prod⟩ := exists_odd_primes_prod_lt (by linarith only [hε] : 0 < ε / 2)
  obtain ⟨R, hR_disjP, hR_pair, hR_prop, hR_prod⟩ := exists_disjoint_witness_family P hP_odd
  let m : ℕ → ℕ := fun p => p ^ 2 * ∏ r ∈ R p, r
  let M : ℕ := ∏ p ∈ P, m p
  have hm_pos : ∀ p ∈ P, 0 < m p := fun p hp =>
    Nat.mul_pos (pow_pos (hP_odd p hp).1.pos 2) (Finset.prod_pos fun r hr => (hR_prop p hp r hr).1.pos)
  have hM_pos : 0 < M := Finset.prod_pos hm_pos
  have hm_odd : ∀ p ∈ P, Odd (m p) := fun p hp =>
    Odd.mul (Odd.pow (hP_odd p hp).2) (odd_finset_prod (R p) id fun r hr => (hR_prop p hp r hr).2.1)
  have hM_odd : Odd M := odd_finset_prod P m hm_odd
  have hm_cop : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → (m p).Coprime (m q) := by
    intro p hp q hq hpq
    refine Nat.Coprime.mul_left ?_ ?_
    · refine Nat.Coprime.mul_right ?_ ?_
      · exact Nat.Coprime.pow_left 2 (Nat.Coprime.pow_right 2
          ((Nat.coprime_primes (hP_odd p hp).1 (hP_odd q hq).1).mpr hpq))
      · refine Nat.Coprime.pow_left 2 <| Nat.Coprime.prod_right fun r hr =>
          (Nat.coprime_primes (hP_odd p hp).1 (hR_prop q hq r hr).1).mpr ?_
        intro hpr; exact Finset.disjoint_left.mp (hR_disjP q hq) (hpr ▸ hr) hp
    · refine Nat.Coprime.mul_right ?_ ?_
      · refine Nat.Coprime.pow_right 2 <| Nat.Coprime.prod_left fun r hr =>
          (Nat.coprime_primes (hR_prop p hp r hr).1 (hP_odd q hq).1).mpr ?_
        intro hrq; exact Finset.disjoint_left.mp (hR_disjP p hp) (hrq ▸ hr) hq
      · refine Nat.Coprime.prod_left fun r₁ hr₁ => Nat.Coprime.prod_right fun r₂ hr₂ =>
          (Nat.coprime_primes (hR_prop p hp r₁ hr₁).1 (hR_prop q hq r₂ hr₂).1).mpr ?_
        intro h12; exact Finset.disjoint_left.mp (hR_pair p hp q hq hpq) hr₁ (h12 ▸ hr₂)
  let NotCaught : ℕ → ℕ → Prop :=
    fun p x => ¬ ((p ∣ x ∧ ¬ p ^ 2 ∣ x) ∧ ∃ r ∈ R p, r ∣ x)
  let CaughtAll : ℕ → Prop := fun x => ¬ ∀ p ∈ P, NotCaught p x
  have hNC_per : ∀ p ∈ P, ModPeriodic (m p) (NotCaught p) := fun p hp =>
    modPeriodic_not (modPeriodic_and
      (modPeriodic_and (modPeriodic_dvd (dvd_trans (dvd_pow_self p (by decide)) (dvd_mul_right _ _)))
        (modPeriodic_not (modPeriodic_dvd (dvd_mul_right _ _))))
      (modPeriodic_exists_dvd fun r hr => dvd_trans (Finset.dvd_prod_of_mem _ hr) (dvd_mul_left _ _)))
  have hCaughtAll_per : ModPeriodic M CaughtAll := by
    intro x
    refine not_congr (forall₂_congr fun p hp => ?_)
    exact modPeriodic_of_dvd (Finset.dvd_prod_of_mem m hp) (hNC_per p hp) x
  -- Soundness: every odd `q` with `CaughtAll q` is a Wieferich number!
  have hsound : ∀ q : ℕ, Odd q → CaughtAll q → IsWieferichNumber q := by
    intro q hq_odd hc
    dsimp only [CaughtAll, NotCaught] at hc
    push Not at hc
    obtain ⟨p, hpP, ⟨hp_dvd, hp2_ndvd⟩, r, hrRp, hr_dvd⟩ := hc
    have hp_prime := (hP_odd p hpP).1
    have hp_odd := (hP_odd p hpP).2
    have hr_info := hR_prop p hpP r hrRp
    have hcop_pr : p.Coprime r := (Nat.coprime_primes hp_prime hr_info.1).mpr hr_info.2.2.1.symm
    exact isWieferichNumber_of_exact_prime_pow_and_witness hp_prime hp_odd le_rfl hq_odd
      (by simpa using hp_dvd) (by simpa using hp2_ndvd) hr_dvd hcop_pr (by simpa using hr_info.2.2.2)
  -- Uncaught density mod `M` is `< ε / 2`!
  have hNC_all_lt :
      (((Finset.range M).filter (fun x => ∀ p ∈ P, NotCaught p x)).card : ℝ) / (M : ℝ) < ε / 2 := by
    have hprod_eq := range_prod_filter_card_div P m hm_pos hm_cop NotCaught hNC_per
    have hterm_le : ∀ p ∈ P,
        (((Finset.range (m p)).filter (NotCaught p)).card : ℝ) / (m p : ℝ) ≤
          1 - ((p - 1 : ℕ) : ℝ) / (2 * (p : ℝ) ^ 2) := by
      intro p hp
      have hp_nmem : p ∉ R p := fun hmem => Finset.disjoint_left.mp (hR_disjP p hp) hmem hp
      have hd := range_prime_sq_not_caught_density (hP_odd p hp).1 (R p)
        (fun r hr => (hR_prop p hp r hr).1) hp_nmem
      have h12 : (1 / 2 : ℝ) ≤ 1 - ∏ r ∈ R p, (1 - (1 : ℝ) / (r : ℝ)) := by
        linarith only [hR_prod p hp]
      have hmul := mul_le_mul_of_nonneg_left h12
        (show (0 : ℝ) ≤ ((p - 1 : ℕ) : ℝ) / (p : ℝ) ^ 2 by positivity)
      have hrew : ((p - 1 : ℕ) : ℝ) / (p : ℝ) ^ 2 * (1 / 2 : ℝ) =
          ((p - 1 : ℕ) : ℝ) / (2 * (p : ℝ) ^ 2) := by ring
      dsimp only [m, NotCaught] at hd ⊢
      linarith only [hd, hmul, hrew]
    calc (((Finset.range M).filter (fun x => ∀ p ∈ P, NotCaught p x)).card : ℝ) / (M : ℝ)
        = ∏ p ∈ P, ((((Finset.range (m p)).filter (NotCaught p)).card : ℝ) / (m p : ℝ)) := hprod_eq
      _ ≤ ∏ p ∈ P, (1 - ((p - 1 : ℕ) : ℝ) / (2 * (p : ℝ) ^ 2)) :=
          finset_prod_le_prod_of_nonneg P _ _ (fun _ _ => by positivity) hterm_le
      _ < ε / 2 := hP_prod
  have hCaught_gt : 1 - ε < (((Finset.range M).filter CaughtAll).card : ℝ) / (M : ℝ) := by
    have hcompl : ((Finset.range M).filter CaughtAll).card +
        ((Finset.range M).filter (fun x => ∀ p ∈ P, NotCaught p x)).card = M := by
      have h := Finset.card_filter_add_card_filter_not (s := Finset.range M)
        (p := fun x => ∀ p ∈ P, NotCaught p x)
      rw [Finset.card_range] at h
      simpa [CaughtAll, add_comm] using h
    have hcomplR : (((Finset.range M).filter CaughtAll).card : ℝ) +
        (((Finset.range M).filter (fun x => ∀ p ∈ P, NotCaught p x)).card : ℝ) = (M : ℝ) := by
      exact_mod_cast hcompl
    have hM_posR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
    have h1_sub : (((Finset.range M).filter CaughtAll).card : ℝ) / (M : ℝ) =
        1 - (((Finset.range M).filter (fun x => ∀ p ∈ P, NotCaught p x)).card : ℝ) / (M : ℝ) := by
      field_simp [hM_posR.ne']; linarith only [hcomplR]
    linarith only [h1_sub, hNC_all_lt, hε]
  have htend := oddIcc3_periodic_density_tendsto hM_odd hM_pos hCaughtAll_per
  have hev := htend.eventually (lt_mem_nhds hCaught_gt)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨X₀, hX₀⟩ := hev
  refine ⟨max 3 X₀, fun X hX => ?_⟩
  have hX3 : 3 ≤ X := le_trans (le_max_left _ _) hX
  have hXX0 : X₀ ≤ X := le_trans (le_max_right _ _) hX
  have hlo : 1 - ε < (((oddIcc3 X).filter IsWieferichNumber).card : ℝ) / ((oddIcc3 X).card : ℝ) := by
    refine lt_of_lt_of_le (hX₀ X hXX0) (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
    have hsub : (oddIcc3 X).filter CaughtAll ⊆ (oddIcc3 X).filter IsWieferichNumber := by
      intro q hq
      simp only [Finset.mem_filter, mem_oddIcc3] at hq ⊢
      exact ⟨hq.1, hsound q hq.1.2.2 hq.2⟩
    exact_mod_cast Finset.card_le_card hsub
  have hhi : (((oddIcc3 X).filter IsWieferichNumber).card : ℝ) / ((oddIcc3 X).card : ℝ) ≤ 1 := by
    have hpos : (0 : ℝ) < ((oddIcc3 X).card : ℝ) := by
      have : 1 ≤ (oddIcc3 X).card := le_trans (by omega : 1 ≤ (X - 1) / 2) (card_oddIcc3_ge X hX3)
      exact Nat.cast_pos.mpr this
    rw [div_le_one hpos]
    exact_mod_cast Finset.card_filter_le _ _
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith only [hlo, hhi, hε]

/-- Strong Crandall basin property for a `q x + 1` Collatz analogue:
1. Exact polylogarithmic basin bound `≤ (Nat.log 2 (q * X + 1) + 2)²` for ALL `X : ℕ`;
2. Real `O((log X)²)` basin bound `∃ C > 0, ∀ X ≥ 2, #{n ∈ [1, X] | qCollatzReachesOne q n} ≤ C (log X)²`;
3. Exact asymptotic natural density `0` of the basin of `1`. -/
def HasStrongCrandallBasin (q : ℕ) : Prop :=
  (∀ X : ℕ, ((Finset.Icc 1 X).filter (qCollatzReachesOne q)).card ≤ (Nat.log 2 (q * X + 1) + 2) ^ 2) ∧
  (∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
    (((Finset.Icc 1 X).filter (qCollatzReachesOne q)).card : ℝ) ≤ C * (Real.log (X : ℝ)) ^ 2) ∧
  Filter.Tendsto
    (fun X : ℕ => (((Finset.Icc 1 X).filter (qCollatzReachesOne q)).card : ℝ) / (X : ℝ))
    Filter.atTop (nhds 0)

/-- Every Wieferich number has the Strong Crandall `O((log X)²)` density-`0` basin of `1`. -/
theorem hasStrongCrandallBasin_of_isWieferichNumber {q : ℕ} (hw : IsWieferichNumber q) :
    HasStrongCrandallBasin q := by
  refine ⟨wieferich_reachesOne_card_le_log_sq hw, ?_, wieferich_reachesOne_density_zero hw⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hq1 : 1 ≤ q := by have := hw.2.1; omega
  set K : ℝ := (Real.log ((q + 1 : ℕ) : ℝ) / Real.log 2 + 2) / Real.log 2 + 1 / Real.log 2
  have hK_pos : 0 < K := by
    dsimp only [K]
    have hlogq : 0 ≤ Real.log ((q + 1 : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q + 1))
    positivity
  refine ⟨K ^ 2, sq_pos_of_pos hK_pos, fun X hX2 => ?_⟩
  have hX_pos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogX_ge : Real.log 2 ≤ Real.log (X : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hX2)
  have hlog_nat_le : (Nat.log 2 (q * X + 1) : ℝ) ≤ Real.log ((q * X + 1 : ℕ) : ℝ) / Real.log 2 := by
    rw [le_div_iff₀ hlog2]
    have h2pow : 2 ^ Nat.log 2 (q * X + 1) ≤ q * X + 1 :=
      Nat.pow_log_le_self 2 (by omega)
    have h2R : (2 : ℝ) ^ Nat.log 2 (q * X + 1) ≤ ((q * X + 1 : ℕ) : ℝ) := by exact_mod_cast h2pow
    have hlog := Real.log_le_log (by positivity) h2R
    rwa [Real.log_pow] at hlog
  have hqX1_le : ((q * X + 1 : ℕ) : ℝ) ≤ ((q + 1 : ℕ) : ℝ) * (X : ℝ) := by
    have hnat : q * X + 1 ≤ (q + 1) * X := by nlinarith only [hX2]
    exact_mod_cast hnat
  have hlog_split : Real.log ((q * X + 1 : ℕ) : ℝ) ≤
      Real.log ((q + 1 : ℕ) : ℝ) + Real.log (X : ℝ) := by
    calc Real.log ((q * X + 1 : ℕ) : ℝ)
        ≤ Real.log (((q + 1 : ℕ) : ℝ) * (X : ℝ)) :=
          Real.log_le_log (by positivity) hqX1_le
      _ = Real.log ((q + 1 : ℕ) : ℝ) + Real.log (X : ℝ) :=
          Real.log_mul (by positivity) hX_pos.ne'
  have hlin : ((Nat.log 2 (q * X + 1) + 2 : ℕ) : ℝ) ≤ K * Real.log (X : ℝ) := by
    push_cast
    have h1 : Real.log ((q * X + 1 : ℕ) : ℝ) / Real.log 2 ≤
        Real.log ((q + 1 : ℕ) : ℝ) / Real.log 2 + Real.log (X : ℝ) / Real.log 2 := by
      rw [← add_div]; exact div_le_div_of_nonneg_right hlog_split hlog2.le
    have h2 : (Real.log ((q + 1 : ℕ) : ℝ) / Real.log 2 + 2) ≤
        ((Real.log ((q + 1 : ℕ) : ℝ) / Real.log 2 + 2) / Real.log 2) * Real.log (X : ℝ) := by
      have hnum_nn : 0 ≤ Real.log ((q + 1 : ℕ) : ℝ) / Real.log 2 + 2 := by
        have : 0 ≤ Real.log ((q + 1 : ℕ) : ℝ) :=
          Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q + 1))
        positivity
      calc Real.log ((q + 1 : ℕ) : ℝ) / Real.log 2 + 2
          = ((Real.log ((q + 1 : ℕ) : ℝ) / Real.log 2 + 2) / Real.log 2) * Real.log 2 := by
              field_simp [hlog2.ne']
        _ ≤ ((Real.log ((q + 1 : ℕ) : ℝ) / Real.log 2 + 2) / Real.log 2) * Real.log (X : ℝ) :=
              mul_le_mul_of_nonneg_left hlogX_ge (by positivity)
    dsimp only [K]
    linarith only [hlog_nat_le, h1, h2,
      show (((Real.log ((q + 1 : ℕ) : ℝ) / Real.log 2 + 2) / Real.log 2 + 1 / Real.log 2) *
        Real.log (X : ℝ)) =
        ((Real.log ((q + 1 : ℕ) : ℝ) / Real.log 2 + 2) / Real.log 2) * Real.log (X : ℝ) +
        Real.log (X : ℝ) / Real.log 2 by ring]
  have hsq := pow_le_pow_left₀ (by positivity) hlin 2
  have hcard : (((Finset.Icc 1 X).filter (qCollatzReachesOne q)).card : ℝ) ≤
      ((Nat.log 2 (q * X + 1) + 2 : ℕ) : ℝ) ^ 2 := by
    exact_mod_cast wieferich_reachesOne_card_le_log_sq hw X
  calc (((Finset.Icc 1 X).filter (qCollatzReachesOne q)).card : ℝ)
      ≤ ((Nat.log 2 (q * X + 1) + 2 : ℕ) : ℝ) ^ 2 := hcard
    _ ≤ (K * Real.log (X : ℝ)) ^ 2 := hsq
    _ = K ^ 2 * (Real.log (X : ℝ)) ^ 2 := mul_pow _ _ 2

/-- **Master Franco–Pomerance (1995) Theorem 2 — Density `1` of Strong Crandall Odd Integers**:
asymptotic natural density `1` (`100%`) of odd integers `q ≥ 3` are Strong Crandall numbers whose
`q x + 1` Collatz analogue has an `O((log X)²)` density-`0` basin of `1`! -/
theorem franco_pomerance_strong_crandall_density_one :
    Filter.Tendsto
      (fun X : ℕ =>
        ((((oddIcc3 X).filter HasStrongCrandallBasin).card : ℝ) / ((oddIcc3 X).card : ℝ)))
      Filter.atTop (nhds 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' franco_pomerance_density_one tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 3] with X _
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    have hsub : (oddIcc3 X).filter IsWieferichNumber ⊆ (oddIcc3 X).filter HasStrongCrandallBasin := by
      intro q hq
      simp only [Finset.mem_filter] at hq ⊢
      exact ⟨hq.1, hasStrongCrandallBasin_of_isWieferichNumber hq.2⟩
    exact_mod_cast Finset.card_le_card hsub
  · filter_upwards [eventually_ge_atTop 3] with X hX3
    have hpos : (0 : ℝ) < ((oddIcc3 X).card : ℝ) := by
      have : 1 ≤ (oddIcc3 X).card := le_trans (by omega : 1 ≤ (X - 1) / 2) (card_oddIcc3_ge X hX3)
      exact Nat.cast_pos.mpr this
    rw [div_le_one hpos]
    exact_mod_cast Finset.card_filter_le _ _

/-- **Master Summary — Franco–Pomerance (1995) Theorem 2**:
bundles all 4 unconditional pillars:
1. Compact 13-pair pure-kernel CRT certificate strictly beating `1 / 10` (`> 10.03%`);
2. Kummer–Dedekind complete splitting in `ℚ(2^{1/p})` (`exponent (pureRootInt p) ∣ 2 * p`);
3. Unconditional divergence of `∑ 1 / r` over witness primes `r ≡ 1 [MOD p]` with
   `p ∣ orderOf (2 : ZMod r)` for EVERY odd prime `p`;
4. Exact asymptotic natural density `1` (`100%`) of both Wieferich and Strong Crandall odd integers
   `q ≥ 3` (whose `q x + 1` Collatz analogue has an `O((log X)²)` density-`0` basin of `1`)! -/
theorem franco_pomerance_density_one_master :
    (∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      (1 : ℝ) / 10 <
        ((((oddIcc3 X).filter IsWieferichNumber).card : ℝ) / ((oddIcc3 X).card : ℝ))) ∧
    (∀ p : ℕ, Nat.Prime p → Odd p →
      ¬ Summable (fun r : {r : ℕ // r.Prime ∧ r ≠ 2 ∧ r ≡ 1 [MOD p] ∧ p ∣ orderOf (2 : ZMod r)} =>
        (1 : ℝ) / (r.1 : ℝ))) ∧
    Filter.Tendsto
      (fun X : ℕ =>
        ((((oddIcc3 X).filter IsWieferichNumber).card : ℝ) / ((oddIcc3 X).card : ℝ)))
      Filter.atTop (nhds 1) ∧
    Filter.Tendsto
      (fun X : ℕ =>
        ((((oddIcc3 X).filter HasStrongCrandallBasin).card : ℝ) / ((oddIcc3 X).card : ℝ)))
      Filter.atTop (nhds 1) :=
  ⟨wieferich_odd_lower_density_gt_one_tenth,
   fun _ hp hp_odd => not_summable_one_div_good_witness_primes hp hp_odd,
   franco_pomerance_density_one,
   franco_pomerance_strong_crandall_density_one⟩

end FrancoPomeranceDensityOne

end
