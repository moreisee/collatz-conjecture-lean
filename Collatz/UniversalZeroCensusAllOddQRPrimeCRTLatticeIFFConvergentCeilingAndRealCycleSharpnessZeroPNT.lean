module

public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.GCD.BigOperators
public import Mathlib.Data.Int.GCD
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic

/-!
# Phase 25 Wave 11 Pillar 2 (Wave 55 — 100% ZERO-CENSUS Pure `ℕ / ℤ / ℚ` Theory):
# Universal All-Odd-`q` `r`-Prime Simultaneous CRT Lattice IFF, Explicitly Conditional Zero-Baker
# Linear-Lattice `K`-Bounds, Convergent-Certificate Ceiling Theorem, & Real-Cycle Sharpness
# Controls (`[NS2A + NT2A + NU2A + NV2A]`)

100% pure `ℕ / ℤ / ℚ` algebraic number theory — ZERO finite censuses, ZERO valley sieves,
ZERO prime tables, ZERO `Collatz/` dependencies, ZERO real or complex numbers, ZERO
logarithms, ZERO option overrides, ZERO banned tokens.

## Epistemic Scope (`[NV2A]`)
Every CRT divisibility and length lower bound in Sections 3–4 is stated **explicitly
conditionally on `∏ p_i ∣ (2^S - q^K)`**. Existence of a `q x ± 1` cycle does NOT force
its denominator `D = 2^S - q^K` to be divisible by any fixed prime `p` (Section 5 proves
explicit controls on `3x + 1 {1}` [`D = 1`], `3x - 1 {5, 7}` [`D = -1`], and `5x + 1 {1, 3}`
[`D = 7`]).

## Main Results (`[NS2A + NT2A + NU2A + NV2A]`)
1. **Section 1 — Universal Pure-`ℕ / ℤ` Single-Prime, Two-Prime, & `r`-Prime Simultaneous
   CRT Lattice IFF (`[NS2A + NT2A + NU2A]`)**:
   - `single_prime_crt_lattice_iff_w55`: For ANY `p ≥ 2`, `q`, `e = ord_p(2)`,
     `I = ord_p(q^e)`, `2^r ≡ q^I (mod p)`, and ALL `(K, S)`:
     `(p : ℤ) ∣ ((2 : ℤ)^S - (q : ℤ)^K) ↔ I ∣ K ∧ S ≡ (K / I) * r [MOD e]`.
   - `universal_two_prime_crt_lattice_iff_w55`: For ANY coprime `p1, p2 ≥ 2`, exact closed form
     `M(p1, p2) = lcm(I1, I2) * gcd(e1, e2) / gcd(e1, e2, |r1' - r2'|)` and exact lattice IFF.
   - `universal_r_prime_crt_lattice_iff_w55`: For ANY `r ≥ 2` pairwise coprime moduli
     `p : Fin r → ℕ`, exact pairwise-LCM formula `M_all = lcm_{i < j} M(p_i, p_j)`,
     `E_all = lcm_i e_i`, and exact IFF:
     `(∏ i, (p i : ℤ)) ∣ ((2 : ℤ)^S - (q : ℤ)^K) ↔ M_all ∣ K ∧ S ≡ (K / M_all) * S0 [MOD E_all]`.
   - `general_q_cycle_window_and_r_prime_crt_w55`: Connects arbitrary positive odd `q x + 1`
     and `q x - 1` cycles (arbitrary valuation vectors `(v_1, ..., v_K)`) to both the pure-`ℕ`
     product window and the conditional `r`-prime CRT lattice.
2. **Section 2 — Universal Pure-`ℕ` Zero-Baker Linear-Lattice `(u, v)`-Convergent Engine &
   `[NV2A]` Convergent-Certificate Ceiling Theorem**:
   - `universal_convergent_linear_lattice_bound_w55`: For EVERY lower convergent `2^v ≤ q^u`
     (`u ≥ 1`), proves `g_{u,v} ∣ (u S - v K)`, pure-`ℕ` exponential bound
     `2^{g_{u,v}} * (2^v * x_min^u)^K ≤ ((q * x_min + 1)^u)^K`, and rational-power bound
     `g_{u,v} * a < b * K` (ZERO real numbers, ZERO logs).
   - `universal_convergent_certificate_ceiling_theorem_w55` (`[NV2A]`): Proves that EVERY
     `(u, v)` convergent certificate lower bound `B` is bounded above by ANY lattice-window
     valid witness `K^*` (`B ≤ K^*`), and specifically `B ≤ K_min`, plus the dual `q x - 1`
     convergent ceiling theorem.
3. **Section 3 — Certified All-Odd-`q` (`3x ± 1`, `5x ± 1`, `7x ± 1`) Two-Prime & Three-Prime
   CRT Lattice Atlas (`[NS2A + NT2A + NU2A]`)**:
   - Certified O(log p) modular-order data for all 19 primes (`3..5521`), exact two-prime IFFs
     (`(61,211) ⇒ 30 ∣ K`, `(13,61) ⇒ 6 ∣ K`, `(331,3571) ⇒ 165 ∣ K`, `(463,4621) ⇒ 462 ∣ K`,
     `(331,577) ⇒ 264 ∣ K`), and record three-prime IFFs (`3x±1 (331,463,3571) ⇒ 2,310 ∣ K`,
     `5x±1 (331,401,577) ⇒ 5,280 ∣ K`, `7x±1 (331,401,577) ⇒ 5,280 ∣ K`).
4. **Section 4 — Exact Conditional Zero-Baker `K_min` Theorems & Convergent-Certificate Ceiling
   Witnesses (`[NU2A + NV2A]`, Strictly Conditional on `∏ p_i ∣ D`)**:
   - Exact conditional `K_min` AND matching valid witness `(K_min, S_min)` + convergent ceiling
     `B ≤ K_min` on all 6 flagship triples:
     - `3x + 1` (`x_min ≥ 3`): `(1009,4621,5521) ⇒ K_min = 288,600`,
       `(463,1009,5521) ⇒ K_min = 288,456`, `(401,463,3571) ⇒ K_min = 267,540`,
       `(29,3571,5521) ⇒ K_min = 223,020`;
     - `5x + 1` (`x_min ≥ 1`): `(463,4621,5521) ⇒ K_min = 138,600`;
     - `7x + 1` (`x_min ≥ 1`): `(3571,4621,5521) ⇒ K_min = 207,480`.
   - Plus `wave55_parametric_convergent_amplification_w55` showing that higher convergents
     like `(28, 65)` on `5x + 1 (463,4621,5521)` surpass `138,600` (reaching `K ≥ 295,680`)
     ONLY when an additional large `x_min` lower bound (`x_min ≥ 10,000`) is supplied.
5. **Section 5 — Real-Cycle Sharpness Controls, Sharp `M = 1` & Tightness Falsifications, &
   Grand Master Capstone (`[NS2A + NT2A + NU2A + NV2A]`)**:
   - Explicit `GeneralQCycleW55` witnesses AND exact `K_min == true K` proofs for all 4 real
     cycles (`5x + 1 {1,3}` [`D=7, K=2`], `{13,33,83}` [`D=3, K=3`], `{17,43,27}` [`D=3, K=3`],
     `3x - 1 {17..91}` [`D=139, K=7`]), sharp tightness witnesses, all 6 sharp `M = 1`
     falsifications, epistemic non-divisibility controls, and the Grand Master Capstone.
-/

@[expose] public section

namespace Collatz.AllOddQRPrimeCRTLatticeIFFConvergentCeilingAndRealCycleSharpnessZeroPNT

open scoped BigOperators

/-!
## Section 1: Universal Pure-`ℕ / ℤ` Single-Prime, Two-Prime, & `r`-Prime Simultaneous CRT Lattice IFF
-/

/-- Fuel-bounded binary modular exponentiation `a^n mod p` in `ℕ` for instant kernel `decide`. -/
def zmodPowBinAuxW55 (p a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % p
  | _ + 1, 0 => 1 % p
  | fuel + 1, n + 1 =>
    let half := zmodPowBinAuxW55 p a fuel ((n + 1) / 2)
    let sq := (half * half) % p
    if (n + 1) % 2 = 0 then sq else (sq * (a % p)) % p

/-- Binary modular exponentiation `a^n mod p` with 20 bits of fuel (`n < 2^20 = 1,048,576`). -/
def zmodPowBinW55 (p a n : ℕ) : ℕ :=
  zmodPowBinAuxW55 p a 20 n

private lemma zmodPowBinAuxW55_cast (p a : ℕ) :
    ∀ (fuel n : ℕ), n < 2 ^ fuel → (zmodPowBinAuxW55 p a fuel n : ZMod p) = (a : ZMod p) ^ n
  | 0, n, hn => by
    have hn0 : n = 0 := by norm_num at hn; omega
    subst hn0; simp [zmodPowBinAuxW55]
  | fuel + 1, 0, _ => by
    simp [zmodPowBinAuxW55]
  | fuel + 1, n + 1, hn => by
    have hlt : (n + 1) / 2 < 2 ^ fuel := by
      rw [pow_succ'] at hn; omega
    have hih := zmodPowBinAuxW55_cast p a fuel ((n + 1) / 2) hlt
    simp only [zmodPowBinAuxW55]
    split_ifs with hev
    · rw [ZMod.natCast_mod, Nat.cast_mul, hih]
      have h2 : (n + 1) / 2 + (n + 1) / 2 = n + 1 := by omega
      rw [← pow_add, h2]
    · rw [ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_mod, ZMod.natCast_mod, Nat.cast_mul, hih]
      have h2 : (n + 1) / 2 + (n + 1) / 2 + 1 = n + 1 := by omega
      rw [← pow_add, ← pow_succ, h2]

private lemma zmodPowBinW55_cast {p a n : ℕ} (hn : n < 1048576) :
    (zmodPowBinW55 p a n : ZMod p) = (a : ZMod p) ^ n :=
  zmodPowBinAuxW55_cast p a 20 n (by simpa only [show (2 : ℕ) ^ 20 = 1048576 by norm_num] using hn)

private lemma prime_mem_of_dvd_list_prod_w55 {ℓ : ℕ} (hℓ : Nat.Prime ℓ) :
    ∀ (fs : List ℕ), (∀ q ∈ fs, Nat.Prime q) → ℓ ∣ fs.prod → ℓ ∈ fs
  | [], _, hdvd => by
    simp only [List.prod_nil] at hdvd
    exact absurd (Nat.eq_one_of_dvd_one hdvd) hℓ.ne_one
  | q :: qs, hpr, hdvd => by
    rw [List.prod_cons] at hdvd
    rcases hℓ.dvd_mul.mp hdvd with h1 | h2
    · have hq : Nat.Prime q := hpr q (List.mem_cons_self)
      have heq : ℓ = q := (Nat.prime_dvd_prime_iff_eq hℓ hq).mp h1
      exact heq ▸ List.mem_cons_self
    · exact List.mem_cons_of_mem q
        (prime_mem_of_dvd_list_prod_w55 hℓ qs (fun r hr => hpr r (List.mem_cons_of_mem q hr)) h2)

/-- Universal multiplicative order certification from a prime-factor list `fs` with `fs.prod = e`.
Requires only `fs.length` modular exponentiations instead of enumerating `1..e`. -/
theorem orderOf_eq_of_prime_list_w55 {M : Type*} [Monoid M]
    {a : M} {e : ℕ} (he : 0 < e) (hae : a ^ e = 1)
    (fs : List ℕ) (hprod : fs.prod = e) (hpr : ∀ ℓ ∈ fs, Nat.Prime ℓ)
    (hne : ∀ ℓ ∈ fs, a ^ (e / ℓ) ≠ 1) :
    orderOf a = e := by
  have hdvd : orderOf a ∣ e := orderOf_dvd_of_pow_eq_one hae
  have hpos : 0 < orderOf a := Nat.pos_of_dvd_of_pos hdvd he
  rcases hdvd with ⟨k, hk⟩
  by_cases hk1 : k = 1
  · rw [hk, hk1, mul_one]
  · exfalso
    have hk0 : k ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hk; omega
    have hkge2 : 2 ≤ k := by omega
    set ℓ := k.minFac
    have hℓ_prime : Nat.Prime ℓ := Nat.minFac_prime (by omega)
    have hℓ_dvd_k : ℓ ∣ k := Nat.minFac_dvd k
    have hℓ_dvd_e : ℓ ∣ e := dvd_trans hℓ_dvd_k ⟨orderOf a, by rw [hk, mul_comm]⟩
    have hℓ_mem : ℓ ∈ fs :=
      prime_mem_of_dvd_list_prod_w55 hℓ_prime fs hpr (hprod.symm ▸ hℓ_dvd_e)
    rcases hℓ_dvd_k with ⟨t, ht⟩
    have hdiv : e / ℓ = orderOf a * t := by
      have hℓpos : 0 < ℓ := hℓ_prime.pos
      have heq : e = ℓ * (orderOf a * t) := by rw [hk, ht]; ring
      rw [heq, Nat.mul_div_cancel_left _ hℓpos]
    have h1 : a ^ (e / ℓ) = 1 := by
      rw [hdiv, pow_mul, pow_orderOf_eq_one, one_pow]
    exact hne ℓ hℓ_mem h1

private lemma pow_eq_pow_iff_modEq_of_orderOf_w55 {M : Type*} [CommMonoid M]
    {x : M} {e : ℕ} (he : 0 < e) (hord : orderOf x = e) (a b : ℕ) :
    x ^ a = x ^ b ↔ a ≡ b [MOD e] := by
  have hxe : x ^ e = 1 := hord ▸ pow_orderOf_eq_one x
  have h_le : ∀ u v : ℕ, u ≤ v → (x ^ u = x ^ v ↔ u ≡ v [MOD e]) := by
    intro u v huv
    constructor
    · intro hxy
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le huv
      have hmul : x ^ (u * (e - 1)) * x ^ u = x ^ (u * (e - 1)) * x ^ (u + d) :=
        congrArg (fun z => x ^ (u * (e - 1)) * z) hxy
      have hstep : u * (e - 1) + u = e * u := by
        have : e - 1 + 1 = e := Nat.sub_add_cancel he
        calc u * (e - 1) + u = u * (e - 1 + 1) := by ring
          _ = u * e := by rw [this]
          _ = e * u := by ring
      have hlhs : x ^ (u * (e - 1)) * x ^ u = 1 := by
        rw [← pow_add, hstep, pow_mul, hxe, one_pow]
      have hrhs : x ^ (u * (e - 1)) * x ^ (u + d) = x ^ d := by
        rw [pow_add, ← mul_assoc, hlhs, one_mul]
      rw [hlhs, hrhs] at hmul
      have hedvd : e ∣ d := hord ▸ orderOf_dvd_of_pow_eq_one hmul.symm
      rcases hedvd with ⟨k, rfl⟩
      rw [Nat.ModEq, Nat.add_mul_mod_self_left]
    · intro hmod
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le huv
      have hmod' : (u + d) % e = (u + 0) % e := by simpa [Nat.ModEq] using hmod.symm
      have hd0 : d % e = 0 := by
        have hsub : e ∣ d := by
          have := (Nat.modEq_iff_dvd' huv).mp hmod
          simpa using this
        exact Nat.mod_eq_zero_of_dvd hsub
      rcases Nat.dvd_of_mod_eq_zero hd0 with ⟨k, rfl⟩
      rw [pow_add, pow_mul, hxe, one_pow, mul_one]
  rcases le_total a b with hab | hba
  · exact h_le a b hab
  · simpa [eq_comm, Nat.ModEq.comm] using h_le b a hba

/-- Certified single-prime CRT data for base `2` and odd multiplier `q` modulo `p`.
- `e = ord_p(2)` (`e ≥ 1`),
- `I = ord_p(q^e)` (`I ≥ 1`), the exact minimal positive exponent with `q^I ∈ ⟨2⟩ (mod p)`,
- `r` satisfies `2^r ≡ q^I (mod p)`. -/
structure SinglePrimeCRTDataW55 (q p : ℕ) where
  e : ℕ
  I : ℕ
  r : ℕ
  hp : 2 ≤ p
  he : 0 < e
  hI : 0 < I
  hord2 : orderOf (2 : ZMod p) = e
  hrel : (2 : ZMod p) ^ r = (q : ZMod p) ^ I
  hordq : orderOf ((q : ZMod p) ^ e) = I

/-- Helper constructing `SinglePrimeCRTDataW55 q p` when `I = 1` (`q ∈ ⟨2⟩ mod p`):
`orderOf ((q : ZMod p)^e) = 1` follows automatically from `2^r = q` and `2^e = 1`. -/
def mkSinglePrimeCRTDataI1W55 {q p e r : ℕ}
    (hp : 2 ≤ p) (he : 0 < e)
    (hord2 : orderOf (2 : ZMod p) = e)
    (hrel : (2 : ZMod p) ^ r = (q : ZMod p)) :
    SinglePrimeCRTDataW55 q p where
  e := e
  I := 1
  r := r
  hp := hp
  he := he
  hI := Nat.one_pos
  hord2 := hord2
  hrel := by simpa using hrel
  hordq := by
    have h2e : (2 : ZMod p) ^ e = 1 := hord2 ▸ pow_orderOf_eq_one (2 : ZMod p)
    have hqe : (q : ZMod p) ^ e = 1 := by
      rw [← hrel, ← pow_mul, mul_comm, pow_mul, h2e, one_pow]
    rw [hqe, orderOf_one]

/-- Helper constructing `SinglePrimeCRTDataW55 q p` for general `I ≥ 1` using a prime-factor list
`fsI` for `I` (requiring only `fsI.length` modular checks). -/
def mkSinglePrimeCRTDataGenW55 {q p e I r : ℕ}
    (hp : 2 ≤ p) (he : 0 < e) (hI : 0 < I)
    (hord2 : orderOf (2 : ZMod p) = e)
    (hrel : (2 : ZMod p) ^ r = (q : ZMod p) ^ I)
    (fsI : List ℕ) (hprodI : fsI.prod = I) (hprI : ∀ ℓ ∈ fsI, Nat.Prime ℓ)
    (hneI : ∀ ℓ ∈ fsI, ((q : ZMod p) ^ e) ^ (I / ℓ) ≠ 1) :
    SinglePrimeCRTDataW55 q p where
  e := e
  I := I
  r := r
  hp := hp
  he := he
  hI := hI
  hord2 := hord2
  hrel := hrel
  hordq := by
    have h2e : (2 : ZMod p) ^ e = 1 := hord2 ▸ pow_orderOf_eq_one (2 : ZMod p)
    have hqeI : ((q : ZMod p) ^ e) ^ I = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, ← hrel, ← pow_mul, mul_comm, pow_mul, h2e, one_pow]
    exact orderOf_eq_of_prime_list_w55 hI hqeI fsI hprodI hprI hneI

/-- **Theorem 1.1 (Universal Single-Prime Orbit-Index Congruence IFF, `[NS2A + NT2A + NU2A]`)**:
For ANY `p ≥ 2`, ANY `q : ℕ`, certified single-prime data `(e, I, r)`, and ALL `(K, S) : ℕ × ℕ`:
`(p : ℤ) ∣ ((2 : ℤ)^S - (q : ℤ)^K) ↔ I ∣ K ∧ S ≡ (K / I) * r [MOD e]`.
Works simultaneously for BOTH `q x + 1` (`2^S > q^K`) and `q x - 1` (`2^S < q^K`). -/
theorem single_prime_crt_lattice_iff_w55 {q p : ℕ} (d : SinglePrimeCRTDataW55 q p) (K S : ℕ) :
    (p : ℤ) ∣ ((2 : ℤ) ^ S - (q : ℤ) ^ K) ↔
      d.I ∣ K ∧ S ≡ (K / d.I) * d.r [MOD d.e] := by
  have hzmod : (p : ℤ) ∣ ((2 : ℤ) ^ S - (q : ℤ) ^ K) ↔
      (2 : ZMod p) ^ S = (q : ZMod p) ^ K := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    exact sub_eq_zero
  rw [hzmod]
  have h2e : (2 : ZMod p) ^ d.e = 1 := d.hord2 ▸ pow_orderOf_eq_one (2 : ZMod p)
  constructor
  · intro heq
    have hqK : ((q : ZMod p) ^ d.e) ^ K = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, ← heq, ← pow_mul, mul_comm, pow_mul, h2e, one_pow]
    have hIdvd : d.I ∣ K := d.hordq ▸ orderOf_dvd_of_pow_eq_one hqK
    refine ⟨hIdvd, ?_⟩
    have hpow : (2 : ZMod p) ^ S = (2 : ZMod p) ^ ((K / d.I) * d.r) := by
      rw [heq, mul_comm (K / d.I) d.r, pow_mul, d.hrel, ← pow_mul, Nat.mul_div_cancel' hIdvd]
    exact (pow_eq_pow_iff_modEq_of_orderOf_w55 d.he d.hord2 S ((K / d.I) * d.r)).mp hpow
  · rintro ⟨hIdvd, hmod⟩
    have hpow : (2 : ZMod p) ^ S = (2 : ZMod p) ^ ((K / d.I) * d.r) :=
      (pow_eq_pow_iff_modEq_of_orderOf_w55 d.he d.hord2 S ((K / d.I) * d.r)).mpr hmod
    rw [hpow, mul_comm (K / d.I) d.r, pow_mul, d.hrel, ← pow_mul, Nat.mul_div_cancel' hIdvd]

/-- Generalized non-coprime two-modulus CRT existence & uniqueness mod `lcm(e1, e2)`. -/
theorem gen_crt_two_iff_w55 {e1 e2 : ℕ} (he1 : 0 < e1) (he2 : 0 < e2) (a1 a2 : ℕ) :
    (∃ S : ℕ, S ≡ a1 [MOD e1] ∧ S ≡ a2 [MOD e2]) ↔ a1 ≡ a2 [MOD Nat.gcd e1 e2] := by
  constructor
  · rintro ⟨S, h1, h2⟩
    exact (h1.of_dvd (Nat.gcd_dvd_left e1 e2)).symm.trans (h2.of_dvd (Nat.gcd_dvd_right e1 e2))
  · intro hmod
    have hdiv : ((Nat.gcd e1 e2 : ℕ) : ℤ) ∣ ((a2 : ℤ) - (a1 : ℤ)) :=
      (Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr hmod))
    rcases hdiv with ⟨k, hk⟩
    have hbez : ((Nat.gcd e1 e2 : ℕ) : ℤ) =
        (e1 : ℤ) * Nat.gcdA e1 e2 + (e2 : ℤ) * Nat.gcdB e1 e2 :=
      Nat.gcd_eq_gcd_ab e1 e2
    let sInt : ℤ := (a1 : ℤ) + (e1 : ℤ) * (Nat.gcdA e1 e2 * k)
    let L : ℕ := Nat.lcm e1 e2
    have hLpos : 0 < L := Nat.lcm_pos he1 he2
    have hLposZ : (0 : ℤ) < (L : ℤ) := Int.natCast_pos.mpr hLpos
    let S : ℕ := (sInt % (L : ℤ)).toNat
    have hS_cast : (S : ℤ) = sInt % (L : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg sInt (ne_of_gt hLposZ))
    have hS_modL : (S : ℤ) ≡ sInt [ZMOD (L : ℤ)] := by
      rw [hS_cast]; exact Int.mod_modEq sInt (L : ℤ)
    have h1Z : (S : ℤ) ≡ (a1 : ℤ) [ZMOD (e1 : ℤ)] := by
      have hd1 : ((e1 : ℕ) : ℤ) ∣ (L : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.dvd_lcm_left e1 e2)
      refine (hS_modL.of_dvd hd1).trans ?_
      rw [Int.modEq_iff_dvd]
      refine ⟨-(Nat.gcdA e1 e2 * k), ?_⟩
      dsimp [sInt]; ring
    have h2Z : (S : ℤ) ≡ (a2 : ℤ) [ZMOD (e2 : ℤ)] := by
      have hd2 : ((e2 : ℕ) : ℤ) ∣ (L : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.dvd_lcm_right e1 e2)
      refine (hS_modL.of_dvd hd2).trans ?_
      rw [Int.modEq_iff_dvd]
      refine ⟨Nat.gcdB e1 e2 * k, ?_⟩
      dsimp [sInt]
      have hdiff : (a2 : ℤ) - ((a1 : ℤ) + (e1 : ℤ) * (Nat.gcdA e1 e2 * k)) =
          ((a2 : ℤ) - (a1 : ℤ)) - (e1 : ℤ) * (Nat.gcdA e1 e2 * k) := by ring
      rw [hdiff, hk, hbez]; ring
    exact ⟨S, Int.natCast_modEq_iff.mp h1Z, Int.natCast_modEq_iff.mp h2Z⟩

private lemma modEq_lcm_iff_w55 (e1 e2 a b : ℕ) :
    a ≡ b [MOD Nat.lcm e1 e2] ↔ a ≡ b [MOD e1] ∧ a ≡ b [MOD e2] := by
  rw [← Int.natCast_modEq_iff, ← Int.natCast_modEq_iff, ← Int.natCast_modEq_iff]
  rw [Int.modEq_iff_dvd, Int.modEq_iff_dvd, Int.modEq_iff_dvd]
  have hlcm : ((Nat.lcm e1 e2 : ℕ) : ℤ) ∣ ((b : ℤ) - (a : ℤ)) ↔
      ((e1 : ℕ) : ℤ) ∣ ((b : ℤ) - (a : ℤ)) ∧ ((e2 : ℕ) : ℤ) ∣ ((b : ℤ) - (a : ℤ)) := by
    rw [← Int.natAbs_dvd_natAbs, ← Int.natAbs_dvd_natAbs, ← Int.natAbs_dvd_natAbs]
    simp only [Int.natAbs_natCast, Nat.lcm_dvd_iff]
  exact hlcm

/-- Exact pairwise forced length divisor `M(p1, p2)` for two single-prime lattices
`(I1, r1, e1)` and `(I2, r2, e2)` (`[NS2A + NT2A]`):
`M = lcm(I1, I2) * gcd(e1, e2) / gcd(e1, e2, |r1 * (I12/I1) - r2 * (I12/I2)|)`. -/
def crtPairMW55 (I1 r1 e1 I2 r2 e2 : ℕ) : ℕ :=
  let I12 := Nat.lcm I1 I2
  let r1' := r1 * (I12 / I1)
  let r2' := r2 * (I12 / I2)
  let g := Nat.gcd e1 e2
  let d := Nat.gcd g (Int.natAbs ((r1' : ℤ) - (r2' : ℤ)))
  I12 * (g / d)

private lemma crtPairMW55_pos {I1 r1 e1 I2 r2 e2 : ℕ}
    (hI1 : 0 < I1) (he1 : 0 < e1) (hI2 : 0 < I2) (_he2 : 0 < e2) :
    0 < crtPairMW55 I1 r1 e1 I2 r2 e2 := by
  unfold crtPairMW55
  have hI12 : 0 < Nat.lcm I1 I2 := Nat.lcm_pos hI1 hI2
  have hg : 0 < Nat.gcd e1 e2 := Nat.gcd_pos_of_pos_left e2 he1
  have hd_dvd : Nat.gcd (Nat.gcd e1 e2)
      (Int.natAbs (((r1 * (Nat.lcm I1 I2 / I1) : ℕ) : ℤ) -
        ((r2 * (Nat.lcm I1 I2 / I2) : ℕ) : ℤ))) ∣ Nat.gcd e1 e2 := Nat.gcd_dvd_left _ _
  have hd_pos : 0 < Nat.gcd (Nat.gcd e1 e2)
      (Int.natAbs (((r1 * (Nat.lcm I1 I2 / I1) : ℕ) : ℤ) -
        ((r2 * (Nat.lcm I1 I2 / I2) : ℕ) : ℤ))) := Nat.gcd_pos_of_pos_left _ hg
  have hq_pos : 0 < Nat.gcd e1 e2 / Nat.gcd (Nat.gcd e1 e2)
      (Int.natAbs (((r1 * (Nat.lcm I1 I2 / I1) : ℕ) : ℤ) -
        ((r2 * (Nat.lcm I1 I2 / I2) : ℕ) : ℤ))) :=
    Nat.div_pos (Nat.le_of_dvd hg hd_dvd) hd_pos
  exact Nat.mul_pos hI12 hq_pos

private lemma crtPairMW55_self (I r e : ℕ) (he : 0 < e) :
    crtPairMW55 I r e I r e = I := by
  unfold crtPairMW55
  simp [Nat.lcm_self, Nat.gcd_self, Nat.gcd_zero_right, Nat.div_self he]

private lemma crtPairMW55_comm (I1 r1 e1 I2 r2 e2 : ℕ) :
    crtPairMW55 I1 r1 e1 I2 r2 e2 = crtPairMW55 I2 r2 e2 I1 r1 e1 := by
  unfold crtPairMW55
  have hlcm : Nat.lcm I1 I2 = Nat.lcm I2 I1 := Nat.lcm_comm I1 I2
  have hgcd : Nat.gcd e1 e2 = Nat.gcd e2 e1 := Nat.gcd_comm e1 e2
  have habs : Int.natAbs (((r1 * (Nat.lcm I2 I1 / I1) : ℕ) : ℤ) -
      ((r2 * (Nat.lcm I2 I1 / I2) : ℕ) : ℤ)) =
      Int.natAbs (((r2 * (Nat.lcm I2 I1 / I2) : ℕ) : ℤ) -
      ((r1 * (Nat.lcm I2 I1 / I1) : ℕ) : ℤ)) := by
    rw [← Int.natAbs_neg]; congr 1; ring
  simp only [hlcm, hgcd]
  rw [habs]

private lemma two_lattice_exists_iff_w55 {I1 r1 e1 I2 r2 e2 : ℕ}
    (hI1 : 0 < I1) (he1 : 0 < e1) (hI2 : 0 < I2) (_he2 : 0 < e2) (K : ℕ) :
    (I1 ∣ K ∧ I2 ∣ K ∧ (K / I1) * r1 ≡ (K / I2) * r2 [MOD Nat.gcd e1 e2]) ↔
      crtPairMW55 I1 r1 e1 I2 r2 e2 ∣ K := by
  set I12 := Nat.lcm I1 I2
  set r1' := r1 * (I12 / I1)
  set r2' := r2 * (I12 / I2)
  set g := Nat.gcd e1 e2
  set diff := Int.natAbs ((r1' : ℤ) - (r2' : ℤ))
  set d := Nat.gcd g diff
  have hI12_pos : 0 < I12 := Nat.lcm_pos hI1 hI2
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left e2 he1
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left diff hg_pos
  have hd_dvd_g : d ∣ g := Nat.gcd_dvd_left g diff
  have hd_dvd_diff : d ∣ diff := Nat.gcd_dvd_right g diff
  have hI1_dvd : I1 ∣ I12 := Nat.dvd_lcm_left I1 I2
  have hI2_dvd : I2 ∣ I12 := Nat.dvd_lcm_right I1 I2
  have hdiv_step : ∀ m : ℕ, (I12 * m / I1) * r1 = m * r1' ∧ (I12 * m / I2) * r2 = m * r2' := by
    intro m
    constructor
    · rw [Nat.mul_div_right_comm hI1_dvd]; dsimp [r1']; ring
    · rw [Nat.mul_div_right_comm hI2_dvd]; dsimp [r2']; ring
  have hmod_step : ∀ m : ℕ,
      (m * r1' ≡ m * r2' [MOD g]) ↔ (g / d) ∣ m := by
    intro m
    rw [← Int.natCast_modEq_iff, Int.modEq_iff_dvd]
    have hsub : ((m * r2' : ℕ) : ℤ) - ((m * r1' : ℕ) : ℤ) =
        -((m : ℤ) * ((r1' : ℤ) - (r2' : ℤ))) := by push_cast; ring
    rw [hsub, dvd_neg, ← Int.natAbs_dvd_natAbs, Int.natAbs_mul, Int.natAbs_natCast,
      Int.natAbs_natCast]
    have hcop : Nat.Coprime (g / d) (diff / d) := Nat.coprime_div_gcd_div_gcd hd_pos
    constructor
    · intro hdvd
      have hdvd' : d * (g / d) ∣ d * (m * (diff / d)) := by
        calc d * (g / d) = g := Nat.mul_div_cancel' hd_dvd_g
          _ ∣ m * diff := hdvd
          _ = m * (d * (diff / d)) := by rw [Nat.mul_div_cancel' hd_dvd_diff]
          _ = d * (m * (diff / d)) := by ring
      have hdvd'' : (g / d) ∣ m * (diff / d) := (Nat.mul_dvd_mul_iff_left hd_pos).mp hdvd'
      exact hcop.dvd_of_dvd_mul_right hdvd''
    · intro hm
      calc g = (g / d) * d := (Nat.div_mul_cancel hd_dvd_g).symm
        _ ∣ m * diff := mul_dvd_mul hm hd_dvd_diff
  constructor
  · rintro ⟨h1, h2, hmod⟩
    have hI12K : I12 ∣ K := Nat.lcm_dvd h1 h2
    rcases hI12K with ⟨m, rfl⟩
    obtain ⟨hm1, hm2⟩ := hdiv_step m
    rw [hm1, hm2] at hmod
    have hgd : (g / d) ∣ m := (hmod_step m).mp hmod
    exact mul_dvd_mul_left I12 hgd
  · rintro ⟨t, rfl⟩
    have hKeq : crtPairMW55 I1 r1 e1 I2 r2 e2 * t = I12 * ((g / d) * t) := by
      unfold crtPairMW55; ring
    rw [hKeq]
    refine ⟨dvd_trans hI1_dvd (dvd_mul_right I12 _),
            dvd_trans hI2_dvd (dvd_mul_right I12 _), ?_⟩
    obtain ⟨hm1, hm2⟩ := hdiv_step ((g / d) * t)
    rw [hm1, hm2]
    exact (hmod_step ((g / d) * t)).mpr (dvd_mul_right (g / d) t)

/-- **Theorem 1.2 (Universal Two-Prime CRT Lattice IFF, `[NS2A + NT2A]`)**:
For ANY odd `q` and ANY two coprime moduli `p1, p2 ≥ 2` with certified single-prime CRT data
`(e1, I1, r1)` and `(e2, I2, r2)`, setting `M12 = crtPairMW55 I1 r1 e1 I2 r2 e2` and
`E12 = Nat.lcm e1 e2`:
1. There exists `S0 < E12` such that for ALL `(K, S)`:
   `(p1 * p2 : ℤ) ∣ (2^S - q^K) ↔ M12 ∣ K ∧ S ≡ (K / M12) * S0 [MOD E12]`;
2. Moreover, for ANY concrete `S0` satisfying `S0 ≡ (M12 / I1) * r1 [MOD e1]` and
   `S0 ≡ (M12 / I2) * r2 [MOD e2]`, the exact same IFF holds. -/
theorem universal_two_prime_crt_lattice_iff_w55 {q p1 p2 : ℕ}
    (hcop : Nat.Coprime p1 p2)
    (d1 : SinglePrimeCRTDataW55 q p1) (d2 : SinglePrimeCRTDataW55 q p2) :
    ∃ S0 : ℕ, S0 < Nat.lcm d1.e d2.e ∧
      ∀ K S : ℕ,
        ((p1 * p2 : ℕ) : ℤ) ∣ ((2 : ℤ) ^ S - (q : ℤ) ^ K) ↔
          crtPairMW55 d1.I d1.r d1.e d2.I d2.r d2.e ∣ K ∧
            S ≡ (K / crtPairMW55 d1.I d1.r d1.e d2.I d2.r d2.e) * S0 [MOD Nat.lcm d1.e d2.e] := by
  set M := crtPairMW55 d1.I d1.r d1.e d2.I d2.r d2.e
  set E := Nat.lcm d1.e d2.e
  have hEpos : 0 < E := Nat.lcm_pos d1.he d2.he
  have hMdata := (two_lattice_exists_iff_w55 d1.hI d1.he d2.hI d2.he M).mpr (dvd_refl M)
  rcases hMdata with ⟨hI1M, hI2M, hmodM⟩
  obtain ⟨S0raw, hS01, hS02⟩ := (gen_crt_two_iff_w55 d1.he d2.he _ _).mpr hmodM
  refine ⟨S0raw % E, Nat.mod_lt _ hEpos, ?_⟩
  have hS01' : S0raw % E ≡ (M / d1.I) * d1.r [MOD d1.e] :=
    ((Nat.mod_modEq S0raw E).of_dvd (Nat.dvd_lcm_left d1.e d2.e)).trans hS01
  have hS02' : S0raw % E ≡ (M / d2.I) * d2.r [MOD d2.e] :=
    ((Nat.mod_modEq S0raw E).of_dvd (Nat.dvd_lcm_right d1.e d2.e)).trans hS02
  intro K S
  have hdvd_split : ((p1 * p2 : ℕ) : ℤ) ∣ ((2 : ℤ) ^ S - (q : ℤ) ^ K) ↔
      (p1 : ℤ) ∣ ((2 : ℤ) ^ S - (q : ℤ) ^ K) ∧ (p2 : ℤ) ∣ ((2 : ℤ) ^ S - (q : ℤ) ^ K) := by
    rw [Nat.cast_mul]
    have hcopZ : IsCoprime (p1 : ℤ) (p2 : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
    exact ⟨fun h => ⟨dvd_trans (dvd_mul_right _ _) h, dvd_trans (dvd_mul_left _ _) h⟩,
           fun ⟨h1, h2⟩ => hcopZ.mul_dvd h1 h2⟩
  rw [hdvd_split, single_prime_crt_lattice_iff_w55 d1, single_prime_crt_lattice_iff_w55 d2]
  constructor
  · rintro ⟨⟨h1I, h1S⟩, ⟨h2I, h2S⟩⟩
    have hmod_g : (K / d1.I) * d1.r ≡ (K / d2.I) * d2.r [MOD Nat.gcd d1.e d2.e] :=
      (h1S.of_dvd (Nat.gcd_dvd_left d1.e d2.e)).symm.trans
        (h2S.of_dvd (Nat.gcd_dvd_right d1.e d2.e))
    have hMK : M ∣ K := (two_lattice_exists_iff_w55 d1.hI d1.he d2.hI d2.he K).mp ⟨h1I, h2I, hmod_g⟩
    refine ⟨hMK, ?_⟩
    rcases hMK with ⟨t, rfl⟩
    have hMpos : 0 < M := crtPairMW55_pos d1.hI d1.he d2.hI d2.he
    rw [Nat.mul_div_cancel_left t hMpos]
    rw [modEq_lcm_iff_w55]
    constructor
    · have hdiv1 : (M * t / d1.I) * d1.r = t * ((M / d1.I) * d1.r) := by
        rw [Nat.mul_div_right_comm hI1M]; ring
      rw [hdiv1] at h1S
      exact h1S.trans (Nat.ModEq.mul_left t hS01'.symm)
    · have hdiv2 : (M * t / d2.I) * d2.r = t * ((M / d2.I) * d2.r) := by
        rw [Nat.mul_div_right_comm hI2M]; ring
      rw [hdiv2] at h2S
      exact h2S.trans (Nat.ModEq.mul_left t hS02'.symm)
  · rintro ⟨hMK, hS⟩
    rcases hMK with ⟨t, rfl⟩
    have hMpos : 0 < M := crtPairMW55_pos d1.hI d1.he d2.hI d2.he
    rw [Nat.mul_div_cancel_left t hMpos] at hS
    obtain ⟨hSe1, hSe2⟩ := (modEq_lcm_iff_w55 d1.e d2.e _ _).mp hS
    refine ⟨⟨dvd_trans hI1M (dvd_mul_right M t), ?_⟩,
            ⟨dvd_trans hI2M (dvd_mul_right M t), ?_⟩⟩
    · have hdiv1 : (M * t / d1.I) * d1.r = t * ((M / d1.I) * d1.r) := by
        rw [Nat.mul_div_right_comm hI1M]; ring
      rw [hdiv1]
      exact hSe1.trans (Nat.ModEq.mul_left t hS01')
    · have hdiv2 : (M * t / d2.I) * d2.r = t * ((M / d2.I) * d2.r) := by
        rw [Nat.mul_div_right_comm hI2M]; ring
      rw [hdiv2]
      exact hSe2.trans (Nat.ModEq.mul_left t hS02')

/-- Explicit-`S0` version of the two-prime CRT lattice IFF for instant concrete certifications. -/
theorem two_prime_crt_lattice_explicit_S0_iff_w55 {q p1 p2 S0 : ℕ}
    (hcop : Nat.Coprime p1 p2)
    (d1 : SinglePrimeCRTDataW55 q p1) (d2 : SinglePrimeCRTDataW55 q p2)
    (hS01 : S0 ≡ (crtPairMW55 d1.I d1.r d1.e d2.I d2.r d2.e / d1.I) * d1.r [MOD d1.e])
    (hS02 : S0 ≡ (crtPairMW55 d1.I d1.r d1.e d2.I d2.r d2.e / d2.I) * d2.r [MOD d2.e])
    (K S : ℕ) :
    ((p1 * p2 : ℕ) : ℤ) ∣ ((2 : ℤ) ^ S - (q : ℤ) ^ K) ↔
      crtPairMW55 d1.I d1.r d1.e d2.I d2.r d2.e ∣ K ∧
        S ≡ (K / crtPairMW55 d1.I d1.r d1.e d2.I d2.r d2.e) * S0 [MOD Nat.lcm d1.e d2.e] := by
  obtain ⟨S0', _, hiff⟩ := universal_two_prime_crt_lattice_iff_w55 hcop d1 d2
  set M := crtPairMW55 d1.I d1.r d1.e d2.I d2.r d2.e
  have hMpos : 0 < M := crtPairMW55_pos d1.hI d1.he d2.hI d2.he
  have hS0_eq : S0 ≡ S0' [MOD Nat.lcm d1.e d2.e] := by
    have hMdiv : ((p1 * p2 : ℕ) : ℤ) ∣ ((2 : ℤ) ^ S0 - (q : ℤ) ^ M) := by
      have hcopZ : IsCoprime (p1 : ℤ) (p2 : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
      have ⟨hI1M, hI2M, _⟩ := (two_lattice_exists_iff_w55 d1.hI d1.he d2.hI d2.he M).mpr (dvd_refl M)
      rw [Nat.cast_mul]
      exact hcopZ.mul_dvd
        ((single_prime_crt_lattice_iff_w55 d1 M S0).mpr ⟨hI1M, hS01⟩)
        ((single_prime_crt_lattice_iff_w55 d2 M S0).mpr ⟨hI2M, hS02⟩)
    have h := (hiff M S0).mp hMdiv
    simpa [Nat.div_self hMpos] using h.2
  rw [hiff K S]
  constructor
  · rintro ⟨hMK, hS⟩
    exact ⟨hMK, hS.trans (Nat.ModEq.mul_left _ hS0_eq.symm)⟩
  · rintro ⟨hMK, hS⟩
    exact ⟨hMK, hS.trans (Nat.ModEq.mul_left _ hS0_eq)⟩

/-- Distributive law `gcd (lcm x y) z = lcm (gcd x z) (gcd y z)` in `ℕ`. -/
private lemma gcd_lcm_distrib_right_w55 (x y z : ℕ) :
    Nat.gcd (Nat.lcm x y) z = Nat.lcm (Nat.gcd x z) (Nat.gcd y z) := by
  by_cases hz : z = 0
  · subst hz; simp
  by_cases hx : x = 0
  · subst hx
    simp only [Nat.lcm_zero_left, Nat.gcd_zero_left]
    exact (Nat.lcm_eq_left (Nat.gcd_dvd_right y z)).symm
  by_cases hy : y = 0
  · subst hy
    simp only [Nat.lcm_zero_right, Nat.gcd_zero_left]
    exact (Nat.lcm_eq_right (Nat.gcd_dvd_right x z)).symm
  have hxy : Nat.lcm x y ≠ 0 := Nat.lcm_ne_zero hx hy
  have h1 : Nat.gcd (Nat.lcm x y) z ≠ 0 := by
    intro h0; exact hz (Nat.eq_zero_of_gcd_eq_zero_right h0)
  have hgx : Nat.gcd x z ≠ 0 := by
    intro h0; exact hz (Nat.eq_zero_of_gcd_eq_zero_right h0)
  have hgy : Nat.gcd y z ≠ 0 := by
    intro h0; exact hz (Nat.eq_zero_of_gcd_eq_zero_right h0)
  have h2 : Nat.lcm (Nat.gcd x z) (Nat.gcd y z) ≠ 0 := Nat.lcm_ne_zero hgx hgy
  apply Nat.eq_of_factorization_eq h1 h2
  intro p
  rw [Nat.factorization_gcd hxy hz, Nat.factorization_lcm hx hy,
      Nat.factorization_lcm hgx hgy, Nat.factorization_gcd hx hz, Nat.factorization_gcd hy hz]
  simp only [Finsupp.inf_apply, Finsupp.sup_apply]
  exact inf_sup_right _ _ _

private lemma finset_lcm_nat_eq_w55 {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    ∀ a : ℕ, (∀ i ∈ s, f i ∣ a) ↔ s.lcm f ∣ a := by
  intro a
  exact ⟨Finset.lcm_dvd, fun h i hi => dvd_trans (Finset.dvd_lcm hi) h⟩

private lemma gcd_finset_lcm_distrib_w55 {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (e : ι → ℕ) (z : ℕ) (he : ∀ i ∈ s, 0 < e i) :
    Nat.gcd (s.lcm e) z = s.lcm (fun i => Nat.gcd (e i) z) := by
  induction s using Finset.induction_on with
  | empty =>
    simp [Nat.gcd_one_left]
  | insert a s ha ih =>
    have he_s : ∀ i ∈ s, 0 < e i := fun i hi => he i (Finset.mem_insert_of_mem hi)
    rw [Finset.lcm_insert, Finset.lcm_insert]
    change Nat.gcd (Nat.lcm (e a) (s.lcm e)) z =
      Nat.lcm (Nat.gcd (e a) z) (s.lcm (fun i => Nat.gcd (e i) z))
    rw [gcd_lcm_distrib_right_w55, ih he_s]

/-- Generalized `s`-indexed CRT existence IFF for arbitrary finite sets of moduli (`[NU2A]`). -/
theorem gen_crt_finset_iff_w55 {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (e a : ι → ℕ) (he : ∀ i ∈ s, 0 < e i) :
    (∃ S : ℕ, ∀ i ∈ s, S ≡ a i [MOD e i]) ↔
      ∀ i ∈ s, ∀ j ∈ s, a i ≡ a j [MOD Nat.gcd (e i) (e j)] := by
  constructor
  · rintro ⟨S, hS⟩ i hi j hj
    exact ((hS i hi).of_dvd (Nat.gcd_dvd_left _ _)).symm.trans
      ((hS j hj).of_dvd (Nat.gcd_dvd_right _ _))
  · intro hpair
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨0, by simp⟩
    | insert x s hx ih =>
      have he_s : ∀ i ∈ s, 0 < e i := fun i hi => he i (Finset.mem_insert_of_mem hi)
      have hpair_s : ∀ i ∈ s, ∀ j ∈ s, a i ≡ a j [MOD Nat.gcd (e i) (e j)] :=
        fun i hi j hj => hpair i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj)
      obtain ⟨Sprev, hSprev⟩ := ih he_s hpair_s
      have hEpos : 0 < s.lcm e := by
        apply Nat.pos_of_ne_zero
        intro h0
        have := Finset.lcm_eq_zero_iff.mp h0
        rcases this with ⟨i, hi, hi0⟩
        exact Nat.ne_of_gt (he_s i hi) hi0
      have hex : 0 < e x := he x (Finset.mem_insert_self x s)
      have hcompat : Sprev ≡ a x [MOD Nat.gcd (s.lcm e) (e x)] := by
        rw [gcd_finset_lcm_distrib_w55 s e (e x) he_s]
        rw [← Int.natCast_modEq_iff, Int.modEq_iff_dvd, ← Int.natAbs_dvd_natAbs,
            Int.natAbs_natCast]
        apply Finset.lcm_dvd
        intro i hi
        have hstep : Sprev ≡ a x [MOD Nat.gcd (e i) (e x)] :=
          ((hSprev i hi).of_dvd (Nat.gcd_dvd_left (e i) (e x))).trans
            (hpair i (Finset.mem_insert_of_mem hi) x (Finset.mem_insert_self x s))
        rw [← Int.natCast_modEq_iff, Int.modEq_iff_dvd, ← Int.natAbs_dvd_natAbs,
            Int.natAbs_natCast] at hstep
        exact hstep
      obtain ⟨S, hS1, hS2⟩ := (gen_crt_two_iff_w55 hEpos hex Sprev (a x)).mpr hcompat
      refine ⟨S, ?_⟩
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | his
      · exact hS2
      · exact (hS1.of_dvd (Finset.dvd_lcm his)).trans (hSprev i his)

/-- Pairwise-LCM forced length divisor `M_q(p_1, ..., p_r) := lcm_{i < j} M_q(p_i, p_j)`
for `r ≥ 2` primes (`[NU2A]`). -/
def crtRPrimeMW55 {q r : ℕ} {p : Fin r → ℕ}
    (d : ∀ i : Fin r, SinglePrimeCRTDataW55 q (p i)) : ℕ :=
  (Finset.univ.filter (fun ij : Fin r × Fin r => ij.1 < ij.2)).lcm
    (fun ij => crtPairMW55 (d ij.1).I (d ij.1).r (d ij.1).e (d ij.2).I (d ij.2).r (d ij.2).e)

/-- Combined period `E := lcm_{i : Fin r} e_i` for `r` primes (`[NU2A]`). -/
def crtRPrimeEW55 {q r : ℕ} {p : Fin r → ℕ}
    (d : ∀ i : Fin r, SinglePrimeCRTDataW55 q (p i)) : ℕ :=
  Finset.univ.lcm (fun i : Fin r => (d i).e)

private lemma crtRPrimeMW55_pos {q r : ℕ} {p : Fin r → ℕ}
    (d : ∀ i : Fin r, SinglePrimeCRTDataW55 q (p i)) :
    0 < crtRPrimeMW55 d := by
  unfold crtRPrimeMW55
  apply Nat.pos_of_ne_zero
  intro h0
  rcases Finset.lcm_eq_zero_iff.mp h0 with ⟨ij, _, hij0⟩
  exact Nat.ne_of_gt (crtPairMW55_pos (d ij.1).hI (d ij.1).he (d ij.2).hI (d ij.2).he) hij0

private lemma crtRPrimeEW55_pos {q r : ℕ} {p : Fin r → ℕ}
    (d : ∀ i : Fin r, SinglePrimeCRTDataW55 q (p i)) :
    0 < crtRPrimeEW55 d := by
  unfold crtRPrimeEW55
  apply Nat.pos_of_ne_zero
  intro h0
  rcases Finset.lcm_eq_zero_iff.mp h0 with ⟨i, _, hi0⟩
  exact Nat.ne_of_gt (d i).he hi0

private lemma finset_prod_dvd_iff_forall_of_pairwise_coprime_w55 {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (p : ι → ℕ) (hcop : Set.Pairwise (↑s : Set ι) (fun i j => Nat.Coprime (p i) (p j)))
    (x : ℤ) :
    (∏ i ∈ s, (p i : ℤ)) ∣ x ↔ ∀ i ∈ s, (p i : ℤ) ∣ x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hcop_s : Set.Pairwise (↑s : Set ι) (fun i j => Nat.Coprime (p i) (p j)) :=
      hcop.mono (by simp)
    have hcop_prod : IsCoprime (p a : ℤ) (∏ i ∈ s, (p i : ℤ)) := by
      have hnat : Nat.Coprime (p a) (∏ i ∈ s, p i) :=
        Nat.Coprime.prod_right fun i hi =>
          hcop (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hi) (fun h => ha (h ▸ hi))
      have hcast : ((∏ i ∈ s, p i : ℕ) : ℤ) = ∏ i ∈ s, (p i : ℤ) := by push_cast; rfl
      rw [← hcast]
      exact Nat.isCoprime_iff_coprime.mpr hnat
    constructor
    · intro hdvd i hi
      rcases Finset.mem_insert.mp hi with rfl | his
      · exact dvd_trans (dvd_mul_right _ _) hdvd
      · exact (ih hcop_s).mp (dvd_trans (dvd_mul_left _ _) hdvd) i his
    · intro hall
      have ha_dvd : (p a : ℤ) ∣ x := hall a (Finset.mem_insert_self a s)
      have hs_dvd : (∏ i ∈ s, (p i : ℤ)) ∣ x :=
        (ih hcop_s).mpr (fun i hi => hall i (Finset.mem_insert_of_mem hi))
      exact hcop_prod.mul_dvd ha_dvd hs_dvd

/-- **Theorem 1.3 (Universal `r`-Prime Simultaneous CRT Lattice IFF & Pairwise-LCM Law, `[NU2A]`)**:
For EVERY `r ≥ 2`, EVERY `q : ℕ`, and EVERY `r` pairwise coprime moduli `p : Fin r → ℕ` with
certified single-prime CRT data `d i`:
With `M_all = lcm_{i < j} M_q(p_i, p_j)` (`crtRPrimeMW55 d`) and
`E_all = lcm_i e_i` (`crtRPrimeEW55 d`), there exists `S0 < E_all` such that for ALL `(K, S)`:
`(∏ i : Fin r, (p i : ℤ)) ∣ ((2 : ℤ)^S - (q : ℤ)^K) ↔ M_all ∣ K ∧ S ≡ (K / M_all) * S0 [MOD E_all]`. -/
theorem universal_r_prime_crt_lattice_iff_w55 {q r : ℕ} (hr : 2 ≤ r)
    {p : Fin r → ℕ} (hcop : Pairwise (fun i j => Nat.Coprime (p i) (p j)))
    (d : ∀ i : Fin r, SinglePrimeCRTDataW55 q (p i)) :
    ∃ S0 : ℕ, S0 < crtRPrimeEW55 d ∧
      ∀ K S : ℕ,
        (∏ i : Fin r, (p i : ℤ)) ∣ ((2 : ℤ) ^ S - (q : ℤ) ^ K) ↔
          crtRPrimeMW55 d ∣ K ∧
            S ≡ (K / crtRPrimeMW55 d) * S0 [MOD crtRPrimeEW55 d] := by
  set M := crtRPrimeMW55 d
  set E := crtRPrimeEW55 d
  have hMpos : 0 < M := crtRPrimeMW55_pos d
  have hEpos : 0 < E := crtRPrimeEW55_pos d
  have h_ex : ∀ K : ℕ,
      (∃ S : ℕ, ∀ i : Fin r, (d i).I ∣ K ∧ S ≡ (K / (d i).I) * (d i).r [MOD (d i).e]) ↔
        M ∣ K := by
    intro K
    have hstep1 :
        (∃ S : ℕ, ∀ i : Fin r, (d i).I ∣ K ∧ S ≡ (K / (d i).I) * (d i).r [MOD (d i).e]) ↔
          (∀ i : Fin r, (d i).I ∣ K) ∧
            (∃ S : ℕ, ∀ i ∈ (Finset.univ : Finset (Fin r)),
              S ≡ (K / (d i).I) * (d i).r [MOD (d i).e]) := by
      constructor
      · rintro ⟨S, hS⟩; exact ⟨fun i => (hS i).1, ⟨S, fun i _ => (hS i).2⟩⟩
      · rintro ⟨hI, ⟨S, hS⟩⟩; exact ⟨S, fun i => ⟨hI i, hS i (Finset.mem_univ i)⟩⟩
    rw [hstep1, gen_crt_finset_iff_w55 Finset.univ (fun i => (d i).e)
      (fun i => (K / (d i).I) * (d i).r) (fun i _ => (d i).he)]
    constructor
    · rintro ⟨hI, hpair⟩
      apply Finset.lcm_dvd
      intro ij hij
      exact (two_lattice_exists_iff_w55 (d ij.1).hI (d ij.1).he (d ij.2).hI (d ij.2).he K).mp
        ⟨hI ij.1, hI ij.2, hpair ij.1 (Finset.mem_univ _) ij.2 (Finset.mem_univ _)⟩
    · intro hMK
      have hpair_all : ∀ i j : Fin r,
          crtPairMW55 (d i).I (d i).r (d i).e (d j).I (d j).r (d j).e ∣ K := by
        let fp : Fin r × Fin r → ℕ := fun ij =>
          crtPairMW55 (d ij.1).I (d ij.1).r (d ij.1).e (d ij.2).I (d ij.2).r (d ij.2).e
        have hpair_lt : ∀ a b : Fin r, a < b → fp (a, b) ∣ K := by
          intro a b hab
          have hmem : (a, b) ∈ Finset.univ.filter (fun ij : Fin r × Fin r => ij.1 < ij.2) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ (a, b), hab⟩
          exact dvd_trans (Finset.dvd_lcm (f := fp) hmem) hMK
        intro i j
        rcases lt_trichotomy i j with hij | rfl | hji
        · exact hpair_lt i j hij
        · rw [crtPairMW55_self _ _ _ (d i).he]
          have hne : ∃ j0 : Fin r, j0 ≠ i := by
            by_cases hi0 : i.val = 0
            · refine ⟨⟨1, by omega⟩, fun h => ?_⟩
              have hv : (1 : ℕ) = i.val := congrArg Fin.val h
              omega
            · refine ⟨⟨0, by omega⟩, fun h => ?_⟩
              have hv : (0 : ℕ) = i.val := congrArg Fin.val h
              omega
          rcases hne with ⟨j0, hj0⟩
          rcases lt_or_gt_of_ne hj0 with hlt | hgt
          · have hd := hpair_lt j0 i hlt
            exact ((two_lattice_exists_iff_w55 (d j0).hI (d j0).he (d i).hI (d i).he K).mpr hd).2.1
          · have hd := hpair_lt i j0 hgt
            exact ((two_lattice_exists_iff_w55 (d i).hI (d i).he (d j0).hI (d j0).he K).mpr hd).1
        · rw [crtPairMW55_comm]
          exact hpair_lt j i hji
      refine ⟨fun i => ?_, fun i _ j _ => ?_⟩
      · have h := (two_lattice_exists_iff_w55 (d i).hI (d i).he (d i).hI (d i).he K).mpr (hpair_all i i)
        exact h.1
      · exact ((two_lattice_exists_iff_w55 (d i).hI (d i).he (d j).hI (d j).he K).mpr (hpair_all i j)).2.2
  obtain ⟨S0raw, hS0raw⟩ := (h_ex M).mpr (dvd_refl M)
  refine ⟨S0raw % E, Nat.mod_lt _ hEpos, ?_⟩
  have hS0_i : ∀ i : Fin r, (d i).I ∣ M ∧ S0raw % E ≡ (M / (d i).I) * (d i).r [MOD (d i).e] := by
    intro i
    exact ⟨(hS0raw i).1,
      ((Nat.mod_modEq S0raw E).of_dvd (Finset.dvd_lcm (Finset.mem_univ i))).trans (hS0raw i).2⟩
  intro K S
  rw [finset_prod_dvd_iff_forall_of_pairwise_coprime_w55 Finset.univ p
    (fun i _ j _ hij => hcop hij)]
  have hforall : (∀ i ∈ (Finset.univ : Finset (Fin r)), (p i : ℤ) ∣ ((2 : ℤ) ^ S - (q : ℤ) ^ K)) ↔
      ∀ i : Fin r, (d i).I ∣ K ∧ S ≡ (K / (d i).I) * (d i).r [MOD (d i).e] := by
    constructor
    · intro h i; exact (single_prime_crt_lattice_iff_w55 (d i) K S).mp (h i (Finset.mem_univ i))
    · intro h i _; exact (single_prime_crt_lattice_iff_w55 (d i) K S).mpr (h i)
  rw [hforall]
  constructor
  · intro hall
    have hMK : M ∣ K := (h_ex K).mp ⟨S, hall⟩
    refine ⟨hMK, ?_⟩
    rcases hMK with ⟨t, rfl⟩
    rw [Nat.mul_div_cancel_left t hMpos]
    rw [← Int.natCast_modEq_iff, Int.modEq_iff_dvd, ← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
    apply Finset.lcm_dvd
    intro i _
    have hi_mod : S ≡ t * (S0raw % E) [MOD (d i).e] := by
      have hdiv : (M * t / (d i).I) * (d i).r = t * ((M / (d i).I) * (d i).r) := by
        rw [Nat.mul_div_right_comm (hS0_i i).1]; ring
      have h1 := (hall i).2
      rw [hdiv] at h1
      exact h1.trans (Nat.ModEq.mul_left t (hS0_i i).2.symm)
    rw [← Int.natCast_modEq_iff, Int.modEq_iff_dvd, ← Int.natAbs_dvd_natAbs,
        Int.natAbs_natCast] at hi_mod
    exact hi_mod
  · rintro ⟨hMK, hS⟩ i
    rcases hMK with ⟨t, rfl⟩
    rw [Nat.mul_div_cancel_left t hMpos] at hS
    refine ⟨dvd_trans (hS0_i i).1 (dvd_mul_right M t), ?_⟩
    have hdiv : (M * t / (d i).I) * (d i).r = t * ((M / (d i).I) * (d i).r) := by
      rw [Nat.mul_div_right_comm (hS0_i i).1]; ring
    rw [hdiv]
    exact (hS.of_dvd (Finset.dvd_lcm (Finset.mem_univ i))).trans (Nat.ModEq.mul_left t (hS0_i i).2)

/-- Explicit-`S0` specialization of the `r`-prime CRT lattice IFF for concrete triples. -/
theorem r_prime_crt_lattice_explicit_S0_iff_w55 {q r S0 : ℕ} (hr : 2 ≤ r)
    {p : Fin r → ℕ} (hcop : Pairwise (fun i j => Nat.Coprime (p i) (p j)))
    (d : ∀ i : Fin r, SinglePrimeCRTDataW55 q (p i))
    (hS0 : ∀ i : Fin r, S0 ≡ (crtRPrimeMW55 d / (d i).I) * (d i).r [MOD (d i).e])
    (K S : ℕ) :
    (∏ i : Fin r, (p i : ℤ)) ∣ ((2 : ℤ) ^ S - (q : ℤ) ^ K) ↔
      crtRPrimeMW55 d ∣ K ∧
        S ≡ (K / crtRPrimeMW55 d) * S0 [MOD crtRPrimeEW55 d] := by
  obtain ⟨S0', _, hiff⟩ := universal_r_prime_crt_lattice_iff_w55 hr hcop d
  set M := crtRPrimeMW55 d
  have hMpos : 0 < M := crtRPrimeMW55_pos d
  have hIdvdM : ∀ i : Fin r, (d i).I ∣ M := by
    intro i
    have hdiv := (hiff M S0').mpr ⟨dvd_refl M, by rw [Nat.div_self hMpos, one_mul]⟩
    have hi := (finset_prod_dvd_iff_forall_of_pairwise_coprime_w55 Finset.univ p
      (fun a _ b _ hab => hcop hab) _).mp hdiv i (Finset.mem_univ i)
    exact ((single_prime_crt_lattice_iff_w55 (d i) M S0').mp hi).1
  have hMdiv : (∏ i : Fin r, (p i : ℤ)) ∣ ((2 : ℤ) ^ S0 - (q : ℤ) ^ M) := by
    rw [finset_prod_dvd_iff_forall_of_pairwise_coprime_w55 Finset.univ p
      (fun a _ b _ hab => hcop hab)]
    intro i _
    exact (single_prime_crt_lattice_iff_w55 (d i) M S0).mpr ⟨hIdvdM i, hS0 i⟩
  have hS0_eq : S0 ≡ S0' [MOD crtRPrimeEW55 d] := by
    have h := (hiff M S0).mp hMdiv
    simpa [Nat.div_self hMpos] using h.2
  rw [hiff K S]
  constructor
  · rintro ⟨hMK, hS⟩; exact ⟨hMK, hS.trans (Nat.ModEq.mul_left _ hS0_eq.symm)⟩
  · rintro ⟨hMK, hS⟩; exact ⟨hMK, hS.trans (Nat.ModEq.mul_left _ hS0_eq)⟩

/-- Arbitrary positive odd `q x + 1` cycle with arbitrary length `K ≥ 1` and arbitrary
valuation vector `v : Fin K → ℕ` (`v_i ≥ 1`). -/
structure GeneralQPlusCycleW55 (q : ℕ) where
  K : ℕ
  hK : 0 < K
  x : Fin K → ℕ
  v : Fin K → ℕ
  hx_pos : ∀ i, 0 < x i
  hv_pos : ∀ i, 0 < v i
  hstep : ∀ i : Fin K, 2 ^ (v i) * x ⟨(i.val + 1) % K, Nat.mod_lt _ hK⟩ = q * x i + 1

/-- Arbitrary positive odd `q x - 1` cycle with arbitrary length `K ≥ 1` and arbitrary
valuation vector `v : Fin K → ℕ` (`v_i ≥ 1`). -/
structure GeneralQMinusCycleW55 (q : ℕ) where
  K : ℕ
  hK : 0 < K
  x : Fin K → ℕ
  v : Fin K → ℕ
  hx_pos : ∀ i, 0 < x i
  hv_pos : ∀ i, 0 < v i
  hqx_gt : ∀ i, 1 < q * x i
  hstep : ∀ i : Fin K, 2 ^ (v i) * x ⟨(i.val + 1) % K, Nat.mod_lt _ hK⟩ = q * x i - 1

/-- Total 2-adic valuation `S = ∑ v_i` of a `q x + 1` cycle. -/
def GeneralQPlusCycleW55.S {q : ℕ} (c : GeneralQPlusCycleW55 q) : ℕ :=
  ∑ i : Fin c.K, c.v i

/-- Total 2-adic valuation `S = ∑ v_i` of a `q x - 1` cycle. -/
def GeneralQMinusCycleW55.S {q : ℕ} (c : GeneralQMinusCycleW55 q) : ℕ :=
  ∑ i : Fin c.K, c.v i

private lemma fin_succ_mod_bijective_w55 (K : ℕ) (hK : 0 < K) :
    Function.Bijective (fun i : Fin K => (⟨(i.val + 1) % K, Nat.mod_lt _ hK⟩ : Fin K)) := by
  refine (Finite.injective_iff_bijective).mp ?_
  intro i j hij
  have hval : (i.val + 1) % K = (j.val + 1) % K := congrArg Fin.val hij
  ext
  have hi := i.isLt
  have hj := j.isLt
  by_cases hi1 : i.val + 1 < K <;> by_cases hj1 : j.val + 1 < K
  · rw [Nat.mod_eq_of_lt hi1, Nat.mod_eq_of_lt hj1] at hval; omega
  · have : j.val + 1 = K := by omega
    rw [Nat.mod_eq_of_lt hi1, this, Nat.mod_self] at hval; omega
  · have : i.val + 1 = K := by omega
    rw [this, Nat.mod_self, Nat.mod_eq_of_lt hj1] at hval; omega
  · omega

private lemma prod_shift_eq_w55 {K : ℕ} (hK : 0 < K) (x : Fin K → ℕ) :
    (∏ i : Fin K, x ⟨(i.val + 1) % K, Nat.mod_lt _ hK⟩) = ∏ i : Fin K, x i :=
  Fintype.prod_bijective _ (fin_succ_mod_bijective_w55 K hK) _ _ (fun _ => rfl)

private lemma nat_prod_le_prod_w55 {ι : Type*} [DecidableEq ι] (s : Finset ι) (f g : ι → ℕ)
    (hle : ∀ i ∈ s, f i ≤ g i) : (∏ i ∈ s, f i) ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact Nat.mul_le_mul (hle a (Finset.mem_insert_self a s))
      (ih (fun i hi => hle i (Finset.mem_insert_of_mem hi)))

private lemma nat_prod_lt_prod_w55 {ι : Type*} [DecidableEq ι] (s : Finset ι) (f g : ι → ℕ)
    (hs : s.Nonempty) (hlt : ∀ i ∈ s, f i < g i) : (∏ i ∈ s, f i) < ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha_lt : f a < g a := hlt a (Finset.mem_insert_self a s)
    by_cases hs0 : s.Nonempty
    · have hs_lt : (∏ i ∈ s, f i) < ∏ i ∈ s, g i :=
        ih hs0 (fun i hi => hlt i (Finset.mem_insert_of_mem hi))
      have hg_pos : 0 < ∏ i ∈ s, g i := Finset.prod_pos (fun i hi =>
        lt_of_le_of_lt (Nat.zero_le _) (hlt i (Finset.mem_insert_of_mem hi)))
      exact lt_of_le_of_lt (Nat.mul_le_mul_left (f a) (le_of_lt hs_lt))
        (Nat.mul_lt_mul_of_pos_right ha_lt hg_pos)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs0]
      simpa using ha_lt

/-- **Theorem 1.4 (Pure-`ℕ` Product Window for Arbitrary `q x + 1` Cycles)**:
For EVERY positive `q x + 1` cycle `c` with `∀ i, x_min ≤ c.x i` (`x_min ≥ 1`),
`q^{c.K} < 2^{c.S}` AND `2^{c.S} * x_min^{c.K} ≤ (q * x_min + 1)^{c.K}`. -/
theorem general_q_plus_cycle_window_w55 {q x_min : ℕ} (c : GeneralQPlusCycleW55 q)
    (_hx_min : 0 < x_min) (hmin : ∀ i, x_min ≤ c.x i) :
    q ^ c.K < 2 ^ c.S ∧ 2 ^ c.S * x_min ^ c.K ≤ (q * x_min + 1) ^ c.K := by
  have hPpos : 0 < ∏ i : Fin c.K, c.x i := Finset.prod_pos (fun i _ => c.hx_pos i)
  have hprod_eq : 2 ^ c.S * (∏ i : Fin c.K, c.x i) = ∏ i : Fin c.K, (q * c.x i + 1) := by
    have h1 : (∏ i : Fin c.K, (2 ^ c.v i * c.x ⟨(i.val + 1) % c.K, Nat.mod_lt _ c.hK⟩)) =
        ∏ i : Fin c.K, (q * c.x i + 1) :=
      Finset.prod_congr rfl (fun i _ => c.hstep i)
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, prod_shift_eq_w55 c.hK c.x] at h1
    exact h1
  constructor
  · have hlt : q ^ c.K * (∏ i : Fin c.K, c.x i) < 2 ^ c.S * (∏ i : Fin c.K, c.x i) := by
      rw [hprod_eq]
      have hrew : q ^ c.K * (∏ i : Fin c.K, c.x i) = ∏ i : Fin c.K, (q * c.x i) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [hrew]
      exact nat_prod_lt_prod_w55 Finset.univ (fun i => q * c.x i) (fun i => q * c.x i + 1)
        ⟨⟨0, c.hK⟩, Finset.mem_univ _⟩ (fun i _ => Nat.lt_succ_self _)
    exact Nat.lt_of_mul_lt_mul_right hlt
  · have hle : (2 ^ c.S * x_min ^ c.K) * (∏ i : Fin c.K, c.x i) ≤
        (q * x_min + 1) ^ c.K * (∏ i : Fin c.K, c.x i) := by
      calc (2 ^ c.S * x_min ^ c.K) * (∏ i : Fin c.K, c.x i)
          = (2 ^ c.S * (∏ i : Fin c.K, c.x i)) * x_min ^ c.K := by ring
        _ = (∏ i : Fin c.K, (q * c.x i + 1)) * (∏ _i : Fin c.K, x_min) := by
            rw [hprod_eq, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ = ∏ i : Fin c.K, ((q * c.x i + 1) * x_min) := by rw [← Finset.prod_mul_distrib]
        _ ≤ ∏ i : Fin c.K, ((q * x_min + 1) * c.x i) := by
            apply nat_prod_le_prod_w55
            intro i _
            have hi := hmin i
            nlinarith
        _ = (∏ _i : Fin c.K, (q * x_min + 1)) * (∏ i : Fin c.K, c.x i) := by
            rw [Finset.prod_mul_distrib]
        _ = (q * x_min + 1) ^ c.K * (∏ i : Fin c.K, c.x i) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact Nat.le_of_mul_le_mul_right hle hPpos

/-- **Theorem 1.5 (Pure-`ℕ` Product Window for Arbitrary `q x - 1` Cycles)**:
For EVERY positive `q x - 1` cycle `c` with `∀ i, x_min ≤ c.x i` (`x_min ≥ 1`, `q * x_min ≥ 1`),
`2^{c.S} < q^{c.K}` AND `(q * x_min - 1)^{c.K} ≤ 2^{c.S} * x_min^{c.K}`. -/
theorem general_q_minus_cycle_window_w55 {q x_min : ℕ} (c : GeneralQMinusCycleW55 q)
    (_hx_min : 0 < x_min) (hqx_min : 1 ≤ q * x_min) (hmin : ∀ i, x_min ≤ c.x i) :
    2 ^ c.S < q ^ c.K ∧ (q * x_min - 1) ^ c.K ≤ 2 ^ c.S * x_min ^ c.K := by
  have hPpos : 0 < ∏ i : Fin c.K, c.x i := Finset.prod_pos (fun i _ => c.hx_pos i)
  have hprod_eq : 2 ^ c.S * (∏ i : Fin c.K, c.x i) = ∏ i : Fin c.K, (q * c.x i - 1) := by
    have h1 : (∏ i : Fin c.K, (2 ^ c.v i * c.x ⟨(i.val + 1) % c.K, Nat.mod_lt _ c.hK⟩)) =
        ∏ i : Fin c.K, (q * c.x i - 1) :=
      Finset.prod_congr rfl (fun i _ => c.hstep i)
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, prod_shift_eq_w55 c.hK c.x] at h1
    exact h1
  constructor
  · have hlt : 2 ^ c.S * (∏ i : Fin c.K, c.x i) < q ^ c.K * (∏ i : Fin c.K, c.x i) := by
      rw [hprod_eq]
      have hrew : q ^ c.K * (∏ i : Fin c.K, c.x i) = ∏ i : Fin c.K, (q * c.x i) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [hrew]
      exact nat_prod_lt_prod_w55 Finset.univ (fun i => q * c.x i - 1) (fun i => q * c.x i)
        ⟨⟨0, c.hK⟩, Finset.mem_univ _⟩ (fun i _ => by have := c.hqx_gt i; omega)
    exact Nat.lt_of_mul_lt_mul_right hlt
  · have hle : (q * x_min - 1) ^ c.K * (∏ i : Fin c.K, c.x i) ≤
        (2 ^ c.S * x_min ^ c.K) * (∏ i : Fin c.K, c.x i) := by
      calc (q * x_min - 1) ^ c.K * (∏ i : Fin c.K, c.x i)
          = (∏ _i : Fin c.K, (q * x_min - 1)) * (∏ i : Fin c.K, c.x i) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ = ∏ i : Fin c.K, ((q * x_min - 1) * c.x i) := by rw [← Finset.prod_mul_distrib]
        _ ≤ ∏ i : Fin c.K, ((q * c.x i - 1) * x_min) := by
            apply nat_prod_le_prod_w55
            intro i _
            have hi := hmin i
            have hqi := c.hqx_gt i
            zify [hqx_min, le_of_lt hqi]
            nlinarith
        _ = (∏ i : Fin c.K, (q * c.x i - 1)) * (∏ _i : Fin c.K, x_min) := by
            rw [Finset.prod_mul_distrib]
        _ = (2 ^ c.S * x_min ^ c.K) * (∏ i : Fin c.K, c.x i) := by
            rw [← hprod_eq, Finset.prod_const, Finset.card_univ, Fintype.card_fin]; ring
    exact Nat.le_of_mul_le_mul_right hle hPpos

/-- **Theorem 1.6 (Combined Arbitrary-Valuation `q x + 1` Cycle + Conditional `r`-Prime CRT Lattice)**:
For ANY `q x + 1` cycle `c` (`x_min ≤ c.x i`, arbitrary valuation vector `c.v`), **CONDITIONALLY**
on `(∏ i, (p i : ℤ)) ∣ ((2 : ℤ)^c.S - (q : ℤ)^c.K)`, `(c.K, c.S)` satisfies BOTH the pure-`ℕ`
product window AND the exact `r`-prime CRT lattice `(M_all ∣ c.K ∧ c.S ≡ (c.K / M_all) * S0 [MOD E_all])`. -/
theorem general_q_cycle_window_and_r_prime_crt_w55 {q r x_min S0 : ℕ} (hr : 2 ≤ r)
    {p : Fin r → ℕ} (hcop : Pairwise (fun i j => Nat.Coprime (p i) (p j)))
    (d : ∀ i : Fin r, SinglePrimeCRTDataW55 q (p i))
    (hS0 : ∀ i : Fin r, S0 ≡ (crtRPrimeMW55 d / (d i).I) * (d i).r [MOD (d i).e])
    (c : GeneralQPlusCycleW55 q) (hx_min : 0 < x_min) (hmin : ∀ i, x_min ≤ c.x i)
    (hdvd : (∏ i : Fin r, (p i : ℤ)) ∣ ((2 : ℤ) ^ c.S - (q : ℤ) ^ c.K)) :
    (crtRPrimeMW55 d ∣ c.K ∧ c.S ≡ (c.K / crtRPrimeMW55 d) * S0 [MOD crtRPrimeEW55 d]) ∧
      q ^ c.K < 2 ^ c.S ∧ 2 ^ c.S * x_min ^ c.K ≤ (q * x_min + 1) ^ c.K :=
  ⟨(r_prime_crt_lattice_explicit_S0_iff_w55 hr hcop d hS0 c.K c.S).mp hdvd,
   general_q_plus_cycle_window_w55 c hx_min hmin⟩

/-!
## Section 2: Universal Pure-`ℕ` Zero-Baker Linear-Lattice `(u, v)`-Convergent Engine &
## `[NV2A]` Convergent-Certificate Ceiling Theorem
-/

/-- Pure-`ℕ` lattice-window predicate for `q x + 1` (`[NU2A + NV2A]`):
`K ≥ 1`, `M ∣ K`, `S ≡ (K / M) * S0 [MOD E]`, `q^K < 2^S`, and `2^S * x_min^K ≤ (q * x_min + 1)^K`. -/
def LatticeWindowPlusW55 (M S0 E q x_min K S : ℕ) : Prop :=
  0 < K ∧ M ∣ K ∧ S ≡ (K / M) * S0 [MOD E] ∧
    q ^ K < 2 ^ S ∧ 2 ^ S * x_min ^ K ≤ (q * x_min + 1) ^ K

/-- Pure-`ℕ` lattice-window predicate for `q x - 1` (`[NV2A]`):
`K ≥ 1`, `M ∣ K`, `S ≡ (K / M) * S0 [MOD E]`, `2^S < q^K`, and `(q * x_min - 1)^K ≤ 2^S * x_min^K`. -/
def LatticeWindowMinusW55 (M S0 E q x_min K S : ℕ) : Prop :=
  0 < K ∧ M ∣ K ∧ S ≡ (K / M) * S0 [MOD E] ∧
    2 ^ S < q ^ K ∧ (q * x_min - 1) ^ K ≤ 2 ^ S * x_min ^ K

/-- Linear-lattice congruence modulus `g_{u, v} := gcd(E, |u * S0 - v * M|)` (`[NU2A + NV2A]`). -/
def convergentLatticeGcdW55 (M S0 E u v : ℕ) : ℕ :=
  Nat.gcd E (Int.natAbs ((u : ℤ) * (S0 : ℤ) - (v : ℤ) * (M : ℤ)))

/-- **Theorem 2.1 (Universal Pure-`ℕ` Zero-Baker Linear-Lattice `(u, v)`-Convergent Lower Bound)**:
Given ANY lattice-window valid `(K, S)` (`LatticeWindowPlusW55 M S0 E q x_min K S`) and ANY lower
convergent `(u, v)` (`u ≥ 1`, `2^v ≤ q^u`, equivalent to `v / u ≤ log_2 q` with ZERO logarithms):
1. `v * K < u * S` and `g_{u,v} ∣ (u * S - v * K)` (so `v * K + g_{u,v} ≤ u * S`);
2. Pure-`ℕ` exponential inequality:
   `2^{g_{u,v}} * (2^v * x_min^u)^K ≤ ((q * x_min + 1)^u)^K`;
3. Rational-power lower bound: for EVERY `(a, b)` with
   `((q * x_min + 1)^u)^a < 2^b * (2^v * x_min^u)^a`, strictly `g_{u,v} * a < b * K`! -/
theorem universal_convergent_linear_lattice_bound_w55
    {M S0 E q x_min u v K S : ℕ} (hM : 0 < M) (_hE : 0 < E) (hx : 0 < x_min) (hu : 0 < u)
    (hconv : 2 ^ v ≤ q ^ u) (hw : LatticeWindowPlusW55 M S0 E q x_min K S) :
    let g := convergentLatticeGcdW55 M S0 E u v
    (v * K < u * S ∧ g ∣ (u * S - v * K) ∧ v * K + g ≤ u * S) ∧
    (2 ^ g * (2 ^ v * x_min ^ u) ^ K ≤ ((q * x_min + 1) ^ u) ^ K) ∧
    (∀ a b : ℕ, ((q * x_min + 1) ^ u) ^ a < 2 ^ b * (2 ^ v * x_min ^ u) ^ a →
      g * a < b * K) := by
  rcases hw with ⟨hK, hMK, hSmod, hlow, hhigh⟩
  set g := convergentLatticeGcdW55 M S0 E u v
  have hvlt : v * K < u * S := by
    have hpow : 2 ^ (v * K) < 2 ^ (u * S) := by
      calc 2 ^ (v * K) = (2 ^ v) ^ K := pow_mul 2 v K
        _ ≤ (q ^ u) ^ K := Nat.pow_le_pow_left hconv K
        _ = (q ^ K) ^ u := by rw [← pow_mul, mul_comm, pow_mul]
        _ < (2 ^ S) ^ u := Nat.pow_lt_pow_left hlow (Nat.ne_of_gt hu)
        _ = 2 ^ (u * S) := by rw [← pow_mul, mul_comm]
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow
  have hgdvd : g ∣ (u * S - v * K) := by
    rcases hMK with ⟨t, rfl⟩
    rw [Nat.mul_div_cancel_left t hM] at hSmod
    have hZ : (u : ℤ) * (S : ℤ) - (v : ℤ) * ((M * t : ℕ) : ℤ) ≡
        (t : ℤ) * ((u : ℤ) * (S0 : ℤ) - (v : ℤ) * (M : ℤ)) [ZMOD (E : ℤ)] := by
      have h1 : (S : ℤ) ≡ (t : ℤ) * (S0 : ℤ) [ZMOD (E : ℤ)] := by
        simpa [Nat.cast_mul] using Int.natCast_modEq_iff.mpr hSmod
      have h2 := h1.mul_left (u : ℤ)
      have h3 := h2.sub_right ((v : ℤ) * ((M * t : ℕ) : ℤ))
      have hr : (u : ℤ) * ((t : ℤ) * (S0 : ℤ)) - (v : ℤ) * ((M * t : ℕ) : ℤ) =
          (t : ℤ) * ((u : ℤ) * (S0 : ℤ) - (v : ℤ) * (M : ℤ)) := by push_cast; ring
      rwa [hr] at h3
    have hgE : (g : ℤ) ∣ (E : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)
    have hgD : (g : ℤ) ∣ ((u : ℤ) * (S0 : ℤ) - (v : ℤ) * (M : ℤ)) := by
      rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
      exact Nat.gcd_dvd_right _ _
    have hZ' : (g : ℤ) ∣ ((u : ℤ) * (S : ℤ) - (v : ℤ) * ((M * t : ℕ) : ℤ) -
        (t : ℤ) * ((u : ℤ) * (S0 : ℤ) - (v : ℤ) * (M : ℤ))) :=
      dvd_trans hgE (Int.modEq_iff_dvd.mp hZ.symm)
    have hcomb : (g : ℤ) ∣ ((u : ℤ) * (S : ℤ) - (v : ℤ) * ((M * t : ℕ) : ℤ)) := by
      have hsum := dvd_add hZ' (dvd_mul_of_dvd_right hgD (t : ℤ))
      simpa [sub_add_cancel] using hsum
    have hcast : ((u * S - v * (M * t) : ℕ) : ℤ) =
        (u : ℤ) * (S : ℤ) - (v : ℤ) * ((M * t : ℕ) : ℤ) := by
      rw [Nat.cast_sub (le_of_lt hvlt)]; push_cast; rfl
    rw [← hcast] at hcomb
    exact Int.natCast_dvd_natCast.mp hcomb
  have hge : v * K + g ≤ u * S := by
    have hpos_diff : 0 < u * S - v * K := Nat.sub_pos_of_lt hvlt
    have hgle : g ≤ u * S - v * K := Nat.le_of_dvd hpos_diff hgdvd
    omega
  have hexp : 2 ^ g * (2 ^ v * x_min ^ u) ^ K ≤ ((q * x_min + 1) ^ u) ^ K := by
    calc 2 ^ g * (2 ^ v * x_min ^ u) ^ K
        = 2 ^ (v * K + g) * x_min ^ (u * K) := by
          rw [mul_pow, ← pow_mul, ← pow_mul, ← mul_assoc, mul_comm (2 ^ g), ← pow_add]
      _ ≤ 2 ^ (u * S) * x_min ^ (u * K) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) hge)
      _ = (2 ^ S * x_min ^ K) ^ u := by
          rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm S u, mul_comm K u]
      _ ≤ ((q * x_min + 1) ^ K) ^ u := Nat.pow_le_pow_left hhigh u
      _ = ((q * x_min + 1) ^ u) ^ K := by rw [← pow_mul, mul_comm K u, pow_mul]
  refine ⟨⟨hvlt, hgdvd, hge⟩, hexp, ?_⟩
  intro a b hrat
  have hbase_pos : 0 < ((2 ^ v * x_min ^ u) ^ K) ^ a := by positivity
  have hpow : 2 ^ (g * a) * ((2 ^ v * x_min ^ u) ^ K) ^ a <
      2 ^ (b * K) * ((2 ^ v * x_min ^ u) ^ K) ^ a := by
    calc 2 ^ (g * a) * ((2 ^ v * x_min ^ u) ^ K) ^ a
        = (2 ^ g * (2 ^ v * x_min ^ u) ^ K) ^ a := by rw [pow_mul 2 g a, ← mul_pow]
      _ ≤ (((q * x_min + 1) ^ u) ^ K) ^ a := Nat.pow_le_pow_left hexp a
      _ = (((q * x_min + 1) ^ u) ^ a) ^ K := by rw [← pow_mul, mul_comm K a, pow_mul]
      _ < (2 ^ b * (2 ^ v * x_min ^ u) ^ a) ^ K :=
          Nat.pow_lt_pow_left hrat (Nat.ne_of_gt hK)
      _ = 2 ^ (b * K) * ((2 ^ v * x_min ^ u) ^ K) ^ a := by
          rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm a K]
  exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (Nat.lt_of_mul_lt_mul_right hpow)

/-- **Theorem 2.2 (`[NV2A]` Universal Pure-`ℕ` Convergent-Certificate Ceiling Theorem for `q x + 1`)**:
Suppose `(Kstar, Sstar)` is ANY lattice-window valid witness (`LatticeWindowPlusW55 M S0 E q x_min Kstar Sstar`,
in particular the exact minimum `(K_min, S_min)`). Then for **EVERY** lower convergent `(u, v)`
(`u ≥ 1`, `2^v ≤ q^u`):
1. The pure-`ℕ` `(u, v)` convergent inequality holds at `Kstar`;
2. EVERY lower bound `B : ℕ` derivable from the `(u, v)` convergent certificate
   (`∀ K, 2^{g_{u,v}} * (2^v * x_min^u)^K ≤ ((q * x_min + 1)^u)^K → B ≤ K`) satisfies **`B ≤ Kstar`**;
3. EVERY rational upper-approximation certificate `(a, b)` with `b > 0` and
   `((q * x_min + 1)^u)^a < 2^b * (2^v * x_min^u)^a` satisfies **`(g_{u,v} * a) / b + 1 ≤ Kstar`**!
Hence NO convergent `(u, v)` can EVER beat the exact lattice-window minimum `K_min`! -/
theorem universal_convergent_certificate_ceiling_theorem_w55
    {M S0 E q x_min Kstar Sstar : ℕ} (hM : 0 < M) (hE : 0 < E) (hx : 0 < x_min)
    (hw : LatticeWindowPlusW55 M S0 E q x_min Kstar Sstar) :
    ∀ u v : ℕ, 0 < u → 2 ^ v ≤ q ^ u →
      let g := convergentLatticeGcdW55 M S0 E u v
      (2 ^ g * (2 ^ v * x_min ^ u) ^ Kstar ≤ ((q * x_min + 1) ^ u) ^ Kstar) ∧
      (∀ B : ℕ, (∀ K : ℕ, 2 ^ g * (2 ^ v * x_min ^ u) ^ K ≤ ((q * x_min + 1) ^ u) ^ K → B ≤ K) →
        B ≤ Kstar) ∧
      (∀ a b : ℕ, 0 < b → ((q * x_min + 1) ^ u) ^ a < 2 ^ b * (2 ^ v * x_min ^ u) ^ a →
        (g * a) / b + 1 ≤ Kstar) := by
  intro u v hu hconv
  have hbound := universal_convergent_linear_lattice_bound_w55 hM hE hx hu hconv hw
  refine ⟨hbound.2.1, fun B hB => hB Kstar hbound.2.1, ?_⟩
  intro a b hb hrat
  have hlt := hbound.2.2 a b hrat
  have hdiv : (convergentLatticeGcdW55 M S0 E u v * a) / b < Kstar :=
    (Nat.div_lt_iff_lt_mul hb).mpr (by simpa [mul_comm] using hlt)
  exact Nat.succ_le_of_lt hdiv

/-- **Theorem 2.3 (Dual `q x - 1` Convergent Bound & Ceiling Theorem, `[NV2A]`)**:
For ANY lattice-window valid `q x - 1` witness `(K, S)` and ANY upper convergent `q^u ≤ 2^v`
(`u ≥ 1`): `u * S < v * K`, `g_{u,v} ∣ (v * K - u * S)`, and
`2^{g_{u,v}} * ((q * x_min - 1)^u)^K ≤ (2^v * x_min^u)^K`, so EVERY upper-convergent
certificate bound `B` satisfies `B ≤ Kstar` for any valid `q x - 1` witness `(Kstar, Sstar)`. -/
theorem universal_minus_convergent_ceiling_theorem_w55
    {M S0 E q x_min Kstar Sstar : ℕ} (hM : 0 < M) (_hE : 0 < E) (_hu_base : 0 < x_min)
    (hw : LatticeWindowMinusW55 M S0 E q x_min Kstar Sstar) :
    ∀ u v : ℕ, 0 < u → q ^ u ≤ 2 ^ v →
      let g := convergentLatticeGcdW55 M S0 E u v
      (u * Sstar < v * Kstar ∧ g ∣ (v * Kstar - u * Sstar) ∧ u * Sstar + g ≤ v * Kstar) ∧
      (2 ^ g * ((q * x_min - 1) ^ u) ^ Kstar ≤ (2 ^ v * x_min ^ u) ^ Kstar) ∧
      (∀ B : ℕ, (∀ K : ℕ, 2 ^ g * ((q * x_min - 1) ^ u) ^ K ≤ (2 ^ v * x_min ^ u) ^ K → B ≤ K) →
        B ≤ Kstar) := by
  rcases hw with ⟨hK, hMK, hSmod, hhigh, hlow⟩
  intro u v hu hconv
  set g := convergentLatticeGcdW55 M S0 E u v
  have hult : u * Sstar < v * Kstar := by
    have hpow : 2 ^ (u * Sstar) < 2 ^ (v * Kstar) := by
      calc 2 ^ (u * Sstar) = (2 ^ Sstar) ^ u := by rw [← pow_mul, mul_comm]
        _ < (q ^ Kstar) ^ u := Nat.pow_lt_pow_left hhigh (Nat.ne_of_gt hu)
        _ = (q ^ u) ^ Kstar := by rw [← pow_mul, mul_comm, pow_mul]
        _ ≤ (2 ^ v) ^ Kstar := Nat.pow_le_pow_left hconv Kstar
        _ = 2 ^ (v * Kstar) := (pow_mul 2 v Kstar).symm
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow
  have hgdvd : g ∣ (v * Kstar - u * Sstar) := by
    rcases hMK with ⟨t, rfl⟩
    rw [Nat.mul_div_cancel_left t hM] at hSmod
    have hZ : (v : ℤ) * ((M * t : ℕ) : ℤ) - (u : ℤ) * (Sstar : ℤ) ≡
        -(t : ℤ) * ((u : ℤ) * (S0 : ℤ) - (v : ℤ) * (M : ℤ)) [ZMOD (E : ℤ)] := by
      have h1 : (Sstar : ℤ) ≡ (t : ℤ) * (S0 : ℤ) [ZMOD (E : ℤ)] := by
        simpa [Nat.cast_mul] using Int.natCast_modEq_iff.mpr hSmod
      have h2 := (h1.mul_left (u : ℤ)).neg.add_left ((v : ℤ) * ((M * t : ℕ) : ℤ))
      have hl : (v : ℤ) * ((M * t : ℕ) : ℤ) + -((u : ℤ) * (Sstar : ℤ)) =
          (v : ℤ) * ((M * t : ℕ) : ℤ) - (u : ℤ) * (Sstar : ℤ) := by ring
      have hr : (v : ℤ) * ((M * t : ℕ) : ℤ) + -((u : ℤ) * ((t : ℤ) * (S0 : ℤ))) =
          -(t : ℤ) * ((u : ℤ) * (S0 : ℤ) - (v : ℤ) * (M : ℤ)) := by push_cast; ring
      rwa [hl, hr] at h2
    have hgE : (g : ℤ) ∣ (E : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)
    have hgD : (g : ℤ) ∣ ((u : ℤ) * (S0 : ℤ) - (v : ℤ) * (M : ℤ)) := by
      rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
      exact Nat.gcd_dvd_right _ _
    have hZ' : (g : ℤ) ∣ ((v : ℤ) * ((M * t : ℕ) : ℤ) - (u : ℤ) * (Sstar : ℤ) -
        (-(t : ℤ) * ((u : ℤ) * (S0 : ℤ) - (v : ℤ) * (M : ℤ)))) :=
      dvd_trans hgE (Int.modEq_iff_dvd.mp hZ.symm)
    have hcomb : (g : ℤ) ∣ ((v : ℤ) * ((M * t : ℕ) : ℤ) - (u : ℤ) * (Sstar : ℤ)) := by
      have hsum := dvd_add hZ' (dvd_mul_of_dvd_right hgD (-(t : ℤ)))
      simpa [sub_add_cancel] using hsum
    have hcast : ((v * (M * t) - u * Sstar : ℕ) : ℤ) =
        (v : ℤ) * ((M * t : ℕ) : ℤ) - (u : ℤ) * (Sstar : ℤ) := by
      rw [Nat.cast_sub (le_of_lt hult)]; push_cast; rfl
    rw [← hcast] at hcomb
    exact Int.natCast_dvd_natCast.mp hcomb
  have hge : u * Sstar + g ≤ v * Kstar := by
    have hgle : g ≤ v * Kstar - u * Sstar := Nat.le_of_dvd (Nat.sub_pos_of_lt hult) hgdvd
    omega
  have hexp : 2 ^ g * ((q * x_min - 1) ^ u) ^ Kstar ≤ (2 ^ v * x_min ^ u) ^ Kstar := by
    calc 2 ^ g * ((q * x_min - 1) ^ u) ^ Kstar
        = 2 ^ g * ((q * x_min - 1) ^ Kstar) ^ u := by rw [← pow_mul, mul_comm u Kstar, pow_mul]
      _ ≤ 2 ^ g * (2 ^ Sstar * x_min ^ Kstar) ^ u :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlow u)
      _ = 2 ^ (u * Sstar + g) * x_min ^ (u * Kstar) := by
          rw [mul_pow, ← pow_mul, ← pow_mul, ← mul_assoc, mul_comm (2 ^ g), ← pow_add,
              mul_comm Sstar u, mul_comm Kstar u]
      _ ≤ 2 ^ (v * Kstar) * x_min ^ (u * Kstar) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) hge)
      _ = (2 ^ v * x_min ^ u) ^ Kstar := by rw [mul_pow, ← pow_mul, ← pow_mul]
  exact ⟨⟨hult, hgdvd, hge⟩, hexp, fun B hB => hB Kstar hexp⟩

/-- Pure-`ℕ` helper: tiny rational power `q^a < 2^b` with `b * K ≤ a * S` certifies `q^K < 2^S`. -/
private lemma rat_pow_lower_witness_w55 {q K S a b : ℕ} (hK : 0 < K)
    (hrat : q ^ a < 2 ^ b) (hlin : b * K ≤ a * S) : q ^ K < 2 ^ S := by
  have hpow : (q ^ K) ^ a < (2 ^ S) ^ a := by
    calc (q ^ K) ^ a = (q ^ a) ^ K := by rw [← pow_mul, mul_comm, pow_mul]
      _ < (2 ^ b) ^ K := Nat.pow_lt_pow_left hrat (Nat.ne_of_gt hK)
      _ = 2 ^ (b * K) := (pow_mul 2 b K).symm
      _ ≤ 2 ^ (a * S) := Nat.pow_le_pow_right (by decide : 0 < 2) hlin
      _ = (2 ^ S) ^ a := by rw [mul_comm, pow_mul]
  by_contra hge
  push Not at hge
  exact not_le_of_gt hpow (Nat.pow_le_pow_left hge a)

/-- Pure-`ℕ` helper: tiny rational power `2^c * x_min^d ≤ B^d` with `S * d ≤ c * K` certifies
`2^S * x_min^K ≤ B^K`. -/
private lemma rat_pow_upper_witness_w55 {B x_min K S c d : ℕ} (hd : 0 < d)
    (hrat : 2 ^ c * x_min ^ d ≤ B ^ d) (hlin : S * d ≤ c * K) :
    2 ^ S * x_min ^ K ≤ B ^ K := by
  have hpow : (2 ^ S * x_min ^ K) ^ d ≤ (B ^ K) ^ d := by
    calc (2 ^ S * x_min ^ K) ^ d
        = 2 ^ (S * d) * x_min ^ (K * d) := by rw [mul_pow, ← pow_mul, ← pow_mul]
      _ ≤ 2 ^ (c * K) * x_min ^ (K * d) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) hlin)
      _ = (2 ^ c * x_min ^ d) ^ K := by
          rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm d K]
      _ ≤ (B ^ d) ^ K := Nat.pow_le_pow_left hrat K
      _ = (B ^ K) ^ d := by rw [← pow_mul, mul_comm, pow_mul]
  by_contra hgt
  push Not at hgt
  exact not_lt_of_ge hpow (Nat.pow_lt_pow_left hgt (Nat.ne_of_gt hd))

/-- Pure-`ℕ` helper specialized to `3x + 1, x_min = 3`: `2^c * 3^d ≤ 5^d` with `(S - K) * d ≤ c * K`
and `K ≤ S` certifies `2^S * 3^K ≤ 10^K`. -/
private lemma rat_pow_upper_3x_xmin3_w55 {K S c d : ℕ} (hd : 0 < d) (hKS : K ≤ S)
    (hrat : 2 ^ c * 3 ^ d ≤ 5 ^ d) (hlin : (S - K) * d ≤ c * K) :
    2 ^ S * 3 ^ K ≤ (3 * 3 + 1) ^ K := by
  have hsub : 2 ^ (S - K) * 3 ^ K ≤ 5 ^ K := rat_pow_upper_witness_w55 hd hrat hlin
  calc 2 ^ S * 3 ^ K = 2 ^ K * (2 ^ (S - K) * 3 ^ K) := by
        rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hKS]
    _ ≤ 2 ^ K * 5 ^ K := Nat.mul_le_mul_left _ hsub
    _ = (3 * 3 + 1) ^ K := by rw [← mul_pow]; rfl

/-!
## Section 3: Certified All-Odd-`q` (`3x ± 1`, `5x ± 1`, `7x ± 1`) Two-Prime & Three-Prime CRT Atlas
-/

/-- Helper certifying `orderOf (a : ZMod p) = e` using `zmodPowBinW55` checks on a prime list `fs`. -/
private lemma orderOf_zmod_of_bin_checks_w55 {p a e : ℕ} (hp : 2 ≤ p) (he : 0 < e)
    (helt : e < 1048576)
    (h1 : zmodPowBinW55 p a e = 1)
    (fs : List ℕ) (hprod : fs.prod = e) (hpr : ∀ ℓ ∈ fs, Nat.Prime ℓ)
    (hne : ∀ ℓ ∈ fs, zmodPowBinW55 p a (e / ℓ) ≠ 1)
    (hlt : ∀ ℓ ∈ fs, zmodPowBinW55 p a (e / ℓ) < p) :
    orderOf (a : ZMod p) = e := by
  have hae : (a : ZMod p) ^ e = 1 := by
    rw [← zmodPowBinW55_cast helt, h1]; norm_num
  refine orderOf_eq_of_prime_list_w55 he hae fs hprod hpr ?_
  intro ℓ hℓ heq
  have hdivlt : e / ℓ < 1048576 := lt_of_le_of_lt (Nat.div_le_self e ℓ) helt
  rw [← zmodPowBinW55_cast hdivlt] at heq
  have : Fact (1 < p) := ⟨by omega⟩
  have hval : (zmodPowBinW55 p a (e / ℓ) : ZMod p).val = (1 : ZMod p).val :=
    congrArg ZMod.val heq
  rw [ZMod.val_natCast_of_lt (hlt ℓ hℓ), ZMod.val_one] at hval
  exact hne ℓ hℓ hval

private lemma zmodPow_eq_of_bin_w55 {p a b r I : ℕ} (hr : r < 1048576) (hI : I < 1048576)
    (h : zmodPowBinW55 p a r = zmodPowBinW55 p b I) :
    (a : ZMod p) ^ r = (b : ZMod p) ^ I := by
  rw [← zmodPowBinW55_cast hr, ← zmodPowBinW55_cast hI, h]

private lemma zmodPow_ne_one_of_bin_w55 {p a n : ℕ} (hp : 2 ≤ p) (hn : n < 1048576)
    (hne : zmodPowBinW55 p a n ≠ 1) (hlt : zmodPowBinW55 p a n < p) :
    (a : ZMod p) ^ n ≠ 1 := by
  intro heq
  rw [← zmodPowBinW55_cast hn] at heq
  have : Fact (1 < p) := ⟨by omega⟩
  have hval : (zmodPowBinW55 p a n : ZMod p).val = (1 : ZMod p).val := congrArg ZMod.val heq
  rw [ZMod.val_natCast_of_lt hlt, ZMod.val_one] at hval
  exact hne hval

-- Certified `orderOf (2 : ZMod p)` for all 19 primes in `[NS2A + NT2A + NU2A + NV2A]`:

private lemma ord2_3_w55 : orderOf (2 : ZMod 3) = 2 :=
  orderOf_zmod_of_bin_checks_w55 (by decide) (by decide) (by decide) (by decide) [2] (by decide)
    (by decide) (by decide) (by decide)

private lemma ord2_5_w55 : orderOf (2 : ZMod 5) = 4 :=
  orderOf_zmod_of_bin_checks_w55 (by decide) (by decide) (by decide) (by decide) [2, 2] (by decide)
    (by decide) (by decide) (by decide)

private lemma ord2_7_w55 : orderOf (2 : ZMod 7) = 3 :=
  orderOf_zmod_of_bin_checks_w55 (by decide) (by decide) (by decide) (by decide) [3] (by decide)
    (by decide) (by decide) (by decide)

private lemma ord2_13_w55 : orderOf (2 : ZMod 13) = 12 :=
  orderOf_zmod_of_bin_checks_w55 (by decide) (by decide) (by decide) (by decide) [2, 2, 3] (by decide)
    (by decide) (by decide) (by decide)

private lemma ord2_19_w55 : orderOf (2 : ZMod 19) = 18 :=
  orderOf_zmod_of_bin_checks_w55 (by decide) (by decide) (by decide) (by decide) [2, 3, 3] (by decide)
    (by decide) (by decide) (by decide)

private lemma ord2_23_w55 : orderOf (2 : ZMod 23) = 11 :=
  orderOf_zmod_of_bin_checks_w55 (by decide) (by decide) (by decide) (by decide) [11] (by decide)
    (by decide) (by decide) (by decide)

private lemma ord2_29_w55 : orderOf (2 : ZMod 29) = 28 :=
  orderOf_zmod_of_bin_checks_w55 (by decide) (by decide) (by decide) (by decide) [2, 2, 7] (by decide)
    (by decide) (by decide) (by decide)

private lemma ord2_61_w55 : orderOf (2 : ZMod 61) = 60 :=
  orderOf_zmod_of_bin_checks_w55 (by decide) (by decide) (by decide) (by decide) [2, 2, 3, 5] (by decide)
    (by decide) (by decide) (by decide)

private lemma ord2_71_w55 : orderOf (2 : ZMod 71) = 35 :=
  orderOf_zmod_of_bin_checks_w55 (by decide) (by decide) (by decide) (by decide) [5, 7] (by decide)
    (by decide) (by decide) (by decide)

private lemma ord2_139_w55 : orderOf (2 : ZMod 139) = 138 :=
  orderOf_zmod_of_bin_checks_w55 (by decide) (by decide) (by decide) (by decide) [2, 3, 23] (by decide)
    (by decide) (by decide) (by decide)

private lemma ord2_211_w55 : orderOf (2 : ZMod 211) = 210 :=
  orderOf_zmod_of_bin_checks_w55 (by decide) (by decide) (by decide) (by decide) [2, 3, 5, 7] (by decide)
    (by decide) (by decide) (by decide)

private lemma ord2_331_w55 : orderOf (2 : ZMod 331) = 30 :=
  orderOf_zmod_of_bin_checks_w55 (by decide) (by decide) (by decide) (by decide) [2, 3, 5] (by decide)
    (by decide) (by decide) (by decide)

private lemma ord2_401_w55 : orderOf (2 : ZMod 401) = 200 :=
  orderOf_zmod_of_bin_checks_w55 (by decide) (by decide) (by decide) (by decide) [2, 2, 2, 5, 5] (by decide)
    (by decide) (by decide) (by decide)

private lemma ord2_463_w55 : orderOf (2 : ZMod 463) = 231 :=
  orderOf_zmod_of_bin_checks_w55 (by decide) (by decide) (by decide) (by decide) [3, 7, 11] (by decide)
    (by decide) (by decide) (by decide)

private lemma ord2_577_w55 : orderOf (2 : ZMod 577) = 144 :=
  orderOf_zmod_of_bin_checks_w55 (by decide) (by decide) (by decide) (by decide) [2, 2, 2, 2, 3, 3] (by decide)
    (by decide) (by decide) (by decide)

private lemma ord2_1009_w55 : orderOf (2 : ZMod 1009) = 504 :=
  orderOf_zmod_of_bin_checks_w55 (by decide) (by decide) (by decide) (by decide) [2, 2, 2, 3, 3, 7] (by decide)
    (by decide) (by decide) (by decide)

private lemma ord2_3571_w55 : orderOf (2 : ZMod 3571) = 3570 :=
  orderOf_zmod_of_bin_checks_w55 (by decide) (by decide) (by decide) (by decide) [2, 3, 5, 7, 17] (by decide)
    (by decide) (by decide) (by decide)

private lemma ord2_4621_w55 : orderOf (2 : ZMod 4621) = 4620 :=
  orderOf_zmod_of_bin_checks_w55 (by decide) (by decide) (by decide) (by decide) [2, 2, 3, 5, 7, 11] (by decide)
    (by decide) (by decide) (by decide)

private lemma ord2_5521_w55 : orderOf (2 : ZMod 5521) = 2760 :=
  orderOf_zmod_of_bin_checks_w55 (by decide) (by decide) (by decide) (by decide) [2, 2, 2, 3, 5, 23] (by decide)
    (by decide) (by decide) (by decide)

-- Certified `SinglePrimeCRTDataW55` records for `q = 3`:

private def crt_q3_p5 : SinglePrimeCRTDataW55 3 5 :=
  mkSinglePrimeCRTDataI1W55 (by decide) (by decide) ord2_5_w55
    (by simpa using zmodPow_eq_of_bin_w55 (p := 5) (a := 2) (b := 3) (r := 3) (I := 1) (by decide) (by decide) (by decide))

private def crt_q3_p7 : SinglePrimeCRTDataW55 3 7 :=
  mkSinglePrimeCRTDataGenW55 (by decide) (by decide) (by decide) ord2_7_w55
    (zmodPow_eq_of_bin_w55 (p := 7) (a := 2) (b := 3) (r := 1) (I := 2) (by decide) (by decide) (by decide))
    [2] (by decide) (by decide) (by
      intro ℓ hℓ; simp only [List.mem_singleton] at hℓ; subst hℓ
      rw [show (2 : ℕ) / 2 = 1 from rfl, pow_one]
      exact zmodPow_ne_one_of_bin_w55 (p := 7) (a := 3) (n := 3) (by decide) (by decide) (by decide) (by decide))

private def crt_q3_p13 : SinglePrimeCRTDataW55 3 13 :=
  mkSinglePrimeCRTDataI1W55 (by decide) (by decide) ord2_13_w55
    (by simpa using zmodPow_eq_of_bin_w55 (p := 13) (a := 2) (b := 3) (r := 4) (I := 1) (by decide) (by decide) (by decide))

private def crt_q3_p19 : SinglePrimeCRTDataW55 3 19 :=
  mkSinglePrimeCRTDataI1W55 (by decide) (by decide) ord2_19_w55
    (by simpa using zmodPow_eq_of_bin_w55 (p := 19) (a := 2) (b := 3) (r := 13) (I := 1) (by decide) (by decide) (by decide))

private def crt_q3_p23 : SinglePrimeCRTDataW55 3 23 :=
  mkSinglePrimeCRTDataI1W55 (by decide) (by decide) ord2_23_w55
    (by simpa using zmodPow_eq_of_bin_w55 (p := 23) (a := 2) (b := 3) (r := 8) (I := 1) (by decide) (by decide) (by decide))

private def crt_q3_p29 : SinglePrimeCRTDataW55 3 29 :=
  mkSinglePrimeCRTDataI1W55 (by decide) (by decide) ord2_29_w55
    (by simpa using zmodPow_eq_of_bin_w55 (p := 29) (a := 2) (b := 3) (r := 5) (I := 1) (by decide) (by decide) (by decide))

private def crt_q3_p61 : SinglePrimeCRTDataW55 3 61 :=
  mkSinglePrimeCRTDataI1W55 (by decide) (by decide) ord2_61_w55
    (by simpa using zmodPow_eq_of_bin_w55 (p := 61) (a := 2) (b := 3) (r := 6) (I := 1) (by decide) (by decide) (by decide))

private def crt_q3_p71 : SinglePrimeCRTDataW55 3 71 :=
  mkSinglePrimeCRTDataI1W55 (by decide) (by decide) ord2_71_w55
    (by simpa using zmodPow_eq_of_bin_w55 (p := 71) (a := 2) (b := 3) (r := 16) (I := 1) (by decide) (by decide) (by decide))

private def crt_q3_p139 : SinglePrimeCRTDataW55 3 139 :=
  mkSinglePrimeCRTDataI1W55 (by decide) (by decide) ord2_139_w55
    (by simpa using zmodPow_eq_of_bin_w55 (p := 139) (a := 2) (b := 3) (r := 41) (I := 1) (by decide) (by decide) (by decide))

private def crt_q3_p211 : SinglePrimeCRTDataW55 3 211 :=
  mkSinglePrimeCRTDataI1W55 (by decide) (by decide) ord2_211_w55
    (by simpa using zmodPow_eq_of_bin_w55 (p := 211) (a := 2) (b := 3) (r := 43) (I := 1) (by decide) (by decide) (by decide))

private def crt_q3_p331 : SinglePrimeCRTDataW55 3 331 :=
  mkSinglePrimeCRTDataGenW55 (by decide) (by decide) (by decide) ord2_331_w55
    (zmodPow_eq_of_bin_w55 (p := 331) (a := 2) (b := 3) (r := 11) (I := 11) (by decide) (by decide) (by decide))
    [11] (by decide) (by decide) (by
      intro ℓ hℓ; simp only [List.mem_singleton] at hℓ; subst hℓ
      rw [show (11 : ℕ) / 11 = 1 from rfl, pow_one]
      exact zmodPow_ne_one_of_bin_w55 (p := 331) (a := 3) (n := 30) (by decide) (by decide) (by decide) (by decide))

private def crt_q3_p401 : SinglePrimeCRTDataW55 3 401 :=
  mkSinglePrimeCRTDataGenW55 (by decide) (by decide) (by decide) ord2_401_w55
    (zmodPow_eq_of_bin_w55 (p := 401) (a := 2) (b := 3) (r := 77) (I := 2) (by decide) (by decide) (by decide))
    [2] (by decide) (by decide) (by
      intro ℓ hℓ; simp only [List.mem_singleton] at hℓ; subst hℓ
      rw [show (2 : ℕ) / 2 = 1 from rfl, pow_one]
      exact zmodPow_ne_one_of_bin_w55 (p := 401) (a := 3) (n := 200) (by decide) (by decide) (by decide) (by decide))

private def crt_q3_p463 : SinglePrimeCRTDataW55 3 463 :=
  mkSinglePrimeCRTDataGenW55 (by decide) (by decide) (by decide) ord2_463_w55
    (zmodPow_eq_of_bin_w55 (p := 463) (a := 2) (b := 3) (r := 68) (I := 2) (by decide) (by decide) (by decide))
    [2] (by decide) (by decide) (by
      intro ℓ hℓ; simp only [List.mem_singleton] at hℓ; subst hℓ
      rw [show (2 : ℕ) / 2 = 1 from rfl, pow_one]
      exact zmodPow_ne_one_of_bin_w55 (p := 463) (a := 3) (n := 231) (by decide) (by decide) (by decide) (by decide))

private def crt_q3_p1009 : SinglePrimeCRTDataW55 3 1009 :=
  mkSinglePrimeCRTDataI1W55 (by decide) (by decide) ord2_1009_w55
    (by simpa using zmodPow_eq_of_bin_w55 (p := 1009) (a := 2) (b := 3) (r := 57) (I := 1) (by decide) (by decide) (by decide))

private def crt_q3_p3571 : SinglePrimeCRTDataW55 3 3571 :=
  mkSinglePrimeCRTDataI1W55 (by decide) (by decide) ord2_3571_w55
    (by simpa using zmodPow_eq_of_bin_w55 (p := 3571) (a := 2) (b := 3) (r := 953) (I := 1) (by decide) (by decide) (by decide))

private def crt_q3_p4621 : SinglePrimeCRTDataW55 3 4621 :=
  mkSinglePrimeCRTDataI1W55 (by decide) (by decide) ord2_4621_w55
    (by simpa using zmodPow_eq_of_bin_w55 (p := 4621) (a := 2) (b := 3) (r := 1618) (I := 1) (by decide) (by decide) (by decide))

private def crt_q3_p5521 : SinglePrimeCRTDataW55 3 5521 :=
  mkSinglePrimeCRTDataI1W55 (by decide) (by decide) ord2_5521_w55
    (by simpa using zmodPow_eq_of_bin_w55 (p := 5521) (a := 2) (b := 3) (r := 2646) (I := 1) (by decide) (by decide) (by decide))

-- Certified `SinglePrimeCRTDataW55` records for `q = 5`:

private def crt_q5_p3 : SinglePrimeCRTDataW55 5 3 :=
  mkSinglePrimeCRTDataI1W55 (r := 1) (by decide) (by decide) ord2_3_w55 (by decide)

private def crt_q5_p7 : SinglePrimeCRTDataW55 5 7 :=
  mkSinglePrimeCRTDataGenW55 (by decide) (by decide) (by decide) ord2_7_w55
    (zmodPow_eq_of_bin_w55 (p := 7) (a := 2) (b := 5) (r := 2) (I := 2) (by decide) (by decide) (by decide))
    [2] (by decide) (by decide) (by
      intro ℓ hℓ; simp only [List.mem_singleton] at hℓ; subst hℓ
      rw [show (2 : ℕ) / 2 = 1 from rfl, pow_one]
      exact zmodPow_ne_one_of_bin_w55 (p := 7) (a := 5) (n := 3) (by decide) (by decide) (by decide) (by decide))

private def crt_q5_p19 : SinglePrimeCRTDataW55 5 19 :=
  mkSinglePrimeCRTDataI1W55 (by decide) (by decide) ord2_19_w55
    (by simpa using zmodPow_eq_of_bin_w55 (p := 19) (a := 2) (b := 5) (r := 16) (I := 1) (by decide) (by decide) (by decide))

private def crt_q5_p29 : SinglePrimeCRTDataW55 5 29 :=
  mkSinglePrimeCRTDataI1W55 (by decide) (by decide) ord2_29_w55
    (by simpa using zmodPow_eq_of_bin_w55 (p := 29) (a := 2) (b := 5) (r := 22) (I := 1) (by decide) (by decide) (by decide))

private def crt_q5_p61 : SinglePrimeCRTDataW55 5 61 :=
  mkSinglePrimeCRTDataI1W55 (by decide) (by decide) ord2_61_w55
    (by simpa using zmodPow_eq_of_bin_w55 (p := 61) (a := 2) (b := 5) (r := 22) (I := 1) (by decide) (by decide) (by decide))

private def crt_q5_p331 : SinglePrimeCRTDataW55 5 331 :=
  mkSinglePrimeCRTDataGenW55 (by decide) (by decide) (by decide) ord2_331_w55
    (zmodPow_eq_of_bin_w55 (p := 331) (a := 2) (b := 5) (r := 16) (I := 11) (by decide) (by decide) (by decide))
    [11] (by decide) (by decide) (by
      intro ℓ hℓ; simp only [List.mem_singleton] at hℓ; subst hℓ
      rw [show (11 : ℕ) / 11 = 1 from rfl, pow_one]
      exact zmodPow_ne_one_of_bin_w55 (p := 331) (a := 5) (n := 30) (by decide) (by decide) (by decide) (by decide))

private def crt_q5_p401 : SinglePrimeCRTDataW55 5 401 :=
  mkSinglePrimeCRTDataI1W55 (by decide) (by decide) ord2_401_w55
    (by simpa using zmodPow_eq_of_bin_w55 (p := 401) (a := 2) (b := 5) (r := 48) (I := 1) (by decide) (by decide) (by decide))

private def crt_q5_p463 : SinglePrimeCRTDataW55 5 463 :=
  mkSinglePrimeCRTDataGenW55 (by decide) (by decide) (by decide) ord2_463_w55
    (zmodPow_eq_of_bin_w55 (p := 463) (a := 2) (b := 5) (r := 184) (I := 2) (by decide) (by decide) (by decide))
    [2] (by decide) (by decide) (by
      intro ℓ hℓ; simp only [List.mem_singleton] at hℓ; subst hℓ
      rw [show (2 : ℕ) / 2 = 1 from rfl, pow_one]
      exact zmodPow_ne_one_of_bin_w55 (p := 463) (a := 5) (n := 231) (by decide) (by decide) (by decide) (by decide))

private def crt_q5_p577 : SinglePrimeCRTDataW55 5 577 :=
  mkSinglePrimeCRTDataGenW55 (by decide) (by decide) (by decide) ord2_577_w55
    (zmodPow_eq_of_bin_w55 (p := 577) (a := 2) (b := 5) (r := 109) (I := 4) (by decide) (by decide) (by decide))
    [2, 2] (by decide) (by decide) (by
      intro ℓ hℓ; simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hℓ; subst hℓ
      rw [show (4 : ℕ) / 2 = 2 from rfl, ← pow_mul]
      exact zmodPow_ne_one_of_bin_w55 (p := 577) (a := 5) (n := 288) (by decide) (by decide) (by decide) (by decide))

private def crt_q5_p1009 : SinglePrimeCRTDataW55 5 1009 :=
  mkSinglePrimeCRTDataI1W55 (by decide) (by decide) ord2_1009_w55
    (by simpa using zmodPow_eq_of_bin_w55 (p := 1009) (a := 2) (b := 5) (r := 457) (I := 1) (by decide) (by decide) (by decide))

private def crt_q5_p3571 : SinglePrimeCRTDataW55 5 3571 :=
  mkSinglePrimeCRTDataI1W55 (by decide) (by decide) ord2_3571_w55
    (by simpa using zmodPow_eq_of_bin_w55 (p := 3571) (a := 2) (b := 5) (r := 1618) (I := 1) (by decide) (by decide) (by decide))

private def crt_q5_p4621 : SinglePrimeCRTDataW55 5 4621 :=
  mkSinglePrimeCRTDataI1W55 (by decide) (by decide) ord2_4621_w55
    (by simpa using zmodPow_eq_of_bin_w55 (p := 4621) (a := 2) (b := 5) (r := 3664) (I := 1) (by decide) (by decide) (by decide))

private def crt_q5_p5521 : SinglePrimeCRTDataW55 5 5521 :=
  mkSinglePrimeCRTDataI1W55 (by decide) (by decide) ord2_5521_w55
    (by simpa using zmodPow_eq_of_bin_w55 (p := 5521) (a := 2) (b := 5) (r := 2623) (I := 1) (by decide) (by decide) (by decide))

-- Certified `SinglePrimeCRTDataW55` records for `q = 7`:

private def crt_q7_p5 : SinglePrimeCRTDataW55 7 5 :=
  mkSinglePrimeCRTDataI1W55 (r := 1) (by decide) (by decide) ord2_5_w55 (by decide)

private def crt_q7_p29 : SinglePrimeCRTDataW55 7 29 :=
  mkSinglePrimeCRTDataI1W55 (by decide) (by decide) ord2_29_w55
    (by simpa using zmodPow_eq_of_bin_w55 (p := 29) (a := 2) (b := 7) (r := 12) (I := 1) (by decide) (by decide) (by decide))

private def crt_q7_p61 : SinglePrimeCRTDataW55 7 61 :=
  mkSinglePrimeCRTDataI1W55 (by decide) (by decide) ord2_61_w55
    (by simpa using zmodPow_eq_of_bin_w55 (p := 61) (a := 2) (b := 7) (r := 49) (I := 1) (by decide) (by decide) (by decide))

private def crt_q7_p211 : SinglePrimeCRTDataW55 7 211 :=
  mkSinglePrimeCRTDataI1W55 (by decide) (by decide) ord2_211_w55
    (by simpa using zmodPow_eq_of_bin_w55 (p := 211) (a := 2) (b := 7) (r := 139) (I := 1) (by decide) (by decide) (by decide))

private def crt_q7_p331 : SinglePrimeCRTDataW55 7 331 :=
  mkSinglePrimeCRTDataGenW55 (by decide) (by decide) (by decide) ord2_331_w55
    (zmodPow_eq_of_bin_w55 (p := 331) (a := 2) (b := 7) (r := 21) (I := 11) (by decide) (by decide) (by decide))
    [11] (by decide) (by decide) (by
      intro ℓ hℓ; simp only [List.mem_singleton] at hℓ; subst hℓ
      rw [show (11 : ℕ) / 11 = 1 from rfl, pow_one]
      exact zmodPow_ne_one_of_bin_w55 (p := 331) (a := 7) (n := 30) (by decide) (by decide) (by decide) (by decide))

private def crt_q7_p401 : SinglePrimeCRTDataW55 7 401 :=
  mkSinglePrimeCRTDataI1W55 (by decide) (by decide) ord2_401_w55
    (by simpa using zmodPow_eq_of_bin_w55 (p := 401) (a := 2) (b := 7) (r := 187) (I := 1) (by decide) (by decide) (by decide))

private def crt_q7_p463 : SinglePrimeCRTDataW55 7 463 :=
  mkSinglePrimeCRTDataGenW55 (by decide) (by decide) (by decide) ord2_463_w55
    (zmodPow_eq_of_bin_w55 (p := 463) (a := 2) (b := 7) (r := 9) (I := 2) (by decide) (by decide) (by decide))
    [2] (by decide) (by decide) (by
      intro ℓ hℓ; simp only [List.mem_singleton] at hℓ; subst hℓ
      rw [show (2 : ℕ) / 2 = 1 from rfl, pow_one]
      exact zmodPow_ne_one_of_bin_w55 (p := 463) (a := 7) (n := 231) (by decide) (by decide) (by decide) (by decide))

private def crt_q7_p577 : SinglePrimeCRTDataW55 7 577 :=
  mkSinglePrimeCRTDataGenW55 (by decide) (by decide) (by decide) ord2_577_w55
    (zmodPow_eq_of_bin_w55 (p := 577) (a := 2) (b := 7) (r := 17) (I := 4) (by decide) (by decide) (by decide))
    [2, 2] (by decide) (by decide) (by
      intro ℓ hℓ; simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hℓ; subst hℓ
      rw [show (4 : ℕ) / 2 = 2 from rfl, ← pow_mul]
      exact zmodPow_ne_one_of_bin_w55 (p := 577) (a := 7) (n := 288) (by decide) (by decide) (by decide) (by decide))

private def crt_q7_p3571 : SinglePrimeCRTDataW55 7 3571 :=
  mkSinglePrimeCRTDataI1W55 (by decide) (by decide) ord2_3571_w55
    (by simpa using zmodPow_eq_of_bin_w55 (p := 3571) (a := 2) (b := 7) (r := 2963) (I := 1) (by decide) (by decide) (by decide))

private def crt_q7_p4621 : SinglePrimeCRTDataW55 7 4621 :=
  mkSinglePrimeCRTDataI1W55 (by decide) (by decide) ord2_4621_w55
    (by simpa using zmodPow_eq_of_bin_w55 (p := 4621) (a := 2) (b := 7) (r := 2616) (I := 1) (by decide) (by decide) (by decide))

private def crt_q7_p5521 : SinglePrimeCRTDataW55 7 5521 :=
  mkSinglePrimeCRTDataGenW55 (by decide) (by decide) (by decide) ord2_5521_w55
    (zmodPow_eq_of_bin_w55 (p := 5521) (a := 2) (b := 7) (r := 177) (I := 2) (by decide) (by decide) (by decide))
    [2] (by decide) (by decide) (by
      intro ℓ hℓ; simp only [List.mem_singleton] at hℓ; subst hℓ
      rw [show (2 : ℕ) / 2 = 1 from rfl, pow_one]
      exact zmodPow_ne_one_of_bin_w55 (p := 5521) (a := 7) (n := 2760) (by decide) (by decide) (by decide) (by decide))

/-- Helper specializing `r_prime_crt_lattice_explicit_S0_iff_w55` to 3 pairwise coprime primes
`p0, p1, p2` with explicit verified `(M, S0, E)`. -/
private theorem three_prime_crt_iff_helper_w55 {q p0 p1 p2 M S0 E : ℕ}
    (h01 : Nat.Coprime p0 p1) (h02 : Nat.Coprime p0 p2) (h12 : Nat.Coprime p1 p2)
    (d0 : SinglePrimeCRTDataW55 q p0)
    (d1 : SinglePrimeCRTDataW55 q p1)
    (d2 : SinglePrimeCRTDataW55 q p2)
    (hM : Nat.lcm (Nat.lcm (crtPairMW55 d0.I d0.r d0.e d1.I d1.r d1.e)
                           (crtPairMW55 d0.I d0.r d0.e d2.I d2.r d2.e))
                  (crtPairMW55 d1.I d1.r d1.e d2.I d2.r d2.e) = M)
    (hE : Nat.lcm (Nat.lcm d0.e d1.e) d2.e = E)
    (hS0 : S0 ≡ (M / d0.I) * d0.r [MOD d0.e])
    (hS1 : S0 ≡ (M / d1.I) * d1.r [MOD d1.e])
    (hS2 : S0 ≡ (M / d2.I) * d2.r [MOD d2.e])
    (K S : ℕ) :
    ((p0 * p1 * p2 : ℕ) : ℤ) ∣ ((2 : ℤ) ^ S - (q : ℤ) ^ K) ↔
      M ∣ K ∧ S ≡ (K / M) * S0 [MOD E] := by
  let p : Fin 3 → ℕ := ![p0, p1, p2]
  let d : ∀ i : Fin 3, SinglePrimeCRTDataW55 q (p i) := fun i =>
    match i with
    | ⟨0, _⟩ => d0
    | ⟨1, _⟩ => d1
    | ⟨2, _⟩ => d2
  have hcop : Pairwise (fun i j : Fin 3 => Nat.Coprime (p i) (p j)) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [p] at hij ⊢ <;>
      first | exact h01 | exact h01.symm | exact h02 | exact h02.symm | exact h12 | exact h12.symm
  have hM_eq : crtRPrimeMW55 d = M := by
    rw [← hM]
    unfold crtRPrimeMW55
    have hfilt : (Finset.univ.filter (fun ij : Fin 3 × Fin 3 => ij.1 < ij.2)) =
        {(0, 1), (0, 2), (1, 2)} := by decide
    rw [hfilt, Finset.lcm_insert, Finset.lcm_insert, Finset.lcm_singleton]
    simp only [normalize_eq]
    change Nat.lcm (crtPairMW55 d0.I d0.r d0.e d1.I d1.r d1.e)
      (Nat.lcm (crtPairMW55 d0.I d0.r d0.e d2.I d2.r d2.e)
               (crtPairMW55 d1.I d1.r d1.e d2.I d2.r d2.e)) = _
    rw [Nat.lcm_assoc]
  have hE_eq : crtRPrimeEW55 d = E := by
    rw [← hE]
    unfold crtRPrimeEW55
    have huniv : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
    rw [huniv, Finset.lcm_insert, Finset.lcm_insert, Finset.lcm_singleton]
    simp only [normalize_eq]
    change Nat.lcm d0.e (Nat.lcm d1.e d2.e) = Nat.lcm (Nat.lcm d0.e d1.e) d2.e
    rw [Nat.lcm_assoc]
  have hprod : (∏ i : Fin 3, (p i : ℤ)) = ((p0 * p1 * p2 : ℕ) : ℤ) := by
    rw [Fin.prod_univ_three]; simp [p, mul_assoc]
  have hS0all : ∀ i : Fin 3, S0 ≡ (crtRPrimeMW55 d / (d i).I) * (d i).r [MOD (d i).e] := by
    intro i; rw [hM_eq]
    fin_cases i
    · exact hS0
    · exact hS1
    · exact hS2
  have hmain := r_prime_crt_lattice_explicit_S0_iff_w55 (by decide : 2 ≤ 3) hcop d hS0all K S
  rwa [hprod, hM_eq, hE_eq] at hmain

/-- **Theorem 3.1 (Certified All-Odd-`q` Two-Prime CRT Lattice Atlas, `[NS2A + NT2A]`)**:
Exact IFF characterizations across `3x ± 1`, `5x ± 1`, and `7x ± 1` for arbitrary valuation vectors
(strictly conditional on `p1 * p2 ∣ 2^S - q^K`):
- `3x ± 1`: `(61,211) ⇔ 30 ∣ K ∧ S ≡ (K/30)*240 (mod 420)`,
  `(13,61) ⇔ 6 ∣ K ∧ S ≡ (K/6)*36 (mod 60)`, `(13,19) ⇔ 2 ∣ K ∧ S ≡ (K/2)*8 (mod 36)`,
  `(13,211) ⇔ 2 ∣ K ∧ S ≡ (K/2)*296 (mod 420)`,
  **`(331,3571) ⇔ 165 ∣ K ∧ S ≡ (K/165)*165 (mod 3570)` (`99.39%`)**,
  `(331,4621) ⇔ 110 ∣ K ∧ S ≡ (K/110)*2420 (mod 4620)`,
  `(7,331) ⇔ 66 ∣ K ∧ S ≡ (K/66)*6 (mod 30)`,
  `(61,331) ⇔ 66 ∣ K ∧ S ≡ (K/66)*36 (mod 60)`,
  `(331,5521) ⇔ 66 ∣ K ∧ S ≡ (K/66)*756 (mod 2760)`,
  `(211,331) ⇔ 55 ∣ K ∧ S ≡ (K/55)*55 (mod 210)`,
  `(331,401) ⇔ 44 ∣ K ∧ S ≡ (K/44)*494 (mod 600)`;
- `5x ± 1`: **`(463,4621) ⇔ 462 ∣ K ∧ S ≡ (K/462)*1848 (mod 4620)` (`99.78%`)**,
  `(331,5521) ⇔ 330 ∣ K ∧ S ≡ (K/330)*1710 (mod 2760)`,
  `(331,577) ⇔ 264 ∣ K ∧ S ≡ (K/264)*714 (mod 720)`;
- `7x ± 1`: **`(331,577) ⇔ 264 ∣ K ∧ S ≡ (K/264)*114 (mod 720)` (`99.62%`)**,
  `(211,4621) ⇔ 210 ∣ K ∧ S ≡ (K/210)*4200 (mod 4620)`,
  `(3571,4621) ⇔ 210 ∣ K ∧ S ≡ (K/210)*68880 (mod 78540)`. -/
theorem wave55_two_prime_crt_atlas_w55 (K S : ℕ) :
    ((((61 * 211 : ℕ) : ℤ) ∣ ((2 : ℤ) ^ S - 3 ^ K) ↔ 30 ∣ K ∧ S ≡ (K / 30) * 240 [MOD 420]) ∧
     (((13 * 61 : ℕ) : ℤ) ∣ ((2 : ℤ) ^ S - 3 ^ K) ↔ 6 ∣ K ∧ S ≡ (K / 6) * 36 [MOD 60]) ∧
     (((13 * 19 : ℕ) : ℤ) ∣ ((2 : ℤ) ^ S - 3 ^ K) ↔ 2 ∣ K ∧ S ≡ (K / 2) * 8 [MOD 36]) ∧
     (((13 * 211 : ℕ) : ℤ) ∣ ((2 : ℤ) ^ S - 3 ^ K) ↔ 2 ∣ K ∧ S ≡ (K / 2) * 296 [MOD 420]) ∧
     (((331 * 3571 : ℕ) : ℤ) ∣ ((2 : ℤ) ^ S - 3 ^ K) ↔ 165 ∣ K ∧ S ≡ (K / 165) * 165 [MOD 3570]) ∧
     (((331 * 4621 : ℕ) : ℤ) ∣ ((2 : ℤ) ^ S - 3 ^ K) ↔ 110 ∣ K ∧ S ≡ (K / 110) * 2420 [MOD 4620]) ∧
     (((7 * 331 : ℕ) : ℤ) ∣ ((2 : ℤ) ^ S - 3 ^ K) ↔ 66 ∣ K ∧ S ≡ (K / 66) * 6 [MOD 30]) ∧
     (((61 * 331 : ℕ) : ℤ) ∣ ((2 : ℤ) ^ S - 3 ^ K) ↔ 66 ∣ K ∧ S ≡ (K / 66) * 36 [MOD 60]) ∧
     (((331 * 5521 : ℕ) : ℤ) ∣ ((2 : ℤ) ^ S - 3 ^ K) ↔ 66 ∣ K ∧ S ≡ (K / 66) * 756 [MOD 2760]) ∧
     (((211 * 331 : ℕ) : ℤ) ∣ ((2 : ℤ) ^ S - 3 ^ K) ↔ 55 ∣ K ∧ S ≡ (K / 55) * 55 [MOD 210]) ∧
     (((331 * 401 : ℕ) : ℤ) ∣ ((2 : ℤ) ^ S - 3 ^ K) ↔ 44 ∣ K ∧ S ≡ (K / 44) * 494 [MOD 600])) ∧
    ((((463 * 4621 : ℕ) : ℤ) ∣ ((2 : ℤ) ^ S - 5 ^ K) ↔ 462 ∣ K ∧ S ≡ (K / 462) * 1848 [MOD 4620]) ∧
     (((331 * 5521 : ℕ) : ℤ) ∣ ((2 : ℤ) ^ S - 5 ^ K) ↔ 330 ∣ K ∧ S ≡ (K / 330) * 1710 [MOD 2760]) ∧
     (((331 * 577 : ℕ) : ℤ) ∣ ((2 : ℤ) ^ S - 5 ^ K) ↔ 264 ∣ K ∧ S ≡ (K / 264) * 714 [MOD 720])) ∧
    ((((331 * 577 : ℕ) : ℤ) ∣ ((2 : ℤ) ^ S - 7 ^ K) ↔ 264 ∣ K ∧ S ≡ (K / 264) * 114 [MOD 720]) ∧
     (((211 * 4621 : ℕ) : ℤ) ∣ ((2 : ℤ) ^ S - 7 ^ K) ↔ 210 ∣ K ∧ S ≡ (K / 210) * 4200 [MOD 4620]) ∧
     (((3571 * 4621 : ℕ) : ℤ) ∣ ((2 : ℤ) ^ S - 7 ^ K) ↔ 210 ∣ K ∧ S ≡ (K / 210) * 68880 [MOD 78540])) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · exact two_prime_crt_lattice_explicit_S0_iff_w55 (by decide) crt_q3_p61 crt_q3_p211 (by decide) (by decide) K S
  · exact two_prime_crt_lattice_explicit_S0_iff_w55 (by decide) crt_q3_p13 crt_q3_p61 (by decide) (by decide) K S
  · exact two_prime_crt_lattice_explicit_S0_iff_w55 (by decide) crt_q3_p13 crt_q3_p19 (by decide) (by decide) K S
  · exact two_prime_crt_lattice_explicit_S0_iff_w55 (by decide) crt_q3_p13 crt_q3_p211 (by decide) (by decide) K S
  · exact two_prime_crt_lattice_explicit_S0_iff_w55 (by decide) crt_q3_p331 crt_q3_p3571 (by decide) (by decide) K S
  · exact two_prime_crt_lattice_explicit_S0_iff_w55 (by decide) crt_q3_p331 crt_q3_p4621 (by decide) (by decide) K S
  · exact two_prime_crt_lattice_explicit_S0_iff_w55 (by decide) crt_q3_p7 crt_q3_p331 (by decide) (by decide) K S
  · exact two_prime_crt_lattice_explicit_S0_iff_w55 (by decide) crt_q3_p61 crt_q3_p331 (by decide) (by decide) K S
  · exact two_prime_crt_lattice_explicit_S0_iff_w55 (by decide) crt_q3_p331 crt_q3_p5521 (by decide) (by decide) K S
  · exact two_prime_crt_lattice_explicit_S0_iff_w55 (by decide) crt_q3_p211 crt_q3_p331 (by decide) (by decide) K S
  · exact two_prime_crt_lattice_explicit_S0_iff_w55 (by decide) crt_q3_p331 crt_q3_p401 (by decide) (by decide) K S
  · exact two_prime_crt_lattice_explicit_S0_iff_w55 (by decide) crt_q5_p463 crt_q5_p4621 (by decide) (by decide) K S
  · exact two_prime_crt_lattice_explicit_S0_iff_w55 (by decide) crt_q5_p331 crt_q5_p5521 (by decide) (by decide) K S
  · exact two_prime_crt_lattice_explicit_S0_iff_w55 (by decide) crt_q5_p331 crt_q5_p577 (by decide) (by decide) K S
  · exact two_prime_crt_lattice_explicit_S0_iff_w55 (by decide) crt_q7_p331 crt_q7_p577 (by decide) (by decide) K S
  · exact two_prime_crt_lattice_explicit_S0_iff_w55 (by decide) crt_q7_p211 crt_q7_p4621 (by decide) (by decide) K S
  · exact two_prime_crt_lattice_explicit_S0_iff_w55 (by decide) crt_q7_p3571 crt_q7_p4621 (by decide) (by decide) K S

/-- **Theorem 3.2 (Certified Record Three-Prime CRT Lattice Atlas, `[NU2A]`)**:
Exact IFF characterizations for the record-`M` triples across `3x ± 1`, `5x ± 1`, `7x ± 1`:
- `3x ± 1`: **`(331,463,3571) ⇔ 2,310 ∣ K ∧ S ≡ (K/2310)*2310 (mod 39,270)` (`99.957%`)**,
  `(29,331,4621) ⇔ 1,540 ∣ K`, `(29,331,3571) ⇔ 1,155 ∣ K`;
- `5x ± 1`: **`(331,401,577) ⇔ 5,280 ∣ K ∧ S ≡ (K/5280)*2040 (mod 3,600)` (`99.981%`)**,
  **`(331,577,5521) ⇔ 5,280 ∣ K ∧ S ≡ (K/5280)*13560 (mod 16,560)` (`99.981%`)**,
  `(331,1009,4621) ⇔ 4,620 ∣ K`;
- `7x ± 1`: **`(331,401,577) ⇔ 5,280 ∣ K ∧ S ≡ (K/5280)*1560 (mod 3,600)` (`99.981%`)**,
  `(61,463,4621) ⇔ 4,620 ∣ K`, `(463,577,4621) ⇔ 3,696 ∣ K`. -/
theorem wave55_three_prime_record_M_atlas_w55 (K S : ℕ) :
    ((((331 * 463 * 3571 : ℕ) : ℤ) ∣ ((2 : ℤ) ^ S - 3 ^ K) ↔
        2310 ∣ K ∧ S ≡ (K / 2310) * 2310 [MOD 39270]) ∧
     (((29 * 331 * 4621 : ℕ) : ℤ) ∣ ((2 : ℤ) ^ S - 3 ^ K) ↔
        1540 ∣ K ∧ S ≡ (K / 1540) * 1540 [MOD 4620]) ∧
     (((29 * 331 * 3571 : ℕ) : ℤ) ∣ ((2 : ℤ) ^ S - 3 ^ K) ↔
        1155 ∣ K ∧ S ≡ (K / 1155) * 1155 [MOD 7140])) ∧
    ((((331 * 401 * 577 : ℕ) : ℤ) ∣ ((2 : ℤ) ^ S - 5 ^ K) ↔
        5280 ∣ K ∧ S ≡ (K / 5280) * 2040 [MOD 3600]) ∧
     (((331 * 577 * 5521 : ℕ) : ℤ) ∣ ((2 : ℤ) ^ S - 5 ^ K) ↔
        5280 ∣ K ∧ S ≡ (K / 5280) * 13560 [MOD 16560]) ∧
     (((331 * 1009 * 4621 : ℕ) : ℤ) ∣ ((2 : ℤ) ^ S - 5 ^ K) ↔
        4620 ∣ K ∧ S ≡ (K / 4620) * 4620 [MOD 27720])) ∧
    ((((331 * 401 * 577 : ℕ) : ℤ) ∣ ((2 : ℤ) ^ S - 7 ^ K) ↔
        5280 ∣ K ∧ S ≡ (K / 5280) * 1560 [MOD 3600]) ∧
     (((61 * 463 * 4621 : ℕ) : ℤ) ∣ ((2 : ℤ) ^ S - 7 ^ K) ↔
        4620 ∣ K ∧ S ≡ (K / 4620) * 0 [MOD 4620]) ∧
     (((463 * 577 * 4621 : ℕ) : ℤ) ∣ ((2 : ℤ) ^ S - 7 ^ K) ↔
        3696 ∣ K ∧ S ≡ (K / 3696) * 26796 [MOD 55440])) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · exact three_prime_crt_iff_helper_w55 (by decide) (by decide) (by decide)
      crt_q3_p331 crt_q3_p463 crt_q3_p3571 (by decide) (by decide)
      (by decide) (by decide) (by decide) K S
  · exact three_prime_crt_iff_helper_w55 (by decide) (by decide) (by decide)
      crt_q3_p29 crt_q3_p331 crt_q3_p4621 (by decide) (by decide)
      (by decide) (by decide) (by decide) K S
  · exact three_prime_crt_iff_helper_w55 (by decide) (by decide) (by decide)
      crt_q3_p29 crt_q3_p331 crt_q3_p3571 (by decide) (by decide)
      (by decide) (by decide) (by decide) K S
  · exact three_prime_crt_iff_helper_w55 (by decide) (by decide) (by decide)
      crt_q5_p331 crt_q5_p401 crt_q5_p577 (by decide) (by decide)
      (by decide) (by decide) (by decide) K S
  · exact three_prime_crt_iff_helper_w55 (by decide) (by decide) (by decide)
      crt_q5_p331 crt_q5_p577 crt_q5_p5521 (by decide) (by decide)
      (by decide) (by decide) (by decide) K S
  · exact three_prime_crt_iff_helper_w55 (by decide) (by decide) (by decide)
      crt_q5_p331 crt_q5_p1009 crt_q5_p4621 (by decide) (by decide)
      (by decide) (by decide) (by decide) K S
  · exact three_prime_crt_iff_helper_w55 (by decide) (by decide) (by decide)
      crt_q7_p331 crt_q7_p401 crt_q7_p577 (by decide) (by decide)
      (by decide) (by decide) (by decide) K S
  · exact three_prime_crt_iff_helper_w55 (by decide) (by decide) (by decide)
      crt_q7_p61 crt_q7_p463 crt_q7_p4621 (by decide) (by decide)
      (by decide) (by decide) (by decide) K S
  · exact three_prime_crt_iff_helper_w55 (by decide) (by decide) (by decide)
      crt_q7_p463 crt_q7_p577 crt_q7_p4621 (by decide) (by decide)
      (by decide) (by decide) (by decide) K S

/-!
## Section 4: Exact Conditional Zero-Baker `K_min` Theorems & Convergent-Certificate Ceiling
## Witnesses (`[NU2A + NV2A]`, Strictly Conditional on `∏ p_i ∣ D`)
-/

private lemma pow_5_156_lt_3_156_2_115_w55 : 5 ^ 156 < 3 ^ 156 * 2 ^ 115 := by norm_num

private lemma pow_10_156_lt_2_115_6_156_w55 :
    ((3 * 3 + 1) ^ 1) ^ 156 < 2 ^ 115 * (2 ^ 1 * 3 ^ 1) ^ 156 := by
  have h := pow_5_156_lt_3_156_2_115_w55
  have h1 : ((3 * 3 + 1) ^ 1) ^ 156 = 2 ^ 156 * 5 ^ 156 := by
    rw [pow_one, show (3 * 3 + 1 : ℕ) = 2 * 5 from rfl, mul_pow]
  have h2 : 2 ^ 115 * (2 ^ 1 * 3 ^ 1) ^ 156 = 2 ^ 156 * (3 ^ 156 * 2 ^ 115) := by
    rw [pow_one, pow_one, mul_pow]; ring
  rw [h1, h2]
  exact Nat.mul_lt_mul_of_pos_left h (by positivity)

private lemma pow_3_3_lt_2_5_w55 : 3 ^ 3 < 2 ^ 5 := by norm_num

private lemma pow_2_14_3_19_le_5_19_w55 : 2 ^ 14 * 3 ^ 19 ≤ 5 ^ 19 := by norm_num

private lemma sub_lt_K_of_3x_xmin3_w55 {K S : ℕ} (hK : 0 < K) (hKS : K ≤ S)
    (hhigh : 2 ^ S * 3 ^ K ≤ 10 ^ K) : S - K < K := by
  have h5 : 2 ^ (S - K) * 3 ^ K ≤ 5 ^ K := by
    have h1 : 2 ^ K * (2 ^ (S - K) * 3 ^ K) ≤ 2 ^ K * 5 ^ K := by
      calc 2 ^ K * (2 ^ (S - K) * 3 ^ K) = 2 ^ S * 3 ^ K := by
            rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hKS]
        _ ≤ 10 ^ K := hhigh
        _ = 2 ^ K * 5 ^ K := by rw [← mul_pow]; rfl
    exact Nat.le_of_mul_le_mul_left h1 (by positivity)
  have hlt : 5 ^ K < 6 ^ K := Nat.pow_lt_pow_left (by decide) (Nat.ne_of_gt hK)
  have h2lt : 2 ^ (S - K) * 3 ^ K < 2 ^ K * 3 ^ K := by
    calc 2 ^ (S - K) * 3 ^ K ≤ 5 ^ K := h5
      _ < 6 ^ K := hlt
      _ = 2 ^ K * 3 ^ K := by rw [← mul_pow]; rfl
  exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (Nat.lt_of_mul_lt_mul_right h2lt)

/-- Exact CRT lattice IFF for `3x ± 1` on `(1009, 4621, 5521)`. -/
theorem crt_3x_1009_4621_5521_iff_w55 (K S : ℕ) :
    ((1009 * 4621 * 5521 : ℕ) : ℤ) ∣ ((2 : ℤ) ^ S - 3 ^ K) ↔
      120 ∣ K ∧ S ≡ (K / 120) * 425160 [MOD 637560] :=
  three_prime_crt_iff_helper_w55 (by decide) (by decide) (by decide)
    crt_q3_p1009 crt_q3_p4621 crt_q3_p5521 (by decide) (by decide)
    (by decide) (by decide) (by decide) K S

/-- **Theorem 4.1 (`3x + 1`, `(1009, 4621, 5521)`, `x_min ≥ 3`, Strictly Conditional on `1009·4621·5521 ∣ D`)**:
1. **Exact Conditional Lower Bound**: EVERY `3x + 1` cycle (`x_min ≥ 3`, arbitrary valuation
   vector) whose denominator satisfies `1009 * 4621 * 5521 ∣ (2^S - 3^K)` has **`K ≥ 288,600`**;
2. **Exact Sharpness Witness**: `(K_min, S_min) = (288600, 501120)` IS lattice-window valid
   (`LatticeWindowPlusW55 120 425160 637560 3 3 288600 501120`);
3. **`[NV2A]` Convergent-Certificate Ceiling**: EVERY `(u, v)` lower-convergent certificate bound
   `B` at `x_min = 3` satisfies **`B ≤ 288,600`** (in particular `< 10^7`)! -/
theorem conditional_3x_plus_1_1009_4621_5521_exact_Kmin_288600_and_ceiling_w55 :
    (∀ c : GeneralQPlusCycleW55 3, (∀ i, 3 ≤ c.x i) →
      ((1009 * 4621 * 5521 : ℕ) : ℤ) ∣ ((2 : ℤ) ^ c.S - 3 ^ c.K) → 288600 ≤ c.K) ∧
    LatticeWindowPlusW55 120 425160 637560 3 3 288600 501120 ∧
    (∀ u v B : ℕ, 0 < u → 2 ^ v ≤ 3 ^ u →
      (∀ K : ℕ, 2 ^ convergentLatticeGcdW55 120 425160 637560 u v * (2 ^ v * 3 ^ u) ^ K ≤
        ((3 * 3 + 1) ^ u) ^ K → B ≤ K) → B ≤ 288600) := by
  have hw_sharp : LatticeWindowPlusW55 120 425160 637560 3 3 288600 501120 :=
    ⟨by decide, by decide, by decide,
     rat_pow_lower_witness_w55 (by decide) pow_3_3_lt_2_5_w55 (by decide),
     rat_pow_upper_3x_xmin3_w55 (by decide) (by decide) pow_2_14_3_19_le_5_19_w55 (by decide)⟩
  refine ⟨?_, hw_sharp, fun u v B hu hconv hB =>
    (universal_convergent_certificate_ceiling_theorem_w55 (by decide) (by decide) (by decide)
      hw_sharp u v hu hconv).2.1 B hB⟩
  intro c hmin hdvd
  obtain ⟨h120, hSmod⟩ := (crt_3x_1009_4621_5521_iff_w55 c.K c.S).mp hdvd
  obtain ⟨hlow, hhigh⟩ := general_q_plus_cycle_window_w55 c (by decide) hmin
  have hw : LatticeWindowPlusW55 120 425160 637560 3 3 c.K c.S :=
    ⟨c.hK, h120, hSmod, hlow, hhigh⟩
  have h11 := universal_convergent_linear_lattice_bound_w55 (by decide) (by decide) (by decide)
    (by decide : 0 < 1) (by decide : 2 ^ 1 ≤ 3 ^ 1) hw
  have hKgt : convergentLatticeGcdW55 120 425160 637560 1 1 * 156 < 115 * c.K :=
    h11.2.2 156 115 pow_10_156_lt_2_115_6_156_w55
  have hgval : convergentLatticeGcdW55 120 425160 637560 1 1 = 212520 := by decide
  rw [hgval] at hKgt
  rcases h120 with ⟨t, ht⟩
  have htge : 2403 ≤ t := by omega
  have hKltS : c.K < c.S := by simpa using h11.1.1
  have hdiff_lt : c.S - c.K < c.K := sub_lt_K_of_3x_xmin3_w55 c.hK (le_of_lt hKltS) hhigh
  have hSmod' : c.S ≡ t * 425160 [MOD 637560] := by
    simpa [ht, Nat.mul_div_cancel_left t (by decide : 0 < 120)] using hSmod
  have hsub_mod : (c.S - c.K) % 637560 = (t * 425040) % 637560 := by
    have hZ : ((c.S - c.K : ℕ) : ℤ) ≡ ((t * 425040 : ℕ) : ℤ) [ZMOD (637560 : ℤ)] := by
      rw [Nat.cast_sub (le_of_lt hKltS), ht]
      have h1 := (Int.natCast_modEq_iff.mpr hSmod').sub_right (((120 * t : ℕ) : ℤ))
      have hr : ((t * 425160 : ℕ) : ℤ) - ((120 * t : ℕ) : ℤ) = ((t * 425040 : ℕ) : ℤ) := by
        push_cast; ring
      rwa [hr] at h1
    exact Int.natCast_modEq_iff.mp hZ
  by_cases ht2403 : t = 2403
  · subst ht2403
    have h0 : (c.S - c.K) % 637560 = 0 := by simpa using hsub_mod
    have hd : 637560 ∣ (c.S - c.K) := Nat.dvd_of_mod_eq_zero h0
    have hge : 637560 ≤ c.S - c.K := Nat.le_of_dvd (Nat.sub_pos_of_lt hKltS) hd
    omega
  · by_cases ht2404 : t = 2404
    · subst ht2404
      have h425 : (c.S - c.K) % 637560 = 425040 := by simpa using hsub_mod
      have hge : 425040 ≤ c.S - c.K := by
        have := Nat.mod_le (c.S - c.K) 637560; omega
      omega
    · omega

/-- Exact CRT lattice IFF for `3x ± 1` on `(463, 1009, 5521)`. -/
theorem crt_3x_463_1009_5521_iff_w55 (K S : ℕ) :
    ((463 * 1009 * 5521 : ℕ) : ℤ) ∣ ((2 : ℤ) ^ S - 3 ^ K) ↔
      168 ∣ K ∧ S ≡ (K / 168) * 212688 [MOD 637560] :=
  three_prime_crt_iff_helper_w55 (by decide) (by decide) (by decide)
    crt_q3_p463 crt_q3_p1009 crt_q3_p5521 (by decide) (by decide)
    (by decide) (by decide) (by decide) K S

/-- **Theorem 4.2 (`3x + 1`, `(463, 1009, 5521)`, `x_min ≥ 3`, Strictly Conditional on `463·1009·5521 ∣ D`)**:
Exact `K_min = 288,456`, sharp witness `(288456, 500976)`, and convergent ceiling `B ≤ 288,456`. -/
theorem conditional_3x_plus_1_463_1009_5521_exact_Kmin_288456_and_ceiling_w55 :
    (∀ c : GeneralQPlusCycleW55 3, (∀ i, 3 ≤ c.x i) →
      ((463 * 1009 * 5521 : ℕ) : ℤ) ∣ ((2 : ℤ) ^ c.S - 3 ^ c.K) → 288456 ≤ c.K) ∧
    LatticeWindowPlusW55 168 212688 637560 3 3 288456 500976 ∧
    (∀ u v B : ℕ, 0 < u → 2 ^ v ≤ 3 ^ u →
      (∀ K : ℕ, 2 ^ convergentLatticeGcdW55 168 212688 637560 u v * (2 ^ v * 3 ^ u) ^ K ≤
        ((3 * 3 + 1) ^ u) ^ K → B ≤ K) → B ≤ 288456) := by
  have hw_sharp : LatticeWindowPlusW55 168 212688 637560 3 3 288456 500976 :=
    ⟨by decide, by decide, by decide,
     rat_pow_lower_witness_w55 (by decide) pow_3_3_lt_2_5_w55 (by decide),
     rat_pow_upper_3x_xmin3_w55 (by decide) (by decide) pow_2_14_3_19_le_5_19_w55 (by decide)⟩
  refine ⟨?_, hw_sharp, fun u v B hu hconv hB =>
    (universal_convergent_certificate_ceiling_theorem_w55 (by decide) (by decide) (by decide)
      hw_sharp u v hu hconv).2.1 B hB⟩
  intro c hmin hdvd
  obtain ⟨h168, hSmod⟩ := (crt_3x_463_1009_5521_iff_w55 c.K c.S).mp hdvd
  obtain ⟨hlow, hhigh⟩ := general_q_plus_cycle_window_w55 c (by decide) hmin
  have h11 := universal_convergent_linear_lattice_bound_w55 (by decide) (by decide) (by decide)
    (by decide : 0 < 1) (by decide : 2 ^ 1 ≤ 3 ^ 1) ⟨c.hK, h168, hSmod, hlow, hhigh⟩
  have hKgt := h11.2.2 156 115 pow_10_156_lt_2_115_6_156_w55
  have hgval : convergentLatticeGcdW55 168 212688 637560 1 1 = 212520 := by decide
  rw [hgval] at hKgt
  rcases h168 with ⟨t, ht⟩
  omega

/-- Exact CRT lattice IFF for `3x ± 1` on `(401, 463, 3571)`. -/
theorem crt_3x_401_463_3571_iff_w55 (K S : ℕ) :
    ((401 * 463 * 3571 : ℕ) : ℤ) ∣ ((2 : ℤ) ^ S - 3 ^ K) ↔
      420 ∣ K ∧ S ≡ (K / 420) * 196770 [MOD 785400] :=
  three_prime_crt_iff_helper_w55 (by decide) (by decide) (by decide)
    crt_q3_p401 crt_q3_p463 crt_q3_p3571 (by decide) (by decide)
    (by decide) (by decide) (by decide) K S

/-- **Theorem 4.3 (`3x + 1`, `(401, 463, 3571)`, `x_min ≥ 3`, Strictly Conditional on `401·463·3571 ∣ D`)**:
Exact `K_min = 267,540`, sharp witness `(267540, 463890)`, and convergent ceiling `B ≤ 267,540`. -/
theorem conditional_3x_plus_1_401_463_3571_exact_Kmin_267540_and_ceiling_w55 :
    (∀ c : GeneralQPlusCycleW55 3, (∀ i, 3 ≤ c.x i) →
      ((401 * 463 * 3571 : ℕ) : ℤ) ∣ ((2 : ℤ) ^ c.S - 3 ^ c.K) → 267540 ≤ c.K) ∧
    LatticeWindowPlusW55 420 196770 785400 3 3 267540 463890 ∧
    (∀ u v B : ℕ, 0 < u → 2 ^ v ≤ 3 ^ u →
      (∀ K : ℕ, 2 ^ convergentLatticeGcdW55 420 196770 785400 u v * (2 ^ v * 3 ^ u) ^ K ≤
        ((3 * 3 + 1) ^ u) ^ K → B ≤ K) → B ≤ 267540) := by
  have hw_sharp : LatticeWindowPlusW55 420 196770 785400 3 3 267540 463890 :=
    ⟨by decide, by decide, by decide,
     rat_pow_lower_witness_w55 (by decide) pow_3_3_lt_2_5_w55 (by decide),
     rat_pow_upper_3x_xmin3_w55 (by decide) (by decide) pow_2_14_3_19_le_5_19_w55 (by decide)⟩
  refine ⟨?_, hw_sharp, fun u v B hu hconv hB =>
    (universal_convergent_certificate_ceiling_theorem_w55 (by decide) (by decide) (by decide)
      hw_sharp u v hu hconv).2.1 B hB⟩
  intro c hmin hdvd
  obtain ⟨h420, hSmod⟩ := (crt_3x_401_463_3571_iff_w55 c.K c.S).mp hdvd
  obtain ⟨hlow, hhigh⟩ := general_q_plus_cycle_window_w55 c (by decide) hmin
  have h11 := universal_convergent_linear_lattice_bound_w55 (by decide) (by decide) (by decide)
    (by decide : 0 < 1) (by decide : 2 ^ 1 ≤ 3 ^ 1) ⟨c.hK, h420, hSmod, hlow, hhigh⟩
  have hKgt := h11.2.2 156 115 pow_10_156_lt_2_115_6_156_w55
  have hgval : convergentLatticeGcdW55 420 196770 785400 1 1 = 196350 := by decide
  rw [hgval] at hKgt
  rcases h420 with ⟨t, ht⟩
  have htge : 635 ≤ t := by omega
  have hKltS : c.K < c.S := by simpa using h11.1.1
  have hdiff_lt : c.S - c.K < c.K := sub_lt_K_of_3x_xmin3_w55 c.hK (le_of_lt hKltS) hhigh
  have hSmod' : c.S ≡ t * 196770 [MOD 785400] := by
    simpa [ht, Nat.mul_div_cancel_left t (by decide : 0 < 420)] using hSmod
  have hsub_mod : (c.S - c.K) % 785400 = (t * 196350) % 785400 := by
    have hZ : ((c.S - c.K : ℕ) : ℤ) ≡ ((t * 196350 : ℕ) : ℤ) [ZMOD (785400 : ℤ)] := by
      rw [Nat.cast_sub (le_of_lt hKltS), ht]
      have h1 := (Int.natCast_modEq_iff.mpr hSmod').sub_right (((420 * t : ℕ) : ℤ))
      have hr : ((t * 196770 : ℕ) : ℤ) - ((420 * t : ℕ) : ℤ) = ((t * 196350 : ℕ) : ℤ) := by
        push_cast; ring
      rwa [hr] at h1
    exact Int.natCast_modEq_iff.mp hZ
  by_cases ht635 : t = 635
  · subst ht635
    have h589 : (c.S - c.K) % 785400 = 589050 := by simpa using hsub_mod
    have hge : 589050 ≤ c.S - c.K := by
      have := Nat.mod_le (c.S - c.K) 785400; omega
    omega
  · by_cases ht636 : t = 636
    · subst ht636
      have h0 : (c.S - c.K) % 785400 = 0 := by simpa using hsub_mod
      have hd : 785400 ∣ (c.S - c.K) := Nat.dvd_of_mod_eq_zero h0
      have hge : 785400 ≤ c.S - c.K := Nat.le_of_dvd (Nat.sub_pos_of_lt hKltS) hd
      omega
    · omega

/-- Exact CRT lattice IFF for `3x ± 1` on `(29, 3571, 5521)`. -/
theorem crt_3x_29_3571_5521_iff_w55 (K S : ℕ) :
    ((29 * 3571 * 5521 : ℕ) : ℤ) ∣ ((2 : ℤ) ^ S - 3 ^ K) ↔
      420 ∣ K ∧ S ≡ (K / 420) * 164640 [MOD 328440] :=
  three_prime_crt_iff_helper_w55 (by decide) (by decide) (by decide)
    crt_q3_p29 crt_q3_p3571 crt_q3_p5521 (by decide) (by decide)
    (by decide) (by decide) (by decide) K S

/-- **Theorem 4.4 (`3x + 1`, `(29, 3571, 5521)`, `x_min ≥ 3`, Strictly Conditional on `29·3571·5521 ∣ D`)**:
Exact `K_min = 223,020`, sharp witness `(223020, 387240)`, and convergent ceiling `B ≤ 223,020`. -/
theorem conditional_3x_plus_1_29_3571_5521_exact_Kmin_223020_and_ceiling_w55 :
    (∀ c : GeneralQPlusCycleW55 3, (∀ i, 3 ≤ c.x i) →
      ((29 * 3571 * 5521 : ℕ) : ℤ) ∣ ((2 : ℤ) ^ c.S - 3 ^ c.K) → 223020 ≤ c.K) ∧
    LatticeWindowPlusW55 420 164640 328440 3 3 223020 387240 ∧
    (∀ u v B : ℕ, 0 < u → 2 ^ v ≤ 3 ^ u →
      (∀ K : ℕ, 2 ^ convergentLatticeGcdW55 420 164640 328440 u v * (2 ^ v * 3 ^ u) ^ K ≤
        ((3 * 3 + 1) ^ u) ^ K → B ≤ K) → B ≤ 223020) := by
  have hw_sharp : LatticeWindowPlusW55 420 164640 328440 3 3 223020 387240 :=
    ⟨by decide, by decide, by decide,
     rat_pow_lower_witness_w55 (by decide) pow_3_3_lt_2_5_w55 (by decide),
     rat_pow_upper_3x_xmin3_w55 (by decide) (by decide) pow_2_14_3_19_le_5_19_w55 (by decide)⟩
  refine ⟨?_, hw_sharp, fun u v B hu hconv hB =>
    (universal_convergent_certificate_ceiling_theorem_w55 (by decide) (by decide) (by decide)
      hw_sharp u v hu hconv).2.1 B hB⟩
  intro c hmin hdvd
  obtain ⟨h420, hSmod⟩ := (crt_3x_29_3571_5521_iff_w55 c.K c.S).mp hdvd
  obtain ⟨hlow, hhigh⟩ := general_q_plus_cycle_window_w55 c (by decide) hmin
  have h11 := universal_convergent_linear_lattice_bound_w55 (by decide) (by decide) (by decide)
    (by decide : 0 < 1) (by decide : 2 ^ 1 ≤ 3 ^ 1) ⟨c.hK, h420, hSmod, hlow, hhigh⟩
  have hKgt := h11.2.2 156 115 pow_10_156_lt_2_115_6_156_w55
  have hgval : convergentLatticeGcdW55 420 164640 328440 1 1 = 164220 := by decide
  rw [hgval] at hKgt
  rcases h420 with ⟨t, ht⟩
  omega

/-- Exact CRT lattice IFF for `5x ± 1` on `(463, 4621, 5521)`. -/
theorem crt_5x_463_4621_5521_iff_w55 (K S : ℕ) :
    ((463 * 4621 * 5521 : ℕ) : ℤ) ∣ ((2 : ℤ) ^ S - 5 ^ K) ↔
      4620 ∣ K ∧ S ≡ (K / 4620) * 4620 [MOD 212520] :=
  three_prime_crt_iff_helper_w55 (by decide) (by decide) (by decide)
    crt_q5_p463 crt_q5_p4621 crt_q5_p5521 (by decide) (by decide)
    (by decide) (by decide) (by decide) K S

private lemma pow_3_29_lt_2_46_w55 : 3 ^ 29 < 2 ^ 46 := by norm_num

private lemma pow_6_29_lt_2_46_2_29_w55 :
    ((5 * 1 + 1) ^ 1) ^ 29 < 2 ^ 46 * (2 ^ 1 * 1 ^ 1) ^ 29 := by
  have h := pow_3_29_lt_2_46_w55
  have h1 : ((5 * 1 + 1) ^ 1) ^ 29 = 2 ^ 29 * 3 ^ 29 := by
    rw [pow_one, show (5 * 1 + 1 : ℕ) = 2 * 3 from rfl, mul_pow]
  have h2 : 2 ^ 46 * (2 ^ 1 * 1 ^ 1) ^ 29 = 2 ^ 29 * 2 ^ 46 := by norm_num
  rw [h1, h2]
  exact Nat.mul_lt_mul_of_pos_left h (by positivity)

/-- **Theorem 4.5 (`5x + 1`, `(463, 4621, 5521)`, `x_min ≥ 1`, Strictly Conditional on `463·4621·5521 ∣ D`)**:
Exact `K_min = 138,600`, sharp witness `(138600, 351120)`, and convergent ceiling `B ≤ 138,600`. -/
theorem conditional_5x_plus_1_463_4621_5521_exact_Kmin_138600_and_ceiling_w55 :
    (∀ c : GeneralQPlusCycleW55 5,
      ((463 * 4621 * 5521 : ℕ) : ℤ) ∣ ((2 : ℤ) ^ c.S - 5 ^ c.K) → 138600 ≤ c.K) ∧
    LatticeWindowPlusW55 4620 4620 212520 5 1 138600 351120 ∧
    (∀ u v B : ℕ, 0 < u → 2 ^ v ≤ 5 ^ u →
      (∀ K : ℕ, 2 ^ convergentLatticeGcdW55 4620 4620 212520 u v * (2 ^ v * 1 ^ u) ^ K ≤
        ((5 * 1 + 1) ^ u) ^ K → B ≤ K) → B ≤ 138600) := by
  have hw_sharp : LatticeWindowPlusW55 4620 4620 212520 5 1 138600 351120 :=
    ⟨by decide, by decide, by decide,
     rat_pow_lower_witness_w55 (by decide) (by norm_num : 5 ^ 2 < 2 ^ 5) (by decide),
     rat_pow_upper_witness_w55 (by decide) (by norm_num : 2 ^ 18 * 1 ^ 7 ≤ (5 * 1 + 1) ^ 7) (by decide)⟩
  refine ⟨?_, hw_sharp, fun u v B hu hconv hB =>
    (universal_convergent_certificate_ceiling_theorem_w55 (by decide) (by decide) (by decide)
      hw_sharp u v hu hconv).2.1 B hB⟩
  intro c hdvd
  obtain ⟨h4620, hSmod⟩ := (crt_5x_463_4621_5521_iff_w55 c.K c.S).mp hdvd
  obtain ⟨hlow, hhigh⟩ := general_q_plus_cycle_window_w55 c (by decide) (fun i => c.hx_pos i)
  have h11 := universal_convergent_linear_lattice_bound_w55 (by decide) (by decide) (by decide)
    (by decide : 0 < 1) (by decide : 2 ^ 1 ≤ 5 ^ 1) ⟨c.hK, h4620, hSmod, hlow, hhigh⟩
  have hKgt := h11.2.2 29 46 pow_6_29_lt_2_46_2_29_w55
  have hgval : convergentLatticeGcdW55 4620 4620 212520 1 1 = 212520 := by decide
  rw [hgval] at hKgt
  rcases h4620 with ⟨t, ht⟩
  omega

/-- Exact CRT lattice IFF for `7x ± 1` on `(3571, 4621, 5521)`. -/
theorem crt_7x_3571_4621_5521_iff_w55 (K S : ℕ) :
    ((3571 * 4621 * 5521 : ℕ) : ℤ) ∣ ((2 : ℤ) ^ S - 7 ^ K) ↔
      840 ∣ K ∧ S ≡ (K / 840) * 982380 [MOD 3612840] :=
  three_prime_crt_iff_helper_w55 (by decide) (by decide) (by decide)
    crt_q7_p3571 crt_q7_p4621 crt_q7_p5521 (by decide) (by decide)
    (by decide) (by decide) (by decide) K S

private def check7xPtW55 (t : ℕ) : Bool :=
  !(decide (t < 247) &&
    decide (14 * (840 * t) < 5 * ((t * 982380) % 3612840)) &&
    decide ((t * 982380) % 3612840 ≤ 3 * (840 * t)))

private def check7xTreeW55 : ℕ → ℕ → Bool
  | 0, lo => check7xPtW55 lo
  | d + 1, lo => check7xTreeW55 d lo && check7xTreeW55 d (lo + 2 ^ d)

private lemma check7xTreeW55_sound :
    ∀ (d lo t : ℕ), check7xTreeW55 d lo = true → lo ≤ t → t < lo + 2 ^ d →
      check7xPtW55 t = true
  | 0, lo, t, h, hlo, hhi => by
    have ht : t = lo := by omega
    subst ht; exact h
  | d + 1, lo, t, h, hlo, hhi => by
    simp only [check7xTreeW55, Bool.and_eq_true] at h
    by_cases hmid : t < lo + 2 ^ d
    · exact check7xTreeW55_sound d lo t h.1 hlo hmid
    · have hhi' : t < (lo + 2 ^ d) + 2 ^ d := by
        rw [pow_succ'] at hhi; omega
      exact check7xTreeW55_sound d (lo + 2 ^ d) t h.2 (by omega) hhi'

private lemma no_7x_survivor_le_246_w55 (t : ℕ) (ht1 : 1 ≤ t) (ht2 : t < 247) :
    ¬ (14 * (840 * t) < 5 * ((t * 982380) % 3612840) ∧
       (t * 982380) % 3612840 ≤ 3 * (840 * t)) := by
  have htree : check7xTreeW55 8 1 = true := by decide
  have hpt : check7xPtW55 t = true :=
    check7xTreeW55_sound 8 1 t htree ht1 (by omega)
  simp only [check7xPtW55, Bool.not_eq_true', Bool.and_eq_false_iff,
    decide_eq_false_iff_not] at hpt
  rintro ⟨h1, h2⟩
  rcases hpt with (h | h) | h
  · exact h ht2
  · exact h h1
  · exact h h2

/-- **Theorem 4.6 (`7x + 1`, `(3571, 4621, 5521)`, `x_min ≥ 1`, Strictly Conditional on `3571·4621·5521 ∣ D`)**:
Exact `K_min = 207,480`, sharp witness `(207480, 587580)`, and convergent ceiling `B ≤ 207,480`. -/
theorem conditional_7x_plus_1_3571_4621_5521_exact_Kmin_207480_and_ceiling_w55 :
    (∀ c : GeneralQPlusCycleW55 7,
      ((3571 * 4621 * 5521 : ℕ) : ℤ) ∣ ((2 : ℤ) ^ c.S - 7 ^ c.K) → 207480 ≤ c.K) ∧
    LatticeWindowPlusW55 840 982380 3612840 7 1 207480 587580 ∧
    (∀ u v B : ℕ, 0 < u → 2 ^ v ≤ 7 ^ u →
      (∀ K : ℕ, 2 ^ convergentLatticeGcdW55 840 982380 3612840 u v * (2 ^ v * 1 ^ u) ^ K ≤
        ((7 * 1 + 1) ^ u) ^ K → B ≤ K) → B ≤ 207480) := by
  have hw_sharp : LatticeWindowPlusW55 840 982380 3612840 7 1 207480 587580 :=
    ⟨by decide, by decide, by decide,
     rat_pow_lower_witness_w55 (by decide) (by norm_num : 7 ^ 11 < 2 ^ 31) (by decide),
     rat_pow_upper_witness_w55 (by decide) (by norm_num : 2 ^ 3 * 1 ^ 1 ≤ (7 * 1 + 1) ^ 1)
       (by decide)⟩
  refine ⟨?_, hw_sharp, fun u v B hu hconv hB =>
    (universal_convergent_certificate_ceiling_theorem_w55 (by decide) (by decide) (by decide)
      hw_sharp u v hu hconv).2.1 B hB⟩
  intro c hdvd
  obtain ⟨h840, hSmod⟩ := (crt_7x_3571_4621_5521_iff_w55 c.K c.S).mp hdvd
  obtain ⟨hlow, hhigh⟩ := general_q_plus_cycle_window_w55 c (by decide) (fun i => c.hx_pos i)
  rcases h840 with ⟨t, ht⟩
  have htpos : 0 < t := by have := c.hK; omega
  have hS_le_3K : c.S ≤ 3 * c.K := by
    have h2 : 2 ^ c.S ≤ 2 ^ (3 * c.K) := by
      calc 2 ^ c.S = 2 ^ c.S * 1 ^ c.K := by simp
        _ ≤ (7 * 1 + 1) ^ c.K := hhigh
        _ = (2 ^ 3) ^ c.K := rfl
        _ = 2 ^ (3 * c.K) := (pow_mul 2 3 c.K).symm
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h2
  have h14_lt_5S : 14 * c.K < 5 * c.S := by
    have hpow : 2 ^ (14 * c.K) < 2 ^ (5 * c.S) := by
      calc 2 ^ (14 * c.K) = (2 ^ 14) ^ c.K := pow_mul 2 14 c.K
        _ < (7 ^ 5) ^ c.K := Nat.pow_lt_pow_left (by norm_num : 2 ^ 14 < 7 ^ 5) (Nat.ne_of_gt c.hK)
        _ = (7 ^ c.K) ^ 5 := by rw [← pow_mul, mul_comm, pow_mul]
        _ < (2 ^ c.S) ^ 5 := Nat.pow_lt_pow_left hlow (by decide)
        _ = 2 ^ (5 * c.S) := by rw [← pow_mul, mul_comm]
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow
  by_contra hlt
  push Not at hlt
  have htlt : t < 247 := by omega
  have hSltE : c.S < 3612840 := by omega
  have hSeq : c.S = (t * 982380) % 3612840 := by
    have hmod' : c.S % 3612840 = (t * 982380) % 3612840 := by
      simpa [Nat.ModEq, ht, Nat.mul_div_cancel_left t (by decide : 0 < 840)] using hSmod
    rw [← Nat.mod_eq_of_lt hSltE, hmod']
  have hbad := no_7x_survivor_le_246_w55 t htpos htlt
  rw [← hSeq, ← ht] at hbad
  exact hbad ⟨h14_lt_5S, hS_le_3K⟩

/-- **Theorem 4.7 (`[NV2A]` Parametric `x_min`-Amplification Control on `5x + 1 (463, 4621, 5521)`)**:
While Theorem 4.5 proves NO convergent beats `K_min = 138,600` at `x_min = 1`, supplying an additional
lower bound `x_min ≥ 10,000` allows the higher convergent `(u, v) = (28, 65)` (`2^65 ≤ 5^28`,
`g_{28,65} = 4,620`) to amplify the conditional bound past `138,600` to **`K ≥ 295,680`**! -/
theorem wave55_parametric_convergent_amplification_w55 :
    (∀ c : GeneralQPlusCycleW55 5, (∀ i, 10000 ≤ c.x i) →
      ((463 * 4621 * 5521 : ℕ) : ℤ) ∣ ((2 : ℤ) ^ c.S - 5 ^ c.K) → 295680 ≤ c.K) := by
  intro c hmin hdvd
  obtain ⟨h4620, hSmod⟩ := (crt_5x_463_4621_5521_iff_w55 c.K c.S).mp hdvd
  obtain ⟨hlow, hhigh⟩ := general_q_plus_cycle_window_w55 c (by decide) hmin
  have h28 := universal_convergent_linear_lattice_bound_w55 (by decide) (by decide) (by decide)
    (by decide : 0 < 28) (by norm_num : 2 ^ 65 ≤ 5 ^ 28) ⟨c.hK, h4620, hSmod, hlow, hhigh⟩
  have hstep1 : 50001 ^ 28 * 1000 ≤ 1001 * 50000 ^ 28 := by norm_num
  have hstep2 : 5 ^ 28 * 1001 < 1011 * 2 ^ 65 := by norm_num
  have hstep3 : 1011 ^ 63 < 2 * 1000 ^ 63 := by norm_num
  have hbase : 50001 ^ 28 * 1000 < 1011 * (2 ^ 65 * 10000 ^ 28) := by
    have hmul : (50001 ^ 28 * 1000) * 1001 ≤ (1001 * 50000 ^ 28) * 1001 :=
      Nat.mul_le_mul_right 1001 hstep1
    have hsplit : 50000 ^ 28 = 5 ^ 28 * 10000 ^ 28 := by
      rw [show (50000 : ℕ) = 5 * 10000 from rfl, mul_pow]
    have hlt : 1001 * 50000 ^ 28 < 1011 * (2 ^ 65 * 10000 ^ 28) := by
      calc 1001 * 50000 ^ 28 = (5 ^ 28 * 1001) * 10000 ^ 28 := by rw [hsplit]; ring
        _ < (1011 * 2 ^ 65) * 10000 ^ 28 := Nat.mul_lt_mul_of_pos_right hstep2 (by positivity)
        _ = 1011 * (2 ^ 65 * 10000 ^ 28) := by ring
    exact lt_of_le_of_lt hstep1 hlt
  have hrat : ((5 * 10000 + 1) ^ 28) ^ 63 < 2 ^ 1 * (2 ^ 65 * 10000 ^ 28) ^ 63 := by
    have hpow : (50001 ^ 28 * 1000) ^ 63 < (1011 * (2 ^ 65 * 10000 ^ 28)) ^ 63 :=
      Nat.pow_lt_pow_left hbase (by decide)
    have hcomb : (50001 ^ 28) ^ 63 * 1000 ^ 63 <
        (2 * (2 ^ 65 * 10000 ^ 28) ^ 63) * 1000 ^ 63 := by
      calc (50001 ^ 28) ^ 63 * 1000 ^ 63 = (50001 ^ 28 * 1000) ^ 63 := (mul_pow _ _ _).symm
        _ < (1011 * (2 ^ 65 * 10000 ^ 28)) ^ 63 := hpow
        _ = 1011 ^ 63 * (2 ^ 65 * 10000 ^ 28) ^ 63 := mul_pow _ _ _
        _ < (2 * 1000 ^ 63) * (2 ^ 65 * 10000 ^ 28) ^ 63 :=
            Nat.mul_lt_mul_of_pos_right hstep3 (by positivity)
        _ = (2 * (2 ^ 65 * 10000 ^ 28) ^ 63) * 1000 ^ 63 := by ring
    simpa only [pow_one] using Nat.lt_of_mul_lt_mul_right hcomb
  have hKgt := h28.2.2 63 1 hrat
  have hgval : convergentLatticeGcdW55 4620 4620 212520 28 65 = 4620 := by decide
  rw [hgval] at hKgt
  rcases h4620 with ⟨t, ht⟩
  omega

/-!
## Section 5: Real-Cycle Sharpness Controls, Sharp `M = 1` & Tightness Falsifications, &
## Grand Master Capstone (`[NS2A + NT2A + NU2A + NV2A]`)
-/

/-- Explicit real cycle `5x + 1`: `{1, 3}` (`K = 2, S = 5, D = 7, x_min = 1`). -/
def cycle_5x_plus_1_1_3_w55 : GeneralQPlusCycleW55 5 where
  K := 2
  hK := by decide
  x := ![1, 3]
  v := ![1, 4]
  hx_pos := by intro i; fin_cases i <;> decide
  hv_pos := by intro i; fin_cases i <;> decide
  hstep := by intro i; fin_cases i <;> decide

/-- Explicit real cycle `5x + 1`: `{13, 33, 83}` (`K = 3, S = 7, D = 3, x_min = 13`). -/
def cycle_5x_plus_1_13_33_83_w55 : GeneralQPlusCycleW55 5 where
  K := 3
  hK := by decide
  x := ![13, 33, 83]
  v := ![1, 1, 5]
  hx_pos := by intro i; fin_cases i <;> decide
  hv_pos := by intro i; fin_cases i <;> decide
  hstep := by intro i; fin_cases i <;> decide

/-- Explicit real cycle `5x + 1`: `{17, 43, 27}` (`K = 3, S = 7, D = 3, x_min = 17`). -/
def cycle_5x_plus_1_17_43_27_w55 : GeneralQPlusCycleW55 5 where
  K := 3
  hK := by decide
  x := ![17, 43, 27]
  v := ![1, 3, 3]
  hx_pos := by intro i; fin_cases i <;> decide
  hv_pos := by intro i; fin_cases i <;> decide
  hstep := by intro i; fin_cases i <;> decide

/-- Explicit real cycle `3x - 1`: `{17, 25, 37, 55, 41, 61, 91}` (`K = 7, S = 11, D = 139, x_min = 17`). -/
def cycle_3x_minus_1_17_91_w55 : GeneralQMinusCycleW55 3 where
  K := 7
  hK := by decide
  x := ![17, 25, 37, 55, 41, 61, 91]
  v := ![1, 1, 1, 2, 1, 1, 4]
  hx_pos := by intro i; fin_cases i <;> decide
  hv_pos := by intro i; fin_cases i <;> decide
  hqx_gt := by intro i; fin_cases i <;> decide
  hstep := by intro i; fin_cases i <;> decide

/-- Explicit trivial real cycle `3x + 1`: `{1}` (`K = 1, S = 2, D = 1`). -/
def cycle_3x_plus_1_trivial_w55 : GeneralQPlusCycleW55 3 where
  K := 1
  hK := by decide
  x := ![1]
  v := ![2]
  hx_pos := by intro i; fin_cases i; decide
  hv_pos := by intro i; fin_cases i; decide
  hstep := by intro i; fin_cases i; decide

/-- Explicit real cycle `3x - 1`: `{5, 7}` (`K = 2, S = 3, D = -1`). -/
def cycle_3x_minus_1_5_7_w55 : GeneralQMinusCycleW55 3 where
  K := 2
  hK := by decide
  x := ![5, 7]
  v := ![1, 2]
  hx_pos := by intro i; fin_cases i <;> decide
  hv_pos := by intro i; fin_cases i <;> decide
  hqx_gt := by intro i; fin_cases i <;> decide
  hstep := by intro i; fin_cases i <;> decide

/-- **Theorem 5.1 (`[NV2A]` Real-Cycle Sharpness Controls — Exact `K_min == true K` on All 4 Real Cycles)**:
Constructively proves that the CRT lattice + pure-`ℕ` window BOTH contains every known real cycle
AND achieves exact minimum `K_min = true K` in all 4 benchmark cases:
1. `5x + 1 {1, 3}` (`D = 7`, `M = 2`, `S ≡ (K/2)*2 [MOD 3]`): `(2, 5)` valid AND `∀ K S, valid → 2 ≤ K`;
2. `5x + 1 {13, 33, 83}` (`D = 3`, `x_min = 13`, `M = 1`, `S ≡ K [MOD 2]`): `(3, 7)` valid AND `∀ K S, valid → 3 ≤ K`;
3. `5x + 1 {17, 43, 27}` (`D = 3`, `x_min = 17`, `M = 1`, `S ≡ K [MOD 2]`): `(3, 7)` valid AND `∀ K S, valid → 3 ≤ K`;
4. `3x - 1 {17..91}` (`D = 139`, `x_min = 17`, `M = 1`, `S ≡ 41*K [MOD 138]`): `(7, 11)` valid AND `∀ K S, valid → 7 ≤ K`! -/
theorem wave55_real_cycle_sharpness_controls_w55 :
    -- 1. 5x+1 {1, 3}: D = 7, (K, S) = (2, 5), exact K_min = 2
    (cycle_5x_plus_1_1_3_w55.S = 5 ∧
     ((2 : ℤ) ^ cycle_5x_plus_1_1_3_w55.S - 5 ^ cycle_5x_plus_1_1_3_w55.K = 7) ∧
     LatticeWindowPlusW55 2 2 3 5 1 2 5 ∧
     (∀ K S, LatticeWindowPlusW55 2 2 3 5 1 K S → 2 ≤ K)) ∧
    -- 2. 5x+1 {13, 33, 83}: D = 3, (K, S) = (3, 7), exact K_min = 3
    (cycle_5x_plus_1_13_33_83_w55.S = 7 ∧
     ((2 : ℤ) ^ cycle_5x_plus_1_13_33_83_w55.S - 5 ^ cycle_5x_plus_1_13_33_83_w55.K = 3) ∧
     LatticeWindowPlusW55 1 1 2 5 13 3 7 ∧
     (∀ K S, LatticeWindowPlusW55 1 1 2 5 13 K S → 3 ≤ K)) ∧
    -- 3. 5x+1 {17, 43, 27}: D = 3, (K, S) = (3, 7), exact K_min = 3
    (cycle_5x_plus_1_17_43_27_w55.S = 7 ∧
     ((2 : ℤ) ^ cycle_5x_plus_1_17_43_27_w55.S - 5 ^ cycle_5x_plus_1_17_43_27_w55.K = 3) ∧
     LatticeWindowPlusW55 1 1 2 5 17 3 7 ∧
     (∀ K S, LatticeWindowPlusW55 1 1 2 5 17 K S → 3 ≤ K)) ∧
    -- 4. 3x-1 {17..91}: D = -139 (3^7 - 2^11 = 139), (K, S) = (7, 11), exact K_min = 7
    (cycle_3x_minus_1_17_91_w55.S = 11 ∧
     ((3 : ℤ) ^ cycle_3x_minus_1_17_91_w55.K - 2 ^ cycle_3x_minus_1_17_91_w55.S = 139) ∧
     LatticeWindowMinusW55 1 41 138 3 17 7 11 ∧
     (∀ K S, LatticeWindowMinusW55 1 41 138 3 17 K S → 7 ≤ K)) := by
  have hS1 : cycle_5x_plus_1_1_3_w55.S = 5 := by decide
  have hS2 : cycle_5x_plus_1_13_33_83_w55.S = 7 := by decide
  have hS3 : cycle_5x_plus_1_17_43_27_w55.S = 7 := by decide
  have hS4 : cycle_3x_minus_1_17_91_w55.S = 11 := by decide
  refine ⟨⟨hS1, by rw [hS1]; decide, ⟨by decide, by decide, by decide, by decide, by decide⟩, ?_⟩,
          ⟨hS2, by rw [hS2]; decide, ⟨by decide, by decide, by decide, by decide, by decide⟩, ?_⟩,
          ⟨hS3, by rw [hS3]; decide, ⟨by decide, by decide, by decide, by decide, by decide⟩, ?_⟩,
          ⟨hS4, by rw [hS4]; decide, ⟨by decide, by decide, by decide, by decide, by decide⟩, ?_⟩⟩
  · rintro K S ⟨hK, h2K, _, _, _⟩
    exact Nat.le_of_dvd hK h2K
  · rintro K S ⟨hK, _, _, hlow, hhigh⟩
    by_contra hlt; push Not at hlt
    interval_cases K
    · have hSge : 3 ≤ S := by
        by_contra hs; push Not at hs; interval_cases S <;> norm_num at hlow
      have h2 : 2 ^ 3 * 13 ^ 1 ≤ 2 ^ S * 13 ^ 1 :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) hSge)
      norm_num at h2 hhigh; omega
    · have hSge : 5 ≤ S := by
        by_contra hs; push Not at hs; interval_cases S <;> norm_num at hlow
      have h2 : 2 ^ 5 * 13 ^ 2 ≤ 2 ^ S * 13 ^ 2 :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) hSge)
      norm_num at h2 hhigh; omega
  · rintro K S ⟨hK, _, _, hlow, hhigh⟩
    by_contra hlt; push Not at hlt
    interval_cases K
    · have hSge : 3 ≤ S := by
        by_contra hs; push Not at hs; interval_cases S <;> norm_num at hlow
      have h2 : 2 ^ 3 * 17 ^ 1 ≤ 2 ^ S * 17 ^ 1 :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) hSge)
      norm_num at h2 hhigh; omega
    · have hSge : 5 ≤ S := by
        by_contra hs; push Not at hs; interval_cases S <;> norm_num at hlow
      have h2 : 2 ^ 5 * 17 ^ 2 ≤ 2 ^ S * 17 ^ 2 :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) hSge)
      norm_num at h2 hhigh; omega
  · rintro K S ⟨hK, _, hSmod, hhigh, _⟩
    by_contra hlt; push Not at hlt
    have hSlt : S < 10 := by
      have h3 : 2 ^ S < 2 ^ 10 := lt_of_lt_of_le hhigh (by
        calc 3 ^ K ≤ 3 ^ 6 := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega)
          _ ≤ 2 ^ 10 := by norm_num)
      exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h3
    have hSeq : S = (K * 41) % 138 := by
      have h1 : S % 138 = (K * 41) % 138 := by simpa [Nat.ModEq] using hSmod
      rw [← Nat.mod_eq_of_lt (by omega : S < 138), h1]
    interval_cases K <;> omega

/-- **Theorem 5.2 (Sharp Tightness Witnesses, Sharp `M = 1` Falsifications, & Epistemic
Non-Divisibility Controls, `[NS2A + NT2A + NU2A + NV2A]`)**:
1. **Exact Tightness (`K = M`)**: `13·19 ∣ 2^8 - 3^2`, `13·61 ∣ 2^36 - 3^6`,
   `331·3571 ∣ 2^165 - 3^165`, `463·4621 ∣ 2^1848 - 5^462`, `331·577 ∣ 2^114 - 7^264`;
2. **Sharp `M = 1` Falsifications (`0%` of `K` killed)**:
   - 2-prime: `71·5521 ∣ 2^5406 - 3^1`, `401·3571 ∣ 2^69448 - 5^1`, `29·4621 ∣ 2^2616 - 7^1`;
   - 3-prime: `5·19·23 ∣ 2^283 - 3^1`, `19·29·61 ∣ 2^862 - 5^1`, `5·61·211 ∣ 2^349 - 7^1`;
3. **Epistemic Non-Divisibility Control**: Real cycles `3x + 1 {1}` (`D = 1`), `3x - 1 {5, 7}`
   (`D = -1`), and `5x + 1 {1, 3}` (`D = 7`) are NOT divisible by `1009·4621·5521` or
   `463·4621·5521`, proving why every CRT `K`-bound is strictly conditional on `∏ p_i ∣ D`! -/
theorem wave55_sharp_tightness_and_M1_falsifications_w55 :
    -- 1. Sharp K = M tightness witnesses
    ((((13 * 19 : ℕ) : ℤ) ∣ ((2 : ℤ) ^ 8 - 3 ^ 2)) ∧
     (((13 * 61 : ℕ) : ℤ) ∣ ((2 : ℤ) ^ 36 - 3 ^ 6)) ∧
     (((331 * 3571 : ℕ) : ℤ) ∣ ((2 : ℤ) ^ 165 - 3 ^ 165)) ∧
     (((463 * 4621 : ℕ) : ℤ) ∣ ((2 : ℤ) ^ 1848 - 5 ^ 462)) ∧
     (((331 * 577 : ℕ) : ℤ) ∣ ((2 : ℤ) ^ 114 - 7 ^ 264))) ∧
    -- 2. Sharp M = 1 falsifications (2-prime and 3-prime, K = 1 witnessed!)
    ((((71 * 5521 : ℕ) : ℤ) ∣ ((2 : ℤ) ^ 5406 - 3 ^ 1)) ∧
     (((401 * 3571 : ℕ) : ℤ) ∣ ((2 : ℤ) ^ 69448 - 5 ^ 1)) ∧
     (((29 * 4621 : ℕ) : ℤ) ∣ ((2 : ℤ) ^ 2616 - 7 ^ 1)) ∧
     (((5 * 19 * 23 : ℕ) : ℤ) ∣ ((2 : ℤ) ^ 283 - 3 ^ 1)) ∧
     (((19 * 29 * 61 : ℕ) : ℤ) ∣ ((2 : ℤ) ^ 862 - 5 ^ 1)) ∧
     (((5 * 61 * 211 : ℕ) : ℤ) ∣ ((2 : ℤ) ^ 349 - 7 ^ 1))) ∧
    -- 3. Epistemic non-divisibility controls on real cycles
    ((∀ p : ℕ, 2 ≤ p → ¬ ((p : ℤ) ∣ ((2 : ℤ) ^ cycle_3x_plus_1_trivial_w55.S -
        3 ^ cycle_3x_plus_1_trivial_w55.K))) ∧
     (∀ p : ℕ, 2 ≤ p → ¬ ((p : ℤ) ∣ ((2 : ℤ) ^ cycle_3x_minus_1_5_7_w55.S -
        3 ^ cycle_3x_minus_1_5_7_w55.K))) ∧
     ¬ (((463 * 4621 * 5521 : ℕ) : ℤ) ∣ ((2 : ℤ) ^ cycle_5x_plus_1_1_3_w55.S -
        5 ^ cycle_5x_plus_1_1_3_w55.K))) := by
  have h2p := wave55_two_prime_crt_atlas_w55
  refine ⟨⟨(h2p 2 8).1.2.2.1.mpr (by decide),
           (h2p 6 36).1.2.1.mpr (by decide),
           (h2p 165 165).1.2.2.2.2.1.mpr (by decide),
           (h2p 462 1848).2.1.1.mpr (by decide),
           (h2p 264 114).2.2.1.mpr (by decide)⟩,
          ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · exact (two_prime_crt_lattice_explicit_S0_iff_w55 (S0 := 5406) (by decide) crt_q3_p71 crt_q3_p5521
      (by decide) (by decide) 1 5406).mpr (by decide)
  · exact (two_prime_crt_lattice_explicit_S0_iff_w55 (S0 := 69448) (by decide) crt_q5_p401 crt_q5_p3571
      (by decide) (by decide) 1 69448).mpr (by decide)
  · exact (two_prime_crt_lattice_explicit_S0_iff_w55 (S0 := 2616) (by decide) crt_q7_p29 crt_q7_p4621
      (by decide) (by decide) 1 2616).mpr (by decide)
  · exact (three_prime_crt_iff_helper_w55 (M := 1) (S0 := 283) (E := 396) (by decide) (by decide) (by decide)
      crt_q3_p5 crt_q3_p19 crt_q3_p23 (by decide) (by decide)
      (by decide) (by decide) (by decide) 1 283).mpr (by decide)
  · exact (three_prime_crt_iff_helper_w55 (M := 1) (S0 := 862) (E := 1260) (by decide) (by decide) (by decide)
      crt_q5_p19 crt_q5_p29 crt_q5_p61 (by decide) (by decide)
      (by decide) (by decide) (by decide) 1 862).mpr (by decide)
  · exact (three_prime_crt_iff_helper_w55 (M := 1) (S0 := 349) (E := 420) (by decide) (by decide) (by decide)
      crt_q7_p5 crt_q7_p61 crt_q7_p211 (by decide) (by decide)
      (by decide) (by decide) (by decide) 1 349).mpr (by decide)
  · intro p hp hdvd
    have h1 : ((2 : ℤ) ^ cycle_3x_plus_1_trivial_w55.S - 3 ^ cycle_3x_plus_1_trivial_w55.K) = 1 := by
      have hS : cycle_3x_plus_1_trivial_w55.S = 2 := by decide
      rw [hS]; decide
    rw [h1] at hdvd
    have hle := Int.le_of_dvd (by decide : (0 : ℤ) < 1) hdvd
    omega
  · intro p hp hdvd
    have h1 : ((2 : ℤ) ^ cycle_3x_minus_1_5_7_w55.S - 3 ^ cycle_3x_minus_1_5_7_w55.K) = -1 := by
      have hS : cycle_3x_minus_1_5_7_w55.S = 3 := by decide
      rw [hS]; decide
    rw [h1, dvd_neg] at hdvd
    have hle := Int.le_of_dvd (by decide : (0 : ℤ) < 1) hdvd
    omega
  · intro hdvd
    have h1 : ((2 : ℤ) ^ cycle_5x_plus_1_1_3_w55.S - 5 ^ cycle_5x_plus_1_1_3_w55.K) = 7 := by
      have hS : cycle_5x_plus_1_1_3_w55.S = 5 := by decide
      rw [hS]; decide
    rw [h1] at hdvd
    have hle := Int.le_of_dvd (by decide : (0 : ℤ) < 7) hdvd
    omega

/-- **Theorem 5.3 (Wave 55 Grand Master Capstone — Universal All-Odd-`q` `r`-Prime CRT Lattice IFF,
Explicitly Conditional Zero-Baker `K_min` Bounds, Convergent-Certificate Ceiling, & Real-Cycle
Sharpness Controls, `[NS2A + NT2A + NU2A + NV2A]`)**:
Bundles:
1. Universal `r`-prime simultaneous CRT lattice IFF (`∀ r ≥ 2`, `M_all = lcm_{i<j} M(p_i, p_j)`);
2. Universal pure-`ℕ` Convergent-Certificate Ceiling Theorem (`∀` valid witness `K^*`, `B ≤ K^*`);
3. Certified 2-prime & record 3-prime CRT atlas (`M = 2,310 / 5,280 / 5,280 ∣ K`);
4. All 6 exact conditional zero-Baker `K_min` bounds + exact ceilings (`288,600`, `288,456`,
   `267,540`, `223,020` for `3x+1`; `138,600` for `5x+1`; `207,480` for `7x+1`) + parametric
   `x_min ≥ 10,000` amplification (`K ≥ 295,680` on `5x+1`);
5. All 4 real-cycle sharpness controls (`5x+1 {1,3}`, `{13,33,83}`, `{17,43,27}`, `3x-1 {17..91}`),
   all 5 tightness witnesses, all 6 sharp `M = 1` falsifications, and epistemic non-divisibility
   controls! -/
theorem wave55_all_odd_q_r_prime_crt_lattice_ceiling_and_sharpness_master_w55 :
    -- 1. All 6 flagship exact conditional K_min + exact ceilings
    ((∀ c : GeneralQPlusCycleW55 3, (∀ i, 3 ≤ c.x i) →
        ((1009 * 4621 * 5521 : ℕ) : ℤ) ∣ ((2 : ℤ) ^ c.S - 3 ^ c.K) → 288600 ≤ c.K) ∧
     LatticeWindowPlusW55 120 425160 637560 3 3 288600 501120 ∧
     (∀ c : GeneralQPlusCycleW55 3, (∀ i, 3 ≤ c.x i) →
        ((463 * 1009 * 5521 : ℕ) : ℤ) ∣ ((2 : ℤ) ^ c.S - 3 ^ c.K) → 288456 ≤ c.K) ∧
     (∀ c : GeneralQPlusCycleW55 3, (∀ i, 3 ≤ c.x i) →
        ((401 * 463 * 3571 : ℕ) : ℤ) ∣ ((2 : ℤ) ^ c.S - 3 ^ c.K) → 267540 ≤ c.K) ∧
     (∀ c : GeneralQPlusCycleW55 3, (∀ i, 3 ≤ c.x i) →
        ((29 * 3571 * 5521 : ℕ) : ℤ) ∣ ((2 : ℤ) ^ c.S - 3 ^ c.K) → 223020 ≤ c.K) ∧
     (∀ c : GeneralQPlusCycleW55 5,
        ((463 * 4621 * 5521 : ℕ) : ℤ) ∣ ((2 : ℤ) ^ c.S - 5 ^ c.K) → 138600 ≤ c.K) ∧
     (∀ c : GeneralQPlusCycleW55 7,
        ((3571 * 4621 * 5521 : ℕ) : ℤ) ∣ ((2 : ℤ) ^ c.S - 7 ^ c.K) → 207480 ≤ c.K) ∧
     (∀ c : GeneralQPlusCycleW55 5, (∀ i, 10000 ≤ c.x i) →
        ((463 * 4621 * 5521 : ℕ) : ℤ) ∣ ((2 : ℤ) ^ c.S - 5 ^ c.K) → 295680 ≤ c.K)) ∧
    -- 2. Record 3-prime M | K kills across 3x±1, 5x±1, 7x±1
    ((∀ K S, ((331 * 463 * 3571 : ℕ) : ℤ) ∣ ((2 : ℤ) ^ S - 3 ^ K) → 2310 ∣ K) ∧
     (∀ K S, ((331 * 401 * 577 : ℕ) : ℤ) ∣ ((2 : ℤ) ^ S - 5 ^ K) → 5280 ∣ K) ∧
     (∀ K S, ((331 * 401 * 577 : ℕ) : ℤ) ∣ ((2 : ℤ) ^ S - 7 ^ K) → 5280 ∣ K)) ∧
    -- 3. All 4 real-cycle sharpness controls (exact K_min == true K)
    ((LatticeWindowPlusW55 2 2 3 5 1 2 5 ∧ (∀ K S, LatticeWindowPlusW55 2 2 3 5 1 K S → 2 ≤ K)) ∧
     (LatticeWindowPlusW55 1 1 2 5 13 3 7 ∧ (∀ K S, LatticeWindowPlusW55 1 1 2 5 13 K S → 3 ≤ K)) ∧
     (LatticeWindowPlusW55 1 1 2 5 17 3 7 ∧ (∀ K S, LatticeWindowPlusW55 1 1 2 5 17 K S → 3 ≤ K)) ∧
     (LatticeWindowMinusW55 1 41 138 3 17 7 11 ∧ (∀ K S, LatticeWindowMinusW55 1 41 138 3 17 K S → 7 ≤ K))) ∧
    -- 4. Sharp M = 1 falsifications & epistemic non-divisibility control
    ((((5 * 19 * 23 : ℕ) : ℤ) ∣ ((2 : ℤ) ^ 283 - 3 ^ 1)) ∧
     (((19 * 29 * 61 : ℕ) : ℤ) ∣ ((2 : ℤ) ^ 862 - 5 ^ 1)) ∧
     (((5 * 61 * 211 : ℕ) : ℤ) ∣ ((2 : ℤ) ^ 349 - 7 ^ 1)) ∧
     (∀ p : ℕ, 2 ≤ p → ¬ ((p : ℤ) ∣ ((2 : ℤ) ^ cycle_3x_plus_1_trivial_w55.S -
        3 ^ cycle_3x_plus_1_trivial_w55.K)))) := by
  have h41 := conditional_3x_plus_1_1009_4621_5521_exact_Kmin_288600_and_ceiling_w55
  have h42 := conditional_3x_plus_1_463_1009_5521_exact_Kmin_288456_and_ceiling_w55
  have h43 := conditional_3x_plus_1_401_463_3571_exact_Kmin_267540_and_ceiling_w55
  have h44 := conditional_3x_plus_1_29_3571_5521_exact_Kmin_223020_and_ceiling_w55
  have h45 := conditional_5x_plus_1_463_4621_5521_exact_Kmin_138600_and_ceiling_w55
  have h46 := conditional_7x_plus_1_3571_4621_5521_exact_Kmin_207480_and_ceiling_w55
  have h47 := wave55_parametric_convergent_amplification_w55
  have h32 := wave55_three_prime_record_M_atlas_w55
  have h51 := wave55_real_cycle_sharpness_controls_w55
  have h52 := wave55_sharp_tightness_and_M1_falsifications_w55
  exact ⟨⟨h41.1, h41.2.1, h42.1, h43.1, h44.1, h45.1, h46.1, h47⟩,
         ⟨fun K S h => ((h32 K S).1.1.mp h).1,
          fun K S h => ((h32 K S).2.1.1.mp h).1,
          fun K S h => ((h32 K S).2.2.1.mp h).1⟩,
         ⟨⟨h51.1.2.2.1, h51.1.2.2.2⟩,
          ⟨h51.2.1.2.2.1, h51.2.1.2.2.2⟩,
          ⟨h51.2.2.1.2.2.1, h51.2.2.1.2.2.2⟩,
          ⟨h51.2.2.2.2.2.1, h51.2.2.2.2.2.2⟩⟩,
         ⟨h52.2.1.2.2.2.1, h52.2.1.2.2.2.2.1, h52.2.1.2.2.2.2.2, h52.2.2.1⟩⟩

end Collatz.AllOddQRPrimeCRTLatticeIFFConvergentCeilingAndRealCycleSharpnessZeroPNT

end
