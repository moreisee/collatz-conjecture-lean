module

public import Collatz.Basic
public import Collatz.ConwayBarrier
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Conway (1987) 14-Fraction FRACTRAN `PRIMEGAME`: Exact Correctness, Closed-Form Prime Step Count, & Generalized-Collatz Universality

This standalone module proves the complete unconditional correctness of John H. Conway's (1987)
celebrated 14-fraction FRACTRAN program `PRIMEGAME` using strictly standard Lean foundations:

1. **Part 1 — Minimal-Modulus FRACTRAN ↔ Conway Linear Generalized-Collatz Embedding & 10-Prime Exponent Lockstep**:
   - Reuses `GenCollatzMap`, `FractranRule`, `FractranProg`, `FractranProg.stepOpt`, `FractranProg.step`,
     and `fractranCoeff` from `Collatz.ConwayBarrier`, upgrading the denominator product to the
     minimal LCM modulus `FractranProg.lcmModulus` and constructing the minimal linear Conway
     generalized Collatz map `FractranProg.toMinGenCollatzMap` (`m = P.lcmModulus`) with exact
     step & iterate equivalence.
   - Defines Conway's exact 14-fraction `primegame : FractranProg` and proves its minimal modulus
     equals the 10th primorial `2 * 3 * 5 * 7 * 11 * 13 * 17 * 19 * 23 * 29 = 6469693230`.
   - Defines the 10-prime exponent-vector machine `Exp10` (`decode`, `isPowTwo`, `step`) and proves
     by Unique Factorization the exact 1-to-1 lockstep `primegame.stepOpt s.decode = some s.step.decode`,
     `primegame.step^[t] s.decode = (Exp10.step^[t] s).decode`, and `IsPowTwo s.decode ↔ s.isPowTwo`.

2. **Part 2 — Exact 5-Lemma Macro-Step Engine for Conway's `PRIMEGAME`**:
   - Proves all 5 exact macro-step transitions on BOTH `Exp10` AND raw integers (`primegame.step`),
     with strict zero-intermediate-power-of-`2` invariants at every intermediate step:
     1. `primegame_init_to_loop`: `2^n * 7^k --[3*n + 2]--> 5^(n+1) * 7^n * 13` (`k < n, n ≥ 1`)
     2. `primegame_sub_reload_step`: `2^c * 5^a * 7^d * 13 --[4*d + 2]--> 2^(c+d) * 5^(a-d) * 7^d * 13` (`1 ≤ d ≤ a`)
     3. `primegame_div_mod_loop`: `5^N * 7^d * 13 --[q*(4*d + 2)]--> 2^(q*d) * 5^r * 7^d * 13` (`N = q*d + r, 1 ≤ d`)
     4. `primegame_nondiv_dec_d`: `2^(q*d) * 5^r * 7^d * 13 --[2*N + 4*r + 2]--> 5^N * 7^(d-1) * 13` (`0 < r < d`)
     5. `primegame_div_exit`: `2^N * 7^d * 13 --[2]--> 2^N * 7^(d-1)` (`1 ≤ d`, power of `2` iff `d = 1`)

3. **Part 3 — Exact Trial-Division Invariant & Conway's Full 1987 `PRIMEGAME` Correctness Theorem**:
   - Computable largest proper divisor `maxProperDiv N` with `maxProperDiv N = 1 ↔ Nat.Prime N` (`N ≥ 2`).
   - Exact candidate-test theorem `primegame_test_candidate` and global checkpoint invariant
     `primegame_checkpoint_exact` across all `n ≥ 1`.
   - Exact Power-of-2 Characterization: `∀ m ≥ 2, (∃ t, primegame.step^[t] 2 = 2^m) ↔ Nat.Prime m`.
   - Exact Timestamp Characterization: `∀ t ≥ 1, ∀ m, primegame.step^[t] 2 = 2^m ↔ Nat.Prime m ∧ t = primegameStepCount m`.
   - Strict Monotonic Prime Enumeration, Infinite Prime Hits, and Zero Composite Hits (on BOTH
     `primegame.step` AND the linear Conway generalized Collatz map `primegameCollatzMap`).

4. **Part 4 — Exact Closed-Form Prime Step Count & Verified First-10-Primes Certificates**:
   - Exact closed-form `primegameStepCount` verified for all 10 primes `2..29`:
     `(2: 19), (3: 69), (5: 280), (7: 707), (11: 2363), (13: 3876), (17: 8068), (19: 11319), (23: 19201), (29: 36866)`.

5. **Part 5 — Master Capstone**: `conway_fractran_primegame_master`.
-/

@[expose] public section

/-!
## Part 1 — Minimal-Modulus FRACTRAN ↔ Conway Generalized-Collatz Embedding & 10-Prime Exponent Lockstep
-/

section FractranMinimalEmbeddingAndExp10

/-- Minimal LCM modulus `M = lcm_{r ∈ P} r.den` of a FRACTRAN program `P`. -/
def FractranProg.lcmModulus (P : FractranProg) : ℕ :=
  P.foldr (fun f acc => Nat.lcm f.den acc) 1

theorem FractranProg.lcmModulus_pos (P : FractranProg) : 1 ≤ P.lcmModulus := by
  unfold FractranProg.lcmModulus
  induction P with
  | nil => simp
  | cons r rs ih =>
    simp only [List.foldr_cons]
    have hr : 0 < r.den := r.hden
    exact Nat.lcm_pos hr ih

theorem FractranProg.den_dvd_lcmModulus {P : FractranProg} {r : FractranRule} (hr : r ∈ P) :
    r.den ∣ P.lcmModulus := by
  unfold FractranProg.lcmModulus
  induction P with
  | nil => simp at hr
  | cons f fs ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp hr with rfl | hmem
    · exact Nat.dvd_lcm_left r.den _
    · exact dvd_trans (ih hmem) (Nat.dvd_lcm_right f.den _)

/-- General exact divisibility of `fractranCoeff M P res * res` by ANY common multiple `M` of rule denominators. -/
theorem fractranCoeff_exact_of_dvd {M : ℕ} (P : FractranProg)
    (hdvd : ∀ r ∈ P, r.den ∣ M) (res : ℕ) :
    M ∣ fractranCoeff M P res * res := by
  induction P with
  | nil =>
    simp only [fractranCoeff]
    exact dvd_mul_right M res
  | cons r rs ih =>
    simp only [fractranCoeff]
    split_ifs with h
    · have hrM : r.den ∣ M := hdvd r (by simp)
      rcases h with ⟨k, hk⟩
      have hM : r.den * (M / r.den) = M := Nat.mul_div_cancel' hrM
      have hmul : r.num * (M / r.den) * res = M * (r.num * k) := by
        rw [hk]
        calc r.num * (M / r.den) * (r.den * k) = (r.den * (M / r.den)) * (r.num * k) := by ring
          _ = M * (r.num * k) := by rw [hM]
      rw [hmul]
      exact dvd_mul_right M _
    · exact ih fun r' hr' => hdvd r' (by simp [hr'])

/-- General exact residue-only transition equation for ANY common multiple `M` of rule denominators. -/
theorem fractranCoeff_step_eq_of_dvd {M : ℕ} (hM : 1 ≤ M) (P : FractranProg)
    (hdvd : ∀ r ∈ P, r.den ∣ M) (n : ℕ) :
    (fractranCoeff M P (n % M) * n) / M = P.step n := by
  induction P with
  | nil =>
    simp only [fractranCoeff, FractranProg.step, FractranProg.stepOpt, Option.getD_none]
    exact Nat.mul_div_cancel_left n (by omega)
  | cons r rs ih =>
    have hrM : r.den ∣ M := hdvd r (by simp)
    have hdvd_mod : r.den ∣ n % M ↔ r.den ∣ n := by
      have hdm : M * (n / M) + n % M = n := Nat.div_add_mod n M
      have h1 : r.den ∣ M * (n / M) := dvd_mul_of_dvd_left hrM _
      constructor
      · intro h; rw [← hdm]; exact dvd_add h1 h
      · intro h; exact (Nat.dvd_add_right h1).mp (by rwa [hdm])
    simp only [fractranCoeff, FractranProg.step, FractranProg.stepOpt]
    by_cases h : r.den ∣ n
    · have hmod : r.den ∣ n % M := hdvd_mod.mpr h
      simp only [hmod, h, ↓reduceIte, Option.getD_some]
      have hM_eq : r.den * (M / r.den) = M := Nat.mul_div_cancel' hrM
      have hn_eq : r.den * (n / r.den) = n := Nat.mul_div_cancel' h
      have hmul : r.num * (M / r.den) * n = M * (r.num * (n / r.den)) := by
        calc r.num * (M / r.den) * n = r.num * (M / r.den) * (r.den * (n / r.den)) := by rw [hn_eq]
          _ = (r.den * (M / r.den)) * (r.num * (n / r.den)) := by ring
          _ = M * (r.num * (n / r.den)) := by rw [hM_eq]
      rw [hmul, Nat.mul_div_cancel_left _ (by omega)]
    · have hmod : ¬ (r.den ∣ n % M) := fun hm => h (hdvd_mod.mp hm)
      simp only [hmod, h, ↓reduceIte]
      exact ih fun r' hr' => hdvd r' (by simp [hr'])

/-- Minimal-modulus linear Conway generalized Collatz map (`m = P.lcmModulus`, `b ≡ 0`)
realizing ANY FRACTRAN program `P`. -/
def FractranProg.toMinGenCollatzMap (P : FractranProg) : GenCollatzMap where
  m := P.lcmModulus
  hm := P.lcmModulus_pos
  a := fun r => fractranCoeff P.lcmModulus P r.val
  b := fun _ => 0
  exact := fun r => by
    simpa only [add_zero] using fractranCoeff_exact_of_dvd P (fun r' hr' => P.den_dvd_lcmModulus hr') r.val

theorem FractranProg.toMinGenCollatzMap_isLinear (P : FractranProg) :
    P.toMinGenCollatzMap.IsLinear :=
  fun _ => rfl

theorem FractranProg.toMinGenCollatzMap_step (P : FractranProg) (n : ℕ) :
    P.toMinGenCollatzMap.step n = P.step n := by
  unfold GenCollatzMap.step FractranProg.toMinGenCollatzMap
  simp only [add_zero]
  exact fractranCoeff_step_eq_of_dvd P.lcmModulus_pos P (fun r' hr' => P.den_dvd_lcmModulus hr') n

theorem FractranProg.toMinGenCollatzMap_iterate (P : FractranProg) (t n : ℕ) :
    P.toMinGenCollatzMap.step^[t] n = P.step^[t] n := by
  induction t generalizing n with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, P.toMinGenCollatzMap_step, ih]

/-- **Conway's (1987) 14-Fraction FRACTRAN Program `PRIMEGAME`**:
`[17/91, 78/85, 19/51, 23/38, 29/33, 77/29, 95/23, 77/19, 1/17, 11/13, 13/11, 15/14, 15/2, 55/1]`. -/
def primegame : FractranProg :=
  [ ⟨17, 91, by decide⟩,
    ⟨78, 85, by decide⟩,
    ⟨19, 51, by decide⟩,
    ⟨23, 38, by decide⟩,
    ⟨29, 33, by decide⟩,
    ⟨77, 29, by decide⟩,
    ⟨95, 23, by decide⟩,
    ⟨77, 19, by decide⟩,
    ⟨1,  17, by decide⟩,
    ⟨11, 13, by decide⟩,
    ⟨13, 11, by decide⟩,
    ⟨15, 14, by decide⟩,
    ⟨15, 2,  by decide⟩,
    ⟨55, 1,  by decide⟩ ]

/-- Conway's `PRIMEGAME` as an explicit minimal-modulus linear generalized Collatz map
(`m = 6469693230 = 2·3·5·7·11·13·17·19·23·29`). -/
def primegameCollatzMap : GenCollatzMap :=
  primegame.toMinGenCollatzMap

/-- Exact minimal modulus of `PRIMEGAME`: the 10th primorial `2·3·5·7·11·13·17·19·23·29 = 6469693230`! -/
theorem primegame_lcmModulus_eq :
    primegame.lcmModulus = 2 * 3 * 5 * 7 * 11 * 13 * 17 * 19 * 23 * 29 ∧
    primegame.lcmModulus = 6469693230 ∧
    primegameCollatzMap.m = 6469693230 ∧
    primegameCollatzMap.IsLinear :=
  ⟨by decide, by decide, by decide, primegame.toMinGenCollatzMap_isLinear⟩

theorem primegame_collatz_step (n : ℕ) :
    primegameCollatzMap.step n = primegame.step n :=
  primegame.toMinGenCollatzMap_step n

theorem primegame_collatz_iterate (t n : ℕ) :
    primegameCollatzMap.step^[t] n = primegame.step^[t] n :=
  primegame.toMinGenCollatzMap_iterate t n

/-- Predicate asserting `n` is an exact power of `2` (`∃ m : ℕ, n = 2 ^ m`). -/
def IsPowTwo (n : ℕ) : Prop :=
  ∃ m : ℕ, n = 2 ^ m

/-- 10-prime exponent-vector state `(e₂, e₃, e₅, e₇, e₁₁, e₁₃, e₁₇, e₁₉, e₂₃, e₂₉)` for `PRIMEGAME`. -/
structure Exp10 where
  e2  : ℕ := 0
  e3  : ℕ := 0
  e5  : ℕ := 0
  e7  : ℕ := 0
  e11 : ℕ := 0
  e13 : ℕ := 0
  e17 : ℕ := 0
  e19 : ℕ := 0
  e23 : ℕ := 0
  e29 : ℕ := 0
  deriving DecidableEq, Repr

/-- Decode a 10-prime exponent vector into its unique positive integer `∏ p_i^{e_i}`. -/
def Exp10.decode (s : Exp10) : ℕ :=
  2 ^ s.e2 * 3 ^ s.e3 * 5 ^ s.e5 * 7 ^ s.e7 * 11 ^ s.e11 *
  13 ^ s.e13 * 17 ^ s.e17 * 19 ^ s.e19 * 23 ^ s.e23 * 29 ^ s.e29

/-- Exponent-vector characterization of being a power of `2`: all 9 odd-prime exponents vanish. -/
def Exp10.isPowTwo (s : Exp10) : Prop :=
  s.e3 = 0 ∧ s.e5 = 0 ∧ s.e7 = 0 ∧ s.e11 = 0 ∧ s.e13 = 0 ∧
  s.e17 = 0 ∧ s.e19 = 0 ∧ s.e23 = 0 ∧ s.e29 = 0

/-- Single-step exponent-vector transition matching Conway's 14 `PRIMEGAME` rules in exact priority order. -/
def Exp10.step (s : Exp10) : Exp10 :=
  if 1 ≤ s.e7 ∧ 1 ≤ s.e13 then
    { s with e7 := s.e7 - 1, e13 := s.e13 - 1, e17 := s.e17 + 1 }
  else if 1 ≤ s.e5 ∧ 1 ≤ s.e17 then
    { s with e5 := s.e5 - 1, e17 := s.e17 - 1, e2 := s.e2 + 1, e3 := s.e3 + 1, e13 := s.e13 + 1 }
  else if 1 ≤ s.e3 ∧ 1 ≤ s.e17 then
    { s with e3 := s.e3 - 1, e17 := s.e17 - 1, e19 := s.e19 + 1 }
  else if 1 ≤ s.e2 ∧ 1 ≤ s.e19 then
    { s with e2 := s.e2 - 1, e19 := s.e19 - 1, e23 := s.e23 + 1 }
  else if 1 ≤ s.e3 ∧ 1 ≤ s.e11 then
    { s with e3 := s.e3 - 1, e11 := s.e11 - 1, e29 := s.e29 + 1 }
  else if 1 ≤ s.e29 then
    { s with e29 := s.e29 - 1, e7 := s.e7 + 1, e11 := s.e11 + 1 }
  else if 1 ≤ s.e23 then
    { s with e23 := s.e23 - 1, e5 := s.e5 + 1, e19 := s.e19 + 1 }
  else if 1 ≤ s.e19 then
    { s with e19 := s.e19 - 1, e7 := s.e7 + 1, e11 := s.e11 + 1 }
  else if 1 ≤ s.e17 then
    { s with e17 := s.e17 - 1 }
  else if 1 ≤ s.e13 then
    { s with e13 := s.e13 - 1, e11 := s.e11 + 1 }
  else if 1 ≤ s.e11 then
    { s with e11 := s.e11 - 1, e13 := s.e13 + 1 }
  else if 1 ≤ s.e2 ∧ 1 ≤ s.e7 then
    { s with e2 := s.e2 - 1, e7 := s.e7 - 1, e3 := s.e3 + 1, e5 := s.e5 + 1 }
  else if 1 ≤ s.e2 then
    { s with e2 := s.e2 - 1, e3 := s.e3 + 1, e5 := s.e5 + 1 }
  else
    { s with e5 := s.e5 + 1, e11 := s.e11 + 1 }

theorem exp10_decode_pos (s : Exp10) : 0 < s.decode := by
  unfold Exp10.decode; positivity

private lemma prime_not_dvd_other_prime_pow {p q a : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hne : p ≠ q) : ¬ p ∣ q ^ a := by
  intro h
  have hdvd : p ∣ q := hp.dvd_of_dvd_pow h
  rcases hq.eq_one_or_self_of_dvd p hdvd with rfl | rfl
  · exact hp.ne_one rfl
  · exact hne rfl

private lemma prime_dvd_pow_iff_pos {p a : ℕ} (hp : Nat.Prime p) :
    p ∣ p ^ a ↔ 1 ≤ a := by
  constructor
  · intro h
    cases a with
    | zero =>
      simp only [pow_zero] at h
      exact absurd (Nat.eq_one_of_dvd_one h) hp.ne_one
    | succ a => omega
  · intro ha
    exact dvd_pow_self p (by omega)

private lemma prime_dvd_mul_iff_right {p q a m : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hne : p ≠ q) :
    p ∣ q ^ a * m ↔ p ∣ m := by
  rw [hp.dvd_mul]
  exact or_iff_right (prime_not_dvd_other_prime_pow hp hq hne)

private lemma prime_dvd_mul_iff_left {p q a m : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hne : p ≠ q) :
    p ∣ m * q ^ a ↔ p ∣ m := by
  rw [mul_comm]
  exact prime_dvd_mul_iff_right hp hq hne

/-- Helper: universal prime divisibility criterion on `Exp10.decode`. -/
private lemma exp10_prime_dvd_iff (s : Exp10) :
    (2 ∣ s.decode ↔ 1 ≤ s.e2) ∧
    (3 ∣ s.decode ↔ 1 ≤ s.e3) ∧
    (5 ∣ s.decode ↔ 1 ≤ s.e5) ∧
    (7 ∣ s.decode ↔ 1 ≤ s.e7) ∧
    (11 ∣ s.decode ↔ 1 ≤ s.e11) ∧
    (13 ∣ s.decode ↔ 1 ≤ s.e13) ∧
    (17 ∣ s.decode ↔ 1 ≤ s.e17) ∧
    (19 ∣ s.decode ↔ 1 ≤ s.e19) ∧
    (23 ∣ s.decode ↔ 1 ≤ s.e23) ∧
    (29 ∣ s.decode ↔ 1 ≤ s.e29) := by
  have p2 : Nat.Prime 2 := by decide
  have p3 : Nat.Prime 3 := by decide
  have p5 : Nat.Prime 5 := by decide
  have p7 : Nat.Prime 7 := by decide
  have p11 : Nat.Prime 11 := by decide
  have p13 : Nat.Prime 13 := by decide
  have p17 : Nat.Prime 17 := by decide
  have p19 : Nat.Prime 19 := by decide
  have p23 : Nat.Prime 23 := by decide
  have p29 : Nat.Prime 29 := by decide
  unfold Exp10.decode
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [prime_dvd_mul_iff_left p2 p29 (by decide), prime_dvd_mul_iff_left p2 p23 (by decide),
      prime_dvd_mul_iff_left p2 p19 (by decide), prime_dvd_mul_iff_left p2 p17 (by decide),
      prime_dvd_mul_iff_left p2 p13 (by decide), prime_dvd_mul_iff_left p2 p11 (by decide),
      prime_dvd_mul_iff_left p2 p7 (by decide), prime_dvd_mul_iff_left p2 p5 (by decide),
      prime_dvd_mul_iff_left p2 p3 (by decide), prime_dvd_pow_iff_pos p2]
  · rw [prime_dvd_mul_iff_left p3 p29 (by decide), prime_dvd_mul_iff_left p3 p23 (by decide),
      prime_dvd_mul_iff_left p3 p19 (by decide), prime_dvd_mul_iff_left p3 p17 (by decide),
      prime_dvd_mul_iff_left p3 p13 (by decide), prime_dvd_mul_iff_left p3 p11 (by decide),
      prime_dvd_mul_iff_left p3 p7 (by decide), prime_dvd_mul_iff_left p3 p5 (by decide),
      prime_dvd_mul_iff_right p3 p2 (by decide), prime_dvd_pow_iff_pos p3]
  · rw [prime_dvd_mul_iff_left p5 p29 (by decide), prime_dvd_mul_iff_left p5 p23 (by decide),
      prime_dvd_mul_iff_left p5 p19 (by decide), prime_dvd_mul_iff_left p5 p17 (by decide),
      prime_dvd_mul_iff_left p5 p13 (by decide), prime_dvd_mul_iff_left p5 p11 (by decide),
      prime_dvd_mul_iff_left p5 p7 (by decide)]
    simp only [p5.dvd_mul, prime_not_dvd_other_prime_pow p5 p2 (by decide),
      prime_not_dvd_other_prime_pow p5 p3 (by decide), prime_dvd_pow_iff_pos p5, false_or]
  · rw [prime_dvd_mul_iff_left p7 p29 (by decide), prime_dvd_mul_iff_left p7 p23 (by decide),
      prime_dvd_mul_iff_left p7 p19 (by decide), prime_dvd_mul_iff_left p7 p17 (by decide),
      prime_dvd_mul_iff_left p7 p13 (by decide), prime_dvd_mul_iff_left p7 p11 (by decide)]
    simp only [p7.dvd_mul, prime_not_dvd_other_prime_pow p7 p2 (by decide),
      prime_not_dvd_other_prime_pow p7 p3 (by decide),
      prime_not_dvd_other_prime_pow p7 p5 (by decide), prime_dvd_pow_iff_pos p7, false_or]
  · rw [prime_dvd_mul_iff_left p11 p29 (by decide), prime_dvd_mul_iff_left p11 p23 (by decide),
      prime_dvd_mul_iff_left p11 p19 (by decide), prime_dvd_mul_iff_left p11 p17 (by decide),
      prime_dvd_mul_iff_left p11 p13 (by decide)]
    simp only [p11.dvd_mul, prime_not_dvd_other_prime_pow p11 p2 (by decide),
      prime_not_dvd_other_prime_pow p11 p3 (by decide),
      prime_not_dvd_other_prime_pow p11 p5 (by decide),
      prime_not_dvd_other_prime_pow p11 p7 (by decide), prime_dvd_pow_iff_pos p11, false_or]
  · rw [prime_dvd_mul_iff_left p13 p29 (by decide), prime_dvd_mul_iff_left p13 p23 (by decide),
      prime_dvd_mul_iff_left p13 p19 (by decide), prime_dvd_mul_iff_left p13 p17 (by decide)]
    simp only [p13.dvd_mul, prime_not_dvd_other_prime_pow p13 p2 (by decide),
      prime_not_dvd_other_prime_pow p13 p3 (by decide),
      prime_not_dvd_other_prime_pow p13 p5 (by decide),
      prime_not_dvd_other_prime_pow p13 p7 (by decide),
      prime_not_dvd_other_prime_pow p13 p11 (by decide), prime_dvd_pow_iff_pos p13, false_or]
  · rw [prime_dvd_mul_iff_left p17 p29 (by decide), prime_dvd_mul_iff_left p17 p23 (by decide),
      prime_dvd_mul_iff_left p17 p19 (by decide)]
    simp only [p17.dvd_mul, prime_not_dvd_other_prime_pow p17 p2 (by decide),
      prime_not_dvd_other_prime_pow p17 p3 (by decide),
      prime_not_dvd_other_prime_pow p17 p5 (by decide),
      prime_not_dvd_other_prime_pow p17 p7 (by decide),
      prime_not_dvd_other_prime_pow p17 p11 (by decide),
      prime_not_dvd_other_prime_pow p17 p13 (by decide), prime_dvd_pow_iff_pos p17, false_or]
  · rw [prime_dvd_mul_iff_left p19 p29 (by decide), prime_dvd_mul_iff_left p19 p23 (by decide)]
    simp only [p19.dvd_mul, prime_not_dvd_other_prime_pow p19 p2 (by decide),
      prime_not_dvd_other_prime_pow p19 p3 (by decide),
      prime_not_dvd_other_prime_pow p19 p5 (by decide),
      prime_not_dvd_other_prime_pow p19 p7 (by decide),
      prime_not_dvd_other_prime_pow p19 p11 (by decide),
      prime_not_dvd_other_prime_pow p19 p13 (by decide),
      prime_not_dvd_other_prime_pow p19 p17 (by decide), prime_dvd_pow_iff_pos p19, false_or]
  · rw [prime_dvd_mul_iff_left p23 p29 (by decide)]
    simp only [p23.dvd_mul, prime_not_dvd_other_prime_pow p23 p2 (by decide),
      prime_not_dvd_other_prime_pow p23 p3 (by decide),
      prime_not_dvd_other_prime_pow p23 p5 (by decide),
      prime_not_dvd_other_prime_pow p23 p7 (by decide),
      prime_not_dvd_other_prime_pow p23 p11 (by decide),
      prime_not_dvd_other_prime_pow p23 p13 (by decide),
      prime_not_dvd_other_prime_pow p23 p17 (by decide),
      prime_not_dvd_other_prime_pow p23 p19 (by decide), prime_dvd_pow_iff_pos p23, false_or]
  · simp only [p29.dvd_mul, prime_not_dvd_other_prime_pow p29 p2 (by decide),
      prime_not_dvd_other_prime_pow p29 p3 (by decide),
      prime_not_dvd_other_prime_pow p29 p5 (by decide),
      prime_not_dvd_other_prime_pow p29 p7 (by decide),
      prime_not_dvd_other_prime_pow p29 p11 (by decide),
      prime_not_dvd_other_prime_pow p29 p13 (by decide),
      prime_not_dvd_other_prime_pow p29 p17 (by decide),
      prime_not_dvd_other_prime_pow p29 p19 (by decide),
      prime_not_dvd_other_prime_pow p29 p23 (by decide), prime_dvd_pow_iff_pos p29, false_or]

private lemma coprime_mul_dvd_iff {p q n : ℕ} (hcop : Nat.Coprime p q) :
    p * q ∣ n ↔ p ∣ n ∧ q ∣ n :=
  ⟨fun h => ⟨dvd_trans (dvd_mul_right p q) h, dvd_trans (dvd_mul_left q p) h⟩,
   fun ⟨hp, hq⟩ => hcop.mul_dvd_of_dvd_of_dvd hp hq⟩

private lemma mul_div_eq_of_dvd {a b n m : ℕ} (hb : 0 < b) (hdvd : b ∣ n)
    (heq : a * n = b * m) : a * (n / b) = m := by
  apply Nat.eq_of_mul_eq_mul_left hb
  calc b * (a * (n / b)) = a * (b * (n / b)) := by ring
    _ = a * n := by rw [Nat.mul_div_cancel' hdvd]
    _ = b * m := heq

/-- **Exact Power-of-2 Characterization on `Exp10`**:
`IsPowTwo s.decode ↔ s.isPowTwo` (and when `s.decode = 2^m`, `m = s.e2`)! -/
theorem exp10_decode_isPowTwo_iff (s : Exp10) :
    IsPowTwo s.decode ↔ s.isPowTwo := by
  have hdiv := exp10_prime_dvd_iff s
  constructor
  · rintro ⟨m, hm⟩
    have hno : ∀ p, Nat.Prime p → p ≠ 2 → ¬ p ∣ s.decode := fun p hp hne hd => by
      rw [hm] at hd
      exact prime_not_dvd_other_prime_pow hp (by decide : Nat.Prime 2) hne hd
    have h3 : s.e3 = 0 := by have := hno 3 (by decide) (by decide); rw [hdiv.2.1] at this; omega
    have h5 : s.e5 = 0 := by have := hno 5 (by decide) (by decide); rw [hdiv.2.2.1] at this; omega
    have h7 : s.e7 = 0 := by have := hno 7 (by decide) (by decide); rw [hdiv.2.2.2.1] at this; omega
    have h11 : s.e11 = 0 := by have := hno 11 (by decide) (by decide); rw [hdiv.2.2.2.2.1] at this; omega
    have h13 : s.e13 = 0 := by have := hno 13 (by decide) (by decide); rw [hdiv.2.2.2.2.2.1] at this; omega
    have h17 : s.e17 = 0 := by have := hno 17 (by decide) (by decide); rw [hdiv.2.2.2.2.2.2.1] at this; omega
    have h19 : s.e19 = 0 := by have := hno 19 (by decide) (by decide); rw [hdiv.2.2.2.2.2.2.2.1] at this; omega
    have h23 : s.e23 = 0 := by have := hno 23 (by decide) (by decide); rw [hdiv.2.2.2.2.2.2.2.2.1] at this; omega
    have h29 : s.e29 = 0 := by have := hno 29 (by decide) (by decide); rw [hdiv.2.2.2.2.2.2.2.2.2] at this; omega
    exact ⟨h3, h5, h7, h11, h13, h17, h19, h23, h29⟩
  · rintro ⟨h3, h5, h7, h11, h13, h17, h19, h23, h29⟩
    refine ⟨s.e2, ?_⟩
    unfold Exp10.decode
    rw [h3, h5, h7, h11, h13, h17, h19, h23, h29]
    simp

theorem exp10_decode_eq_two_pow_iff (s : Exp10) (m : ℕ) :
    s.decode = 2 ^ m ↔ s.isPowTwo ∧ s.e2 = m := by
  constructor
  · intro hm
    have hpow : s.isPowTwo := (exp10_decode_isPowTwo_iff s).mp ⟨m, hm⟩
    rcases hpow with ⟨h3, h5, h7, h11, h13, h17, h19, h23, h29⟩
    have hdec : s.decode = 2 ^ s.e2 := by
      unfold Exp10.decode; rw [h3, h5, h7, h11, h13, h17, h19, h23, h29]; simp
    have he2 : s.e2 = m := Nat.pow_right_injective (by decide : 2 ≤ 2) (hdec.symm.trans hm)
    exact ⟨⟨h3, h5, h7, h11, h13, h17, h19, h23, h29⟩, he2⟩
  · rintro ⟨⟨h3, h5, h7, h11, h13, h17, h19, h23, h29⟩, rfl⟩
    unfold Exp10.decode; rw [h3, h5, h7, h11, h13, h17, h19, h23, h29]; simp

/-- **Exact 1-to-1 Lockstep Theorem (`exp10_step_lockstep`)**:
for EVERY 10-prime exponent state `s : Exp10`, integer FRACTRAN execution of `primegame` on
`s.decode` coincides IDENTICALLY with `s.step.decode`! -/
theorem exp10_step_lockstep (s : Exp10) :
    primegame.stepOpt s.decode = some s.step.decode ∧
    primegame.step s.decode = s.step.decode := by
  have h := exp10_prime_dvd_iff s
  have d91 : 91 ∣ s.decode ↔ 1 ≤ s.e7 ∧ 1 ≤ s.e13 := by
    rw [show (91 : ℕ) = 7 * 13 by decide, coprime_mul_dvd_iff (by decide), h.2.2.2.1, h.2.2.2.2.2.1]
  have d85 : 85 ∣ s.decode ↔ 1 ≤ s.e5 ∧ 1 ≤ s.e17 := by
    rw [show (85 : ℕ) = 5 * 17 by decide, coprime_mul_dvd_iff (by decide), h.2.2.1, h.2.2.2.2.2.2.1]
  have d51 : 51 ∣ s.decode ↔ 1 ≤ s.e3 ∧ 1 ≤ s.e17 := by
    rw [show (51 : ℕ) = 3 * 17 by decide, coprime_mul_dvd_iff (by decide), h.2.1, h.2.2.2.2.2.2.1]
  have d38 : 38 ∣ s.decode ↔ 1 ≤ s.e2 ∧ 1 ≤ s.e19 := by
    rw [show (38 : ℕ) = 2 * 19 by decide, coprime_mul_dvd_iff (by decide), h.1, h.2.2.2.2.2.2.2.1]
  have d33 : 33 ∣ s.decode ↔ 1 ≤ s.e3 ∧ 1 ≤ s.e11 := by
    rw [show (33 : ℕ) = 3 * 11 by decide, coprime_mul_dvd_iff (by decide), h.2.1, h.2.2.2.2.1]
  have d14 : 14 ∣ s.decode ↔ 1 ≤ s.e2 ∧ 1 ≤ s.e7 := by
    rw [show (14 : ℕ) = 2 * 7 by decide, coprime_mul_dvd_iff (by decide), h.1, h.2.2.2.1]
  have hopt : primegame.stepOpt s.decode = some s.step.decode := by
    unfold primegame Exp10.step
    by_cases c1 : 1 ≤ s.e7 ∧ 1 ≤ s.e13
    · have hd := d91.mpr c1
      simp only [FractranProg.stepOpt, c1, hd, and_self, ↓reduceIte, Option.some.injEq]
      refine mul_div_eq_of_dvd (by decide) hd ?_
      unfold Exp10.decode; dsimp only
      conv_lhs => rw [show s.e7 = (s.e7 - 1) + 1 by omega, show s.e13 = (s.e13 - 1) + 1 by omega]
      rw [pow_succ, pow_succ, pow_succ]; ring
    · simp only [FractranProg.stepOpt, c1, d91.not.mpr c1, ↓reduceIte]
      by_cases c2 : 1 ≤ s.e5 ∧ 1 ≤ s.e17
      · have hd := d85.mpr c2
        simp only [c2, hd, and_self, ↓reduceIte, Option.some.injEq]
        refine mul_div_eq_of_dvd (by decide) hd ?_
        unfold Exp10.decode; dsimp only
        conv_lhs => rw [show s.e5 = (s.e5 - 1) + 1 by omega, show s.e17 = (s.e17 - 1) + 1 by omega]
        rw [pow_succ, pow_succ, pow_succ, pow_succ, pow_succ]; ring
      · simp only [c2, d85.not.mpr c2, ↓reduceIte]
        by_cases c3 : 1 ≤ s.e3 ∧ 1 ≤ s.e17
        · have hd := d51.mpr c3
          simp only [c3, hd, and_self, ↓reduceIte, Option.some.injEq]
          refine mul_div_eq_of_dvd (by decide) hd ?_
          unfold Exp10.decode; dsimp only
          conv_lhs => rw [show s.e3 = (s.e3 - 1) + 1 by omega, show s.e17 = (s.e17 - 1) + 1 by omega]
          rw [pow_succ, pow_succ, pow_succ]; ring
        · simp only [c3, d51.not.mpr c3, ↓reduceIte]
          by_cases c4 : 1 ≤ s.e2 ∧ 1 ≤ s.e19
          · have hd := d38.mpr c4
            simp only [c4, hd, and_self, ↓reduceIte, Option.some.injEq]
            refine mul_div_eq_of_dvd (by decide) hd ?_
            unfold Exp10.decode; dsimp only
            conv_lhs => rw [show s.e2 = (s.e2 - 1) + 1 by omega, show s.e19 = (s.e19 - 1) + 1 by omega]
            rw [pow_succ, pow_succ, pow_succ]; ring
          · simp only [c4, d38.not.mpr c4, ↓reduceIte]
            by_cases c5 : 1 ≤ s.e3 ∧ 1 ≤ s.e11
            · have hd := d33.mpr c5
              simp only [c5, hd, and_self, ↓reduceIte, Option.some.injEq]
              refine mul_div_eq_of_dvd (by decide) hd ?_
              unfold Exp10.decode; dsimp only
              conv_lhs => rw [show s.e3 = (s.e3 - 1) + 1 by omega, show s.e11 = (s.e11 - 1) + 1 by omega]
              rw [pow_succ, pow_succ, pow_succ]; ring
            · simp only [c5, d33.not.mpr c5, ↓reduceIte]
              by_cases c6 : 1 ≤ s.e29
              · have hd := h.2.2.2.2.2.2.2.2.2.mpr c6
                simp only [c6, hd, ↓reduceIte, Option.some.injEq]
                refine mul_div_eq_of_dvd (by decide) hd ?_
                unfold Exp10.decode; dsimp only
                conv_lhs => rw [show s.e29 = (s.e29 - 1) + 1 by omega]
                rw [pow_succ, pow_succ, pow_succ]; ring
              · simp only [c6, h.2.2.2.2.2.2.2.2.2.not.mpr c6, ↓reduceIte]
                by_cases c7 : 1 ≤ s.e23
                · have hd := h.2.2.2.2.2.2.2.2.1.mpr c7
                  simp only [c7, hd, ↓reduceIte, Option.some.injEq]
                  refine mul_div_eq_of_dvd (by decide) hd ?_
                  unfold Exp10.decode; dsimp only
                  conv_lhs => rw [show s.e23 = (s.e23 - 1) + 1 by omega]
                  rw [pow_succ, pow_succ, pow_succ]; ring
                · simp only [c7, h.2.2.2.2.2.2.2.2.1.not.mpr c7, ↓reduceIte]
                  by_cases c8 : 1 ≤ s.e19
                  · have hd := h.2.2.2.2.2.2.2.1.mpr c8
                    simp only [c8, hd, ↓reduceIte, Option.some.injEq]
                    refine mul_div_eq_of_dvd (by decide) hd ?_
                    unfold Exp10.decode; dsimp only
                    conv_lhs => rw [show s.e19 = (s.e19 - 1) + 1 by omega]
                    rw [pow_succ, pow_succ, pow_succ]; ring
                  · simp only [c8, h.2.2.2.2.2.2.2.1.not.mpr c8, ↓reduceIte]
                    by_cases c9 : 1 ≤ s.e17
                    · have hd := h.2.2.2.2.2.2.1.mpr c9
                      simp only [c9, hd, ↓reduceIte, Option.some.injEq]
                      refine mul_div_eq_of_dvd (by decide) hd ?_
                      unfold Exp10.decode; dsimp only
                      conv_lhs => rw [show s.e17 = (s.e17 - 1) + 1 by omega]
                      rw [pow_succ]; ring
                    · simp only [c9, h.2.2.2.2.2.2.1.not.mpr c9, ↓reduceIte]
                      by_cases c10 : 1 ≤ s.e13
                      · have hd := h.2.2.2.2.2.1.mpr c10
                        simp only [c10, hd, ↓reduceIte, Option.some.injEq]
                        refine mul_div_eq_of_dvd (by decide) hd ?_
                        unfold Exp10.decode; dsimp only
                        conv_lhs => rw [show s.e13 = (s.e13 - 1) + 1 by omega]
                        rw [pow_succ, pow_succ]; ring
                      · simp only [c10, h.2.2.2.2.2.1.not.mpr c10, ↓reduceIte]
                        by_cases c11 : 1 ≤ s.e11
                        · have hd := h.2.2.2.2.1.mpr c11
                          simp only [c11, hd, ↓reduceIte, Option.some.injEq]
                          refine mul_div_eq_of_dvd (by decide) hd ?_
                          unfold Exp10.decode; dsimp only
                          conv_lhs => rw [show s.e11 = (s.e11 - 1) + 1 by omega]
                          rw [pow_succ, pow_succ]; ring
                        · simp only [c11, h.2.2.2.2.1.not.mpr c11, ↓reduceIte]
                          by_cases c12 : 1 ≤ s.e2 ∧ 1 ≤ s.e7
                          · have hd := d14.mpr c12
                            simp only [c12, hd, and_self, ↓reduceIte, Option.some.injEq]
                            refine mul_div_eq_of_dvd (by decide) hd ?_
                            unfold Exp10.decode; dsimp only
                            conv_lhs => rw [show s.e2 = (s.e2 - 1) + 1 by omega, show s.e7 = (s.e7 - 1) + 1 by omega]
                            rw [pow_succ, pow_succ, pow_succ, pow_succ]; ring
                          · simp only [c12, d14.not.mpr c12, ↓reduceIte]
                            by_cases c13 : 1 ≤ s.e2
                            · have hd := h.1.mpr c13
                              simp only [c13, hd, ↓reduceIte, Option.some.injEq]
                              refine mul_div_eq_of_dvd (by decide) hd ?_
                              unfold Exp10.decode; dsimp only
                              conv_lhs => rw [show s.e2 = (s.e2 - 1) + 1 by omega]
                              rw [pow_succ, pow_succ, pow_succ]; ring
                            · simp only [c13, h.1.not.mpr c13, ↓reduceIte, one_dvd, Nat.div_one, Option.some.injEq]
                              unfold Exp10.decode; dsimp only
                              rw [pow_succ, pow_succ]; ring
  exact ⟨hopt, by simp [FractranProg.step, hopt]⟩

theorem exp10_iter_lockstep (t : ℕ) (s : Exp10) :
    primegame.step^[t] s.decode = (Exp10.step^[t] s).decode := by
  induction t generalizing s with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, (exp10_step_lockstep s).2, ih]

end FractranMinimalEmbeddingAndExp10

/-!
## Part 2 — Exact 5-Lemma Macro-Step Engine for Conway's 14-Fraction `PRIMEGAME`
-/

section PrimegameMacroEngine

/-- `Exp10.step^[t] s₁ = s₂` with NO power of `2` at ANY step `0 ≤ j ≤ t` (inclusive). -/
def Exp10.RunsStrictNoPow2 (t : ℕ) (s₁ s₂ : Exp10) : Prop :=
  Exp10.step^[t] s₁ = s₂ ∧ ∀ j ≤ t, ¬ (Exp10.step^[j] s₁).isPowTwo

/-- `Exp10.step^[t] s₁ = s₂` with NO power of `2` at ANY strictly positive step `0 < j ≤ t`. -/
def Exp10.RunsPosNoPow2 (t : ℕ) (s₁ s₂ : Exp10) : Prop :=
  Exp10.step^[t] s₁ = s₂ ∧ ∀ j, 0 < j → j ≤ t → ¬ (Exp10.step^[j] s₁).isPowTwo

/-- `Exp10.step^[t] s₁ = s₂` with NO power of `2` strictly between `0` and `t` (`0 < j < t`). -/
def Exp10.RunsOpenNoPow2 (t : ℕ) (s₁ s₂ : Exp10) : Prop :=
  Exp10.step^[t] s₁ = s₂ ∧ ∀ j, 0 < j → j < t → ¬ (Exp10.step^[j] s₁).isPowTwo

private lemma runsStrict_zero {s : Exp10} (h : ¬ s.isPowTwo) :
    Exp10.RunsStrictNoPow2 0 s s := by
  refine ⟨rfl, fun j hj => ?_⟩
  have hj0 : j = 0 := by omega
  subst hj0
  exact h

private lemma runsStrict_one {s₁ s₂ : Exp10} (hs : s₁.step = s₂)
    (h1 : ¬ s₁.isPowTwo) (h2 : ¬ s₂.isPowTwo) :
    Exp10.RunsStrictNoPow2 1 s₁ s₂ := by
  refine ⟨by simpa using hs, fun j hj => ?_⟩
  rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
  · exact h1
  · simpa [hs] using h2

private lemma runsStrict_trans {t₁ t₂ : ℕ} {s₁ s₂ s₃ : Exp10}
    (h₁ : Exp10.RunsStrictNoPow2 t₁ s₁ s₂) (h₂ : Exp10.RunsStrictNoPow2 t₂ s₂ s₃) :
    Exp10.RunsStrictNoPow2 (t₁ + t₂) s₁ s₃ := by
  refine ⟨by rw [add_comm, Function.iterate_add_apply, h₁.1, h₂.1], fun j hj => ?_⟩
  by_cases hjt : j ≤ t₁
  · exact h₁.2 j hjt
  · rw [show j = (j - t₁) + t₁ by omega, Function.iterate_add_apply, h₁.1]
    exact h₂.2 (j - t₁) (by omega)

private lemma runsPos_trans_strict {t₁ t₂ : ℕ} {s₁ s₂ s₃ : Exp10}
    (h₁ : Exp10.RunsPosNoPow2 t₁ s₁ s₂) (h₂ : Exp10.RunsStrictNoPow2 t₂ s₂ s₃) :
    Exp10.RunsPosNoPow2 (t₁ + t₂) s₁ s₃ := by
  refine ⟨by rw [add_comm, Function.iterate_add_apply, h₁.1, h₂.1], fun j hj0 hj => ?_⟩
  by_cases hjt : j ≤ t₁
  · exact h₁.2 j hj0 hjt
  · rw [show j = (j - t₁) + t₁ by omega, Function.iterate_add_apply, h₁.1]
    exact h₂.2 (j - t₁) (by omega)

private lemma runsPos_trans_open {t₁ t₂ : ℕ} {s₁ s₂ s₃ : Exp10}
    (h₁ : Exp10.RunsPosNoPow2 t₁ s₁ s₂) (h₂ : Exp10.RunsOpenNoPow2 t₂ s₂ s₃) :
    Exp10.RunsOpenNoPow2 (t₁ + t₂) s₁ s₃ := by
  refine ⟨by rw [add_comm, Function.iterate_add_apply, h₁.1, h₂.1], fun j hj0 hj => ?_⟩
  by_cases hjt : j ≤ t₁
  · exact h₁.2 j hj0 hjt
  · rw [show j = (j - t₁) + t₁ by omega, Function.iterate_add_apply, h₁.1]
    exact h₂.2 (j - t₁) (by omega) (by omega)

/-- Sub-loop A (`R12`/`R13`): `(2:m, 3:b, 5:c, 7:k) --[m]--> (3:b+m, 5:c+m, 7:k-m)`,
avoiding powers of `2` on all `0 < j ≤ m`. -/
private lemma exp10_subloop_drain2 (m : ℕ) :
    ∀ b c k : ℕ,
      Exp10.RunsPosNoPow2 m { e2 := m, e3 := b, e5 := c, e7 := k }
        { e2 := 0, e3 := b + m, e5 := c + m, e7 := k - m } := by
  induction m with
  | zero =>
    intro b c k
    exact ⟨by simp, fun j hj0 hj => by omega⟩
  | succ m ih =>
    intro b c k
    have hstep : Exp10.step { e2 := m + 1, e3 := b, e5 := c, e7 := k } =
        { e2 := m, e3 := b + 1, e5 := c + 1, e7 := k - 1 } := by
      unfold Exp10.step
      by_cases hk : 1 ≤ k
      · simp [hk]
      · have hk0 : k = 0 := by omega
        subst hk0; simp
    have hrest := ih (b + 1) (c + 1) (k - 1)
    have hfin : { e2 := 0, e3 := b + 1 + m, e5 := c + 1 + m, e7 := k - 1 - m : Exp10 } =
        { e2 := 0, e3 := b + (m + 1), e5 := c + (m + 1), e7 := k - (m + 1) } := by
      congr 1 <;> omega
    rw [hfin] at hrest
    refine ⟨by rw [Function.iterate_succ_apply, hstep]; exact hrest.1, fun j hj0 hj => ?_⟩
    cases j with
    | zero => omega
    | succ j =>
      rw [Function.iterate_succ_apply, hstep]
      cases j with
      | zero =>
        simp only [Function.iterate_zero_apply, Exp10.isPowTwo]
        omega
      | succ j =>
        exact hrest.2 (j + 1) (by omega) (by omega)

/-- Sub-loop B (`R5/R6`): `(2:c2, 3:m, 5:c5, 7:c7, 11:1) --[2*m]--> (2:c2, 5:c5, 7:c7+m, 11:1)`,
strictly avoiding powers of `2` on all `0 ≤ j ≤ 2*m`. -/
private lemma exp10_subloop_move3to7 (m : ℕ) :
    ∀ c2 c5 c7 : ℕ,
      Exp10.RunsStrictNoPow2 (2 * m)
        { e2 := c2, e3 := m, e5 := c5, e7 := c7, e11 := 1 }
        { e2 := c2, e3 := 0, e5 := c5, e7 := c7 + m, e11 := 1 } := by
  induction m with
  | zero =>
    intro c2 c5 c7
    exact runsStrict_zero (by simp [Exp10.isPowTwo])
  | succ m ih =>
    intro c2 c5 c7
    have hs1 : Exp10.step { e2 := c2, e3 := m + 1, e5 := c5, e7 := c7, e11 := 1 } =
        { e2 := c2, e3 := m, e5 := c5, e7 := c7, e29 := 1 } := by
      unfold Exp10.step; simp
    have hs2 : Exp10.step { e2 := c2, e3 := m, e5 := c5, e7 := c7, e29 := 1 } =
        { e2 := c2, e3 := m, e5 := c5, e7 := c7 + 1, e11 := 1 } := by
      unfold Exp10.step; simp
    have hpair : Exp10.RunsStrictNoPow2 2
        { e2 := c2, e3 := m + 1, e5 := c5, e7 := c7, e11 := 1 }
        { e2 := c2, e3 := m, e5 := c5, e7 := c7 + 1, e11 := 1 } :=
      runsStrict_trans (runsStrict_one hs1 (by simp [Exp10.isPowTwo]) (by simp [Exp10.isPowTwo]))
        (runsStrict_one hs2 (by simp [Exp10.isPowTwo]) (by simp [Exp10.isPowTwo]))
    have hcomb := runsStrict_trans hpair (ih c2 c5 (c7 + 1))
    rw [show 2 + 2 * m = 2 * (m + 1) by omega, show c7 + 1 + m = c7 + (m + 1) by omega] at hcomb
    exact hcomb

/-- Sub-loop C (`R1/R2`): `(2:c2, 3:c3, 5:a+m, 7:b+m, 13:1) --[2*m]--> (2:c2+m, 3:c3+m, 5:a, 7:b, 13:1)`,
strictly avoiding powers of `2` on all `0 ≤ j ≤ 2*m`. -/
private lemma exp10_subloop_sub5and7 (m : ℕ) :
    ∀ c2 c3 a b : ℕ,
      Exp10.RunsStrictNoPow2 (2 * m)
        { e2 := c2, e3 := c3, e5 := a + m, e7 := b + m, e13 := 1 }
        { e2 := c2 + m, e3 := c3 + m, e5 := a, e7 := b, e13 := 1 } := by
  induction m with
  | zero =>
    intro c2 c3 a b
    exact runsStrict_zero (by simp [Exp10.isPowTwo])
  | succ m ih =>
    intro c2 c3 a b
    have hs1 : Exp10.step { e2 := c2, e3 := c3, e5 := a + (m + 1), e7 := b + (m + 1), e13 := 1 } =
        { e2 := c2, e3 := c3, e5 := a + (m + 1), e7 := b + m, e17 := 1 } := by
      unfold Exp10.step
      have h7 : 1 ≤ b + (m + 1) := by omega
      simp [h7]
    have hs2 : Exp10.step { e2 := c2, e3 := c3, e5 := a + (m + 1), e7 := b + m, e17 := 1 } =
        { e2 := c2 + 1, e3 := c3 + 1, e5 := a + m, e7 := b + m, e13 := 1 } := by
      unfold Exp10.step
      have h5 : 1 ≤ a + (m + 1) := by omega
      simp [h5]
    have hpair : Exp10.RunsStrictNoPow2 2
        { e2 := c2, e3 := c3, e5 := a + (m + 1), e7 := b + (m + 1), e13 := 1 }
        { e2 := c2 + 1, e3 := c3 + 1, e5 := a + m, e7 := b + m, e13 := 1 } :=
      runsStrict_trans (runsStrict_one hs1 (by simp [Exp10.isPowTwo]) (by simp [Exp10.isPowTwo]))
        (runsStrict_one hs2 (by simp [Exp10.isPowTwo]) (by simp [Exp10.isPowTwo]))
    have hcomb := runsStrict_trans hpair (ih (c2 + 1) (c3 + 1) a b)
    rw [show 2 + 2 * m = 2 * (m + 1) by omega, show c2 + 1 + m = c2 + (m + 1) by omega,
      show c3 + 1 + m = c3 + (m + 1) by omega] at hcomb
    exact hcomb

/-- Sub-loop D (`R4/R7`): `(2:m, 3:c3, 5:c5, 7:c7, 19:1) --[2*m]--> (3:c3, 5:c5+m, 7:c7, 19:1)`,
strictly avoiding powers of `2` on all `0 ≤ j ≤ 2*m`. -/
private lemma exp10_subloop_move2to5 (m : ℕ) :
    ∀ c3 c5 c7 : ℕ,
      Exp10.RunsStrictNoPow2 (2 * m)
        { e2 := m, e3 := c3, e5 := c5, e7 := c7, e19 := 1 }
        { e2 := 0, e3 := c3, e5 := c5 + m, e7 := c7, e19 := 1 } := by
  induction m with
  | zero =>
    intro c3 c5 c7
    exact runsStrict_zero (by simp [Exp10.isPowTwo])
  | succ m ih =>
    intro c3 c5 c7
    have hs1 : Exp10.step { e2 := m + 1, e3 := c3, e5 := c5, e7 := c7, e19 := 1 } =
        { e2 := m, e3 := c3, e5 := c5, e7 := c7, e23 := 1 } := by
      unfold Exp10.step; simp
    have hs2 : Exp10.step { e2 := m, e3 := c3, e5 := c5, e7 := c7, e23 := 1 } =
        { e2 := m, e3 := c3, e5 := c5 + 1, e7 := c7, e19 := 1 } := by
      unfold Exp10.step; simp
    have hpair : Exp10.RunsStrictNoPow2 2
        { e2 := m + 1, e3 := c3, e5 := c5, e7 := c7, e19 := 1 }
        { e2 := m, e3 := c3, e5 := c5 + 1, e7 := c7, e19 := 1 } :=
      runsStrict_trans (runsStrict_one hs1 (by simp [Exp10.isPowTwo]) (by simp [Exp10.isPowTwo]))
        (runsStrict_one hs2 (by simp [Exp10.isPowTwo]) (by simp [Exp10.isPowTwo]))
    have hcomb := runsStrict_trans hpair (ih c3 (c5 + 1) c7)
    rw [show 2 + 2 * m = 2 * (m + 1) by omega, show c5 + 1 + m = c5 + (m + 1) by omega] at hcomb
    exact hcomb

/-- **Macro-Step Lemma 1 (`primegame_init_to_loop`)**:
for every `n ≥ 1` and `0 ≤ k < n`, `2^n * 7^k --[3*n + 2]--> 5^(n+1) * 7^n * 13`,
with ZERO powers of `2` at every step `0 < j ≤ 3*n + 2`! -/
theorem primegame_init_to_loop_exp {n k : ℕ} (hn : 1 ≤ n) (hk : k < n) :
    Exp10.RunsPosNoPow2 (3 * n + 2)
      { e2 := n, e7 := k }
      { e5 := n + 1, e7 := n, e13 := 1 } := by
  have h1 := exp10_subloop_drain2 n 0 0 k
  have hkn : k - n = 0 := by omega
  simp only [zero_add, hkn] at h1
  have hs14 : Exp10.step { e3 := n, e5 := n } = { e3 := n, e5 := n + 1, e11 := 1 } := by
    unfold Exp10.step; simp
  have h2 : Exp10.RunsStrictNoPow2 1 { e3 := n, e5 := n } { e3 := n, e5 := n + 1, e11 := 1 } :=
    runsStrict_one hs14 (by simp [Exp10.isPowTwo]; omega) (by simp [Exp10.isPowTwo])
  have h3 := exp10_subloop_move3to7 n 0 (n + 1) 0
  simp only [zero_add] at h3
  have hs11 : Exp10.step { e5 := n + 1, e7 := n, e11 := 1 } = { e5 := n + 1, e7 := n, e13 := 1 } := by
    unfold Exp10.step; simp
  have h4 : Exp10.RunsStrictNoPow2 1 { e5 := n + 1, e7 := n, e11 := 1 } { e5 := n + 1, e7 := n, e13 := 1 } :=
    runsStrict_one hs11 (by simp [Exp10.isPowTwo]) (by simp [Exp10.isPowTwo])
  have hcomb := runsPos_trans_strict h1 (runsStrict_trans h2 (runsStrict_trans h3 h4))
  rw [show n + (1 + (2 * n + 1)) = 3 * n + 2 by omega] at hcomb
  exact hcomb

theorem primegame_init_to_loop {n k : ℕ} (hn : 1 ≤ n) (hk : k < n) :
    primegame.step^[3 * n + 2] (2 ^ n * 7 ^ k) = 5 ^ (n + 1) * 7 ^ n * 13 ∧
    ∀ j, 0 < j → j ≤ 3 * n + 2 → ¬ IsPowTwo (primegame.step^[j] (2 ^ n * 7 ^ k)) := by
  have he := primegame_init_to_loop_exp hn hk
  have hdec1 : ({ e2 := n, e7 := k : Exp10 }).decode = 2 ^ n * 7 ^ k := by
    unfold Exp10.decode; simp
  have hdec2 : ({ e5 := n + 1, e7 := n, e13 := 1 : Exp10 }).decode = 5 ^ (n + 1) * 7 ^ n * 13 := by
    unfold Exp10.decode; simp
  refine ⟨?_, fun j hj0 hj => ?_⟩
  · rw [← hdec1, exp10_iter_lockstep, he.1, hdec2]
  · rw [← hdec1, exp10_iter_lockstep, exp10_decode_isPowTwo_iff]
    exact he.2 j hj0 hj

/-- **Macro-Step Lemma 2 (`primegame_sub_reload_step`)**:
for every `1 ≤ d ≤ a` and `c : ℕ`, `2^c * 5^a * 7^d * 13 --[4*d + 2]--> 2^(c+d) * 5^(a-d) * 7^d * 13`,
with ZERO powers of `2` throughout (`0 ≤ j ≤ 4*d + 2`)! -/
theorem primegame_sub_reload_step_exp {c a d : ℕ} (hd : 1 ≤ d) (hda : d ≤ a) :
    Exp10.RunsStrictNoPow2 (4 * d + 2)
      { e2 := c, e5 := a, e7 := d, e13 := 1 }
      { e2 := c + d, e5 := a - d, e7 := d, e13 := 1 } := by
  have h1 := exp10_subloop_sub5and7 d c 0 (a - d) 0
  simp only [zero_add, show a - d + d = a by omega] at h1
  have hs10 : Exp10.step { e2 := c + d, e3 := d, e5 := a - d, e13 := 1 } =
      { e2 := c + d, e3 := d, e5 := a - d, e11 := 1 } := by
    unfold Exp10.step; simp
  have h2 : Exp10.RunsStrictNoPow2 1
      { e2 := c + d, e3 := d, e5 := a - d, e13 := 1 }
      { e2 := c + d, e3 := d, e5 := a - d, e11 := 1 } :=
    runsStrict_one hs10 (by simp [Exp10.isPowTwo]) (by simp [Exp10.isPowTwo])
  have h3 := exp10_subloop_move3to7 d (c + d) (a - d) 0
  simp only [zero_add] at h3
  have hs11 : Exp10.step { e2 := c + d, e5 := a - d, e7 := d, e11 := 1 } =
      { e2 := c + d, e5 := a - d, e7 := d, e13 := 1 } := by
    unfold Exp10.step; simp
  have h4 : Exp10.RunsStrictNoPow2 1
      { e2 := c + d, e5 := a - d, e7 := d, e11 := 1 }
      { e2 := c + d, e5 := a - d, e7 := d, e13 := 1 } :=
    runsStrict_one hs11 (by simp [Exp10.isPowTwo]) (by simp [Exp10.isPowTwo])
  have hcomb := runsStrict_trans h1 (runsStrict_trans h2 (runsStrict_trans h3 h4))
  rw [show 2 * d + (1 + (2 * d + 1)) = 4 * d + 2 by omega] at hcomb
  have _ := hd
  exact hcomb

theorem primegame_sub_reload_step {c a d : ℕ} (hd : 1 ≤ d) (hda : d ≤ a) :
    primegame.step^[4 * d + 2] (2 ^ c * 5 ^ a * 7 ^ d * 13) = 2 ^ (c + d) * 5 ^ (a - d) * 7 ^ d * 13 ∧
    ∀ j ≤ 4 * d + 2, ¬ IsPowTwo (primegame.step^[j] (2 ^ c * 5 ^ a * 7 ^ d * 13)) := by
  have he := primegame_sub_reload_step_exp (c := c) hd hda
  have hdec1 : ({ e2 := c, e5 := a, e7 := d, e13 := 1 : Exp10 }).decode = 2 ^ c * 5 ^ a * 7 ^ d * 13 := by
    unfold Exp10.decode; simp
  have hdec2 : ({ e2 := c + d, e5 := a - d, e7 := d, e13 := 1 : Exp10 }).decode =
      2 ^ (c + d) * 5 ^ (a - d) * 7 ^ d * 13 := by
    unfold Exp10.decode; simp
  refine ⟨?_, fun j hj => ?_⟩
  · rw [← hdec1, exp10_iter_lockstep, he.1, hdec2]
  · rw [← hdec1, exp10_iter_lockstep, exp10_decode_isPowTwo_iff]
    exact he.2 j hj

/-- **Macro-Step Lemma 3 (`primegame_div_mod_loop`)**:
for every `1 ≤ d` and `q, r : ℕ`, `5^(q*d + r) * 7^d * 13 --[q*(4*d + 2)]--> 2^(q*d) * 5^r * 7^d * 13`,
with ZERO powers of `2` throughout (`0 ≤ j ≤ q*(4*d + 2)`)! -/
theorem primegame_div_mod_loop_exp {d : ℕ} (hd : 1 ≤ d) (q r : ℕ) :
    ∀ c : ℕ,
      Exp10.RunsStrictNoPow2 (q * (4 * d + 2))
        { e2 := c, e5 := q * d + r, e7 := d, e13 := 1 }
        { e2 := c + q * d, e5 := r, e7 := d, e13 := 1 } := by
  induction q with
  | zero =>
    intro c
    simpa using runsStrict_zero (s := { e2 := c, e5 := r, e7 := d, e13 := 1 }) (by simp [Exp10.isPowTwo])
  | succ q ih =>
    intro c
    have hstep := primegame_sub_reload_step_exp (c := c) (a := (q + 1) * d + r) (d := d) hd
      (by have : (q + 1) * d = q * d + d := by ring
          omega)
    have hsub : (q + 1) * d + r - d = q * d + r := by
      have : (q + 1) * d = q * d + d := by ring
      omega
    rw [hsub] at hstep
    have hcomb := runsStrict_trans hstep (ih (c + d))
    rw [show 4 * d + 2 + q * (4 * d + 2) = (q + 1) * (4 * d + 2) by ring,
      show c + d + q * d = c + (q + 1) * d by ring] at hcomb
    exact hcomb

theorem primegame_div_mod_loop {d : ℕ} (hd : 1 ≤ d) (q r : ℕ) :
    primegame.step^[q * (4 * d + 2)] (5 ^ (q * d + r) * 7 ^ d * 13) = 2 ^ (q * d) * 5 ^ r * 7 ^ d * 13 ∧
    ∀ j ≤ q * (4 * d + 2), ¬ IsPowTwo (primegame.step^[j] (5 ^ (q * d + r) * 7 ^ d * 13)) := by
  have he := primegame_div_mod_loop_exp hd q r 0
  simp only [zero_add] at he
  have hdec1 : ({ e5 := q * d + r, e7 := d, e13 := 1 : Exp10 }).decode = 5 ^ (q * d + r) * 7 ^ d * 13 := by
    unfold Exp10.decode; simp
  have hdec2 : ({ e2 := q * d, e5 := r, e7 := d, e13 := 1 : Exp10 }).decode = 2 ^ (q * d) * 5 ^ r * 7 ^ d * 13 := by
    unfold Exp10.decode; simp
  refine ⟨?_, fun j hj => ?_⟩
  · rw [← hdec1, exp10_iter_lockstep, he.1, hdec2]
  · rw [← hdec1, exp10_iter_lockstep, exp10_decode_isPowTwo_iff]
    exact he.2 j hj

/-- **Macro-Step Lemma 4 (`primegame_nondiv_dec_d`)**:
for every `0 < r < d` and `q : ℕ` (with `N := q * d + r`),
`2^(q*d) * 5^r * 7^d * 13 --[2*N + 4*r + 2]--> 5^N * 7^(d-1) * 13`,
with ZERO powers of `2` throughout (`0 ≤ j ≤ 2*N + 4*r + 2`)! -/
theorem primegame_nondiv_dec_d_exp {q d r : ℕ} (hr0 : 0 < r) (hrd : r < d) :
    Exp10.RunsStrictNoPow2 (2 * (q * d + r) + 4 * r + 2)
      { e2 := q * d, e5 := r, e7 := d, e13 := 1 }
      { e5 := q * d + r, e7 := d - 1, e13 := 1 } := by
  set N := q * d + r
  have h1 := exp10_subloop_sub5and7 r (q * d) 0 0 (d - r)
  simp only [zero_add, show d - r + r = d by omega] at h1
  have hs1 : Exp10.step { e2 := N, e3 := r, e7 := d - r, e13 := 1 } =
      { e2 := N, e3 := r, e7 := d - r - 1, e17 := 1 } := by
    unfold Exp10.step
    have h7 : 1 ≤ d - r := by omega
    simp [h7]
  have h2 : Exp10.RunsStrictNoPow2 1
      { e2 := N, e3 := r, e7 := d - r, e13 := 1 }
      { e2 := N, e3 := r, e7 := d - r - 1, e17 := 1 } :=
    runsStrict_one hs1 (by simp [Exp10.isPowTwo]) (by simp [Exp10.isPowTwo])
  have hs3 : Exp10.step { e2 := N, e3 := r, e7 := d - r - 1, e17 := 1 } =
      { e2 := N, e3 := r - 1, e7 := d - r - 1, e19 := 1 } := by
    unfold Exp10.step
    have hr1 : 1 ≤ r := by omega
    simp [hr1]
  have h3 : Exp10.RunsStrictNoPow2 1
      { e2 := N, e3 := r, e7 := d - r - 1, e17 := 1 }
      { e2 := N, e3 := r - 1, e7 := d - r - 1, e19 := 1 } :=
    runsStrict_one hs3 (by simp [Exp10.isPowTwo]) (by simp [Exp10.isPowTwo])
  have h4 := exp10_subloop_move2to5 N (r - 1) 0 (d - r - 1)
  simp only [zero_add] at h4
  have hs8 : Exp10.step { e3 := r - 1, e5 := N, e7 := d - r - 1, e19 := 1 } =
      { e3 := r - 1, e5 := N, e7 := d - r, e11 := 1 } := by
    unfold Exp10.step
    have h7 : d - r - 1 + 1 = d - r := by omega
    simp [h7]
  have h5 : Exp10.RunsStrictNoPow2 1
      { e3 := r - 1, e5 := N, e7 := d - r - 1, e19 := 1 }
      { e3 := r - 1, e5 := N, e7 := d - r, e11 := 1 } :=
    runsStrict_one hs8 (by simp [Exp10.isPowTwo]) (by simp [Exp10.isPowTwo])
  have h6 := exp10_subloop_move3to7 (r - 1) 0 N (d - r)
  rw [show d - r + (r - 1) = d - 1 by omega] at h6
  have hs11 : Exp10.step { e5 := N, e7 := d - 1, e11 := 1 } = { e5 := N, e7 := d - 1, e13 := 1 } := by
    unfold Exp10.step; simp
  have h7 : Exp10.RunsStrictNoPow2 1
      { e5 := N, e7 := d - 1, e11 := 1 }
      { e5 := N, e7 := d - 1, e13 := 1 } :=
    runsStrict_one hs11 (by simp [Exp10.isPowTwo]) (by simp [Exp10.isPowTwo])
  have hcomb := runsStrict_trans h1
    (runsStrict_trans h2 (runsStrict_trans h3 (runsStrict_trans h4 (runsStrict_trans h5 (runsStrict_trans h6 h7)))))
  rw [show 2 * r + (1 + (1 + (2 * N + (1 + (2 * (r - 1) + 1))))) = 2 * N + 4 * r + 2 by omega] at hcomb
  exact hcomb

theorem primegame_nondiv_dec_d {q d r : ℕ} (hr0 : 0 < r) (hrd : r < d) :
    let N := q * d + r
    primegame.step^[2 * N + 4 * r + 2] (2 ^ (q * d) * 5 ^ r * 7 ^ d * 13) = 5 ^ N * 7 ^ (d - 1) * 13 ∧
    ∀ j ≤ 2 * N + 4 * r + 2, ¬ IsPowTwo (primegame.step^[j] (2 ^ (q * d) * 5 ^ r * 7 ^ d * 13)) := by
  intro N
  have he := primegame_nondiv_dec_d_exp (q := q) hr0 hrd
  have hdec1 : ({ e2 := q * d, e5 := r, e7 := d, e13 := 1 : Exp10 }).decode =
      2 ^ (q * d) * 5 ^ r * 7 ^ d * 13 := by
    unfold Exp10.decode; simp
  have hdec2 : ({ e5 := N, e7 := d - 1, e13 := 1 : Exp10 }).decode = 5 ^ N * 7 ^ (d - 1) * 13 := by
    unfold Exp10.decode; simp
  refine ⟨?_, fun j hj => ?_⟩
  · rw [← hdec1, exp10_iter_lockstep, he.1, hdec2]
  · rw [← hdec1, exp10_iter_lockstep, exp10_decode_isPowTwo_iff]
    exact he.2 j hj

/-- **Macro-Step Lemma 5 (`primegame_div_exit`)**:
for every `d ≥ 1` and `N : ℕ`, `2^N * 7^d * 13 --[2]--> 2^N * 7^(d-1)`, with ZERO powers of `2`
at steps `0` and `1`; lands on a power of `2` (`2^N`) **IFF `d = 1`**! -/
theorem primegame_div_exit_exp {N d : ℕ} (hd : 1 ≤ d) :
    Exp10.RunsOpenNoPow2 2 { e2 := N, e7 := d, e13 := 1 } { e2 := N, e7 := d - 1 } ∧
    ¬ ({ e2 := N, e7 := d, e13 := 1 : Exp10 }).isPowTwo ∧
    (({ e2 := N, e7 := d - 1 : Exp10 }).isPowTwo ↔ d = 1) := by
  have hs1 : Exp10.step { e2 := N, e7 := d, e13 := 1 } = { e2 := N, e7 := d - 1, e17 := 1 } := by
    unfold Exp10.step; simp [hd]
  have hs9 : Exp10.step { e2 := N, e7 := d - 1, e17 := 1 } = { e2 := N, e7 := d - 1 } := by
    unfold Exp10.step; simp
  refine ⟨⟨?_, fun j hj0 hj => ?_⟩, by simp [Exp10.isPowTwo], ?_⟩
  · rw [Function.iterate_succ_apply, hs1, Function.iterate_one, hs9]
  · have hj1 : j = 1 := by omega
    subst hj1
    rw [Function.iterate_one, hs1]
    simp [Exp10.isPowTwo]
  · simp [Exp10.isPowTwo]; omega

theorem primegame_div_exit {N d : ℕ} (hd : 1 ≤ d) :
    primegame.step^[2] (2 ^ N * 7 ^ d * 13) = 2 ^ N * 7 ^ (d - 1) ∧
    ¬ IsPowTwo (primegame.step^[1] (2 ^ N * 7 ^ d * 13)) ∧
    (IsPowTwo (2 ^ N * 7 ^ (d - 1)) ↔ d = 1) := by
  have he := primegame_div_exit_exp (N := N) hd
  have hdec1 : ({ e2 := N, e7 := d, e13 := 1 : Exp10 }).decode = 2 ^ N * 7 ^ d * 13 := by
    unfold Exp10.decode; simp
  have hdec2 : ({ e2 := N, e7 := d - 1 : Exp10 }).decode = 2 ^ N * 7 ^ (d - 1) := by
    unfold Exp10.decode; simp
  refine ⟨?_, ?_, ?_⟩
  · rw [← hdec1, exp10_iter_lockstep, he.1.1, hdec2]
  · rw [← hdec1, exp10_iter_lockstep, exp10_decode_isPowTwo_iff]
    exact he.1.2 1 (by omega) (by omega)
  · rw [← hdec2, exp10_decode_isPowTwo_iff]
    exact he.2.2

end PrimegameMacroEngine

/-!
## Part 3 — Exact Trial-Division Invariant & Conway's Full 1987 `PRIMEGAME` Correctness Theorem
-/

section TrialDivisionAndPrimegameCorrectness

/-- Computable auxiliary search for the largest divisor `d ≤ b` of `N`. -/
def maxProperDivAux (N : ℕ) : ℕ → ℕ
  | 0 => 1
  | d + 1 => if (d + 1) ∣ N then d + 1 else maxProperDivAux N d

/-- Computable largest proper divisor `g(N)` of `N` (`1 ≤ g(N) < N`, `g(N) ∣ N` for `N ≥ 2`,
and `g(N) = 1 ↔ Nat.Prime N`). -/
def maxProperDiv (N : ℕ) : ℕ :=
  maxProperDivAux N (N - 1)

private lemma maxProperDivAux_spec (N : ℕ) :
    ∀ b : ℕ, 1 ≤ b →
      1 ≤ maxProperDivAux N b ∧ maxProperDivAux N b ≤ b ∧
      maxProperDivAux N b ∣ N ∧
      ∀ d, maxProperDivAux N b < d → d ≤ b → ¬ d ∣ N := by
  intro b
  induction b with
  | zero => intro h; omega
  | succ b ih =>
    intro _
    unfold maxProperDivAux
    by_cases hdiv : (b + 1) ∣ N
    · simp only [hdiv, ↓reduceIte]
      exact ⟨by omega, le_rfl, trivial, fun d hgt hle => by omega⟩
    · simp only [hdiv, ↓reduceIte]
      cases b with
      | zero =>
        exfalso; exact hdiv (one_dvd N)
      | succ b =>
        obtain ⟨h1, hle, hdvd, hmax⟩ := ih (by omega)
        refine ⟨h1, by omega, hdvd, fun d hgt hdb => ?_⟩
        by_cases heq : d = b + 2
        · subst heq; exact hdiv
        · exact hmax d hgt (by omega)

theorem maxProperDiv_spec {N : ℕ} (hN : 2 ≤ N) :
    1 ≤ maxProperDiv N ∧ maxProperDiv N < N ∧ maxProperDiv N ∣ N ∧
    ∀ d, maxProperDiv N < d → d < N → ¬ d ∣ N := by
  obtain ⟨h1, hle, hdvd, hmax⟩ := maxProperDivAux_spec N (N - 1) (by omega)
  exact ⟨h1, by unfold maxProperDiv; omega, hdvd, fun d hgt hdN => hmax d hgt (by omega)⟩

/-- Exact primality characterization: for every `N ≥ 2`, `maxProperDiv N = 1 ↔ Nat.Prime N`! -/
theorem maxProperDiv_eq_one_iff_prime {N : ℕ} (hN : 2 ≤ N) :
    maxProperDiv N = 1 ↔ Nat.Prime N := by
  obtain ⟨h1, hlt, hdvd, hmax⟩ := maxProperDiv_spec hN
  constructor
  · intro heq
    rw [Nat.prime_def_lt']
    refine ⟨hN, fun m hm2 hmN hmdvd => ?_⟩
    exact hmax m (by omega) hmN hmdvd
  · intro hprime
    rcases hprime.eq_one_or_self_of_dvd (maxProperDiv N) hdvd with h | h
    · exact h
    · omega

/-- Exact number of `PRIMEGAME` steps spent testing a non-divisor `d` of `N` and decrementing `d → d - 1`. -/
def testDivSteps (N d : ℕ) : ℕ :=
  (N / d) * (4 * d + 2) + (2 * N + 4 * (N % d) + 2)

/-- Exact total `PRIMEGAME` steps to test candidate `N ≥ 2` from `5^N * 7^(N-1) * 13` to `2^N * 7^(g(N)-1)`. -/
def testCandidateSteps (N : ℕ) : ℕ :=
  let g := maxProperDiv N
  (∑ d ∈ Finset.Ioo g N, testDivSteps N d) + (N / g) * (4 * g + 2) + 2

/-- Exact `PRIMEGAME` steps to advance from checkpoint `N - 1` (`2^(N-1) * 7^k`) to checkpoint `N` (`2^N * 7^(g(N)-1)`). -/
def advanceCandidateSteps (N : ℕ) : ℕ :=
  3 * (N - 1) + 2 + testCandidateSteps N

/-- Exact closed-form cumulative `PRIMEGAME` step count from `2 = 2^1` to checkpoint `n` (`primegameStepCount 1 = 0`). -/
def primegameStepCount (n : ℕ) : ℕ :=
  ∑ N ∈ Finset.Icc 2 n, advanceCandidateSteps N

/-- Canonical `Exp10` checkpoint state after testing candidate `n ≥ 1`. -/
def primegameCheckpoint (n : ℕ) : Exp10 :=
  { e2 := n, e7 := if n = 1 then 0 else maxProperDiv n - 1 }

/-- Helper: descending loop through all non-divisors `d ∈ (g, hi]` from `5^N * 7^hi * 13` to `5^N * 7^g * 13`. -/
private lemma primegame_descend_nondiv {N g : ℕ} (hg : 1 ≤ g) :
    ∀ hi : ℕ, g ≤ hi → (∀ d, g < d → d ≤ hi → ¬ d ∣ N) →
      Exp10.RunsStrictNoPow2 (∑ d ∈ Finset.Ioc g hi, testDivSteps N d)
        { e5 := N, e7 := hi, e13 := 1 }
        { e5 := N, e7 := g, e13 := 1 } := by
  intro hi
  induction hi with
  | zero =>
    intro hle _
    omega
  | succ hi ih =>
    intro hle hnondiv
    by_cases heq : g = hi + 1
    · subst heq
      have hempty : Finset.Ioc (hi + 1) (hi + 1) = ∅ := Finset.Ioc_self (hi + 1)
      rw [hempty, Finset.sum_empty]
      exact runsStrict_zero (by simp [Exp10.isPowTwo])
    · have hgle : g ≤ hi := by omega
      have hnd : ¬ (hi + 1) ∣ N := hnondiv (hi + 1) (by omega) le_rfl
      have hr0 : 0 < N % (hi + 1) := by
        by_contra h0
        have hmod0 : N % (hi + 1) = 0 := by omega
        exact hnd (Nat.dvd_of_mod_eq_zero hmod0)
      have hrd : N % (hi + 1) < hi + 1 := Nat.mod_lt N (by omega)
      have hdiv_eq : (N / (hi + 1)) * (hi + 1) + N % (hi + 1) = N := by
        rw [mul_comm]; exact Nat.div_add_mod N (hi + 1)
      have hdm := primegame_div_mod_loop_exp (d := hi + 1) (by omega) (N / (hi + 1)) (N % (hi + 1)) 0
      simp only [zero_add, hdiv_eq] at hdm
      have hdec := primegame_nondiv_dec_d_exp (q := N / (hi + 1)) hr0 hrd
      rw [hdiv_eq, Nat.add_sub_cancel] at hdec
      have hone_d := runsStrict_trans hdm hdec
      have hrest := ih hgle fun d hd1 hd2 => hnondiv d hd1 (by omega)
      have hcomb := runsStrict_trans hone_d hrest
      have hsum_split : Finset.Ioc g (hi + 1) = insert (hi + 1) (Finset.Ioc g hi) := by
        ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      have hnotmem : hi + 1 ∉ Finset.Ioc g hi := by simp
      rw [hsum_split, Finset.sum_insert hnotmem]
      unfold testDivSteps
      exact hcomb

/-- **Exact Candidate-Test Macro Theorem (`primegame_test_candidate`)**:
starting from `5^N * 7^(N-1) * 13` (`N ≥ 2`), `PRIMEGAME` takes EXACTLY `testCandidateSteps N`
steps to reach `2^N * 7^(maxProperDiv N - 1)`, with ZERO powers of `2` strictly before the end
(and at the start)! -/
theorem primegame_test_candidate_exp {N : ℕ} (hN : 2 ≤ N) :
    Exp10.RunsOpenNoPow2 (testCandidateSteps N)
      { e5 := N, e7 := N - 1, e13 := 1 }
      { e2 := N, e7 := maxProperDiv N - 1 } ∧
    ¬ ({ e5 := N, e7 := N - 1, e13 := 1 : Exp10 }).isPowTwo := by
  obtain ⟨hg1, hglt, hgdvd, hmax⟩ := maxProperDiv_spec hN
  set g := maxProperDiv N
  have hdesc := primegame_descend_nondiv (N := N) (g := g) hg1 (N - 1) (by omega)
    fun d h1 h2 => hmax d h1 (by omega)
  have hIeq : Finset.Ioc g (N - 1) = Finset.Ioo g N := by
    ext x; simp only [Finset.mem_Ioc, Finset.mem_Ioo]; omega
  rw [hIeq] at hdesc
  have hqmul : (N / g) * g + 0 = N := by
    rw [add_zero, mul_comm]; exact Nat.mul_div_cancel' hgdvd
  have hdm := primegame_div_mod_loop_exp (d := g) hg1 (N / g) 0 0
  simp only [zero_add, hqmul] at hdm
  have hmul_eq : (N / g) * g = N := by linarith only [hqmul]
  rw [hmul_eq] at hdm
  have hexit := primegame_div_exit_exp (N := N) (d := g) hg1
  have hpre := runsStrict_trans hdesc hdm
  have hsteps : testCandidateSteps N =
      ((∑ d ∈ Finset.Ioo g N, testDivSteps N d) + (N / g) * (4 * g + 2)) + 2 := rfl
  refine ⟨⟨?_, fun j hj0 hj => ?_⟩, by simp [Exp10.isPowTwo]⟩
  · rw [hsteps, add_comm, Function.iterate_add_apply, hpre.1, hexit.1.1]
  · rw [hsteps] at hj
    by_cases hle : j ≤ (∑ d ∈ Finset.Ioo g N, testDivSteps N d) + (N / g) * (4 * g + 2)
    · exact hpre.2 j hle
    · rw [show j = (j - ((∑ d ∈ Finset.Ioo g N, testDivSteps N d) + (N / g) * (4 * g + 2))) +
        ((∑ d ∈ Finset.Ioo g N, testDivSteps N d) + (N / g) * (4 * g + 2)) by omega,
        Function.iterate_add_apply, hpre.1]
      exact hexit.1.2 _ (by omega) (by omega)

/-- **Exact Single-Candidate Advance (`primegame_advance_candidate_exp`)**:
from checkpoint `N - 1` (`N ≥ 2`), `PRIMEGAME` takes EXACTLY `advanceCandidateSteps N` steps to
reach checkpoint `N`, with ZERO powers of `2` strictly between `0` and `advanceCandidateSteps N`! -/
theorem primegame_advance_candidate_exp {N : ℕ} (hN : 2 ≤ N) :
    Exp10.RunsOpenNoPow2 (advanceCandidateSteps N)
      (primegameCheckpoint (N - 1))
      (primegameCheckpoint N) := by
  have hk_lt : (if N - 1 = 1 then 0 else maxProperDiv (N - 1) - 1) < N - 1 := by
    by_cases h1 : N - 1 = 1
    · simp [h1]
    · simp only [h1, ↓reduceIte]
      have hge2 : 2 ≤ N - 1 := by omega
      have hspec := maxProperDiv_spec hge2
      omega
  have hinit := primegame_init_to_loop_exp (n := N - 1) (k := if N - 1 = 1 then 0 else maxProperDiv (N - 1) - 1)
    (by omega) hk_lt
  rw [show N - 1 + 1 = N by omega] at hinit
  have htest := (primegame_test_candidate_exp hN).1
  have hcpN : primegameCheckpoint N = { e2 := N, e7 := maxProperDiv N - 1 } := by
    unfold primegameCheckpoint
    have hne : N ≠ 1 := by omega
    simp [hne]
  rw [← hcpN] at htest
  exact runsPos_trans_open hinit htest

theorem advanceCandidateSteps_pos (N : ℕ) : 0 < advanceCandidateSteps N := by
  unfold advanceCandidateSteps; omega

theorem primegameStepCount_one : primegameStepCount 1 = 0 := by
  unfold primegameStepCount; simp

theorem primegameStepCount_succ {n : ℕ} (hn : 1 ≤ n) :
    primegameStepCount (n + 1) = primegameStepCount n + advanceCandidateSteps (n + 1) := by
  unfold primegameStepCount
  have hsplit : Finset.Icc 2 (n + 1) = insert (n + 1) (Finset.Icc 2 n) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnot : n + 1 ∉ Finset.Icc 2 n := by simp
  rw [hsplit, Finset.sum_insert hnot, add_comm]

theorem primegameStepCount_strictMono_ge_one {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    primegameStepCount m < primegameStepCount n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases heq : m = n
    · subst heq
      rw [primegameStepCount_succ hm]
      have := advanceCandidateSteps_pos (m + 1)
      omega
    · have h1 := ih (by omega)
      rw [primegameStepCount_succ (by omega)]
      have := advanceCandidateSteps_pos (n + 1)
      omega

/-- **Global Checkpoint Invariant (`primegame_checkpoint_exact`)**:
for EVERY `n ≥ 1`, at step `primegameStepCount n` from `2 = 2^1`, `PRIMEGAME` sits at
`primegameCheckpoint n` (`= 2^n * 7^(if n = 1 then 0 else maxProperDiv n - 1)`), and for EVERY
`N ≥ 2` and every `t` strictly between `primegameStepCount (N - 1)` and `primegameStepCount N`,
`primegame.step^[t] 2` is NEVER a power of `2`! -/
theorem primegame_checkpoint_exact :
    (∀ n, 1 ≤ n →
      Exp10.step^[primegameStepCount n] { e2 := 1 } = primegameCheckpoint n ∧
      primegame.step^[primegameStepCount n] 2 = (primegameCheckpoint n).decode) ∧
    (∀ N, 2 ≤ N → ∀ t, primegameStepCount (N - 1) < t → t < primegameStepCount N →
      ¬ IsPowTwo (primegame.step^[t] 2)) := by
  have hcp : ∀ n, 1 ≤ n → Exp10.step^[primegameStepCount n] { e2 := 1 } = primegameCheckpoint n := by
    intro n
    induction n with
    | zero => intro h; omega
    | succ n ih =>
      intro _
      cases n with
      | zero =>
        rw [primegameStepCount_one]
        simp [primegameCheckpoint]
      | succ n =>
        rw [primegameStepCount_succ (by omega), add_comm, Function.iterate_add_apply, ih (by omega)]
        have hadv := (primegame_advance_candidate_exp (N := n + 2) (by omega)).1
        simpa using hadv
  have hdec2 : ({ e2 := 1 : Exp10 }).decode = 2 := by unfold Exp10.decode; simp
  refine ⟨fun n hn => ⟨hcp n hn, ?_⟩, fun N hN t hlo hhi => ?_⟩
  · rw [← hdec2, exp10_iter_lockstep, hcp n hn]
  · rw [← hdec2, exp10_iter_lockstep, exp10_decode_isPowTwo_iff]
    have hsplit : primegameStepCount N = primegameStepCount (N - 1) + advanceCandidateSteps N := by
      have h := primegameStepCount_succ (n := N - 1) (by omega)
      rwa [show N - 1 + 1 = N by omega] at h
    rw [show t = (t - primegameStepCount (N - 1)) + primegameStepCount (N - 1) by omega,
      Function.iterate_add_apply, hcp (N - 1) (by omega)]
    exact (primegame_advance_candidate_exp hN).2 (t - primegameStepCount (N - 1)) (by omega) (by omega)

/-- Helper: every timestamp `t ≥ 1` falls into a unique candidate window `(S(N-1), S(N)]` (`N ≥ 2`). -/
private lemma exists_candidate_window {t : ℕ} (ht : 1 ≤ t) :
    ∃ N : ℕ, 2 ≤ N ∧ primegameStepCount (N - 1) < t ∧ t ≤ primegameStepCount N := by
  have hgrow : ∀ k : ℕ, k ≤ primegameStepCount (k + 1) := by
    intro k
    induction k with
    | zero => simp [primegameStepCount_one]
    | succ k ih =>
      rw [primegameStepCount_succ (by omega)]
      have := advanceCandidateSteps_pos (k + 1 + 1)
      omega
  have hex : ∃ n : ℕ, 2 ≤ n ∧ t ≤ primegameStepCount n :=
    ⟨t + 1, by omega, le_trans (by omega) (hgrow t)⟩
  let N := Nat.find hex
  have hN_spec : 2 ≤ N ∧ t ≤ primegameStepCount N := Nat.find_spec hex
  have hprev : primegameStepCount (N - 1) < t := by
    by_cases hN2 : N = 2
    · rw [hN2, show 2 - 1 = 1 by decide, primegameStepCount_one]; omega
    · have hlt : N - 1 < N := by omega
      have hnot := Nat.find_min hex hlt
      by_contra hge
      push Not at hge
      exact hnot ⟨by omega, hge⟩
  exact ⟨N, hN_spec.1, hprev, hN_spec.2⟩

/-- **Exact Timestamp Characterization (`primegame_hit_iff_prime_and_stepCount`)**:
for EVERY `t ≥ 1` and EVERY `m : ℕ`:
`primegame.step^[t] 2 = 2 ^ m ↔ Nat.Prime m ∧ t = primegameStepCount m`! -/
theorem primegame_hit_iff_prime_and_stepCount {t : ℕ} (ht : 1 ≤ t) (m : ℕ) :
    primegame.step^[t] 2 = 2 ^ m ↔ Nat.Prime m ∧ t = primegameStepCount m := by
  constructor
  · intro heq
    obtain ⟨N, hN2, hlo, hhi⟩ := exists_candidate_window ht
    rcases lt_or_eq_of_le hhi with hlt | rfl
    · exfalso
      exact primegame_checkpoint_exact.2 N hN2 t hlo hlt ⟨m, heq⟩
    · have hcp := (primegame_checkpoint_exact.1 N (by omega)).2
      rw [hcp] at heq
      rw [exp10_decode_eq_two_pow_iff] at heq
      rcases heq with ⟨hpow, he2⟩
      unfold primegameCheckpoint at hpow he2
      dsimp only at he2
      subst he2
      have hne1 : N ≠ 1 := by omega
      simp only [hne1, ↓reduceIte, Exp10.isPowTwo] at hpow
      have hg1 : maxProperDiv N = 1 := by
        have hspec := maxProperDiv_spec hN2
        omega
      exact ⟨(maxProperDiv_eq_one_iff_prime hN2).mp hg1, rfl⟩
  · rintro ⟨hprime, rfl⟩
    have hm2 : 2 ≤ m := hprime.two_le
    have hcp := (primegame_checkpoint_exact.1 m (by omega)).2
    rw [hcp, exp10_decode_eq_two_pow_iff]
    unfold primegameCheckpoint
    have hne1 : m ≠ 1 := by omega
    have hg1 : maxProperDiv m = 1 := (maxProperDiv_eq_one_iff_prime hm2).mpr hprime
    simp [hne1, hg1, Exp10.isPowTwo]

/-- **Conway's (1987) Main `PRIMEGAME` Correctness Theorem (`primegame_pow_two_iff_prime`)**:
for EVERY `m ≥ 2`, `2^m` appears in the `PRIMEGAME` orbit of `2` **IF AND ONLY IF `Nat.Prime m`**! -/
theorem primegame_pow_two_iff_prime {m : ℕ} (hm : 2 ≤ m) :
    (∃ t : ℕ, primegame.step^[t] 2 = 2 ^ m) ↔ Nat.Prime m := by
  constructor
  · rintro ⟨t, ht⟩
    cases t with
    | zero =>
      simp only [Function.iterate_zero_apply] at ht
      have h1 : 2 ^ 1 = 2 ^ m := ht
      have := Nat.pow_right_injective (by decide : 2 ≤ 2) h1
      omega
    | succ t =>
      exact ((primegame_hit_iff_prime_and_stepCount (by omega) m).mp ht).1
  · intro hprime
    refine ⟨primegameStepCount m, ?_⟩
    have hpos : 1 ≤ primegameStepCount m := by
      have h := primegameStepCount_strictMono_ge_one (m := 1) (n := m) le_rfl (by omega)
      rw [primegameStepCount_one] at h; omega
    exact (primegame_hit_iff_prime_and_stepCount hpos m).mpr ⟨hprime, rfl⟩

/-- **Strict Monotonic Prime Enumeration**: `primegame` emits every prime in strictly increasing order! -/
theorem primegame_strictMono_primes {p₁ p₂ : ℕ} (hp₁ : Nat.Prime p₁) (hp₂ : Nat.Prime p₂)
    (hlt : p₁ < p₂) :
    primegameStepCount p₁ < primegameStepCount p₂ ∧
    primegame.step^[primegameStepCount p₁] 2 = 2 ^ p₁ ∧
    primegame.step^[primegameStepCount p₂] 2 = 2 ^ p₂ := by
  have h1 : 1 ≤ primegameStepCount p₁ := by
    have := primegameStepCount_strictMono_ge_one le_rfl hp₁.one_lt
    rw [primegameStepCount_one] at this; omega
  have h2 : 1 ≤ primegameStepCount p₂ := by
    have := primegameStepCount_strictMono_ge_one le_rfl hp₂.one_lt
    rw [primegameStepCount_one] at this; omega
  exact ⟨primegameStepCount_strictMono_ge_one (by have := hp₁.two_le; omega) hlt,
    (primegame_hit_iff_prime_and_stepCount h1 p₁).mpr ⟨hp₁, rfl⟩,
    (primegame_hit_iff_prime_and_stepCount h2 p₂).mpr ⟨hp₂, rfl⟩⟩

/-- **Infinite Prime Hits**: the `PRIMEGAME` orbit of `2` hits infinitely many prime powers of `2`. -/
theorem primegame_infinitely_many_primes (T : ℕ) :
    ∃ t > T, ∃ p : ℕ, Nat.Prime p ∧ primegame.step^[t] 2 = 2 ^ p := by
  obtain ⟨p, hpT, hp⟩ := Nat.exists_infinite_primes (T + 2)
  have hgrow : ∀ k : ℕ, k ≤ primegameStepCount (k + 1) := by
    intro k
    induction k with
    | zero => simp [primegameStepCount_one]
    | succ k ih =>
      rw [primegameStepCount_succ (by omega)]
      have := advanceCandidateSteps_pos (k + 1 + 1); omega
  have ht_gt : T < primegameStepCount p := by
    have h := hgrow (p - 1)
    rw [show p - 1 + 1 = p by omega] at h
    omega
  refine ⟨primegameStepCount p, ht_gt, p, hp, ?_⟩
  exact (primegame_hit_iff_prime_and_stepCount (by omega) p).mpr ⟨hp, rfl⟩

/-- **Zero Composite Hits**: `PRIMEGAME` NEVER visits `2^m` for any composite `m ≥ 2`. -/
theorem primegame_never_hits_composite {m : ℕ} (hm : 2 ≤ m) (hcomp : ¬ Nat.Prime m) (t : ℕ) :
    primegame.step^[t] 2 ≠ 2 ^ m := by
  intro heq
  exact hcomp ((primegame_pow_two_iff_prime hm).mp ⟨t, heq⟩)

end TrialDivisionAndPrimegameCorrectness

/-!
## Part 4 — Exact Closed-Form Prime Step Count & Verified First-10-Primes Certificates
-/

section FirstTenPrimesCertificates

/-- Fast computable `testCandidateSteps` helper for kernel verification of the first 10 primes. -/
private def sumTestDivAux (N g : ℕ) : ℕ → ℕ
  | 0 => 0
  | d + 1 => if g < d + 1 then testDivSteps N (d + 1) + sumTestDivAux N g d else 0

private lemma sumTestDivAux_eq (N g : ℕ) :
    ∀ b : ℕ, sumTestDivAux N g b = ∑ d ∈ Finset.Ioc g b, testDivSteps N d := by
  intro b
  induction b with
  | zero =>
    unfold sumTestDivAux
    have h : Finset.Ioc g 0 = ∅ := by ext x; simp
    rw [h, Finset.sum_empty]
  | succ b ih =>
    unfold sumTestDivAux
    by_cases hgb : g < b + 1
    · simp only [hgb, ↓reduceIte]
      have hsplit : Finset.Ioc g (b + 1) = insert (b + 1) (Finset.Ioc g b) := by
        ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      have hnot : b + 1 ∉ Finset.Ioc g b := by simp
      rw [hsplit, Finset.sum_insert hnot, ih]
    · simp only [hgb, ↓reduceIte]
      have h : Finset.Ioc g (b + 1) = ∅ := by ext x; simp only [Finset.mem_Ioc, Finset.notMem_empty, iff_false]; omega
      rw [h, Finset.sum_empty]

private def fastStepCount : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | n + 2 =>
    let N := n + 2
    let g := maxProperDiv N
    fastStepCount (n + 1) + (3 * (N - 1) + 2 + (sumTestDivAux N g (N - 1) + (N / g) * (4 * g + 2) + 2))

private lemma fastStepCount_eq_primegameStepCount :
    ∀ n : ℕ, fastStepCount n = primegameStepCount n
  | 0 => by unfold fastStepCount primegameStepCount; simp
  | 1 => by unfold fastStepCount primegameStepCount; simp
  | n + 2 => by
    have ih := fastStepCount_eq_primegameStepCount (n + 1)
    rw [primegameStepCount_succ (by omega), ← ih]
    conv_lhs => unfold fastStepCount
    unfold advanceCandidateSteps testCandidateSteps
    dsimp only
    rw [show n + 1 + 1 = n + 2 by omega, show n + 2 - 1 = n + 1 by omega]
    rw [sumTestDivAux_eq (n + 2) (maxProperDiv (n + 2)) (n + 1)]
    have hIeq : Finset.Ioc (maxProperDiv (n + 2)) (n + 1) = Finset.Ioo (maxProperDiv (n + 2)) (n + 2) := by
      ext x; simp only [Finset.mem_Ioc, Finset.mem_Ioo]; omega
    rw [hIeq]

/-- **Verified Exact First-10-Primes `PRIMEGAME` Timestamps (`primegame_first_ten_primes`)**:
pure kernel/arithmetic certification of the exact classical timestamps AND `PRIMEGAME` hits for
ALL 10 primes `2, 3, 5, 7, 11, 13, 17, 19, 23, 29`:
`(2: 19), (3: 69), (5: 280), (7: 707), (11: 2363), (13: 3876), (17: 8068), (19: 11319), (23: 19201), (29: 36866)`! -/
theorem primegame_first_ten_primes :
    (primegameStepCount 2  = 19    ∧ primegame.step^[19]    2 = 2 ^ 2)  ∧
    (primegameStepCount 3  = 69    ∧ primegame.step^[69]    2 = 2 ^ 3)  ∧
    (primegameStepCount 5  = 280   ∧ primegame.step^[280]   2 = 2 ^ 5)  ∧
    (primegameStepCount 7  = 707   ∧ primegame.step^[707]   2 = 2 ^ 7)  ∧
    (primegameStepCount 11 = 2363  ∧ primegame.step^[2363]  2 = 2 ^ 11) ∧
    (primegameStepCount 13 = 3876  ∧ primegame.step^[3876]  2 = 2 ^ 13) ∧
    (primegameStepCount 17 = 8068  ∧ primegame.step^[8068]  2 = 2 ^ 17) ∧
    (primegameStepCount 19 = 11319 ∧ primegame.step^[11319] 2 = 2 ^ 19) ∧
    (primegameStepCount 23 = 19201 ∧ primegame.step^[19201] 2 = 2 ^ 23) ∧
    (primegameStepCount 29 = 36866 ∧ primegame.step^[36866] 2 = 2 ^ 29) := by
  have hit : ∀ p t : ℕ, Nat.Prime p → fastStepCount p = t → 1 ≤ t →
      primegameStepCount p = t ∧ primegame.step^[t] 2 = 2 ^ p := by
    intro p t hp hf ht1
    have hsc : primegameStepCount p = t := (fastStepCount_eq_primegameStepCount p).symm.trans hf
    refine ⟨hsc, ?_⟩
    exact (primegame_hit_iff_prime_and_stepCount ht1 p).mpr ⟨hp, hsc.symm⟩
  exact ⟨hit 2  19    (by decide) (by decide) (by decide),
         hit 3  69    (by decide) (by decide) (by decide),
         hit 5  280   (by decide) (by decide) (by decide),
         hit 7  707   (by decide) (by decide) (by decide),
         hit 11 2363  (by decide) (by decide) (by decide),
         hit 13 3876  (by decide) (by decide) (by decide),
         hit 17 8068  (by decide) (by decide) (by decide),
         hit 19 11319 (by decide) (by decide) (by decide),
         hit 23 19201 (by decide) (by decide) (by decide),
         hit 29 36866 (by decide) (by decide) (by decide)⟩

end FirstTenPrimesCertificates

/-!
## Part 5 — Master Capstone (`conway_fractran_primegame_master`)
-/

/-- **Master Capstone Theorem (`conway_fractran_primegame_master`)**:
Unites all four pillars of Conway's (1987) 14-fraction FRACTRAN `PRIMEGAME` theorem unconditionally:
1. **Minimal Linear Generalized-Collatz Embedding**: `primegameCollatzMap` is a linear (`b ≡ 0`)
   Conway `GenCollatzMap` of minimal primorial modulus `6469693230 = 2·3·5·7·11·13·17·19·23·29`
   whose iterates agree identically with `primegame.step^[t]` for all `t, n`.
2. **Exact 5-Lemma Macro-Step Engine**: all 5 macro-step transitions (`init_to_loop`, `sub_reload_step`,
   `div_mod_loop`, `nondiv_dec_d`, `div_exit`) with strict zero-intermediate-power-of-`2` invariants.
3. **Conway's (1987) Full `PRIMEGAME` Correctness Theorem** (on BOTH `primegame.step` AND
   `primegameCollatzMap.step`):
   - `∀ m ≥ 2, (∃ t, primegameCollatzMap.step^[t] 2 = 2^m) ↔ Nat.Prime m`
   - `∀ t ≥ 1, ∀ m, primegameCollatzMap.step^[t] 2 = 2^m ↔ Nat.Prime m ∧ t = primegameStepCount m`
   - Strict monotonic enumeration of all primes, infinitely many prime hits, zero composite hits!
4. **Exact Closed-Form First-10-Primes Timestamps**: exact verification of all 10 primes `2..29`
   up to `primegameStepCount 29 = 36866`. -/
theorem conway_fractran_primegame_master :
    -- (1) Minimal linear generalized-Collatz embedding (`m = 6469693230`, 10th primorial)
    (primegameCollatzMap.m = 6469693230 ∧
      primegame.lcmModulus = 2 * 3 * 5 * 7 * 11 * 13 * 17 * 19 * 23 * 29 ∧
      primegameCollatzMap.IsLinear ∧
      ∀ t n : ℕ, primegameCollatzMap.step^[t] n = primegame.step^[t] n) ∧
    -- (2) Exact 10-prime exponent-vector lockstep
    (∀ t : ℕ, ∀ s : Exp10, primegame.step^[t] s.decode = (Exp10.step^[t] s).decode) ∧
    -- (3) Conway's (1987) full `PRIMEGAME` correctness on the linear Conway generalized Collatz map
    ((∀ m : ℕ, 2 ≤ m → ((∃ t : ℕ, primegameCollatzMap.step^[t] 2 = 2 ^ m) ↔ Nat.Prime m)) ∧
     (∀ t : ℕ, 1 ≤ t → ∀ m : ℕ,
       primegameCollatzMap.step^[t] 2 = 2 ^ m ↔ Nat.Prime m ∧ t = primegameStepCount m) ∧
     (∀ p₁ p₂ : ℕ, Nat.Prime p₁ → Nat.Prime p₂ → p₁ < p₂ →
       primegameStepCount p₁ < primegameStepCount p₂) ∧
     (∀ T : ℕ, ∃ t > T, ∃ p : ℕ, Nat.Prime p ∧ primegameCollatzMap.step^[t] 2 = 2 ^ p) ∧
     (∀ m : ℕ, 2 ≤ m → ¬ Nat.Prime m → ∀ t : ℕ, primegameCollatzMap.step^[t] 2 ≠ 2 ^ m)) ∧
    -- (4) Exact closed-form timestamps for all 10 primes `2..29`
    ((primegameStepCount 2  = 19    ∧ primegameCollatzMap.step^[19]    2 = 2 ^ 2)  ∧
     (primegameStepCount 3  = 69    ∧ primegameCollatzMap.step^[69]    2 = 2 ^ 3)  ∧
     (primegameStepCount 5  = 280   ∧ primegameCollatzMap.step^[280]   2 = 2 ^ 5)  ∧
     (primegameStepCount 7  = 707   ∧ primegameCollatzMap.step^[707]   2 = 2 ^ 7)  ∧
     (primegameStepCount 11 = 2363  ∧ primegameCollatzMap.step^[2363]  2 = 2 ^ 11) ∧
     (primegameStepCount 13 = 3876  ∧ primegameCollatzMap.step^[3876]  2 = 2 ^ 13) ∧
     (primegameStepCount 17 = 8068  ∧ primegameCollatzMap.step^[8068]  2 = 2 ^ 17) ∧
     (primegameStepCount 19 = 11319 ∧ primegameCollatzMap.step^[11319] 2 = 2 ^ 19) ∧
     (primegameStepCount 23 = 19201 ∧ primegameCollatzMap.step^[19201] 2 = 2 ^ 23) ∧
     (primegameStepCount 29 = 36866 ∧ primegameCollatzMap.step^[36866] 2 = 2 ^ 29)) := by
  refine ⟨⟨primegame_lcmModulus_eq.2.2.1, primegame_lcmModulus_eq.1,
      primegame_lcmModulus_eq.2.2.2, primegame_collatz_iterate⟩,
    exp10_iter_lockstep,
    ⟨fun m hm => by simpa only [primegame_collatz_iterate] using primegame_pow_two_iff_prime hm,
     fun t ht m => by simpa only [primegame_collatz_iterate] using primegame_hit_iff_prime_and_stepCount ht m,
     fun p₁ p₂ h₁ h₂ hlt => (primegame_strictMono_primes h₁ h₂ hlt).1,
     fun T => by simpa only [primegame_collatz_iterate] using primegame_infinitely_many_primes T,
     fun m hm hcomp t => by simpa only [primegame_collatz_iterate] using primegame_never_hits_composite hm hcomp t⟩,
    ?_⟩
  have h10 := primegame_first_ten_primes
  simpa only [primegame_collatz_iterate] using h10

end
