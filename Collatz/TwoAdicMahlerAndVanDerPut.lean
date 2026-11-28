module

public import Collatz.MatthewsWattsMaps
public import Collatz.PadicMatthewsWattsErgodicity
public import Collatz.PadicConjugacyNonDifferentiability
public import Collatz.TwoAdic
public import Collatz.TwoAdicVolkenbornIntegrals
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Log
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Zify

/-!
# Exact `2`-Adic Mahler Series, Universal `C^ω` Decay of `T_{a,b}^m`, All-`k` Mahler `C^1`-Obstruction Rigidity of `Φ_{a,b}` & `Φ_{a,b}^{-1}`, and Universal Prime-`p` Van Der Put Isometry Basis

This standalone module develops the complete `2`-adic Mahler expansion theory and universal
prime-`p` Van Der Put basis theory for generalized Collatz maps `T_{a,b}^m` and their
Bernstein–Lagarias and Matthews–Watts conjugacies `Φ` and `Φ⁻¹` using strictly standard Lean
foundations (`{propext, Classical.choice, Quot.sound}`), purely finite sums, and default
compiler limits:

1. **Part 1 — Exact `2`-Adic Mahler Difference Engine & Closed Form for `T_{a,b}`**:
   - Linearity, congruence-on-`ℕ`, binomial shift law
     `a_n(f(· + k)) = ∑_{j=0}^k C(k, j) a_{n+j}(f)`, finite interpolation uniqueness, and
     affine-congruence divisibility `2^e ∣ a_n(f)` (`n ≥ 2`).
   - Exact closed-form Mahler series for ALL odd `a, b : ℤ` and ALL `n ≥ 2`:
     `a_0(T_{a,b}) = 0`, `a_1(T_{a,b}) = (a + b) / 2`, and
     `a_n(T_{a,b}) = (-1)^{n+1} · 2^{n-3} · ((a - 1) n + 2 b)`.
   - Exact valuation contrast: Collatz `T_{3,1}` satisfies
     `a_n(T) = (-1)^{n+1} · 2^{n-2} · (n + 1)` so `v_2(a_n(T)) = n - 2 + v_2(n + 1)`
     (attaining `n - 2` iff `n` is even!), whereas `T_{5,1}` (and every `a ≡ 1 mod 4`)
     satisfies `v_2(a_n(T_{a,b})) = n - 2` identically for ALL `n ≥ 2`!
2. **Part 2 — Universal `2^m`-Locally-Affine `C^ω(ℤ_2)` Decay Theorem (Pure-`ℤ` Proof)**:
   - Elementary Legendre binomial identity `v_2(C(2^m, j)) = m - v_2(j)` and sharp inequality
     `m - v_2(j) ≥ (2^m - j) / 2^{m-1}` (`1 ≤ j ≤ 2^m - 1`, equality iff `j = 2^{m-1}`).
   - `2^m`-periodic recurrence `a_{n + 2^m}(g) = -∑_{j=1}^{2^m - 1} C(2^m, j) a_{n+j}(g)` and
     sharp exponential decay `‖a_n(g)‖_2 ≤ 2^{2 - 1/2^{m-1} - n/2^{m-1}}` (with sharpness
     witness `1_{x ≡ 2^m - 1 mod 2^m}` for every `m ≥ 1`).
   - Universal `2^m`-locally-affine decay `‖a_n(f)‖_2 ≤ 2^{4 - n/2^{m-1}}`, plus the exact
     half-period slope identity `h_m(x + 2^{m-1}) + h_m(x) = (a + 1) h_{m-1}(x)` yielding the
     **SHARP** exponential `C^ω(ℤ_2)` decay `‖a_n(T_{a,b}^m)‖_2 ≤ 2^{2 - n/2^{m-1}}` for ALL
     `m ≥ 1`, ALL `n ≥ 0`, and ALL odd `a, b : ℤ` (hence `n · ‖a_n(T_{a,b}^m)‖_2 → 0`)!
3. **Part 3 — Unconditional All-`k`, All-Odd-`a ≠ 1` Mahler `C^1`-Obstruction Rigidity for BOTH `Φ_{a,b}` AND `Φ_{a,b}^{-1}`**:
   - Mod-`2^{d+1}` linearity (`d := v_2(a - 1)`), exact dyadic Chebyshev splitting polynomials
     `P_{k,r}, Q_{k,r}` with exact Legendre valuations
     `v_2(Q_{k,r}) = v_2(P_{k,r} - Q_{k,r}) = k + 2 t - 2 - s_2(t - 1) ≥ k`, exact `r = 0, 1`
     cancellation, `a_2 = 0`, `v_2(a_4) = 3 + d`, and induction
     `a_{2^k} ≡ 2 a_{2^{k-1}} (mod 2^{k + 2 + d})`.
   - **Headline Theorem**: for ALL odd `a ≠ 1`, ALL odd `b : ℤ`, and ALL `k ≥ 2`,
     `‖a_{2^k}(Φ_{a,b})‖_2 = ‖a_{2^k}(Φ_{a,b}^{-1})‖_2 = 2^{-(k + 1 + v_2(a - 1))}`
     (Collatz: `2^{-(k + 2)}` identically!), directly refuting `n · ‖a_n‖_2 → 0` and
     `2^{⌊log_2 n⌋} · ‖a_n‖_2 → 0`.
4. **Part 4 — Universal Prime-`p` Van Der Put Basis & Exact Isometry Rigidity**:
   - `vdpCoeff p f n`, `vdpBasis p j x`, exact finite expansion `f(n) = ∑_{j ≤ n} B_j(f) e_j(n)`
     and uniqueness for EVERY prime `p`.
   - Exact closed-form Van Der Put series:
     * `2`-adic: `B_{m + 2^k}(Φ_{a,b}^{-1}) = -b · 2^k / a^{s_2(m) + 1}` (Collatz: `-2^k / 3^{s_2(m) + 1}`),
     * General prime-`p` uniform Matthews–Watts: `B_{m + d p^k}(Φ_p^{-1}) = -b_d · p^k / a^{w_p(m) + 1}`.
   - Exact all-`n ≥ 1` isometry rigidity `‖B_n(Φ)‖_p = ‖B_n(Φ^{-1})‖_p = p^{-⌊log_p n⌋}`
     (`p^{⌊log_p n⌋} · ‖B_n‖_p = 1`), Van Der Put `C^1`-obstruction jump law, and prime-`p`
     linear-vs-nonlinear Mahler `a_p(Φ_p^{-1})` contrast.
5. **Part 5 — Master Capstone**: `two_adic_mahler_and_van_der_put_master`.
-/

@[expose] public section

namespace TwoAdicMahlerAndVanDerPut

open scoped BigOperators Classical
open Filter Topology

private instance fact_prime_two_mv : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-!
## Shared `p`-Adic Valuation & Ultrametric Helpers
-/

section SharedHelpers

variable {p : ℕ} [Fact (Nat.Prime p)]

private theorem padicInt_norm_sub_le_max_p (x y : ℤ_[p]) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  rw [PadicInt.norm_def, PadicInt.norm_def, PadicInt.norm_def, PadicInt.coe_sub]
  have h := IsUltrametricDist.dist_triangle_max (x : ℚ_[p]) 0 (y : ℚ_[p])
  simpa only [dist_eq_norm, sub_zero, zero_sub, norm_neg] using h

private theorem padicInt_norm_add_le_max_p (x y : ℤ_[p]) : ‖x + y‖ ≤ max ‖x‖ ‖y‖ := by
  simpa only [sub_neg_eq_add, norm_neg] using padicInt_norm_sub_le_max_p x (-y)

private theorem padicInt_norm_sum_le_p {ι : Type*} (s : Finset ι) (g : ι → ℤ_[p])
    {B : ℝ} (hB : 0 ≤ B) (hg : ∀ i ∈ s, ‖g i‖ ≤ B) :
    ‖∑ i ∈ s, g i‖ ≤ B := by
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (padicInt_norm_add_le_max_p _ _).trans
      (max_le (hg a (Finset.mem_insert_self a s))
        (ih fun i hi => hg i (Finset.mem_insert_of_mem hi)))

/-- Exact norm upper bound from `p`-power divisibility in `ℤ_[p]`. -/
theorem norm_le_p_inv_pow_of_dvd {k : ℕ} {z : ℤ_[p]} (hdvd : (p : ℤ_[p]) ^ k ∣ z) :
    ‖z‖ ≤ (1 / (p : ℝ)) ^ k := by
  have h := (norm_sub_le_p_pow_iff (p := p) k z 0).mpr
    (p_pow_dvd_iff_toZModPow.mp (by simpa using hdvd))
  simpa only [sub_zero, zpow_neg, zpow_natCast, one_div, inv_pow] using h

/-- Exact `p`-adic norm from exact `p`-power divisibility in `ℤ_[p]`. -/
theorem norm_eq_p_inv_pow_of_exact_dvd {k : ℕ} {z : ℤ_[p]}
    (hdvd : (p : ℤ_[p]) ^ k ∣ z) (hndvd : ¬ (p : ℤ_[p]) ^ (k + 1) ∣ z) :
    ‖z‖ = (1 / (p : ℝ)) ^ k := by
  have hz0 : z ≠ 0 := fun h0 => hndvd (h0 ▸ dvd_zero _)
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by
    exact_mod_cast (by have := prime_ge_two_padic (p := p); omega : 1 < p)
  have hle : ‖z‖ ≤ (p : ℝ) ^ (-(k : ℤ)) := by
    have h := (norm_sub_le_p_pow_iff (p := p) k z 0).mpr
      (p_pow_dvd_iff_toZModPow.mp (by simpa using hdvd))
    simpa only [sub_zero] using h
  have hnotle : ¬ ‖z‖ ≤ (p : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) := by
    intro h
    have hd := p_pow_dvd_iff_toZModPow.mpr
      ((norm_sub_le_p_pow_iff (p := p) (k + 1) z 0).mp (by simpa using h))
    exact hndvd (by simpa using hd)
  rw [PadicInt.norm_eq_zpow_neg_valuation hz0] at hle hnotle ⊢
  have hv_ge : k ≤ z.valuation := by
    by_contra hlt
    have hgt : (p : ℝ) ^ (-(k : ℤ)) < (p : ℝ) ^ (-(z.valuation : ℤ)) :=
      zpow_lt_zpow_right₀ hp_gt1 (by omega)
    linarith only [hle, hgt]
  have hv_lt : z.valuation < k + 1 := by
    by_contra hge
    have hle' : (p : ℝ) ^ (-(z.valuation : ℤ)) ≤ (p : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) :=
      zpow_le_zpow_right₀ hp_gt1.le (by omega)
    exact hnotle hle'
  have hv_eq : z.valuation = k := by omega
  rw [hv_eq, zpow_neg, zpow_natCast, one_div, inv_pow]

/-- Integer `p^m`-divisibility equivalence in `ℤ_[p]`. -/
theorem p_pow_dvd_intCast_iff (m : ℕ) (n : ℤ) :
    (p : ℤ_[p]) ^ m ∣ (n : ℤ_[p]) ↔ p ^ m ∣ n.natAbs := by
  have h := PadicInt.pow_p_dvd_int_iff (p := p) m n
  rw [h]
  exact Int.natCast_dvd

/-- Natural-number `p^m`-divisibility equivalence in `ℤ_[p]`. -/
theorem p_pow_dvd_natCast_iff (m n : ℕ) :
    (p : ℤ_[p]) ^ m ∣ (n : ℤ_[p]) ↔ p ^ m ∣ n := by
  have h := p_pow_dvd_intCast_iff (p := p) m (n : ℤ)
  simpa only [Int.cast_natCast, Int.natAbs_natCast] using h

/-- Exact `2`-adic divisibility of a nonzero natural number by `2^(multiplicity 2 n)`. -/
theorem two_pow_multiplicity_exact {n : ℕ} (hn : n ≠ 0) :
    2 ^ multiplicity 2 n ∣ n ∧ ¬ 2 ^ (multiplicity 2 n + 1) ∣ n := by
  constructor
  · exact (multiplicity_dvd_iff_le hn).mpr le_rfl
  · intro hd
    have hle := (multiplicity_dvd_iff_le hn).mp hd
    omega

/-- Exact `2`-adic norm of a nonzero natural number `n` in `ℤ_[2]`. -/
theorem norm_natCast_two_adic {n : ℕ} (hn : n ≠ 0) :
    ‖(n : ℤ_[2])‖ = (1 / 2 : ℝ) ^ (multiplicity 2 n) := by
  have ⟨hd, hnd⟩ := two_pow_multiplicity_exact hn
  exact norm_eq_p_inv_pow_of_exact_dvd (p := 2)
    ((p_pow_dvd_natCast_iff (p := 2) _ _).mpr hd)
    (mt (p_pow_dvd_natCast_iff (p := 2) _ _).mp hnd)

/-- Exact `2`-adic divisibility of a nonzero integer `z` by `2^(multiplicity 2 z.natAbs)`. -/
theorem two_pow_multiplicity_int_exact {z : ℤ} (hz : z ≠ 0) :
    (2 : ℤ_[2]) ^ multiplicity 2 z.natAbs ∣ (z : ℤ_[2]) ∧
      ¬ (2 : ℤ_[2]) ^ (multiplicity 2 z.natAbs + 1) ∣ (z : ℤ_[2]) := by
  have hne : z.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hz
  have ⟨hd, hnd⟩ := two_pow_multiplicity_exact hne
  exact ⟨(p_pow_dvd_intCast_iff (p := 2) _ _).mpr hd,
    mt (p_pow_dvd_intCast_iff (p := 2) _ _).mp hnd⟩

private theorem norm_two_padicInt : ‖(2 : ℤ_[2])‖ = (2 : ℝ)⁻¹ := by
  simpa using (PadicInt.norm_p (p := 2))

/-- Product multiplicity law for prime `2` in `ℕ`. -/
theorem multiplicity_two_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    multiplicity 2 (a * b) = multiplicity 2 a + multiplicity 2 b := by
  have hab : a * b ≠ 0 := Nat.mul_ne_zero ha hb
  set va := multiplicity 2 a
  set vb := multiplicity 2 b
  have ⟨hda, hnda⟩ := two_pow_multiplicity_exact ha
  have ⟨hdb, hndb⟩ := two_pow_multiplicity_exact hb
  change 2 ^ va ∣ a at hda
  change ¬ 2 ^ (va + 1) ∣ a at hnda
  change 2 ^ vb ∣ b at hdb
  change ¬ 2 ^ (vb + 1) ∣ b at hndb
  rcases hda with ⟨ua, hua⟩
  rcases hdb with ⟨ub, hub⟩
  have hua_odd : ua % 2 = 1 := by
    by_contra h
    have h2 : 2 ∣ ua := by omega
    rcases h2 with ⟨q, rfl⟩
    exact hnda ⟨q, by rw [hua, pow_succ]; ring⟩
  have hub_odd : ub % 2 = 1 := by
    by_contra h
    have h2 : 2 ∣ ub := by omega
    rcases h2 with ⟨q, rfl⟩
    exact hndb ⟨q, by rw [hub, pow_succ]; ring⟩
  have hd_prod : 2 ^ (va + vb) ∣ a * b :=
    ⟨ua * ub, by rw [hua, hub, pow_add]; ring⟩
  have hnd_prod : ¬ 2 ^ (va + vb + 1) ∣ a * b := by
    rintro ⟨q, hq⟩
    have hmul_eq : 2 ^ (va + vb) * (ua * ub) =
        2 ^ (va + vb) * (2 * q) := by
      calc 2 ^ (va + vb) * (ua * ub)
          = a * b := by rw [hua, hub, pow_add]; ring
        _ = 2 ^ (va + vb + 1) * q := hq
        _ = 2 ^ (va + vb) * (2 * q) := by rw [pow_succ]; ring
    have hcancel : ua * ub = 2 * q :=
      Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 2)) hmul_eq
    have hmod : (ua * ub) % 2 = 1 := by
      rw [Nat.mul_mod, hua_odd, hub_odd]
    omega
  have hle : va + vb ≤ multiplicity 2 (a * b) :=
    (multiplicity_dvd_iff_le hab).mp hd_prod
  have hlt : multiplicity 2 (a * b) < va + vb + 1 := by
    by_contra hge
    exact hnd_prod ((multiplicity_dvd_iff_le hab).mpr (by omega))
  omega

/-- Multiplicity of `2` in `2^k` equals `k`. -/
theorem multiplicity_two_pow (k : ℕ) : multiplicity 2 (2 ^ k) = k := by
  rw [Nat.multiplicity_prime_pow]

/-- Multiplicity of `2` in an odd natural number is `0`. -/
theorem multiplicity_two_of_odd {n : ℕ} (hodd : Odd n) : multiplicity 2 n = 0 := by
  rcases hodd with ⟨m, rfl⟩
  have hne : 2 * m + 1 ≠ 0 := by omega
  have hnd : ¬ 2 ^ 1 ∣ 2 * m + 1 := by omega
  by_contra h0
  exact hnd ((multiplicity_dvd_iff_le hne).mpr (by omega))

end SharedHelpers

/-!
===============================================================================
PART 1: EXACT `2`-ADIC MAHLER DIFFERENCE ENGINE & CLOSED FORM FOR `T_{a,b}`
===============================================================================
-/

section Part1MahlerEngineAndTab

variable {p : ℕ} [Fact (Nat.Prime p)]

/-- Agreement on `ℕ` implies identical Mahler coefficients. -/
theorem mahlerCoeff_congr_nat {f g : ℤ_[p] → ℤ_[p]}
    (h : ∀ k : ℕ, f (k : ℤ_[p]) = g (k : ℤ_[p])) (n : ℕ) :
    mahlerCoeff f n = mahlerCoeff g n := by
  unfold mahlerCoeff
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [h j]

/-- Additivity of Mahler coefficients. -/
theorem mahlerCoeff_add (f g : ℤ_[p] → ℤ_[p]) (n : ℕ) :
    mahlerCoeff (fun x => f x + g x) n = mahlerCoeff f n + mahlerCoeff g n := by
  unfold mahlerCoeff
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => by ring

/-- Subtractivity of Mahler coefficients. -/
theorem mahlerCoeff_sub (f g : ℤ_[p] → ℤ_[p]) (n : ℕ) :
    mahlerCoeff (fun x => f x - g x) n = mahlerCoeff f n - mahlerCoeff g n := by
  unfold mahlerCoeff
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => by ring

/-- Negation law for Mahler coefficients. -/
theorem mahlerCoeff_neg (f : ℤ_[p] → ℤ_[p]) (n : ℕ) :
    mahlerCoeff (fun x => -f x) n = -mahlerCoeff f n := by
  unfold mahlerCoeff
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => by ring

/-- Scalar multiplication law for Mahler coefficients. -/
theorem mahlerCoeff_const_mul (c : ℤ_[p]) (f : ℤ_[p] → ℤ_[p]) (n : ℕ) :
    mahlerCoeff (fun x => c * f x) n = c * mahlerCoeff f n := by
  unfold mahlerCoeff
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

/-- Constant functions have vanishing Mahler coefficients for all `n ≥ 1`. -/
theorem mahlerCoeff_const (c : ℤ_[p]) {n : ℕ} (hn : 1 ≤ n) :
    mahlerCoeff (fun _ : ℤ_[p] => c) n = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [mahlerCoeff_succ, sub_self]

/-- Unit-shift law: `a_n(f(· + 1)) = a_{n+1}(f) + a_n(f)`. -/
theorem mahlerCoeff_shift (f : ℤ_[p] → ℤ_[p]) (n : ℕ) :
    mahlerCoeff (fun x => f (x + 1)) n = mahlerCoeff f (n + 1) + mahlerCoeff f n := by
  linear_combination -(mahlerCoeff_succ f n)

/-- **Exact `k`-Shift Binomial Law**:
`a_n(f(· + k)) = ∑_{j=0}^k C(k, j) * a_{n + j}(f)` for EVERY `k, n : ℕ`! -/
theorem mahlerCoeff_shift_nat (f : ℤ_[p] → ℤ_[p]) (k n : ℕ) :
    mahlerCoeff (fun x => f (x + (k : ℤ_[p]))) n =
      ∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℤ_[p]) * mahlerCoeff f (n + j) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    have hrew : (fun x : ℤ_[p] => f (x + ((k + 1 : ℕ) : ℤ_[p]))) =
        fun x : ℤ_[p] => f ((x + 1) + (k : ℤ_[p])) := by
      funext x; push_cast; congr 1; ring
    rw [hrew, mahlerCoeff_shift (fun x => f (x + (k : ℤ_[p]))) n, ih (n + 1), ih n]
    rw [Finset.sum_range_succ'
      (fun j => (Nat.choose (k + 1) j : ℤ_[p]) * mahlerCoeff f (n + j)) (k + 1)]
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, add_zero]
    have hsplit :
        (∑ j ∈ Finset.range (k + 1),
          (Nat.choose (k + 1) (j + 1) : ℤ_[p]) * mahlerCoeff f (n + (j + 1))) =
        (∑ j ∈ Finset.range (k + 1),
          (Nat.choose k j : ℤ_[p]) * mahlerCoeff f (n + 1 + j)) +
        (∑ j ∈ Finset.range (k + 1),
          (Nat.choose k (j + 1) : ℤ_[p]) * mahlerCoeff f (n + (j + 1))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Nat.choose_succ_succ, Nat.cast_add, show n + (j + 1) = n + 1 + j by omega]
      ring
    rw [hsplit]
    have htail :
        (∑ j ∈ Finset.range (k + 1),
          (Nat.choose k (j + 1) : ℤ_[p]) * mahlerCoeff f (n + (j + 1))) + mahlerCoeff f n =
        ∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℤ_[p]) * mahlerCoeff f (n + j) := by
      rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self k), Nat.cast_zero,
        zero_mul, add_zero]
      rw [Finset.sum_range_succ'
        (fun j => (Nat.choose k j : ℤ_[p]) * mahlerCoeff f (n + j)) k]
      simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, add_zero]
    linear_combination -htail

/-- **Exact Uniqueness of Finite Binomial Interpolation**:
if `f(m) = ∑_{n=0}^m C(m, n) * c n` for all `m : ℕ`, then `c n = mahlerCoeff f n` identically! -/
theorem mahlerCoeff_unique_of_interpolation (f : ℤ_[p] → ℤ_[p]) (c : ℕ → ℤ_[p])
    (hinterp : ∀ m : ℕ, f (m : ℤ_[p]) =
      ∑ n ∈ Finset.range (m + 1), (Nat.choose m n : ℤ_[p]) * c n) :
    ∀ n : ℕ, c n = mahlerCoeff f n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hm1 := hinterp n
    have hm2 := mahler_finite_interpolation f n
    have hEq :
        (∑ j ∈ Finset.range (n + 1), (Nat.choose n j : ℤ_[p]) * c j) =
        ∑ j ∈ Finset.range (n + 1), (Nat.choose n j : ℤ_[p]) * mahlerCoeff f j :=
      hm1.symm.trans hm2
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.choose_self, Nat.cast_one,
      one_mul, one_mul] at hEq
    have hprev :
        (∑ j ∈ Finset.range n, (Nat.choose n j : ℤ_[p]) * c j) =
        ∑ j ∈ Finset.range n, (Nat.choose n j : ℤ_[p]) * mahlerCoeff f j := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [ih j (Finset.mem_range.mp hj)]
    linear_combination hEq - hprev

/-- **Exact Congruence-to-Affine Divisibility Lemma**:
if `f(k) ≡ c₀ + c₁ * k (mod p^e)` for all `k : ℕ`, then `p^e ∣ mahlerCoeff f n` for ALL `n ≥ 2`! -/
theorem mahlerCoeff_dvd_of_congr_affine (f : ℤ_[p] → ℤ_[p]) (c₀ c₁ : ℤ_[p]) (e : ℕ)
    (hcong : ∀ k : ℕ, (p : ℤ_[p]) ^ e ∣ (f (k : ℤ_[p]) - (c₀ + c₁ * (k : ℤ_[p]))))
    {n : ℕ} (hn : 2 ≤ n) :
    (p : ℤ_[p]) ^ e ∣ mahlerCoeff f n := by
  have hsub : mahlerCoeff f n =
      mahlerCoeff (fun x => f x - (c₀ + c₁ * x)) n := by
    rw [mahlerCoeff_sub, mahlerCoeff_affine_eq_zero c₀ c₁ hn, sub_zero]
  rw [hsub]
  unfold mahlerCoeff
  refine Finset.dvd_sum fun j _ => ?_
  exact dvd_mul_of_dvd_right (hcong j) _

/-! ### Exact Closed-Form Mahler Series for `T_{a,b}` (`affStep2 a b`) -/

/-- Exact `n`-th alternating sum of `(-1)^j`:
`∑_{j=0}^n (-1)^{n-j} C(n, j) (-1)^j = (-1)^n * 2^n`. -/
private theorem sum_mahler_neg_one_pow (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), (-1 : ℤ_[2]) ^ (n - j) * (Nat.choose n j : ℤ_[2]) * (-1 : ℤ_[2]) ^ j =
      (-1 : ℤ_[2]) ^ n * (2 : ℤ_[2]) ^ n := by
  have h1 : ∀ j ∈ Finset.range (n + 1),
      (-1 : ℤ_[2]) ^ (n - j) * (Nat.choose n j : ℤ_[2]) * (-1 : ℤ_[2]) ^ j =
      (-1 : ℤ_[2]) ^ n * (Nat.choose n j : ℤ_[2]) := by
    intro j hj
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    calc (-1 : ℤ_[2]) ^ (n - j) * (Nat.choose n j : ℤ_[2]) * (-1 : ℤ_[2]) ^ j
        = ((-1 : ℤ_[2]) ^ (n - j) * (-1 : ℤ_[2]) ^ j) * (Nat.choose n j : ℤ_[2]) := by ring
      _ = (-1 : ℤ_[2]) ^ (n - j + j) * (Nat.choose n j : ℤ_[2]) := by rw [← pow_add]
      _ = (-1 : ℤ_[2]) ^ n * (Nat.choose n j : ℤ_[2]) := by rw [Nat.sub_add_cancel hjn]
  rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
  have hsum : (∑ j ∈ Finset.range (n + 1), (Nat.choose n j : ℤ_[2])) = (2 : ℤ_[2]) ^ n := by
    exact_mod_cast Nat.sum_range_choose n
  rw [hsum]

/-- Exact `n`-th alternating sum of `j * (-1)^j` (`n ≥ 1`):
`∑_{j=0}^n (-1)^{n-j} C(n, j) * (j * (-1)^j) = (-1)^n * n * 2^{n-1}`. -/
private theorem sum_mahler_mul_neg_one_pow {n : ℕ} (hn : 1 ≤ n) :
    ∑ j ∈ Finset.range (n + 1),
        (-1 : ℤ_[2]) ^ (n - j) * (Nat.choose n j : ℤ_[2]) * ((j : ℤ_[2]) * (-1 : ℤ_[2]) ^ j) =
      (-1 : ℤ_[2]) ^ n * (n : ℤ_[2]) * (2 : ℤ_[2]) ^ (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h1 : ∀ j ∈ Finset.range (m + 2),
      (-1 : ℤ_[2]) ^ (m + 1 - j) * (Nat.choose (m + 1) j : ℤ_[2]) * ((j : ℤ_[2]) * (-1 : ℤ_[2]) ^ j) =
      (-1 : ℤ_[2]) ^ (m + 1) * ((j * Nat.choose (m + 1) j : ℕ) : ℤ_[2]) := by
    intro j hj
    have hjm : j ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    push_cast
    calc (-1 : ℤ_[2]) ^ (m + 1 - j) * (Nat.choose (m + 1) j : ℤ_[2]) * ((j : ℤ_[2]) * (-1 : ℤ_[2]) ^ j)
        = ((-1 : ℤ_[2]) ^ (m + 1 - j) * (-1 : ℤ_[2]) ^ j) * ((j : ℤ_[2]) * (Nat.choose (m + 1) j : ℤ_[2])) := by ring
      _ = (-1 : ℤ_[2]) ^ (m + 1 - j + j) * ((j : ℤ_[2]) * (Nat.choose (m + 1) j : ℤ_[2])) := by rw [← pow_add]
      _ = (-1 : ℤ_[2]) ^ (m + 1) * ((j : ℤ_[2]) * (Nat.choose (m + 1) j : ℤ_[2])) := by rw [Nat.sub_add_cancel hjm]
  rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
  have hnat : ∑ j ∈ Finset.range (m + 2), j * Nat.choose (m + 1) j = (m + 1) * 2 ^ m := by
    rw [Finset.sum_range_succ']
    simp only [zero_mul, add_zero]
    have hterm : ∀ j ∈ Finset.range (m + 1),
        (j + 1) * Nat.choose (m + 1) (j + 1) = (m + 1) * Nat.choose m j := fun j _ => by
      have h := Nat.add_one_mul_choose_eq m j
      linarith [h]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Nat.sum_range_choose m]
  have hcast : (∑ j ∈ Finset.range (m + 2), ((j * Nat.choose (m + 1) j : ℕ) : ℤ_[2])) =
      ((m + 1 : ℕ) : ℤ_[2]) * (2 : ℤ_[2]) ^ m := by
    rw [← Nat.cast_sum, hnat]
    push_cast; rfl
  rw [hcast, Nat.add_sub_cancel]
  ring

/-- Exact parity-splitting identity on `ℕ`:
`4 * T_{a,b}(j) = (a + 1) * j + b - (-1)^j * ((a - 1) * j + b)`. -/
private theorem four_mul_affStep2_natCast {a b : ℤ} (ha : Odd a) (hb : Odd b) (j : ℕ) :
    4 * affStep2 a b ha hb (j : ℤ_[2]) =
      (((a + 1 : ℤ) : ℤ_[2]) * (j : ℤ_[2]) + (b : ℤ_[2])) -
        (-1 : ℤ_[2]) ^ j * (((a - 1 : ℤ) : ℤ_[2]) * (j : ℤ_[2]) + (b : ℤ_[2])) := by
  by_cases hj : j % 2 = 0
  · have h2 : (2 : ℤ_[2]) ∣ (j : ℤ_[2]) := (p_pow_dvd_natCast_iff (p := 2) 1 j).mpr (by omega)
    have hstep := affStep2_even ha hb h2
    have hsign : (-1 : ℤ_[2]) ^ j = 1 := by
      rcases Nat.even_iff.mpr hj with ⟨k, rfl⟩
      rw [show k + k = 2 * k by omega, pow_mul]; norm_num
    rw [hsign, one_mul]
    have h4 : 4 * affStep2 a b ha hb (j : ℤ_[2]) = 2 * (2 * affStep2 a b ha hb (j : ℤ_[2])) := by ring
    rw [h4, hstep]
    push_cast; ring
  · have h2 : ¬ (2 : ℤ_[2]) ∣ (j : ℤ_[2]) := fun hd =>
      hj (Nat.dvd_iff_mod_eq_zero.mp ((p_pow_dvd_natCast_iff (p := 2) 1 j).mp (by simpa using hd)))
    have hstep := affStep2_odd ha hb h2
    have hsign : (-1 : ℤ_[2]) ^ j = -1 := by
      have hodd : Odd j := Nat.odd_iff.mpr (by omega)
      rcases hodd with ⟨k, rfl⟩
      rw [pow_add, pow_mul, pow_one]; norm_num
    rw [hsign]
    have h4 : 4 * affStep2 a b ha hb (j : ℤ_[2]) = 2 * (2 * affStep2 a b ha hb (j : ℤ_[2])) := by ring
    rw [h4, hstep]
    push_cast; ring

/-- `a_0(T_{a,b}) = 0` for all odd `a, b : ℤ`. -/
theorem mahlerCoeff_affStep2_zero {a b : ℤ} (ha : Odd a) (hb : Odd b) :
    mahlerCoeff (affStep2 a b ha hb) 0 = 0 := by
  rw [mahlerCoeff_zero]
  apply mul_left_cancel₀ two_ne_zero_padic
  rw [affStep2_even ha hb (dvd_zero _), mul_zero]

/-- `a_1(T_{a,b}) = (a + b) / 2` (exact in `ℤ_[2]` and `ℚ_[2]`) for all odd `a, b : ℤ`. -/
theorem mahlerCoeff_affStep2_one {a b : ℤ} (ha : Odd a) (hb : Odd b) :
    2 * mahlerCoeff (affStep2 a b ha hb) 1 = (a : ℤ_[2]) + (b : ℤ_[2]) ∧
    (mahlerCoeff (affStep2 a b ha hb) 1 : ℚ_[2]) = ((a : ℚ_[2]) + (b : ℚ_[2])) / 2 := by
  have h1 : 2 * mahlerCoeff (affStep2 a b ha hb) 1 = (a : ℤ_[2]) + (b : ℤ_[2]) := by
    rw [mahlerCoeff_one]
    have h0 : affStep2 a b ha hb 0 = 0 := by
      simpa [mahlerCoeff_zero] using mahlerCoeff_affStep2_zero ha hb
    have hodd1 : ¬ (2 : ℤ_[2]) ∣ (1 : ℤ_[2]) := by
      intro hd
      have hnat := (p_pow_dvd_natCast_iff (p := 2) 1 1).mp (by simpa using hd)
      norm_num at hnat
    rw [h0, sub_zero, affStep2_odd ha hb hodd1, mul_one]
  refine ⟨h1, ?_⟩
  have hQ := congrArg (fun z : ℤ_[2] => (z : ℚ_[2])) h1
  have h2c : ((2 : ℤ_[2]) : ℚ_[2]) = 2 := rfl
  simp only [PadicInt.coe_mul, PadicInt.coe_add, PadicInt.coe_intCast, h2c] at hQ
  have h2ne : (2 : ℚ_[2]) ≠ 0 := by norm_num
  rw [eq_div_iff h2ne]
  linear_combination hQ

/-- Exact `n = 2` Mahler coefficient of `T_{a,b}`: `a_2(T_{a,b}) = -(a - 1 + b)`. -/
theorem mahlerCoeff_affStep2_two {a b : ℤ} (ha : Odd a) (hb : Odd b) :
    mahlerCoeff (affStep2 a b ha hb) 2 = -(((a - 1 + b : ℤ) : ℤ_[2])) := by
  apply mul_left_cancel₀ two_ne_zero_padic
  rw [mahlerCoeff_two]
  have h0 : affStep2 a b ha hb 0 = 0 := by
    simpa [mahlerCoeff_zero] using mahlerCoeff_affStep2_zero ha hb
  have h1 : 2 * affStep2 a b ha hb 1 = (a : ℤ_[2]) + (b : ℤ_[2]) := by
    have := (mahlerCoeff_affStep2_one ha hb).1
    rw [mahlerCoeff_one, h0, sub_zero] at this
    exact this
  have h2 : 2 * affStep2 a b ha hb 2 = 2 := affStep2_even ha hb (dvd_refl 2)
  push_cast
  linear_combination h2 - 2 * h1 + 2 * h0

/-- **Exact Closed-Form `2`-Adic Mahler Series of `T_{a,b}` (ALL Odd `a, b : ℤ`, ALL `n ≥ 2`)**:
1. In `ℤ_[2]`: `2 * a_n(T_{a,b}) = (-1)^{n+1} * 2^{n-2} * ((a - 1) * n + 2 * b)` (`∀ n ≥ 2`),
2. In `ℤ_[2]` for `n ≥ 3`: `a_n(T_{a,b}) = (-1)^{n+1} * 2^{n-3} * ((a - 1) * n + 2 * b)`,
3. In `ℚ_[2]`: `(a_n(T_{a,b}) : ℚ_[2]) = (-1)^{n+1} * 2^{n-3} * ((a - 1) * n + 2 * b)` (`∀ n ≥ 2`)! -/
theorem mahlerCoeff_affStep2_closed_form {a b : ℤ} (ha : Odd a) (hb : Odd b)
    {n : ℕ} (hn : 2 ≤ n) :
    2 * mahlerCoeff (affStep2 a b ha hb) n =
      (-1 : ℤ_[2]) ^ (n + 1) * (2 : ℤ_[2]) ^ (n - 2) *
        (((a - 1 : ℤ) : ℤ_[2]) * (n : ℤ_[2]) + 2 * (b : ℤ_[2])) ∧
    (3 ≤ n → mahlerCoeff (affStep2 a b ha hb) n =
      (-1 : ℤ_[2]) ^ (n + 1) * (2 : ℤ_[2]) ^ (n - 3) *
        (((a - 1 : ℤ) : ℤ_[2]) * (n : ℤ_[2]) + 2 * (b : ℤ_[2]))) ∧
    (mahlerCoeff (affStep2 a b ha hb) n : ℚ_[2]) =
      (-1 : ℚ_[2]) ^ (n + 1) * (2 : ℚ_[2]) ^ ((n : ℤ) - 3) *
        (((a - 1 : ℤ) : ℚ_[2]) * (n : ℚ_[2]) + 2 * (b : ℚ_[2])) := by
  have h4 : 4 * mahlerCoeff (affStep2 a b ha hb) n =
      (-1 : ℤ_[2]) ^ (n + 1) * (2 : ℤ_[2]) ^ (n - 1) *
        (((a - 1 : ℤ) : ℤ_[2]) * (n : ℤ_[2]) + 2 * (b : ℤ_[2])) := by
    rw [← mahlerCoeff_const_mul 4 (affStep2 a b ha hb) n]
    have hsplit : mahlerCoeff (fun x => 4 * affStep2 a b ha hb x) n =
        mahlerCoeff (fun x => ((a + 1 : ℤ) : ℤ_[2]) * x + (b : ℤ_[2])) n -
          ∑ j ∈ Finset.range (n + 1),
            (-1 : ℤ_[2]) ^ (n - j) * (Nat.choose n j : ℤ_[2]) *
              ((-1 : ℤ_[2]) ^ j * (((a - 1 : ℤ) : ℤ_[2]) * (j : ℤ_[2]) + (b : ℤ_[2]))) := by
      unfold mahlerCoeff
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only
      rw [four_mul_affStep2_natCast ha hb j]
      ring
    rw [hsplit]
    have haff0 : mahlerCoeff (fun x : ℤ_[2] => ((a + 1 : ℤ) : ℤ_[2]) * x + (b : ℤ_[2])) n = 0 := by
      have heq : (fun x : ℤ_[2] => ((a + 1 : ℤ) : ℤ_[2]) * x + (b : ℤ_[2])) =
          fun x : ℤ_[2] => (b : ℤ_[2]) + ((a + 1 : ℤ) : ℤ_[2]) * x := by
        funext x; ring
      rw [heq]
      exact mahlerCoeff_affine_eq_zero _ _ hn
    rw [haff0, zero_sub]
    have hsum_decomp :
        (∑ j ∈ Finset.range (n + 1),
          (-1 : ℤ_[2]) ^ (n - j) * (Nat.choose n j : ℤ_[2]) *
            ((-1 : ℤ_[2]) ^ j * (((a - 1 : ℤ) : ℤ_[2]) * (j : ℤ_[2]) + (b : ℤ_[2])))) =
        ((a - 1 : ℤ) : ℤ_[2]) *
          (∑ j ∈ Finset.range (n + 1),
            (-1 : ℤ_[2]) ^ (n - j) * (Nat.choose n j : ℤ_[2]) * ((j : ℤ_[2]) * (-1 : ℤ_[2]) ^ j)) +
        (b : ℤ_[2]) *
          (∑ j ∈ Finset.range (n + 1),
            (-1 : ℤ_[2]) ^ (n - j) * (Nat.choose n j : ℤ_[2]) * (-1 : ℤ_[2]) ^ j) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsum_decomp, sum_mahler_mul_neg_one_pow (by omega), sum_mahler_neg_one_pow n]
    have hpow2 : (2 : ℤ_[2]) ^ n = (2 : ℤ_[2]) ^ (n - 1) * 2 := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    rw [hpow2, pow_succ]
    ring
  have h2eq : 2 * mahlerCoeff (affStep2 a b ha hb) n =
      (-1 : ℤ_[2]) ^ (n + 1) * (2 : ℤ_[2]) ^ (n - 2) *
        (((a - 1 : ℤ) : ℤ_[2]) * (n : ℤ_[2]) + 2 * (b : ℤ_[2])) := by
    apply mul_left_cancel₀ two_ne_zero_padic
    have hpow : (2 : ℤ_[2]) ^ (n - 1) = 2 * (2 : ℤ_[2]) ^ (n - 2) := by
      rw [← pow_succ', show n - 2 + 1 = n - 1 by omega]
    calc 2 * (2 * mahlerCoeff (affStep2 a b ha hb) n)
        = 4 * mahlerCoeff (affStep2 a b ha hb) n := by ring
      _ = (-1 : ℤ_[2]) ^ (n + 1) * (2 : ℤ_[2]) ^ (n - 1) *
            (((a - 1 : ℤ) : ℤ_[2]) * (n : ℤ_[2]) + 2 * (b : ℤ_[2])) := h4
      _ = 2 * ((-1 : ℤ_[2]) ^ (n + 1) * (2 : ℤ_[2]) ^ (n - 2) *
            (((a - 1 : ℤ) : ℤ_[2]) * (n : ℤ_[2]) + 2 * (b : ℤ_[2]))) := by rw [hpow]; ring
  refine ⟨h2eq, ?_, ?_⟩
  · intro hn3
    apply mul_left_cancel₀ two_ne_zero_padic
    have hpow : (2 : ℤ_[2]) ^ (n - 2) = 2 * (2 : ℤ_[2]) ^ (n - 3) := by
      rw [← pow_succ', show n - 3 + 1 = n - 2 by omega]
    rw [h2eq, hpow]; ring
  · have hQ := congrArg (fun z : ℤ_[2] => (z : ℚ_[2])) h2eq
    have h2c : ((2 : ℤ_[2]) : ℚ_[2]) = 2 := rfl
    simp only [PadicInt.coe_mul, PadicInt.coe_add, PadicInt.coe_pow, PadicInt.coe_neg,
      PadicInt.coe_one, PadicInt.coe_intCast, PadicInt.coe_natCast, h2c] at hQ
    have h2ne : (2 : ℚ_[2]) ≠ 0 := by norm_num
    have hzpow : (2 : ℚ_[2]) ^ ((n : ℤ) - 3) * 2 = (2 : ℚ_[2]) ^ (n - 2) := by
      rw [← zpow_natCast (2 : ℚ_[2]) (n - 2), ← zpow_add_one₀ h2ne]
      congr 1; omega
    apply mul_left_cancel₀ h2ne
    rw [hQ]
    calc (-1 : ℚ_[2]) ^ (n + 1) * (2 : ℚ_[2]) ^ (n - 2) *
            (((a - 1 : ℤ) : ℚ_[2]) * (n : ℚ_[2]) + 2 * (b : ℚ_[2]))
        = (-1 : ℚ_[2]) ^ (n + 1) * ((2 : ℚ_[2]) ^ ((n : ℤ) - 3) * 2) *
            (((a - 1 : ℤ) : ℚ_[2]) * (n : ℚ_[2]) + 2 * (b : ℚ_[2])) := by rw [hzpow]
      _ = 2 * ((-1 : ℚ_[2]) ^ (n + 1) * (2 : ℚ_[2]) ^ ((n : ℤ) - 3) *
            (((a - 1 : ℤ) : ℚ_[2]) * (n : ℚ_[2]) + 2 * (b : ℚ_[2]))) := by ring

/-- **Exact Collatz `T_{3,1}` Mahler Closed Form & Valuation Contrast**:
for ALL `n ≥ 2`:
1. `a_n(T) = (-1)^{n+1} * 2^{n-2} * (n + 1)` in `ℤ_[2]`,
2. `‖a_n(T)‖_2 = (1 / 2)^(n - 2 + multiplicity 2 (n + 1))`,
3. `‖a_n(T)‖_2 = (1 / 2)^(n - 2) ↔ Even n` (attains `v_2 = n - 2` iff `n` is even,
   strictly smaller norm for every odd `n`!). -/
theorem mahlerCoeff_compStep2_exact_and_valuation {n : ℕ} (hn : 2 ≤ n) :
    mahlerCoeff compStep2 n =
      (-1 : ℤ_[2]) ^ (n + 1) * (2 : ℤ_[2]) ^ (n - 2) * ((n + 1 : ℕ) : ℤ_[2]) ∧
    ‖mahlerCoeff compStep2 n‖ = (1 / 2 : ℝ) ^ (n - 2 + multiplicity 2 (n + 1)) ∧
    (‖mahlerCoeff compStep2 n‖ = (1 / 2 : ℝ) ^ (n - 2) ↔ Even n) := by
  have heq_fn : compStep2 = affStep2 3 1 (by decide) (by decide) :=
    (funext affStep2_three_one_eq_compStep2).symm
  have hformula : mahlerCoeff compStep2 n =
      (-1 : ℤ_[2]) ^ (n + 1) * (2 : ℤ_[2]) ^ (n - 2) * ((n + 1 : ℕ) : ℤ_[2]) := by
    rw [heq_fn]
    apply mul_left_cancel₀ two_ne_zero_padic
    rw [(mahlerCoeff_affStep2_closed_form (a := 3) (b := 1) (by decide) (by decide) hn).1]
    push_cast; ring
  have hnorm : ‖mahlerCoeff compStep2 n‖ = (1 / 2 : ℝ) ^ (n - 2 + multiplicity 2 (n + 1)) := by
    rw [hformula, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      norm_pow, norm_two_padicInt, norm_natCast_two_adic (by omega : n + 1 ≠ 0),
      one_div, ← pow_add]
  refine ⟨hformula, hnorm, ?_⟩
  rw [hnorm]
  constructor
  · intro heq
    have hinj : n - 2 + multiplicity 2 (n + 1) = n - 2 := by
      by_contra hne
      have hpos : 0 < multiplicity 2 (n + 1) := by omega
      have hlt : (1 / 2 : ℝ) ^ (n - 2 + multiplicity 2 (n + 1)) < (1 / 2 : ℝ) ^ (n - 2) :=
        pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (by omega)
      linarith only [heq, hlt]
    have hm0 : multiplicity 2 (n + 1) = 0 := by omega
    have hnd2 : ¬ 2 ∣ (n + 1) := by
      intro hd
      have hle : 1 ≤ multiplicity 2 (n + 1) :=
        (multiplicity_dvd_iff_le (by omega : n + 1 ≠ 0)).mp (by simpa using hd)
      omega
    exact Nat.even_iff.mpr (by omega)
  · intro hev
    have hodd : Odd (n + 1) := by rcases hev with ⟨k, rfl⟩; exact ⟨k, by omega⟩
    rw [multiplicity_two_of_odd hodd, add_zero]

/-- **Exact `a ≡ 1 (mod 4)` Flat-Valuation Law**:
for EVERY odd `a, b : ℤ` with `4 ∣ (a - 1)` (such as `T_{5,1}`) and EVERY `n ≥ 2`,
`‖a_n(T_{a,b})‖_2 = (1 / 2)^(n - 2)` IDENTICALLY (no odd-`n` valuation jumps!). -/
theorem norm_mahlerCoeff_affStep2_of_four_dvd {a b : ℤ} (ha : Odd a) (hb : Odd b)
    (h4 : (4 : ℤ) ∣ (a - 1)) {n : ℕ} (hn : 2 ≤ n) :
    ‖mahlerCoeff (affStep2 a b ha hb) n‖ = (1 / 2 : ℝ) ^ (n - 2) := by
  rcases h4 with ⟨q, hq⟩
  have h2eq := (mahlerCoeff_affStep2_closed_form ha hb hn).1
  have hfactor : mahlerCoeff (affStep2 a b ha hb) n =
      (-1 : ℤ_[2]) ^ (n + 1) * (2 : ℤ_[2]) ^ (n - 2) * (((2 * q * (n : ℤ) + b : ℤ) : ℤ_[2])) := by
    apply mul_left_cancel₀ two_ne_zero_padic
    rw [h2eq, hq]
    push_cast; ring
  have hodd_factor : Odd (2 * q * (n : ℤ) + b) := by
    rcases hb with ⟨kb, rfl⟩
    exact ⟨q * (n : ℤ) + kb, by ring⟩
  have hunit : IsUnit (((2 * q * (n : ℤ) + b : ℤ) : ℤ_[2])) :=
    isUnit_intCast_of_coprime_p (p := 2) (odd_int_coprime_two hodd_factor)
  rw [hfactor, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    norm_pow, norm_two_padicInt, (PadicInt.isUnit_iff).mp hunit, mul_one, one_div]

/-- **Exact `T_{5,1}` Closed Form & Valuation Rigidity (`v_2(a_n(T_{5,1})) = n - 2` ALL `n ≥ 2`)**:
stark contrast with Collatz `T_{3,1}` (`v_2(a_n(T_{3,1})) = n - 2 + v_2(n + 1)`). -/
theorem mahlerCoeff_T51_exact_and_valuation {n : ℕ} (hn : 2 ≤ n) :
    mahlerCoeff (affStep2 5 1 (by decide) (by decide)) n =
      (-1 : ℤ_[2]) ^ (n + 1) * (2 : ℤ_[2]) ^ (n - 2) * ((2 * n + 1 : ℕ) : ℤ_[2]) ∧
    ‖mahlerCoeff (affStep2 5 1 (by decide) (by decide)) n‖ = (1 / 2 : ℝ) ^ (n - 2) := by
  refine ⟨?_, norm_mahlerCoeff_affStep2_of_four_dvd (by decide) (by decide) (by decide) hn⟩
  apply mul_left_cancel₀ two_ne_zero_padic
  rw [(mahlerCoeff_affStep2_closed_form (a := 5) (b := 1) (by decide) (by decide) hn).1]
  push_cast; ring

end Part1MahlerEngineAndTab

/-!
===============================================================================
PART 2: UNIVERSAL `2^m`-LOCALLY-AFFINE `C^ω(ℤ_2)` DECAY THEOREM
        (PURE-`ℤ` RECURRENCE PROOF, ZERO `ℚ_2(ζ_{2^m})`!)
===============================================================================
-/

section Part2LocallyAffineDecay

/-- Exact `2`-adic symmetry: for `1 ≤ k < 2^m`, `multiplicity 2 (2^m - k) = multiplicity 2 k`. -/
theorem multiplicity_two_pow_sub {m k : ℕ} (hk1 : 1 ≤ k) (hkm : k < 2 ^ m) :
    multiplicity 2 (2 ^ m - k) = multiplicity 2 k := by
  have hk0 : k ≠ 0 := by omega
  have hsub0 : 2 ^ m - k ≠ 0 := by omega
  have hlt_m : multiplicity 2 k < m := by
    by_contra hge
    have hd : 2 ^ m ∣ k := (multiplicity_dvd_iff_le hk0).mpr (by omega)
    have hle := Nat.le_of_dvd (by omega) hd
    omega
  have hd_iff : ∀ e : ℕ, e ≤ m → (2 ^ e ∣ (2 ^ m - k) ↔ 2 ^ e ∣ k) := fun e hem => by
    have hpow : 2 ^ e ∣ 2 ^ m := Nat.pow_dvd_pow 2 hem
    constructor
    · intro hsub
      exact (Nat.dvd_add_right hsub).mp (by rwa [Nat.sub_add_cancel (by omega : k ≤ 2 ^ m)])
    · intro hk
      exact Nat.dvd_sub hpow hk
  have hd_sub : 2 ^ multiplicity 2 k ∣ (2 ^ m - k) :=
    (hd_iff (multiplicity 2 k) (by omega)).mpr ((multiplicity_dvd_iff_le hk0).mpr le_rfl)
  have hnd_sub : ¬ 2 ^ (multiplicity 2 k + 1) ∣ (2 ^ m - k) := by
    rw [hd_iff (multiplicity 2 k + 1) (by omega)]
    exact (two_pow_multiplicity_exact hk0).2
  have hge : multiplicity 2 k ≤ multiplicity 2 (2 ^ m - k) :=
    (multiplicity_dvd_iff_le hsub0).mp hd_sub
  have hlt : multiplicity 2 (2 ^ m - k) < multiplicity 2 k + 1 := by
    by_contra h
    exact hnd_sub ((multiplicity_dvd_iff_le hsub0).mpr (by omega))
  omega

/-- Every binomial coefficient `C(2^m - 1, r)` (`r < 2^m`) is ODD (pure elementary `ℕ` proof). -/
theorem odd_choose_two_pow_sub_one (m r : ℕ) (hr : r < 2 ^ m) :
    Odd (Nat.choose (2 ^ m - 1) r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hprev := ih (by omega)
    have hne_prev : Nat.choose (2 ^ m - 1) r ≠ 0 := by
      rcases hprev with ⟨k, hk⟩; omega
    have hident : (r + 1) * Nat.choose (2 ^ m - 1) (r + 1) =
        (2 ^ m - (r + 1)) * Nat.choose (2 ^ m - 1) r := by
      have h1 := Nat.choose_succ_right_eq (2 ^ m - 1) r
      rw [show 2 ^ m - 1 - r = 2 ^ m - (r + 1) by omega] at h1
      linarith
    have hne_lhs : (r + 1) * Nat.choose (2 ^ m - 1) (r + 1) ≠ 0 := by
      rw [hident]
      exact Nat.mul_ne_zero (by omega) hne_prev
    have hne_curr : Nat.choose (2 ^ m - 1) (r + 1) ≠ 0 := right_ne_zero_of_mul hne_lhs
    have hm_eq := congrArg (multiplicity 2) hident
    rw [multiplicity_two_mul (by omega) hne_curr,
      multiplicity_two_mul (by omega) hne_prev,
      multiplicity_two_pow_sub (by omega) hr,
      multiplicity_two_of_odd hprev, add_zero] at hm_eq
    have hm0 : multiplicity 2 (Nat.choose (2 ^ m - 1) (r + 1)) = 0 := by omega
    have hnd2 : ¬ 2 ∣ Nat.choose (2 ^ m - 1) (r + 1) := by
      intro hd
      have hle : 1 ≤ multiplicity 2 (Nat.choose (2 ^ m - 1) (r + 1)) :=
        (multiplicity_dvd_iff_le hne_curr).mp (by simpa using hd)
      omega
    exact Nat.odd_iff.mpr (by omega)

/-- **Exact Legendre Binomial Valuation Identity (`v_2(C(2^m, j)) = m - v_2(j)`)**:
for ALL `m ≥ 1` and ALL `1 ≤ j < 2^m`, `multiplicity 2 (Nat.choose (2^m) j) = m - multiplicity 2 j`! -/
theorem multiplicity_two_choose_two_pow {m j : ℕ} (_hm : 1 ≤ m) (hj1 : 1 ≤ j) (hjm : j < 2 ^ m) :
    multiplicity 2 (Nat.choose (2 ^ m) j) = m - multiplicity 2 j := by
  have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
  have hchoose : j * Nat.choose (2 ^ m) j = 2 ^ m * Nat.choose (2 ^ m - 1) (j - 1) := by
    have h := Nat.add_one_mul_choose_eq (2 ^ m - 1) (j - 1)
    rw [Nat.sub_add_cancel h1, Nat.sub_add_cancel hj1] at h
    linarith
  have hodd : Odd (Nat.choose (2 ^ m - 1) (j - 1)) :=
    odd_choose_two_pow_sub_one m (j - 1) (by omega)
  have hne_c1 : Nat.choose (2 ^ m - 1) (j - 1) ≠ 0 := by rcases hodd with ⟨k, hk⟩; omega
  have hne_c : Nat.choose (2 ^ m) j ≠ 0 := by
    have hne : j * Nat.choose (2 ^ m) j ≠ 0 := by
      rw [hchoose]; exact Nat.mul_ne_zero (by omega) hne_c1
    exact right_ne_zero_of_mul hne
  have hm_eq := congrArg (multiplicity 2) hchoose
  rw [multiplicity_two_mul (by omega) hne_c,
    multiplicity_two_mul (by omega) hne_c1,
    multiplicity_two_pow m,
    multiplicity_two_of_odd hodd, add_zero] at hm_eq
  omega

/-- **Sharp Legendre Binomial Inequality (`[BT3]` Step 1)**:
for ALL `m ≥ 1` and ALL `1 ≤ j ≤ 2^m - 1`:
1. Pure-`ℕ` form: `2^m - j ≤ 2^(m - 1) * multiplicity 2 (Nat.choose (2^m) j)`,
2. Real form: `((2^m - j : ℕ) : ℝ) / (2 : ℝ)^(m - 1) ≤ (multiplicity 2 (Nat.choose (2^m) j) : ℝ)`,
3. Exact sharpness: equality holds iff `j = 2^(m - 1)`! -/
theorem legendre_choose_two_pow_ineq {m j : ℕ} (hm : 1 ≤ m) (hj1 : 1 ≤ j) (hjm : j < 2 ^ m) :
    2 ^ m - j ≤ 2 ^ (m - 1) * multiplicity 2 (Nat.choose (2 ^ m) j) ∧
    ((2 ^ m - j : ℕ) : ℝ) / (2 : ℝ) ^ (m - 1) ≤ (multiplicity 2 (Nat.choose (2 ^ m) j) : ℝ) ∧
    (2 ^ m - j = 2 ^ (m - 1) * multiplicity 2 (Nat.choose (2 ^ m) j) ↔ j = 2 ^ (m - 1)) := by
  rw [multiplicity_two_choose_two_pow hm hj1 hjm]
  set v : ℕ := multiplicity 2 j
  have hv_dvd : 2 ^ v ∣ j := (multiplicity_dvd_iff_le (by omega : j ≠ 0)).mpr le_rfl
  have hv_le_j : 2 ^ v ≤ j := Nat.le_of_dvd (by omega) hv_dvd
  have hv_lt_m : v < m := by
    by_contra hge
    have hd : 2 ^ m ∣ j := (multiplicity_dvd_iff_le (by omega : j ≠ 0)).mpr (by omega)
    have hle := Nat.le_of_dvd (by omega) hd
    omega
  have h2m : 2 ^ m = 2 * 2 ^ (m - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hm]
  have hineq : 2 ^ m - j ≤ 2 ^ (m - 1) * (m - v) := by
    by_cases hv : v = m - 1
    · rw [hv, show m - (m - 1) = 1 by omega, mul_one]
      rw [hv] at hv_le_j
      omega
    · have hge2 : 2 ≤ m - v := by omega
      have hmul : 2 ^ (m - 1) * 2 ≤ 2 ^ (m - 1) * (m - v) := Nat.mul_le_mul_left _ hge2
      omega
  have hreal : ((2 ^ m - j : ℕ) : ℝ) / (2 : ℝ) ^ (m - 1) ≤ ((m - v : ℕ) : ℝ) := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (m - 1))]
    have hcast : ((2 ^ m - j : ℕ) : ℝ) ≤ ((2 ^ (m - 1) * (m - v) : ℕ) : ℝ) := by
      exact_mod_cast hineq
    push_cast at hcast
    linarith
  refine ⟨hineq, hreal, ?_⟩
  constructor
  · intro heq
    by_cases hv : v = m - 1
    · rw [hv, show m - (m - 1) = 1 by omega, mul_one] at heq
      omega
    · have hge2 : 2 ≤ m - v := by omega
      have hmul : 2 ^ (m - 1) * 2 ≤ 2 ^ (m - 1) * (m - v) := Nat.mul_le_mul_left _ hge2
      omega
  · intro hjeq
    have hv_eq : v = m - 1 := by dsimp only [v]; rw [hjeq, multiplicity_two_pow]
    rw [hjeq, hv_eq, show m - (m - 1) = 1 by omega, mul_one]
    omega

/-- **Exact `2^m`-Periodic Mahler Recurrence (`[BT3]` Step 2)**:
every `2^m`-periodic function `g : ℤ_[2] → ℤ_[2]` satisfies
`a_{n + 2^m}(g) = -∑_{j=1}^{2^m - 1} C(2^m, j) * a_{n + j}(g)` for ALL `n : ℕ`! -/
theorem mahlerCoeff_periodic_recurrence {m : ℕ} (g : ℤ_[2] → ℤ_[2])
    (hper : ∀ k : ℕ, g ((k + 2 ^ m : ℕ) : ℤ_[2]) = g (k : ℤ_[2])) (n : ℕ) :
    mahlerCoeff g (n + 2 ^ m) =
      -(∑ j ∈ Finset.Ico 1 (2 ^ m), (Nat.choose (2 ^ m) j : ℤ_[2]) * mahlerCoeff g (n + j)) := by
  have hshift := mahlerCoeff_shift_nat g (2 ^ m) n
  have hsame : mahlerCoeff (fun x => g (x + ((2 ^ m : ℕ) : ℤ_[2]))) n = mahlerCoeff g n :=
    mahlerCoeff_congr_nat (fun k => by rw [← Nat.cast_add]; exact hper k) n
  rw [hsame] at hshift
  have hpos : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
  rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul] at hshift
  have hsplit : (∑ j ∈ Finset.range (2 ^ m), (Nat.choose (2 ^ m) j : ℤ_[2]) * mahlerCoeff g (n + j)) =
      mahlerCoeff g n +
        ∑ j ∈ Finset.Ico 1 (2 ^ m), (Nat.choose (2 ^ m) j : ℤ_[2]) * mahlerCoeff g (n + j) := by
    have h0 : Finset.range (2 ^ m) = insert 0 (Finset.Ico 1 (2 ^ m)) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [h0, Finset.sum_insert (by simp)]
    simp
  rw [hsplit] at hshift
  linear_combination -hshift

/-- Sharp pure-`ℕ` `2`-adic valuation exponent `⌈(n - (2^m - 1)) / 2^(m - 1)⌉₊` for `2^m`-periodic functions. -/
def periodicDecayExp (m n : ℕ) : ℕ :=
  if n < 2 ^ m then 0 else (n - 2 ^ m) / 2 ^ (m - 1) + 1

private theorem periodicDecayExp_spec {m : ℕ} (_hm : 1 ≤ m) (n : ℕ) :
    (n : ℤ) - ((2 ^ m - 1 : ℕ) : ℤ) ≤ ((2 ^ (m - 1) * periodicDecayExp m n : ℕ) : ℤ) ∧
    ∀ v : ℕ, (n : ℤ) - ((2 ^ m - 1 : ℕ) : ℤ) ≤ ((2 ^ (m - 1) * v : ℕ) : ℤ) →
      periodicDecayExp m n ≤ v := by
  have hpos : 0 < 2 ^ (m - 1) := Nat.pow_pos (by decide)
  have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
  unfold periodicDecayExp
  split_ifs with hlt
  · refine ⟨by omega, fun _ _ => Nat.zero_le _⟩
  · have hge : 2 ^ m ≤ n := by omega
    refine ⟨?_, ?_⟩
    · have hdiv : n - 2 ^ m < 2 ^ (m - 1) * ((n - 2 ^ m) / 2 ^ (m - 1) + 1) := by
        have h := Nat.lt_div_mul_add (a := n - 2 ^ m) hpos
        linarith [Nat.mul_comm ((n - 2 ^ m) / 2 ^ (m - 1)) (2 ^ (m - 1)),
          Nat.mul_add (2 ^ (m - 1)) ((n - 2 ^ m) / 2 ^ (m - 1)) 1]
      omega
    · intro v hv
      have hnat : n - 2 ^ m + 1 ≤ 2 ^ (m - 1) * v := by omega
      have hlt_v : (n - 2 ^ m) / 2 ^ (m - 1) < v := by
        rw [Nat.div_lt_iff_lt_mul hpos]
        rw [mul_comm]
        omega
      omega

/-- **Universal Sharp `2^m`-Periodic `C^ω(ℤ_2)` Mahler Decay Theorem (`[BT3]` Step 2)**:
for EVERY `m ≥ 1`, EVERY `2^m`-periodic `g : ℤ_[2] → ℤ_[2]`, and EVERY `n : ℕ`:
1. `(2 : ℤ_[2]) ^ (periodicDecayExp m n) ∣ mahlerCoeff g n`,
2. `‖mahlerCoeff g n‖ ≤ (1 / 2 : ℝ) ^ (periodicDecayExp m n)`,
3. `‖mahlerCoeff g n‖ ≤ (2 : ℝ) ^ ((2 : ℝ) - 1 / (2 : ℝ) ^ (m - 1) - (n : ℝ) / (2 : ℝ) ^ (m - 1))`! -/
theorem mahlerCoeff_periodic_decay {m : ℕ} (hm : 1 ≤ m) (g : ℤ_[2] → ℤ_[2])
    (hper : ∀ k : ℕ, g ((k + 2 ^ m : ℕ) : ℤ_[2]) = g (k : ℤ_[2])) (n : ℕ) :
    (2 : ℤ_[2]) ^ (periodicDecayExp m n) ∣ mahlerCoeff g n ∧
    ‖mahlerCoeff g n‖ ≤ (1 / 2 : ℝ) ^ (periodicDecayExp m n) ∧
    ‖mahlerCoeff g n‖ ≤ (2 : ℝ) ^ ((2 : ℝ) - 1 / (2 : ℝ) ^ (m - 1) - (n : ℝ) / (2 : ℝ) ^ (m - 1)) := by
  have hdvd : ∀ N : ℕ, (2 : ℤ_[2]) ^ (periodicDecayExp m N) ∣ mahlerCoeff g N := by
    intro N
    induction N using Nat.strong_induction_on with
    | ind N ih =>
      by_cases hlt : N < 2 ^ m
      · simp [periodicDecayExp, hlt]
      · obtain ⟨k, rfl⟩ : ∃ k, N = k + 2 ^ m := ⟨N - 2 ^ m, by omega⟩
        rw [mahlerCoeff_periodic_recurrence g hper k, dvd_neg]
        refine Finset.dvd_sum fun j hj => ?_
        have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
        have hjm : j < 2 ^ m := (Finset.mem_Ico.mp hj).2
        have hih := ih (k + j) (by omega)
        have hcj_dvd : (2 : ℤ_[2]) ^ multiplicity 2 (Nat.choose (2 ^ m) j) ∣
            (Nat.choose (2 ^ m) j : ℤ_[2]) :=
          (p_pow_dvd_natCast_iff (p := 2) _ _).mpr
            ((multiplicity_dvd_iff_le (Nat.choose_pos (by omega)).ne').mpr le_rfl)
        have hprod_dvd :
            (2 : ℤ_[2]) ^ (multiplicity 2 (Nat.choose (2 ^ m) j) + periodicDecayExp m (k + j)) ∣
              (Nat.choose (2 ^ m) j : ℤ_[2]) * mahlerCoeff g (k + j) := by
          rw [pow_add]; exact mul_dvd_mul hcj_dvd hih
        have hexp_le : periodicDecayExp m (k + 2 ^ m) ≤
            multiplicity 2 (Nat.choose (2 ^ m) j) + periodicDecayExp m (k + j) := by
          apply (periodicDecayExp_spec hm (k + 2 ^ m)).2
          have h1 := (legendre_choose_two_pow_ineq hm hj1 hjm).1
          have h2 := (periodicDecayExp_spec hm (k + j)).1
          have h1Z : ((2 ^ m - j : ℕ) : ℤ) ≤
              ((2 ^ (m - 1) * multiplicity 2 (Nat.choose (2 ^ m) j) : ℕ) : ℤ) := by
            exact_mod_cast h1
          have hsubZ : ((2 ^ m - j : ℕ) : ℤ) = ((2 ^ m : ℕ) : ℤ) - (j : ℤ) :=
            Nat.cast_sub (by omega : j ≤ 2 ^ m)
          rw [hsubZ] at h1Z
          push_cast at h1Z h2 ⊢
          linarith
        exact dvd_trans (pow_dvd_pow (2 : ℤ_[2]) hexp_le) hprod_dvd
  have hd := hdvd n
  have hnorm1 : ‖mahlerCoeff g n‖ ≤ (1 / 2 : ℝ) ^ (periodicDecayExp m n) :=
    norm_le_p_inv_pow_of_dvd (p := 2) hd
  refine ⟨hd, hnorm1, ?_⟩
  have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
  have h2m : (2 : ℝ) ^ m = 2 * (2 : ℝ) ^ (m - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hm]
  have hexp_ge :
      (n : ℝ) / (2 : ℝ) ^ (m - 1) - ((2 : ℝ) - 1 / (2 : ℝ) ^ (m - 1)) ≤ (periodicDecayExp m n : ℝ) := by
    have hZ := (periodicDecayExp_spec hm n).1
    have hR : (n : ℝ) - ((2 ^ m - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (m - 1) * (periodicDecayExp m n : ℝ) := by
      exact_mod_cast hZ
    have hsubR : ((2 ^ m - 1 : ℕ) : ℝ) = (2 : ℝ) ^ m - 1 := by
      rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    rw [hsubR] at hR
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (m - 1) := by positivity
    rw [show (n : ℝ) / (2 : ℝ) ^ (m - 1) - (2 - 1 / (2 : ℝ) ^ (m - 1)) =
        ((n : ℝ) - ((2 : ℝ) ^ m - 1)) / (2 : ℝ) ^ (m - 1) by
      rw [h2m]; field_simp [hpos.ne']]
    exact (div_le_iff₀ hpos).mpr (by linarith)
  calc ‖mahlerCoeff g n‖
      ≤ (1 / 2 : ℝ) ^ (periodicDecayExp m n) := hnorm1
    _ = (2 : ℝ) ^ (-(periodicDecayExp m n : ℝ)) := by
        rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div, inv_pow]
    _ ≤ (2 : ℝ) ^ ((2 : ℝ) - 1 / (2 : ℝ) ^ (m - 1) - (n : ℝ) / (2 : ℝ) ^ (m - 1)) := by
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

/-- **Exact Sharpness of `2^m`-Periodic Decay for ALL `m ≥ 1`**:
the indicator `1_{x ≡ 2^m - 1 (mod 2^m)}` attains exact equality at `n = 2^m - 1`! -/
theorem mahlerCoeff_periodic_decay_sharp {m : ℕ} (hm : 1 ≤ m) :
    ∃ g : ℤ_[2] → ℤ_[2],
      (∀ k : ℕ, g ((k + 2 ^ m : ℕ) : ℤ_[2]) = g (k : ℤ_[2])) ∧
      ‖mahlerCoeff g (2 ^ m - 1)‖ = 1 ∧
      ‖mahlerCoeff g (2 ^ m - 1)‖ =
        (2 : ℝ) ^ ((2 : ℝ) - 1 / (2 : ℝ) ^ (m - 1) - ((2 ^ m - 1 : ℕ) : ℝ) / (2 : ℝ) ^ (m - 1)) := by
  let g : ℤ_[2] → ℤ_[2] := fun x => if x.appr m = 2 ^ m - 1 then 1 else 0
  have happr_nat : ∀ k : ℕ, ((k : ℤ_[2])).appr m = k % 2 ^ m := fun k => by
    have h1 := toZModPow_appr_p (p := 2) (k : ℤ_[2]) m
    have h2 : PadicInt.toZModPow m (k : ℤ_[2]) = (k : ZMod (2 ^ m)) := map_natCast _ k
    rw [h2] at h1
    have hmod := (ZMod.natCast_eq_natCast_iff' k (((k : ℤ_[2])).appr m) (2 ^ m)).mp h1
    rw [Nat.mod_eq_of_lt (PadicInt.appr_lt _ m)] at hmod
    exact hmod.symm
  have hper : ∀ k : ℕ, g ((k + 2 ^ m : ℕ) : ℤ_[2]) = g (k : ℤ_[2]) := fun k => by
    dsimp only [g]
    rw [happr_nat (k + 2 ^ m), happr_nat k, Nat.add_mod_right]
  have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
  have hval : mahlerCoeff g (2 ^ m - 1) = 1 := by
    unfold mahlerCoeff
    rw [Finset.sum_range_succ]
    have hzero : ∑ j ∈ Finset.range (2 ^ m - 1),
        (-1 : ℤ_[2]) ^ (2 ^ m - 1 - j) * (Nat.choose (2 ^ m - 1) j : ℤ_[2]) * g (j : ℤ_[2]) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hjlt : j < 2 ^ m - 1 := Finset.mem_range.mp hj
      have hg0 : g (j : ℤ_[2]) = 0 := by
        dsimp only [g]; rw [happr_nat j, Nat.mod_eq_of_lt (by omega)]; simp [show j ≠ 2 ^ m - 1 by omega]
      rw [hg0, mul_zero]
    rw [hzero, zero_add]
    have hlast : g ((2 ^ m - 1 : ℕ) : ℤ_[2]) = 1 := by
      dsimp only [g]; rw [happr_nat, Nat.mod_eq_of_lt (by omega)]; simp
    rw [hlast, Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, one_mul, one_mul]
  have hexp0 : (2 : ℝ) - 1 / (2 : ℝ) ^ (m - 1) - ((2 ^ m - 1 : ℕ) : ℝ) / (2 : ℝ) ^ (m - 1) = 0 := by
    have h2m : (2 : ℝ) ^ m = 2 * (2 : ℝ) ^ (m - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hm]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (m - 1) := by positivity
    rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, h2m]
    field_simp [hpos.ne']
    ring
  refine ⟨g, hper, by rw [hval, norm_one], by rw [hval, norm_one, hexp0, Real.rpow_zero]⟩

/-- Pure-`ℕ` `2`-adic valuation exponent `⌈(n - (2^(m+1) - 1)) / 2^(m - 1)⌉₊` for general `2^m`-locally-affine maps. -/
def affineDecayExp (m n : ℕ) : ℕ :=
  if n < 2 ^ (m + 1) then 0 else (n - 2 ^ (m + 1)) / 2 ^ (m - 1) + 1

private theorem affineDecayExp_spec {m : ℕ} (_hm : 1 ≤ m) (n : ℕ) :
    (n : ℤ) - ((2 ^ (m + 1) - 1 : ℕ) : ℤ) ≤ ((2 ^ (m - 1) * affineDecayExp m n : ℕ) : ℤ) ∧
    ∀ v : ℕ, (n : ℤ) - ((2 ^ (m + 1) - 1 : ℕ) : ℤ) ≤ ((2 ^ (m - 1) * v : ℕ) : ℤ) →
      affineDecayExp m n ≤ v := by
  have hpos : 0 < 2 ^ (m - 1) := Nat.pow_pos (by decide)
  have h1 : 1 ≤ 2 ^ (m + 1) := Nat.one_le_pow (m + 1) 2 (by decide)
  unfold affineDecayExp
  split_ifs with hlt
  · refine ⟨by omega, fun _ _ => Nat.zero_le _⟩
  · have hge : 2 ^ (m + 1) ≤ n := by omega
    refine ⟨?_, ?_⟩
    · have hdiv : n - 2 ^ (m + 1) < 2 ^ (m - 1) * ((n - 2 ^ (m + 1)) / 2 ^ (m - 1) + 1) := by
        have h := Nat.lt_div_mul_add (a := n - 2 ^ (m + 1)) hpos
        linarith [Nat.mul_comm ((n - 2 ^ (m + 1)) / 2 ^ (m - 1)) (2 ^ (m - 1)),
          Nat.mul_add (2 ^ (m - 1)) ((n - 2 ^ (m + 1)) / 2 ^ (m - 1)) 1]
      omega
    · intro v hv
      have hnat : n - 2 ^ (m + 1) + 1 ≤ 2 ^ (m - 1) * v := by omega
      have hlt_v : (n - 2 ^ (m + 1)) / 2 ^ (m - 1) < v := by
        rw [Nat.div_lt_iff_lt_mul hpos, mul_comm]; omega
      omega

/-- Exact `2^m`-shift Mahler recurrence for any function `f` with difference `h(x) = f(x + 2^m) - f(x)`. -/
theorem mahlerCoeff_shift_diff_recurrence {m : ℕ} (f : ℤ_[2] → ℤ_[2]) (n : ℕ) :
    mahlerCoeff f (n + 2 ^ m) =
      mahlerCoeff (fun x => f (x + ((2 ^ m : ℕ) : ℤ_[2])) - f x) n -
        ∑ j ∈ Finset.Ico 1 (2 ^ m), (Nat.choose (2 ^ m) j : ℤ_[2]) * mahlerCoeff f (n + j) := by
  rw [mahlerCoeff_sub, mahlerCoeff_shift_nat f (2 ^ m) n]
  have hpos : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
  rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul]
  have hsplit : (∑ j ∈ Finset.range (2 ^ m), (Nat.choose (2 ^ m) j : ℤ_[2]) * mahlerCoeff f (n + j)) =
      mahlerCoeff f n +
        ∑ j ∈ Finset.Ico 1 (2 ^ m), (Nat.choose (2 ^ m) j : ℤ_[2]) * mahlerCoeff f (n + j) := by
    have h0 : Finset.range (2 ^ m) = insert 0 (Finset.Ico 1 (2 ^ m)) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [h0, Finset.sum_insert (by simp)]
    simp
  rw [hsplit]
  ring

/-- **Universal `2^m`-Locally-Affine `C^ω(ℤ_2)` Decay Theorem (`[BT3]` Step 3a)**:
for EVERY `m ≥ 1` and EVERY `f : ℤ_[2] → ℤ_[2]` whose shift difference `h(x) := f(x + 2^m) - f(x)`
is `2^m`-periodic on `ℕ`, and EVERY `n : ℕ`:
1. `(2 : ℤ_[2]) ^ (affineDecayExp m n) ∣ mahlerCoeff f n`,
2. `‖mahlerCoeff f n‖ ≤ (2 : ℝ) ^ ((4 : ℝ) - (n : ℝ) / (2 : ℝ) ^ (m - 1))`! -/
theorem mahlerCoeff_locally_affine_decay {m : ℕ} (hm : 1 ≤ m) (f : ℤ_[2] → ℤ_[2])
    (haff : ∀ k : ℕ,
      (f ((k + 2 ^ m + 2 ^ m : ℕ) : ℤ_[2]) - f ((k + 2 ^ m : ℕ) : ℤ_[2])) =
        (f ((k + 2 ^ m : ℕ) : ℤ_[2]) - f (k : ℤ_[2]))) (n : ℕ) :
    (2 : ℤ_[2]) ^ (affineDecayExp m n) ∣ mahlerCoeff f n ∧
    ‖mahlerCoeff f n‖ ≤ (2 : ℝ) ^ ((4 : ℝ) - (n : ℝ) / (2 : ℝ) ^ (m - 1)) := by
  let h : ℤ_[2] → ℤ_[2] := fun x => f (x + ((2 ^ m : ℕ) : ℤ_[2])) - f x
  have hh_per : ∀ k : ℕ, h ((k + 2 ^ m : ℕ) : ℤ_[2]) = h (k : ℤ_[2]) := fun k => by
    dsimp only [h]
    rw [← Nat.cast_add, ← Nat.cast_add]
    exact haff k
  have hdvd : ∀ N : ℕ, (2 : ℤ_[2]) ^ (affineDecayExp m N) ∣ mahlerCoeff f N := by
    intro N
    induction N using Nat.strong_induction_on with
    | ind N ih =>
      by_cases hlt : N < 2 ^ (m + 1)
      · simp [affineDecayExp, hlt]
      · have hge2m : 2 ^ m ≤ N := by
          have : 2 ^ m ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        obtain ⟨k, rfl⟩ : ∃ k, N = k + 2 ^ m := ⟨N - 2 ^ m, by omega⟩
        rw [mahlerCoeff_shift_diff_recurrence f k]
        refine dvd_sub ?_ (Finset.dvd_sum fun j hj => ?_)
        · have hh_dvd := (mahlerCoeff_periodic_decay hm h hh_per k).1
          have hexp : affineDecayExp m (k + 2 ^ m) ≤ periodicDecayExp m k := by
            apply (affineDecayExp_spec hm (k + 2 ^ m)).2
            have hp := (periodicDecayExp_spec hm k).1
            have h2m1 : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [pow_succ]; ring
            have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
            have h1' : 1 ≤ 2 ^ (m + 1) := Nat.one_le_pow (m + 1) 2 (by decide)
            omega
          exact dvd_trans (pow_dvd_pow (2 : ℤ_[2]) hexp) hh_dvd
        · have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
          have hjm : j < 2 ^ m := (Finset.mem_Ico.mp hj).2
          have hih := ih (k + j) (by omega)
          have hcj_dvd : (2 : ℤ_[2]) ^ multiplicity 2 (Nat.choose (2 ^ m) j) ∣
              (Nat.choose (2 ^ m) j : ℤ_[2]) :=
            (p_pow_dvd_natCast_iff (p := 2) _ _).mpr
              ((multiplicity_dvd_iff_le (Nat.choose_pos (by omega)).ne').mpr le_rfl)
          have hprod_dvd :
              (2 : ℤ_[2]) ^ (multiplicity 2 (Nat.choose (2 ^ m) j) + affineDecayExp m (k + j)) ∣
                (Nat.choose (2 ^ m) j : ℤ_[2]) * mahlerCoeff f (k + j) := by
            rw [pow_add]; exact mul_dvd_mul hcj_dvd hih
          have hexp : affineDecayExp m (k + 2 ^ m) ≤
              multiplicity 2 (Nat.choose (2 ^ m) j) + affineDecayExp m (k + j) := by
            apply (affineDecayExp_spec hm (k + 2 ^ m)).2
            have h1 := (legendre_choose_two_pow_ineq hm hj1 hjm).1
            have h2 := (affineDecayExp_spec hm (k + j)).1
            have h1Z : ((2 ^ m - j : ℕ) : ℤ) ≤
                ((2 ^ (m - 1) * multiplicity 2 (Nat.choose (2 ^ m) j) : ℕ) : ℤ) := by
              exact_mod_cast h1
            have hsubZ : ((2 ^ m - j : ℕ) : ℤ) = ((2 ^ m : ℕ) : ℤ) - (j : ℤ) :=
              Nat.cast_sub (by omega : j ≤ 2 ^ m)
            rw [hsubZ] at h1Z
            push_cast at h1Z h2 ⊢
            linarith
          exact dvd_trans (pow_dvd_pow (2 : ℤ_[2]) hexp) hprod_dvd
  have hd := hdvd n
  refine ⟨hd, ?_⟩
  have hnorm1 : ‖mahlerCoeff f n‖ ≤ (1 / 2 : ℝ) ^ (affineDecayExp m n) :=
    norm_le_p_inv_pow_of_dvd (p := 2) hd
  have h1 : 1 ≤ 2 ^ (m + 1) := Nat.one_le_pow (m + 1) 2 (by decide)
  have h2m1 : (2 : ℝ) ^ (m + 1) = 4 * (2 : ℝ) ^ (m - 1) := by
    have : m + 1 = (m - 1) + 2 := by omega
    rw [this, pow_add]; ring
  have hexp_ge : (n : ℝ) / (2 : ℝ) ^ (m - 1) - 4 ≤ (affineDecayExp m n : ℝ) := by
    have hZ := (affineDecayExp_spec hm n).1
    have hR : (n : ℝ) - ((2 ^ (m + 1) - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (m - 1) * (affineDecayExp m n : ℝ) := by
      exact_mod_cast hZ
    have hsubR : ((2 ^ (m + 1) - 1 : ℕ) : ℝ) = (2 : ℝ) ^ (m + 1) - 1 := by
      rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    rw [hsubR] at hR
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (m - 1) := by positivity
    rw [sub_le_iff_le_add, div_le_iff₀ hpos]
    linarith [h2m1]
  calc ‖mahlerCoeff f n‖
      ≤ (1 / 2 : ℝ) ^ (affineDecayExp m n) := hnorm1
    _ = (2 : ℝ) ^ (-(affineDecayExp m n : ℝ)) := by
        rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div, inv_pow]
    _ ≤ (2 : ℝ) ^ ((4 : ℝ) - (n : ℝ) / (2 : ℝ) ^ (m - 1)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

/-! ### Sharp `C^ω(ℤ_2)` Decay for ALL Iterates `T_{a,b}^m` (`v_2(a_n(T_{a,b}^m)) ≥ n/2^{m-1} - 2`) -/

/-- Exact `2^m`-shift difference of `T_{a,b}^m`:
`T_{a,b}^m(x + 2^m) - T_{a,b}^m(x) = a^{o_m(x)}`. -/
theorem affStep2_iter_shift_diff {a b : ℤ} (ha : Odd a) (hb : Odd b) (m : ℕ) (x : ℤ_[2]) :
    ((affStep2 a b ha hb)^[m]) (x + (2 : ℤ_[2]) ^ m) - ((affStep2 a b ha hb)^[m]) x =
      (a : ℤ_[2]) ^ (affOddCount2 a b ha hb x m) := by
  have h := mwPadic_iter_add_p_pow_mul (affTwoMW a b ha hb) (p := 2) rfl m x 1
  rw [mul_one, mul_one, mwOrbitProd_affTwoMW ha hb x m] at h
  change ((affStep2 a b ha hb)^[m]) (x + (2 : ℤ_[2]) ^ m) =
    ((affStep2 a b ha hb)^[m]) x + (a : ℤ_[2]) ^ (affOddCount2 a b ha hb x m) at h
  linear_combination h

/-- `affOddCount2 a b x m` is invariant under shifting `x` by any multiple of `2^m`. -/
theorem affOddCount2_add_two_pow_mul {a b : ℤ} (ha : Odd a) (hb : Odd b)
    (m : ℕ) (x v : ℤ_[2]) :
    affOddCount2 a b ha hb (x + (2 : ℤ_[2]) ^ m * v) m = affOddCount2 a b ha hb x m := by
  unfold affOddCount2
  congr 1
  refine Finset.filter_congr fun j hj => ?_
  have hjm : j < m := Finset.mem_range.mp hj
  have hsplit : x + (2 : ℤ_[2]) ^ m * v = x + (2 : ℤ_[2]) ^ j * ((2 : ℤ_[2]) ^ (m - j) * v) := by
    rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' (by omega)]
  rw [hsplit]
  have hiter := mwPadic_iter_add_p_pow_mul (affTwoMW a b ha hb) (p := 2) rfl j x
    ((2 : ℤ_[2]) ^ (m - j) * v)
  change ((affStep2 a b ha hb)^[j]) (x + (2 : ℤ_[2]) ^ j * ((2 : ℤ_[2]) ^ (m - j) * v)) =
    ((affStep2 a b ha hb)^[j]) x +
      mwOrbitProd (affTwoMW a b ha hb) (p := 2) rfl x j * ((2 : ℤ_[2]) ^ (m - j) * v) at hiter
  rw [hiter]
  have h2dvd : (2 : ℤ_[2]) ∣
      mwOrbitProd (affTwoMW a b ha hb) (p := 2) rfl x j * ((2 : ℤ_[2]) ^ (m - j) * v) := by
    have hpow : (2 : ℤ_[2]) ∣ (2 : ℤ_[2]) ^ (m - j) := by
      rw [show (2 : ℤ_[2]) = (2 : ℤ_[2]) ^ 1 by simp]
      exact pow_dvd_pow 2 (by omega)
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hpow v) _
  exact not_congr ⟨fun h => by
      have := dvd_sub h h2dvd; simpa only [add_sub_cancel_right] using this,
    fun h => dvd_add h h2dvd⟩

/-- **Exact Half-Period Parity Flip Law**:
shifting `x` by `2^m` leaves the first `m` parity bits unchanged and FLIPS the `m`-th parity bit,
hence `a^{o_{m+1}(x + 2^m)} + a^{o_{m+1}(x)} = (a + 1) * a^{o_m(x)}` identically! -/
theorem affSlope_half_period_sum {a b : ℤ} (ha : Odd a) (hb : Odd b) (m : ℕ) (x : ℤ_[2]) :
    (a : ℤ_[2]) ^ (affOddCount2 a b ha hb (x + (2 : ℤ_[2]) ^ m) (m + 1)) +
      (a : ℤ_[2]) ^ (affOddCount2 a b ha hb x (m + 1)) =
    ((a + 1 : ℤ) : ℤ_[2]) * (a : ℤ_[2]) ^ (affOddCount2 a b ha hb x m) := by
  have hsame : affOddCount2 a b ha hb (x + (2 : ℤ_[2]) ^ m) m = affOddCount2 a b ha hb x m := by
    simpa only [mul_one] using affOddCount2_add_two_pow_mul ha hb m x 1
  have hshift := affStep2_iter_shift_diff ha hb m x
  have hA_odd : ¬ (2 : ℤ_[2]) ∣ (a : ℤ_[2]) ^ (affOddCount2 a b ha hb x m) := by
    have hu : IsUnit ((a : ℤ_[2]) ^ (affOddCount2 a b ha hb x m)) :=
      (isUnit_intCast_of_coprime_p (p := 2) (odd_int_coprime_two ha)).pow _
    exact mt (PadicInt.norm_lt_one_iff_dvd _).mpr (by rw [(PadicInt.isUnit_iff).mp hu]; norm_num)
  have hiter_eq : ((affStep2 a b ha hb)^[m]) (x + (2 : ℤ_[2]) ^ m) =
      ((affStep2 a b ha hb)^[m]) x + (a : ℤ_[2]) ^ (affOddCount2 a b ha hb x m) := by
    linear_combination hshift
  rw [affOddCount2_succ, affOddCount2_succ, hsame, hiter_eq]
  by_cases h2 : (2 : ℤ_[2]) ∣ ((affStep2 a b ha hb)^[m]) x
  · have h2' : ¬ (2 : ℤ_[2]) ∣
        (((affStep2 a b ha hb)^[m]) x + (a : ℤ_[2]) ^ (affOddCount2 a b ha hb x m)) := by
      intro hd
      exact hA_odd (by simpa only [add_sub_cancel_left] using dvd_sub hd h2)
    simp only [h2, h2', ↓reduceIte, add_zero, pow_succ]
    push_cast; ring
  · have h2' : (2 : ℤ_[2]) ∣
        (((affStep2 a b ha hb)^[m]) x + (a : ℤ_[2]) ^ (affOddCount2 a b ha hb x m)) := by
      have hd1 : (2 : ℤ_[2]) ∣ (((affStep2 a b ha hb)^[m]) x - 1) := by
        have hp := p_dvd_sub_padicDigit (p := 2) (((affStep2 a b ha hb)^[m]) x)
        have hlt := (padicDigit 2 (((affStep2 a b ha hb)^[m]) x)).isLt
        have hne0 : (padicDigit 2 (((affStep2 a b ha hb)^[m]) x)).val ≠ 0 := by
          intro h0
          rw [h0, Nat.cast_zero, sub_zero] at hp
          exact h2 hp
        have h1 : (padicDigit 2 (((affStep2 a b ha hb)^[m]) x)).val = 1 := by omega
        simpa [h1] using hp
      have hd2 : (2 : ℤ_[2]) ∣ ((a : ℤ_[2]) ^ (affOddCount2 a b ha hb x m) - 1) := by
        have hp := p_dvd_sub_padicDigit (p := 2) ((a : ℤ_[2]) ^ (affOddCount2 a b ha hb x m))
        have hlt := (padicDigit 2 ((a : ℤ_[2]) ^ (affOddCount2 a b ha hb x m))).isLt
        have hne0 : (padicDigit 2 ((a : ℤ_[2]) ^ (affOddCount2 a b ha hb x m))).val ≠ 0 := by
          intro h0
          rw [h0, Nat.cast_zero, sub_zero] at hp
          exact hA_odd hp
        have h1 : (padicDigit 2 ((a : ℤ_[2]) ^ (affOddCount2 a b ha hb x m))).val = 1 := by omega
        simpa [h1] using hp
      have hrew : ((affStep2 a b ha hb)^[m]) x + (a : ℤ_[2]) ^ (affOddCount2 a b ha hb x m) =
          (((affStep2 a b ha hb)^[m]) x - 1) + ((a : ℤ_[2]) ^ (affOddCount2 a b ha hb x m) - 1) + 2 := by
        ring
      rw [hrew]
      exact dvd_add (dvd_add hd1 hd2) (dvd_refl 2)
    simp only [h2, h2', ↓reduceIte, add_zero, pow_succ]
    push_cast; ring

/-- Pure-`ℕ` ceiling exponent `⌈n / 2^(m - 1)⌉` for the slope function `h_m(x) = a^{o_m(x)}`. -/
def slopeDecayExp (m n : ℕ) : ℕ :=
  if n = 0 then 0 else (n - 1) / 2 ^ (m - 1) + 1

private theorem slopeDecayExp_spec {m : ℕ} (_hm : 1 ≤ m) (n : ℕ) :
    n ≤ 2 ^ (m - 1) * slopeDecayExp m n ∧
    ∀ v : ℕ, n ≤ 2 ^ (m - 1) * v → slopeDecayExp m n ≤ v := by
  have hpos : 0 < 2 ^ (m - 1) := Nat.pow_pos (by decide)
  unfold slopeDecayExp
  split_ifs with h0
  · subst h0; exact ⟨Nat.zero_le _, fun _ _ => Nat.zero_le _⟩
  · refine ⟨?_, ?_⟩
    · have hdiv : n - 1 < 2 ^ (m - 1) * ((n - 1) / 2 ^ (m - 1) + 1) := by
        have h := Nat.lt_div_mul_add (a := n - 1) hpos
        linarith [Nat.mul_comm ((n - 1) / 2 ^ (m - 1)) (2 ^ (m - 1)),
          Nat.mul_add (2 ^ (m - 1)) ((n - 1) / 2 ^ (m - 1)) 1]
      omega
    · intro v hv
      have hlt_v : (n - 1) / 2 ^ (m - 1) < v := by
        rw [Nat.div_lt_iff_lt_mul hpos, mul_comm]; omega
      omega

/-- **Exact Sharp Mahler Decay of the `m`-Step Slope `h_m(x) = a^{o_m(x)}` (`v_2(a_n(h_m)) ≥ n/2^{m-1}`)**:
proved in pure `ℕ` by induction on `m` via the half-period identity
`h_{m+1}(x + 2^m) + h_{m+1}(x) = (a + 1) h_m(x)`! -/
theorem mahlerCoeff_affSlope_decay {a b : ℤ} (ha : Odd a) (hb : Odd b)
    {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    (2 : ℤ_[2]) ^ (slopeDecayExp m n) ∣
      mahlerCoeff (fun x => (a : ℤ_[2]) ^ (affOddCount2 a b ha hb x m)) n := by
  have h2_ap1 : (2 : ℤ_[2]) ∣ ((a + 1 : ℤ) : ℤ_[2]) := by
    rcases ha with ⟨k, rfl⟩
    exact ⟨((k + 1 : ℤ) : ℤ_[2]), by push_cast; ring⟩
  have h2_am1 : (2 : ℤ_[2]) ∣ ((a - 1 : ℤ) : ℤ_[2]) := by
    rcases ha with ⟨k, rfl⟩
    exact ⟨(k : ℤ_[2]), by push_cast; ring⟩
  -- For any `m` and any `N ≥ 1`, `2 ∣ a_N(h_m)` since `a^{o_m(x)} ≡ 1 (mod 2)`.
  have hdvd2_ge1 : ∀ (k N : ℕ), 1 ≤ N →
      (2 : ℤ_[2]) ∣ mahlerCoeff (fun x => (a : ℤ_[2]) ^ (affOddCount2 a b ha hb x k)) N := by
    intro k N hN
    have hsub : mahlerCoeff (fun x => (a : ℤ_[2]) ^ (affOddCount2 a b ha hb x k)) N =
        mahlerCoeff (fun x => (a : ℤ_[2]) ^ (affOddCount2 a b ha hb x k) - 1) N := by
      rw [mahlerCoeff_sub, mahlerCoeff_const (1 : ℤ_[2]) hN, sub_zero]
    rw [hsub]
    unfold mahlerCoeff
    refine Finset.dvd_sum fun j _ => dvd_mul_of_dvd_right ?_ _
    have hpow_sub : ((a : ℤ_[2]) - 1) ∣ ((a : ℤ_[2]) ^ (affOddCount2 a b ha hb (j : ℤ_[2]) k) - 1) := by
      simpa only [one_pow] using sub_dvd_pow_sub_pow (a : ℤ_[2]) 1 (affOddCount2 a b ha hb (j : ℤ_[2]) k)
    exact dvd_trans (by simpa only [Int.cast_sub, Int.cast_one] using h2_am1) hpow_sub
  -- Main induction on `m ≥ 1`
  obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
  clear hm
  induction r generalizing n with
  | zero =>
    -- Base case `m = 1`: `slopeDecayExp 1 n = n`.
    have hslope1 : ∀ k : ℕ, slopeDecayExp 1 k = k := fun k => by
      unfold slopeDecayExp; split_ifs with h0
      · exact h0.symm
      · simp; omega
    rw [hslope1 n]
    induction n with
    | zero => simp
    | succ n ih =>
      have hhalf : ∀ x : ℤ_[2],
          (a : ℤ_[2]) ^ (affOddCount2 a b ha hb (x + 1) 1) +
            (a : ℤ_[2]) ^ (affOddCount2 a b ha hb x 1) =
          ((a + 1 : ℤ) : ℤ_[2]) := fun x => by
        have h := affSlope_half_period_sum ha hb 0 x
        simpa only [pow_zero, affOddCount2_zero, mul_one] using h
      by_cases hn0 : n = 0
      · subst hn0; simpa only [zero_add, pow_one] using hdvd2_ge1 1 1 le_rfl
      · have hrec : mahlerCoeff (fun x => (a : ℤ_[2]) ^ (affOddCount2 a b ha hb x 1)) (n + 1) =
            -(2 * mahlerCoeff (fun x => (a : ℤ_[2]) ^ (affOddCount2 a b ha hb x 1)) n) := by
          have hsum := congrArg (fun F => mahlerCoeff F n) (funext hhalf)
          rw [mahlerCoeff_add,
            mahlerCoeff_shift (fun x => (a : ℤ_[2]) ^ (affOddCount2 a b ha hb x 1)) n,
            mahlerCoeff_const _ (by omega : 1 ≤ n)] at hsum
          linear_combination hsum
        rw [hrec, dvd_neg, pow_succ']
        exact mul_dvd_mul_left 2 ih
  | succ r ihr =>
    -- Inductive step `r + 1 → r + 2` (period `2^(r+1)`).
    let M : ℕ := r + 1
    have hM1 : 1 ≤ M := by omega
    induction n using Nat.strong_induction_on with
    | ind N ihN =>
      by_cases hN0 : N = 0
      · subst hN0; simp [slopeDecayExp]
      · by_cases hle : N ≤ 2 ^ M
        · have hexp1 : slopeDecayExp (M + 1) N = 1 := by
            unfold slopeDecayExp
            simp only [hN0, ↓reduceIte, Nat.add_sub_cancel]
            rw [Nat.div_eq_of_lt (by omega : N - 1 < 2 ^ M)]
          rw [hexp1, pow_one]
          exact hdvd2_ge1 (M + 1) N (by omega)
        · obtain ⟨k, rfl⟩ : ∃ k, N = k + 2 ^ M := ⟨N - 2 ^ M, by omega⟩
          -- Apply `mahlerCoeff` at `k` to `h_{M+1}(x + 2^M) + h_{M+1}(x) = (a + 1) * h_M(x)`.
          let hM1f : ℤ_[2] → ℤ_[2] := fun x => (a : ℤ_[2]) ^ (affOddCount2 a b ha hb x (M + 1))
          let hMf : ℤ_[2] → ℤ_[2] := fun x => (a : ℤ_[2]) ^ (affOddCount2 a b ha hb x M)
          have hrel : ∀ x : ℤ_[2], hM1f (x + ((2 ^ M : ℕ) : ℤ_[2])) + hM1f x =
              ((a + 1 : ℤ) : ℤ_[2]) * hMf x := fun x => by
            dsimp only [hM1f, hMf]
            simpa only [Nat.cast_pow, Nat.cast_ofNat] using affSlope_half_period_sum ha hb M x
          have hmah := congrArg (fun F => mahlerCoeff F k) (funext hrel)
          rw [mahlerCoeff_add, mahlerCoeff_const_mul, mahlerCoeff_shift_nat hM1f (2 ^ M) k] at hmah
          have hposM : 1 ≤ 2 ^ M := Nat.one_le_pow M 2 (by decide)
          rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul] at hmah
          have hsplit : (∑ j ∈ Finset.range (2 ^ M), (Nat.choose (2 ^ M) j : ℤ_[2]) * mahlerCoeff hM1f (k + j)) =
              mahlerCoeff hM1f k +
                ∑ j ∈ Finset.Ico 1 (2 ^ M), (Nat.choose (2 ^ M) j : ℤ_[2]) * mahlerCoeff hM1f (k + j) := by
            have h0 : Finset.range (2 ^ M) = insert 0 (Finset.Ico 1 (2 ^ M)) := by
              ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
            rw [h0, Finset.sum_insert (by simp)]; simp
          rw [hsplit] at hmah
          have hisol : mahlerCoeff hM1f (k + 2 ^ M) =
              ((a + 1 : ℤ) : ℤ_[2]) * mahlerCoeff hMf k -
                2 * mahlerCoeff hM1f k -
                ∑ j ∈ Finset.Ico 1 (2 ^ M), (Nat.choose (2 ^ M) j : ℤ_[2]) * mahlerCoeff hM1f (k + j) := by
            linear_combination hmah
          change (2 : ℤ_[2]) ^ (slopeDecayExp (M + 1) (k + 2 ^ M)) ∣ mahlerCoeff hM1f (k + 2 ^ M)
          rw [hisol]
          refine dvd_sub (dvd_sub ?_ ?_) (Finset.dvd_sum fun j hj => ?_)
          · -- Term 1: `(a + 1) * a_k(h_M)`
            have h1 : (2 : ℤ_[2]) ^ (1 + slopeDecayExp M k) ∣ ((a + 1 : ℤ) : ℤ_[2]) * mahlerCoeff hMf k := by
              rw [pow_add, pow_one]; exact mul_dvd_mul h2_ap1 (ihr k)
            have hexp : slopeDecayExp (M + 1) (k + 2 ^ M) ≤ 1 + slopeDecayExp M k := by
              apply (slopeDecayExp_spec (by omega : 1 ≤ M + 1) (k + 2 ^ M)).2
              rw [Nat.add_sub_cancel]
              have hk := (slopeDecayExp_spec hM1 k).1
              have h2M : 2 ^ M = 2 * 2 ^ (M - 1) := by rw [← pow_succ', Nat.sub_add_cancel hM1]
              nlinarith
            exact dvd_trans (pow_dvd_pow (2 : ℤ_[2]) hexp) h1
          · -- Term 2: `2 * a_k(h_{M+1})`
            have h2 : (2 : ℤ_[2]) ^ (1 + slopeDecayExp (M + 1) k) ∣ 2 * mahlerCoeff hM1f k := by
              rw [pow_add, pow_one]; exact mul_dvd_mul_left 2 (ihN k (by omega))
            have hexp : slopeDecayExp (M + 1) (k + 2 ^ M) ≤ 1 + slopeDecayExp (M + 1) k := by
              apply (slopeDecayExp_spec (by omega : 1 ≤ M + 1) (k + 2 ^ M)).2
              rw [Nat.add_sub_cancel]
              have hk := (slopeDecayExp_spec (by omega : 1 ≤ M + 1) k).1
              rw [Nat.add_sub_cancel] at hk
              nlinarith
            exact dvd_trans (pow_dvd_pow (2 : ℤ_[2]) hexp) h2
          · -- Term 3: `C(2^M, j) * a_{k+j}(h_{M+1})`
            have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
            have hjM : j < 2 ^ M := (Finset.mem_Ico.mp hj).2
            have hcj : (2 : ℤ_[2]) ^ multiplicity 2 (Nat.choose (2 ^ M) j) ∣
                (Nat.choose (2 ^ M) j : ℤ_[2]) :=
              (p_pow_dvd_natCast_iff (p := 2) _ _).mpr
                ((multiplicity_dvd_iff_le (Nat.choose_pos (by omega)).ne').mpr le_rfl)
            have hprod :
                (2 : ℤ_[2]) ^ (multiplicity 2 (Nat.choose (2 ^ M) j) + slopeDecayExp (M + 1) (k + j)) ∣
                  (Nat.choose (2 ^ M) j : ℤ_[2]) * mahlerCoeff hM1f (k + j) := by
              rw [pow_add]; exact mul_dvd_mul hcj (ihN (k + j) (by omega))
            have hexp : slopeDecayExp (M + 1) (k + 2 ^ M) ≤
                multiplicity 2 (Nat.choose (2 ^ M) j) + slopeDecayExp (M + 1) (k + j) := by
              apply (slopeDecayExp_spec (by omega : 1 ≤ M + 1) (k + 2 ^ M)).2
              rw [Nat.add_sub_cancel]
              have hleg := (legendre_choose_two_pow_ineq hM1 hj1 hjM).1
              have hkj := (slopeDecayExp_spec (by omega : 1 ≤ M + 1) (k + j)).1
              rw [Nat.add_sub_cancel] at hkj
              have h2M_le : 2 ^ (M - 1) ≤ 2 ^ M := Nat.pow_le_pow_right (by decide) (by omega)
              have hleg2 : 2 ^ M - j ≤ 2 ^ M * multiplicity 2 ((2 ^ M).choose j) :=
                le_trans hleg (Nat.mul_le_mul_right _ h2M_le)
              rw [mul_add]
              omega
            exact dvd_trans (pow_dvd_pow (2 : ℤ_[2]) hexp) hprod

/-- Sharp pure-`ℕ` `2`-adic valuation exponent `⌈(n - 2^m) / 2^(m - 1)⌉₊` for `T_{a,b}^m`. -/
def sharpDecayExp (m n : ℕ) : ℕ :=
  if n ≤ 2 ^ m then 0 else (n - 2 ^ m - 1) / 2 ^ (m - 1) + 1

private theorem sharpDecayExp_spec {m : ℕ} (_hm : 1 ≤ m) (n : ℕ) :
    (n : ℤ) - ((2 ^ m : ℕ) : ℤ) ≤ ((2 ^ (m - 1) * sharpDecayExp m n : ℕ) : ℤ) ∧
    ∀ v : ℕ, (n : ℤ) - ((2 ^ m : ℕ) : ℤ) ≤ ((2 ^ (m - 1) * v : ℕ) : ℤ) →
      sharpDecayExp m n ≤ v := by
  have hpos : 0 < 2 ^ (m - 1) := Nat.pow_pos (by decide)
  unfold sharpDecayExp
  split_ifs with hle
  · refine ⟨by omega, fun _ _ => Nat.zero_le _⟩
  · refine ⟨?_, ?_⟩
    · have hdiv : n - 2 ^ m - 1 < 2 ^ (m - 1) * ((n - 2 ^ m - 1) / 2 ^ (m - 1) + 1) := by
        have h := Nat.lt_div_mul_add (a := n - 2 ^ m - 1) hpos
        linarith [Nat.mul_comm ((n - 2 ^ m - 1) / 2 ^ (m - 1)) (2 ^ (m - 1)),
          Nat.mul_add (2 ^ (m - 1)) ((n - 2 ^ m - 1) / 2 ^ (m - 1)) 1]
      omega
    · intro v hv
      have hnat : n - 2 ^ m ≤ 2 ^ (m - 1) * v := by omega
      have hlt_v : (n - 2 ^ m - 1) / 2 ^ (m - 1) < v := by
        rw [Nat.div_lt_iff_lt_mul hpos, mul_comm]; omega
      omega

/-- **SHARP `C^ω(ℤ_2)` Exponential Mahler Decay Theorem for ALL Iterates `T_{a,b}^m` (`[BT3]` Headline)**:
for EVERY odd `a, b : ℤ`, EVERY `m ≥ 1`, and EVERY `n : ℕ`:
1. `(2 : ℤ_[2]) ^ (sharpDecayExp m n) ∣ mahlerCoeff ((affStep2 a b ha hb)^[m]) n`,
2. `‖mahlerCoeff ((affStep2 a b ha hb)^[m]) n‖ ≤ (1 / 2 : ℝ) ^ (sharpDecayExp m n)`,
3. **`‖mahlerCoeff ((affStep2 a b ha hb)^[m]) n‖ ≤ (2 : ℝ) ^ ((2 : ℝ) - (n : ℝ) / (2 : ℝ) ^ (m - 1))`**! -/
theorem mahlerCoeff_affStep2_iter_decay {a b : ℤ} (ha : Odd a) (hb : Odd b)
    {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    (2 : ℤ_[2]) ^ (sharpDecayExp m n) ∣ mahlerCoeff ((affStep2 a b ha hb)^[m]) n ∧
    ‖mahlerCoeff ((affStep2 a b ha hb)^[m]) n‖ ≤ (1 / 2 : ℝ) ^ (sharpDecayExp m n) ∧
    ‖mahlerCoeff ((affStep2 a b ha hb)^[m]) n‖ ≤ (2 : ℝ) ^ ((2 : ℝ) - (n : ℝ) / (2 : ℝ) ^ (m - 1)) := by
  let f : ℤ_[2] → ℤ_[2] := (affStep2 a b ha hb)^[m]
  have hdiff_eq : (fun x : ℤ_[2] => f (x + ((2 ^ m : ℕ) : ℤ_[2])) - f x) =
      fun x : ℤ_[2] => (a : ℤ_[2]) ^ (affOddCount2 a b ha hb x m) := by
    funext x
    simpa only [f, Nat.cast_pow, Nat.cast_ofNat] using affStep2_iter_shift_diff ha hb m x
  have hdvd : ∀ N : ℕ, (2 : ℤ_[2]) ^ (sharpDecayExp m N) ∣ mahlerCoeff f N := by
    intro N
    induction N using Nat.strong_induction_on with
    | ind N ih =>
      by_cases hle : N ≤ 2 ^ m
      · simp [sharpDecayExp, hle]
      · obtain ⟨k, rfl⟩ : ∃ k, N = k + 2 ^ m := ⟨N - 2 ^ m, by omega⟩
        rw [mahlerCoeff_shift_diff_recurrence f k, hdiff_eq]
        refine dvd_sub ?_ (Finset.dvd_sum fun j hj => ?_)
        · have hsl := mahlerCoeff_affSlope_decay ha hb hm k
          have hexp : sharpDecayExp m (k + 2 ^ m) ≤ slopeDecayExp m k := by
            apply (sharpDecayExp_spec hm (k + 2 ^ m)).2
            have hk := (slopeDecayExp_spec hm k).1
            omega
          exact dvd_trans (pow_dvd_pow (2 : ℤ_[2]) hexp) hsl
        · have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
          have hjm : j < 2 ^ m := (Finset.mem_Ico.mp hj).2
          have hcj : (2 : ℤ_[2]) ^ multiplicity 2 (Nat.choose (2 ^ m) j) ∣
              (Nat.choose (2 ^ m) j : ℤ_[2]) :=
            (p_pow_dvd_natCast_iff (p := 2) _ _).mpr
              ((multiplicity_dvd_iff_le (Nat.choose_pos (by omega)).ne').mpr le_rfl)
          have hprod :
              (2 : ℤ_[2]) ^ (multiplicity 2 (Nat.choose (2 ^ m) j) + sharpDecayExp m (k + j)) ∣
                (Nat.choose (2 ^ m) j : ℤ_[2]) * mahlerCoeff f (k + j) := by
            rw [pow_add]; exact mul_dvd_mul hcj (ih (k + j) (by omega))
          have hexp : sharpDecayExp m (k + 2 ^ m) ≤
              multiplicity 2 (Nat.choose (2 ^ m) j) + sharpDecayExp m (k + j) := by
            apply (sharpDecayExp_spec hm (k + 2 ^ m)).2
            have h1 := (legendre_choose_two_pow_ineq hm hj1 hjm).1
            have h2 := (sharpDecayExp_spec hm (k + j)).1
            have h1Z : ((2 ^ m - j : ℕ) : ℤ) ≤
                ((2 ^ (m - 1) * multiplicity 2 (Nat.choose (2 ^ m) j) : ℕ) : ℤ) := by
              exact_mod_cast h1
            have hsubZ : ((2 ^ m - j : ℕ) : ℤ) = ((2 ^ m : ℕ) : ℤ) - (j : ℤ) :=
              Nat.cast_sub (by omega : j ≤ 2 ^ m)
            rw [hsubZ] at h1Z
            push_cast at h1Z h2 ⊢
            linarith
          exact dvd_trans (pow_dvd_pow (2 : ℤ_[2]) hexp) hprod
  have hd := hdvd n
  have hnorm1 : ‖mahlerCoeff f n‖ ≤ (1 / 2 : ℝ) ^ (sharpDecayExp m n) :=
    norm_le_p_inv_pow_of_dvd (p := 2) hd
  refine ⟨hd, hnorm1, ?_⟩
  have h2m : (2 : ℝ) ^ m = 2 * (2 : ℝ) ^ (m - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hm]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (m - 1) := by positivity
  have hexp_ge : (n : ℝ) / (2 : ℝ) ^ (m - 1) - 2 ≤ (sharpDecayExp m n : ℝ) := by
    have hZ := (sharpDecayExp_spec hm n).1
    have hR : (n : ℝ) - (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (m - 1) * (sharpDecayExp m n : ℝ) := by
      exact_mod_cast hZ
    rw [sub_le_iff_le_add, div_le_iff₀ hpos]
    linarith [h2m]
  calc ‖mahlerCoeff f n‖
      ≤ (1 / 2 : ℝ) ^ (sharpDecayExp m n) := hnorm1
    _ = (2 : ℝ) ^ (-(sharpDecayExp m n : ℝ)) := by
        rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div, inv_pow]
    _ ≤ (2 : ℝ) ^ ((2 : ℝ) - (n : ℝ) / (2 : ℝ) ^ (m - 1)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

/-- **Sharp `C^ω(ℤ_2)` Decay for ALL Collatz Iterates `T^m` (`compStep2^[m]`)**:
`‖mahlerCoeff (compStep2^[m]) n‖ ≤ 2^(2 - n / 2^(m - 1))` for ALL `m ≥ 1, n ≥ 0`! -/
theorem mahlerCoeff_compStep2_iter_decay {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    (2 : ℤ_[2]) ^ (sharpDecayExp m n) ∣ mahlerCoeff (compStep2^[m]) n ∧
    ‖mahlerCoeff (compStep2^[m]) n‖ ≤ (2 : ℝ) ^ ((2 : ℝ) - (n : ℝ) / (2 : ℝ) ^ (m - 1)) := by
  have heq : compStep2 = affStep2 3 1 (by decide) (by decide) :=
    (funext affStep2_three_one_eq_compStep2).symm
  rw [heq]
  have h := mahlerCoeff_affStep2_iter_decay (a := 3) (b := 1) (by decide) (by decide) hm n
  exact ⟨h.1, h.2.2⟩

/-- **Mahler `C^1` Criterion Satisfied Exponentially by Every `T_{a,b}^m`**:
`n * ‖a_n(T_{a,b}^m)‖_2 → 0` as `n → ∞` for EVERY odd `a, b` and EVERY `m ≥ 1`! -/
theorem tendsto_mul_mahlerCoeff_affStep2_iter_zero {a b : ℤ} (ha : Odd a) (hb : Odd b)
    {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun n : ℕ => (n : ℝ) * ‖mahlerCoeff ((affStep2 a b ha hb)^[m]) n‖) atTop (nhds 0) := by
  -- Use `‖a_n‖ ≤ (1 / 2)^(sharpDecayExp m n)` and elementary `k ≤ 2^(k/2)` via `(1/2)^(n / 2^m)`.
  set B : ℕ := 2 ^ (m - 1)
  have hB : 0 < B := Nat.pow_pos (by decide)
  have h2m : 2 ^ m = 2 * B := by dsimp only [B]; rw [← pow_succ', Nat.sub_add_cancel hm]
  -- Bound `n * ‖a_n‖ ≤ 4 * (n / (2^(sharpDecayExp m n))) ≤ C / (n + 1)` eventually, or simpler:
  -- For `q = sharpDecayExp m n`, `n ≤ 2^m + B * q`, so `n * (1/2)^q ≤ (2^m + B * q) * (1/2)^q`.
  -- And for all `q : ℕ`, `q ≤ 2 * (3/2)^q` or directly `n * (1/2)^q ≤ (2^m + B * q) / 2^q`.
  -- Even cleaner: for `q ≥ 2`, `2^q ≥ q^2 / 2`? Check: `q ≤ 2^q` and `q^2 ≤ 2^q` for `q ≥ 4`,
  -- so for `N ≥ 2^m + 4 * B` we have `q ≥ 4` and `(2^m + B * q) / 2^q ≤ (2^m + B) / q`? Wait:
  -- `q * q ≤ 2^q` for `q ≥ 4` implies `q / 2^q ≤ 1 / q`, and `2^m / 2^q ≤ 2^m / q`!
  have hsq_le_pow : ∀ q : ℕ, 4 ≤ q → q * q ≤ 2 ^ q := by
    intro q hq
    obtain ⟨t, rfl⟩ : ∃ t, q = t + 4 := ⟨q - 4, by omega⟩
    clear hq
    induction t with
    | zero => decide
    | succ t ih =>
      rw [show t + 1 + 4 = (t + 4) + 1 by omega, pow_succ]
      nlinarith
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨Q, hQ⟩ := exists_nat_gt ((2 ^ m + B : ℝ) / ε)
  refine ⟨2 ^ m + B * (max Q 4) + 1, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  set q : ℕ := sharpDecayExp m n
  have hq_ge : max Q 4 ≤ q := by
    have hspec : (n : ℤ) - ((2 ^ m : ℕ) : ℤ) ≤ ((B * q : ℕ) : ℤ) := (sharpDecayExp_spec hm n).1
    have hB_lt : B * max Q 4 < B * q := by
      omega
    exact le_of_lt (Nat.lt_of_mul_lt_mul_left hB_lt)
  have hq4 : 4 ≤ q := le_trans (le_max_right Q 4) hq_ge
  have hqQ : Q ≤ q := le_trans (le_max_left Q 4) hq_ge
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hnorm := (mahlerCoeff_affStep2_iter_decay ha hb hm n).2.1
  have hn_le : (n : ℝ) ≤ (2 ^ m : ℝ) + (B : ℝ) * (q : ℝ) := by
    have hZ := (sharpDecayExp_spec hm n).1
    have hR : (n : ℝ) - (2 : ℝ) ^ m ≤ (B : ℝ) * (q : ℝ) := by exact_mod_cast hZ
    linarith
  have hq2_le : ((q : ℝ) * (q : ℝ)) ≤ (2 : ℝ) ^ q := by exact_mod_cast hsq_le_pow q hq4
  have hq_le_pow : (q : ℝ) ≤ (2 : ℝ) ^ q := by
    have h1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
    nlinarith
  have h2q_pos : (0 : ℝ) < (2 : ℝ) ^ q := by positivity
  calc (n : ℝ) * ‖mahlerCoeff ((affStep2 a b ha hb)^[m]) n‖
      ≤ (n : ℝ) * (1 / 2 : ℝ) ^ q := mul_le_mul_of_nonneg_left hnorm (by positivity)
    _ = (n : ℝ) / (2 : ℝ) ^ q := by rw [one_div, inv_pow, div_eq_mul_inv]
    _ ≤ ((2 ^ m : ℝ) + (B : ℝ) * (q : ℝ)) / (2 : ℝ) ^ q :=
        div_le_div_of_nonneg_right hn_le h2q_pos.le
    _ = (2 ^ m : ℝ) / (2 : ℝ) ^ q + (B : ℝ) * ((q : ℝ) / (2 : ℝ) ^ q) := by ring
    _ ≤ (2 ^ m : ℝ) / (q : ℝ) + (B : ℝ) * (1 / (q : ℝ)) := by
        have hpart1 : (2 ^ m : ℝ) / (2 : ℝ) ^ q ≤ (2 ^ m : ℝ) / (q : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) hq_pos hq_le_pow
        have hpart2 : (q : ℝ) / (2 : ℝ) ^ q ≤ 1 / (q : ℝ) := by
          rw [div_le_div_iff₀ h2q_pos hq_pos, one_mul]
          exact hq2_le
        linarith [mul_le_mul_of_nonneg_left hpart2 (by positivity : (0 : ℝ) ≤ (B : ℝ))]
    _ = ((2 ^ m : ℝ) + (B : ℝ)) / (q : ℝ) := by ring
    _ < ε := by
        rw [div_lt_iff₀ hq_pos]
        have hQ_lt : (2 ^ m + B : ℝ) < ε * (Q : ℝ) := by
          have := (div_lt_iff₀ hε).mp hQ
          linarith
        have hQ_le_q : (Q : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqQ
        nlinarith

end Part2LocallyAffineDecay

/-!
===============================================================================
PART 3: UNCONDITIONAL ALL-`k`, ALL-ODD-`a ≠ 1` MAHLER `C^1`-OBSTRUCTION RIGIDITY
        FOR BOTH `Φ_{a,b}` AND `Φ_{a,b}^{-1}` (`[BQ2]` 4-STEP PROOF)
===============================================================================
-/

section Part3AllKMahlerRigidity

/-! ### Binary Popcount, Legendre's Formula, & Kummer's `2`-Adic Binomial Law -/

/-- Binary popcount `s_2(n)` (sum of base-`2` digits of `n : ℕ`). -/
def binPopcount (n : ℕ) : ℕ :=
  if n = 0 then 0 else n % 2 + binPopcount (n / 2)

theorem binPopcount_zero : binPopcount 0 = 0 := by
  unfold binPopcount; simp

theorem binPopcount_two_mul (m : ℕ) : binPopcount (2 * m) = binPopcount m := by
  by_cases hm : m = 0
  · subst hm; simp [binPopcount_zero]
  · conv_lhs => unfold binPopcount
    have hne : 2 * m ≠ 0 := by omega
    simp only [hne, ↓reduceIte, Nat.mul_mod_right, zero_add, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

theorem binPopcount_two_mul_add_one (m : ℕ) :
    binPopcount (2 * m + 1) = binPopcount m + 1 := by
  conv_lhs => unfold binPopcount
  have hne : 2 * m + 1 ≠ 0 := by omega
  have hmod : (2 * m + 1) % 2 = 1 := by omega
  have hdiv : (2 * m + 1) / 2 = m := by omega
  simp only [hne, ↓reduceIte, hmod, hdiv]
  omega

theorem binPopcount_le (n : ℕ) : binPopcount n ≤ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h0 : n = 0
    · subst h0; simp [binPopcount_zero]
    · by_cases hev : n % 2 = 0
      · have h2 : n = 2 * (n / 2) := by omega
        conv_lhs => rw [h2, binPopcount_two_mul]
        have := ih (n / 2) (by omega)
        omega
      · have h2 : n = 2 * (n / 2) + 1 := by omega
        conv_lhs => rw [h2, binPopcount_two_mul_add_one]
        have := ih (n / 2) (by omega)
        omega

theorem binPopcount_add_two_pow {k m : ℕ} (hm : m < 2 ^ k) :
    binPopcount (m + 2 ^ k) = binPopcount m + 1 := by
  induction k generalizing m with
  | zero =>
    simp only [pow_zero] at hm ⊢
    have hm0 : m = 0 := by omega
    subst hm0
    rw [zero_add, binPopcount_zero, zero_add]
    simpa [binPopcount_zero] using binPopcount_two_mul_add_one 0
  | succ k ih =>
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
    by_cases hev : m % 2 = 0
    · obtain ⟨q, rfl⟩ : ∃ q, m = 2 * q := ⟨m / 2, by omega⟩
      have hsum : 2 * q + 2 ^ (k + 1) = 2 * (q + 2 ^ k) := by rw [hpow]; ring
      rw [hsum, binPopcount_two_mul, binPopcount_two_mul]
      exact ih (by omega)
    · obtain ⟨q, rfl⟩ : ∃ q, m = 2 * q + 1 := ⟨m / 2, by omega⟩
      have hsum : 2 * q + 1 + 2 ^ (k + 1) = 2 * (q + 2 ^ k) + 1 := by rw [hpow]; ring
      rw [hsum, binPopcount_two_mul_add_one, binPopcount_two_mul_add_one, ih (by omega)]

theorem binPopcount_two_pow_sub_one_sub {k m : ℕ} (hm : m < 2 ^ k) :
    binPopcount (2 ^ k - 1 - m) + binPopcount m = k := by
  induction k generalizing m with
  | zero =>
    simp only [pow_zero] at hm ⊢
    have hm0 : m = 0 := by omega
    subst hm0; simp [binPopcount_zero]
  | succ k ih =>
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    by_cases hev : m % 2 = 0
    · obtain ⟨q, rfl⟩ : ∃ q, m = 2 * q := ⟨m / 2, by omega⟩
      have hcomp : 2 ^ (k + 1) - 1 - 2 * q = 2 * (2 ^ k - 1 - q) + 1 := by omega
      rw [hcomp, binPopcount_two_mul_add_one, binPopcount_two_mul]
      have := ih (m := q) (by omega)
      omega
    · obtain ⟨q, rfl⟩ : ∃ q, m = 2 * q + 1 := ⟨m / 2, by omega⟩
      have hcomp : 2 ^ (k + 1) - 1 - (2 * q + 1) = 2 * (2 ^ k - 1 - q) := by omega
      rw [hcomp, binPopcount_two_mul, binPopcount_two_mul_add_one]
      have := ih (m := q) (by omega)
      omega

private theorem two_mul_factorial_eq (m : ℕ) :
    (2 * m).factorial = 2 ^ m * m.factorial * ∏ i ∈ Finset.range m, (2 * i + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ, ih,
      Finset.prod_range_succ, pow_succ, Nat.factorial_succ]
    ring

private theorem odd_prod_odd (m : ℕ) : Odd (∏ i ∈ Finset.range m, (2 * i + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ]
    exact ih.mul ⟨m, rfl⟩

/-- **Legendre's `2`-Adic Factorial Valuation Formula**:
`multiplicity 2 (n!) + binPopcount n = n` for ALL `n : ℕ`! -/
theorem legendre_two_factorial (n : ℕ) :
    multiplicity 2 n.factorial + binPopcount n = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h0 : n = 0
    · subst h0
      simp only [Nat.factorial_zero, binPopcount_zero, add_zero]
      exact multiplicity_two_of_odd (by decide)
    · by_cases hev : n % 2 = 0
      · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
        have hodd := odd_prod_odd m
        have hne_odd : ∏ i ∈ Finset.range m, (2 * i + 1) ≠ 0 := by rcases hodd with ⟨k, hk⟩; omega
        have hfac := congrArg (multiplicity 2) (two_mul_factorial_eq m)
        rw [multiplicity_two_mul (Nat.mul_ne_zero (by positivity) (Nat.factorial_ne_zero m)) hne_odd,
          multiplicity_two_mul (by positivity) (Nat.factorial_ne_zero m),
          multiplicity_two_pow m, multiplicity_two_of_odd hodd, add_zero] at hfac
        rw [hfac, binPopcount_two_mul]
        have := ih m (by omega)
        omega
      · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m + 1 := ⟨n / 2, by omega⟩
        have hodd := odd_prod_odd m
        have hne_odd : ∏ i ∈ Finset.range m, (2 * i + 1) ≠ 0 := by rcases hodd with ⟨k, hk⟩; omega
        have hfac1 : (2 * m + 1).factorial = (2 * m + 1) * (2 * m).factorial := Nat.factorial_succ _
        have hm1 := congrArg (multiplicity 2) hfac1
        rw [multiplicity_two_mul (by omega) (Nat.factorial_ne_zero _),
          multiplicity_two_of_odd ⟨m, rfl⟩, zero_add] at hm1
        have hfac2 := congrArg (multiplicity 2) (two_mul_factorial_eq m)
        rw [multiplicity_two_mul (Nat.mul_ne_zero (by positivity) (Nat.factorial_ne_zero m)) hne_odd,
          multiplicity_two_mul (by positivity) (Nat.factorial_ne_zero m),
          multiplicity_two_pow m, multiplicity_two_of_odd hodd, add_zero] at hfac2
        rw [hm1, hfac2, binPopcount_two_mul_add_one]
        have := ih m (by omega)
        omega

/-- **Kummer's `2`-Adic Binomial Valuation Formula**:
for ALL `r ≤ n`, `multiplicity 2 (C(n, r)) + binPopcount n = binPopcount r + binPopcount (n - r)`! -/
theorem kummer_two_choose {n r : ℕ} (hr : r ≤ n) :
    multiplicity 2 (Nat.choose n r) + binPopcount n = binPopcount r + binPopcount (n - r) := by
  have hident := Nat.choose_mul_factorial_mul_factorial hr
  have hne_c : Nat.choose n r ≠ 0 := (Nat.choose_pos hr).ne'
  have hm := congrArg (multiplicity 2) hident
  rw [multiplicity_two_mul (Nat.mul_ne_zero hne_c (Nat.factorial_ne_zero r)) (Nat.factorial_ne_zero (n - r)),
    multiplicity_two_mul hne_c (Nat.factorial_ne_zero r)] at hm
  have h1 := legendre_two_factorial n
  have h2 := legendre_two_factorial r
  have h3 := legendre_two_factorial (n - r)
  omega

/-! ### Step 1: Mod-`2^{d+1}` Linearity of BOTH `Φ_{a,b}` AND `Φ_{a,b}^{-1}` -/

private theorem two_pow_dvd_sub_of_exact_mv {k : ℕ} {x y : ℤ_[2]}
    (hx1 : (2 : ℤ_[2]) ^ k ∣ x) (hx2 : ¬ (2 : ℤ_[2]) ^ (k + 1) ∣ x)
    (hy1 : (2 : ℤ_[2]) ^ k ∣ y) (hy2 : ¬ (2 : ℤ_[2]) ^ (k + 1) ∣ y) :
    (2 : ℤ_[2]) ^ (k + 1) ∣ (x - y) := by
  rcases hx1 with ⟨ux, hux⟩
  rcases hy1 with ⟨uy, huy⟩
  have hux_odd : ¬ (2 : ℤ_[2]) ∣ ux := by
    rintro ⟨q, rfl⟩; apply hx2; exact ⟨q, by rw [hux, pow_succ]; ring⟩
  have huy_odd : ¬ (2 : ℤ_[2]) ∣ uy := by
    rintro ⟨q, rfl⟩; apply hy2; exact ⟨q, by rw [huy, pow_succ]; ring⟩
  have hodd_sub : ∀ z : ℤ_[2], ¬ (2 : ℤ_[2]) ∣ z → (2 : ℤ_[2]) ∣ (z - 1) := by
    intro z hz
    have hp := p_dvd_sub_padicDigit (p := 2) z
    have hlt := (padicDigit 2 z).isLt
    have hne0 : (padicDigit 2 z).val ≠ 0 := by
      intro h0; rw [h0, Nat.cast_zero, sub_zero] at hp; exact hz hp
    have h1 : (padicDigit 2 z).val = 1 := by omega
    simpa [h1] using hp
  have hdiff_even : (2 : ℤ_[2]) ∣ (ux - uy) := by
    have : ux - uy = (ux - 1) - (uy - 1) := by ring
    rw [this]; exact dvd_sub (hodd_sub ux hux_odd) (hodd_sub uy huy_odd)
  rcases hdiff_even with ⟨q, hq⟩
  exact ⟨q, by rw [hux, huy, ← mul_sub, hq, pow_succ]; ring⟩

private theorem one_le_multiplicity_two_sub_one {a : ℤ} (ha : Odd a) (ha1 : a ≠ 1) :
    1 ≤ multiplicity 2 (a - 1).natAbs := by
  have hne : (a - 1).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (sub_ne_zero.mpr ha1)
  have h2 : 2 ^ 1 ∣ (a - 1).natAbs := by
    rcases ha with ⟨k, rfl⟩; omega
  exact (multiplicity_dvd_iff_le hne).mp h2

/-- **Step 1 (`[BQ2]`): Mod-`2^{d+1}` Linearity of BOTH `Φ_{a,b}` AND `Φ_{a,b}^{-1}`**:
for EVERY odd `a ≠ 1` and odd `b : ℤ`, letting `d := multiplicity 2 (a - 1).natAbs ≥ 1`
and `ub := b` as a `2`-adic unit:
1. `Φ_{a,b}(z) ≡ (2^d - b⁻¹) * z (mod 2^{d+1})` for ALL `z : ℤ_[2]`,
2. `Φ_{a,b}^{-1}(w) ≡ (2^d - b) * w (mod 2^{d+1})` for ALL `w : ℤ_[2]`,
3. `(2 : ℤ_[2])^(d + 1) ∣ mahlerCoeff (affPhi a b ha hb) r` for ALL `r ≥ 2`,
4. `(2 : ℤ_[2])^(d + 1) ∣ mahlerCoeff (affPsi a b ha hb) r` for ALL `r ≥ 2`! -/
theorem affPhi_and_affPsi_mod_pow_linearity {a b : ℤ} (ha : Odd a) (hb : Odd b) (ha1 : a ≠ 1) :
    let d := multiplicity 2 (a - 1).natAbs
    let ub : IsUnit (b : ℤ_[2]) := isUnit_intCast_of_coprime_p (p := 2) (odd_int_coprime_two hb)
    let cPhi : ℤ_[2] := (2 : ℤ_[2]) ^ d - ((ub.unit⁻¹ : (ℤ_[2])ˣ) : ℤ_[2])
    let cPsi : ℤ_[2] := (2 : ℤ_[2]) ^ d - (b : ℤ_[2])
    (∀ z : ℤ_[2], (2 : ℤ_[2]) ^ (d + 1) ∣ (affPhi a b ha hb z - cPhi * z)) ∧
    (∀ w : ℤ_[2], (2 : ℤ_[2]) ^ (d + 1) ∣ (affPsi a b ha hb w - cPsi * w)) ∧
    (∀ r : ℕ, 2 ≤ r → (2 : ℤ_[2]) ^ (d + 1) ∣ mahlerCoeff (affPhi a b ha hb) r) ∧
    (∀ r : ℕ, 2 ≤ r → (2 : ℤ_[2]) ^ (d + 1) ∣ mahlerCoeff (affPsi a b ha hb) r) := by
  intro d ub cPhi cPsi
  have hd1 : 1 ≤ d := one_le_multiplicity_two_sub_one ha ha1
  have ⟨hdef_d, hdef_ev, hdef_odd⟩ := affDefect_dvd_exact ha hb ha1
  have hPhi_lin : ∀ z : ℤ_[2], (2 : ℤ_[2]) ^ (d + 1) ∣ (affPhi a b ha hb z - cPhi * z) := by
    intro z
    have hrew : affPhi a b ha hb z - cPhi * z = affDefect a b ha hb z - (2 : ℤ_[2]) ^ d * z := by
      unfold affDefect; dsimp only [cPhi, ub]; ring
    rw [hrew]
    by_cases hz : (2 : ℤ_[2]) ∣ z
    · rcases hz with ⟨q, hq⟩
      have h2dz : (2 : ℤ_[2]) ^ (d + 1) ∣ (2 : ℤ_[2]) ^ d * z :=
        ⟨q, by rw [hq, pow_succ]; ring⟩
      exact dvd_sub (hdef_ev z ⟨q, hq⟩) h2dz
    · have h2dz_d : (2 : ℤ_[2]) ^ d ∣ (2 : ℤ_[2]) ^ d * z := dvd_mul_right _ _
      have h2dz_nd : ¬ (2 : ℤ_[2]) ^ (d + 1) ∣ (2 : ℤ_[2]) ^ d * z := by
        rintro ⟨q, hq⟩
        apply hz
        refine ⟨q, mul_left_cancel₀ (pow_ne_zero d (two_ne_zero_padic)) ?_⟩
        rw [hq, pow_succ]; ring
      exact two_pow_dvd_sub_of_exact_mv (hdef_d z) (hdef_odd z hz) h2dz_d h2dz_nd
  have hprod_one : (2 : ℤ_[2]) ^ (d + 1) ∣ (cPhi * cPsi - 1) := by
    have hub_mul : ((ub.unit⁻¹ : (ℤ_[2])ˣ) : ℤ_[2]) * (b : ℤ_[2]) = 1 := by
      simpa only [ub.unit_spec] using Units.inv_mul ub.unit
    have hident : cPhi * cPsi - 1 =
        (2 : ℤ_[2]) ^ (2 * d) - (2 : ℤ_[2]) ^ d * ((b : ℤ_[2]) + ((ub.unit⁻¹ : (ℤ_[2])ˣ) : ℤ_[2])) := by
      dsimp only [cPhi, cPsi]
      rw [show (2 : ℤ_[2]) ^ (2 * d) = (2 : ℤ_[2]) ^ d * (2 : ℤ_[2]) ^ d by rw [← pow_add, two_mul]]
      linear_combination hub_mul
    rw [hident]
    have h2d : (2 : ℤ_[2]) ^ (d + 1) ∣ (2 : ℤ_[2]) ^ (2 * d) := pow_dvd_pow 2 (by omega)
    have hsum_even : (2 : ℤ_[2]) ∣ ((b : ℤ_[2]) + ((ub.unit⁻¹ : (ℤ_[2])ˣ) : ℤ_[2])) := by
      have hb_odd : ¬ (2 : ℤ_[2]) ∣ (b : ℤ_[2]) :=
        mt (PadicInt.norm_lt_one_iff_dvd _).mpr (by rw [(PadicInt.isUnit_iff).mp ub]; norm_num)
      have hub_odd : ¬ (2 : ℤ_[2]) ∣ ((ub.unit⁻¹ : (ℤ_[2])ˣ) : ℤ_[2]) :=
        mt (PadicInt.norm_lt_one_iff_dvd _).mpr
          (by rw [(PadicInt.isUnit_iff).mp (ub.unit⁻¹).isUnit]; norm_num)
      have hodd_sub : ∀ z : ℤ_[2], ¬ (2 : ℤ_[2]) ∣ z → (2 : ℤ_[2]) ∣ (z - 1) := by
        intro z hz
        have hp := p_dvd_sub_padicDigit (p := 2) z
        have hlt := (padicDigit 2 z).isLt
        have hne0 : (padicDigit 2 z).val ≠ 0 := by
          intro h0; rw [h0, Nat.cast_zero, sub_zero] at hp; exact hz hp
        have h1 : (padicDigit 2 z).val = 1 := by omega
        simpa [h1] using hp
      have hrew : (b : ℤ_[2]) + ((ub.unit⁻¹ : (ℤ_[2])ˣ) : ℤ_[2]) =
          ((b : ℤ_[2]) - 1) + (((ub.unit⁻¹ : (ℤ_[2])ˣ) : ℤ_[2]) - 1) + 2 := by ring
      rw [hrew]
      exact dvd_add (dvd_add (hodd_sub _ hb_odd) (hodd_sub _ hub_odd)) (dvd_refl 2)
    rcases hsum_even with ⟨q, hq⟩
    exact dvd_sub h2d ⟨q, by rw [hq, pow_succ]; ring⟩
  have hPsi_lin : ∀ w : ℤ_[2], (2 : ℤ_[2]) ^ (d + 1) ∣ (affPsi a b ha hb w - cPsi * w) := by
    intro w
    set z := affPsi a b ha hb w
    have hzw : affPhi a b ha hb z = w :=
      mwPadicConj_comp_inv (affTwoMW a b ha hb) (p := 2) rfl (affTwoMW_isCoprime ha hb) w
    have h1 := hPhi_lin z
    rw [hzw] at h1
    have hident : z - cPsi * w = -(cPsi * (w - cPhi * z)) - (cPhi * cPsi - 1) * z := by ring
    rw [hident]
    exact dvd_sub (dvd_neg.mpr (dvd_mul_of_dvd_right h1 cPsi)) (dvd_mul_of_dvd_left hprod_one z)
  refine ⟨hPhi_lin, hPsi_lin, ?_, ?_⟩
  · intro r hr
    have h := mahlerCoeff_dvd_of_congr_affine (p := 2) (affPhi a b ha hb) 0 cPhi (d + 1)
      (fun k => by simpa only [Nat.cast_ofNat, zero_add] using hPhi_lin (k : ℤ_[2])) hr
    simpa only [Nat.cast_ofNat] using h
  · intro r hr
    have h := mahlerCoeff_dvd_of_congr_affine (p := 2) (affPsi a b ha hb) 0 cPsi (d + 1)
      (fun k => by simpa only [Nat.cast_ofNat, zero_add] using hPsi_lin (k : ℤ_[2])) hr
    simpa only [Nat.cast_ofNat] using h

/-! ### Step 2: Exact Dyadic Splitting & Closed-Form Chebyshev Coefficients `P_{k,r}, Q_{k,r}` -/

/-- Even-slice dyadic splitting coefficient `P_{k,r} = ∑_{m=0}^{2^{k-1}} C(2^k, 2 m) C(m, r)`. -/
def chebP (k r : ℕ) : ℕ :=
  ∑ m ∈ Finset.range (2 ^ (k - 1) + 1), Nat.choose (2 ^ k) (2 * m) * Nat.choose m r

/-- Odd-slice dyadic splitting coefficient `Q_{k,r} = ∑_{m=0}^{2^{k-1} - 1} C(2^k, 2 m + 1) C(m, r)`. -/
def chebQ (k r : ℕ) : ℕ :=
  ∑ m ∈ Finset.range (2 ^ (k - 1)), Nat.choose (2 ^ k) (2 * m + 1) * Nat.choose m r

/-- **Exact Dyadic Mahler Splitting Identity**:
for EVERY `f : ℤ_[2] → ℤ_[2]` and EVERY `k ≥ 1`:
`a_{2^k}(f) = ∑_{r=0}^{2^{k-1}} P_{k,r} * a_r(f(2 ·)) - ∑_{r=0}^{2^{k-1} - 1} Q_{k,r} * a_r(f(2 · + 1))`! -/
theorem mahlerCoeff_two_pow_dyadic_split (f : ℤ_[2] → ℤ_[2]) {k : ℕ} (hk : 1 ≤ k) :
    mahlerCoeff f (2 ^ k) =
      (∑ r ∈ Finset.range (2 ^ (k - 1) + 1),
        (chebP k r : ℤ_[2]) * mahlerCoeff (fun m => f (2 * m)) r) -
      (∑ r ∈ Finset.range (2 ^ (k - 1)),
        (chebQ k r : ℤ_[2]) * mahlerCoeff (fun m => f (2 * m + 1)) r) := by
  set M : ℕ := 2 ^ (k - 1)
  have h2M : 2 ^ k = 2 * M := by dsimp only [M]; rw [← pow_succ', Nat.sub_add_cancel hk]
  have hsplit_sum : ∀ g : ℕ → ℤ_[2],
      ∑ w ∈ Finset.range (2 * M + 1), g w =
        (∑ m ∈ Finset.range (M + 1), g (2 * m)) +
        ∑ m ∈ Finset.range M, g (2 * m + 1) := by
    intro g
    induction M with
    | zero => simp
    | succ M ih =>
      rw [show 2 * (M + 1) + 1 = (2 * M + 1) + 1 + 1 by omega,
        Finset.sum_range_succ, Finset.sum_range_succ, ih,
        Finset.sum_range_succ (fun m => g (2 * m)) (M + 1),
        Finset.sum_range_succ (fun m => g (2 * m + 1)) M,
        show 2 * (M + 1) = 2 * M + 1 + 1 by omega]
      ring
  have hneg_even : ∀ m : ℕ, 2 * m ≤ 2 * M → (-1 : ℤ_[2]) ^ (2 * M - 2 * m) = 1 := fun m hm => by
    rw [show 2 * M - 2 * m = 2 * (M - m) by omega, pow_mul]; norm_num
  have hneg_odd : ∀ m : ℕ, 2 * m + 1 ≤ 2 * M → (-1 : ℤ_[2]) ^ (2 * M - (2 * m + 1)) = -1 := fun m hm => by
    rw [show 2 * M - (2 * m + 1) = 2 * (M - m - 1) + 1 by omega, pow_add, pow_mul, pow_one]; norm_num
  conv_lhs => unfold mahlerCoeff; rw [h2M, hsplit_sum]
  have hev_eq :
      (∑ m ∈ Finset.range (M + 1),
        (-1 : ℤ_[2]) ^ (2 * M - 2 * m) * (Nat.choose (2 * M) (2 * m) : ℤ_[2]) * f ((2 * m : ℕ) : ℤ_[2])) =
      ∑ r ∈ Finset.range (M + 1), (chebP k r : ℤ_[2]) * mahlerCoeff (fun x => f (2 * x)) r := by
    have h1 : ∀ m ∈ Finset.range (M + 1),
        (-1 : ℤ_[2]) ^ (2 * M - 2 * m) * (Nat.choose (2 * M) (2 * m) : ℤ_[2]) * f ((2 * m : ℕ) : ℤ_[2]) =
        ∑ r ∈ Finset.range (M + 1),
          ((Nat.choose (2 ^ k) (2 * m) * Nat.choose m r : ℕ) : ℤ_[2]) * mahlerCoeff (fun x => f (2 * x)) r := by
      intro m hm
      have hmM : m ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      rw [hneg_even m (by omega), one_mul, ← h2M]
      have hf : f ((2 * m : ℕ) : ℤ_[2]) =
          ∑ r ∈ Finset.range (m + 1), (Nat.choose m r : ℤ_[2]) * mahlerCoeff (fun x => f (2 * x)) r := by
        simpa only [Nat.cast_mul, Nat.cast_ofNat] using
          mahler_finite_interpolation (fun x : ℤ_[2] => f (2 * x)) m
      have hext :
          (∑ r ∈ Finset.range (m + 1), (Nat.choose m r : ℤ_[2]) * mahlerCoeff (fun x => f (2 * x)) r) =
          ∑ r ∈ Finset.range (M + 1), (Nat.choose m r : ℤ_[2]) * mahlerCoeff (fun x => f (2 * x)) r := by
        refine Finset.sum_subset (Finset.range_mono (by omega)) fun r _ hnot => ?_
        have hlt : m < r := by simp only [Finset.mem_range] at hnot; omega
        rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, zero_mul]
      rw [hf, hext, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      push_cast; ring
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Finset.sum_mul, chebP, Nat.cast_sum]
  have hodd_eq :
      (∑ m ∈ Finset.range M,
        (-1 : ℤ_[2]) ^ (2 * M - (2 * m + 1)) * (Nat.choose (2 * M) (2 * m + 1) : ℤ_[2]) *
          f ((2 * m + 1 : ℕ) : ℤ_[2])) =
      -(∑ r ∈ Finset.range M, (chebQ k r : ℤ_[2]) * mahlerCoeff (fun x => f (2 * x + 1)) r) := by
    have h1 : ∀ m ∈ Finset.range M,
        (-1 : ℤ_[2]) ^ (2 * M - (2 * m + 1)) * (Nat.choose (2 * M) (2 * m + 1) : ℤ_[2]) *
          f ((2 * m + 1 : ℕ) : ℤ_[2]) =
        -(∑ r ∈ Finset.range M,
          ((Nat.choose (2 ^ k) (2 * m + 1) * Nat.choose m r : ℕ) : ℤ_[2]) *
            mahlerCoeff (fun x => f (2 * x + 1)) r) := by
      intro m hm
      have hmM : m < M := Finset.mem_range.mp hm
      rw [hneg_odd m (by omega), ← h2M]
      have hf : f ((2 * m + 1 : ℕ) : ℤ_[2]) =
          ∑ r ∈ Finset.range (m + 1), (Nat.choose m r : ℤ_[2]) * mahlerCoeff (fun x => f (2 * x + 1)) r := by
        simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using
          mahler_finite_interpolation (fun x : ℤ_[2] => f (2 * x + 1)) m
      have hext :
          (∑ r ∈ Finset.range (m + 1), (Nat.choose m r : ℤ_[2]) * mahlerCoeff (fun x => f (2 * x + 1)) r) =
          ∑ r ∈ Finset.range M, (Nat.choose m r : ℤ_[2]) * mahlerCoeff (fun x => f (2 * x + 1)) r := by
        refine Finset.sum_subset (Finset.range_mono (by omega)) fun r _ hnot => ?_
        have hlt : m < r := by simp only [Finset.mem_range] at hnot; omega
        rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, zero_mul]
      rw [hf, hext, neg_one_mul, neg_mul, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun r _ => ?_
      push_cast; ring
    rw [Finset.sum_congr rfl h1, Finset.sum_neg_distrib, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Finset.sum_mul, chebQ, Nat.cast_sum]
  rw [hev_eq, hodd_eq, sub_eq_add_neg]

/-! ### Exact Closed-Form Chebyshev Identities (`Polynomial ℤ`, ZERO Square Roots!) -/

private theorem poly_sum_coeff {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℤ) (r : ℕ) :
    (∑ i ∈ s, f i).coeff r = ∑ i ∈ s, (f i).coeff r :=
  map_sum (Polynomial.lcoeff ℤ r) f s

/-- Auxiliary Chebyshev polynomial `S_n(y) = ∑_{r=0}^{n/2} C(n - r, r) 2^{n - 2 r} y^r ∈ ℤ[y]`. -/
private noncomputable def chebPolyS (n : ℕ) : Polynomial ℤ :=
  ∑ r ∈ Finset.range (n / 2 + 1),
    Polynomial.C ((Nat.choose (n - r) r * 2 ^ (n - 2 * r) : ℕ) : ℤ) * Polynomial.X ^ r

private theorem chebPolyS_coeff (n r : ℕ) :
    (chebPolyS n).coeff r =
      if 2 * r ≤ n then ((Nat.choose (n - r) r * 2 ^ (n - 2 * r) : ℕ) : ℤ) else 0 := by
  unfold chebPolyS
  rw [poly_sum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  split_ifs with hle
  · rw [Finset.sum_eq_single r]
    · simp
    · intro b _ hne; simp [hne.symm]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · refine Finset.sum_eq_zero fun b hb => ?_
    have hbr : b ≠ r := by have := Finset.mem_range.mp hb; omega
    simp [hbr.symm]

private theorem chebPolyS_zero : chebPolyS 0 = 1 := by
  ext r; rw [chebPolyS_coeff, Polynomial.coeff_one]; cases r <;> simp

private theorem chebPolyS_one : chebPolyS 1 = Polynomial.C 2 := by
  ext r; rw [chebPolyS_coeff, Polynomial.coeff_C]; cases r <;> simp

private theorem chebPolyS_recurrence (n : ℕ) :
    chebPolyS (n + 2) = Polynomial.C 2 * chebPolyS (n + 1) + Polynomial.X * chebPolyS n := by
  ext r
  rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, chebPolyS_coeff, chebPolyS_coeff]
  cases r with
  | zero =>
    rw [Polynomial.coeff_X_mul_zero]
    simp only [Nat.mul_zero, Nat.zero_le, ↓reduceIte, Nat.sub_zero, Nat.choose_zero_right,
      one_mul, pow_succ', add_zero]
    push_cast; ring
  | succ r =>
    rw [Polynomial.coeff_X_mul, chebPolyS_coeff]
    by_cases h1 : 2 * (r + 1) ≤ n + 2
    · have h2 : 2 * r ≤ n := by omega
      simp only [h1, h2, ↓reduceIte]
      by_cases h3 : 2 * (r + 1) ≤ n + 1
      · simp only [h3, ↓reduceIte]
        have hch : Nat.choose (n + 2 - (r + 1)) (r + 1) =
            Nat.choose (n + 1 - (r + 1)) (r + 1) + Nat.choose (n - r) r := by
          rw [show n + 2 - (r + 1) = (n - r) + 1 by omega,
            show n + 1 - (r + 1) = n - r by omega, Nat.choose_succ_succ, add_comm]
        have hpow : 2 ^ (n + 2 - 2 * (r + 1)) = 2 * 2 ^ (n + 1 - 2 * (r + 1)) := by
          rw [← pow_succ', show n + 1 - 2 * (r + 1) + 1 = n + 2 - 2 * (r + 1) by omega]
        have hpow2 : n - 2 * r = n + 2 - 2 * (r + 1) := by omega
        rw [hch, hpow2, add_mul, hpow]
        push_cast; ring
      · simp only [h3, ↓reduceIte, mul_zero, zero_add]
        have hne : n = 2 * r := by omega
        rw [hne]
        have h1' : 2 * r + 2 - (r + 1) = r + 1 := by omega
        have h2' : 2 * r - r = r := by omega
        have h3' : 2 * r + 2 - 2 * (r + 1) = 0 := by omega
        have h4' : 2 * r - 2 * r = 0 := by omega
        rw [h1', h2', h3', h4', Nat.choose_self, Nat.choose_self]
    · have h2 : ¬ 2 * r ≤ n := by omega
      have h3 : ¬ 2 * (r + 1) ≤ n + 1 := by omega
      simp [h1, h2, h3]

private theorem chebPolyS_comp_sq_sub_one (n : ℕ) :
    (2 * Polynomial.X : Polynomial ℤ) * (chebPolyS n).comp (Polynomial.X ^ 2 - 1) =
      (1 + Polynomial.X) ^ (n + 1) - (1 - Polynomial.X) ^ (n + 1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 =>
      rw [chebPolyS_zero, Polynomial.one_comp]; ring
    | 1 =>
      rw [chebPolyS_one, Polynomial.C_comp]; norm_num; ring
    | n + 2 =>
      rw [chebPolyS_recurrence, Polynomial.add_comp, Polynomial.mul_comp, Polynomial.mul_comp,
        Polynomial.C_comp, Polynomial.X_comp]
      have ih1 := ih (n + 1) (by omega)
      have ih0 := ih n (by omega)
      have hC2 : Polynomial.C (2 : ℤ) = (2 : Polynomial ℤ) := rfl
      rw [hC2]
      calc (2 * Polynomial.X) *
            (2 * (chebPolyS (n + 1)).comp (Polynomial.X ^ 2 - 1) +
              (Polynomial.X ^ 2 - 1) * (chebPolyS n).comp (Polynomial.X ^ 2 - 1))
          = 2 * ((2 * Polynomial.X) * (chebPolyS (n + 1)).comp (Polynomial.X ^ 2 - 1)) +
            (Polynomial.X ^ 2 - 1) * ((2 * Polynomial.X) * (chebPolyS n).comp (Polynomial.X ^ 2 - 1)) := by ring
        _ = 2 * ((1 + Polynomial.X) ^ (n + 2) - (1 - Polynomial.X) ^ (n + 2)) +
            (Polynomial.X ^ 2 - 1) * ((1 + Polynomial.X) ^ (n + 1) - (1 - Polynomial.X) ^ (n + 1)) := by
            rw [ih1, ih0]
        _ = (1 + Polynomial.X) ^ (n + 3) - (1 - Polynomial.X) ^ (n + 3) := by ring

private theorem poly_eq_of_comp_sq_sub_one_eq {P Q : Polynomial ℤ}
    (h : P.comp (Polynomial.X ^ 2 - 1) = Q.comp (Polynomial.X ^ 2 - 1)) : P = Q := by
  by_contra hne
  have hsub : (P - Q).comp (Polynomial.X ^ 2 - 1) = 0 := by
    rw [Polynomial.sub_comp, h, sub_self]
  have hR0 : P - Q ≠ 0 := sub_ne_zero.mpr hne
  have hdeg_q : (Polynomial.X ^ 2 - 1 : Polynomial ℤ).natDegree = 2 := by
    have h1 : ((Polynomial.X ^ 2 : Polynomial ℤ)).natDegree = 2 := Polynomial.natDegree_X_pow 2
    have h2 : (1 : Polynomial ℤ).natDegree = 0 := Polynomial.natDegree_one
    rw [sub_eq_add_neg, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · exact h1
    · rw [Polynomial.natDegree_neg, h2, h1]; decide
  have hlc : (Polynomial.X ^ 2 - 1 : Polynomial ℤ).leadingCoeff = 1 := by
    rw [Polynomial.leadingCoeff, hdeg_q, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
      Polynomial.coeff_one]
    simp
  have hmon : (Polynomial.X ^ 2 - 1 : Polynomial ℤ).Monic := hlc
  have hcomp_ne : (P - Q).comp (Polynomial.X ^ 2 - 1) ≠ 0 := by
    intro hc
    have heval : ∀ t : ℤ, (P - Q).eval (t ^ 2 - 1) = 0 := fun t => by
      have := congrArg (Polynomial.eval t) hc
      simpa [Polynomial.eval_comp] using this
    -- `P - Q` has infinitely many roots `t^2 - 1` (`t = 0, 1, 2, ...`), impossible for nonzero `P - Q`!
    let S : Finset ℤ := (Finset.range ((P - Q).natDegree + 1)).image (fun n : ℕ => (n : ℤ) ^ 2 - 1)
    have hinj : Set.InjOn (fun n : ℕ => (n : ℤ) ^ 2 - 1) (Finset.range ((P - Q).natDegree + 1)) := by
      intro a _ b _ hab
      have hsq : (a : ℤ) ^ 2 = (b : ℤ) ^ 2 := by linarith
      have hsqN : a ^ 2 = b ^ 2 := by exact_mod_cast hsq
      nlinarith
    have hcard : S.card = (P - Q).natDegree + 1 := by
      dsimp only [S]
      rw [Finset.card_image_of_injOn hinj, Finset.card_range]
    have hsub_roots : S ⊆ (P - Q).roots.toFinset := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨n, _, rfl⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hR0]
      exact heval (n : ℤ)
    have hle1 : S.card ≤ (P - Q).roots.toFinset.card := Finset.card_le_card hsub_roots
    have hle2 : (P - Q).roots.toFinset.card ≤ (P - Q).roots.card := Multiset.toFinset_card_le _
    have hle3 : (P - Q).roots.card ≤ (P - Q).natDegree := Polynomial.card_roots' (P - Q)
    omega
  exact hcomp_ne hsub

private theorem poly_bin_coeff_helper (N : ℕ) :
    ((1 + Polynomial.X : Polynomial ℤ) ^ N + (1 - Polynomial.X : Polynomial ℤ) ^ N) =
      2 * ∑ m ∈ Finset.range (N / 2 + 1), Polynomial.C (Nat.choose N (2 * m) : ℤ) * (Polynomial.X ^ 2) ^ m ∧
    ((1 + Polynomial.X : Polynomial ℤ) ^ N - (1 - Polynomial.X : Polynomial ℤ) ^ N) =
      2 * Polynomial.X *
        ∑ m ∈ Finset.range ((N + 1) / 2), Polynomial.C (Nat.choose N (2 * m + 1) : ℤ) * (Polynomial.X ^ 2) ^ m := by
  have hcoeff_plus : ∀ r : ℕ, ((1 + Polynomial.X : Polynomial ℤ) ^ N).coeff r = (Nat.choose N r : ℤ) := by
    intro r
    rw [add_pow, poly_sum_coeff]
    by_cases hr : r ≤ N
    · rw [Finset.sum_eq_single (N - r)]
      · rw [one_pow, one_mul, show N - (N - r) = r by omega, mul_comm,
          ← Polynomial.C_eq_natCast, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        simp [Nat.choose_symm hr]
      · intro j hj hne
        have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [one_pow, one_mul, mul_comm, ← Polynomial.C_eq_natCast, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_pow]
        simp [show r ≠ N - j by omega]
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
      refine Finset.sum_eq_zero fun j hj => ?_
      have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [one_pow, one_mul, mul_comm, ← Polynomial.C_eq_natCast, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow]
      simp [show r ≠ N - j by omega]
  have hcoeff_minus : ∀ r : ℕ,
      ((1 - Polynomial.X : Polynomial ℤ) ^ N).coeff r = (-1 : ℤ) ^ r * (Nat.choose N r : ℤ) := by
    intro r
    rw [sub_eq_add_neg, add_pow, poly_sum_coeff]
    by_cases hr : r ≤ N
    · rw [Finset.sum_eq_single (N - r)]
      · rw [one_pow, one_mul, show N - (N - r) = r by omega, neg_eq_neg_one_mul, mul_pow,
          show (-1 : Polynomial ℤ) ^ r * Polynomial.X ^ r * (Nat.choose N (N - r) : Polynomial ℤ) =
            Polynomial.C ((-1 : ℤ) ^ r * (Nat.choose N (N - r) : ℤ)) * Polynomial.X ^ r by
            simp only [map_mul, map_pow, map_neg, map_one, Polynomial.C_eq_natCast]; ring,
          Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        simp [Nat.choose_symm hr]
      · intro j hj hne
        have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [one_pow, one_mul, neg_eq_neg_one_mul, mul_pow,
          show (-1 : Polynomial ℤ) ^ (N - j) * Polynomial.X ^ (N - j) * (Nat.choose N j : Polynomial ℤ) =
            Polynomial.C ((-1 : ℤ) ^ (N - j) * (Nat.choose N j : ℤ)) * Polynomial.X ^ (N - j) by
            simp only [map_mul, map_pow, map_neg, map_one, Polynomial.C_eq_natCast]; ring,
          Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        simp [show r ≠ N - j by omega]
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]
      refine Finset.sum_eq_zero fun j hj => ?_
      have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [one_pow, one_mul, neg_eq_neg_one_mul, mul_pow,
        show (-1 : Polynomial ℤ) ^ (N - j) * Polynomial.X ^ (N - j) * (Nat.choose N j : Polynomial ℤ) =
          Polynomial.C ((-1 : ℤ) ^ (N - j) * (Nat.choose N j : ℤ)) * Polynomial.X ^ (N - j) by
          simp only [map_mul, map_pow, map_neg, map_one, Polynomial.C_eq_natCast]; ring,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      simp [show r ≠ N - j by omega]
  constructor
  · ext r
    rw [Polynomial.coeff_add, hcoeff_plus, hcoeff_minus,
      show (2 : Polynomial ℤ) = Polynomial.C 2 from rfl, Polynomial.coeff_C_mul,
      poly_sum_coeff]
    simp_rw [← pow_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
    by_cases hr : r % 2 = 0
    · obtain ⟨m, rfl⟩ : ∃ m, r = 2 * m := ⟨r / 2, by omega⟩
      have hneg1 : (-1 : ℤ) ^ (2 * m) = 1 := by rw [pow_mul]; norm_num
      rw [hneg1, one_mul]
      by_cases hm : m ≤ N / 2
      · rw [Finset.sum_eq_single m]
        · simp; ring
        · intro b _ hne; simp [show 2 * m ≠ 2 * b by omega]
        · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
      · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, add_zero]
        symm
        rw [mul_eq_zero]
        right
        refine Finset.sum_eq_zero fun b hb => ?_
        have hlt : b < N / 2 + 1 := Finset.mem_range.mp hb
        simp [show 2 * m ≠ 2 * b by omega]
    · obtain ⟨m, rfl⟩ : ∃ m, r = 2 * m + 1 := ⟨r / 2, by omega⟩
      have hneg1 : (-1 : ℤ) ^ (2 * m + 1) = -1 := by rw [pow_add, pow_mul, pow_one]; norm_num
      rw [hneg1, neg_one_mul, add_neg_cancel]
      symm; rw [mul_eq_zero]; right
      refine Finset.sum_eq_zero fun b _ => ?_
      simp [show 2 * m + 1 ≠ 2 * b by omega]
  · ext r
    rw [Polynomial.coeff_sub, hcoeff_plus, hcoeff_minus, mul_assoc,
      show (2 : Polynomial ℤ) = Polynomial.C 2 from rfl, Polynomial.coeff_C_mul]
    cases r with
    | zero => rw [Polynomial.coeff_X_mul_zero]; simp
    | succ r =>
      rw [Polynomial.coeff_X_mul, poly_sum_coeff]
      simp_rw [← pow_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
      by_cases hr : r % 2 = 0
      · obtain ⟨m, rfl⟩ : ∃ m, r = 2 * m := ⟨r / 2, by omega⟩
        have hneg1 : (-1 : ℤ) ^ (2 * m + 1) = -1 := by rw [pow_add, pow_mul, pow_one]; norm_num
        rw [hneg1, neg_one_mul, sub_neg_eq_add]
        by_cases hm : m < (N + 1) / 2
        · rw [Finset.sum_eq_single m]
          · simp; ring
          · intro b _ hne; simp [show 2 * m ≠ 2 * b by omega]
          · intro hnot; exact absurd (Finset.mem_range.mpr hm) hnot
        · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, add_zero]
          symm; rw [mul_eq_zero]; right
          refine Finset.sum_eq_zero fun b hb => ?_
          have hlt := Finset.mem_range.mp hb
          simp [show 2 * m ≠ 2 * b by omega]
      · obtain ⟨m, rfl⟩ : ∃ m, r = 2 * m + 1 := ⟨r / 2, by omega⟩
        have hneg1 : (-1 : ℤ) ^ (2 * m + 1 + 1) = 1 := by
          rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega, pow_mul]; norm_num
        rw [hneg1, one_mul, sub_self]
        symm; rw [mul_eq_zero]; right
        refine Finset.sum_eq_zero fun b _ => ?_
        simp [show 2 * m + 1 ≠ 2 * b by omega]

/-- **Exact Closed-Form Chebyshev Coefficients (`[BQ2]` Step 2a)**:
for ALL `k ≥ 1`:
1. `chebQ k r = C(2^k - 1 - r, r) * 2^(2^k - 2 r - 1)` for ALL `r < 2^(k - 1)`,
2. `chebP k 0 = 2^(2^k - 1)` and `chebQ k 0 = 2^(2^k - 1)`,
3. `chebP k r = chebQ k r + C(2^k - 1 - r, r - 1) * 2^(2^k - 2 r)` for ALL `1 ≤ r ≤ 2^(k - 1)`,
4. `chebP k (2^(k - 1)) = 1`! -/
theorem chebP_and_chebQ_closed_form {k : ℕ} (hk : 1 ≤ k) :
    (∀ r : ℕ, r < 2 ^ (k - 1) →
      chebQ k r = Nat.choose (2 ^ k - 1 - r) r * 2 ^ (2 ^ k - 2 * r - 1)) ∧
    chebP k 0 = 2 ^ (2 ^ k - 1) ∧
    chebQ k 0 = 2 ^ (2 ^ k - 1) ∧
    (∀ r : ℕ, 1 ≤ r → r ≤ 2 ^ (k - 1) →
      chebP k r = chebQ k r + Nat.choose (2 ^ k - 1 - r) (r - 1) * 2 ^ (2 ^ k - 2 * r)) ∧
    chebP k (2 ^ (k - 1)) = 1 := by
  set N : ℕ := 2 ^ k
  set M : ℕ := 2 ^ (k - 1)
  have hN2 : N = 2 * M := by dsimp only [N, M]; rw [← pow_succ', Nat.sub_add_cancel hk]
  have hM1 : 1 ≤ M := Nat.one_le_pow (k - 1) 2 (by decide)
  have hN_ge2 : 2 ≤ N := by omega
  let polyQ : Polynomial ℤ :=
    ∑ m ∈ Finset.range M, Polynomial.C (Nat.choose N (2 * m + 1) : ℤ) * (1 + Polynomial.X) ^ m
  let polyP : Polynomial ℤ :=
    ∑ m ∈ Finset.range (M + 1), Polynomial.C (Nat.choose N (2 * m) : ℤ) * (1 + Polynomial.X) ^ m
  have hQ_coeff : ∀ r : ℕ, polyQ.coeff r = (chebQ k r : ℤ) := fun r => by
    dsimp only [polyQ]
    rw [poly_sum_coeff, chebQ, Nat.cast_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Polynomial.coeff_C_mul]
    have hbin : ((1 + Polynomial.X : Polynomial ℤ) ^ m).coeff r = (Nat.choose m r : ℤ) := by
      rw [add_pow, poly_sum_coeff]
      by_cases hr : r ≤ m
      · rw [Finset.sum_eq_single (m - r)]
        · rw [one_pow, one_mul, show m - (m - r) = r by omega, mul_comm,
            ← Polynomial.C_eq_natCast, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
          simp [Nat.choose_symm hr]
        · intro j hj hne
          have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          rw [one_pow, one_mul, mul_comm, ← Polynomial.C_eq_natCast, Polynomial.coeff_C_mul,
            Polynomial.coeff_X_pow]
          simp [show r ≠ m - j by omega]
        · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
      · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
        refine Finset.sum_eq_zero fun j hj => ?_
        have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [one_pow, one_mul, mul_comm, ← Polynomial.C_eq_natCast, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_pow]
        simp [show r ≠ m - j by omega]
    rw [hbin, Nat.cast_mul]
  have hP_coeff : ∀ r : ℕ, polyP.coeff r = (chebP k r : ℤ) := fun r => by
    dsimp only [polyP]
    rw [poly_sum_coeff, chebP, Nat.cast_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Polynomial.coeff_C_mul]
    have hbin : ((1 + Polynomial.X : Polynomial ℤ) ^ m).coeff r = (Nat.choose m r : ℤ) := by
      rw [add_pow, poly_sum_coeff]
      by_cases hr : r ≤ m
      · rw [Finset.sum_eq_single (m - r)]
        · rw [one_pow, one_mul, show m - (m - r) = r by omega, mul_comm,
            ← Polynomial.C_eq_natCast, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
          simp [Nat.choose_symm hr]
        · intro j hj hne
          have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          rw [one_pow, one_mul, mul_comm, ← Polynomial.C_eq_natCast, Polynomial.coeff_C_mul,
            Polynomial.coeff_X_pow]
          simp [show r ≠ m - j by omega]
        · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
      · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
        refine Finset.sum_eq_zero fun j hj => ?_
        have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [one_pow, one_mul, mul_comm, ← Polynomial.C_eq_natCast, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_pow]
        simp [show r ≠ m - j by omega]
    rw [hbin, Nat.cast_mul]
  -- Prove `polyQ = chebPolyS (N - 1)` and `polyP = chebPolyS (N - 1) + X * chebPolyS (N - 2)`.
  have hcomp_one_add : (1 + Polynomial.X : Polynomial ℤ).comp (Polynomial.X ^ 2 - 1) = Polynomial.X ^ 2 := by
    rw [Polynomial.add_comp, Polynomial.one_comp, Polynomial.X_comp]; ring
  have hQ_comp : polyQ.comp (Polynomial.X ^ 2 - 1) =
      ∑ m ∈ Finset.range M, Polynomial.C (Nat.choose N (2 * m + 1) : ℤ) * (Polynomial.X ^ 2) ^ m := by
    dsimp only [polyQ]
    rw [Polynomial.sum_comp]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, hcomp_one_add]
  have hP_comp : polyP.comp (Polynomial.X ^ 2 - 1) =
      ∑ m ∈ Finset.range (M + 1), Polynomial.C (Nat.choose N (2 * m) : ℤ) * (Polynomial.X ^ 2) ^ m := by
    dsimp only [polyP]
    rw [Polynomial.sum_comp]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, hcomp_one_add]
  have h2X_ne : (2 * Polynomial.X : Polynomial ℤ) ≠ 0 := by
    intro h0
    have := congrArg (fun p : Polynomial ℤ => p.coeff 1) h0
    simp at this
  have hQ_eq : polyQ = chebPolyS (N - 1) := by
    apply poly_eq_of_comp_sq_sub_one_eq
    apply mul_left_cancel₀ h2X_ne
    rw [hQ_comp, chebPolyS_comp_sq_sub_one (N - 1), Nat.sub_add_cancel (by omega : 1 ≤ N)]
    have hbin2 := (poly_bin_coeff_helper N).2
    rw [show (N + 1) / 2 = M by omega] at hbin2
    exact hbin2.symm
  have hP_eq : polyP = chebPolyS (N - 1) + Polynomial.X * chebPolyS (N - 2) := by
    apply poly_eq_of_comp_sq_sub_one_eq
    apply mul_left_cancel₀ h2X_ne
    rw [hP_comp, Polynomial.add_comp, Polynomial.mul_comp, Polynomial.X_comp]
    have hS1 := chebPolyS_comp_sq_sub_one (N - 1)
    have hS2 := chebPolyS_comp_sq_sub_one (N - 2)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ N)] at hS1
    rw [show N - 2 + 1 = N - 1 by omega] at hS2
    have hbin1 := (poly_bin_coeff_helper N).1
    rw [show N / 2 = M by omega] at hbin1
    have hLHS : (2 * Polynomial.X) *
        ∑ m ∈ Finset.range (M + 1), Polynomial.C (Nat.choose N (2 * m) : ℤ) * (Polynomial.X ^ 2) ^ m =
        Polynomial.X * ((1 + Polynomial.X) ^ N + (1 - Polynomial.X) ^ N) := by
      rw [hbin1]; ring
    have hRHS : (2 * Polynomial.X) *
        ((chebPolyS (N - 1)).comp (Polynomial.X ^ 2 - 1) +
          (Polynomial.X ^ 2 - 1) * (chebPolyS (N - 2)).comp (Polynomial.X ^ 2 - 1)) =
        ((1 + Polynomial.X) ^ N - (1 - Polynomial.X) ^ N) +
          (Polynomial.X ^ 2 - 1) * ((1 + Polynomial.X) ^ (N - 1) - (1 - Polynomial.X) ^ (N - 1)) := by
      rw [mul_add, hS1, show (2 * Polynomial.X) * ((Polynomial.X ^ 2 - 1) *
          (chebPolyS (N - 2)).comp (Polynomial.X ^ 2 - 1)) =
          (Polynomial.X ^ 2 - 1) * ((2 * Polynomial.X) * (chebPolyS (N - 2)).comp (Polynomial.X ^ 2 - 1)) by ring,
        hS2]
    rw [hLHS, hRHS]
    have hpow_p : (1 + Polynomial.X : Polynomial ℤ) ^ N =
        (1 + Polynomial.X) ^ (N - 1) * (1 + Polynomial.X) := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    have hpow_m : (1 - Polynomial.X : Polynomial ℤ) ^ N =
        (1 - Polynomial.X) ^ (N - 1) * (1 - Polynomial.X) := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    rw [hpow_p, hpow_m]
    ring
  have hQ_cf : ∀ r : ℕ, r < M →
      chebQ k r = Nat.choose (N - 1 - r) r * 2 ^ (N - 2 * r - 1) := fun r hr => by
    have hc := congrArg (fun p : Polynomial ℤ => p.coeff r) hQ_eq
    rw [hQ_coeff, chebPolyS_coeff] at hc
    have hle : 2 * r ≤ N - 1 := by omega
    simp only [hle, ↓reduceIte] at hc
    rw [show N - 1 - 2 * r = N - 2 * r - 1 by omega] at hc
    exact_mod_cast hc
  have hQ0 : chebQ k 0 = 2 ^ (N - 1) := by
    have h := hQ_cf 0 (by omega)
    simpa using h
  have hP0 : chebP k 0 = 2 ^ (N - 1) := by
    have hc := congrArg (fun p : Polynomial ℤ => p.coeff 0) hP_eq
    rw [hP_coeff, Polynomial.coeff_add, Polynomial.coeff_X_mul_zero, add_zero, ← hQ_eq, hQ_coeff, hQ0] at hc
    exact_mod_cast hc
  have hP_sub : ∀ r : ℕ, 1 ≤ r → r ≤ M →
      chebP k r = chebQ k r + Nat.choose (N - 1 - r) (r - 1) * 2 ^ (N - 2 * r) := fun r hr1 hrM => by
    have hc := congrArg (fun p : Polynomial ℤ => p.coeff r) hP_eq
    rw [hP_coeff, Polynomial.coeff_add, ← hQ_eq, hQ_coeff] at hc
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    rw [Polynomial.coeff_X_mul, chebPolyS_coeff] at hc
    have hle : 2 * r' ≤ N - 2 := by omega
    simp only [hle, ↓reduceIte] at hc
    rw [show N - 2 - r' = N - 1 - (r' + 1) by omega,
      show N - 2 - 2 * r' = N - 2 * (r' + 1) by omega] at hc
    simp only [Nat.add_sub_cancel]
    exact_mod_cast hc
  have hPM : chebP k M = 1 := by
    have hqM : chebQ k M = 0 := by
      unfold chebQ
      refine Finset.sum_eq_zero fun m hm => ?_
      have hlt : m < M := Finset.mem_range.mp hm
      rw [Nat.choose_eq_zero_of_lt hlt, mul_zero]
    have h := hP_sub M hM1 le_rfl
    rw [hqM, zero_add, show N - 1 - M = M - 1 by omega, show N - 2 * M = 0 by omega,
      Nat.choose_self, pow_zero, mul_one] at h
    exact h
  exact ⟨hQ_cf, hP0, hQ0, hP_sub, hPM⟩

/-- **Exact Legendre Valuation of `chebQ k r` and `chebP k r - chebQ k r` (`[BQ2]` Step 2b)**:
for ALL `k ≥ 2` and ALL `1 ≤ r < 2^(k - 1)`, letting `t := 2^(k - 1) - r` (`1 ≤ t < 2^(k - 1)`):
1. `multiplicity 2 (chebQ k r) = k + 2 * t - 2 - binPopcount (t - 1)`,
2. `multiplicity 2 (chebP k r - chebQ k r) = k + 2 * t - 2 - binPopcount (t - 1)`,
3. `k ≤ k + 2 * t - 2 - binPopcount (t - 1)`,
4. `(2 : ℤ_[2]) ^ k ∣ (chebQ k r : ℤ_[2])` AND `(2 : ℤ_[2]) ^ k ∣ (chebP k r : ℤ_[2])`! -/
theorem chebQ_and_diff_multiplicity {k r : ℕ} (hk : 2 ≤ k) (hr1 : 1 ≤ r) (hrM : r < 2 ^ (k - 1)) :
    let t := 2 ^ (k - 1) - r
    multiplicity 2 (chebQ k r) = k + 2 * t - 2 - binPopcount (t - 1) ∧
    multiplicity 2 (chebP k r - chebQ k r) = k + 2 * t - 2 - binPopcount (t - 1) ∧
    k ≤ k + 2 * t - 2 - binPopcount (t - 1) ∧
    (2 : ℤ_[2]) ^ k ∣ (chebQ k r : ℤ_[2]) ∧
    (2 : ℤ_[2]) ^ k ∣ (chebP k r : ℤ_[2]) := by
  intro t
  set M : ℕ := 2 ^ (k - 1)
  have h2M : 2 ^ k = 2 * M := by dsimp only [M]; rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have ht1 : 1 ≤ t := by omega
  have htM : t < M := by omega
  have hcf := chebP_and_chebQ_closed_form (by omega : 1 ≤ k)
  have hQeq : chebQ k r = Nat.choose (M + t - 1) r * 2 ^ (2 * t - 1) := by
    rw [hcf.1 r hrM]
    congr 1
    · congr 1; omega
    · congr 1; omega
  have hDeq : chebP k r - chebQ k r = Nat.choose (M + t - 1) (r - 1) * 2 ^ (2 * t) := by
    rw [hcf.2.2.2.1 r hr1 hrM.le, Nat.add_sub_cancel_left]
    congr 1
    · congr 1; omega
    · congr 1; omega
  have hkum := kummer_two_choose (n := M + t - 1) (r := r) (by omega)
  have hpop1 : binPopcount (M + t - 1) = binPopcount (t - 1) + 1 := by
    rw [show M + t - 1 = (t - 1) + 2 ^ (k - 1) by omega]
    exact binPopcount_add_two_pow (by omega : t - 1 < 2 ^ (k - 1))
  have hpop2 : binPopcount r + binPopcount (t - 1) = k - 1 := by
    have hcomp := binPopcount_two_pow_sub_one_sub (k := k - 1) (m := t - 1) (by omega)
    rw [show 2 ^ (k - 1) - 1 - (t - 1) = r by omega] at hcomp
    exact hcomp
  have hpop3 : binPopcount (M + t - 1 - r) = binPopcount (t - 1) + 1 := by
    rw [show M + t - 1 - r = 2 * (t - 1) + 1 by omega]
    exact binPopcount_two_mul_add_one (t - 1)
  have hm_ch1 : multiplicity 2 (Nat.choose (M + t - 1) r) = k - 1 - binPopcount (t - 1) := by
    omega
  have hne_ch1 : Nat.choose (M + t - 1) r ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have hne_ch2 : Nat.choose (M + t - 1) (r - 1) ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have hmQ : multiplicity 2 (chebQ k r) = k + 2 * t - 2 - binPopcount (t - 1) := by
    rw [hQeq, multiplicity_two_mul hne_ch1 (by positivity), multiplicity_two_pow, hm_ch1]
    have hpop_le : binPopcount (t - 1) ≤ k - 1 := by omega
    omega
  have hrel_ch : r * Nat.choose (M + t - 1) r = (2 * t) * Nat.choose (M + t - 1) (r - 1) := by
    have h := Nat.choose_succ_right_eq (M + t - 1) (r - 1)
    rw [Nat.sub_add_cancel hr1, show M + t - 1 - (r - 1) = 2 * t by omega] at h
    linarith
  have hm_rel := congrArg (multiplicity 2) hrel_ch
  rw [multiplicity_two_mul (by omega) hne_ch1,
    multiplicity_two_mul (by omega) hne_ch2,
    multiplicity_two_mul (by decide : 2 ≠ 0) (by omega : t ≠ 0),
    show multiplicity 2 2 = 1 from by simp] at hm_rel
  have hm_r_eq_t : multiplicity 2 r = multiplicity 2 t := by
    have h := multiplicity_two_pow_sub (m := k - 1) (k := t) ht1 htM
    rwa [show 2 ^ (k - 1) - t = r by omega] at h
  have hm_ch2 : multiplicity 2 (Nat.choose (M + t - 1) (r - 1)) = k - 1 - binPopcount (t - 1) - 1 := by
    omega
  have hpop_le_k1 : binPopcount (t - 1) ≤ k - 1 := by omega
  have hpos_ch1 : 1 ≤ k - 1 - binPopcount (t - 1) := by omega
  have hmD : multiplicity 2 (chebP k r - chebQ k r) = k + 2 * t - 2 - binPopcount (t - 1) := by
    rw [hDeq, multiplicity_two_mul hne_ch2 (by positivity), multiplicity_two_pow, hm_ch2]
    omega
  have hge_k : k ≤ k + 2 * t - 2 - binPopcount (t - 1) := by
    have hle := binPopcount_le (t - 1)
    omega
  have hdQ : (2 : ℤ_[2]) ^ k ∣ (chebQ k r : ℤ_[2]) := by
    have hneQ : chebQ k r ≠ 0 := by rw [hQeq]; exact Nat.mul_ne_zero hne_ch1 (by positivity)
    exact (p_pow_dvd_natCast_iff (p := 2) k (chebQ k r)).mpr
      ((multiplicity_dvd_iff_le hneQ).mpr (by omega))
  have hdD : (2 : ℤ_[2]) ^ k ∣ ((chebP k r - chebQ k r : ℕ) : ℤ_[2]) := by
    have hneD : chebP k r - chebQ k r ≠ 0 := by rw [hDeq]; exact Nat.mul_ne_zero hne_ch2 (by positivity)
    exact (p_pow_dvd_natCast_iff (p := 2) k (chebP k r - chebQ k r)).mpr
      ((multiplicity_dvd_iff_le hneD).mpr (by omega))
  have hdP : (2 : ℤ_[2]) ^ k ∣ (chebP k r : ℤ_[2]) := by
    have hlePQ : chebQ k r ≤ chebP k r := by
      rw [hcf.2.2.2.1 r hr1 hrM.le]; exact Nat.le_add_right _ _
    have hadd : (chebP k r : ℤ_[2]) = (chebQ k r : ℤ_[2]) + ((chebP k r - chebQ k r : ℕ) : ℤ_[2]) := by
      rw [← Nat.cast_add, Nat.add_sub_cancel' hlePQ]
    rw [hadd]
    exact dvd_add hdQ hdD
  exact ⟨hmQ, hmD, hge_k, hdQ, hdP⟩

/-! ### Steps 3 & 4: Base Case `k = 2`, `a_{2^k} ≡ 2 a_{2^{k-1}} (mod 2^{k+2+d})`, & All-`k` Exact Norms -/

/-- `a_2(Φ_{a,b}^{-1}) = 0` IDENTICALLY for ALL odd `a, b : ℤ`! -/
theorem mahlerCoeff_affPsi_two {a b : ℤ} (ha : Odd a) (hb : Odd b) :
    mahlerCoeff (affPsi a b ha hb) 2 = 0 := by
  rw [mahlerCoeff_two, affPsi_zero ha hb]
  have h2 : affPsi a b ha hb 2 = 2 * affPsi a b ha hb 1 := by
    simpa only [mul_one] using affPsi_two_mul ha hb 1
  rw [h2]; ring

/-- `a_2(Φ_{a,b}) = 0` IDENTICALLY for ALL odd `a, b : ℤ`! -/
theorem mahlerCoeff_affPhi_two {a b : ℤ} (ha : Odd a) (hb : Odd b) :
    mahlerCoeff (affPhi a b ha hb) 2 = 0 := by
  rw [mahlerCoeff_two, affPhi_zero ha hb]
  have h2 : affPhi a b ha hb 2 = 2 * affPhi a b ha hb 1 := by
    have hstep := affPhi_step_even ha hb (x := 2) (dvd_refl 2)
    have hT2 : affStep2 a b ha hb 2 = 1 := by
      apply mul_left_cancel₀ two_ne_zero_padic
      rw [affStep2_even ha hb (dvd_refl 2), mul_one]
    rw [hT2] at hstep; exact hstep
  rw [h2]; ring

/-- **Exact Dyadic Induction Identity for `Φ_{a,b}^{-1}` (`[BQ2]` Steps 3–4)**:
for ALL odd `a ≠ 1`, odd `b : ℤ`, letting `d := multiplicity 2 (a - 1).natAbs`:
1. `a^2 * a_4(Φ_{a,b}^{-1}) = -8 * b * (a - 1)` (hence exact `v_2(a_4) = 3 + d`),
2. For ALL `k ≥ 3`: `2^(k + 2 + d) ∣ (a_{2^k}(Φ_{a,b}^{-1}) - 2 * a_{2^(k-1)}(Φ_{a,b}^{-1}))`! -/
theorem mahlerCoeff_affPsi_two_pow_step {a b : ℤ} (ha : Odd a) (hb : Odd b) (ha1 : a ≠ 1) :
    let d := multiplicity 2 (a - 1).natAbs
    (a : ℤ_[2]) ^ 2 * mahlerCoeff (affPsi a b ha hb) 4 = -8 * (b : ℤ_[2]) * ((a - 1 : ℤ) : ℤ_[2]) ∧
    (∀ k : ℕ, 3 ≤ k →
      (2 : ℤ_[2]) ^ (k + 2 + d) ∣
        (mahlerCoeff (affPsi a b ha hb) (2 ^ k) - 2 * mahlerCoeff (affPsi a b ha hb) (2 ^ (k - 1)))) := by
  intro d
  set ψ := affPsi a b ha hb
  have ha_unit : IsUnit (a : ℤ_[2]) := isUnit_intCast_of_coprime_p (p := 2) (odd_int_coprime_two ha)
  have hlin := affPhi_and_affPsi_mod_pow_linearity ha hb ha1
  have ha_r_ev : ∀ r : ℕ, mahlerCoeff (fun m => ψ (2 * m)) r = 2 * mahlerCoeff ψ r := fun r => by
    have heq : (fun m : ℤ_[2] => ψ (2 * m)) = fun m : ℤ_[2] => 2 * ψ m :=
      funext (affPsi_two_mul ha hb)
    rw [heq, mahlerCoeff_const_mul]
  have ha_r_od_ge1 : ∀ r : ℕ, 1 ≤ r →
      (a : ℤ_[2]) * mahlerCoeff (fun m => ψ (2 * m + 1)) r = 2 * mahlerCoeff ψ r := fun r hr => by
    have heq : (fun m : ℤ_[2] => (a : ℤ_[2]) * ψ (2 * m + 1)) =
        fun m : ℤ_[2] => 2 * ψ m - (b : ℤ_[2]) := by
      funext m; linear_combination affPsi_two_mul_add_one ha hb m
    rw [← mahlerCoeff_const_mul (a : ℤ_[2]), heq, mahlerCoeff_sub, mahlerCoeff_const_mul,
      mahlerCoeff_const (b : ℤ_[2]) hr, sub_zero]
  have hψ0 : ψ 0 = 0 := affPsi_zero ha hb
  have ha1_psi : (a : ℤ_[2]) * mahlerCoeff ψ 1 = -(b : ℤ_[2]) := by
    rw [mahlerCoeff_one, hψ0, sub_zero]
    have h0 := affPsi_two_mul_add_one ha hb 0
    rw [mul_zero, zero_add, affPsi_zero ha hb, mul_zero] at h0
    change (a : ℤ_[2]) * ψ 1 + (b : ℤ_[2]) = 0 at h0
    linear_combination h0
  have ha0_od : (a : ℤ_[2]) * mahlerCoeff (fun m => ψ (2 * m + 1)) 0 = -(b : ℤ_[2]) := by
    rw [mahlerCoeff_zero, mul_zero, zero_add]
    simpa [mahlerCoeff_one, hψ0] using ha1_psi
  -- Master exact identity for `a^2 * (a_{2^k}(ψ) - 2 a_{2^{k-1}}(ψ))` (`k ≥ 2`):
  have hmaster : ∀ k : ℕ, 2 ≤ k →
      (a : ℤ_[2]) ^ 2 * (mahlerCoeff ψ (2 ^ k) - 2 * mahlerCoeff ψ (2 ^ (k - 1))) =
        -((b : ℤ_[2]) * ((a - 1 : ℤ) : ℤ_[2]) * ((2 ^ k - 2 : ℕ) : ℤ_[2]) * (2 : ℤ_[2]) ^ (2 ^ k - 2)) +
        ∑ r ∈ Finset.Ico 2 (2 ^ (k - 1)),
          2 * (a : ℤ_[2]) * ((a : ℤ_[2]) * (chebP k r : ℤ_[2]) - (chebQ k r : ℤ_[2])) * mahlerCoeff ψ r := by
    intro k hk
    set M : ℕ := 2 ^ (k - 1)
    have hM2 : 2 ≤ M := by
      have : 2 ^ 1 ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      simpa using this
    have h2M : 2 ^ k = 2 * M := by dsimp only [M]; rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    have hcf := chebP_and_chebQ_closed_form (by omega : 1 ≤ k)
    have hsplit := mahlerCoeff_two_pow_dyadic_split ψ (by omega : 1 ≤ k)
    -- Multiply `hsplit` by `a^2` and rewrite every term using `ha_r_ev`, `ha_r_od_ge1`, `ha0_od`, `ha1_psi`.
    have hP_split :
        ∑ r ∈ Finset.range (M + 1), (chebP k r : ℤ_[2]) * mahlerCoeff (fun m => ψ (2 * m)) r =
        (chebP k 0 : ℤ_[2]) * (2 * mahlerCoeff ψ 0) +
        (chebP k 1 : ℤ_[2]) * (2 * mahlerCoeff ψ 1) +
        (∑ r ∈ Finset.Ico 2 M, (chebP k r : ℤ_[2]) * (2 * mahlerCoeff ψ r)) +
        (chebP k M : ℤ_[2]) * (2 * mahlerCoeff ψ M) := by
      rw [Finset.sum_range_succ]
      have hU : Finset.range M = insert 0 (insert 1 (Finset.Ico 2 M)) := by
        ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hU, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
      simp_rw [ha_r_ev]
      ring
    have hQ_split :
        (a : ℤ_[2]) * ∑ r ∈ Finset.range M, (chebQ k r : ℤ_[2]) * mahlerCoeff (fun m => ψ (2 * m + 1)) r =
        (chebQ k 0 : ℤ_[2]) * (-(b : ℤ_[2])) +
        (chebQ k 1 : ℤ_[2]) * (2 * mahlerCoeff ψ 1) +
        ∑ r ∈ Finset.Ico 2 M, (chebQ k r : ℤ_[2]) * (2 * mahlerCoeff ψ r) := by
      have hU : Finset.range M = insert 0 (insert 1 (Finset.Ico 2 M)) := by
        ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hU, Finset.sum_insert (by simp), Finset.sum_insert (by simp), mul_add, mul_add,
        Finset.mul_sum]
      have h0' : (a : ℤ_[2]) * ((chebQ k 0 : ℤ_[2]) * mahlerCoeff (fun m => ψ (2 * m + 1)) 0) =
          (chebQ k 0 : ℤ_[2]) * (-(b : ℤ_[2])) := by
        rw [mul_left_comm, ha0_od]
      have h1' : (a : ℤ_[2]) * ((chebQ k 1 : ℤ_[2]) * mahlerCoeff (fun m => ψ (2 * m + 1)) 1) =
          (chebQ k 1 : ℤ_[2]) * (2 * mahlerCoeff ψ 1) := by
        rw [mul_left_comm, ha_r_od_ge1 1 le_rfl]
      have hmid' :
          (∑ r ∈ Finset.Ico 2 M, (a : ℤ_[2]) * ((chebQ k r : ℤ_[2]) * mahlerCoeff (fun m => ψ (2 * m + 1)) r)) =
          ∑ r ∈ Finset.Ico 2 M, (chebQ k r : ℤ_[2]) * (2 * mahlerCoeff ψ r) := by
        refine Finset.sum_congr rfl fun r hr => ?_
        rw [mul_left_comm, ha_r_od_ge1 r (by have := (Finset.mem_Ico.mp hr).1; omega)]
      rw [h0', h1', hmid']; ring
    have ha0_psi : mahlerCoeff ψ 0 = 0 := by rw [mahlerCoeff_zero]; exact affPsi_zero ha hb
    have hQ1 : chebQ k 1 = (2 ^ k - 2) * 2 ^ (2 ^ k - 3) := by
      have h := hcf.1 1 (by omega)
      rw [show 2 ^ k - 1 - 1 = 2 ^ k - 2 by omega, Nat.choose_one_right,
        show 2 ^ k - 2 * 1 - 1 = 2 ^ k - 3 by omega] at h
      exact h
    have hP1 : chebP k 1 = chebQ k 1 + 2 ^ (2 ^ k - 2) := by
      have h := hcf.2.2.2.1 1 le_rfl (by omega)
      simp only [Nat.sub_self, Nat.choose_zero_right, one_mul, mul_one] at h
      exact h
    have h2Q1 : 2 * (chebQ k 1 : ℤ_[2]) = ((2 ^ k - 2 : ℕ) : ℤ_[2]) * (2 : ℤ_[2]) ^ (2 ^ k - 2) := by
      rw [hQ1, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      have hpow : (2 : ℤ_[2]) ^ (2 ^ k - 2) = 2 * (2 : ℤ_[2]) ^ (2 ^ k - 3) := by
        rw [← pow_succ', show 2 ^ k - 3 + 1 = 2 ^ k - 2 by omega]
      rw [hpow]; ring
    have h2P1_sub : 2 * (chebP k 1 : ℤ_[2]) - (chebQ k 0 : ℤ_[2]) = 2 * (chebQ k 1 : ℤ_[2]) := by
      rw [hP1, hcf.2.2.1, Nat.cast_add, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
      have hpow : (2 : ℤ_[2]) ^ (2 ^ k - 1) = 2 * (2 : ℤ_[2]) ^ (2 ^ k - 2) := by
        rw [← pow_succ', show 2 ^ k - 2 + 1 = 2 ^ k - 1 by omega]
      rw [hpow]; ring
    have hcomb_eq :
        (a : ℤ_[2]) * (-(chebQ k 0 : ℤ_[2]) * (-(b : ℤ_[2]))) +
          (a : ℤ_[2]) * ((a : ℤ_[2]) * ((chebP k 1 : ℤ_[2]) * (2 * mahlerCoeff ψ 1)) -
            (chebQ k 1 : ℤ_[2]) * (2 * mahlerCoeff ψ 1)) =
        -((b : ℤ_[2]) * ((a - 1 : ℤ) : ℤ_[2]) * ((2 ^ k - 2 : ℕ) : ℤ_[2]) * (2 : ℤ_[2]) ^ (2 ^ k - 2)) := by
      have h1 : (a : ℤ_[2]) * ((a : ℤ_[2]) * ((chebP k 1 : ℤ_[2]) * (2 * mahlerCoeff ψ 1)) -
          (chebQ k 1 : ℤ_[2]) * (2 * mahlerCoeff ψ 1)) =
          2 * ((a : ℤ_[2]) * (chebP k 1 : ℤ_[2]) - (chebQ k 1 : ℤ_[2])) * ((a : ℤ_[2]) * mahlerCoeff ψ 1) := by
        ring
      rw [h1, ha1_psi, Int.cast_sub, Int.cast_one]
      linear_combination -(a : ℤ_[2]) * (b : ℤ_[2]) * h2P1_sub +
        (b : ℤ_[2]) * ((a : ℤ_[2]) - 1) * (-h2Q1)
    have hsum_mid :
        (a : ℤ_[2]) *
          ((a : ℤ_[2]) * (∑ r ∈ Finset.Ico 2 M, (chebP k r : ℤ_[2]) * (2 * mahlerCoeff ψ r)) -
            ∑ r ∈ Finset.Ico 2 M, (chebQ k r : ℤ_[2]) * (2 * mahlerCoeff ψ r)) =
        ∑ r ∈ Finset.Ico 2 M,
          2 * (a : ℤ_[2]) * ((a : ℤ_[2]) * (chebP k r : ℤ_[2]) - (chebQ k r : ℤ_[2])) * mahlerCoeff ψ r := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => by ring
    have ha2_eq := congrArg (fun z : ℤ_[2] => (a : ℤ_[2]) ^ 2 * z) hsplit
    rw [mul_sub, show (a : ℤ_[2]) ^ 2 * ∑ r ∈ Finset.range M,
        (chebQ k r : ℤ_[2]) * mahlerCoeff (fun m => ψ (2 * m + 1)) r =
        (a : ℤ_[2]) * ((a : ℤ_[2]) * ∑ r ∈ Finset.range M,
          (chebQ k r : ℤ_[2]) * mahlerCoeff (fun m => ψ (2 * m + 1)) r) by ring,
      hP_split, hQ_split, ha0_psi, hcf.2.2.2.2] at ha2_eq
    linear_combination ha2_eq + hcomb_eq + hsum_mid
  refine ⟨?_, ?_⟩
  · -- Base case `k = 2`: `a^2 * a_4(ψ) = -8 * b * (a - 1)`
    have h2 := hmaster 2 le_rfl
    have hIco : Finset.Ico 2 (2 ^ (2 - 1)) = ∅ := by decide
    rw [hIco, Finset.sum_empty, add_zero, show (2 : ℕ) - 1 = 1 by decide, pow_one,
      mahlerCoeff_affPsi_two ha hb, mul_zero, sub_zero] at h2
    rw [show (2 : ℕ) ^ 2 = 4 by decide] at h2
    norm_num at h2 ⊢
    linear_combination h2
  · -- Step `k ≥ 3`: `2^(k + 2 + d) ∣ a_{2^k}(ψ) - 2 * a_{2^(k-1)}(ψ)`
    intro k hk3
    have hm := hmaster k (by omega)
    have hcomb_dvd : (2 : ℤ_[2]) ^ (k + 2 + d) ∣
        -((b : ℤ_[2]) * ((a - 1 : ℤ) : ℤ_[2]) * ((2 ^ k - 2 : ℕ) : ℤ_[2]) * (2 : ℤ_[2]) ^ (2 ^ k - 2)) := by
      rw [dvd_neg]
      have hd_a : (2 : ℤ_[2]) ^ d ∣ ((a - 1 : ℤ) : ℤ_[2]) := (two_pow_multiplicity_int_exact (sub_ne_zero.mpr ha1)).1
      have h2_sub : (2 : ℤ_[2]) ∣ ((2 ^ k - 2 : ℕ) : ℤ_[2]) := by
        refine (p_pow_dvd_natCast_iff (p := 2) 1 (2 ^ k - 2)).mpr ?_
        have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
        omega
      have hexp_ge : k + 2 + d ≤ d + 1 + (2 ^ k - 2) := by
        have h2k : k + 3 ≤ 2 ^ k := by
          have hall : ∀ t : ℕ, t + 6 ≤ 2 ^ (t + 3) := by
            intro t
            induction t with
            | zero => decide
            | succ t ih =>
              rw [show t + 1 + 3 = (t + 3) + 1 by omega, pow_succ']
              omega
          have h := hall (k - 3)
          rw [Nat.sub_add_cancel hk3] at h
          omega
        omega
      have hprod : (2 : ℤ_[2]) ^ (d + 1 + (2 ^ k - 2)) ∣
          (b : ℤ_[2]) * ((a - 1 : ℤ) : ℤ_[2]) * ((2 ^ k - 2 : ℕ) : ℤ_[2]) * (2 : ℤ_[2]) ^ (2 ^ k - 2) := by
        rw [pow_add, pow_add, pow_one]
        have h1 : (2 : ℤ_[2]) ^ d * 2 ∣
            ((a - 1 : ℤ) : ℤ_[2]) * ((2 ^ k - 2 : ℕ) : ℤ_[2]) := mul_dvd_mul hd_a h2_sub
        have h2 : (2 : ℤ_[2]) ^ d * 2 * (2 : ℤ_[2]) ^ (2 ^ k - 2) ∣
            (((a - 1 : ℤ) : ℤ_[2]) * ((2 ^ k - 2 : ℕ) : ℤ_[2])) * (2 : ℤ_[2]) ^ (2 ^ k - 2) :=
          mul_dvd_mul_right h1 _
        have h3 := dvd_mul_of_dvd_right h2 (b : ℤ_[2])
        simpa [mul_assoc] using h3
      exact dvd_trans (pow_dvd_pow (2 : ℤ_[2]) hexp_ge) hprod
    have hsum_dvd : (2 : ℤ_[2]) ^ (k + 2 + d) ∣
        ∑ r ∈ Finset.Ico 2 (2 ^ (k - 1)),
          2 * (a : ℤ_[2]) * ((a : ℤ_[2]) * (chebP k r : ℤ_[2]) - (chebQ k r : ℤ_[2])) * mahlerCoeff ψ r := by
      refine Finset.dvd_sum fun r hr => ?_
      have hr2 : 2 ≤ r := (Finset.mem_Ico.mp hr).1
      have hrM : r < 2 ^ (k - 1) := (Finset.mem_Ico.mp hr).2
      have ⟨_, _, _, hdQ, hdP⟩ := chebQ_and_diff_multiplicity (by omega : 2 ≤ k) (by omega) hrM
      have hdPQ : (2 : ℤ_[2]) ^ k ∣ ((a : ℤ_[2]) * (chebP k r : ℤ_[2]) - (chebQ k r : ℤ_[2])) :=
        dvd_sub (dvd_mul_of_dvd_right hdP _) hdQ
      have hd_psi : (2 : ℤ_[2]) ^ (d + 1) ∣ mahlerCoeff ψ r := hlin.2.2.2 r hr2
      have hpow_eq : (2 : ℤ_[2]) ^ (k + 2 + d) = 2 * (2 : ℤ_[2]) ^ k * (2 : ℤ_[2]) ^ (d + 1) := by
        rw [← pow_succ', ← pow_add]; congr 1; omega
      rw [hpow_eq]
      have h1 : 2 * (2 : ℤ_[2]) ^ k ∣
          (2 * (a : ℤ_[2])) * ((a : ℤ_[2]) * (chebP k r : ℤ_[2]) - (chebQ k r : ℤ_[2])) :=
        mul_dvd_mul (dvd_mul_right 2 _) hdPQ
      exact mul_dvd_mul h1 hd_psi
    have ha2_dvd : (2 : ℤ_[2]) ^ (k + 2 + d) ∣
        (a : ℤ_[2]) ^ 2 * (mahlerCoeff ψ (2 ^ k) - 2 * mahlerCoeff ψ (2 ^ (k - 1))) := by
      rw [hm]; exact dvd_add hcomb_dvd hsum_dvd
    have ha2_unit : IsUnit ((a : ℤ_[2]) ^ 2) := ha_unit.pow 2
    rcases ha2_dvd with ⟨q, hq⟩
    refine ⟨((ha2_unit.unit⁻¹ : (ℤ_[2])ˣ) : ℤ_[2]) * q, ?_⟩
    have hinv : ((ha2_unit.unit⁻¹ : (ℤ_[2])ˣ) : ℤ_[2]) * (a : ℤ_[2]) ^ 2 = 1 := by
      simpa only [ha2_unit.unit_spec] using Units.inv_mul ha2_unit.unit
    calc mahlerCoeff ψ (2 ^ k) - 2 * mahlerCoeff ψ (2 ^ (k - 1))
        = (((ha2_unit.unit⁻¹ : (ℤ_[2])ˣ) : ℤ_[2]) * (a : ℤ_[2]) ^ 2) *
            (mahlerCoeff ψ (2 ^ k) - 2 * mahlerCoeff ψ (2 ^ (k - 1))) := by rw [hinv, one_mul]
      _ = ((ha2_unit.unit⁻¹ : (ℤ_[2])ˣ) : ℤ_[2]) *
            ((a : ℤ_[2]) ^ 2 * (mahlerCoeff ψ (2 ^ k) - 2 * mahlerCoeff ψ (2 ^ (k - 1)))) := by ring
      _ = ((ha2_unit.unit⁻¹ : (ℤ_[2])ˣ) : ℤ_[2]) * ((2 : ℤ_[2]) ^ (k + 2 + d) * q) := by rw [hq]
      _ = (2 : ℤ_[2]) ^ (k + 2 + d) * (((ha2_unit.unit⁻¹ : (ℤ_[2])ˣ) : ℤ_[2]) * q) := by ring

/-- **Exact Dyadic Induction Identity for Forward `Φ_{a,b}` (`[BQ2]` Steps 3–4)**:
for ALL odd `a ≠ 1`, odd `b : ℤ`, letting `d := multiplicity 2 (a - 1).natAbs`:
1. `2^(3 + d) ∣ a_4(Φ_{a,b})` and `¬ 2^(4 + d) ∣ a_4(Φ_{a,b})`,
2. For ALL `k ≥ 3`: `2^(k + 2 + d) ∣ (a_{2^k}(Φ_{a,b}) - 2 * a_{2^(k-1)}(Φ_{a,b}))`! -/
theorem mahlerCoeff_affPhi_two_pow_step {a b : ℤ} (ha : Odd a) (hb : Odd b) (ha1 : a ≠ 1) :
    let d := multiplicity 2 (a - 1).natAbs
    ((2 : ℤ_[2]) ^ (3 + d) ∣ mahlerCoeff (affPhi a b ha hb) 4 ∧
      ¬ (2 : ℤ_[2]) ^ (4 + d) ∣ mahlerCoeff (affPhi a b ha hb) 4) ∧
    (∀ k : ℕ, 3 ≤ k →
      (2 : ℤ_[2]) ^ (k + 2 + d) ∣
        (mahlerCoeff (affPhi a b ha hb) (2 ^ k) - 2 * mahlerCoeff (affPhi a b ha hb) (2 ^ (k - 1)))) := by
  intro d
  set φ := affPhi a b ha hb
  have hlin := affPhi_and_affPsi_mod_pow_linearity ha hb ha1
  let ub : IsUnit (b : ℤ_[2]) := isUnit_intCast_of_coprime_p (p := 2) (odd_int_coprime_two hb)
  let cPhi : ℤ_[2] := (2 : ℤ_[2]) ^ d - ((ub.unit⁻¹ : (ℤ_[2])ˣ) : ℤ_[2])
  have hcPhi_unit : IsUnit cPhi := by
    have hd1 : 1 ≤ d := one_le_multiplicity_two_sub_one ha ha1
    have h2d : (2 : ℤ_[2]) ∣ (2 : ℤ_[2]) ^ d := by
      rw [show (2 : ℤ_[2]) = (2 : ℤ_[2]) ^ 1 by simp]; exact pow_dvd_pow 2 hd1
    have hnd : ¬ (2 : ℤ_[2]) ∣ cPhi := by
      intro hd
      have hub_dvd : (2 : ℤ_[2]) ∣ ((ub.unit⁻¹ : (ℤ_[2])ˣ) : ℤ_[2]) := by
        have hsub := dvd_sub h2d hd
        simpa only [cPhi, sub_sub_cancel] using hsub
      have hlt := (PadicInt.norm_lt_one_iff_dvd _).mpr hub_dvd
      rw [(PadicInt.isUnit_iff).mp (ub.unit⁻¹).isUnit] at hlt
      norm_num at hlt
    rw [PadicInt.isUnit_iff]
    have hle := PadicInt.norm_le_one cPhi
    have hnotlt := mt (PadicInt.norm_lt_one_iff_dvd cPhi).mp hnd
    linarith
  -- Define `c_ab = (a + b) / 2 ∈ ℤ` and odd-branch slice `h(m) = φ(a * m + c_ab)`.
  have h2ab : (2 : ℤ) ∣ (a + b) := by
    rcases ha with ⟨ka, rfl⟩; rcases hb with ⟨kb, rfl⟩; exact ⟨ka + kb + 1, by ring⟩
  let c_ab : ℤ := (a + b) / 2
  have hc_ab : 2 * c_ab = a + b := Int.mul_ediv_cancel' h2ab
  let h : ℤ_[2] → ℤ_[2] := fun m => φ ((a : ℤ_[2]) * m + (c_ab : ℤ_[2]))
  have hφ_ev : ∀ m : ℤ_[2], φ (2 * m) = 2 * φ m := fun m => by
    have h2 : (2 : ℤ_[2]) ∣ (2 * m) := dvd_mul_right 2 m
    have hstep := affPhi_step_even ha hb h2
    have hT : affStep2 a b ha hb (2 * m) = m := by
      apply mul_left_cancel₀ two_ne_zero_padic
      exact affStep2_even ha hb h2
    rw [hT] at hstep; exact hstep
  have hφ_od : ∀ m : ℤ_[2], φ (2 * m + 1) = 1 + 2 * h m := fun m => by
    have hodd : ¬ (2 : ℤ_[2]) ∣ (2 * m + 1) := by
      intro hd
      have h1 : (2 : ℤ_[2]) ∣ (1 : ℤ_[2]) := by
        simpa only [add_sub_cancel_left] using dvd_sub hd (dvd_mul_right 2 m)
      have hnat := (p_pow_dvd_natCast_iff (p := 2) 1 1).mp (by simpa using h1)
      norm_num at hnat
    have hstep := affPhi_step_odd ha hb hodd
    have hT : affStep2 a b ha hb (2 * m + 1) = (a : ℤ_[2]) * m + (c_ab : ℤ_[2]) := by
      apply mul_left_cancel₀ two_ne_zero_padic
      rw [affStep2_odd ha hb hodd]
      have hc2 : (2 : ℤ_[2]) * (c_ab : ℤ_[2]) = (a : ℤ_[2]) + (b : ℤ_[2]) := by
        exact_mod_cast hc_ab
      linear_combination -hc2
    rw [hT] at hstep; exact hstep
  have ha_r_ev : ∀ r : ℕ, mahlerCoeff (fun m => φ (2 * m)) r = 2 * mahlerCoeff φ r := fun r => by
    rw [show (fun m : ℤ_[2] => φ (2 * m)) = fun m : ℤ_[2] => 2 * φ m from funext hφ_ev,
      mahlerCoeff_const_mul]
  have ha_r_od_ge1 : ∀ r : ℕ, 1 ≤ r →
      mahlerCoeff (fun m => φ (2 * m + 1)) r = 2 * mahlerCoeff h r := fun r hr => by
    rw [show (fun m : ℤ_[2] => φ (2 * m + 1)) = fun m : ℤ_[2] => 1 + 2 * h m from funext hφ_od,
      mahlerCoeff_add, mahlerCoeff_const (1 : ℤ_[2]) hr, zero_add, mahlerCoeff_const_mul]
  have hφ0 : φ 0 = 0 := affPhi_zero ha hb
  have ha0_od : mahlerCoeff (fun m => φ (2 * m + 1)) 0 = mahlerCoeff φ 1 := by
    rw [mahlerCoeff_zero, mahlerCoeff_one, hφ0, mul_zero, zero_add, sub_zero]
  have hh_ge2 : ∀ r : ℕ, 2 ≤ r → (2 : ℤ_[2]) ^ (d + 1) ∣ mahlerCoeff h r := fun r hr => by
    have h := mahlerCoeff_dvd_of_congr_affine (p := 2) h (cPhi * (c_ab : ℤ_[2])) (cPhi * (a : ℤ_[2])) (d + 1)
      (fun m => by
        have h1 := hlin.1 ((a : ℤ_[2]) * (m : ℤ_[2]) + (c_ab : ℤ_[2]))
        have hrew : h (m : ℤ_[2]) - (cPhi * (c_ab : ℤ_[2]) + cPhi * (a : ℤ_[2]) * (m : ℤ_[2])) =
            φ ((a : ℤ_[2]) * (m : ℤ_[2]) + (c_ab : ℤ_[2])) -
              cPhi * ((a : ℤ_[2]) * (m : ℤ_[2]) + (c_ab : ℤ_[2])) := by
          dsimp only [h]; ring
        rw [hrew]
        simpa only [Nat.cast_ofNat] using h1) hr
    simpa only [Nat.cast_ofNat] using h
  -- Exact valuation of `a_1(φ) - a_1(h)`: `2^d ∣ diff ∧ ¬ 2^(d+1) ∣ diff`!
  have hdiff1_exact :
      (2 : ℤ_[2]) ^ d ∣ (mahlerCoeff φ 1 - mahlerCoeff h 1) ∧
      ¬ (2 : ℤ_[2]) ^ (d + 1) ∣ (mahlerCoeff φ 1 - mahlerCoeff h 1) := by
    have hcong : (2 : ℤ_[2]) ^ (d + 1) ∣
        ((mahlerCoeff φ 1 - mahlerCoeff h 1) - cPhi * (1 - (a : ℤ_[2]))) := by
      have h1 := hlin.1 1
      have h2 := hlin.1 ((a : ℤ_[2]) + (c_ab : ℤ_[2]))
      have h3 := hlin.1 (c_ab : ℤ_[2])
      have hident : (mahlerCoeff φ 1 - mahlerCoeff h 1) - cPhi * (1 - (a : ℤ_[2])) =
          (φ 1 - cPhi * 1) -
            ((φ ((a : ℤ_[2]) + (c_ab : ℤ_[2])) - cPhi * ((a : ℤ_[2]) + (c_ab : ℤ_[2]))) -
              (φ (c_ab : ℤ_[2]) - cPhi * (c_ab : ℤ_[2]))) := by
        rw [mahlerCoeff_one, mahlerCoeff_one, hφ0]
        dsimp only [h]; simp only [mul_one, mul_zero, zero_add, sub_zero]; ring
      rw [hident]
      exact dvd_sub h1 (dvd_sub h2 h3)
    have ⟨hd_a, hnd_a⟩ := two_pow_multiplicity_int_exact (sub_ne_zero.mpr ha1)
    have h1ma_d : (2 : ℤ_[2]) ^ d ∣ cPhi * (1 - (a : ℤ_[2])) := by
      have hneg : 1 - (a : ℤ_[2]) = -((a - 1 : ℤ) : ℤ_[2]) := by push_cast; ring
      rw [hneg, mul_neg, dvd_neg]
      exact dvd_mul_of_dvd_right hd_a cPhi
    have h1ma_nd : ¬ (2 : ℤ_[2]) ^ (d + 1) ∣ cPhi * (1 - (a : ℤ_[2])) := by
      intro hbad
      rcases hbad with ⟨q, hq⟩
      apply hnd_a
      refine ⟨-((hcPhi_unit.unit⁻¹ : (ℤ_[2])ˣ) : ℤ_[2]) * q, ?_⟩
      have hinv : ((hcPhi_unit.unit⁻¹ : (ℤ_[2])ˣ) : ℤ_[2]) * cPhi = 1 := by
        simpa only [hcPhi_unit.unit_spec] using Units.inv_mul hcPhi_unit.unit
      have hneg : ((a - 1 : ℤ) : ℤ_[2]) = -(1 - (a : ℤ_[2])) := by push_cast; ring
      calc ((a - 1 : ℤ) : ℤ_[2])
          = -(((hcPhi_unit.unit⁻¹ : (ℤ_[2])ˣ) : ℤ_[2]) * (cPhi * (1 - (a : ℤ_[2])))) := by
              rw [← mul_assoc, hinv, one_mul, hneg]
        _ = -(((hcPhi_unit.unit⁻¹ : (ℤ_[2])ˣ) : ℤ_[2]) * ((2 : ℤ_[2]) ^ (d + 1) * q)) := by rw [hq]
        _ = (2 : ℤ_[2]) ^ (d + 1) * (-((hcPhi_unit.unit⁻¹ : (ℤ_[2])ˣ) : ℤ_[2]) * q) := by ring
    refine ⟨?_, ?_⟩
    · have hsub := dvd_add (dvd_trans (pow_dvd_pow 2 (Nat.le_succ d)) hcong) h1ma_d
      simpa only [sub_add_cancel] using hsub
    · intro hbad
      apply h1ma_nd
      have hsub := dvd_sub hbad hcong
      simpa only [sub_sub_cancel] using hsub
  -- Master exact identity for `a_{2^k}(φ) - 2 a_{2^{k-1}}(φ)` (`k ≥ 2`):
  have hmaster : ∀ k : ℕ, 2 ≤ k →
      mahlerCoeff φ (2 ^ k) - 2 * mahlerCoeff φ (2 ^ (k - 1)) =
        ((2 ^ k - 2 : ℕ) : ℤ_[2]) * (2 : ℤ_[2]) ^ (2 ^ k - 2) * (mahlerCoeff φ 1 - mahlerCoeff h 1) +
        ∑ r ∈ Finset.Ico 2 (2 ^ (k - 1)),
          (2 * (chebP k r : ℤ_[2]) * mahlerCoeff φ r - 2 * (chebQ k r : ℤ_[2]) * mahlerCoeff h r) := by
    intro k hk
    set M : ℕ := 2 ^ (k - 1)
    have hM2 : 2 ≤ M := by
      have : 2 ^ 1 ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      simpa using this
    have h2M : 2 ^ k = 2 * M := by dsimp only [M]; rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    have hcf := chebP_and_chebQ_closed_form (by omega : 1 ≤ k)
    have hsplit := mahlerCoeff_two_pow_dyadic_split φ (by omega : 1 ≤ k)
    have hU : Finset.range M = insert 0 (insert 1 (Finset.Ico 2 M)) := by
      ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    have hP_split :
        ∑ r ∈ Finset.range (M + 1), (chebP k r : ℤ_[2]) * mahlerCoeff (fun m => φ (2 * m)) r =
        (chebP k 0 : ℤ_[2]) * (2 * mahlerCoeff φ 0) +
        (chebP k 1 : ℤ_[2]) * (2 * mahlerCoeff φ 1) +
        (∑ r ∈ Finset.Ico 2 M, (chebP k r : ℤ_[2]) * (2 * mahlerCoeff φ r)) +
        (chebP k M : ℤ_[2]) * (2 * mahlerCoeff φ M) := by
      rw [Finset.sum_range_succ, hU, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
      simp_rw [ha_r_ev]; ring
    have hQ_split :
        ∑ r ∈ Finset.range M, (chebQ k r : ℤ_[2]) * mahlerCoeff (fun m => φ (2 * m + 1)) r =
        (chebQ k 0 : ℤ_[2]) * mahlerCoeff φ 1 +
        (chebQ k 1 : ℤ_[2]) * (2 * mahlerCoeff h 1) +
        ∑ r ∈ Finset.Ico 2 M, (chebQ k r : ℤ_[2]) * (2 * mahlerCoeff h r) := by
      rw [hU, Finset.sum_insert (by simp), Finset.sum_insert (by simp), ha0_od, ha_r_od_ge1 1 le_rfl,
        ← add_assoc]
      congr 1
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [ha_r_od_ge1 r (by have := (Finset.mem_Ico.mp hr).1; omega)]
    have ha0_phi : mahlerCoeff φ 0 = 0 := by rw [mahlerCoeff_zero]; exact hφ0
    have hQ1 : chebQ k 1 = (2 ^ k - 2) * 2 ^ (2 ^ k - 3) := by
      have h1 := hcf.1 1 (by omega)
      rw [show 2 ^ k - 1 - 1 = 2 ^ k - 2 by omega, Nat.choose_one_right,
        show 2 ^ k - 2 * 1 - 1 = 2 ^ k - 3 by omega] at h1
      exact h1
    have hP1 : chebP k 1 = chebQ k 1 + 2 ^ (2 ^ k - 2) := by
      have h1 := hcf.2.2.2.1 1 le_rfl (by omega)
      simp only [Nat.sub_self, Nat.choose_zero_right, one_mul, mul_one] at h1
      exact h1
    have h2Q1 : 2 * (chebQ k 1 : ℤ_[2]) = ((2 ^ k - 2 : ℕ) : ℤ_[2]) * (2 : ℤ_[2]) ^ (2 ^ k - 2) := by
      rw [hQ1, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      have hpow : (2 : ℤ_[2]) ^ (2 ^ k - 2) = 2 * (2 : ℤ_[2]) ^ (2 ^ k - 3) := by
        rw [← pow_succ', show 2 ^ k - 3 + 1 = 2 ^ k - 2 by omega]
      rw [hpow]; ring
    have h2P1_sub : 2 * (chebP k 1 : ℤ_[2]) - (chebQ k 0 : ℤ_[2]) = 2 * (chebQ k 1 : ℤ_[2]) := by
      rw [hP1, hcf.2.2.1, Nat.cast_add, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
      have hpow : (2 : ℤ_[2]) ^ (2 ^ k - 1) = 2 * (2 : ℤ_[2]) ^ (2 ^ k - 2) := by
        rw [← pow_succ', show 2 ^ k - 2 + 1 = 2 ^ k - 1 by omega]
      rw [hpow]; ring
    have hsum_mid :
        (∑ r ∈ Finset.Ico 2 M, (chebP k r : ℤ_[2]) * (2 * mahlerCoeff φ r)) -
          (∑ r ∈ Finset.Ico 2 M, (chebQ k r : ℤ_[2]) * (2 * mahlerCoeff h r)) =
        ∑ r ∈ Finset.Ico 2 M,
          (2 * (chebP k r : ℤ_[2]) * mahlerCoeff φ r - 2 * (chebQ k r : ℤ_[2]) * mahlerCoeff h r) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ => by ring
    rw [hP_split, hQ_split, ha0_phi, hcf.2.2.2.2] at hsplit
    linear_combination hsplit + hsum_mid +
      mahlerCoeff φ 1 * h2P1_sub + (mahlerCoeff φ 1 - mahlerCoeff h 1) * h2Q1
  refine ⟨?_, ?_⟩
  · -- Base case `k = 2`: `a_4(φ) = 8 * (a_1(φ) - a_1(h))` ⇒ exact `v_2 = 3 + d`
    have h2 := hmaster 2 le_rfl
    have hIco : Finset.Ico 2 (2 ^ (2 - 1)) = ∅ := by decide
    rw [hIco, Finset.sum_empty, add_zero, show (2 : ℕ) - 1 = 1 by decide, pow_one,
      mahlerCoeff_affPhi_two ha hb, mul_zero, sub_zero] at h2
    have ha4 : mahlerCoeff φ 4 = (2 : ℤ_[2]) ^ 3 * (mahlerCoeff φ 1 - mahlerCoeff h 1) := by
      have h2' : mahlerCoeff φ 4 =
          ((4 - 2 : ℕ) : ℤ_[2]) * (2 : ℤ_[2]) ^ (4 - 2) * (mahlerCoeff φ 1 - mahlerCoeff h 1) := by
        simpa [show (2 : ℕ) ^ 2 = 4 by decide] using h2
      rw [h2']; norm_num
    rw [ha4]
    refine ⟨?_, ?_⟩
    · rw [pow_add]; exact mul_dvd_mul_left _ hdiff1_exact.1
    · rintro ⟨q, hq⟩
      apply hdiff1_exact.2
      refine ⟨q, mul_left_cancel₀ (pow_ne_zero 3 two_ne_zero_padic) ?_⟩
      rw [hq, show 4 + d = 3 + (d + 1) by omega, pow_add]; ring
  · -- Step `k ≥ 3`: `2^(k + 2 + d) ∣ a_{2^k}(φ) - 2 * a_{2^(k-1)}(φ)`
    intro k hk3
    rw [hmaster k (by omega)]
    refine dvd_add ?_ (Finset.dvd_sum fun r hr => ?_)
    · have h2_sub : (2 : ℤ_[2]) ∣ ((2 ^ k - 2 : ℕ) : ℤ_[2]) := by
        refine (p_pow_dvd_natCast_iff (p := 2) 1 (2 ^ k - 2)).mpr ?_
        have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
        omega
      have hexp_ge : k + 2 + d ≤ 1 + (2 ^ k - 2) + d := by
        have h2k : k + 3 ≤ 2 ^ k := by
          have hall : ∀ t : ℕ, t + 6 ≤ 2 ^ (t + 3) := by
            intro t
            induction t with
            | zero => decide
            | succ t ih =>
              rw [show t + 1 + 3 = (t + 3) + 1 by omega, pow_succ']
              omega
          have h := hall (k - 3)
          rw [Nat.sub_add_cancel hk3] at h
          omega
        omega
      have hprod : (2 : ℤ_[2]) ^ (1 + (2 ^ k - 2) + d) ∣
          ((2 ^ k - 2 : ℕ) : ℤ_[2]) * (2 : ℤ_[2]) ^ (2 ^ k - 2) * (mahlerCoeff φ 1 - mahlerCoeff h 1) := by
        rw [pow_add, pow_add, pow_one]
        exact mul_dvd_mul (mul_dvd_mul h2_sub (dvd_refl _)) hdiff1_exact.1
      exact dvd_trans (pow_dvd_pow (2 : ℤ_[2]) hexp_ge) hprod
    · have hr2 : 2 ≤ r := (Finset.mem_Ico.mp hr).1
      have hrM : r < 2 ^ (k - 1) := (Finset.mem_Ico.mp hr).2
      have ⟨_, _, _, hdQ, hdP⟩ := chebQ_and_diff_multiplicity (by omega : 2 ≤ k) (by omega) hrM
      have hpow_eq : (2 : ℤ_[2]) ^ (k + 2 + d) = 2 * (2 : ℤ_[2]) ^ k * (2 : ℤ_[2]) ^ (d + 1) := by
        rw [← pow_succ', ← pow_add]; congr 1; omega
      rw [hpow_eq]
      exact dvd_sub
        (mul_dvd_mul (mul_dvd_mul_left 2 hdP) (hlin.2.2.1 r hr2))
        (mul_dvd_mul (mul_dvd_mul_left 2 hdQ) (hh_ge2 r hr2))

/-- Helper induction: from exact base `v_2(x_2) = 3 + d` and step `2^(k+2+d) ∣ x_k - 2 x_{k-1}`,
deduce exact `2^(k+1+d) ∣ x_k` and `¬ 2^(k+2+d) ∣ x_k` for ALL `k ≥ 2`! -/
private theorem exact_two_pow_valuation_of_dyadic_step (x : ℕ → ℤ_[2]) (d : ℕ)
    (hbase_d : (2 : ℤ_[2]) ^ (3 + d) ∣ x 2)
    (hbase_nd : ¬ (2 : ℤ_[2]) ^ (4 + d) ∣ x 2)
    (hstep : ∀ k : ℕ, 3 ≤ k → (2 : ℤ_[2]) ^ (k + 2 + d) ∣ (x k - 2 * x (k - 1))) :
    ∀ k : ℕ, 2 ≤ k →
      (2 : ℤ_[2]) ^ (k + 1 + d) ∣ x k ∧ ¬ (2 : ℤ_[2]) ^ (k + 2 + d) ∣ x k := by
  intro k hk
  obtain ⟨t, rfl⟩ : ∃ t, k = t + 2 := ⟨k - 2, by omega⟩
  clear hk
  induction t with
  | zero => exact ⟨hbase_d, hbase_nd⟩
  | succ t ih =>
    have hst := hstep (t + 3) (by omega)
    simp only [show t + 3 - 1 = t + 2 by omega] at hst
    have h2x_d : (2 : ℤ_[2]) ^ (t + 4 + d) ∣ 2 * x (t + 2) := by
      rw [show t + 4 + d = 1 + (t + 3 + d) by omega, pow_add, pow_one]
      exact mul_dvd_mul_left 2 ih.1
    have h2x_nd : ¬ (2 : ℤ_[2]) ^ (t + 5 + d) ∣ 2 * x (t + 2) := by
      rintro ⟨q, hq⟩
      apply ih.2
      refine ⟨q, mul_left_cancel₀ two_ne_zero_padic ?_⟩
      rw [hq, show t + 5 + d = 1 + (t + 4 + d) by omega, pow_add, pow_one]; ring
    have hst' : (2 : ℤ_[2]) ^ (t + 5 + d) ∣ (x (t + 3) - 2 * x (t + 2)) := by
      simpa only [show t + 3 + 2 + d = t + 5 + d by omega] using hst
    refine ⟨?_, ?_⟩
    · have hsub := dvd_add (dvd_trans (pow_dvd_pow 2 (by omega : t + 4 + d ≤ t + 5 + d)) hst') h2x_d
      simpa only [sub_add_cancel, show t + 1 + 2 + 1 + d = t + 4 + d by omega] using hsub
    · intro hbad
      apply h2x_nd
      have hsub := dvd_sub (by simpa only [show t + 1 + 2 + 2 + d = t + 5 + d by omega] using hbad) hst'
      simpa only [sub_sub_cancel] using hsub

/-- **HEADLINE THEOREM (`mahlerCoeff_affPhi_and_affPsi_two_pow_exact_norm`, Report BQ `[BQ2]`)**:
for ALL odd `a ≠ 1`, ALL odd `b : ℤ`, and ALL `k ≥ 2`, letting `d := multiplicity 2 (a - 1).natAbs`:
1. **`‖mahlerCoeff (affPhi a b ha hb) (2 ^ k)‖ = (1 / 2 : ℝ) ^ (k + 1 + d)`** (EXACT!),
2. **`‖mahlerCoeff (affPsi a b ha hb) (2 ^ k)‖ = (1 / 2 : ℝ) ^ (k + 1 + d)`** (EXACT!),
3. `((2 ^ k : ℕ) : ℝ) * ‖mahlerCoeff (affPhi a b ha hb) (2 ^ k)‖ = (1 / 2 : ℝ) ^ (1 + d) ≠ 0`,
4. `((2 ^ k : ℕ) : ℝ) * ‖mahlerCoeff (affPsi a b ha hb) (2 ^ k)‖ = (1 / 2 : ℝ) ^ (1 + d) ≠ 0`,
5. Direct infinite-family refutation of Mahler's `C^1` criterion (`n * ‖a_n‖_2 → 0` and
   `2^(Nat.log 2 n) * ‖a_n‖_2 → 0`) for BOTH `Φ_{a,b}` AND `Φ_{a,b}^{-1}`! -/
theorem mahlerCoeff_affPhi_and_affPsi_two_pow_exact_norm {a b : ℤ} (ha : Odd a) (hb : Odd b)
    (ha1 : a ≠ 1) :
    let d := multiplicity 2 (a - 1).natAbs
    (∀ k : ℕ, 2 ≤ k →
      ‖mahlerCoeff (affPhi a b ha hb) (2 ^ k)‖ = (1 / 2 : ℝ) ^ (k + 1 + d) ∧
      ‖mahlerCoeff (affPsi a b ha hb) (2 ^ k)‖ = (1 / 2 : ℝ) ^ (k + 1 + d) ∧
      ((2 ^ k : ℕ) : ℝ) * ‖mahlerCoeff (affPhi a b ha hb) (2 ^ k)‖ = (1 / 2 : ℝ) ^ (1 + d) ∧
      ((2 ^ k : ℕ) : ℝ) * ‖mahlerCoeff (affPsi a b ha hb) (2 ^ k)‖ = (1 / 2 : ℝ) ^ (1 + d)) ∧
    ¬ Tendsto (fun n : ℕ => (n : ℝ) * ‖mahlerCoeff (affPhi a b ha hb) n‖) atTop (nhds 0) ∧
    ¬ Tendsto (fun n : ℕ => (n : ℝ) * ‖mahlerCoeff (affPsi a b ha hb) n‖) atTop (nhds 0) ∧
    ¬ Tendsto (fun n : ℕ => (2 : ℝ) ^ (Nat.log 2 n) * ‖mahlerCoeff (affPhi a b ha hb) n‖) atTop (nhds 0) ∧
    ¬ Tendsto (fun n : ℕ => (2 : ℝ) ^ (Nat.log 2 n) * ‖mahlerCoeff (affPsi a b ha hb) n‖) atTop (nhds 0) := by
  intro d
  have hPhi_st := mahlerCoeff_affPhi_two_pow_step ha hb ha1
  have hPsi_st := mahlerCoeff_affPsi_two_pow_step ha hb ha1
  have ha_unit : IsUnit (a : ℤ_[2]) := isUnit_intCast_of_coprime_p (p := 2) (odd_int_coprime_two ha)
  have hb_unit : IsUnit (b : ℤ_[2]) := isUnit_intCast_of_coprime_p (p := 2) (odd_int_coprime_two hb)
  -- Exact valuation of `a_4(affPsi)` from `a^2 * a_4 = -8 * b * (a - 1)`.
  have hPsi4 : (2 : ℤ_[2]) ^ (3 + d) ∣ mahlerCoeff (affPsi a b ha hb) 4 ∧
      ¬ (2 : ℤ_[2]) ^ (4 + d) ∣ mahlerCoeff (affPsi a b ha hb) 4 := by
    have ⟨hd_a, hnd_a⟩ := two_pow_multiplicity_int_exact (sub_ne_zero.mpr ha1)
    have ha2u : IsUnit ((a : ℤ_[2]) ^ 2) := ha_unit.pow 2
    have ha2_inv : ((ha2u.unit⁻¹ : (ℤ_[2])ˣ) : ℤ_[2]) * (a : ℤ_[2]) ^ 2 = 1 := by
      simpa only [ha2u.unit_spec] using Units.inv_mul ha2u.unit
    have hmul := hPsi_st.1
    refine ⟨?_, ?_⟩
    · have hrhs : (2 : ℤ_[2]) ^ (3 + d) ∣ (-8 * (b : ℤ_[2]) * ((a - 1 : ℤ) : ℤ_[2])) := by
        have hrew : -8 * (b : ℤ_[2]) * ((a - 1 : ℤ) : ℤ_[2]) =
            -(b : ℤ_[2]) * ((2 : ℤ_[2]) ^ 3 * ((a - 1 : ℤ) : ℤ_[2])) := by ring
        rw [hrew, pow_add]
        exact dvd_mul_of_dvd_right (mul_dvd_mul_left _ hd_a) _
      rw [← hmul] at hrhs
      rcases hrhs with ⟨q, hq⟩
      refine ⟨((ha2u.unit⁻¹ : (ℤ_[2])ˣ) : ℤ_[2]) * q, ?_⟩
      calc mahlerCoeff (affPsi a b ha hb) 4
          = (((ha2u.unit⁻¹ : (ℤ_[2])ˣ) : ℤ_[2]) * (a : ℤ_[2]) ^ 2) * mahlerCoeff (affPsi a b ha hb) 4 := by
              rw [ha2_inv, one_mul]
        _ = ((ha2u.unit⁻¹ : (ℤ_[2])ˣ) : ℤ_[2]) * ((2 : ℤ_[2]) ^ (3 + d) * q) := by
              rw [mul_assoc, hq]
        _ = (2 : ℤ_[2]) ^ (3 + d) * (((ha2u.unit⁻¹ : (ℤ_[2])ˣ) : ℤ_[2]) * q) := by ring
    · intro hbad
      have hbad' : (2 : ℤ_[2]) ^ (4 + d) ∣ (-8 * (b : ℤ_[2]) * ((a - 1 : ℤ) : ℤ_[2])) := by
        rw [← hmul]; exact dvd_mul_of_dvd_right hbad _
      rcases hbad' with ⟨q, hq⟩
      have hb_inv : ((hb_unit.unit⁻¹ : (ℤ_[2])ˣ) : ℤ_[2]) * (b : ℤ_[2]) = 1 := by
        simpa only [hb_unit.unit_spec] using Units.inv_mul hb_unit.unit
      apply hnd_a
      refine ⟨-((hb_unit.unit⁻¹ : (ℤ_[2])ˣ) : ℤ_[2]) * q, mul_left_cancel₀ (pow_ne_zero 3 two_ne_zero_padic) ?_⟩
      have h8 : (2 : ℤ_[2]) ^ 3 * ((a - 1 : ℤ) : ℤ_[2]) =
          -((hb_unit.unit⁻¹ : (ℤ_[2])ˣ) : ℤ_[2]) * (-8 * (b : ℤ_[2]) * ((a - 1 : ℤ) : ℤ_[2])) := by
        have : -((hb_unit.unit⁻¹ : (ℤ_[2])ˣ) : ℤ_[2]) * (-8 * (b : ℤ_[2]) * ((a - 1 : ℤ) : ℤ_[2])) =
            8 * (((hb_unit.unit⁻¹ : (ℤ_[2])ˣ) : ℤ_[2]) * (b : ℤ_[2])) * ((a - 1 : ℤ) : ℤ_[2]) := by ring
        rw [this, hb_inv, mul_one]; norm_num
      rw [h8, hq, show (2 : ℤ_[2]) ^ 3 * ((2 : ℤ_[2]) ^ (d + 1) * (-((hb_unit.unit⁻¹ : (ℤ_[2])ˣ) : ℤ_[2]) * q)) =
          -((hb_unit.unit⁻¹ : (ℤ_[2])ˣ) : ℤ_[2]) * ((2 : ℤ_[2]) ^ (4 + d) * q) by
        rw [show 4 + d = 3 + (d + 1) by omega, pow_add]; ring]
  have hPhi_exact := exact_two_pow_valuation_of_dyadic_step
    (fun k => mahlerCoeff (affPhi a b ha hb) (2 ^ k)) d
    hPhi_st.1.1 hPhi_st.1.2 hPhi_st.2
  have hPsi_exact := exact_two_pow_valuation_of_dyadic_step
    (fun k => mahlerCoeff (affPsi a b ha hb) (2 ^ k)) d
    hPsi4.1 hPsi4.2 hPsi_st.2
  have hnorms : ∀ k : ℕ, 2 ≤ k →
      ‖mahlerCoeff (affPhi a b ha hb) (2 ^ k)‖ = (1 / 2 : ℝ) ^ (k + 1 + d) ∧
      ‖mahlerCoeff (affPsi a b ha hb) (2 ^ k)‖ = (1 / 2 : ℝ) ^ (k + 1 + d) ∧
      ((2 ^ k : ℕ) : ℝ) * ‖mahlerCoeff (affPhi a b ha hb) (2 ^ k)‖ = (1 / 2 : ℝ) ^ (1 + d) ∧
      ((2 ^ k : ℕ) : ℝ) * ‖mahlerCoeff (affPsi a b ha hb) (2 ^ k)‖ = (1 / 2 : ℝ) ^ (1 + d) := by
    intro k hk
    have h1 : ‖mahlerCoeff (affPhi a b ha hb) (2 ^ k)‖ = (1 / 2 : ℝ) ^ (k + 1 + d) :=
      norm_eq_p_inv_pow_of_exact_dvd (p := 2)
        (by simpa only [Nat.cast_ofNat] using (hPhi_exact k hk).1)
        (by simpa only [Nat.cast_ofNat, show k + 1 + d + 1 = k + 2 + d by omega] using (hPhi_exact k hk).2)
    have h2 : ‖mahlerCoeff (affPsi a b ha hb) (2 ^ k)‖ = (1 / 2 : ℝ) ^ (k + 1 + d) :=
      norm_eq_p_inv_pow_of_exact_dvd (p := 2)
        (by simpa only [Nat.cast_ofNat] using (hPsi_exact k hk).1)
        (by simpa only [Nat.cast_ofNat, show k + 1 + d + 1 = k + 2 + d by omega] using (hPsi_exact k hk).2)
    have hcancel : ((2 ^ k : ℕ) : ℝ) * (1 / 2 : ℝ) ^ (k + 1 + d) = (1 / 2 : ℝ) ^ (1 + d) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, show k + 1 + d = k + (1 + d) by omega, pow_add,
        ← mul_assoc, ← mul_pow]
      norm_num
    exact ⟨h1, h2, by rw [h1, hcancel], by rw [h2, hcancel]⟩
  -- Helper refuting `Tendsto g atTop (nhds 0)` from constant value `(1/2)^(1+d) > 0` on `n = 2^k`.
  have hrefute : ∀ (g : ℕ → ℝ),
      (∀ k : ℕ, 2 ≤ k → g (2 ^ k) = (1 / 2 : ℝ) ^ (1 + d)) →
      ¬ Tendsto g atTop (nhds 0) := by
    intro g hg htend
    rw [Metric.tendsto_atTop] at htend
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (1 + d) := by positivity
    rcases htend ((1 / 2 : ℝ) ^ (1 + d)) hpos with ⟨N, hN⟩
    set k : ℕ := max N 2
    have hle : N ≤ 2 ^ k := le_trans (le_max_left N 2) (Nat.lt_two_pow_self.le)
    have hlt := hN (2 ^ k) hle
    rw [hg k (le_max_right N 2), Real.dist_eq, sub_zero, abs_of_pos hpos] at hlt
    exact lt_irrefl _ hlt
  refine ⟨hnorms, ?_, ?_, ?_, ?_⟩
  · exact hrefute _ fun k hk => (hnorms k hk).2.2.1
  · exact hrefute _ fun k hk => (hnorms k hk).2.2.2
  · exact hrefute _ fun k hk => by
      rw [Nat.log_pow (by decide : 1 < 2) k]
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using (hnorms k hk).2.2.1
  · exact hrefute _ fun k hk => by
      rw [Nat.log_pow (by decide : 1 < 2) k]
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using (hnorms k hk).2.2.2

/-- **Exact Collatz (`3x + 1`) All-`k` Mahler `C^1`-Obstruction Rigidity**:
for EVERY `k ≥ 2`,
`‖a_{2^k}(Φ)‖_2 == ‖a_{2^k}(Φ⁻¹)‖_2 == (1 / 2)^(k + 2)` (`2^k * ‖a_{2^k}‖_2 = 1 / 4` CONSTANT!),
starkly contrasting with Collatz `T^m`'s exponential `C^ω` decay `‖a_n(T^m)‖_2 ≤ 2^(2 - n / 2^(m-1))`! -/
theorem collatz_Phi_and_Psi_two_pow_mahler_exact :
    (∀ k : ℕ, 2 ≤ k →
      ‖mahlerCoeff Phi (2 ^ k)‖ = (1 / 2 : ℝ) ^ (k + 2) ∧
      ‖mahlerCoeff Psi (2 ^ k)‖ = (1 / 2 : ℝ) ^ (k + 2) ∧
      ((2 ^ k : ℕ) : ℝ) * ‖mahlerCoeff Phi (2 ^ k)‖ = 1 / 4 ∧
      ((2 ^ k : ℕ) : ℝ) * ‖mahlerCoeff Psi (2 ^ k)‖ = 1 / 4) ∧
    (∀ m : ℕ, 1 ≤ m → Tendsto (fun n : ℕ => (n : ℝ) * ‖mahlerCoeff (compStep2^[m]) n‖) atTop (nhds 0)) ∧
    ¬ Tendsto (fun n : ℕ => (n : ℝ) * ‖mahlerCoeff Phi n‖) atTop (nhds 0) ∧
    ¬ Tendsto (fun n : ℕ => (n : ℝ) * ‖mahlerCoeff Psi n‖) atTop (nhds 0) := by
  have h := mahlerCoeff_affPhi_and_affPsi_two_pow_exact_norm (a := 3) (b := 1)
    (by decide) (by decide) (by decide)
  have hd1 : multiplicity 2 ((3 : ℤ) - 1).natAbs = 1 := by
    have : ((3 : ℤ) - 1).natAbs = 2 ^ 1 := by decide
    rw [this, multiplicity_two_pow]
  rw [affPhi_three_one_eq_Phi, affPsi_three_one_eq_Psi, hd1] at h
  refine ⟨fun k hk => ?_, fun m hm => ?_, h.2.1, h.2.2.1⟩
  · have hk' := h.1 k hk
    refine ⟨by simpa only [show k + 1 + 1 = k + 2 by omega] using hk'.1,
      by simpa only [show k + 1 + 1 = k + 2 by omega] using hk'.2.1,
      by simpa only [show (1 / 2 : ℝ) ^ (1 + 1) = 1 / 4 by norm_num] using hk'.2.2.1,
      by simpa only [show (1 / 2 : ℝ) ^ (1 + 1) = 1 / 4 by norm_num] using hk'.2.2.2⟩
  · have heq : compStep2 = affStep2 3 1 (by decide) (by decide) :=
      (funext affStep2_three_one_eq_compStep2).symm
    rw [heq]
    exact tendsto_mul_mahlerCoeff_affStep2_iter_zero (by decide) (by decide) hm

end Part3AllKMahlerRigidity

/-!
===============================================================================
PART 4: UNIVERSAL PRIME-`p` VAN DER PUT BASIS, EXACT CLOSED-FORM SERIES FOR
        `Φ_{a,b}^{-1}` AND `Φ_p^{-1}`, & EXACT ISOMETRY RIGIDITY (`[BP3]`, `[BT4]`)
===============================================================================
-/

section Part4UniversalVanDerPut

/-! ### Universal Prime-`p` Van Der Put Basis & Finite Expansion Engine -/

section VanDerPutEngine

variable {p : ℕ} [Fact (Nat.Prime p)]

/-- The `n`-th Van Der Put coefficient of `f : ℤ_[p] → ℤ_[p]`:
`B_0(f) = f(0)`, and for `n ≥ 1` with `n = m + d * p^k` (`k = ⌊log_p n⌋`, `1 ≤ d < p`, `0 ≤ m < p^k`),
`B_n(f) = f(n) - f(m) = f(m + d * p^k) - f(m)`. -/
noncomputable def vdpCoeff (p : ℕ) [Fact (Nat.Prime p)] (f : ℤ_[p] → ℤ_[p]) (n : ℕ) : ℤ_[p] :=
  if n = 0 then f 0 else f (n : ℤ_[p]) - f ((n % p ^ (Nat.log p n) : ℕ) : ℤ_[p])

/-- The `j`-th Van Der Put indicator basis function `e_j : ℤ_[p] → ℤ_[p]`:
`e_0(x) = 1`, and for `j ≥ 1`, `e_j(x) = 1` if `p^(⌊log_p j⌋ + 1) ∣ (x - j)` and `0` otherwise. -/
noncomputable def vdpBasis (p : ℕ) [Fact (Nat.Prime p)] (j : ℕ) (x : ℤ_[p]) : ℤ_[p] :=
  if j = 0 then 1
  else if (p : ℤ_[p]) ^ (Nat.log p j + 1) ∣ (x - (j : ℤ_[p])) then 1 else 0

theorem vdpCoeff_zero (f : ℤ_[p] → ℤ_[p]) : vdpCoeff p f 0 = f 0 := by
  simp [vdpCoeff]

theorem vdpBasis_zero (x : ℤ_[p]) : vdpBasis p 0 x = 1 := by
  simp [vdpBasis]

theorem vdpBasis_self (j : ℕ) : vdpBasis p j (j : ℤ_[p]) = 1 := by
  unfold vdpBasis
  split_ifs with h0 hd
  · rfl
  · rfl
  · exact absurd (by rw [sub_self]; exact dvd_zero _) hd

/-- Exact base-`p` leading-digit log/mod decomposition:
for `0 ≤ m < p^k` and `1 ≤ d < p`, `Nat.log p (m + d * p^k) = k` and `(m + d * p^k) % p^k = m`. -/
theorem nat_log_and_mod_add_mul_pow {k m d : ℕ} (hm : m < p ^ k) (hd1 : 1 ≤ d) (hdp : d < p) :
    Nat.log p (m + d * p ^ k) = k ∧ (m + d * p ^ k) % p ^ k = m := by
  have hp1 : 1 < p := by have := prime_ge_two_padic (p := p); omega
  have hpk_pos : 0 < p ^ k := Nat.pow_pos prime_pos_padic
  have hge : p ^ k ≤ m + d * p ^ k := by
    calc p ^ k = 1 * p ^ k := (one_mul _).symm
      _ ≤ d * p ^ k := Nat.mul_le_mul_right _ hd1
      _ ≤ m + d * p ^ k := Nat.le_add_left _ _
  have hlt : m + d * p ^ k < p ^ (k + 1) := by
    rw [pow_succ']
    have hmul : (d + 1) * p ^ k ≤ p * p ^ k := Nat.mul_le_mul_right _ (by omega)
    rw [add_mul, one_mul] at hmul
    omega
  have hlog : Nat.log p (m + d * p ^ k) = k := by
    have h1 : k ≤ Nat.log p (m + d * p ^ k) :=
      (Nat.le_log_iff_pow_le hp1 (by omega)).mpr hge
    have h2 : Nat.log p (m + d * p ^ k) < k + 1 :=
      (Nat.log_lt_iff_lt_pow hp1 (by omega)).mpr hlt
    omega
  refine ⟨hlog, ?_⟩
  rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hm]

/-- Exact split form of `vdpCoeff`: for `0 ≤ m < p^k` and `1 ≤ d < p`,
`vdpCoeff p f (m + d * p^k) = f (m + d * p^k) - f m`. -/
theorem vdpCoeff_add_mul_pow (f : ℤ_[p] → ℤ_[p]) {k m d : ℕ}
    (hm : m < p ^ k) (hd1 : 1 ≤ d) (hdp : d < p) :
    vdpCoeff p f (m + d * p ^ k) = f ((m + d * p ^ k : ℕ) : ℤ_[p]) - f (m : ℤ_[p]) := by
  have hpk_pos : 0 < p ^ k := Nat.pow_pos prime_pos_padic
  have hne : m + d * p ^ k ≠ 0 := by nlinarith
  have ⟨hlog, hmod⟩ := nat_log_and_mod_add_mul_pow (p := p) hm hd1 hdp
  unfold vdpCoeff
  simp only [hne, ↓reduceIte, hlog, hmod]

theorem vdpCoeff_add (f g : ℤ_[p] → ℤ_[p]) (n : ℕ) :
    vdpCoeff p (fun x => f x + g x) n = vdpCoeff p f n + vdpCoeff p g n := by
  unfold vdpCoeff; split_ifs <;> ring

theorem vdpCoeff_sub (f g : ℤ_[p] → ℤ_[p]) (n : ℕ) :
    vdpCoeff p (fun x => f x - g x) n = vdpCoeff p f n - vdpCoeff p g n := by
  unfold vdpCoeff; split_ifs <;> ring

theorem vdpCoeff_const_mul (c : ℤ_[p]) (f : ℤ_[p] → ℤ_[p]) (n : ℕ) :
    vdpCoeff p (fun x => c * f x) n = c * vdpCoeff p f n := by
  unfold vdpCoeff; split_ifs <;> ring

/-- Vanishing of `e_j(n)` whenever `n < j`. -/
theorem vdpBasis_nat_eq_zero_of_lt {j n : ℕ} (h : n < j) :
    vdpBasis p j (n : ℤ_[p]) = 0 := by
  have hj0 : j ≠ 0 := by omega
  have hp1 : 1 < p := by have := prime_ge_two_padic (p := p); omega
  unfold vdpBasis
  simp only [hj0, ↓reduceIte]
  split_ifs with hd
  · exfalso
    have hj_lt : j < p ^ (Nat.log p j + 1) := Nat.lt_pow_succ_log_self hp1 j
    have hd_sub : (p : ℤ_[p]) ^ (Nat.log p j + 1) ∣ ((j - n : ℕ) : ℤ_[p]) := by
      have hneg : ((j - n : ℕ) : ℤ_[p]) = -((n : ℤ_[p]) - (j : ℤ_[p])) := by
        rw [Nat.cast_sub h.le]; ring
      rw [hneg]; exact dvd_neg.mpr hd
    have hnat : p ^ (Nat.log p j + 1) ∣ j - n := (p_pow_dvd_natCast_iff (p := p) _ _).mp hd_sub
    have hle := Nat.le_of_dvd (by omega) hnat
    omega
  · rfl

/-- Periodicity of low-order Van Der Put basis functions: for `j < p^k`,
`e_j(m + d * p^k) = e_j(m)`. -/
theorem vdpBasis_add_mul_pow_of_lt {k j m d : ℕ} (hj : j < p ^ k) :
    vdpBasis p j ((m + d * p ^ k : ℕ) : ℤ_[p]) = vdpBasis p j (m : ℤ_[p]) := by
  have hp1 : 1 < p := by have := prime_ge_two_padic (p := p); omega
  unfold vdpBasis
  by_cases hj0 : j = 0
  · simp [hj0]
  · simp only [hj0, ↓reduceIte]
    have hlog_le : Nat.log p j + 1 ≤ k := by
      have := (Nat.log_lt_iff_lt_pow hp1 hj0).mpr hj
      omega
    have hpk_dvd : (p : ℤ_[p]) ^ (Nat.log p j + 1) ∣ ((d * p ^ k : ℕ) : ℤ_[p]) := by
      rw [Nat.cast_mul, Nat.cast_pow]
      exact dvd_mul_of_dvd_right (pow_dvd_pow (p : ℤ_[p]) hlog_le) _
    have hiff : (p : ℤ_[p]) ^ (Nat.log p j + 1) ∣ (((m + d * p ^ k : ℕ) : ℤ_[p]) - (j : ℤ_[p])) ↔
        (p : ℤ_[p]) ^ (Nat.log p j + 1) ∣ ((m : ℤ_[p]) - (j : ℤ_[p])) := by
      constructor
      · intro h1
        have hrew : (m : ℤ_[p]) - (j : ℤ_[p]) =
            (((m + d * p ^ k : ℕ) : ℤ_[p]) - (j : ℤ_[p])) - ((d * p ^ k : ℕ) : ℤ_[p]) := by
          push_cast; ring
        exact hrew ▸ dvd_sub h1 hpk_dvd
      · intro h2
        have hrew : (((m + d * p ^ k : ℕ) : ℤ_[p]) - (j : ℤ_[p])) =
            ((m : ℤ_[p]) - (j : ℤ_[p])) + ((d * p ^ k : ℕ) : ℤ_[p]) := by
          push_cast; ring
        exact hrew ▸ dvd_add h2 hpk_dvd
    simp only [hiff]

/-- **Exact Finite Van Der Put Expansion Theorem (`vdp_finite_expansion`)**:
for EVERY prime `p`, EVERY `f : ℤ_[p] → ℤ_[p]`, and EVERY `n : ℕ`:
`f(n) = ∑_{j=0}^n vdpCoeff p f j * vdpBasis p j n`! -/
theorem vdp_finite_expansion (f : ℤ_[p] → ℤ_[p]) (n : ℕ) :
    f (n : ℤ_[p]) = ∑ j ∈ Finset.range (n + 1), vdpCoeff p f j * vdpBasis p j (n : ℤ_[p]) := by
  have hp1 : 1 < p := by have := prime_ge_two_padic (p := p); omega
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn0 : n = 0
    · subst hn0; simp [vdpCoeff_zero, vdpBasis_zero]
    · set k : ℕ := Nat.log p n
      set m : ℕ := n % p ^ k
      set d : ℕ := n / p ^ k
      have hpk_pos : 0 < p ^ k := Nat.pow_pos prime_pos_padic
      have hpk_le : p ^ k ≤ n := Nat.pow_log_le_self p hn0
      have hn_lt : n < p ^ (k + 1) := Nat.lt_pow_succ_log_self hp1 n
      have hm_lt : m < p ^ k := Nat.mod_lt n hpk_pos
      have hn_eq : n = m + d * p ^ k := by
        dsimp only [m, d]; rw [mul_comm]; exact (Nat.mod_add_div n (p ^ k)).symm
      -- Split `range (n + 1)` into `[0, p^k)` and `[p^k, n]`!
      have hsplit :
          (∑ j ∈ Finset.range (n + 1), vdpCoeff p f j * vdpBasis p j (n : ℤ_[p])) =
          (∑ j ∈ Finset.range (p ^ k), vdpCoeff p f j * vdpBasis p j (n : ℤ_[p])) +
          ∑ j ∈ Finset.Ico (p ^ k) (n + 1), vdpCoeff p f j * vdpBasis p j (n : ℤ_[p]) := by
        have hdisj : Disjoint (Finset.range (p ^ k)) (Finset.Ico (p ^ k) (n + 1)) := by
          rw [Finset.disjoint_left]
          intro j hj1 hj2
          have := Finset.mem_range.mp hj1
          have := (Finset.mem_Ico.mp hj2).1
          omega
        have hunion : Finset.range (p ^ k) ∪ Finset.Ico (p ^ k) (n + 1) = Finset.range (n + 1) := by
          ext j; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
        rw [← Finset.sum_union hdisj, hunion]
      rw [hsplit]
      -- First sum equals `f m` by IH!
      have hlow : (∑ j ∈ Finset.range (p ^ k), vdpCoeff p f j * vdpBasis p j (n : ℤ_[p])) = f (m : ℤ_[p]) := by
        have hcongr :
            (∑ j ∈ Finset.range (p ^ k), vdpCoeff p f j * vdpBasis p j (n : ℤ_[p])) =
            ∑ j ∈ Finset.range (p ^ k), vdpCoeff p f j * vdpBasis p j (m : ℤ_[p]) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [hn_eq, vdpBasis_add_mul_pow_of_lt (p := p) (Finset.mem_range.mp hj)]
        rw [hcongr]
        have htrunc :
            (∑ j ∈ Finset.range (p ^ k), vdpCoeff p f j * vdpBasis p j (m : ℤ_[p])) =
            ∑ j ∈ Finset.range (m + 1), vdpCoeff p f j * vdpBasis p j (m : ℤ_[p]) := by
          symm
          refine Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hnot => ?_
          have hgt : m < j := by simp only [Finset.mem_range] at hnot; omega
          rw [vdpBasis_nat_eq_zero_of_lt (p := p) hgt, mul_zero]
        rw [htrunc, ← ih m (by omega)]
      -- Second sum collapses to the single term `j = n`!
      have hhigh : (∑ j ∈ Finset.Ico (p ^ k) (n + 1), vdpCoeff p f j * vdpBasis p j (n : ℤ_[p])) =
          vdpCoeff p f n := by
        rw [Finset.sum_eq_single n]
        · rw [vdpBasis_self, mul_one]
        · intro j hj hne
          have hjpk : p ^ k ≤ j := (Finset.mem_Ico.mp hj).1
          have hjn : j ≤ n := by have := (Finset.mem_Ico.mp hj).2; omega
          have hj0 : j ≠ 0 := by omega
          have hj_log : Nat.log p j = k := by
            have h1 : k ≤ Nat.log p j := (Nat.le_log_iff_pow_le hp1 hj0).mpr hjpk
            have h2 : Nat.log p j < k + 1 := (Nat.log_lt_iff_lt_pow hp1 hj0).mpr (lt_of_le_of_lt hjn hn_lt)
            omega
          have hbasis0 : vdpBasis p j (n : ℤ_[p]) = 0 := by
            unfold vdpBasis
            simp only [hj0, ↓reduceIte, hj_log]
            split_ifs with hd
            · exfalso
              have hsub : (p : ℤ_[p]) ^ (k + 1) ∣ ((n - j : ℕ) : ℤ_[p]) := by
                rwa [Nat.cast_sub hjn]
              have hnat : p ^ (k + 1) ∣ n - j := (p_pow_dvd_natCast_iff (p := p) _ _).mp hsub
              have hle := Nat.le_of_dvd (by omega) hnat
              omega
            · rfl
          rw [hbasis0, mul_zero]
        · intro hnot; exact absurd (Finset.mem_Ico.mpr ⟨hpk_le, Nat.lt_succ_self n⟩) hnot
      rw [hlow, hhigh]
      unfold vdpCoeff
      simp only [hn0, ↓reduceIte]
      change f (n : ℤ_[p]) = f (m : ℤ_[p]) + (f (n : ℤ_[p]) - f (m : ℤ_[p]))
      ring

/-- **Exact Uniqueness of Van Der Put Coefficients**:
if `f(n) = ∑_{j=0}^n c j * e_j(n)` for all `n : ℕ`, then `c n = vdpCoeff p f n` identically! -/
theorem vdpCoeff_unique (f : ℤ_[p] → ℤ_[p]) (c : ℕ → ℤ_[p])
    (hexp : ∀ n : ℕ, f (n : ℤ_[p]) = ∑ j ∈ Finset.range (n + 1), c j * vdpBasis p j (n : ℤ_[p])) :
    ∀ n : ℕ, c n = vdpCoeff p f n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hEq :
        (∑ j ∈ Finset.range (n + 1), c j * vdpBasis p j (n : ℤ_[p])) =
        ∑ j ∈ Finset.range (n + 1), vdpCoeff p f j * vdpBasis p j (n : ℤ_[p]) :=
      (hexp n).symm.trans (vdp_finite_expansion f n)
    rw [Finset.sum_range_succ, Finset.sum_range_succ, vdpBasis_self, mul_one, mul_one] at hEq
    have hprev :
        (∑ j ∈ Finset.range n, c j * vdpBasis p j (n : ℤ_[p])) =
        ∑ j ∈ Finset.range n, vdpCoeff p f j * vdpBasis p j (n : ℤ_[p]) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [ih j (Finset.mem_range.mp hj)]
    linear_combination hEq - hprev

/-- Exact norm of `((n : ℤ_[p]) - (n % p^(Nat.log p n) : ℤ_[p]))` equals `(1 / p)^(Nat.log p n)` for all `n ≥ 1`. -/
theorem norm_nat_sub_mod_log_pow {n : ℕ} (hn : 1 ≤ n) :
    ‖(n : ℤ_[p]) - ((n % p ^ (Nat.log p n) : ℕ) : ℤ_[p])‖ = (1 / (p : ℝ)) ^ (Nat.log p n) := by
  have hp1 : 1 < p := by have := prime_ge_two_padic (p := p); omega
  set k : ℕ := Nat.log p n
  set m : ℕ := n % p ^ k
  set d : ℕ := n / p ^ k
  have hpk_pos : 0 < p ^ k := Nat.pow_pos prime_pos_padic
  have hpk_le : p ^ k ≤ n := Nat.pow_log_le_self p (by omega)
  have hn_lt : n < p ^ (k + 1) := Nat.lt_pow_succ_log_self hp1 n
  have hd1 : 1 ≤ d := (Nat.le_div_iff_mul_le hpk_pos).mpr (by simpa using hpk_le)
  have hdp : d < p := by
    rw [Nat.div_lt_iff_lt_mul hpk_pos, ← pow_succ']
    exact hn_lt
  have hdiff : (n : ℤ_[p]) - (m : ℤ_[p]) = (d : ℤ_[p]) * (p : ℤ_[p]) ^ k := by
    have hnat : n = m + d * p ^ k := by
      dsimp only [m, d]; rw [mul_comm]; exact (Nat.mod_add_div n (p ^ k)).symm
    have hcast : (n : ℤ_[p]) = (m : ℤ_[p]) + (d : ℤ_[p]) * (p : ℤ_[p]) ^ k := by
      exact_mod_cast hnat
    linear_combination hcast
  have hd_cop : Nat.Coprime (d : ℤ).natAbs p := by
    rw [Int.natAbs_natCast, Nat.coprime_comm]
    exact (Fact.out : Nat.Prime p).coprime_iff_not_dvd.mpr fun hdvd => by
      have hle := Nat.le_of_dvd (by omega) hdvd; omega
  have hd_unit : IsUnit (d : ℤ_[p]) := by
    simpa only [Int.cast_natCast] using isUnit_intCast_of_coprime_p (p := p) hd_cop
  rw [hdiff, norm_mul, norm_pow, (PadicInt.isUnit_iff).mp hd_unit, one_mul, PadicInt.norm_p, one_div]

/-- **Universal `1`-Lipschitz Van Der Put Decay Bound**:
for EVERY `1`-Lipschitz `f : ℤ_[p] → ℤ_[p]` and EVERY `n ≥ 1`,
`‖vdpCoeff p f n‖ ≤ (1 / p)^(Nat.log p n)` and `p^(Nat.log p n) * ‖vdpCoeff p f n‖ ≤ 1`. -/
theorem vdpCoeff_norm_le_of_lipschitz {f : ℤ_[p] → ℤ_[p]}
    (hlip : ∀ x y : ℤ_[p], ‖f x - f y‖ ≤ ‖x - y‖) {n : ℕ} (hn : 1 ≤ n) :
    ‖vdpCoeff p f n‖ ≤ (1 / (p : ℝ)) ^ (Nat.log p n) ∧
    (p : ℝ) ^ (Nat.log p n) * ‖vdpCoeff p f n‖ ≤ 1 := by
  have hn0 : n ≠ 0 := by omega
  have hbound : ‖vdpCoeff p f n‖ ≤ (1 / (p : ℝ)) ^ (Nat.log p n) := by
    unfold vdpCoeff
    simp only [hn0, ↓reduceIte]
    exact (hlip _ _).trans_eq (norm_nat_sub_mod_log_pow (p := p) hn)
  refine ⟨hbound, ?_⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr prime_pos_padic
  have hmul := mul_le_mul_of_nonneg_left hbound (by positivity : (0 : ℝ) ≤ (p : ℝ) ^ (Nat.log p n))
  have hcan : (p : ℝ) ^ (Nat.log p n) * (1 / (p : ℝ)) ^ (Nat.log p n) = 1 := by
    rw [← mul_pow, mul_one_div_cancel hp_pos.ne', one_pow]
  rwa [hcan] at hmul

/-- **Universal Exact Van Der Put Isometry Rigidity (`vdpCoeff_norm_eq_of_isometry`)**:
for EVERY prime `p`, EVERY `p`-adic isometry `f : ℤ_[p] → ℤ_[p]`, and EVERY `n ≥ 1`:
`‖vdpCoeff p f n‖ = (1 / p)^(Nat.log p n)` AND **`p^(Nat.log p n) * ‖vdpCoeff p f n‖ = 1`** IDENTICALLY! -/
theorem vdpCoeff_norm_eq_of_isometry {f : ℤ_[p] → ℤ_[p]}
    (hiso : ∀ x y : ℤ_[p], ‖f x - f y‖ = ‖x - y‖) {n : ℕ} (hn : 1 ≤ n) :
    ‖vdpCoeff p f n‖ = (1 / (p : ℝ)) ^ (Nat.log p n) ∧
    (p : ℝ) ^ (Nat.log p n) * ‖vdpCoeff p f n‖ = 1 := by
  have hn0 : n ≠ 0 := by omega
  have heq : ‖vdpCoeff p f n‖ = (1 / (p : ℝ)) ^ (Nat.log p n) := by
    unfold vdpCoeff
    simp only [hn0, ↓reduceIte]
    rw [hiso, norm_nat_sub_mod_log_pow (p := p) hn]
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr prime_pos_padic
  refine ⟨heq, ?_⟩
  rw [heq, ← mul_pow, mul_one_div_cancel hp_pos.ne', one_pow]

end VanDerPutEngine

/-! ### Universal Prime-`p` Closed-Form Van Der Put Series for `Φ_p^{-1}` and `Φ_{a,b}^{-1}` -/

/-- Number of nonzero base-`p` digits `w_p(n)` of `n : ℕ` (for `p ≥ 2`, `0` otherwise). -/
def nonzeroDigits (p n : ℕ) : ℕ :=
  if h : p ≤ 1 ∨ n = 0 then 0
  else (if n % p = 0 then 0 else 1) + nonzeroDigits p (n / p)
termination_by n
decreasing_by
  exact Nat.div_lt_self (by omega) (by omega)

theorem nonzeroDigits_zero (p : ℕ) : nonzeroDigits p 0 = 0 := by
  unfold nonzeroDigits; simp

theorem nonzeroDigits_add_mul {p : ℕ} (hp : 2 ≤ p) {r : ℕ} (hr : r < p) (q : ℕ) :
    nonzeroDigits p (r + p * q) = (if r = 0 then 0 else 1) + nonzeroDigits p q := by
  by_cases h0 : r + p * q = 0
  · have hr0 : r = 0 := by omega
    have hq0 : q = 0 := by nlinarith
    subst hr0; subst hq0; simp [nonzeroDigits_zero]
  · conv_lhs => unfold nonzeroDigits
    have hnot : ¬ (p ≤ 1 ∨ r + p * q = 0) := by omega
    have hmod : (r + p * q) % p = r := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
    have hdiv : (r + p * q) / p = q := by
      rw [Nat.add_mul_div_left r q (by omega), Nat.div_eq_of_lt hr, zero_add]
    simp only [hnot, ↓reduceDIte, hmod, hdiv]

theorem nonzeroDigits_two_eq_binPopcount (n : ℕ) : nonzeroDigits 2 n = binPopcount n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h0 : n = 0
    · subst h0; simp [nonzeroDigits_zero, binPopcount_zero]
    · by_cases hev : n % 2 = 0
      · obtain ⟨q, rfl⟩ : ∃ q, n = 2 * q := ⟨n / 2, by omega⟩
        have h1 : nonzeroDigits 2 (0 + 2 * q) = nonzeroDigits 2 q := by
          simpa using nonzeroDigits_add_mul (p := 2) (by decide) (r := 0) (by decide) q
        rw [zero_add] at h1
        rw [h1, binPopcount_two_mul, ih q (by omega)]
      · obtain ⟨q, rfl⟩ : ∃ q, n = 2 * q + 1 := ⟨n / 2, by omega⟩
        have h1 : nonzeroDigits 2 (1 + 2 * q) = 1 + nonzeroDigits 2 q := by
          simpa using nonzeroDigits_add_mul (p := 2) (by decide) (r := 1) (by decide) q
        rw [show 2 * q + 1 = 1 + 2 * q by omega, h1, show 1 + 2 * q = 2 * q + 1 by omega,
          binPopcount_two_mul_add_one, ih q (by omega)]
        omega

/-- Uniform-slope prime-`p` Matthews–Watts map (`T_p(x) = x / p` if `p ∣ x`,
`T_p(x) = (a * x + b_r) / p` if `x ≡ r mod p`, `1 ≤ r < p`) matching Report BT `[BT4]`. -/
def uniformPrimeMW (p : ℕ) [Fact (Nat.Prime p)] (a : ℤ) (ha : Nat.Coprime a.natAbs p)
    (b : Fin p → ℤ) (hb0 : b ⟨0, prime_pos_padic⟩ = 0)
    (hcong : ∀ i : Fin p, i.val ≠ 0 → (a * (i.val : ℤ) + b i) % (p : ℤ) = 0) :
    MatthewsWattsMap where
  d := p
  hd := prime_ge_two_padic
  m := fun i => if i.val = 0 then 1 else a
  hm_ne := fun i => by
    split_ifs
    · decide
    · intro ha0
      rw [ha0, Int.natAbs_zero, Nat.coprime_zero_left] at ha
      have := prime_ge_two_padic (p := p); omega
  r := fun i => -(b i)
  hcong := fun i => by
    by_cases hi : i.val = 0
    · have hi0 : i = ⟨0, prime_pos_padic⟩ := Fin.ext hi
      rw [hi0, hb0]; simp
    · simp only [hi, ↓reduceIte, sub_neg_eq_add]
      exact hcong i hi

theorem uniformPrimeMW_isCoprime (p : ℕ) [Fact (Nat.Prime p)] (a : ℤ)
    (ha : Nat.Coprime a.natAbs p) (b : Fin p → ℤ) (hb0 : b ⟨0, prime_pos_padic⟩ = 0)
    (hcong : ∀ i : Fin p, i.val ≠ 0 → (a * (i.val : ℤ) + b i) % (p : ℤ) = 0) :
    (uniformPrimeMW p a ha b hb0 hcong).IsCoprime := by
  intro i
  change Int.gcd (if i.val = 0 then 1 else a) (p : ℤ) = 1
  split_ifs
  · simp
  · rw [Int.gcd_eq_natAbs, Int.natAbs_natCast]; exact ha

/-- Forward conjugacy `Φ_p : ℤ_[p] → ℤ_[p]` of a uniform-slope prime-`p` Matthews–Watts map. -/
noncomputable def uniformPrimePhi (p : ℕ) [Fact (Nat.Prime p)] (a : ℤ)
    (ha : Nat.Coprime a.natAbs p) (b : Fin p → ℤ) (hb0 : b ⟨0, prime_pos_padic⟩ = 0)
    (hcong : ∀ i : Fin p, i.val ≠ 0 → (a * (i.val : ℤ) + b i) % (p : ℤ) = 0) :
    ℤ_[p] → ℤ_[p] :=
  mwPadicConj (uniformPrimeMW p a ha b hb0 hcong) (p := p) rfl

/-- Inverse conjugacy `Φ_p⁻¹ : ℤ_[p] → ℤ_[p]` of a uniform-slope prime-`p` Matthews–Watts map. -/
noncomputable def uniformPrimePsi (p : ℕ) [Fact (Nat.Prime p)] (a : ℤ)
    (ha : Nat.Coprime a.natAbs p) (b : Fin p → ℤ) (hb0 : b ⟨0, prime_pos_padic⟩ = 0)
    (hcong : ∀ i : Fin p, i.val ≠ 0 → (a * (i.val : ℤ) + b i) % (p : ℤ) = 0) :
    ℤ_[p] → ℤ_[p] :=
  mwPadicConjInv (uniformPrimeMW p a ha b hb0 hcong) (p := p) rfl
    (uniformPrimeMW_isCoprime p a ha b hb0 hcong)

/-- Exact branch functional equations of `uniformPrimePsi` (`Φ_p⁻¹`):
1. `Φ_p⁻¹(0) = 0`,
2. `Φ_p⁻¹(p * w) = p * Φ_p⁻¹(w)`,
3. For every nonzero digit `r : Fin p` (`r.val ≠ 0`):
   `a * Φ_p⁻¹(r + p * w) + b r = p * Φ_p⁻¹(w)`. -/
theorem uniformPrimePsi_functional_eqs {p : ℕ} [Fact (Nat.Prime p)] {a : ℤ}
    (ha : Nat.Coprime a.natAbs p) {b : Fin p → ℤ} (hb0 : b ⟨0, prime_pos_padic⟩ = 0)
    (hcong : ∀ i : Fin p, i.val ≠ 0 → (a * (i.val : ℤ) + b i) % (p : ℤ) = 0) :
    let ψ := uniformPrimePsi p a ha b hb0 hcong
    ψ 0 = 0 ∧
    (∀ w : ℤ_[p], ψ ((p : ℤ_[p]) * w) = (p : ℤ_[p]) * ψ w) ∧
    (∀ (r : Fin p), r.val ≠ 0 → ∀ w : ℤ_[p],
      (a : ℤ_[p]) * ψ ((r.val : ℤ_[p]) + (p : ℤ_[p]) * w) + (b r : ℤ_[p]) = (p : ℤ_[p]) * ψ w) := by
  let M := uniformPrimeMW p a ha b hb0 hcong
  have hdp : M.d = p := rfl
  have hcop : M.IsCoprime := uniformPrimeMW_isCoprime p a ha b hb0 hcong
  intro ψ
  have hbranch : ∀ (r : Fin p) (w : ℤ_[p]),
      (M.m r : ℤ_[p]) * ψ ((r.val : ℤ_[p]) + (p : ℤ_[p]) * w) + (b r : ℤ_[p]) =
        (p : ℤ_[p]) * ψ w := by
    intro r w
    set x : ℤ_[p] := ψ ((r.val : ℤ_[p]) + (p : ℤ_[p]) * w)
    have hpx : mwPadicConj M (p := p) hdp x = (r.val : ℤ_[p]) + (p : ℤ_[p]) * w :=
      mwPadicConj_comp_inv M (p := p) hdp hcop _
    have hdig_phi : padicDigit p (mwPadicConj M (p := p) hdp x) = padicDigit p x := by
      have h := padicDigit_padicShift_iter_padicOfDigits (p := p) (mwOrbitDigit M (p := p) hdp x) 0
      simpa only [Function.iterate_zero, id_eq, mwPadicConj, mwOrbitDigit] using h
    have hdig_x : padicDigit p x = r := by
      rw [← hdig_phi, hpx, padicDigit_add_p_mul]
    have hbr_x : mwBranchPadic M (p := p) hdp x = r := Fin.ext (congrArg Fin.val hdig_x)
    have hshift : mwPadicConj M (p := p) hdp (mwPadic M (p := p) hdp x) = w := by
      rw [mwPadicConj_semiconj, hpx, padicShift_add_p_mul]
    have hstep_eq : mwPadic M (p := p) hdp x = ψ w := by
      have := congrArg (mwPadicConjInv M (p := p) hdp hcop) hshift
      rwa [mwPadicConjInv_comp M (p := p) hdp hcop] at this
    have hmul := p_mul_mwPadic M (p := p) hdp x
    rw [hstep_eq, hbr_x] at hmul
    change (p : ℤ_[p]) * ψ w = (M.m r : ℤ_[p]) * x - (-(b r) : ℤ) at hmul
    push_cast at hmul
    linear_combination -hmul
  have hpmul : ∀ w : ℤ_[p], ψ ((p : ℤ_[p]) * w) = (p : ℤ_[p]) * ψ w := fun w => by
    have h0 := hbranch ⟨0, prime_pos_padic⟩ w
    change (1 : ℤ_[p]) * ψ ((0 : ℤ_[p]) + (p : ℤ_[p]) * w) + (b ⟨0, prime_pos_padic⟩ : ℤ_[p]) =
      (p : ℤ_[p]) * ψ w at h0
    rw [hb0, Int.cast_zero, add_zero, zero_add, one_mul] at h0
    exact h0
  have h0 : ψ 0 = 0 := by
    have h := hpmul 0
    rw [mul_zero] at h
    have hsub : ((p : ℤ_[p]) - 1) * ψ 0 = 0 := by linear_combination -h
    have hp1_ne : (p : ℤ_[p]) - 1 ≠ 0 := by
      intro h1
      have hd : (p : ℤ_[p]) ∣ (1 : ℤ_[p]) := ⟨1, by linear_combination -h1⟩
      have hnat : p ∣ 1 := by
        simpa only [pow_one] using
          (p_pow_dvd_natCast_iff (p := p) 1 1).mp (by simpa only [pow_one, Nat.cast_one] using hd)
      have hle := Nat.le_of_dvd (by decide) hnat
      have := prime_ge_two_padic (p := p); omega
    exact (mul_eq_zero.mp hsub).resolve_left hp1_ne
  refine ⟨h0, hpmul, fun r hr w => ?_⟩
  have hr_eq := hbranch r w
  have hm_eq : M.m r = a := by change (if r.val = 0 then 1 else a) = a; simp [hr]
  rw [hm_eq] at hr_eq
  exact hr_eq

/-- **UNIVERSAL PRIME-`p` CLOSED-FORM VAN DER PUT SERIES (`vdpCoeff_uniformPrimePsi_closed_form`, `[BT4]`)**:
for EVERY prime `p`, EVERY uniform-slope coprime Matthews–Watts map `(a, b)`,
EVERY `k : ℕ`, EVERY `0 ≤ m < p^k`, and EVERY nonzero digit `d : Fin p` (`d.val ≠ 0`):
1. In `ℤ_[p]`: **`a^(w_p(m) + 1) * B_{m + d * p^k}(Φ_p⁻¹) = -b_d * p^k`**,
2. In `ℚ_[p]`: **`B_{m + d * p^k}(Φ_p⁻¹) = -b_d * p^k / a^(w_p(m) + 1)`**! -/
theorem vdpCoeff_uniformPrimePsi_closed_form {p : ℕ} [Fact (Nat.Prime p)] {a : ℤ}
    (ha : Nat.Coprime a.natAbs p) {b : Fin p → ℤ} (hb0 : b ⟨0, prime_pos_padic⟩ = 0)
    (hcong : ∀ i : Fin p, i.val ≠ 0 → (a * (i.val : ℤ) + b i) % (p : ℤ) = 0)
    (k m : ℕ) (hm : m < p ^ k) (d : Fin p) (hd : d.val ≠ 0) :
    let ψ := uniformPrimePsi p a ha b hb0 hcong
    (a : ℤ_[p]) ^ (nonzeroDigits p m + 1) * vdpCoeff p ψ (m + d.val * p ^ k) =
      -(b d : ℤ_[p]) * (p : ℤ_[p]) ^ k ∧
    (vdpCoeff p ψ (m + d.val * p ^ k) : ℚ_[p]) =
      -(b d : ℚ_[p]) * (p : ℚ_[p]) ^ k / (a : ℚ_[p]) ^ (nonzeroDigits p m + 1) := by
  intro ψ
  have ⟨hψ0, hpmul, hbranch⟩ := uniformPrimePsi_functional_eqs ha hb0 hcong
  change ψ 0 = 0 at hψ0
  change ∀ w : ℤ_[p], ψ ((p : ℤ_[p]) * w) = (p : ℤ_[p]) * ψ w at hpmul
  change ∀ (r : Fin p), r.val ≠ 0 → ∀ w : ℤ_[p],
    (a : ℤ_[p]) * ψ ((r.val : ℤ_[p]) + (p : ℤ_[p]) * w) + (b r : ℤ_[p]) = (p : ℤ_[p]) * ψ w at hbranch
  have hZ : ∀ (k m : ℕ), m < p ^ k →
      (a : ℤ_[p]) ^ (nonzeroDigits p m + 1) * (ψ ((m + d.val * p ^ k : ℕ) : ℤ_[p]) - ψ (m : ℤ_[p])) =
        -(b d : ℤ_[p]) * (p : ℤ_[p]) ^ k := by
    intro k
    induction k with
    | zero =>
      intro m hm0
      simp only [pow_zero] at hm0 ⊢
      have hm_eq : m = 0 := by omega
      subst hm_eq
      rw [nonzeroDigits_zero, zero_add, pow_one, zero_add, mul_one, Nat.cast_zero, hψ0, sub_zero]
      have h1 := hbranch d hd 0
      rw [mul_zero, add_zero, hψ0, mul_zero] at h1
      linear_combination h1
    | succ k ih =>
      intro m hm_lt
      let r : Fin p := ⟨m % p, Nat.mod_lt m prime_pos_padic⟩
      set q : ℕ := m / p
      have hm_eq : m = r.val + p * q := (Nat.mod_add_div m p).symm
      have hq_lt : q < p ^ k := by
        rw [pow_succ'] at hm_lt
        exact Nat.div_lt_of_lt_mul hm_lt
      have hsum_eq : m + d.val * p ^ (k + 1) = r.val + p * (q + d.val * p ^ k) := by
        rw [hm_eq, pow_succ']; ring
      have hnz : nonzeroDigits p m = (if r.val = 0 then 0 else 1) + nonzeroDigits p q := by
        rw [hm_eq]
        exact nonzeroDigits_add_mul prime_ge_two_padic r.isLt q
      by_cases hr0 : r.val = 0
      · have hnz0 : nonzeroDigits p m = nonzeroDigits p q := by simp [hnz, hr0]
        rw [hnz0, hsum_eq, hr0, zero_add]
        have hm_eq0 : m = p * q := by rw [hm_eq, hr0, zero_add]
        rw [hm_eq0, Nat.cast_mul, Nat.cast_mul, hpmul, hpmul]
        have hih := ih q hq_lt
        calc (a : ℤ_[p]) ^ (nonzeroDigits p q + 1) *
              ((p : ℤ_[p]) * ψ ((q + d.val * p ^ k : ℕ) : ℤ_[p]) - (p : ℤ_[p]) * ψ (q : ℤ_[p]))
            = (p : ℤ_[p]) * ((a : ℤ_[p]) ^ (nonzeroDigits p q + 1) *
                (ψ ((q + d.val * p ^ k : ℕ) : ℤ_[p]) - ψ (q : ℤ_[p]))) := by ring
          _ = (p : ℤ_[p]) * (-(b d : ℤ_[p]) * (p : ℤ_[p]) ^ k) := by rw [hih]
          _ = -(b d : ℤ_[p]) * (p : ℤ_[p]) ^ (k + 1) := by rw [pow_succ']; ring
      · have hnz1 : nonzeroDigits p m = 1 + nonzeroDigits p q := by simp [hnz, hr0]
        rw [hnz1, hsum_eq]
        have hbr1 := hbranch r hr0 ((q + d.val * p ^ k : ℕ) : ℤ_[p])
        have hbr2 := hbranch r hr0 (q : ℤ_[p])
        have hdiff_br : (a : ℤ_[p]) *
            (ψ ((r.val + p * (q + d.val * p ^ k) : ℕ) : ℤ_[p]) - ψ (m : ℤ_[p])) =
            (p : ℤ_[p]) * (ψ ((q + d.val * p ^ k : ℕ) : ℤ_[p]) - ψ (q : ℤ_[p])) := by
          have hc1 : ((r.val + p * (q + d.val * p ^ k) : ℕ) : ℤ_[p]) =
              (r.val : ℤ_[p]) + (p : ℤ_[p]) * ((q + d.val * p ^ k : ℕ) : ℤ_[p]) := by push_cast; rfl
          have hc2 : (m : ℤ_[p]) = (r.val : ℤ_[p]) + (p : ℤ_[p]) * (q : ℤ_[p]) := by
            exact_mod_cast hm_eq
          rw [hc1, hc2]
          linear_combination hbr1 - hbr2
        have hih := ih q hq_lt
        rw [show 1 + nonzeroDigits p q + 1 = (nonzeroDigits p q + 1) + 1 by omega, pow_succ,
          mul_assoc, hdiff_br]
        calc (a : ℤ_[p]) ^ (nonzeroDigits p q + 1) *
              ((p : ℤ_[p]) * (ψ ((q + d.val * p ^ k : ℕ) : ℤ_[p]) - ψ (q : ℤ_[p])))
            = (p : ℤ_[p]) * ((a : ℤ_[p]) ^ (nonzeroDigits p q + 1) *
                (ψ ((q + d.val * p ^ k : ℕ) : ℤ_[p]) - ψ (q : ℤ_[p]))) := by ring
          _ = (p : ℤ_[p]) * (-(b d : ℤ_[p]) * (p : ℤ_[p]) ^ k) := by rw [hih]
          _ = -(b d : ℤ_[p]) * (p : ℤ_[p]) ^ (k + 1) := by rw [pow_succ']; ring
  have hmain : (a : ℤ_[p]) ^ (nonzeroDigits p m + 1) * vdpCoeff p ψ (m + d.val * p ^ k) =
      -(b d : ℤ_[p]) * (p : ℤ_[p]) ^ k := by
    rw [vdpCoeff_add_mul_pow ψ hm (Nat.pos_of_ne_zero hd) d.isLt]
    exact hZ k m hm
  refine ⟨hmain, ?_⟩
  have ha_ne : (a : ℚ_[p]) ≠ 0 := by
    have ha0 : a ≠ 0 := by
      intro h0
      rw [h0, Int.natAbs_zero, Nat.coprime_zero_left] at ha
      have := prime_ge_two_padic (p := p); omega
    exact_mod_cast ha0
  have hQ := congrArg (fun z : ℤ_[p] => (z : ℚ_[p])) hmain
  simp only [PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_neg, PadicInt.coe_intCast,
    PadicInt.coe_natCast] at hQ
  rw [eq_div_iff (pow_ne_zero _ ha_ne)]
  linear_combination hQ

/-- **Exact `2`-Adic Closed-Form Van Der Put Series for `Φ_{a,b}^{-1}` (`[BP3]`)**:
for ALL odd `a, b : ℤ`, ALL `k : ℕ`, and ALL `0 ≤ m < 2^k`:
1. In `ℤ_[2]`: `a^(s_2(m) + 1) * B_{m + 2^k}(Φ_{a,b}^{-1}) = -b * 2^k`,
2. In `ℚ_[2]`: **`B_{m + 2^k}(Φ_{a,b}^{-1}) = -b * 2^k / a^(s_2(m) + 1)`**! -/
theorem vdpCoeff_affPsi_closed_form {a b : ℤ} (ha : Odd a) (hb : Odd b)
    (k m : ℕ) (hm : m < 2 ^ k) :
    (a : ℤ_[2]) ^ (binPopcount m + 1) * vdpCoeff 2 (affPsi a b ha hb) (m + 2 ^ k) =
      -(b : ℤ_[2]) * (2 : ℤ_[2]) ^ k ∧
    (vdpCoeff 2 (affPsi a b ha hb) (m + 2 ^ k) : ℚ_[2]) =
      -(b : ℚ_[2]) * (2 : ℚ_[2]) ^ k / (a : ℚ_[2]) ^ (binPopcount m + 1) := by
  let bv : Fin 2 → ℤ := fun i => if i.val = 0 then 0 else b
  have hbv0 : bv ⟨0, prime_pos_padic (p := 2)⟩ = 0 := rfl
  have hcong : ∀ i : Fin 2, i.val ≠ 0 → (a * (i.val : ℤ) + bv i) % (2 : ℤ) = 0 := by
    intro i hi
    have hi1 : i.val = 1 := by have := i.isLt; omega
    have hbv_i : bv i = b := by fin_cases i; exact absurd rfl hi; rfl
    rw [hbv_i, hi1]
    rcases ha with ⟨ka, rfl⟩; rcases hb with ⟨kb, rfl⟩; omega
  have hmw_eq : uniformPrimeMW 2 a (odd_int_coprime_two ha) bv hbv0 hcong = affTwoMW a b ha hb := by
    unfold uniformPrimeMW affTwoMW
    congr 1
    funext i
    fin_cases i <;> simp [bv]
  have hpsi_eq : uniformPrimePsi 2 a (odd_int_coprime_two ha) bv hbv0 hcong = affPsi a b ha hb := by
    unfold uniformPrimePsi affPsi
    congr 1
  have hgen := vdpCoeff_uniformPrimePsi_closed_form (p := 2) (odd_int_coprime_two ha) hbv0 hcong
    k m hm ⟨1, by decide⟩ (by decide)
  rw [hpsi_eq, nonzeroDigits_two_eq_binPopcount] at hgen
  simpa only [one_mul, bv, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, Nat.cast_ofNat] using hgen

/-- **Exact Collatz (`3x + 1`) Closed-Form Van Der Put Series (`B_{m + 2^k}(Φ⁻¹) = -2^k / 3^{s_2(m) + 1}`)**:
for ALL `k : ℕ` and ALL `0 ≤ m < 2^k`! -/
theorem vdpCoeff_Psi_closed_form (k m : ℕ) (hm : m < 2 ^ k) :
    (3 : ℤ_[2]) ^ (binPopcount m + 1) * vdpCoeff 2 Psi (m + 2 ^ k) = -(2 : ℤ_[2]) ^ k ∧
    (vdpCoeff 2 Psi (m + 2 ^ k) : ℚ_[2]) = -((2 : ℚ_[2]) ^ k) / (3 : ℚ_[2]) ^ (binPopcount m + 1) := by
  have h := vdpCoeff_affPsi_closed_form (a := 3) (b := 1) (by decide) (by decide) k m hm
  rw [affPsi_three_one_eq_Psi] at h
  simpa using h

/-- **Universal All-`n` Van Der Put Isometry Rigidity for ALL Prime-`p` Matthews–Watts Conjugacies
(and `Φ_{a,b}, Φ_{a,b}^{-1}, Φ, Φ⁻¹`)**:
for EVERY prime `p`, EVERY coprime `p`-branch Matthews–Watts map `M`, and EVERY `n ≥ 1`:
- `‖B_n(Φ_M)‖_p = ‖B_n(Φ_M⁻¹)‖_p = (1 / p)^(⌊log_p n⌋)`,
- `p^(⌊log_p n⌋) * ‖B_n(Φ_M)‖_p = p^(⌊log_p n⌋) * ‖B_n(Φ_M⁻¹)‖_p = 1` IDENTICALLY! -/
theorem vdpCoeff_mwPadicConj_and_inv_isometry_rigidity {p : ℕ} [Fact (Nat.Prime p)]
    (M : MatthewsWattsMap) (hdp : M.d = p) (hcop : M.IsCoprime) {n : ℕ} (hn : 1 ≤ n) :
    ‖vdpCoeff p (mwPadicConj M hdp) n‖ = (1 / (p : ℝ)) ^ (Nat.log p n) ∧
    ‖vdpCoeff p (mwPadicConjInv M hdp hcop) n‖ = (1 / (p : ℝ)) ^ (Nat.log p n) ∧
    (p : ℝ) ^ (Nat.log p n) * ‖vdpCoeff p (mwPadicConj M hdp) n‖ = 1 ∧
    (p : ℝ) ^ (Nat.log p n) * ‖vdpCoeff p (mwPadicConjInv M hdp hcop) n‖ = 1 := by
  have h1 := vdpCoeff_norm_eq_of_isometry (p := p) (norm_mwPadicConj_sub M hdp hcop) hn
  have h2 := vdpCoeff_norm_eq_of_isometry (p := p) (norm_mwPadicConjInv_sub M hdp hcop) hn
  exact ⟨h1.1, h2.1, h1.2, h2.2⟩

/-- **Exact `2`-Adic Van Der Put Isometry Rigidity for `Φ_{a,b}`, `Φ_{a,b}^{-1}`, and Collatz `Φ, Φ⁻¹`**:
for EVERY odd `a, b : ℤ` and EVERY `n ≥ 1`,
`‖B_n(Φ_{a,b})‖_2 = ‖B_n(Φ_{a,b}^{-1})‖_2 = (1 / 2)^(Nat.log 2 n)` and `2^(Nat.log 2 n) * ‖B_n‖_2 = 1`! -/
theorem vdpCoeff_affPhi_and_affPsi_isometry_rigidity {a b : ℤ} (ha : Odd a) (hb : Odd b)
    {n : ℕ} (hn : 1 ≤ n) :
    ‖vdpCoeff 2 (affPhi a b ha hb) n‖ = (1 / 2 : ℝ) ^ (Nat.log 2 n) ∧
    ‖vdpCoeff 2 (affPsi a b ha hb) n‖ = (1 / 2 : ℝ) ^ (Nat.log 2 n) ∧
    (2 : ℝ) ^ (Nat.log 2 n) * ‖vdpCoeff 2 (affPhi a b ha hb) n‖ = 1 ∧
    (2 : ℝ) ^ (Nat.log 2 n) * ‖vdpCoeff 2 (affPsi a b ha hb) n‖ = 1 := by
  unfold affPhi affPsi
  simpa only [Nat.cast_ofNat] using
    vdpCoeff_mwPadicConj_and_inv_isometry_rigidity (p := 2) (affTwoMW a b ha hb) rfl
      (affTwoMW_isCoprime ha hb) hn

/-- **Exact Prime-`p` Van Der Put `C^1`-Obstruction Jump Law**:
for EVERY prime `p`, EVERY uniform-slope coprime `(a, b)` with `a ≠ 1`, EVERY nonzero `d : Fin p`,
and EVERY `j < k`: the normalized Van Der Put difference quotients
`B_{p^j + d p^k}(Φ_p⁻¹) / (d p^k)` and `B_{d p^k}(Φ_p⁻¹) / (d p^k)` differ by EXACT `p`-adic norm
`‖((a - 1 : ℤ) : ℚ_[p])‖ > 0` (independent of `j, k`!), proving direct Van Der Put non-`C^1` rigidity! -/
theorem vdpQuot_uniformPrimePsi_jump {p : ℕ} [Fact (Nat.Prime p)] {a : ℤ}
    (ha : Nat.Coprime a.natAbs p) (ha1 : a ≠ 1) {b : Fin p → ℤ}
    (hb0 : b ⟨0, prime_pos_padic⟩ = 0)
    (hcong : ∀ i : Fin p, i.val ≠ 0 → (a * (i.val : ℤ) + b i) % (p : ℤ) = 0)
    (d : Fin p) (hd : d.val ≠ 0) {j k : ℕ} (hjk : j < k) :
    let ψ := uniformPrimePsi p a ha b hb0 hcong
    ‖(vdpCoeff p ψ (p ^ j + d.val * p ^ k) : ℚ_[p]) / ((d.val * p ^ k : ℕ) : ℚ_[p]) -
      (vdpCoeff p ψ (d.val * p ^ k) : ℚ_[p]) / ((d.val * p ^ k : ℕ) : ℚ_[p])‖ =
      ‖((a - 1 : ℤ) : ℚ_[p])‖ ∧
    0 < ‖((a - 1 : ℤ) : ℚ_[p])‖ := by
  intro ψ
  have hp2 : 2 ≤ p := prime_ge_two_padic
  have hpj_lt : p ^ j < p ^ k := Nat.pow_lt_pow_right (by omega) hjk
  have hnz_pow : ∀ n : ℕ, nonzeroDigits p (p ^ n) = 1 := by
    intro n
    induction n with
    | zero =>
      have h1 : 1 = 1 + p * 0 := by omega
      rw [pow_zero, h1, nonzeroDigits_add_mul hp2 (by omega) 0, nonzeroDigits_zero]
      simp
    | succ n ih =>
      rw [pow_succ', show p * p ^ n = 0 + p * p ^ n by omega,
        nonzeroDigits_add_mul hp2 prime_pos_padic (p ^ n)]
      simpa using ih
  have hnz_pj : nonzeroDigits p (p ^ j) = 1 := hnz_pow j
  have hcf1 := (vdpCoeff_uniformPrimePsi_closed_form ha hb0 hcong k (p ^ j) hpj_lt d hd).2
  have hcf0 := (vdpCoeff_uniformPrimePsi_closed_form ha hb0 hcong k 0 (Nat.pow_pos prime_pos_padic) d hd).2
  rw [hnz_pj, show 1 + 1 = 2 by decide] at hcf1
  rw [zero_add, nonzeroDigits_zero, zero_add, pow_one] at hcf0
  have ha_ne : (a : ℚ_[p]) ≠ 0 := by
    have ha0 : a ≠ 0 := by
      intro h0; rw [h0, Int.natAbs_zero, Nat.coprime_zero_left] at ha; omega
    exact_mod_cast ha0
  have hd_ne : (d.val : ℚ_[p]) ≠ 0 := by exact_mod_cast hd
  have hp_ne : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  have hpk_ne : (p : ℚ_[p]) ^ k ≠ 0 := pow_ne_zero k hp_ne
  have hdiff :
      (vdpCoeff p ψ (p ^ j + d.val * p ^ k) : ℚ_[p]) / ((d.val * p ^ k : ℕ) : ℚ_[p]) -
        (vdpCoeff p ψ (d.val * p ^ k) : ℚ_[p]) / ((d.val * p ^ k : ℕ) : ℚ_[p]) =
      ((b d : ℚ_[p]) * ((a - 1 : ℤ) : ℚ_[p])) / ((d.val : ℚ_[p]) * (a : ℚ_[p]) ^ 2) := by
    rw [hcf1, hcf0]
    push_cast
    field_simp [ha_ne, hd_ne, hpk_ne]
    ring
  -- `b d`, `d.val`, and `a` are all `p`-adic units (norm `1`)!
  have ha_norm : ‖(a : ℚ_[p])‖ = 1 := by
    rw [← PadicInt.coe_intCast, ← PadicInt.norm_def]
    exact (PadicInt.isUnit_iff).mp (isUnit_intCast_of_coprime_p (p := p) ha)
  have hd_cop : Nat.Coprime (d.val : ℤ).natAbs p := by
    rw [Int.natAbs_natCast, Nat.coprime_comm]
    exact (Fact.out : Nat.Prime p).coprime_iff_not_dvd.mpr fun hdvd => by
      have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hd) hdvd; have := d.isLt; omega
  have hd_norm : ‖(d.val : ℚ_[p])‖ = 1 := by
    rw [← PadicInt.coe_natCast, ← PadicInt.norm_def]
    exact (PadicInt.isUnit_iff).mp (by simpa using isUnit_intCast_of_coprime_p (p := p) hd_cop)
  have hbd_cop : Nat.Coprime (b d).natAbs p := by
    rw [Nat.coprime_comm]
    refine (Fact.out : Nat.Prime p).coprime_iff_not_dvd.mpr fun hpbd => ?_
    have hZ_bd : (p : ℤ) ∣ b d := Int.natCast_dvd.mpr hpbd
    have hZ_sum : (p : ℤ) ∣ a * (d.val : ℤ) + b d := Int.dvd_of_emod_eq_zero (hcong d hd)
    have hZ_ad : (p : ℤ) ∣ a * (d.val : ℤ) := by
      have := dvd_sub hZ_sum hZ_bd; simpa using this
    have hN_ad : p ∣ a.natAbs * d.val := by
      have := Int.natCast_dvd.mp hZ_ad; simpa [Int.natAbs_mul] using this
    rcases (Fact.out : Nat.Prime p).dvd_mul.mp hN_ad with hpa | hpd
    · have h1 := Nat.dvd_gcd hpa (dvd_refl p); rw [ha.gcd_eq_one] at h1
      have := Nat.le_of_dvd (by decide) h1; omega
    · have := Nat.le_of_dvd (Nat.pos_of_ne_zero hd) hpd; have := d.isLt; omega
  have hbd_norm : ‖(b d : ℚ_[p])‖ = 1 := by
    rw [← PadicInt.coe_intCast, ← PadicInt.norm_def]
    exact (PadicInt.isUnit_iff).mp (isUnit_intCast_of_coprime_p (p := p) hbd_cop)
  refine ⟨?_, ?_⟩
  · rw [hdiff, norm_div, norm_mul, norm_mul, norm_pow, hbd_norm, hd_norm, ha_norm]
    simp
  · rw [norm_pos_iff]
    exact_mod_cast sub_ne_zero.mpr ha1

/-! ### Prime-`p` Linear-Shift Vanishing `a_p(Φ_p⁻¹) = 0` vs Odd-Prime Nonlinear Trap (`[BT4]`) -/

/-- **Universal Prime-`p` Linear-Shift Mahler Vanishing (`[BT4]`)**:
whenever a uniform-slope prime-`p` Matthews–Watts map has linear offsets `b r = c * r` (`c : ℤ`),
its inverse conjugacy satisfies **`mahlerCoeff Φ_p⁻¹ p = 0`** IDENTICALLY! -/
theorem mahlerCoeff_uniformPrimePsi_p_eq_zero_of_linear {p : ℕ} [Fact (Nat.Prime p)] {a c : ℤ}
    (ha : Nat.Coprime a.natAbs p) {b : Fin p → ℤ} (hb0 : b ⟨0, prime_pos_padic⟩ = 0)
    (hcong : ∀ i : Fin p, i.val ≠ 0 → (a * (i.val : ℤ) + b i) % (p : ℤ) = 0)
    (hlin : ∀ r : Fin p, b r = c * (r.val : ℤ)) :
    mahlerCoeff (uniformPrimePsi p a ha b hb0 hcong) p = 0 := by
  set ψ := uniformPrimePsi p a ha b hb0 hcong
  have ⟨hψ0, hpmul, hbranch⟩ := uniformPrimePsi_functional_eqs ha hb0 hcong
  change ψ 0 = 0 at hψ0
  change ∀ w : ℤ_[p], ψ ((p : ℤ_[p]) * w) = (p : ℤ_[p]) * ψ w at hpmul
  change ∀ (r : Fin p), r.val ≠ 0 → ∀ w : ℤ_[p],
    (a : ℤ_[p]) * ψ ((r.val : ℤ_[p]) + (p : ℤ_[p]) * w) + (b r : ℤ_[p]) = (p : ℤ_[p]) * ψ w at hbranch
  have ha_unit : IsUnit (a : ℤ_[p]) := isUnit_intCast_of_coprime_p (p := p) ha
  have hval : ∀ j : ℕ, j ≤ p → (a : ℤ_[p]) * ψ (j : ℤ_[p]) = -(c : ℤ_[p]) * (j : ℤ_[p]) := by
    intro j hj
    by_cases hj0 : j = 0
    · subst hj0; simp [hψ0]
    · by_cases hjp : j = p
      · rw [hjp]
        have h1 : (a : ℤ_[p]) * ψ 1 = -(c : ℤ_[p]) := by
          have hp2 : 1 < p := by have := prime_ge_two_padic (p := p); omega
          have hbr := hbranch ⟨1, hp2⟩ Nat.one_ne_zero 0
          rw [mul_zero, add_zero, hψ0, mul_zero, hlin ⟨1, hp2⟩] at hbr
          push_cast at hbr
          linear_combination hbr
        have hp_eq : ψ (p : ℤ_[p]) = (p : ℤ_[p]) * ψ 1 := by
          simpa only [mul_one] using hpmul 1
        rw [hp_eq]
        linear_combination (p : ℤ_[p]) * h1
      · have hjlt : j < p := by omega
        have hbr := hbranch ⟨j, hjlt⟩ hj0 0
        rw [mul_zero, add_zero, hψ0, mul_zero, hlin ⟨j, hjlt⟩] at hbr
        push_cast at hbr
        linear_combination hbr
  have hmul0 : (a : ℤ_[p]) * mahlerCoeff ψ p = 0 := by
    rw [← mahlerCoeff_const_mul (a : ℤ_[p]) ψ p]
    have hcongr : mahlerCoeff (fun x => (a : ℤ_[p]) * ψ x) p =
        mahlerCoeff (fun x => 0 + (-(c : ℤ_[p])) * x) p := by
      unfold mahlerCoeff
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjp : j ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      dsimp only
      rw [hval j hjp, zero_add]
    rw [hcongr]
    exact mahlerCoeff_affine_eq_zero 0 (-(c : ℤ_[p])) prime_ge_two_padic
  exact (mul_eq_zero.mp hmul0).resolve_left ha_unit.ne_zero

private instance fact_prime_three_mv : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- **Critical Odd-Prime Nonlinear Offset Trap (`[BT4]` Trap 1: `p = 3, a = 4, b = (0, 2, 1)`)**:
contrasting with linear shifts (`a_3 = 0`), the nonlinear `p = 3` map `T(3m) = m, T(3m+1) = 4m+2,
T(3m+2) = 4m+3` has NONZERO `a_3(Φ_3⁻¹) = -9 / 4`, with exact valuation `v_3(a_3) = 2 = 1 + 1`! -/
theorem mahlerCoeff_p3_nonlinear_trap :
    let b : Fin 3 → ℤ := fun i => if i.val = 0 then 0 else if i.val = 1 then 2 else 1
    let ha : Nat.Coprime (4 : ℤ).natAbs 3 := by decide
    let hb0 : b ⟨0, by decide⟩ = 0 := rfl
    let hcong : ∀ i : Fin 3, i.val ≠ 0 → (4 * (i.val : ℤ) + b i) % 3 = 0 := fun i hi => by
      fin_cases i <;> simp_all [b]
    let ψ := uniformPrimePsi 3 4 ha b hb0 hcong
    (4 : ℤ_[3]) * mahlerCoeff ψ 3 = -9 ∧
    mahlerCoeff ψ 3 ≠ 0 ∧
    ‖mahlerCoeff ψ 3‖ = (1 / 3 : ℝ) ^ 2 := by
  intro b ha hb0 hcong ψ
  have ⟨hψ0, hpmul, hbranch⟩ := uniformPrimePsi_functional_eqs ha hb0 hcong
  change ψ 0 = 0 at hψ0
  change ∀ w : ℤ_[3], ψ (3 * w) = 3 * ψ w at hpmul
  change ∀ (r : Fin 3), r.val ≠ 0 → ∀ w : ℤ_[3],
    4 * ψ ((r.val : ℤ_[3]) + 3 * w) + (b r : ℤ_[3]) = 3 * ψ w at hbranch
  have h1 : (4 : ℤ_[3]) * ψ 1 = -2 := by
    have h := hbranch ⟨1, by decide⟩ (by decide) 0
    simp only [Nat.cast_one, mul_zero, add_zero, hψ0, b, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte] at h
    linear_combination h
  have h2 : (4 : ℤ_[3]) * ψ 2 = -1 := by
    have h := hbranch ⟨2, by decide⟩ (by decide) 0
    simp only [Nat.cast_ofNat, mul_zero, add_zero, hψ0, b, show (2 : ℕ) ≠ 0 by decide,
      show (2 : ℕ) ≠ 1 by decide, ↓reduceIte] at h
    linear_combination h
  have h3 : (4 : ℤ_[3]) * ψ 3 = -6 := by
    have hp : ψ 3 = 3 * ψ 1 := by simpa only [mul_one] using hpmul 1
    rw [hp]; linear_combination 3 * h1
  have hmah : (4 : ℤ_[3]) * mahlerCoeff ψ 3 = -9 := by
    unfold mahlerCoeff
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, hψ0]
    have hchoose : Nat.choose 3 0 = 1 ∧ Nat.choose 3 1 = 3 ∧ Nat.choose 3 2 = 3 ∧ Nat.choose 3 3 = 1 := by
      decide
    rw [hchoose.1, hchoose.2.1, hchoose.2.2.1, hchoose.2.2.2]
    norm_num
    linear_combination h3 - 3 * h2 + 3 * h1
  have h4u : IsUnit (4 : ℤ_[3]) := isUnit_intCast_of_coprime_p (p := 3) (by decide)
  have hnorm9 : ‖(-9 : ℤ_[3])‖ = (1 / 3 : ℝ) ^ 2 := by
    rw [norm_neg]
    exact norm_eq_p_inv_pow_of_exact_dvd (p := 3)
      ((p_pow_dvd_natCast_iff (p := 3) 2 9).mpr (by decide))
      (mt (p_pow_dvd_natCast_iff (p := 3) 3 9).mp (by decide))
  have hnorm : ‖mahlerCoeff ψ 3‖ = (1 / 3 : ℝ) ^ 2 := by
    have hn := congrArg norm hmah
    rw [norm_mul, (PadicInt.isUnit_iff).mp h4u, one_mul, hnorm9] at hn
    exact hn
  have hne0 : mahlerCoeff ψ 3 ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hnorm; norm_num at hnorm
  exact ⟨hmah, hne0, hnorm⟩

end Part4UniversalVanDerPut

/-!
===============================================================================
PART 5: MASTER CAPSTONE THEOREM
===============================================================================
-/

section Part5MasterCapstone

/-- **Master Capstone Theorem (`two_adic_mahler_and_van_der_put_master`)**:
Unifies all four unconditional pillars of the `2`-adic Mahler and prime-`p` Van Der Put theory
for generalized Collatz maps `T_{a,b}^m` and their conjugacies `Φ, Φ⁻¹`:
1. **Exact `2`-Adic Mahler Series & Valuation Contrast (`T_{a,b}`, `T_{3,1}`, `T_{5,1}`)**:
   `a_n(T_{a,b}) = (-1)^{n+1} · 2^{n-3} · ((a - 1) n + 2 b)` for all odd `a, b` and `n ≥ 2`;
   Collatz `T_{3,1}` has `v_2(a_n(T)) = n - 2 + v_2(n + 1)` (`= n - 2` iff `n` even), while
   `T_{5,1}` has `v_2(a_n(T_{5,1})) = n - 2` identically for ALL `n ≥ 2`.
2. **Universal `2^m`-Locally-Affine `C^ω(ℤ_2)` Decay (`[BT3]`)**:
   sharp exponential Mahler decay `‖a_n(T_{a,b}^m)‖_2 ≤ 2^(2 - n / 2^(m - 1))` for ALL odd
   `a, b`, ALL `m ≥ 1`, ALL `n ≥ 0` (hence `n * ‖a_n(T_{a,b}^m)‖_2 → 0` exponentially!).
3. **All-`k`, All-Odd-`a ≠ 1` Mahler `C^1`-Obstruction Rigidity for BOTH `Φ_{a,b}` AND `Φ_{a,b}^{-1}` (`[BQ2]`)**:
   for ALL odd `a ≠ 1`, ALL odd `b`, and ALL `k ≥ 2`,
   `‖a_{2^k}(Φ_{a,b})‖_2 = ‖a_{2^k}(Φ_{a,b}^{-1})‖_2 = (1 / 2)^(k + 1 + v_2(a - 1))`
   (Collatz: `(1 / 2)^(k + 2)` identically, `2^k * ‖a_{2^k}‖_2 = 1 / 4`), refuting `n * ‖a_n‖_2 → 0`
   in stark contrast with `T_{a,b}^m ∈ C^ω(ℤ_2)`!
4. **Universal Prime-`p` Van Der Put Basis, Exact Closed Forms, & Isometry Rigidity (`[BP3]`, `[BT4]`)**:
   exact finite expansion `f(n) = ∑_{j ≤ n} B_j(f) e_j(n)`, exact closed forms
   `B_{m + 2^k}(Φ_{a,b}^{-1}) = -b · 2^k / a^(s_2(m) + 1)` (Collatz: `-2^k / 3^(s_2(m) + 1)`)
   and general prime-`p` `B_{m + d p^k}(Φ_p^{-1}) = -b_d · p^k / a^(w_p(m) + 1)`, exact all-`n`
   isometry rigidity `p^(⌊log_p n⌋) * ‖B_n(Φ)‖_p = p^(⌊log_p n⌋) * ‖B_n(Φ⁻¹)‖_p = 1`, and the
   `p = 3` nonlinear-offset trap (`v_3(a_3) = 2` vs `a_p = 0` for linear offsets)! -/
theorem two_adic_mahler_and_van_der_put_master :
    -- (1) Exact Mahler closed form & T_{3,1} vs T_{5,1} valuation contrast
    (∀ (a b : ℤ) (ha : Odd a) (hb : Odd b) (n : ℕ), 2 ≤ n →
      (mahlerCoeff (affStep2 a b ha hb) n : ℚ_[2]) =
        (-1 : ℚ_[2]) ^ (n + 1) * (2 : ℚ_[2]) ^ ((n : ℤ) - 3) *
          (((a - 1 : ℤ) : ℚ_[2]) * (n : ℚ_[2]) + 2 * (b : ℚ_[2]))) ∧
    (∀ n : ℕ, 2 ≤ n →
      ‖mahlerCoeff compStep2 n‖ = (1 / 2 : ℝ) ^ (n - 2 + multiplicity 2 (n + 1)) ∧
      (‖mahlerCoeff compStep2 n‖ = (1 / 2 : ℝ) ^ (n - 2) ↔ Even n) ∧
      ‖mahlerCoeff (affStep2 5 1 (by decide) (by decide)) n‖ = (1 / 2 : ℝ) ^ (n - 2)) ∧
    -- (2) Universal sharp C^ω(ℤ_2) exponential decay of ALL T_{a,b}^m
    (∀ (a b : ℤ) (ha : Odd a) (hb : Odd b) (m : ℕ), 1 ≤ m →
      (∀ n : ℕ, ‖mahlerCoeff ((affStep2 a b ha hb)^[m]) n‖ ≤
        (2 : ℝ) ^ ((2 : ℝ) - (n : ℝ) / (2 : ℝ) ^ (m - 1))) ∧
      Tendsto (fun n : ℕ => (n : ℝ) * ‖mahlerCoeff ((affStep2 a b ha hb)^[m]) n‖) atTop (nhds 0)) ∧
    -- (3) All-k, all-odd-a ≠ 1 Mahler C^1-obstruction rigidity for BOTH Φ_{a,b} & Φ_{a,b}^{-1}
    (∀ (a b : ℤ) (ha : Odd a) (hb : Odd b), a ≠ 1 →
      (∀ k : ℕ, 2 ≤ k →
        ‖mahlerCoeff (affPhi a b ha hb) (2 ^ k)‖ =
          (1 / 2 : ℝ) ^ (k + 1 + multiplicity 2 (a - 1).natAbs) ∧
        ‖mahlerCoeff (affPsi a b ha hb) (2 ^ k)‖ =
          (1 / 2 : ℝ) ^ (k + 1 + multiplicity 2 (a - 1).natAbs)) ∧
      ¬ Tendsto (fun n : ℕ => (n : ℝ) * ‖mahlerCoeff (affPhi a b ha hb) n‖) atTop (nhds 0) ∧
      ¬ Tendsto (fun n : ℕ => (n : ℝ) * ‖mahlerCoeff (affPsi a b ha hb) n‖) atTop (nhds 0)) ∧
    (∀ k : ℕ, 2 ≤ k →
      ‖mahlerCoeff Phi (2 ^ k)‖ = (1 / 2 : ℝ) ^ (k + 2) ∧
      ‖mahlerCoeff Psi (2 ^ k)‖ = (1 / 2 : ℝ) ^ (k + 2)) ∧
    -- (4) Universal prime-p Van Der Put expansion, closed-form series, & exact isometry rigidity
    (∀ (p : ℕ) [Fact (Nat.Prime p)] (f : ℤ_[p] → ℤ_[p]) (n : ℕ),
      f (n : ℤ_[p]) = ∑ j ∈ Finset.range (n + 1), vdpCoeff p f j * vdpBasis p j (n : ℤ_[p])) ∧
    (∀ (k m : ℕ), m < 2 ^ k →
      (vdpCoeff 2 Psi (m + 2 ^ k) : ℚ_[2]) = -((2 : ℚ_[2]) ^ k) / (3 : ℚ_[2]) ^ (binPopcount m + 1)) ∧
    (∀ (p : ℕ) [Fact (Nat.Prime p)] (M : MatthewsWattsMap) (hdp : M.d = p) (hcop : M.IsCoprime)
      (n : ℕ), 1 ≤ n →
      (p : ℝ) ^ (Nat.log p n) * ‖vdpCoeff p (mwPadicConj M hdp) n‖ = 1 ∧
      (p : ℝ) ^ (Nat.log p n) * ‖vdpCoeff p (mwPadicConjInv M hdp hcop) n‖ = 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b ha hb n hn
    exact (mahlerCoeff_affStep2_closed_form ha hb hn).2.2
  · intro n hn
    have h3 := mahlerCoeff_compStep2_exact_and_valuation hn
    have h5 := mahlerCoeff_T51_exact_and_valuation hn
    exact ⟨h3.2.1, h3.2.2, h5.2⟩
  · intro a b ha hb m hm
    exact ⟨fun n => (mahlerCoeff_affStep2_iter_decay ha hb hm n).2.2,
      tendsto_mul_mahlerCoeff_affStep2_iter_zero ha hb hm⟩
  · intro a b ha hb ha1
    have h := mahlerCoeff_affPhi_and_affPsi_two_pow_exact_norm ha hb ha1
    exact ⟨fun k hk => ⟨(h.1 k hk).1, (h.1 k hk).2.1⟩, h.2.1, h.2.2.1⟩
  · intro k hk
    have h := collatz_Phi_and_Psi_two_pow_mahler_exact.1 k hk
    exact ⟨h.1, h.2.1⟩
  · intro p _ f n
    exact vdp_finite_expansion f n
  · intro k m hm
    exact (vdpCoeff_Psi_closed_form k m hm).2
  · intro p _ M hdp hcop n hn
    have h := vdpCoeff_mwPadicConj_and_inv_isometry_rigidity M hdp hcop hn
    exact ⟨h.2.2.1, h.2.2.2⟩

end Part5MasterCapstone

end TwoAdicMahlerAndVanDerPut

end
