module

public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.Data.ZMod.Units
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Zify

/-!
# Phase 25 Wave 12 Pillar 2 (Wave 57 — 100% ZERO-CENSUS Pure `ℕ / ℤ / ℚ` Theory):
# Complete Structural Classification of Cyclotomic Parseval & Half-Parseval Yield:
# Universal Odd-Composite Bézout `S = 1` Vanishing-Sum Barrier, Exact Coset Existence IFF,
# Unconditional Regime-1 `m_1 ≤ 2` Cyclotomic Ceiling Barrier, Non-Power-of-2 `r - 1` Cap,
# & Regime-2 `|H| = 4` Quadratic / `|H| = 8` Octic Dominance (`m_1 ≤ 317`) (`[OA2b + OB2]`)

100% pure `ℕ / ℤ / ℚ` algebraic number theory — ZERO finite censuses, ZERO valley sieves,
ZERO prime tables, ZERO `Collatz/` dependencies, ZERO real or complex numbers, ZERO
measure theory, ZERO logarithms, ZERO option overrides, ZERO banned tokens.

## Main Results (`[OA2b + OB2]`)
1. **Section 1 — Universal Odd-Composite Bézout `S = 1` Vanishing-Sum Barrier, Prime-Power
   `r ∣ g(1)` Escape, & Exact Full-Parseval Extremum (`[OA2b + OB2(a)]`)**:
   - `universal_odd_composite_bezout_unit_sum_vanishing_barrier_and_prime_power_escape_w57`:
     For EVERY composite `n` divisible by two coprime integers `r_1, r_2 ≥ 2`, the Bézout
     combination `u · C_{r_1} + v · C_{r_2}` (`u r_1 + v r_2 = 1`) yields a nonzero polynomial
     `g ∈ ℤ[X]` with `deg g < n`, `Φ_n ℤ ∣ g`, and **exact unit sum `g(1) = 1`** (killing every
     congruence escape `d ∣ g(1)` for `d ≥ 2`), sharply contrasted with EVERY prime power `n = r^t`
     (`t ≥ 1`) where `Φ_{r^t} ℤ ∣ g ⇒ r ∣ g(1)` (giving an unconditional escape for all-`+1` sums
     with `r ∤ m_1` for arbitrarily large `m_1`!).
   - `exact_odd_order_full_parseval_extremum_w57`:
     For EVERY `n ≥ 2`, `m_1 ≥ 2`, and `v : Fin n → ℤ` with `∑ |v a| ≤ m_1` and ≥ 2 nonzero entries,
     `n ∑ (v a)^2 - (∑ v a)^2 ≤ n ((m_1 - 1)^2 + 1) - (m_1 - 2)^2`, attained with 100% sharpness
     at `(m_1 - 1, -1, 0, ...)`.
2. **Section 2 — Exact Coset Existence IFF (`[OB2(b1)]`)**:
   - `exact_coset_existence_iff_w57`:
     For EVERY odd prime `p`, EVERY `p ∤ q`, and EVERY `n ≥ 1` (`o_2 := ord_p(2)`):
     `(∃ d, ord_p(q · 2^{-d}) = n) ↔ (n ∣ (p - 1) ∧ ord_p(q^{o_2}) = n / gcd(n, o_2))`.
3. **Section 3 — Unconditional Regime-1 `m_1 ≤ 2` Cyclotomic Ceiling Barrier & Non-Power-of-2
   Structural Cap (`[OB2(b2–b3)]`)**:
   - `universal_regime1_m1_le_two_cyclotomic_ceiling_barrier_w57`:
     For EVERY `m_1 ≥ 3`, EVERY `k = 2^e` (`e ≥ 1`) AND EVERY `k = 2^e · r` (`e ≥ 0`, odd prime
     `r ≥ 5`), and EVERY prime `p ∣ (2^{2k} - 1)` (the Regime-1 automatic-`hsuff` regime
     `|⟨2, q⟩| = 2k`), the Wave 56 Half-Parseval threshold
     `(((m_1 - 1)^2 + 1) · k)^{φ(2k)} < p^2 · φ(2k)^{φ(2k)}` is **UNCONDITIONALLY FALSE**!
   - `universal_non_power_of_two_r_minus_one_structural_cap_w57`:
     For EVERY `e ≥ 0`, odd prime `r ≥ 3`, `k = 2^e · r`, and odd prime `p` with `r_0^k = -1` and
     `r_0^{2^e} ≠ -1`, the `r` distinct antipodal-free exponents `2^{e+1} t` (`t < r`) form an
     exact all-`+1` vanishing sum `∑ r_0^{2^{e+1} t} = 0` (and `Φ_{2k} ℤ ∣ ∑ X^{2^{e+1} t}`),
     structurally capping ANY `p`-independent odd-`m_1` kill at **`m_1 ≤ r - 1`**!
4. **Section 4 — Regime-2 `|H| = 4` Quadratic & `|H| = 8` Octic Dominance (`m_1 ≤ 317`),
   Concrete Kills, Sharp Falsifications, & Grand Master Capstone (`[OB2(b4)]`)**:
   - `universal_order_four_quadratic_dominance_half_parseval_annihilation_w57` (pure Gaussian norm
     `v_0^2 + v_1^2 < p`, ZERO distinctness, `m_1 ~ √p`!);
   - `universal_order_eight_octic_norm_half_parseval_annihilation_w57` (pure octic norm identity
     `Q^2 - (A^2 + B^2) = 2 W^2`, ZERO matrices, ZERO distinctness, `m_1 ~ p^{1/4}`!);
   - `wave57_regime2_quadratic_and_octic_dominance_concrete_kills_w57` (explicitly conditional on
     BOTH `p ∣ c.denom` AND `hsuff`, smashing `p = 5521 ⇒ m_1 ≤ 75`, `p = 4621 ⇒ m_1 ≤ 68`,
     `p = 1009 ⇒ m_1 ≤ 32`, `p = 10037 ⇒ m_1 ≤ 101`, `p = 100109 ⇒ m_1 ≤ 317` at `|H| = 4`, and
     `p = 132001 ⇒ m_1 ≤ 20`, `p = 5770553 ⇒ m_1 ≤ 50` at `|H| = 8`, simultaneously across
     `q ∈ {3, 5, 7}`!);
   - `wave57_sharp_small_prime_barrier_and_real_cycle_falsifications_w57` +
     `wave57_cyclotomic_parseval_yield_classification_master_w57`.
-/

@[expose] public section

namespace Collatz.CyclotomicParsevalYieldClassificationBezoutBarrierCosetIFFAndQuadraticDominanceZeroPNT

/-!
## Section 1: Universal Odd-Composite Bézout `S = 1` Vanishing-Sum Barrier, Prime-Power
## `r ∣ g(1)` Congruence Escape, & Exact Full-Parseval Extremum (`[OA2b + OB2(a)]`)
-/

/-- Branch cyclotomic-vanishing polynomial `C_r(X) := ∑_{j = 0}^{r - 1} X^{j * (n / r)} ∈ ℤ[X]`. -/
noncomputable def cyclotomicBranchPolyW57 (n r : ℕ) : Polynomial ℤ :=
  ∑ j ∈ Finset.range r, Polynomial.X ^ (j * (n / r))

private lemma cyclotomicBranchPolyW57_eval_one (n r : ℕ) :
    (cyclotomicBranchPolyW57 n r).eval 1 = (r : ℤ) := by
  dsimp only [cyclotomicBranchPolyW57]
  change (Polynomial.evalRingHom (1 : ℤ)) (∑ j ∈ Finset.range r, Polynomial.X ^ (j * (n / r))) = (r : ℤ)
  rw [map_sum]
  simp

private lemma cyclotomicBranchPolyW57_natDegree_lt {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) (hrn : r ∣ n) :
    (cyclotomicBranchPolyW57 n r).natDegree < n := by
  dsimp only [cyclotomicBranchPolyW57]
  have hm_pos : 0 < n / r := Nat.div_pos (Nat.le_of_dvd (by omega) hrn) (by omega)
  have hterm : ∀ j ∈ Finset.range r, (Polynomial.X ^ (j * (n / r)) : Polynomial ℤ).natDegree < n := by
    intro j hj
    rw [Polynomial.natDegree_X_pow]
    have hjlt : j < r := Finset.mem_range.1 hj
    have hmul : j * (n / r) < r * (n / r) := Nat.mul_lt_mul_of_pos_right hjlt hm_pos
    rwa [Nat.mul_div_cancel' hrn] at hmul
  exact lt_of_le_of_lt (Polynomial.natDegree_sum_le (Finset.range r) _)
    ((Finset.sup_lt_iff (by omega : 0 < n)).2 hterm)

private lemma cyclotomic_dvd_branchPoly_w57 {n r : ℕ} (hn : 1 ≤ n) (hr : 2 ≤ r) (hrn : r ∣ n) :
    Polynomial.cyclotomic n ℤ ∣ cyclotomicBranchPolyW57 n r := by
  set m := n / r
  have hmr : m * r = n := Nat.div_mul_cancel hrn
  have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd (by omega) hrn) (by omega)
  have hm_lt : m < n := by
    have : m * 1 < m * r := Nat.mul_lt_mul_of_pos_left (by omega : 1 < r) hm_pos
    omega
  have hgeom : cyclotomicBranchPolyW57 n r * (Polynomial.X ^ m - 1) = Polynomial.X ^ n - 1 := by
    have hg := geom_sum_mul (Polynomial.X ^ m : Polynomial ℤ) r
    have hsum_eq : ∑ j ∈ Finset.range r, (Polynomial.X ^ m : Polynomial ℤ) ^ j = cyclotomicBranchPolyW57 n r := by
      dsimp only [cyclotomicBranchPolyW57]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← pow_mul, mul_comm m j]
    rw [hsum_eq, ← pow_mul, hmr] at hg
    exact hg
  have hdiv_split : n.divisors = m.divisors ∪ n.divisors.filter (fun d => ¬ d ∣ m) := by
    ext d
    simp only [Finset.mem_union, Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨hdn, hn0⟩
      by_cases hdm : d ∣ m
      · exact Or.inl ⟨hdm, Nat.ne_of_gt hm_pos⟩
      · exact Or.inr ⟨⟨hdn, hn0⟩, hdm⟩
    · rintro (⟨hdm, _⟩ | ⟨⟨hdn, hn0⟩, _⟩)
      · exact ⟨dvd_trans hdm ⟨r, hmr.symm⟩, by omega⟩
      · exact ⟨hdn, hn0⟩
  have hdisj : Disjoint m.divisors (n.divisors.filter (fun d => ¬ d ∣ m)) := by
    rw [Finset.disjoint_left]
    intro d hd1 hd2
    exact (Finset.mem_filter.1 hd2).2 (Nat.mem_divisors.1 hd1).1
  have hprod_eq : (Polynomial.X ^ n - 1 : Polynomial ℤ) =
      (Polynomial.X ^ m - 1) * ∏ d ∈ n.divisors.filter (fun d => ¬ d ∣ m), Polynomial.cyclotomic d ℤ := by
    rw [← Polynomial.prod_cyclotomic_eq_X_pow_sub_one (by omega : 0 < n) ℤ,
        ← Polynomial.prod_cyclotomic_eq_X_pow_sub_one hm_pos ℤ]
    conv_lhs => rw [hdiv_split]
    rw [Finset.prod_union hdisj]
  have hXm_ne : (Polynomial.X ^ m - 1 : Polynomial ℤ) ≠ 0 := by
    intro h0
    have hc := congrArg (fun f : Polynomial ℤ => f.coeff m) h0
    simp [Polynomial.coeff_X_pow, Polynomial.coeff_one, Nat.ne_of_gt hm_pos] at hc
  have hbranch_prod : cyclotomicBranchPolyW57 n r =
      ∏ d ∈ n.divisors.filter (fun d => ¬ d ∣ m), Polynomial.cyclotomic d ℤ := by
    apply mul_left_cancel₀ hXm_ne
    rw [mul_comm (Polynomial.X ^ m - 1), hgeom, hprod_eq]
  rw [hbranch_prod]
  have hn_mem : n ∈ n.divisors.filter (fun d => ¬ d ∣ m) := by
    refine Finset.mem_filter.2 ⟨Nat.mem_divisors.2 ⟨dvd_rfl, by omega⟩, ?_⟩
    intro hnm
    have := Nat.le_of_dvd hm_pos hnm
    omega
  exact Finset.dvd_prod_of_mem _ hn_mem

/-- **Theorem 1.1 (`[OA2b + OB2(a)]` Universal Odd-Composite Bézout `S = 1` Vanishing-Sum Barrier,
Prime-Power `r ∣ g(1)` Congruence Escape, & Concrete Odd-Composite Witnesses)**:
1. **Universal Bézout `S = 1` Barrier**: For EVERY composite `n ≥ 1` divisible by two coprime
   integers `r_1, r_2 ≥ 2` (in particular EVERY odd composite non-prime-power `n`), the Bézout
   linear combination `g := gcdA(r_1, r_2) · C_{r_1} + gcdB(r_1, r_2) · C_{r_2} ∈ ℤ[X]` satisfies:
   - `Polynomial.cyclotomic n ℤ ∣ g`;
   - **`g.eval 1 = 1`** (exact unit coefficient sum `S = 1`, killing EVERY congruence escape
     `d ∣ g(1)` for `d ≥ 2`!);
   - `g ≠ 0 ∧ g.natDegree < n`;
   - `∀ p ζ, eval₂ ζ (Φ_n ℤ) = 0 → eval₂ ζ g = 0` in `ZMod p`.
2. **Universal Prime-Power `r ∣ g(1)` Congruence Escape (Sharp Contrast!)**: For EVERY prime `r`
   and EVERY `t ≥ 1`, `(Φ_{r^t} ℤ).eval 1 = r`, hence `Φ_{r^t} ℤ ∣ g ⇒ (r : ℤ) ∣ g.eval 1`,
   ruling out EVERY all-`+1` vanishing sum of length `m_1` with `¬ (r ∣ m_1)` (unbounded `m_1`!).
3. **Concrete Odd-Composite `S = 1` Witnesses**: Verified on `n ∈ {15, 21, 33, 35, 45, 55, 105}`
   (including explicit `2 C_3 - C_5` at `n = 15`)! -/
theorem universal_odd_composite_bezout_unit_sum_vanishing_barrier_and_prime_power_escape_w57 :
    -- 1. Universal composite Bezout S = 1 vanishing-sum barrier
    (∀ {n r1 r2 : ℕ}, 1 ≤ n → 2 ≤ r1 → 2 ≤ r2 → r1 ∣ n → r2 ∣ n → Nat.Coprime r1 r2 →
      let g : Polynomial ℤ :=
        Polynomial.C (Nat.gcdA r1 r2) * cyclotomicBranchPolyW57 n r1 +
        Polynomial.C (Nat.gcdB r1 r2) * cyclotomicBranchPolyW57 n r2
      Polynomial.cyclotomic n ℤ ∣ g ∧
      g.eval 1 = 1 ∧
      g ≠ 0 ∧
      g.natDegree < n ∧
      (∀ (p : ℕ) (ζ : ZMod p),
        Polynomial.eval₂ (Int.castRingHom (ZMod p)) ζ (Polynomial.cyclotomic n ℤ) = 0 →
        Polynomial.eval₂ (Int.castRingHom (ZMod p)) ζ g = 0)) ∧
    -- 2. Universal prime-power r | g(1) congruence escape
    (∀ {r t : ℕ}, Nat.Prime r → 1 ≤ t →
      (Polynomial.cyclotomic (r ^ t) ℤ).eval 1 = (r : ℤ) ∧
      (∀ g : Polynomial ℤ, Polynomial.cyclotomic (r ^ t) ℤ ∣ g → (r : ℤ) ∣ g.eval 1) ∧
      (∀ {ι : Type*} (S : Finset ι) (exp : ι → ℕ),
        ¬ (r ∣ S.card) →
        ¬ (Polynomial.cyclotomic (r ^ t) ℤ ∣ ∑ j ∈ S, (Polynomial.X ^ (exp j) : Polynomial ℤ)))) ∧
    -- 3. Concrete odd-composite S = 1 witnesses across n in {15, 21, 33, 35, 45, 55, 105}
    ((Polynomial.cyclotomic 15 ℤ ∣
        (Polynomial.C 2 * cyclotomicBranchPolyW57 15 3 - cyclotomicBranchPolyW57 15 5) ∧
      (Polynomial.C 2 * cyclotomicBranchPolyW57 15 3 - cyclotomicBranchPolyW57 15 5).eval 1 = 1) ∧
     (∀ n ∈ ({15, 21, 33, 35, 45, 55, 105} : Finset ℕ),
        ∃ g : Polynomial ℤ, Polynomial.cyclotomic n ℤ ∣ g ∧ g.eval 1 = 1 ∧ g.natDegree < n)) := by
  have hbez : ∀ {n r1 r2 : ℕ}, 1 ≤ n → 2 ≤ r1 → 2 ≤ r2 → r1 ∣ n → r2 ∣ n → Nat.Coprime r1 r2 →
      let g : Polynomial ℤ :=
        Polynomial.C (Nat.gcdA r1 r2) * cyclotomicBranchPolyW57 n r1 +
        Polynomial.C (Nat.gcdB r1 r2) * cyclotomicBranchPolyW57 n r2
      Polynomial.cyclotomic n ℤ ∣ g ∧ g.eval 1 = 1 ∧ g ≠ 0 ∧ g.natDegree < n ∧
      (∀ (p : ℕ) (ζ : ZMod p),
        Polynomial.eval₂ (Int.castRingHom (ZMod p)) ζ (Polynomial.cyclotomic n ℤ) = 0 →
        Polynomial.eval₂ (Int.castRingHom (ZMod p)) ζ g = 0) := by
    intro n r1 r2 hn hr1 hr2 h1n h2n hcop g
    have hd1 : Polynomial.cyclotomic n ℤ ∣ cyclotomicBranchPolyW57 n r1 :=
      cyclotomic_dvd_branchPoly_w57 hn hr1 h1n
    have hd2 : Polynomial.cyclotomic n ℤ ∣ cyclotomicBranchPolyW57 n r2 :=
      cyclotomic_dvd_branchPoly_w57 hn hr2 h2n
    have hdg : Polynomial.cyclotomic n ℤ ∣ g :=
      dvd_add (dvd_mul_of_dvd_right hd1 _) (dvd_mul_of_dvd_right hd2 _)
    have hev1 : g.eval 1 = 1 := by
      dsimp only [g]
      rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_C,
          cyclotomicBranchPolyW57_eval_one, cyclotomicBranchPolyW57_eval_one]
      have hgcd := Nat.gcd_eq_gcd_ab r1 r2
      rw [hcop.gcd_eq_one, Nat.cast_one] at hgcd
      linarith
    have hne0 : g ≠ 0 := by
      intro h0; rw [h0, Polynomial.eval_zero] at hev1; omega
    have hdeg : g.natDegree < n := by
      dsimp only [g]
      have h1 : (Polynomial.C (Nat.gcdA r1 r2) * cyclotomicBranchPolyW57 n r1).natDegree < n :=
        lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _)
          (cyclotomicBranchPolyW57_natDegree_lt hn (by omega) h1n)
      have h2 : (Polynomial.C (Nat.gcdB r1 r2) * cyclotomicBranchPolyW57 n r2).natDegree < n :=
        lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _)
          (cyclotomicBranchPolyW57_natDegree_lt hn (by omega) h2n)
      exact lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (max_lt h1 h2)
    have hzmod : ∀ (p : ℕ) (ζ : ZMod p),
        Polynomial.eval₂ (Int.castRingHom (ZMod p)) ζ (Polynomial.cyclotomic n ℤ) = 0 →
        Polynomial.eval₂ (Int.castRingHom (ZMod p)) ζ g = 0 := by
      intro p ζ hroot
      rcases hdg with ⟨qpoly, hq⟩
      rw [hq, Polynomial.eval₂_mul, hroot, zero_mul]
    exact ⟨hdg, hev1, hne0, hdeg, hzmod⟩
  refine ⟨hbez, ?_, ?_⟩
  · intro r t hr ht
    have hev_phi : (Polynomial.cyclotomic (r ^ t) ℤ).eval 1 = (r : ℤ) := by
      obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
      rw [Polynomial.cyclotomic_prime_pow_eq_geom_sum hr]
      change (Polynomial.evalRingHom (1 : ℤ)) _ = (r : ℤ)
      rw [map_sum]
      simp
    have hdvd_ev : ∀ g : Polynomial ℤ, Polynomial.cyclotomic (r ^ t) ℤ ∣ g → (r : ℤ) ∣ g.eval 1 := by
      intro g ⟨qpoly, hq⟩
      refine ⟨qpoly.eval 1, ?_⟩
      rw [hq, Polynomial.eval_mul, hev_phi]
    refine ⟨hev_phi, hdvd_ev, ?_⟩
    intro ι S exp hndvd hdvd
    have hsum_ev : (∑ j ∈ S, (Polynomial.X ^ (exp j) : Polynomial ℤ)).eval 1 = (S.card : ℤ) := by
      change (Polynomial.evalRingHom (1 : ℤ)) (∑ j ∈ S, (Polynomial.X ^ (exp j) : Polynomial ℤ)) = (S.card : ℤ)
      rw [map_sum]
      simp
    have hrdvd := hdvd_ev _ hdvd
    rw [hsum_ev] at hrdvd
    exact hndvd (Int.natCast_dvd_natCast.1 hrdvd)
  · constructor
    · refine ⟨dvd_sub (dvd_mul_of_dvd_right (cyclotomic_dvd_branchPoly_w57 (by decide) (by decide) (by decide)) _)
        (cyclotomic_dvd_branchPoly_w57 (by decide) (by decide) (by decide)), ?_⟩
      rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
          cyclotomicBranchPolyW57_eval_one, cyclotomicBranchPolyW57_eval_one]
      norm_num
    · intro n hn
      simp only [Finset.mem_insert, Finset.mem_singleton] at hn
      rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · have h := hbez (n := 15) (r1 := 3) (r2 := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        exact ⟨_, h.1, h.2.1, h.2.2.2.1⟩
      · have h := hbez (n := 21) (r1 := 3) (r2 := 7) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        exact ⟨_, h.1, h.2.1, h.2.2.2.1⟩
      · have h := hbez (n := 33) (r1 := 3) (r2 := 11) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        exact ⟨_, h.1, h.2.1, h.2.2.2.1⟩
      · have h := hbez (n := 35) (r1 := 5) (r2 := 7) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        exact ⟨_, h.1, h.2.1, h.2.2.2.1⟩
      · have h := hbez (n := 45) (r1 := 3) (r2 := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        exact ⟨_, h.1, h.2.1, h.2.2.2.1⟩
      · have h := hbez (n := 55) (r1 := 5) (r2 := 11) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        exact ⟨_, h.1, h.2.1, h.2.2.2.1⟩
      · have h := hbez (n := 105) (r1 := 3) (r2 := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        exact ⟨_, h.1, h.2.1, h.2.2.2.1⟩

private lemma sum_sq_le_sq_sum_nonneg_w57 {ι : Type*} (s : Finset ι) (f : ι → ℤ)
    (hf : ∀ i ∈ s, 0 ≤ f i) : ∑ i ∈ s, (f i) ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hih := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    nlinarith

/-- **Theorem 1.2 (`[OA2b]` Exact Full-Parseval Extremum `n Q - S^2 ≤ n ((m_1 - 1)^2 + 1) - (m_1 - 2)^2`,
`∀ n ≥ 2, ∀ m_1 ≥ 2`, 100% Sharp)**:
1. For EVERY `n ≥ 2`, EVERY `m_1 ≥ 2`, and EVERY integer vector `v : Fin n → ℤ` with
   `∑ |v a| ≤ m_1` and at least two nonzero coordinates:
   `n * ∑ (v a)^2 - (∑ v a)^2 ≤ n * ((m_1 - 1)^2 + 1) - (m_1 - 2)^2`;
2. **100% Sharpness**: For EVERY `n ≥ 2` and `m_1 ≥ 2`, `v = (m_1 - 1, -1, 0, ...)` attains exact
   equality! -/
theorem exact_odd_order_full_parseval_extremum_w57 :
    (∀ {n m1 : ℕ}, 2 ≤ n → 2 ≤ m1 → ∀ (v : Fin n → ℤ),
      (∑ a : Fin n, |v a|) ≤ (m1 : ℤ) →
      (∃ a1 a2 : Fin n, a1 ≠ a2 ∧ v a1 ≠ 0 ∧ v a2 ≠ 0) →
      (n : ℤ) * (∑ a : Fin n, (v a) ^ 2) - (∑ a : Fin n, v a) ^ 2 ≤
        (n : ℤ) * (((m1 : ℤ) - 1) ^ 2 + 1) - ((m1 : ℤ) - 2) ^ 2) ∧
    (∀ {n m1 : ℕ} (_hn : 2 ≤ n), 2 ≤ m1 →
      ∃ v : Fin n → ℤ,
        (∑ a : Fin n, |v a|) = (m1 : ℤ) ∧
        v ⟨0, by omega⟩ ≠ 0 ∧ v ⟨1, by omega⟩ ≠ 0 ∧
        (n : ℤ) * (∑ a : Fin n, (v a) ^ 2) - (∑ a : Fin n, v a) ^ 2 =
          (n : ℤ) * (((m1 : ℤ) - 1) ^ 2 + 1) - ((m1 : ℤ) - 2) ^ 2) := by
  constructor
  · intro n m1 hn hm1 v hl1 ⟨a1, a2, hne, ha1, ha2⟩
    have hne_univ : (Finset.univ : Finset (Fin n)).Nonempty := ⟨a1, Finset.mem_univ a1⟩
    obtain ⟨amax, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin n)) (fun a => |v a|) hne_univ
    set M := |v amax|
    set Q := ∑ a : Fin n, (v a) ^ 2
    set S := ∑ a : Fin n, v a
    have hM_ge1 : 1 ≤ M := le_trans (Int.one_le_abs ha1) (hmax a1 (Finset.mem_univ a1))
    by_cases hhalf : 2 * M ≤ (m1 : ℤ)
    · -- Case A: M ≤ m1 / 2 ⇒ Q ≤ M * m1 ⇒ 2 Q ≤ m1^2 ⇒ 2(n Q - S^2) ≤ n m1^2 ≤ 2 RHS!
      have hQ_le : Q ≤ M * (m1 : ℤ) := by
        calc Q = ∑ a : Fin n, |v a| * |v a| := Finset.sum_congr rfl fun a _ => by rw [← sq, sq_abs]
          _ ≤ ∑ a : Fin n, M * |v a| := Finset.sum_le_sum fun a _ =>
              mul_le_mul_of_nonneg_right (hmax a (Finset.mem_univ a)) (abs_nonneg _)
          _ = M * ∑ a : Fin n, |v a| := (Finset.mul_sum _ _ _).symm
          _ ≤ M * (m1 : ℤ) := mul_le_mul_of_nonneg_left hl1 (by omega)
      have h2Q : 2 * Q ≤ (m1 : ℤ) ^ 2 := by nlinarith
      have hS_sq : 0 ≤ S ^ 2 := sq_nonneg S
      have hdiff : 2 * ((n : ℤ) * (((m1 : ℤ) - 1) ^ 2 + 1) - ((m1 : ℤ) - 2) ^ 2) - (n : ℤ) * (m1 : ℤ) ^ 2 =
          ((n : ℤ) - 2) * ((m1 : ℤ) - 2) ^ 2 := by ring
      have hnn : 0 ≤ ((n : ℤ) - 2) * ((m1 : ℤ) - 2) ^ 2 :=
        mul_nonneg (by omega) (sq_nonneg _)
      nlinarith
    · -- Case B: m1 < 2 M ⇒ R ≤ m1 - M < M ⇒ |S| ≥ M - R ≥ 0 ⇒ S^2 ≥ (M - R)^2!
      push Not at hhalf
      have hother : ∃ b : Fin n, b ≠ amax ∧ v b ≠ 0 := by
        by_cases h : a1 = amax
        · exact ⟨a2, h ▸ hne.symm, ha2⟩
        · exact ⟨a1, h, ha1⟩
      rcases hother with ⟨b, hb_ne, hb_nz⟩
      set R := ∑ a ∈ Finset.univ.erase amax, |v a|
      have hsplit_l1 : ∑ a : Fin n, |v a| = M + R :=
        (Finset.add_sum_erase Finset.univ (fun a => |v a|) (Finset.mem_univ amax)).symm
      have hR_ge1 : 1 ≤ R :=
        le_trans (Int.one_le_abs hb_nz)
          (Finset.single_le_sum (f := fun a => |v a|) (fun _ _ => abs_nonneg _)
            (Finset.mem_erase.2 ⟨hb_ne, Finset.mem_univ b⟩))
      have hM_le : M ≤ (m1 : ℤ) - 1 := by omega
      have hR_le : R ≤ (m1 : ℤ) - M := by omega
      have hR_lt_M : R < M := by omega
      have hS_split : S = v amax + ∑ a ∈ Finset.univ.erase amax, v a :=
        (Finset.add_sum_erase Finset.univ v (Finset.mem_univ amax)).symm
      have htail_abs : |∑ a ∈ Finset.univ.erase amax, v a| ≤ R :=
        Finset.abs_sum_le_sum_abs _ _
      have hS_ge : M - R ≤ |S| := by
        have htri : |v amax| - |∑ a ∈ Finset.univ.erase amax, v a| ≤ |S| := by
          rw [hS_split]
          have := abs_sub_abs_le_abs_add (v amax) (∑ a ∈ Finset.univ.erase amax, v a)
          linarith
        linarith
      have hS_sq : (M - R) ^ 2 ≤ S ^ 2 := by
        rw [← sq_abs S]
        nlinarith
      have hQ_split : Q = (v amax) ^ 2 + ∑ a ∈ Finset.univ.erase amax, (v a) ^ 2 :=
        (Finset.add_sum_erase Finset.univ (fun a => (v a) ^ 2) (Finset.mem_univ amax)).symm
      have hrest_sq : ∑ a ∈ Finset.univ.erase amax, (v a) ^ 2 ≤ R ^ 2 := by
        have h1 : ∑ a ∈ Finset.univ.erase amax, (v a) ^ 2 = ∑ a ∈ Finset.univ.erase amax, |v a| ^ 2 :=
          Finset.sum_congr rfl fun a _ => (sq_abs (v a)).symm
        rw [h1]
        exact sum_sq_le_sq_sum_nonneg_w57 _ (fun a => |v a|) (fun _ _ => abs_nonneg _)
      have hQ_le : Q ≤ M ^ 2 + R ^ 2 := by
        rw [hQ_split, ← sq_abs (v amax)]; linarith
      have hstep1 : (n : ℤ) * Q - S ^ 2 ≤ ((n : ℤ) - 1) * (M ^ 2 + R ^ 2) + 2 * M * R := by
        have h1 : (n : ℤ) * Q ≤ (n : ℤ) * (M ^ 2 + R ^ 2) := mul_le_mul_of_nonneg_left hQ_le (by omega)
        nlinarith
      have hstep2 : ((n : ℤ) - 1) * (M ^ 2 + R ^ 2) + 2 * M * R ≤
          ((n : ℤ) - 1) * (M ^ 2 + ((m1 : ℤ) - M) ^ 2) + 2 * M * ((m1 : ℤ) - M) := by
        have hdiff_R : (((n : ℤ) - 1) * (M ^ 2 + ((m1 : ℤ) - M) ^ 2) + 2 * M * ((m1 : ℤ) - M)) -
            (((n : ℤ) - 1) * (M ^ 2 + R ^ 2) + 2 * M * R) =
            ((m1 : ℤ) - M - R) * (((n : ℤ) - 1) * ((m1 : ℤ) - M + R) + 2 * M) := by ring
        have hnn1 : 0 ≤ (m1 : ℤ) - M - R := by omega
        have hnn2 : 0 ≤ ((n : ℤ) - 1) * ((m1 : ℤ) - M + R) + 2 * M := by nlinarith
        nlinarith
      have hstep3 : ((n : ℤ) - 1) * (M ^ 2 + ((m1 : ℤ) - M) ^ 2) + 2 * M * ((m1 : ℤ) - M) ≤
          (n : ℤ) * (((m1 : ℤ) - 1) ^ 2 + 1) - ((m1 : ℤ) - 2) ^ 2 := by
        have hfac : ((n : ℤ) * (((m1 : ℤ) - 1) ^ 2 + 1) - ((m1 : ℤ) - 2) ^ 2) -
            (((n : ℤ) - 1) * (M ^ 2 + ((m1 : ℤ) - M) ^ 2) + 2 * M * ((m1 : ℤ) - M)) =
            2 * ((n : ℤ) - 2) * (M - 1) * ((m1 : ℤ) - 1 - M) := by ring
        have hnn : 0 ≤ 2 * ((n : ℤ) - 2) * (M - 1) * ((m1 : ℤ) - 1 - M) := by
          have h1 : 0 ≤ (n : ℤ) - 2 := by omega
          have h2 : 0 ≤ M - 1 := by omega
          have h3 : 0 ≤ (m1 : ℤ) - 1 - M := by omega
          positivity
        linarith
      linarith
  · intro n m1 hn hm1
    let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨1, by omega⟩
    have hi01 : i0 ≠ i1 := fun h => by have := congrArg Fin.val h; simp [i0, i1] at this
    let v : Fin n → ℤ := fun a => if a = i0 then (m1 : ℤ) - 1 else if a = i1 then -1 else 0
    refine ⟨v, ?_, ?_, ?_, ?_⟩
    · rw [← Finset.add_sum_erase Finset.univ (fun a => |v a|) (Finset.mem_univ i0),
          ← Finset.add_sum_erase (Finset.univ.erase i0) (fun a => |v a|) (Finset.mem_erase.2 ⟨hi01.symm, Finset.mem_univ i1⟩)]
      have h0 : ∑ a ∈ (Finset.univ.erase i0).erase i1, |v a| = 0 :=
        Finset.sum_eq_zero fun a ha => by
          have ha1 : a ≠ i1 := (Finset.mem_erase.1 ha).1
          have ha0 : a ≠ i0 := (Finset.mem_erase.1 (Finset.mem_erase.1 ha).2).1
          simp [v, ha0, ha1]
      rw [h0, add_zero]
      have hv0 : |v i0| = (m1 : ℤ) - 1 := by simp only [v, ↓reduceIte]; exact abs_of_nonneg (by omega)
      have hv1 : |v i1| = 1 := by simp only [v, hi01.symm, ↓reduceIte]; norm_num
      rw [hv0, hv1]; ring
    · change v i0 ≠ 0; simp only [v, ↓reduceIte]; omega
    · change v i1 ≠ 0; simp only [v, hi01.symm, ↓reduceIte]; norm_num
    · have hQ : ∑ a : Fin n, (v a) ^ 2 = ((m1 : ℤ) - 1) ^ 2 + 1 := by
        rw [← Finset.add_sum_erase Finset.univ (fun a => (v a) ^ 2) (Finset.mem_univ i0),
            ← Finset.add_sum_erase (Finset.univ.erase i0) (fun a => (v a) ^ 2) (Finset.mem_erase.2 ⟨hi01.symm, Finset.mem_univ i1⟩)]
        have h0 : ∑ a ∈ (Finset.univ.erase i0).erase i1, (v a) ^ 2 = 0 :=
          Finset.sum_eq_zero fun a ha => by
            have ha1 : a ≠ i1 := (Finset.mem_erase.1 ha).1
            have ha0 : a ≠ i0 := (Finset.mem_erase.1 (Finset.mem_erase.1 ha).2).1
            simp [v, ha0, ha1]
        rw [h0, add_zero]
        simp [v, hi01.symm]
      have hS : ∑ a : Fin n, v a = (m1 : ℤ) - 2 := by
        rw [← Finset.add_sum_erase Finset.univ v (Finset.mem_univ i0),
            ← Finset.add_sum_erase (Finset.univ.erase i0) v (Finset.mem_erase.2 ⟨hi01.symm, Finset.mem_univ i1⟩)]
        have h0 : ∑ a ∈ (Finset.univ.erase i0).erase i1, v a = 0 :=
          Finset.sum_eq_zero fun a ha => by
            have ha1 : a ≠ i1 := (Finset.mem_erase.1 ha).1
            have ha0 : a ≠ i0 := (Finset.mem_erase.1 (Finset.mem_erase.1 ha).2).1
            simp [v, ha0, ha1]
        rw [h0, add_zero]
        simp only [v, hi01.symm, ↓reduceIte]
        ring
      rw [hQ, hS]

/-!
## Section 2: Exact Coset Existence IFF (`[OB2(b1)]`)
-/

private lemma coprime_list_prod_of_not_mem_primes_w57 {ℓ : ℕ} (hℓ : Nat.Prime ℓ) :
    ∀ (rs : List ℕ), ℓ ∉ rs → (∀ r ∈ rs, Nat.Prime r) → Nat.Coprime ℓ rs.prod
  | [], _, _ => Nat.coprime_one_right ℓ
  | q :: qs, hnot, hpr => by
    rw [List.prod_cons]
    have hne : ℓ ≠ q := fun h => hnot (h ▸ List.mem_cons_self)
    have hq : Nat.Prime q := hpr q List.mem_cons_self
    exact ((Nat.coprime_primes hℓ hq).2 hne).mul_right
      (coprime_list_prod_of_not_mem_primes_w57 hℓ qs
        (fun h => hnot (List.mem_cons_of_mem q h))
        (fun x hx => hpr x (List.mem_cons_of_mem q hx)))

/-- Finite-prime avoidance (`k` vs `k + P`): if every prime `ℓ ∈ ps` dividing `s` does not divide
`c`, then `∃ k : ℕ` such that NO `ℓ ∈ ps` divides `c + k * s`! -/
private lemma exists_add_mul_not_dvd_primes_w57 (c s : ℕ) :
    ∀ (ps : List ℕ), ps.Nodup → (∀ ℓ ∈ ps, Nat.Prime ℓ) →
      (∀ ℓ ∈ ps, ℓ ∣ s → ¬ ℓ ∣ c) →
      ∃ k : ℕ, ∀ ℓ ∈ ps, ¬ ℓ ∣ (c + k * s)
  | [], _, _, _ => ⟨0, fun _ h => absurd h (List.not_mem_nil)⟩
  | ℓ :: rs, hnodup, hpr, havoid => by
    have hℓ : Nat.Prime ℓ := hpr ℓ List.mem_cons_self
    have hℓ_not : ℓ ∉ rs := (List.nodup_cons.1 hnodup).1
    have hrs_nodup : rs.Nodup := (List.nodup_cons.1 hnodup).2
    have hrs_pr : ∀ r ∈ rs, Nat.Prime r := fun r hr => hpr r (List.mem_cons_of_mem ℓ hr)
    obtain ⟨k, hk⟩ := exists_add_mul_not_dvd_primes_w57 c s rs hrs_nodup hrs_pr
      (fun r hr => havoid r (List.mem_cons_of_mem ℓ hr))
    by_cases hℓc : ℓ ∣ (c + k * s)
    · have hℓs : ¬ ℓ ∣ s := by
        intro hs
        have hc : ℓ ∣ c := (Nat.dvd_add_left (dvd_mul_of_dvd_right hs k)).1 hℓc
        exact havoid ℓ List.mem_cons_self hs hc
      have hℓP : ¬ ℓ ∣ rs.prod := by
        intro hP
        have hcop : Nat.Coprime ℓ rs.prod := coprime_list_prod_of_not_mem_primes_w57 hℓ rs hℓ_not hrs_pr
        have h1 : ℓ ∣ 1 := hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hP
        exact hℓ.ne_one (Nat.eq_one_of_dvd_one h1)
      refine ⟨k + rs.prod, fun r hr => ?_⟩
      rcases List.mem_cons.1 hr with rfl | hmem
      · intro hdiv
        have hsplit : c + (k + rs.prod) * s = (c + k * s) + rs.prod * s := by ring
        rw [hsplit] at hdiv
        have hPs : r ∣ rs.prod * s := (Nat.dvd_add_right hℓc).1 hdiv
        rcases hℓ.dvd_mul.1 hPs with hP | hs
        · exact hℓP hP
        · exact hℓs hs
      · intro hdiv
        have hsplit : c + (k + rs.prod) * s = (c + k * s) + rs.prod * s := by ring
        rw [hsplit] at hdiv
        have hrP : r ∣ rs.prod := List.dvd_prod hmem
        have hck : r ∣ (c + k * s) := (Nat.dvd_add_left (dvd_mul_of_dvd_left hrP s)).1 hdiv
        exact hk r hmem hck
    · refine ⟨k, fun r hr => ?_⟩
      rcases List.mem_cons.1 hr with rfl | hmem
      · exact hℓc
      · exact hk r hmem

private lemma exists_coprime_add_mul_nat_w57 {n c s : ℕ} (hn : 1 ≤ n)
    (hcop : Nat.Coprime (Nat.gcd n s) c) :
    ∃ k : ℕ, Nat.Coprime n (c + k * s) := by
  let ps := n.primeFactors.toList
  have hnodup : ps.Nodup := Finset.nodup_toList _
  have hpr : ∀ ℓ ∈ ps, Nat.Prime ℓ := fun ℓ hℓ => Nat.prime_of_mem_primeFactors (Finset.mem_toList.1 hℓ)
  have havoid : ∀ ℓ ∈ ps, ℓ ∣ s → ¬ ℓ ∣ c := by
    intro ℓ hℓ hℓs hℓc
    have hℓn : ℓ ∣ n := Nat.dvd_of_mem_primeFactors (Finset.mem_toList.1 hℓ)
    have hℓg : ℓ ∣ Nat.gcd n s := Nat.dvd_gcd hℓn hℓs
    have h1 : ℓ ∣ 1 := hcop.gcd_eq_one ▸ Nat.dvd_gcd hℓg hℓc
    exact (hpr ℓ hℓ).ne_one (Nat.eq_one_of_dvd_one h1)
  obtain ⟨k, hk⟩ := exists_add_mul_not_dvd_primes_w57 c s ps hnodup hpr havoid
  refine ⟨k, ?_⟩
  by_contra hncop
  set g := Nat.gcd n (c + k * s)
  have hg_ne1 : g ≠ 1 := hncop
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
  have hg_ge2 : 2 ≤ g := by omega
  set ℓ := g.minFac
  have hℓ_pr : Nat.Prime ℓ := Nat.minFac_prime (by omega)
  have hℓ_g : ℓ ∣ g := Nat.minFac_dvd g
  have hℓ_n : ℓ ∣ n := dvd_trans hℓ_g (Nat.gcd_dvd_left _ _)
  have hℓ_ck : ℓ ∣ (c + k * s) := dvd_trans hℓ_g (Nat.gcd_dvd_right _ _)
  have hℓ_mem : ℓ ∈ ps := Finset.mem_toList.2 (Nat.mem_primeFactors.2 ⟨hℓ_pr, hℓ_n, by omega⟩)
  exact hk ℓ hℓ_mem hℓ_ck

private lemma orderOf_zmod_units_eq_val_w57 {p : ℕ} (u : (ZMod p)ˣ) :
    orderOf (u : ZMod p) = orderOf u := by
  exact orderOf_units

/-- **Theorem 2.1 (`[OB2(b1)]` Exact Coset Existence IFF — Universal Across ALL Odd Primes `p`,
ALL `p ∤ q`, & ALL Orders `n ≥ 1`)**:
For EVERY odd prime `p` (`p ≠ 2`), EVERY `q : ℕ` with `¬ (p ∣ q)`, EVERY `inv2 : ZMod p` with
`2 * inv2 = 1`, and EVERY `n ≥ 1`, let `o2 := orderOf (2 : ZMod p)`. Then:
`(∃ d : ℕ, orderOf ((q : ZMod p) * inv2 ^ d) = n) ↔ (n ∣ (p - 1) ∧ orderOf ((q : ZMod p) ^ o2) = n / Nat.gcd n o2)`! -/
theorem exact_coset_existence_iff_w57 {p q n : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    (hpq : ¬ (p ∣ q)) (hn : 1 ≤ n) (inv2 : ZMod p) (hinv2 : (2 : ZMod p) * inv2 = 1) :
    let o2 := orderOf (2 : ZMod p)
    (∃ d : ℕ, orderOf ((q : ZMod p) * inv2 ^ d) = n) ↔
      (n ∣ (p - 1) ∧ orderOf ((q : ZMod p) ^ o2) = n / Nat.gcd n o2) := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  intro o2
  have hcardU : Fintype.card (ZMod p)ˣ = p - 1 := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime hp]
  have hp_gt1 : 1 < p := hp.one_lt
  set M := p - 1
  have hMpos : 0 < M := by omega
  -- Lift 2 and q to units in (ZMod p)ˣ
  let u2 : (ZMod p)ˣ := Units.mkOfMulEqOne (2 : ZMod p) inv2 hinv2
  have hu2_val : (u2 : ZMod p) = (2 : ZMod p) := rfl
  have hu2_inv_val : ((u2⁻¹ : (ZMod p)ˣ) : ZMod p) = inv2 := by
    apply mul_left_cancel₀ (show (2 : ZMod p) ≠ 0 by
      intro h0
      have h2 := (ZMod.natCast_eq_zero_iff 2 p).1 h0
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h2))
    rw [hinv2, ← hu2_val, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hq_ne0 : (q : ZMod p) ≠ 0 := by
    intro h0; exact hpq ((ZMod.natCast_eq_zero_iff q p).1 h0)
  let uq : (ZMod p)ˣ := Units.mk0 (q : ZMod p) hq_ne0
  have huq_val : (uq : ZMod p) = (q : ZMod p) := rfl
  have ho2_u : orderOf u2 = o2 := by rw [← orderOf_zmod_units_eq_val_w57 u2, hu2_val]
  have ho2_pos : 0 < o2 := by
    rw [← ho2_u]; exact orderOf_pos u2
  have ho2_dvd : o2 ∣ M := by
    rw [← ho2_u, ← hcardU]; exact orderOf_dvd_card
  constructor
  · -- (→) Direct 3-line group-theoretic proof!
    rintro ⟨d, hd⟩
    let u := uq * (u2⁻¹) ^ d
    have hu_val : (u : ZMod p) = (q : ZMod p) * inv2 ^ d := by
      dsimp only [u]
      rw [Units.val_mul, Units.val_pow_eq_pow_val, huq_val, hu2_inv_val]
    have hu_ord : orderOf u = n := by
      rw [← orderOf_zmod_units_eq_val_w57 u, hu_val, hd]
    have hnM : n ∣ M := by
      rw [← hu_ord, ← hcardU]; exact orderOf_dvd_card
    have hu_pow : u ^ o2 = uq ^ o2 := by
      dsimp only [u]
      rw [mul_pow, ← pow_mul, mul_comm d o2, pow_mul, inv_pow, ← ho2_u, pow_orderOf_eq_one,
          inv_one, one_pow, mul_one]
    have hord_pow : orderOf ((q : ZMod p) ^ o2) = n / Nat.gcd n o2 := by
      have h1 : orderOf (u ^ o2) = orderOf u / Nat.gcd (orderOf u) o2 := orderOf_pow u
      rw [hu_pow, hu_ord] at h1
      rw [← h1, ← orderOf_zmod_units_eq_val_w57 (uq ^ o2)]
      simp [huq_val]
    exact ⟨hnM, hord_pow⟩
  · -- (←) Cyclic-group logarithm + finite-prime avoidance!
    rintro ⟨hnM, hord_q⟩
    have : IsCyclic (ZMod p)ˣ := inferInstance
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
    have hord_g : orderOf g = M := by
      rw [← hcardU, ← Nat.card_eq_fintype_card]
      exact orderOf_eq_card_of_forall_mem_zpowers hg
    have hpow_g : ∀ x : (ZMod p)ˣ, ∃ e : ℕ, g ^ e = x := fun x => by
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (hg x)
      let e : ℕ := ((k % (M : ℤ) + (M : ℤ)) % (M : ℤ)).toNat
      refine ⟨e, ?_⟩
      have he_cast : (e : ℤ) = (k % (M : ℤ) + (M : ℤ)) % (M : ℤ) :=
        Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.natCast_ne_zero.2 (Nat.ne_of_gt hMpos)))
      have hmod : (e : ℤ) ≡ k [ZMOD (M : ℤ)] := by
        rw [he_cast]
        exact ((Int.mod_modEq _ _).trans (Int.modEq_iff_dvd.2 ⟨-1, by ring⟩)).trans (Int.mod_modEq _ _)
      obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.1 hmod
      have hke : k = (e : ℤ) + (M : ℤ) * t := by linarith
      rw [← hk, hke, zpow_add, zpow_mul, zpow_natCast, zpow_natCast, ← hord_g, pow_orderOf_eq_one,
          one_zpow, mul_one]
    obtain ⟨a', ha'⟩ := hpow_g u2⁻¹
    obtain ⟨b, hb⟩ := hpow_g uq
    have hord_g_pow : ∀ e : ℕ, orderOf (g ^ e) = M / Nat.gcd M e := fun e => by
      rw [orderOf_pow g, hord_g]
    have hG_eq : Nat.gcd M a' = M / o2 := by
      have h1 : orderOf (u2⁻¹) = o2 := by rw [orderOf_inv, ho2_u]
      rw [← ha', hord_g_pow] at h1
      have hdiv : Nat.gcd M a' ∣ M := Nat.gcd_dvd_left M a'
      have hmul : (M / Nat.gcd M a') * Nat.gcd M a' = M := Nat.div_mul_cancel hdiv
      rw [h1] at hmul
      conv_rhs => rw [← hmul, Nat.mul_div_cancel_left _ ho2_pos]
    set G := Nat.gcd M a'
    have hGpos : 0 < G := Nat.gcd_pos_of_pos_left a' hMpos
    have hGM : G ∣ M := Nat.gcd_dvd_left M a'
    have hG_mul_o2 : o2 * G = M := by rw [hG_eq]; exact Nat.mul_div_cancel' ho2_dvd
    set m := M / n
    have hmpos : 0 < m := Nat.div_pos (Nat.le_of_dvd hMpos hnM) (by omega)
    have hmn : m * n = M := Nat.div_mul_cancel hnM
    -- Relate gcd(G, b) = gcd(m, G) from orderOf(q^o2) = n / gcd(n, o2)!
    have hord_uq_o2 : orderOf (uq ^ o2) = G / Nat.gcd G b := by
      rw [← hb, ← pow_mul, hord_g_pow]
      have hgcd_mul : Nat.gcd M (b * o2) = o2 * Nat.gcd G b := by
        rw [← hG_mul_o2, mul_comm b o2, Nat.gcd_mul_left]
      rw [hgcd_mul, ← hG_mul_o2, Nat.mul_div_mul_left G (Nat.gcd G b) ho2_pos]
    have hord_uq_eq : orderOf (uq ^ o2) = n / Nat.gcd n o2 := by
      rw [← orderOf_zmod_units_eq_val_w57 (uq ^ o2)]
      simpa [huq_val] using hord_q
    have hgcd_Gb_eq : Nat.gcd G b = Nat.gcd m G := by
      have h1 : G / Nat.gcd G b = n / Nat.gcd n o2 := hord_uq_o2.symm.trans hord_uq_eq
      have hgcd_mG_rel : G * Nat.gcd n o2 = n * Nat.gcd m G := by
        have hL : o2 * (n * Nat.gcd m G) = o2 * (G * Nat.gcd n o2) := by
          calc o2 * (n * Nat.gcd m G)
              = o2 * Nat.gcd (n * m) (n * G) := by rw [Nat.gcd_mul_left]
            _ = Nat.gcd (o2 * (n * m)) (o2 * (n * G)) := (Nat.gcd_mul_left o2 _ _).symm
            _ = Nat.gcd (M * o2) (M * n) := by
                congr 1
                · rw [← hmn]; ring
                · rw [← hG_mul_o2]; ring
            _ = Nat.gcd (M * n) (M * o2) := Nat.gcd_comm _ _
            _ = M * Nat.gcd n o2 := Nat.gcd_mul_left M n o2
            _ = o2 * (G * Nat.gcd n o2) := by rw [← hG_mul_o2]; ring
        exact (Nat.eq_of_mul_eq_mul_left ho2_pos hL).symm
      have hdiv_mG : G / Nat.gcd m G = n / Nat.gcd n o2 := by
        have hd1 : Nat.gcd m G ∣ G := Nat.gcd_dvd_right m G
        have hd2 : Nat.gcd n o2 ∣ n := Nat.gcd_dvd_left n o2
        have hpos1 : 0 < Nat.gcd m G := Nat.gcd_pos_of_pos_left G hmpos
        have hpos2 : 0 < Nat.gcd n o2 := Nat.gcd_pos_of_pos_left o2 (by omega)
        apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos hpos1 hpos2)
        calc (G / Nat.gcd m G) * (Nat.gcd m G * Nat.gcd n o2)
            = ((G / Nat.gcd m G) * Nat.gcd m G) * Nat.gcd n o2 := by ring
          _ = G * Nat.gcd n o2 := by rw [Nat.div_mul_cancel hd1]
          _ = n * Nat.gcd m G := hgcd_mG_rel
          _ = ((n / Nat.gcd n o2) * Nat.gcd n o2) * Nat.gcd m G := by rw [Nat.div_mul_cancel hd2]
          _ = (n / Nat.gcd n o2) * (Nat.gcd m G * Nat.gcd n o2) := by ring
      have hq_eq : G / Nat.gcd G b = G / Nat.gcd m G := h1.trans hdiv_mG.symm
      have hq_pos : 0 < G / Nat.gcd m G := Nat.div_pos (Nat.le_of_dvd hGpos (Nat.gcd_dvd_right m G))
        (Nat.gcd_pos_of_pos_left G hmpos)
      apply Nat.eq_of_mul_eq_mul_left hq_pos
      rw [← hq_eq, Nat.div_mul_cancel (Nat.gcd_dvd_left G b), hq_eq, Nat.div_mul_cancel (Nat.gcd_dvd_right m G)]
    -- Now solve a' * d0 ≡ -b (mod m), giving b + a' * d0 = m * c0!
    set gma := Nat.gcd m a'
    have hgma_pos : 0 < gma := Nat.gcd_pos_of_pos_left a' hmpos
    have hgma_eq : gma = Nat.gcd m G := by
      dsimp only [gma, G]
      rw [← Nat.gcd_assoc, Nat.gcd_eq_left (⟨n, hmn.symm⟩ : m ∣ M)]
    have hgma_dvd_b : gma ∣ b := by
      rw [hgma_eq, ← hgcd_Gb_eq]; exact Nat.gcd_dvd_right G b
    set m1 := m / gma
    set a1 := a' / gma
    have hm1_pos : 0 < m1 := Nat.div_pos (Nat.le_of_dvd hmpos (Nat.gcd_dvd_left m a')) hgma_pos
    have hm_eq : gma * m1 = m := Nat.mul_div_cancel' (Nat.gcd_dvd_left m a')
    have ha_eq : gma * a1 = a' := Nat.mul_div_cancel' (Nat.gcd_dvd_right m a')
    have hcop_m1a1 : Nat.Coprime m1 a1 := Nat.coprime_div_gcd_div_gcd hgma_pos
    have hd0_exists : ∃ d0 c0 : ℕ, b + a' * d0 = m * c0 := by
      -- Bezout: a1 * gcdA a1 m1 + m1 * gcdB a1 m1 = 1
      have hbez : (1 : ℤ) = (a1 : ℤ) * Nat.gcdA a1 m1 + (m1 : ℤ) * Nat.gcdB a1 m1 := by
        have := Nat.gcd_eq_gcd_ab a1 m1
        rw [hcop_m1a1.symm.gcd_eq_one, Nat.cast_one] at this
        exact this
      set b1 : ℕ := b / gma
      have hb_eq : gma * b1 = b := Nat.mul_div_cancel' hgma_dvd_b
      let d0Z : ℤ := ((-(b1 : ℤ) * Nat.gcdA a1 m1) % (m1 : ℤ) + (m1 : ℤ)) % (m1 : ℤ)
      have hm1Z_pos : (0 : ℤ) < (m1 : ℤ) := Int.natCast_pos.mpr hm1_pos
      have hd0Z_nn : 0 ≤ d0Z := Int.emod_nonneg _ (ne_of_gt hm1Z_pos)
      let d0 : ℕ := d0Z.toNat
      have hd0_cast : (d0 : ℤ) = d0Z := Int.toNat_of_nonneg hd0Z_nn
      have hd0_mod : (d0 : ℤ) ≡ -(b1 : ℤ) * Nat.gcdA a1 m1 [ZMOD (m1 : ℤ)] := by
        rw [hd0_cast]
        exact ((Int.mod_modEq _ _).trans (Int.modEq_iff_dvd.2 ⟨-1, by ring⟩)).trans (Int.mod_modEq _ _)
      have hm1_dvd : (m1 : ℤ) ∣ ((b1 : ℤ) + (a1 : ℤ) * (d0 : ℤ)) := by
        have h1 := (hd0_mod.mul_left (a1 : ℤ)).add_left (b1 : ℤ)
        have h2 : (b1 : ℤ) + (a1 : ℤ) * (-(b1 : ℤ) * Nat.gcdA a1 m1) ≡ 0 [ZMOD (m1 : ℤ)] := by
          rw [Int.modEq_iff_dvd]
          refine ⟨-(b1 : ℤ) * Nat.gcdB a1 m1, ?_⟩
          have hsub : (a1 : ℤ) * Nat.gcdA a1 m1 = 1 - (m1 : ℤ) * Nat.gcdB a1 m1 := by linarith
          calc (0 : ℤ) - ((b1 : ℤ) + (a1 : ℤ) * (-(b1 : ℤ) * Nat.gcdA a1 m1))
              = -(b1 : ℤ) * (1 - (a1 : ℤ) * Nat.gcdA a1 m1) := by ring
            _ = -(b1 : ℤ) * (1 - (1 - (m1 : ℤ) * Nat.gcdB a1 m1)) := by rw [hsub]
            _ = (m1 : ℤ) * (-(b1 : ℤ) * Nat.gcdB a1 m1) := by ring
        have h3 := Int.modEq_zero_iff_dvd.1 (h1.trans h2)
        exact h3
      have hm1_dvd_nat : m1 ∣ (b1 + a1 * d0) := Int.natCast_dvd_natCast.1 (by push_cast; exact hm1_dvd)
      rcases hm1_dvd_nat with ⟨c0, hc0⟩
      refine ⟨d0, c0, ?_⟩
      calc b + a' * d0 = gma * b1 + (gma * a1) * d0 := by rw [hb_eq, ha_eq]
        _ = gma * (b1 + a1 * d0) := by ring
        _ = gma * (m1 * c0) := by rw [hc0]
        _ = (gma * m1) * c0 := by ring
        _ = m * c0 := by rw [hm_eq]
    rcases hd0_exists with ⟨d0, c0, hc0⟩
    -- Prove Nat.Coprime (Nat.gcd n a1) c0!
    have hG_div : G = gma * Nat.gcd n a1 := by
      calc G = Nat.gcd (m * n) a' := by rw [hmn]
        _ = Nat.gcd (gma * (m1 * n)) (gma * a1) := by rw [← hm_eq, ← ha_eq, mul_assoc]
        _ = gma * Nat.gcd (m1 * n) a1 := Nat.gcd_mul_left gma (m1 * n) a1
        _ = gma * Nat.gcd n a1 := by
            congr 1
            apply Nat.dvd_antisymm
            · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _)
              have hcop_g : Nat.Coprime (Nat.gcd (m1 * n) a1) m1 :=
                (hcop_m1a1.coprime_dvd_right (Nat.gcd_dvd_right _ _)).symm
              exact hcop_g.dvd_of_dvd_mul_left (Nat.gcd_dvd_left _ _)
            · exact Nat.dvd_gcd (dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) m1) (Nat.gcd_dvd_right _ _)
    have hcop_nc0 : Nat.Coprime (Nat.gcd n a1) c0 := by
      have hgcd_G_mc0 : Nat.gcd G (m * c0) = gma := by
        have h1 : Nat.gcd G (b + a' * d0) = Nat.gcd G b := by
          have hGa : G ∣ a' * d0 := dvd_mul_of_dvd_left (Nat.gcd_dvd_right M a') d0
          apply Nat.dvd_antisymm
          · refine Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ?_
            have hdvd1 : Nat.gcd G (b + a' * d0) ∣ b + a' * d0 := Nat.gcd_dvd_right _ _
            have hdvd2 : Nat.gcd G (b + a' * d0) ∣ a' * d0 := dvd_trans (Nat.gcd_dvd_left _ _) hGa
            exact (Nat.dvd_add_left hdvd2).1 hdvd1
          · exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
              (dvd_add (Nat.gcd_dvd_right _ _) (dvd_trans (Nat.gcd_dvd_left _ _) hGa))
        rw [← hc0, h1, hgcd_Gb_eq, ← hgma_eq]
      have h2 : gma * Nat.gcd (Nat.gcd n a1) (m1 * c0) = gma * 1 := by
        calc gma * Nat.gcd (Nat.gcd n a1) (m1 * c0)
            = Nat.gcd (gma * Nat.gcd n a1) (gma * (m1 * c0)) := (Nat.gcd_mul_left _ _ _).symm
          _ = Nat.gcd G (m * c0) := by rw [← hG_div, ← mul_assoc, hm_eq]
          _ = gma * 1 := by rw [hgcd_G_mc0, mul_one]
      have h3 : Nat.gcd (Nat.gcd n a1) (m1 * c0) = 1 := Nat.eq_of_mul_eq_mul_left hgma_pos h2
      have hcop_all : Nat.Coprime (Nat.gcd n a1) (m1 * c0) := h3
      exact hcop_all.coprime_mul_left_right
    -- Apply finite-prime avoidance to find k with Nat.Coprime n (c0 + k * a1)!
    obtain ⟨k, hk_cop⟩ := exists_coprime_add_mul_nat_w57 hn hcop_nc0
    refine ⟨d0 + k * m1, ?_⟩
    have hexp : b + a' * (d0 + k * m1) = m * (c0 + k * a1) := by
      calc b + a' * (d0 + k * m1) = (b + a' * d0) + k * (a' * m1) := by ring
        _ = m * c0 + k * ((gma * a1) * m1) := by rw [hc0, ha_eq]
        _ = m * c0 + k * ((gma * m1) * a1) := by ring
        _ = m * c0 + k * (m * a1) := by rw [hm_eq]
        _ = m * (c0 + k * a1) := by ring
    have hu_eq : uq * (u2⁻¹) ^ (d0 + k * m1) = g ^ (m * (c0 + k * a1)) := by
      rw [← hb, ← ha', ← pow_mul, ← pow_add, hexp]
    have hord_u : orderOf (uq * (u2⁻¹) ^ (d0 + k * m1)) = n := by
      rw [hu_eq, hord_g_pow, ← hmn, Nat.gcd_mul_left, hk_cop.gcd_eq_one, mul_one,
          Nat.mul_div_cancel_left n hmpos]
    rw [← orderOf_zmod_units_eq_val_w57 (uq * (u2⁻¹) ^ (d0 + k * m1)),
        Units.val_mul, Units.val_pow_eq_pow_val, huq_val, hu2_inv_val] at hord_u
    exact hord_u

/-!
## Section 3: Unconditional Regime-1 `m_1 ≤ 2` Cyclotomic Ceiling Barrier (`|⟨2, q⟩| = 2k`)
## & Non-Power-of-2 Structural Cap (`|H| = 2^{e+1} r ⇒ m_1 ≤ r - 1`) (`[OB2(b2–b3)]`)
-/

private lemma nat_sq_sub_one_eq_mul_w57 (x : ℕ) (hx : 1 ≤ x) :
    x * x - 1 = (x - 1) * (x + 1) := by
  have hx2 : 1 ≤ x * x := Nat.mul_pos (by omega) (by omega)
  zify [hx, hx2]
  ring

private lemma pow_25_gt_pow_16_add_one_w57 : ∀ t : ℕ, 1 ≤ t → 16 ^ t + 1 < 25 ^ t
  | 0, h => by omega
  | 1, _ => by norm_num
  | t + 2, _ => by
    have ih := pow_25_gt_pow_16_add_one_w57 (t + 1) (by omega)
    calc 16 ^ (t + 2) + 1 ≤ 16 * (16 ^ (t + 1) + 1) := by rw [pow_succ']; omega
      _ < 16 * 25 ^ (t + 1) := Nat.mul_lt_mul_of_pos_left ih (by decide)
      _ ≤ 25 * 25 ^ (t + 1) := by omega
      _ = 25 ^ (t + 2) := (pow_succ' 25 (t + 1)).symm

private lemma bernoulli_nat_add_one_pow_w57 (a : ℕ) : ∀ n : ℕ, (a + 1) ^ n ≥ a ^ n + n * a ^ (n - 1) := by
  intro n
  induction n with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero => simp
    | succ j =>
      have h1 : (a + 1) ^ (j + 2) = (a + 1) * (a + 1) ^ (j + 1) := by rw [pow_succ']
      rw [h1]
      have h2 : a ^ (j + 1) + (j + 1) * a ^ j ≤ (a + 1) ^ (j + 1) := by simpa using ih
      have h3 : (a + 1) * (a ^ (j + 1) + (j + 1) * a ^ j) =
          a ^ (j + 2) + (j + 2) * a ^ (j + 1) + (j + 1) * a ^ j := by
        rw [show a ^ (j + 2) = a * a ^ (j + 1) by rw [pow_succ'],
            show a ^ (j + 1) = a * a ^ j by rw [pow_succ']]
        ring
      have h4 : (a + 1) * (a ^ (j + 1) + (j + 1) * a ^ j) ≤ (a + 1) * (a + 1) ^ (j + 1) :=
        Nat.mul_le_mul_left (a + 1) h2
      have hgoal : a ^ (j + 2) + (j + 2) * a ^ (j + 1) ≤ (a + 1) * (a + 1) ^ (j + 1) := by omega
      simpa using hgoal

private lemma two_mul_five_pow_gt_four_pow_succ_w57 : ∀ t : ℕ, 4 ≤ t → 4 ^ (t + 1) < 2 * 5 ^ t
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, h => by omega
  | 4, _ => by norm_num
  | t + 5, _ => by
    have ih := two_mul_five_pow_gt_four_pow_succ_w57 (t + 4) (by omega)
    calc 4 ^ (t + 6) = 4 * 4 ^ (t + 5) := by rw [pow_succ']
      _ < 4 * (2 * 5 ^ (t + 4)) := Nat.mul_lt_mul_of_pos_left ih (by decide)
      _ ≤ 5 * (2 * 5 ^ (t + 4)) := by omega
      _ = 2 * 5 ^ (t + 5) := by rw [pow_succ']; ring

/-- **Theorem 3.1 (`[OB2(b2)]` Unconditional Infinite-Family Regime-1 `m_1 ≤ 2` Cyclotomic Ceiling
Barrier — ALL `e ≥ 1` & ALL Odd Primes `r ≥ 5`!)**:
In Regime 1 (automatic `hsuff`, `|⟨2, q⟩| = 2k`, hence `ord_p(2) ∣ 2k` and `p ∣ (2^{2k} - 1)`),
Wave 56's Half-Parseval threshold
`(((m_1 - 1)^2 + 1) · k)^{φ(2k)} < p^2 · φ(2k)^{φ(2k)}`
can **NEVER** hold for ANY `m_1 ≥ 3`:
1. **All Power-of-2 Orders (`k = 2^e, e ≥ 1`)**: `p ∣ (2^{2^{e+1}} - 1) ⇒ p ≤ 2^{2^e} + 1 ≤ 5^{2^{e-1}}`
   (exact equality at `e = 1, p = 5`; strict inequality for all `e ≥ 2`!).
2. **All Prime-Scaled Orders (`k = 2^e · r, e ≥ 0`, odd prime `r ≥ 5`)**: `p ∣ (2^{2k} - 1)` forces
   either `p < 2^{φ(2k)}` (killed by `5^{φ} > 4^{φ}`) or `e = 0, p < 2^r` (killed by Bernoulli
   `2 · 5^{r - 1} > 4^r` for all `r ≥ 5`!). -/
theorem universal_regime1_m1_le_two_cyclotomic_ceiling_barrier_w57 :
    -- 1. All power-of-2 orders k = 2^e (e >= 1), all m1 >= 3, all primes p | (2^(2*2^e) - 1)
    (∀ {e p m1 : ℕ}, 1 ≤ e → 3 ≤ m1 → Nat.Prime p → p ∣ (2 ^ (2 * 2 ^ e) - 1) →
      ¬ ((((m1 : ℤ) - 1) ^ 2 + 1) * ((2 ^ e : ℕ) : ℤ)) ^ Nat.totient (2 * 2 ^ e) <
          (p : ℤ) ^ 2 * (Nat.totient (2 * 2 ^ e) : ℤ) ^ Nat.totient (2 * 2 ^ e)) ∧
    -- 2. All prime-scaled orders k = 2^e * r (e >= 0, r odd prime >= 5), all m1 >= 3, all p | (2^(2k) - 1)
    (∀ {e r p m1 : ℕ}, Nat.Prime r → 5 ≤ r → 3 ≤ m1 → Nat.Prime p →
      p ∣ (2 ^ (2 * (2 ^ e * r)) - 1) →
      ¬ ((((m1 : ℤ) - 1) ^ 2 + 1) * ((2 ^ e * r : ℕ) : ℤ)) ^ Nat.totient (2 * (2 ^ e * r)) <
          (p : ℤ) ^ 2 * (Nat.totient (2 * (2 ^ e * r)) : ℤ) ^ Nat.totient (2 * (2 ^ e * r))) := by
  constructor
  · intro e p m1 he hm1 hp hpdvd hlt
    have hfac : 2 ^ (2 * 2 ^ e) - 1 = (2 ^ (2 ^ e) - 1) * (2 ^ (2 ^ e) + 1) := by
      rw [two_mul, pow_add]
      exact nat_sq_sub_one_eq_mul_w57 _ (Nat.one_le_pow _ _ (by decide))
    rw [hfac] at hpdvd
    have hp_le : p ≤ 2 ^ (2 ^ e) + 1 := by
      rcases hp.dvd_mul.1 hpdvd with h1 | h2
      · have hpos : 0 < 2 ^ (2 ^ e) - 1 := by
          have : 2 ^ 1 ≤ 2 ^ (2 ^ e) := Nat.pow_le_pow_right (by decide) (Nat.one_le_pow _ _ (by decide))
          omega
        exact le_trans (Nat.le_of_dvd hpos h1) (by omega)
      · exact Nat.le_of_dvd (by positivity) h2
    have hfive_ge : 2 ^ (2 ^ e) + 1 ≤ 5 ^ (2 ^ (e - 1)) := by
      rcases eq_or_lt_of_le he with rfl | hgt
      · norm_num
      · have he2 : 2 ≤ e := by omega
        have ht_pos : 1 ≤ 2 ^ (e - 2) := Nat.one_le_pow _ _ (by decide)
        have h16 : 2 ^ (2 ^ e) = 16 ^ (2 ^ (e - 2)) := by
          have h4 : 2 ^ e = 4 * 2 ^ (e - 2) := by
            have : e = 2 + (e - 2) := by omega
            conv_lhs => rw [this, pow_add]
            norm_num
          rw [h4, pow_mul]; norm_num
        have h25 : 5 ^ (2 ^ (e - 1)) = 25 ^ (2 ^ (e - 2)) := by
          have h2 : 2 ^ (e - 1) = 2 * 2 ^ (e - 2) := by
            have : e - 1 = 1 + (e - 2) := by omega
            conv_lhs => rw [this, pow_add]
            norm_num
          rw [h2, pow_mul]; norm_num
        rw [h16, h25]
        exact le_of_lt (pow_25_gt_pow_16_add_one_w57 _ ht_pos)
    have hphi : Nat.totient (2 * 2 ^ e) = 2 ^ e := by
      rw [show 2 * 2 ^ e = 2 ^ (e + 1) by rw [pow_succ'], Nat.totient_prime_pow Nat.prime_two (by omega)]
      simp
    rw [hphi, mul_pow] at hlt
    have hpos_k : (0 : ℤ) < ((2 ^ e : ℕ) : ℤ) ^ (2 ^ e) := by positivity
    have hlt_sq : (((m1 : ℤ) - 1) ^ 2 + 1) ^ (2 ^ e) < (p : ℤ) ^ 2 := by
      nlinarith
    have hm1_5 : (5 : ℤ) ≤ ((m1 : ℤ) - 1) ^ 2 + 1 := by nlinarith
    have h5_pow : (5 : ℤ) ^ (2 ^ e) ≤ (((m1 : ℤ) - 1) ^ 2 + 1) ^ (2 ^ e) :=
      pow_le_pow_left₀ (by decide) hm1_5 (2 ^ e)
    have hp_sq_le : (p : ℤ) ^ 2 ≤ (5 : ℤ) ^ (2 ^ e) := by
      have hp5 : (p : ℤ) ≤ (5 : ℤ) ^ (2 ^ (e - 1)) := by exact_mod_cast le_trans hp_le hfive_ge
      have hsq : (p : ℤ) ^ 2 ≤ ((5 : ℤ) ^ (2 ^ (e - 1))) ^ 2 := by nlinarith
      have hexp : 2 ^ (e - 1) * 2 = 2 ^ e := by rw [← pow_succ, show e - 1 + 1 = e by omega]
      rwa [← pow_mul, hexp] at hsq
    linarith
  · intro e r p m1 hr hr5 hm1 hp hpdvd hlt
    set k := 2 ^ e * r
    have hrodd : r % 2 = 1 := by
      rcases hr.eq_two_or_odd with rfl | hodd
      · omega
      · exact hodd
    have hphi : Nat.totient (2 * k) = 2 ^ e * (r - 1) := by
      have h2k : 2 * k = 2 ^ (e + 1) * r := by dsimp only [k]; rw [pow_succ']; ring
      have hcop : Nat.Coprime (2 ^ (e + 1)) r :=
        Nat.Coprime.pow_left (e + 1) (Nat.coprime_two_left.2 (Nat.odd_iff.2 hrodd))
      rw [h2k, Nat.totient_mul hcop, Nat.totient_prime_pow Nat.prime_two (by omega),
          Nat.totient_prime hr]
      simp
    set φ := 2 ^ e * (r - 1)
    have hr4 : 4 ≤ r - 1 := by omega
    have hφ_ge4 : 4 ≤ φ := by
      have : 1 ≤ 2 ^ e := Nat.one_le_pow _ _ (by decide)
      dsimp only [φ]; nlinarith
    -- Factor 2^(2k) - 1 = (2^k - 1) * (2^k + 1)
    have hfac1 : 2 ^ (2 * k) - 1 = (2 ^ k - 1) * (2 ^ k + 1) := by
      rw [two_mul, pow_add]
      exact nat_sq_sub_one_eq_mul_w57 _ (Nat.one_le_pow _ _ (by decide))
    rw [hfac1] at hpdvd
    -- Helper: if p < 2^φ, contradiction from 5^φ * φ^φ < (5k)^φ!
    have hkill_lt_pow2 : p < 2 ^ φ → False := by
      intro hplt
      rw [hphi] at hlt
      have hm1_5 : (5 : ℤ) ≤ ((m1 : ℤ) - 1) ^ 2 + 1 := by nlinarith
      have hφ_lt_k : (φ : ℤ) ≤ (k : ℤ) := by dsimp only [φ, k]; norm_cast; exact Nat.mul_le_mul_left _ (by omega)
      have h5φ_le : (5 : ℤ) * (φ : ℤ) ≤ (((m1 : ℤ) - 1) ^ 2 + 1) * (k : ℤ) := by nlinarith
      have hpow_lhs : ((5 : ℤ) * (φ : ℤ)) ^ φ ≤ ((((m1 : ℤ) - 1) ^ 2 + 1) * (k : ℤ)) ^ φ :=
        pow_le_pow_left₀ (by positivity) h5φ_le φ
      have hp_sq_lt : (p : ℤ) ^ 2 < (4 : ℤ) ^ φ := by
        have hpZ : (p : ℤ) < (2 : ℤ) ^ φ := by exact_mod_cast hplt
        have h1 : (p : ℤ) ^ 2 < ((2 : ℤ) ^ φ) ^ 2 := by nlinarith
        have h2 : ((2 : ℤ) ^ φ) ^ 2 = (4 : ℤ) ^ φ := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
        linarith
      have h4_le_5 : (4 : ℤ) ^ φ ≤ (5 : ℤ) ^ φ := pow_le_pow_left₀ (by decide) (by decide) φ
      have hφ_pow_pos : (0 : ℤ) < (φ : ℤ) ^ φ := by positivity
      have hcomp : (p : ℤ) ^ 2 * (φ : ℤ) ^ φ < ((5 : ℤ) * (φ : ℤ)) ^ φ := by
        rw [mul_pow]
        exact mul_lt_mul_of_pos_right (lt_of_lt_of_le hp_sq_lt h4_le_5) hφ_pow_pos
      linarith
    rcases hp.dvd_mul.1 hpdvd with hdiv_minus | hdiv_plus
    · -- Subcase A: p | (2^k - 1)
      cases e with
      | zero =>
        -- e = 0: k = r, φ = r - 1, p ≤ 2^r - 1 < 2^r; use Bernoulli (r/(r-1))^(r-1) ≥ 2 & 2*5^(r-1) > 4^r!
        have hp_lt_2r : p < 2 ^ r := by
          have hpos : 0 < 2 ^ r - 1 := by
            have : 2 ^ 1 ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) (by omega)
            omega
          have hdiv_r : p ∣ 2 ^ r - 1 := by simpa [k] using hdiv_minus
          have hle := Nat.le_of_dvd hpos hdiv_r
          omega
        rw [hphi] at hlt
        have hk_eq : k = r := by dsimp only [k]; simp
        have hφ_eq : φ = r - 1 := by dsimp only [φ]; simp
        rw [hk_eq, hφ_eq] at hlt
        have hm1_5 : (5 : ℤ) ≤ ((m1 : ℤ) - 1) ^ 2 + 1 := by nlinarith
        have h5r_le : ((5 * r : ℕ) : ℤ) ^ (r - 1) ≤ ((((m1 : ℤ) - 1) ^ 2 + 1) * (r : ℤ)) ^ (r - 1) := by
          have h1 : ((5 * r : ℕ) : ℤ) ≤ (((m1 : ℤ) - 1) ^ 2 + 1) * (r : ℤ) := by push_cast; nlinarith
          exact pow_le_pow_left₀ (by positivity) h1 (r - 1)
        -- Bernoulli: r^(r-1) = ((r-1)+1)^(r-1) ≥ 2 * (r-1)^(r-1)
        have hbern : 2 * (r - 1) ^ (r - 1) ≤ r ^ (r - 1) := by
          have hb := bernoulli_nat_add_one_pow_w57 (r - 1) (r - 1)
          rw [show r - 1 + 1 = r by omega] at hb
          have hpow : (r - 1) * (r - 1) ^ (r - 1 - 1) = (r - 1) ^ (r - 1) := by
            rw [← pow_succ', show r - 1 - 1 + 1 = r - 1 by omega]
          omega
        -- 4^r < 2 * 5^(r-1) since r - 1 ≥ 4
        have h45 : 4 ^ r < 2 * 5 ^ (r - 1) := by
          have := two_mul_five_pow_gt_four_pow_succ_w57 (r - 1) (by omega)
          rwa [show r - 1 + 1 = r by omega] at this
        have hnat_ineq : p ^ 2 * (r - 1) ^ (r - 1) < (5 * r) ^ (r - 1) := by
          have hp2_lt : p ^ 2 < 4 ^ r := by
            calc p ^ 2 < (2 ^ r) ^ 2 := Nat.pow_lt_pow_left hp_lt_2r (by decide)
              _ = 4 ^ r := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
          have h1 : p ^ 2 * (r - 1) ^ (r - 1) < 4 ^ r * (r - 1) ^ (r - 1) :=
            Nat.mul_lt_mul_of_pos_right hp2_lt (Nat.pow_pos (by omega))
          have h2 : 4 ^ r * (r - 1) ^ (r - 1) < (2 * 5 ^ (r - 1)) * (r - 1) ^ (r - 1) :=
            Nat.mul_lt_mul_of_pos_right h45 (Nat.pow_pos (by omega))
          have h3 : (2 * 5 ^ (r - 1)) * (r - 1) ^ (r - 1) ≤ (5 * r) ^ (r - 1) := by
            rw [mul_pow]
            calc (2 * 5 ^ (r - 1)) * (r - 1) ^ (r - 1) = 5 ^ (r - 1) * (2 * (r - 1) ^ (r - 1)) := by ring
              _ ≤ 5 ^ (r - 1) * r ^ (r - 1) := Nat.mul_le_mul_left _ hbern
          omega
        have hint : (p : ℤ) ^ 2 * ((r - 1 : ℕ) : ℤ) ^ (r - 1) < ((5 * r : ℕ) : ℤ) ^ (r - 1) := by
          exact_mod_cast hnat_ineq
        linarith
      | succ e' =>
        -- e = e' + 1 ≥ 1: 2^k - 1 = (2^(k/2) - 1) * (2^(k/2) + 1) ⇒ p ≤ 2^(2^e' * r) + 1 < 2^φ!
        set kh := 2 ^ e' * r
        have hkh_ge1 : 1 ≤ kh := Nat.mul_pos (Nat.pow_pos (by decide)) hr.pos
        have hk2 : k = 2 * kh := by dsimp only [k, kh]; rw [pow_succ']; ring
        have hfac2 : 2 ^ k - 1 = (2 ^ kh - 1) * (2 ^ kh + 1) := by
          rw [hk2, two_mul, pow_add]
          exact nat_sq_sub_one_eq_mul_w57 _ (Nat.one_le_pow _ _ (by decide))
        rw [hfac2] at hdiv_minus
        have hp_le : p ≤ 2 ^ kh + 1 := by
          rcases hp.dvd_mul.1 hdiv_minus with h1 | h2
          · have hpos : 0 < 2 ^ kh - 1 := by
              have : 2 ^ 1 ≤ 2 ^ kh := Nat.pow_le_pow_right (by decide) hkh_ge1
              omega
            exact le_trans (Nat.le_of_dvd hpos h1) (by omega)
          · exact Nat.le_of_dvd (by positivity) h2
        have hkh_lt : kh + 1 ≤ φ := by
          have : 1 ≤ 2 ^ e' := Nat.one_le_pow _ _ (by decide)
          have hr_eq : r - 1 + 1 = r := by omega
          have hφ_def : φ = 2 * 2 ^ e' * (r - 1) := by dsimp only [φ]; rw [pow_succ']
          dsimp only [kh]; nlinarith
        have hlt_2phi : p < 2 ^ φ := by
          have h1 : 2 ^ kh + 1 < 2 ^ (kh + 1) := by
            rw [pow_succ']
            have : 2 ≤ 2 ^ kh := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hkh_ge1)
            omega
          exact lt_of_le_of_lt hp_le (lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) hkh_lt))
        exact hkill_lt_pow2 hlt_2phi
    · -- Subcase B: p | (2^k + 1) = (2^(2^e) + 1) * ((2^k + 1) / (2^(2^e) + 1)) ⇒ p < 2^φ!
      set a := 2 ^ (2 ^ e)
      have hpow_a : a ^ r = 2 ^ k := by dsimp only [a, k]; rw [← pow_mul]
      -- Since r is odd, (a + 1) | (a^r + 1) with quotient Q_a = (a^r + 1)/(a + 1) < 2^φ!
      have hdvd_a : (a + 1) ∣ (2 ^ k + 1) := by
        rw [← hpow_a]
        have hZ : ((a : ℤ) + 1) ∣ ((a : ℤ) ^ r + 1) := by
          have hgeom := geom_sum_mul (-(a : ℤ)) r
          have hodd : (-(a : ℤ)) ^ r = -((a : ℤ) ^ r) := by
            have hre : r = 2 * (r / 2) + 1 := by omega
            rw [hre, pow_add, pow_mul, neg_pow_two, pow_one]; ring
          rw [hodd] at hgeom
          refine ⟨∑ i ∈ Finset.range r, (-(a : ℤ)) ^ i, ?_⟩
          linear_combination hgeom
        exact Int.natCast_dvd_natCast.1 (by push_cast; exact hZ)
      rcases hdvd_a with ⟨qA, hqA⟩
      rw [hqA] at hdiv_plus
      have hp_lt_2phi : p < 2 ^ φ := by
        rcases hp.dvd_mul.1 hdiv_plus with h1 | h2
        · have hle := Nat.le_of_dvd (by positivity) h1
          have h1' : 2 ^ e + 1 ≤ φ := by
            have : 1 ≤ 2 ^ e := Nat.one_le_pow _ _ (by decide)
            dsimp only [φ]; nlinarith
          have h2' : 2 ^ (2 ^ e) + 1 < 2 ^ (2 ^ e + 1) := by
            rw [pow_succ']
            have : 2 ≤ 2 ^ (2 ^ e) := le_trans (by decide : 2 ≤ 2 ^ 1)
              (Nat.pow_le_pow_right (by decide) (Nat.one_le_pow _ _ (by decide)))
            omega
          exact lt_of_le_of_lt hle (lt_of_lt_of_le h2' (Nat.pow_le_pow_right (by decide) h1'))
        · have hqA_pos : 0 < qA := by
            by_contra h0; push Not at h0
            have : qA = 0 := by omega
            rw [this, mul_zero] at hqA; omega
          have hle := Nat.le_of_dvd hqA_pos h2
          have hqA_lt : qA < 2 ^ φ := by
            by_contra hge; push Not at hge
            have hprod : (a + 1) * 2 ^ φ ≤ (a + 1) * qA := Nat.mul_le_mul_left _ hge
            rw [← hqA] at hprod
            have hmul_pow : a * 2 ^ φ = 2 ^ k := by
              dsimp only [a, φ, k]
              rw [← pow_add]
              congr 1
              have : 2 ^ e + 2 ^ e * (r - 1) = 2 ^ e * (1 + (r - 1)) := by ring
              rw [this, show 1 + (r - 1) = r by omega]
            have h2phi_gt1 : 1 < 2 ^ φ := by
              have : 2 ^ 1 ≤ 2 ^ φ := Nat.pow_le_pow_right (by decide) (by omega)
              omega
            rw [add_mul, one_mul, hmul_pow] at hprod
            omega
          exact lt_of_le_of_lt hle hqA_lt
      exact hkill_lt_pow2 hp_lt_2phi

/-- **Theorem 3.2 (`[OB2(b3)]` Universal Non-Power-of-2 Structural Cap `|H| = 2^{e+1} r ⇒ m_1 ≤ r - 1`)**:
For EVERY `e ≥ 0`, EVERY odd prime `r ≥ 3` (`k := 2^e * r`), and EVERY odd prime `p` with an
element `r_0 : ZMod p` satisfying `r_0^k = -1` and `r_0^{2^e} ≠ -1`, the `r` exponents
`t ↦ 2^{e+1} * t` (`t : Fin r`) are:
1. Strictly distinct in `[0, 2k)`;
2. 100% antipodal-free (`∀ t1 t2, (2^{e+1} t1) % (2k) ≠ (2^{e+1} t2 + k) % (2k)`);
3. An exact length-`r` all-`+1` vanishing sum **`∑ t : Fin r, r_0 ^ (2^{e+1} * t.val) = 0`** in
   `ZMod p` (AND universally **`Φ_{2k} ℤ ∣ ∑ t : Fin r, X ^ (2^{e+1} * t.val)`** in `ℤ[X]`!),
proving why ANY `p`-independent odd-`m_1` kill at `|H| = 2^{e+1} r` is structurally capped at
**`m_1 ≤ r - 1`** regardless of how large `p` is! -/
theorem universal_non_power_of_two_r_minus_one_structural_cap_w57
    {e r : ℕ} (hr : Nat.Prime r) (hrodd : r % 2 = 1) :
    let k := 2 ^ e * r
    let step := 2 * 2 ^ e
    -- 1. Distinct in [0, 2k)
    (∀ t : Fin r, step * t.val < 2 * k) ∧
    (∀ t1 t2 : Fin r, step * t1.val = step * t2.val → t1 = t2) ∧
    -- 2. 100% antipodal-free mod 2k
    (∀ t1 t2 : Fin r, (step * t1.val) % (2 * k) ≠ (step * t2.val + k) % (2 * k)) ∧
    -- 3. Universal polynomial divisibility Φ_{2k} ℤ ∣ ∑ X^(step * t)
    (Polynomial.cyclotomic (2 * k) ℤ ∣ ∑ t : Fin r, (Polynomial.X ^ (step * t.val) : Polynomial ℤ)) ∧
    -- 4. Exact all-+1 length-r vanishing sum in ZMod p for EVERY odd prime p with r0^k = -1, r0^(2^e) ≠ -1
    (∀ {p : ℕ}, Nat.Prime p → p ≠ 2 → ∀ r0 : ZMod p,
      r0 ^ k = -1 → r0 ^ (2 ^ e) ≠ -1 →
      ∑ t : Fin r, r0 ^ (step * t.val) = 0) := by
  intro k step
  have h2e_pos : 0 < 2 ^ e := Nat.pow_pos (by decide)
  have hstep_pos : 0 < step := by dsimp only [step]; omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro t
    have hmul : 2 * k = step * r := by dsimp only [k, step]; ring
    rw [hmul]
    exact Nat.mul_lt_mul_of_pos_left t.isLt hstep_pos
  · intro t1 t2 heq
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left hstep_pos heq)
  · intro t1 t2 heq
    -- Modulo 2 * 2^e: LHS ≡ 0, RHS ≡ 2^e * r ≡ 2^e ≠ 0 (since r is odd)!
    have hstep_dvd : step ∣ (2 * k) := ⟨r, by dsimp only [k, step]; ring⟩
    have hmod_step := congrArg (· % step) heq
    rw [Nat.mod_mod_of_dvd _ hstep_dvd, Nat.mod_mod_of_dvd _ hstep_dvd] at hmod_step
    have hlhs : (step * t1.val) % step = 0 := Nat.mul_mod_right step t1.val
    have hrhs : (step * t2.val + k) % step = 2 ^ e := by
      rw [Nat.mul_add_mod]
      have hk_split : k = step * (r / 2) + 2 ^ e := by
        have hr2 : r = 2 * (r / 2) + 1 := by omega
        dsimp only [k, step]
        conv_lhs => rw [hr2]
        ring
      rw [hk_split, Nat.mul_add_mod, Nat.mod_eq_of_lt (by dsimp only [step]; omega)]
    rw [hlhs, hrhs] at hmod_step
    omega
  · have hbranch : ∑ t : Fin r, (Polynomial.X ^ (step * t.val) : Polynomial ℤ) =
        cyclotomicBranchPolyW57 (2 * k) r := by
      dsimp only [cyclotomicBranchPolyW57]
      rw [Fin.sum_univ_eq_sum_range (fun j => (Polynomial.X ^ (step * j) : Polynomial ℤ)) r]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hdiv : 2 * k / r = step := by
        have h1 : 2 * k = step * r := by dsimp only [k, step]; ring
        rw [h1, Nat.mul_div_cancel _ hr.pos]
      rw [hdiv, mul_comm step j]
    rw [hbranch]
    have h2k_ge1 : 1 ≤ 2 * k := Nat.mul_pos (by decide) (Nat.mul_pos (Nat.pow_pos (by decide)) hr.pos)
    exact cyclotomic_dvd_branchPoly_w57 h2k_ge1
      hr.two_le ⟨step, by dsimp only [k, step]; ring⟩
  · intro p hp hp2 r0 hr0_neg hr0_not_neg
    have : Fact (Nat.Prime p) := ⟨hp⟩
    set ω : ZMod p := r0 ^ step
    have hω_r : ω ^ r = 1 := by
      dsimp only [ω, step]
      rw [← pow_mul, show 2 * 2 ^ e * r = k * 2 by dsimp only [k]; ring, pow_mul, hr0_neg]
      norm_num
    have hω_ne1 : ω ≠ 1 := by
      intro h1
      have hsq : (r0 ^ (2 ^ e)) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm (2 ^ e) 2]; exact h1
      have hdiff : (r0 ^ (2 ^ e) - 1) * (r0 ^ (2 ^ e) + 1) = 0 := by linear_combination hsq
      rcases mul_eq_zero.1 hdiff with h_one | h_neg
      · have h2e_one : r0 ^ (2 ^ e) = 1 := sub_eq_zero.1 h_one
        have hk_one : r0 ^ k = 1 := by dsimp only [k]; rw [pow_mul, h2e_one, one_pow]
        rw [hk_one] at hr0_neg
        have h2_zero : (2 : ZMod p) = 0 := by linear_combination hr0_neg
        have h2p : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).1 h2_zero
        exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h2p)
      · exact hr0_not_neg (eq_neg_of_add_eq_zero_left h_neg)
    have hsum_eq : ∑ t : Fin r, r0 ^ (step * t.val) = ∑ j ∈ Finset.range r, ω ^ j := by
      rw [Fin.sum_univ_eq_sum_range (fun j => r0 ^ (step * j)) r]
      exact Finset.sum_congr rfl fun j _ => by dsimp only [ω]; rw [pow_mul]
    rw [hsum_eq]
    have hgeom := geom_sum_mul ω r
    rw [hω_r, sub_self] at hgeom
    exact (mul_eq_zero.1 hgeom).resolve_right (sub_ne_zero.2 hω_ne1)

/-!
## Section 4: Regime-2 `|H| = 4` Quadratic Dominance (`(m_1 - 1)^2 + 1 < p`) & `|H| = 8` Octic
## Dominance (`((m_1 - 1)^2 + 1)^2 < p`) — Pure Gaussian/Octic Norm Proofs, ZERO Matrices!
## Plus Concrete Kills up to `m_1 ≤ 317`, Sharp Falsifications, & Grand Master Capstone (`[OB2(b4)]`)
-/

/-- Cyclic successor on `Fin m` (`1 ≤ m`). -/
def nextIdxW57 {m : ℕ} (hm : 1 ≤ m) (j : Fin m) : Fin m :=
  ⟨(j.val + 1) % m, Nat.mod_lt _ (by omega)⟩

/-- Modular projection `ℕ → Fin m` (`1 ≤ m`). -/
def modFinW57 {m : ℕ} (hm : 1 ≤ m) (i : ℕ) : Fin m :=
  ⟨i % m, Nat.mod_lt _ (by omega)⟩

/-- Completely general UNEQUAL-DESCENT `m`-circuit over `ℤ_{(2)}` for `q x + w` (`0` `Collatz/` deps!). -/
structure GeneralQCircuitZ2W57 (q m : ℕ) where
  hq_odd : q % 2 = 1
  hq3 : 3 ≤ q
  hm : 1 ≤ m
  a : Fin m → ℕ
  d : Fin m → ℕ
  hd : ∀ j : Fin m, 2 ≤ d j
  w : ℤ
  x : Fin m → ℤ
  hstep : ∀ j : Fin m,
    (2 : ℤ) ^ (a j + d j) * ((q : ℤ) - 2) * x (nextIdxW57 hm j) =
      (q : ℤ) ^ (a j + 1) * ((q : ℤ) - 2) * x j +
        w * ((q : ℤ) ^ (a j + 1) - (2 : ℤ) ^ (a j + 1))

def GeneralQCircuitZ2W57.totalK {q m : ℕ} (c : GeneralQCircuitZ2W57 q m) : ℕ :=
  ∑ j : Fin m, (c.a j + 1)

def GeneralQCircuitZ2W57.totalS {q m : ℕ} (c : GeneralQCircuitZ2W57 q m) : ℕ :=
  ∑ j : Fin m, (c.a j + c.d j)

def GeneralQCircuitZ2W57.denom {q m : ℕ} (c : GeneralQCircuitZ2W57 q m) : ℤ :=
  (2 : ℤ) ^ c.totalS - (q : ℤ) ^ c.totalK

def stepMultUnequalW57 {R : Type*} [CommRing R] {q m : ℕ}
    (c : GeneralQCircuitZ2W57 q m) (inv2 : R) (j : Fin m) : R :=
  ((q : R) * inv2) ^ (c.a j + 1) * inv2 ^ (c.d j - 1)

private lemma general_q_unequal_step_int_w57 {q m : ℕ}
    (c : GeneralQCircuitZ2W57 q m) (j : Fin m) :
    (2 : ℤ) ^ (c.a j + c.d j) * (((q : ℤ) - 2) * c.x (nextIdxW57 c.hm j) + c.w) =
      (q : ℤ) ^ (c.a j + 1) * (((q : ℤ) - 2) * c.x j + c.w) +
        c.w * (2 : ℤ) ^ (c.a j + 1) * ((2 : ℤ) ^ (c.d j - 1) - 1) := by
  have h2d : (2 : ℤ) ^ (c.a j + c.d j) = (2 : ℤ) ^ (c.a j + 1) * (2 : ℤ) ^ (c.d j - 1) := by
    have := c.hd j
    rw [← pow_add]; congr 1; omega
  have hstep := c.hstep j
  calc
    (2 : ℤ) ^ (c.a j + c.d j) * (((q : ℤ) - 2) * c.x (nextIdxW57 c.hm j) + c.w)
        = (2 : ℤ) ^ (c.a j + c.d j) * ((q : ℤ) - 2) * c.x (nextIdxW57 c.hm j) +
            (2 : ℤ) ^ (c.a j + c.d j) * c.w := by ring
    _ = (q : ℤ) ^ (c.a j + 1) * ((q : ℤ) - 2) * c.x j +
          c.w * ((q : ℤ) ^ (c.a j + 1) - (2 : ℤ) ^ (c.a j + 1)) +
          (2 : ℤ) ^ (c.a j + 1) * (2 : ℤ) ^ (c.d j - 1) * c.w := by rw [hstep, h2d]
    _ = (q : ℤ) ^ (c.a j + 1) * (((q : ℤ) - 2) * c.x j + c.w) +
          c.w * (2 : ℤ) ^ (c.a j + 1) * ((2 : ℤ) ^ (c.d j - 1) - 1) := by ring

private lemma general_q_unequal_step_zmod_w57 {q m p : ℕ}
    (c : GeneralQCircuitZ2W57 q m) (inv2 : ZMod p) (hinv2 : (2 : ZMod p) * inv2 = 1) (j : Fin m) :
    ((((q : ℤ) - 2) * c.x (nextIdxW57 c.hm j) + c.w : ℤ) : ZMod p) =
      stepMultUnequalW57 c inv2 j * ((((q : ℤ) - 2) * c.x j + c.w : ℤ) : ZMod p) +
        (c.w : ZMod p) * (1 - inv2 ^ (c.d j - 1)) := by
  have hcast :
      (((2 : ℤ) ^ (c.a j + c.d j) * (((q : ℤ) - 2) * c.x (nextIdxW57 c.hm j) + c.w) : ℤ) : ZMod p) =
        (((q : ℤ) ^ (c.a j + 1) * (((q : ℤ) - 2) * c.x j + c.w) +
          c.w * (2 : ℤ) ^ (c.a j + 1) * ((2 : ℤ) ^ (c.d j - 1) - 1) : ℤ) : ZMod p) :=
    congrArg (Int.cast : ℤ → ZMod p) (general_q_unequal_step_int_w57 c j)
  have hinv_pow : ∀ k : ℕ, inv2 ^ k * (2 : ZMod p) ^ k = 1 := fun k => by
    rw [← mul_pow, mul_comm, hinv2, one_pow]
  have hdj : c.a j + c.d j = (c.a j + 1) + (c.d j - 1) := by have := c.hd j; omega
  have hmul := congrArg (fun z : ZMod p => inv2 ^ (c.a j + c.d j) * z) hcast
  simp only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_sub, Int.cast_natCast,
    Int.cast_ofNat, Int.cast_one] at hmul
  have hlhs : inv2 ^ (c.a j + c.d j) *
      ((2 : ZMod p) ^ (c.a j + c.d j) *
        ((((q : ZMod p) - 2) * (c.x (nextIdxW57 c.hm j) : ZMod p) + (c.w : ZMod p)))) =
      (((q : ZMod p) - 2) * (c.x (nextIdxW57 c.hm j) : ZMod p) + (c.w : ZMod p)) := by
    rw [← mul_assoc, hinv_pow, one_mul]
  have hrhs1 : inv2 ^ (c.a j + c.d j) * (q : ZMod p) ^ (c.a j + 1) =
      stepMultUnequalW57 c inv2 j := by
    rw [hdj, pow_add, stepMultUnequalW57, mul_pow]; ring
  have hrhs2 : inv2 ^ (c.a j + c.d j) *
      ((c.w : ZMod p) * (2 : ZMod p) ^ (c.a j + 1) * ((2 : ZMod p) ^ (c.d j - 1) - 1)) =
      (c.w : ZMod p) * (1 - inv2 ^ (c.d j - 1)) := by
    rw [hdj, pow_add]
    calc
      inv2 ^ (c.a j + 1) * inv2 ^ (c.d j - 1) *
          ((c.w : ZMod p) * (2 : ZMod p) ^ (c.a j + 1) * ((2 : ZMod p) ^ (c.d j - 1) - 1))
          = (c.w : ZMod p) * (inv2 ^ (c.a j + 1) * (2 : ZMod p) ^ (c.a j + 1)) *
              (inv2 ^ (c.d j - 1) * (2 : ZMod p) ^ (c.d j - 1) - inv2 ^ (c.d j - 1)) := by ring
      _ = (c.w : ZMod p) * 1 * (1 - inv2 ^ (c.d j - 1)) := by rw [hinv_pow, hinv_pow]
      _ = (c.w : ZMod p) * (1 - inv2 ^ (c.d j - 1)) := by ring
  rw [hlhs, mul_add] at hmul
  have h1 : inv2 ^ (c.a j + c.d j) *
      ((q : ZMod p) ^ (c.a j + 1) *
        ((((q : ZMod p) - 2) * (c.x j : ZMod p) + (c.w : ZMod p)))) =
      stepMultUnequalW57 c inv2 j *
        ((((q : ZMod p) - 2) * (c.x j : ZMod p) + (c.w : ZMod p))) := by
    rw [← mul_assoc, hrhs1]
  rw [h1, hrhs2] at hmul
  simpa only [Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_natCast, Int.cast_ofNat] using hmul

private lemma general_q_unequal_unroll_w57 {q m p : ℕ}
    (c : GeneralQCircuitZ2W57 q m) (inv2 : ZMod p) (hinv2 : (2 : ZMod p) * inv2 = 1) :
    ∀ k : ℕ, k ≤ m →
      ((((q : ℤ) - 2) * c.x (modFinW57 c.hm k) + c.w : ℤ) : ZMod p) =
        (∏ i ∈ Finset.range k, stepMultUnequalW57 c inv2 (modFinW57 c.hm i)) *
          ((((q : ℤ) - 2) * c.x (modFinW57 c.hm 0) + c.w : ℤ) : ZMod p) +
        (c.w : ZMod p) *
          ∑ j ∈ Finset.range k,
            (1 - inv2 ^ (c.d (modFinW57 c.hm j) - 1)) *
              ∏ i ∈ Finset.Ico (j + 1) k, stepMultUnequalW57 c inv2 (modFinW57 c.hm i) := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hkm
    have hklt : k < m := by omega
    have hstep := general_q_unequal_step_zmod_w57 c inv2 hinv2 (modFinW57 c.hm k)
    have hnext : nextIdxW57 c.hm (modFinW57 c.hm k) = modFinW57 c.hm (k + 1) := by
      ext; simp [nextIdxW57, modFinW57, Nat.mod_eq_of_lt hklt]
    rw [hnext, ih (by omega)] at hstep
    rw [hstep, Finset.prod_range_succ, Finset.sum_range_succ, Finset.Ico_self, Finset.prod_empty,
      mul_one]
    have hmul_sum :
        stepMultUnequalW57 c inv2 (modFinW57 c.hm k) *
          ∑ j ∈ Finset.range k,
            (1 - inv2 ^ (c.d (modFinW57 c.hm j) - 1)) *
              ∏ i ∈ Finset.Ico (j + 1) k, stepMultUnequalW57 c inv2 (modFinW57 c.hm i) =
        ∑ j ∈ Finset.range k,
          (1 - inv2 ^ (c.d (modFinW57 c.hm j) - 1)) *
            ∏ i ∈ Finset.Ico (j + 1) (k + 1), stepMultUnequalW57 c inv2 (modFinW57 c.hm i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjk : j + 1 ≤ k := by rw [Finset.mem_range] at hj; omega
      rw [Finset.prod_Ico_succ_top hjk]; ring
    calc
      stepMultUnequalW57 c inv2 (modFinW57 c.hm k) *
          ((∏ i ∈ Finset.range k, stepMultUnequalW57 c inv2 (modFinW57 c.hm i)) *
              ((((q : ℤ) - 2) * c.x (modFinW57 c.hm 0) + c.w : ℤ) : ZMod p) +
            (c.w : ZMod p) *
              ∑ j ∈ Finset.range k,
                (1 - inv2 ^ (c.d (modFinW57 c.hm j) - 1)) *
                  ∏ i ∈ Finset.Ico (j + 1) k, stepMultUnequalW57 c inv2 (modFinW57 c.hm i)) +
          (c.w : ZMod p) * (1 - inv2 ^ (c.d (modFinW57 c.hm k) - 1))
          = (∏ i ∈ Finset.range k, stepMultUnequalW57 c inv2 (modFinW57 c.hm i)) *
              stepMultUnequalW57 c inv2 (modFinW57 c.hm k) *
              ((((q : ℤ) - 2) * c.x (modFinW57 c.hm 0) + c.w : ℤ) : ZMod p) +
            (c.w : ZMod p) *
              (stepMultUnequalW57 c inv2 (modFinW57 c.hm k) *
                ∑ j ∈ Finset.range k,
                  (1 - inv2 ^ (c.d (modFinW57 c.hm j) - 1)) *
                    ∏ i ∈ Finset.Ico (j + 1) k, stepMultUnequalW57 c inv2 (modFinW57 c.hm i)) +
            (c.w : ZMod p) * (1 - inv2 ^ (c.d (modFinW57 c.hm k) - 1)) := by ring
      _ = (∏ i ∈ Finset.range k, stepMultUnequalW57 c inv2 (modFinW57 c.hm i)) *
            stepMultUnequalW57 c inv2 (modFinW57 c.hm k) *
            ((((q : ℤ) - 2) * c.x (modFinW57 c.hm 0) + c.w : ℤ) : ZMod p) +
          (c.w : ZMod p) *
            ((∑ j ∈ Finset.range k,
                (1 - inv2 ^ (c.d (modFinW57 c.hm j) - 1)) *
                  ∏ i ∈ Finset.Ico (j + 1) (k + 1), stepMultUnequalW57 c inv2 (modFinW57 c.hm i)) +
              (1 - inv2 ^ (c.d (modFinW57 c.hm k) - 1))) := by rw [hmul_sum]; ring

private lemma stepMultUnequal_prod_eq_one_of_dvd_denom_w57 {q m p : ℕ}
    (c : GeneralQCircuitZ2W57 q m) (inv2 : ZMod p) (hinv2 : (2 : ZMod p) * inv2 = 1)
    (hdvd : (p : ℤ) ∣ c.denom) :
    ∏ i ∈ Finset.range m, stepMultUnequalW57 c inv2 (modFinW57 c.hm i) = 1 := by
  have hprod_fin :
      ∏ i ∈ Finset.range m, stepMultUnequalW57 c inv2 (modFinW57 c.hm i) =
        ∏ j : Fin m, stepMultUnequalW57 c inv2 j := by
    rw [← Fin.prod_univ_eq_prod_range (fun i => stepMultUnequalW57 c inv2 (modFinW57 c.hm i)) m]
    refine Finset.prod_congr rfl fun j _ => ?_
    congr 1; ext; simp [modFinW57, Nat.mod_eq_of_lt j.isLt]
  rw [hprod_fin]
  have hprod_val :
      ∏ j : Fin m, stepMultUnequalW57 c inv2 j =
        (q : ZMod p) ^ c.totalK * inv2 ^ c.totalS := by
    have hstep_eq : ∀ j : Fin m,
        stepMultUnequalW57 c inv2 j = (q : ZMod p) ^ (c.a j + 1) * inv2 ^ (c.a j + c.d j) := by
      intro j
      have hdj : c.a j + c.d j = (c.a j + 1) + (c.d j - 1) := by have := c.hd j; omega
      rw [stepMultUnequalW57, hdj, pow_add, mul_pow]; ring
    simp_rw [hstep_eq, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    rfl
  rw [hprod_val]
  have hD0 : (c.denom : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd c.denom p).2 hdvd
  have h2q : (q : ZMod p) ^ c.totalK = (2 : ZMod p) ^ c.totalS := by
    have hD1 : (2 : ZMod p) ^ c.totalS - (q : ZMod p) ^ c.totalK = 0 := by
      simpa [GeneralQCircuitZ2W57.denom] using hD0
    exact (sub_eq_zero.mp hD1).symm
  rw [h2q, ← mul_pow, hinv2, one_pow]

private lemma general_q_unequal_weighted_coset_sum_zero_w57 {q m p : ℕ}
    (c : GeneralQCircuitZ2W57 q m) (inv2 : ZMod p) (hinv2 : (2 : ZMod p) * inv2 = 1)
    (hdvd : (p : ℤ) ∣ c.denom) (hw : ¬ ((p : ℤ) ∣ c.w)) (hp : Nat.Prime p) :
    ∑ j : Fin m,
      (1 - inv2 ^ (c.d j - 1)) *
        ∏ i ∈ Finset.Ico (j.val + 1) m, stepMultUnequalW57 c inv2 (modFinW57 c.hm i) = 0 := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have hunroll := general_q_unequal_unroll_w57 c inv2 hinv2 m (le_refl m)
  have hmodm : modFinW57 c.hm m = modFinW57 c.hm 0 := by ext; simp [modFinW57]
  have hprod1 := stepMultUnequal_prod_eq_one_of_dvd_denom_w57 c inv2 hinv2 hdvd
  rw [hmodm, hprod1, one_mul] at hunroll
  have hwS0 : (c.w : ZMod p) *
      ∑ j ∈ Finset.range m,
        (1 - inv2 ^ (c.d (modFinW57 c.hm j) - 1)) *
          ∏ i ∈ Finset.Ico (j + 1) m, stepMultUnequalW57 c inv2 (modFinW57 c.hm i) = 0 := by
    linear_combination -hunroll
  have hw_ne0 : (c.w : ZMod p) ≠ 0 := by
    intro h0; exact hw ((ZMod.intCast_zmod_eq_zero_iff_dvd c.w p).1 h0)
  have hS0 : ∑ j ∈ Finset.range m,
      (1 - inv2 ^ (c.d (modFinW57 c.hm j) - 1)) *
        ∏ i ∈ Finset.Ico (j + 1) m, stepMultUnequalW57 c inv2 (modFinW57 c.hm i) = 0 :=
    (mul_eq_zero.1 hwS0).resolve_left hw_ne0
  rw [← Fin.sum_univ_eq_sum_range (fun j =>
      (1 - inv2 ^ (c.d (modFinW57 c.hm j) - 1)) *
        ∏ i ∈ Finset.Ico (j + 1) m, stepMultUnequalW57 c inv2 (modFinW57 c.hm i)) m] at hS0
  rw [← hS0]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hmf : modFinW57 c.hm j.val = j := by ext; simp [modFinW57, Nat.mod_eq_of_lt j.isLt]
  rw [hmf]

/-- Shared general-`k` half-folding lemma: reduces any active-set circuit equation with `r_0^k = -1`
and `m_1 < p` (all odd `m_1` automatic; even `m_1` antipodal-free) to a folded vector `v : Fin k → ℤ`
with `∑ (v a) r_0^a = 0`, `∑ |v a| ≤ m_1`, `≥ 2` nonzero entries, and `∑ (v a)^2 ≤ (m_1 - 1)^2 + 1`! -/
private lemma unequal_circuit_fold_half_vector_w57
    {q m k p m1 : ℕ} (hk : 1 ≤ k) (hm1 : 2 ≤ m1) (hp : Nat.Prime p) (hpm1 : m1 < p)
    (c : GeneralQCircuitZ2W57 q m) (inv2 r0 γ : ZMod p)
    (hinv2 : (2 : ZMod p) * inv2 = 1)
    (hr0_neg : r0 ^ k = -1)
    (hdvd : (p : ℤ) ∣ c.denom) (hw : ¬ ((p : ℤ) ∣ c.w))
    (exp : Fin m → ℕ)
    (hactive_const : ∀ j : Fin m, 1 - inv2 ^ (c.d j - 1) ≠ 0 → inv2 ^ (c.d j - 1) = γ)
    (hsuff : ∀ j : Fin m, 1 - inv2 ^ (c.d j - 1) ≠ 0 →
      ∏ i ∈ Finset.Ico (j.val + 1) m, stepMultUnequalW57 c inv2 (modFinW57 c.hm i) = r0 ^ (exp j))
    (hm_card : (Finset.univ.filter (fun j : Fin m => 1 - inv2 ^ (c.d j - 1) ≠ 0)).card = m1)
    (hnoncancel : m1 % 2 = 1 ∨
      ∀ j1 j2 : Fin m, 1 - inv2 ^ (c.d j1 - 1) ≠ 0 → 1 - inv2 ^ (c.d j2 - 1) ≠ 0 →
        exp j1 % (2 * k) ≠ (exp j2 + k) % (2 * k)) :
    ∃ v : Fin k → ℤ,
      (∑ a : Fin k, (v a : ZMod p) * r0 ^ a.val = 0) ∧
      (∃ a0 : Fin k, v a0 ≠ 0) ∧
      (∑ a : Fin k, (v a) ^ 2 ≤ ((m1 : ℤ) - 1) ^ 2 + 1) := by
  classical
  have : Fact (Nat.Prime p) := ⟨hp⟩
  let Sact := Finset.univ.filter (fun j : Fin m => 1 - inv2 ^ (c.d j - 1) ≠ 0)
  have hSact_ne : Sact.Nonempty := Finset.card_pos.1 (by dsimp only [Sact]; omega)
  rcases hSact_ne with ⟨j0, hj0⟩
  have h1g_ne : (1 - γ : ZMod p) ≠ 0 := by
    have h1 := (Finset.mem_filter.1 hj0).2; rwa [hactive_const j0 h1] at h1
  have hcoset := general_q_unequal_weighted_coset_sum_zero_w57 c inv2 hinv2 hdvd hw hp
  have hsum_act : (1 - γ) * ∑ j ∈ Sact, r0 ^ (exp j) = 0 := by
    rw [Finset.mul_sum, ← hcoset]
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin m))
      (fun j => 1 - inv2 ^ (c.d j - 1) ≠ 0)]
    have h0 : ∑ j ∈ Finset.univ.filter (fun j : Fin m => ¬ (1 - inv2 ^ (c.d j - 1) ≠ 0)),
        (1 - inv2 ^ (c.d j - 1)) * ∏ i ∈ Finset.Ico (j.val + 1) m, stepMultUnequalW57 c inv2 (modFinW57 c.hm i) = 0 :=
      Finset.sum_eq_zero fun j hj => by rw [not_not.1 (Finset.mem_filter.1 hj).2, zero_mul]
    rw [h0, add_zero]
    exact Finset.sum_congr rfl fun j hj => by
      have hj_act := (Finset.mem_filter.1 hj).2
      rw [hactive_const j hj_act, hsuff j hj_act]
  have hsum_r0 : ∑ j ∈ Sact, r0 ^ (exp j) = 0 := (mul_eq_zero.1 hsum_act).resolve_left h1g_ne
  have hr0_fold : ∀ u : ℕ, r0 ^ u = (((-1 : ℤ) ^ (u / k) : ℤ) : ZMod p) * r0 ^ (u % k) := fun u => by
    conv_lhs => rw [← Nat.div_add_mod u k]
    rw [pow_add, pow_mul, hr0_neg]; push_cast; rfl
  let v : Fin k → ℤ := fun a =>
    ∑ j ∈ Sact.filter (fun j => exp j % k = a.val), (-1 : ℤ) ^ (exp j / k)
  have hv_sum_zmod : ∑ a : Fin k, (v a : ZMod p) * r0 ^ a.val = 0 := by
    rw [← hsum_r0]
    have hmap : ∀ j ∈ Sact, (⟨exp j % k, Nat.mod_lt _ (by omega)⟩ : Fin k) ∈ (Finset.univ : Finset (Fin k)) :=
      fun _ _ => Finset.mem_univ _
    rw [← Finset.sum_fiberwise_of_maps_to hmap (fun j => r0 ^ (exp j))]
    refine Finset.sum_congr rfl fun a _ => ?_
    dsimp only [v]
    rw [Int.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr (by ext j; simp [Fin.ext_iff]) fun j hj => ?_
    have hrem : exp j % k = a.val := congrArg Fin.val (Finset.mem_filter.1 hj).2
    rw [hr0_fold (exp j), hrem]
  have hv_l1 : ∑ a : Fin k, |v a| ≤ (m1 : ℤ) := by
    have h1 : ∀ a : Fin k, |v a| ≤ ((Sact.filter (fun j => exp j % k = a.val)).card : ℤ) := fun a => by
      dsimp only [v]
      calc |∑ j ∈ Sact.filter (fun j => exp j % k = a.val), (-1 : ℤ) ^ (exp j / k)|
          ≤ ∑ j ∈ Sact.filter (fun j => exp j % k = a.val), |(-1 : ℤ) ^ (exp j / k)| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ _j ∈ Sact.filter (fun j => exp j % k = a.val), (1 : ℤ) :=
            Finset.sum_congr rfl fun _ _ => by rw [abs_pow, abs_neg, abs_one, one_pow]
        _ = ((Sact.filter (fun j => exp j % k = a.val)).card : ℤ) := by simp
    calc ∑ a : Fin k, |v a|
        ≤ ∑ a : Fin k, ((Sact.filter (fun j => exp j % k = a.val)).card : ℤ) := Finset.sum_le_sum fun a _ => h1 a
      _ = ((∑ a : Fin k, (Sact.filter (fun j => exp j % k = a.val)).card : ℕ) : ℤ) := by push_cast; rfl
      _ = (Sact.card : ℤ) := by
          congr 1
          have hmap : ∀ j ∈ Sact, (⟨exp j % k, Nat.mod_lt _ (by omega)⟩ : Fin k) ∈ (Finset.univ : Finset (Fin k)) :=
            fun _ _ => Finset.mem_univ _
          have hfb := Finset.sum_fiberwise_of_maps_to hmap (fun _ => (1 : ℕ))
          simp only [Finset.sum_const, smul_eq_mul, mul_one] at hfb
          rw [← hfb]
          refine Finset.sum_congr rfl fun a _ => congrArg Finset.card (by ext j; simp [Fin.ext_iff])
      _ = (m1 : ℤ) := by exact_mod_cast hm_card
  have hv_ne0 : ∃ a0 : Fin k, v a0 ≠ 0 := by
    rcases hnoncancel with hodd | hantip
    · have hv_sum_odd : (∑ a : Fin k, v a) % 2 = 1 := by
        have hsum_eq : ∑ a : Fin k, v a = ∑ j ∈ Sact, (-1 : ℤ) ^ (exp j / k) := by
          have hmap : ∀ j ∈ Sact, (⟨exp j % k, Nat.mod_lt _ (by omega)⟩ : Fin k) ∈ (Finset.univ : Finset (Fin k)) :=
            fun _ _ => Finset.mem_univ _
          rw [← Finset.sum_fiberwise_of_maps_to hmap (fun j => (-1 : ℤ) ^ (exp j / k))]
          refine Finset.sum_congr rfl fun a _ =>
            Finset.sum_congr (by ext j; simp [Fin.ext_iff]) fun _ _ => rfl
        rw [hsum_eq]
        have hmod2 : ∀ s : Finset (Fin m), (∑ j ∈ s, (-1 : ℤ) ^ (exp j / k)) % 2 = (s.card : ℤ) % 2 := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | insert j s hj ih =>
            rw [Finset.sum_insert hj, Finset.card_insert_of_notMem hj]
            have hsign : (-1 : ℤ) ^ (exp j / k) = 1 ∨ (-1 : ℤ) ^ (exp j / k) = -1 := neg_one_pow_eq_or ℤ (exp j / k)
            push_cast
            rcases hsign with hs | hs <;> rw [hs] <;> omega
        rw [hmod2 Sact, show (Sact.card : ℤ) = (m1 : ℤ) by exact_mod_cast hm_card]
        omega
      by_contra hall0; push Not at hall0
      have h0 : ∑ a : Fin k, v a = 0 := Finset.sum_eq_zero fun a _ => hall0 a
      rw [h0] at hv_sum_odd; omega
    · let a0 : Fin k := ⟨exp j0 % k, Nat.mod_lt _ (by omega)⟩
      refine ⟨a0, ?_⟩
      have hsame_sign : ∀ j ∈ Sact.filter (fun j => exp j % k = a0.val),
          (-1 : ℤ) ^ (exp j / k) = (-1 : ℤ) ^ (exp j0 / k) := by
        intro j hj
        have hj_act : j ∈ Sact := (Finset.mem_filter.1 hj).1
        have hrem : exp j % k = exp j0 % k := (Finset.mem_filter.1 hj).2
        have hpar : (exp j / k) % 2 = (exp j0 / k) % 2 := by
          by_contra hne_par
          have h1 : exp j = k * (exp j / k) + exp j % k := (Nat.div_add_mod (exp j) k).symm
          have hmod2k : exp j % (2 * k) = (exp j0 + k) % (2 * k) := by
            have hd1 : exp j / k = 2 * ((exp j / k) / 2) + (exp j / k) % 2 := (Nat.div_add_mod _ 2).symm
            have he1 : exp j % (2 * k) = k * ((exp j / k) % 2) + exp j % k := by
              have hrewrite : exp j = (2 * k) * ((exp j / k) / 2) + (k * ((exp j / k) % 2) + exp j % k) := by
                calc exp j = k * (2 * ((exp j / k) / 2) + (exp j / k) % 2) + exp j % k := by rw [← hd1]; exact h1
                  _ = (2 * k) * ((exp j / k) / 2) + (k * ((exp j / k) % 2) + exp j % k) := by ring
              conv_lhs => rw [hrewrite]
              rw [Nat.mul_add_mod]
              exact Nat.mod_eq_of_lt (by
                have hlt1 : exp j % k < k := Nat.mod_lt (exp j) (by omega)
                have hlt2 : (exp j / k) % 2 ≤ 1 := by omega
                nlinarith)
            have he2 : (exp j0 + k) % (2 * k) = k * (((exp j0 / k) + 1) % 2) + exp j0 % k := by
              have hdiv_add : (exp j0 + k) / k = exp j0 / k + 1 := Nat.add_div_right (exp j0) (by omega)
              have hmod_add : (exp j0 + k) % k = exp j0 % k := Nat.add_mod_right (exp j0) k
              have hd2' : (exp j0 + k) / k = 2 * (((exp j0 + k) / k) / 2) + ((exp j0 + k) / k) % 2 := (Nat.div_add_mod _ 2).symm
              have hrewrite : exp j0 + k = (2 * k) * (((exp j0 + k) / k) / 2) +
                  (k * (((exp j0 + k) / k) % 2) + (exp j0 + k) % k) := by
                have hbase := (Nat.div_add_mod (exp j0 + k) k).symm
                calc exp j0 + k = k * (2 * (((exp j0 + k) / k) / 2) + ((exp j0 + k) / k) % 2) + (exp j0 + k) % k := by rw [← hd2']; exact hbase
                  _ = (2 * k) * (((exp j0 + k) / k) / 2) + (k * (((exp j0 + k) / k) % 2) + (exp j0 + k) % k) := by ring
              conv_lhs => rw [hrewrite]
              rw [Nat.mul_add_mod, hdiv_add, hmod_add]
              exact Nat.mod_eq_of_lt (by
                have hlt1 : exp j0 % k < k := Nat.mod_lt (exp j0) (by omega)
                have hlt2 : (exp j0 / k + 1) % 2 ≤ 1 := by omega
                nlinarith)
            rw [he1, he2, hrem, show (exp j / k) % 2 = ((exp j0 / k) + 1) % 2 by omega]
          exact hantip j j0 (Finset.mem_filter.1 hj_act).2 (Finset.mem_filter.1 hj0).2 hmod2k
        have heq_pow : ∀ u w : ℕ, u % 2 = w % 2 → (-1 : ℤ) ^ u = (-1 : ℤ) ^ w := fun u w huw => by
          conv_lhs => rw [← Nat.div_add_mod u 2]
          conv_rhs => rw [← Nat.div_add_mod w 2]
          rw [pow_add, pow_mul, pow_add, pow_mul, huw]; norm_num
        exact heq_pow _ _ hpar
      dsimp only [v]
      rw [Finset.sum_congr rfl hsame_sign, Finset.sum_const, nsmul_eq_mul]
      have hcard_pos : 0 < (Sact.filter (fun j => exp j % k = a0.val)).card :=
        Finset.card_pos.2 ⟨j0, Finset.mem_filter.2 ⟨hj0, rfl⟩⟩
      exact mul_ne_zero (by omega) (pow_ne_zero _ (by decide))
  have hv_two_nz : ∃ a1 a2 : Fin k, a1 ≠ a2 ∧ v a1 ≠ 0 ∧ v a2 ≠ 0 := by
    rcases hv_ne0 with ⟨a0, ha0⟩
    by_contra hno2; push Not at hno2
    have hother0 : ∀ a : Fin k, a ≠ a0 → v a = 0 := fun a hne => hno2 a0 a hne.symm ha0
    have hsingle : (v a0 : ZMod p) * r0 ^ a0.val = 0 := by
      rw [← hv_sum_zmod, Finset.sum_eq_single a0]
      · intro a _ hne; rw [hother0 a hne, Int.cast_zero, zero_mul]
      · intro h; exact absurd (Finset.mem_univ a0) h
    have hr0_ne : r0 ≠ 0 := by
      intro h0
      have hpow0 : r0 ^ k = 0 := by rw [h0]; exact zero_pow (Nat.ne_of_gt (by omega : 0 < k))
      rw [hpow0] at hr0_neg
      exact one_ne_zero (neg_eq_zero.1 hr0_neg.symm)
    have hv0_zmod : (v a0 : ZMod p) = 0 := (mul_eq_zero.1 hsingle).resolve_right (pow_ne_zero _ hr0_ne)
    have hpdvd : (p : ℤ) ∣ v a0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (v a0) p).1 hv0_zmod
    have hp_le : (p : ℤ) ≤ |v a0| := Int.le_of_dvd (abs_pos.2 ha0) (by
      rcases abs_choice (v a0) with h | h <;> rw [h]; exact hpdvd; exact dvd_neg.2 hpdvd)
    have ha0_le : |v a0| ≤ (m1 : ℤ) :=
      le_trans (Finset.single_le_sum (f := fun a => |v a|) (fun _ _ => abs_nonneg _) (Finset.mem_univ a0)) hv_l1
    omega
  -- Sharp L^2 bound ∑ (v a)^2 ≤ (m1 - 1)^2 + 1!
  have hv_l2 : ∑ a : Fin k, (v a) ^ 2 ≤ ((m1 : ℤ) - 1) ^ 2 + 1 := by
    rcases hv_two_nz with ⟨a1, a2, hne, ha1, ha2⟩
    obtain ⟨amax, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin k)) (fun a => |v a|) ⟨a1, Finset.mem_univ a1⟩
    set M := |v amax|
    have hM_ge1 : 1 ≤ M := le_trans (Int.one_le_abs ha1) (hmax a1 (Finset.mem_univ a1))
    have hother : ∃ b : Fin k, b ≠ amax ∧ v b ≠ 0 := by
      by_cases h : a1 = amax
      · exact ⟨a2, h ▸ hne.symm, ha2⟩
      · exact ⟨a1, h, ha1⟩
    rcases hother with ⟨b, hb_ne, hb_nz⟩
    have hsplit_l1 : ∑ a : Fin k, |v a| = M + ∑ a ∈ Finset.univ.erase amax, |v a| :=
      (Finset.add_sum_erase Finset.univ (fun a => |v a|) (Finset.mem_univ amax)).symm
    have hrest_ge1 : 1 ≤ ∑ a ∈ Finset.univ.erase amax, |v a| :=
      le_trans (Int.one_le_abs hb_nz) (Finset.single_le_sum (f := fun a => |v a|) (fun _ _ => abs_nonneg _)
        (Finset.mem_erase.2 ⟨hb_ne, Finset.mem_univ b⟩))
    have hM_le : M ≤ (m1 : ℤ) - 1 := by omega
    have hrest_le : ∑ a ∈ Finset.univ.erase amax, |v a| ≤ (m1 : ℤ) - M := by omega
    have hrest_nn : 0 ≤ ∑ a ∈ Finset.univ.erase amax, |v a| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hsplit_l2 : ∑ a : Fin k, (v a) ^ 2 = (v amax) ^ 2 + ∑ a ∈ Finset.univ.erase amax, (v a) ^ 2 :=
      (Finset.add_sum_erase Finset.univ (fun a => (v a) ^ 2) (Finset.mem_univ amax)).symm
    have hrest_sq : ∑ a ∈ Finset.univ.erase amax, (v a) ^ 2 ≤ ((m1 : ℤ) - M) ^ 2 := by
      have h1 : ∑ a ∈ Finset.univ.erase amax, (v a) ^ 2 = ∑ a ∈ Finset.univ.erase amax, |v a| ^ 2 :=
        Finset.sum_congr rfl fun a _ => (sq_abs (v a)).symm
      rw [h1]
      exact le_trans (sum_sq_le_sq_sum_nonneg_w57 _ (fun a => |v a|) (fun _ _ => abs_nonneg _)) (by nlinarith)
    rw [hsplit_l2, ← sq_abs (v amax)]
    have hfac : (((m1 : ℤ) - 1) ^ 2 + 1) - (M ^ 2 + ((m1 : ℤ) - M) ^ 2) =
        2 * (M - 1) * ((m1 : ℤ) - 1 - M) := by ring
    have hnn : 0 ≤ 2 * (M - 1) * ((m1 : ℤ) - 1 - M) := by nlinarith
    linarith
  exact ⟨v, hv_sum_zmod, hv_ne0, hv_l2⟩

/-- **Theorem 4.1 (`[OB2(b4)]` Universal `|H| = 4` Quadratic Dominance Half-Parseval Circuit
Annihilation — Pure Gaussian Norm, ZERO Matrices, ZERO Distinctness, `m_1 ~ √p`!)**:
For EVERY `m_1 ≥ 2`, odd prime `p > m_1`, `r_0 : ZMod p` with `r_0^2 = -1`, and unequal-descent
circuit `c : GeneralQCircuitZ2W57 q m` (`p ∤ c.w`, completely arbitrary exponents `exp : Fin m → ℕ`,
automatic for ALL odd `m_1`, antipodal-free for even `m_1`):
if **`((m_1 : ℤ) - 1)^2 + 1 < (p : ℤ)`**, then **`¬ ((p : ℤ) ∣ c.denom)`**! -/
theorem universal_order_four_quadratic_dominance_half_parseval_annihilation_w57
    {q m p m1 : ℕ} (hm1 : 2 ≤ m1) (hp : Nat.Prime p) (hpm1 : m1 < p)
    (c : GeneralQCircuitZ2W57 q m) (inv2 r0 γ : ZMod p)
    (hinv2 : (2 : ZMod p) * inv2 = 1)
    (hr0_sq : r0 ^ 2 = -1)
    (hw : ¬ ((p : ℤ) ∣ c.w))
    (exp : Fin m → ℕ)
    (hactive_const : ∀ j : Fin m, 1 - inv2 ^ (c.d j - 1) ≠ 0 → inv2 ^ (c.d j - 1) = γ)
    (hsuff : ∀ j : Fin m, 1 - inv2 ^ (c.d j - 1) ≠ 0 →
      ∏ i ∈ Finset.Ico (j.val + 1) m, stepMultUnequalW57 c inv2 (modFinW57 c.hm i) = r0 ^ (exp j))
    (hm_card : (Finset.univ.filter (fun j : Fin m => 1 - inv2 ^ (c.d j - 1) ≠ 0)).card = m1)
    (hnoncancel : m1 % 2 = 1 ∨
      ∀ j1 j2 : Fin m, 1 - inv2 ^ (c.d j1 - 1) ≠ 0 → 1 - inv2 ^ (c.d j2 - 1) ≠ 0 →
        exp j1 % 4 ≠ (exp j2 + 2) % 4)
    (hbound : ((m1 : ℤ) - 1) ^ 2 + 1 < (p : ℤ)) :
    ¬ ((p : ℤ) ∣ c.denom) := by
  intro hdvd
  obtain ⟨v, hv_sum, hv_ne0, hv_l2⟩ := unequal_circuit_fold_half_vector_w57
    (k := 2) (by decide) hm1 hp hpm1 c inv2 r0 γ hinv2 hr0_sq hdvd hw exp hactive_const hsuff hm_card hnoncancel
  let v0 := v ⟨0, by decide⟩
  let v1 := v ⟨1, by decide⟩
  have hsum2 : (v0 : ZMod p) + (v1 : ZMod p) * r0 = 0 := by
    rw [Fin.sum_univ_two] at hv_sum
    simpa [v0, v1] using hv_sum
  have hnorm0 : ((v0 ^ 2 + v1 ^ 2 : ℤ) : ZMod p) = 0 := by
    push_cast
    calc (v0 : ZMod p) ^ 2 + (v1 : ZMod p) ^ 2
        = ((v0 : ZMod p) + (v1 : ZMod p) * r0) * ((v0 : ZMod p) - (v1 : ZMod p) * r0) +
            (v1 : ZMod p) ^ 2 * (r0 ^ 2 + 1) := by ring
      _ = 0 * ((v0 : ZMod p) - (v1 : ZMod p) * r0) + (v1 : ZMod p) ^ 2 * (-1 + 1) := by rw [hsum2, hr0_sq]
      _ = 0 := by ring
  have hpdvd : (p : ℤ) ∣ (v0 ^ 2 + v1 ^ 2) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 hnorm0
  have hQ_eq : ∑ a : Fin 2, (v a) ^ 2 = v0 ^ 2 + v1 ^ 2 := by rw [Fin.sum_univ_two]; rfl
  have hpos : 0 < v0 ^ 2 + v1 ^ 2 := by
    rcases hv_ne0 with ⟨a0, ha0⟩
    fin_cases a0
    · have : 0 < v0 ^ 2 := sq_pos_of_ne_zero ha0; nlinarith [sq_nonneg v1]
    · have : 0 < v1 ^ 2 := sq_pos_of_ne_zero ha0; nlinarith [sq_nonneg v0]
  have hp_le : (p : ℤ) ≤ v0 ^ 2 + v1 ^ 2 := Int.le_of_dvd hpos hpdvd
  linarith

/-- Elementary `ℤ` descent: `Q^2 = 2 * W^2 ⇒ Q = 0` (5 lines, zero `Irrational √2` imports!). -/
private lemma sq_eq_two_mul_sq_int_w57 : ∀ (n : ℕ) (Q W : ℤ), Q.natAbs ≤ n → Q ^ 2 = 2 * W ^ 2 → Q = 0
  | 0, Q, _, hle, _ => Int.natAbs_eq_zero.1 (by omega)
  | n + 1, Q, W, hle, heq => by
    by_cases hQ0 : Q = 0
    · exact hQ0
    · have h2Q : (2 : ℤ) ∣ Q := by
        have hmod : Q % 2 = 0 ∨ Q % 2 = 1 := by omega
        rcases hmod with h0 | h1
        · exact Int.dvd_of_emod_eq_zero h0
        · exfalso
          have h1' : Q ^ 2 % 2 = 1 := by
            have hQsplit : Q = 2 * (Q / 2) + 1 := by omega
            rw [hQsplit]; ring_nf; omega
          have h2' : (2 * W ^ 2) % 2 = 0 := by omega
          omega
      rcases h2Q with ⟨q', rfl⟩
      have hW_eq : W ^ 2 = 2 * q' ^ 2 := by linarith
      have hq'_lt : q'.natAbs ≤ n := by
        have h1 : (2 * q').natAbs = 2 * q'.natAbs := by rw [Int.natAbs_mul]; norm_num
        have h2 : q'.natAbs ≠ 0 := fun h0 => hQ0 (by rw [Int.natAbs_eq_zero.1 h0]; ring)
        omega
      have h2W : (2 : ℤ) ∣ W := by
        have hmod : W % 2 = 0 ∨ W % 2 = 1 := by omega
        rcases hmod with h0 | h1
        · exact Int.dvd_of_emod_eq_zero h0
        · exfalso
          have h1' : W ^ 2 % 2 = 1 := by
            have hWsplit : W = 2 * (W / 2) + 1 := by omega
            rw [hWsplit]; ring_nf; omega
          have h2' : (2 * q' ^ 2) % 2 = 0 := by omega
          omega
      rcases h2W with ⟨w', rfl⟩
      have hq'_eq : q' ^ 2 = 2 * w' ^ 2 := by linarith
      have hq0 := sq_eq_two_mul_sq_int_w57 n q' w' hq'_lt hq'_eq
      rw [hq0, mul_zero]

/-- **Theorem 4.2 (`[OB2(b4)]` Universal `|H| = 8` Octic-Norm Half-Parseval Circuit Annihilation —
Pure Elementary `Q^2 - (A^2 + B^2) = 2 W^2` Identity, ZERO Matrices, ZERO Distinctness, `m_1 ~ p^{1/4}`!)**:
For EVERY `m_1 ≥ 2`, odd prime `p > m_1`, `r_0 : ZMod p` with `r_0^4 = -1`, and unequal-descent
circuit `c : GeneralQCircuitZ2W57 q m` (`p ∤ c.w`, arbitrary exponents `exp : Fin m → ℕ`, automatic
for ALL odd `m_1`, antipodal-free for even `m_1`):
if **`(((m_1 : ℤ) - 1)^2 + 1)^2 < (p : ℤ)`**, then **`¬ ((p : ℤ) ∣ c.denom)`**! -/
theorem universal_order_eight_octic_norm_half_parseval_annihilation_w57
    {q m p m1 : ℕ} (hm1 : 2 ≤ m1) (hp : Nat.Prime p) (hpm1 : m1 < p)
    (c : GeneralQCircuitZ2W57 q m) (inv2 r0 γ : ZMod p)
    (hinv2 : (2 : ZMod p) * inv2 = 1)
    (hr0_pow4 : r0 ^ 4 = -1)
    (hw : ¬ ((p : ℤ) ∣ c.w))
    (exp : Fin m → ℕ)
    (hactive_const : ∀ j : Fin m, 1 - inv2 ^ (c.d j - 1) ≠ 0 → inv2 ^ (c.d j - 1) = γ)
    (hsuff : ∀ j : Fin m, 1 - inv2 ^ (c.d j - 1) ≠ 0 →
      ∏ i ∈ Finset.Ico (j.val + 1) m, stepMultUnequalW57 c inv2 (modFinW57 c.hm i) = r0 ^ (exp j))
    (hm_card : (Finset.univ.filter (fun j : Fin m => 1 - inv2 ^ (c.d j - 1) ≠ 0)).card = m1)
    (hnoncancel : m1 % 2 = 1 ∨
      ∀ j1 j2 : Fin m, 1 - inv2 ^ (c.d j1 - 1) ≠ 0 → 1 - inv2 ^ (c.d j2 - 1) ≠ 0 →
        exp j1 % 8 ≠ (exp j2 + 4) % 8)
    (hbound : (((m1 : ℤ) - 1) ^ 2 + 1) ^ 2 < (p : ℤ)) :
    ¬ ((p : ℤ) ∣ c.denom) := by
  intro hdvd
  obtain ⟨v, hv_sum, hv_ne0, hv_l2⟩ := unequal_circuit_fold_half_vector_w57
    (k := 4) (by decide) hm1 hp hpm1 c inv2 r0 γ hinv2 hr0_pow4 hdvd hw exp hactive_const hsuff hm_card hnoncancel
  let v0 := v ⟨0, by decide⟩
  let v1 := v ⟨1, by decide⟩
  let v2 := v ⟨2, by decide⟩
  let v3 := v ⟨3, by decide⟩
  have hsum4 : (v0 : ZMod p) + (v1 : ZMod p) * r0 + (v2 : ZMod p) * r0 ^ 2 + (v3 : ZMod p) * r0 ^ 3 = 0 := by
    rw [Fin.sum_univ_four] at hv_sum
    simpa [v0, v1, v2, v3] using hv_sum
  let A : ℤ := v0 ^ 2 - v2 ^ 2 + 2 * v1 * v3
  let B : ℤ := 2 * v0 * v2 - v1 ^ 2 + v3 ^ 2
  let Q : ℤ := v0 ^ 2 + v1 ^ 2 + v2 ^ 2 + v3 ^ 2
  let W : ℤ := v0 * v1 + v2 * v3 - v0 * v3 + v2 * v1
  -- Step 1: Norm from ZMod p[r0] to ZMod p[r0^2] gives A + B * r0^2 = 0, hence A^2 + B^2 = 0 (mod p)!
  have hAB_zmod : (A : ZMod p) + (B : ZMod p) * r0 ^ 2 = 0 := by
    dsimp only [A, B]; push_cast
    calc (v0 : ZMod p) ^ 2 - (v2 : ZMod p) ^ 2 + 2 * (v1 : ZMod p) * (v3 : ZMod p) +
          (2 * (v0 : ZMod p) * (v2 : ZMod p) - (v1 : ZMod p) ^ 2 + (v3 : ZMod p) ^ 2) * r0 ^ 2
        = ((v0 : ZMod p) + (v1 : ZMod p) * r0 + (v2 : ZMod p) * r0 ^ 2 + (v3 : ZMod p) * r0 ^ 3) *
          ((v0 : ZMod p) - (v1 : ZMod p) * r0 + (v2 : ZMod p) * r0 ^ 2 - (v3 : ZMod p) * r0 ^ 3) -
          ((v2 : ZMod p) ^ 2 - 2 * (v1 : ZMod p) * (v3 : ZMod p) - (v3 : ZMod p) ^ 2 * r0 ^ 2) * (r0 ^ 4 + 1) := by ring
      _ = 0 * _ - _ * (-1 + 1) := by rw [hsum4, hr0_pow4]
      _ = 0 := by ring
  have hnorm0 : ((A ^ 2 + B ^ 2 : ℤ) : ZMod p) = 0 := by
    push_cast
    calc (A : ZMod p) ^ 2 + (B : ZMod p) ^ 2
        = ((A : ZMod p) + (B : ZMod p) * r0 ^ 2) * ((A : ZMod p) - (B : ZMod p) * r0 ^ 2) +
            (B : ZMod p) ^ 2 * (r0 ^ 4 + 1) := by ring
      _ = 0 * _ + (B : ZMod p) ^ 2 * (-1 + 1) := by rw [hAB_zmod, hr0_pow4]
      _ = 0 := by ring
  have hpdvd : (p : ℤ) ∣ (A ^ 2 + B ^ 2) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 hnorm0
  -- Step 2: Exact elementary octic norm identity Q^2 - (A^2 + B^2) = 2 * W^2!
  have hid : Q ^ 2 - (A ^ 2 + B ^ 2) = 2 * W ^ 2 := by dsimp only [Q, A, B, W]; ring
  have hQ_eq : ∑ a : Fin 4, (v a) ^ 2 = Q := by rw [Fin.sum_univ_four]; rfl
  have hQ_pos : 0 < Q := by
    rcases hv_ne0 with ⟨a0, ha0⟩
    fin_cases a0
    · have : 0 < v0 ^ 2 := sq_pos_of_ne_zero ha0; dsimp only [Q]; nlinarith [sq_nonneg v1, sq_nonneg v2, sq_nonneg v3]
    · have : 0 < v1 ^ 2 := sq_pos_of_ne_zero ha0; dsimp only [Q]; nlinarith [sq_nonneg v0, sq_nonneg v2, sq_nonneg v3]
    · have : 0 < v2 ^ 2 := sq_pos_of_ne_zero ha0; dsimp only [Q]; nlinarith [sq_nonneg v0, sq_nonneg v1, sq_nonneg v3]
    · have : 0 < v3 ^ 2 := sq_pos_of_ne_zero ha0; dsimp only [Q]; nlinarith [sq_nonneg v0, sq_nonneg v1, sq_nonneg v2]
  have hAB_pos : 0 < A ^ 2 + B ^ 2 := by
    have hnn : 0 ≤ A ^ 2 + B ^ 2 := by positivity
    rcases eq_or_lt_of_le hnn with h0 | hgt
    · exfalso
      have hQ2W : Q ^ 2 = 2 * W ^ 2 := by linarith
      have hQ0 := sq_eq_two_mul_sq_int_w57 Q.natAbs Q W (le_refl _) hQ2W
      omega
    · exact hgt
  have hAB_le_Q2 : A ^ 2 + B ^ 2 ≤ Q ^ 2 := by nlinarith [sq_nonneg W]
  have hQ2_le : Q ^ 2 ≤ (((m1 : ℤ) - 1) ^ 2 + 1) ^ 2 := by
    rw [hQ_eq] at hv_l2
    nlinarith
  have hp_le : (p : ℤ) ≤ A ^ 2 + B ^ 2 := Int.le_of_dvd hAB_pos hpdvd
  linarith

/-- Fuel-bounded binary modular exponentiation `a^n mod p` in `ℕ` (`n < 2^20 = 1,048,576`). -/
def zmodPowBinAuxW57 (p a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % p
  | _ + 1, 0 => 1 % p
  | fuel + 1, n + 1 =>
    let half := zmodPowBinAuxW57 p a fuel ((n + 1) / 2)
    let sq := (half * half) % p
    if (n + 1) % 2 = 0 then sq else (sq * (a % p)) % p

def zmodPowBinW57 (p a n : ℕ) : ℕ := zmodPowBinAuxW57 p a 20 n

private lemma zmodPowBinAuxW57_cast (p a : ℕ) :
    ∀ (fuel n : ℕ), n < 2 ^ fuel → (zmodPowBinAuxW57 p a fuel n : ZMod p) = (a : ZMod p) ^ n
  | 0, n, hn => by
    have hn0 : n = 0 := by norm_num at hn; omega
    subst hn0; simp [zmodPowBinAuxW57]
  | _ + 1, 0, _ => by simp [zmodPowBinAuxW57]
  | fuel + 1, n + 1, hn => by
    have hlt : (n + 1) / 2 < 2 ^ fuel := by rw [pow_succ'] at hn; omega
    have hih := zmodPowBinAuxW57_cast p a fuel ((n + 1) / 2) hlt
    simp only [zmodPowBinAuxW57]
    split_ifs with hev
    · rw [ZMod.natCast_mod, Nat.cast_mul, hih]
      have h2 : (n + 1) / 2 + (n + 1) / 2 = n + 1 := by omega
      rw [← pow_add, h2]
    · rw [ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_mod, ZMod.natCast_mod, Nat.cast_mul, hih]
      have h2 : (n + 1) / 2 + (n + 1) / 2 + 1 = n + 1 := by omega
      rw [← pow_add, ← pow_succ, h2]

private lemma zmodPowBinW57_cast {p a n : ℕ} (hn : n < 1048576) :
    (zmodPowBinW57 p a n : ZMod p) = (a : ZMod p) ^ n :=
  zmodPowBinAuxW57_cast p a 20 n (by simpa only [show (2 : ℕ) ^ 20 = 1048576 by norm_num] using hn)

private lemma zmod_pow_eq_neg_one_of_bin_w57 {p a n : ℕ} (hp : 2 ≤ p) (hn : n < 1048576)
    (h : zmodPowBinW57 p a n = p - 1) : (a : ZMod p) ^ n = -1 := by
  rw [← zmodPowBinW57_cast hn, h]
  have h1 : ((p - 1 : ℕ) : ZMod p) + 1 = 0 := by
    rw [← Nat.cast_one (R := ZMod p), ← Nat.cast_add, Nat.sub_add_cancel (by omega : 1 ≤ p), ZMod.natCast_self]
  exact eq_neg_of_add_eq_zero_left h1

private lemma zmod_mul_pow_eq_of_bin_w57 {p q inv2 d r0 : ℕ} (hd : d < 1048576)
    (h : (q * zmodPowBinW57 p inv2 d) % p = r0 % p) :
    (q : ZMod p) * (inv2 : ZMod p) ^ d = (r0 : ZMod p) := by
  rw [← zmodPowBinW57_cast hd, ← Nat.cast_mul, ← ZMod.natCast_mod, h, ZMod.natCast_mod]

private lemma prime_1009_w57 : Nat.Prime 1009 := by norm_num
private lemma prime_4621_w57 : Nat.Prime 4621 := by norm_num
private lemma prime_5521_w57 : Nat.Prime 5521 := by norm_num
private lemma prime_10037_w57 : Nat.Prime 10037 := by norm_num
private lemma prime_100109_w57 : Nat.Prime 100109 := by norm_num
private lemma prime_132001_w57 : Nat.Prime 132001 := by norm_num
private lemma prime_5770553_w57 : Nat.Prime 5770553 := by norm_num

/-- **Theorem 4.3 (`[OB2(b4)]` Concrete Regime-2 `|H| = 4` Quadratic & `|H| = 8` Octic Dominance
Arbitrary-Exponent Circuit Kills up to `m_1 ≤ 317` Across `3x ± 1`, `5x ± 1`, & `7x ± 1`)**:
Explicitly conditional on BOTH `p ∣ c.denom` AND the active-suffix coset hypothesis `hsuff`
(ZERO distinctness assumption on exponents; automatic for ALL odd `m_1`, antipodal-free for even `m_1`),
with explicit `r_0 = q · inv2^d` non-vacuity certificates:
1. **`p = 5521, |H| = 4`**: kills ALL **`m_1 ∈ [2..75]`** (`74^2 + 1 = 5477 < 5521`; vs `m_1 ≤ 9` at `|H| = 8`), witnessed on `3x ± 1, 5x ± 1`;
2. **`p = 4621, |H| = 4`**: kills ALL **`m_1 ∈ [2..68]`** (`67^2 + 1 = 4490 < 4621`), witnessed on `3x ± 1, 5x ± 1, 7x ± 1`;
3. **`p = 1009, |H| = 4`**: kills ALL **`m_1 ∈ [2..32]`** (`31^2 + 1 = 962 < 1009`), witnessed on `3x ± 1, 5x ± 1, 7x ± 1`;
4. **`p = 10037, |H| = 4`**: kills ALL **`m_1 ∈ [2..101]`** (`100^2 + 1 = 10001 < 10037`), witnessed simultaneously on `3x ± 1, 5x ± 1, 7x ± 1`;
5. **`p = 100109, |H| = 4`**: kills ALL **`m_1 ∈ [2..317]`** (`316^2 + 1 = 99857 < 100109`), witnessed simultaneously on `3x ± 1, 5x ± 1, 7x ± 1`;
6. **`p = 132001, |H| = 8` & `p = 5770553, |H| = 8`**: kills ALL **`m_1 ∈ [2..20]`** (`362^2 = 131044 < 132001`) and **`m_1 ∈ [2..50]`** (`2402^2 = 5769604 < 5770553`), witnessed simultaneously on `3x ± 1, 5x ± 1, 7x ± 1`! -/
theorem wave57_regime2_quadratic_and_octic_dominance_concrete_kills_w57 :
    -- 1. p = 5521, |H| = 4: kills ALL m1 in [2..75] (3x±1, 5x±1)
    ((∀ {q m m1 : ℕ}, 2 ≤ m1 → m1 ≤ 75 → ∀ (c : GeneralQCircuitZ2W57 q m) (γ : ZMod 5521),
        ¬ ((5521 : ℤ) ∣ c.w) → ∀ (exp : Fin m → ℕ),
        (∀ j, 1 - (2761 : ZMod 5521) ^ (c.d j - 1) ≠ 0 → (2761 : ZMod 5521) ^ (c.d j - 1) = γ) →
        (∀ j, 1 - (2761 : ZMod 5521) ^ (c.d j - 1) ≠ 0 →
          ∏ i ∈ Finset.Ico (j.val + 1) m, stepMultUnequalW57 c (2761 : ZMod 5521) (modFinW57 c.hm i) = (4756 : ZMod 5521) ^ (exp j)) →
        (Finset.univ.filter (fun j : Fin m => 1 - (2761 : ZMod 5521) ^ (c.d j - 1) ≠ 0)).card = m1 →
        (m1 % 2 = 1 ∨ ∀ j1 j2, 1 - (2761 : ZMod 5521) ^ (c.d j1 - 1) ≠ 0 →
          1 - (2761 : ZMod 5521) ^ (c.d j2 - 1) ≠ 0 → exp j1 % 4 ≠ (exp j2 + 2) % 4) →
        ¬ ((5521 : ℤ) ∣ c.denom)) ∧
      ((3 : ZMod 5521) * (2761 : ZMod 5521) ^ 576 = (4756 : ZMod 5521) ∧
       (5 : ZMod 5521) * (2761 : ZMod 5521) ^ 553 = (4756 : ZMod 5521))) ∧
    -- 2. p = 4621, |H| = 4: kills ALL m1 in [2..68] (3x±1, 5x±1, 7x±1)
    ((∀ {q m m1 : ℕ}, 2 ≤ m1 → m1 ≤ 68 → ∀ (c : GeneralQCircuitZ2W57 q m) (γ : ZMod 4621),
        ¬ ((4621 : ℤ) ∣ c.w) → ∀ (exp : Fin m → ℕ),
        (∀ j, 1 - (2311 : ZMod 4621) ^ (c.d j - 1) ≠ 0 → (2311 : ZMod 4621) ^ (c.d j - 1) = γ) →
        (∀ j, 1 - (2311 : ZMod 4621) ^ (c.d j - 1) ≠ 0 →
          ∏ i ∈ Finset.Ico (j.val + 1) m, stepMultUnequalW57 c (2311 : ZMod 4621) (modFinW57 c.hm i) = (4469 : ZMod 4621) ^ (exp j)) →
        (Finset.univ.filter (fun j : Fin m => 1 - (2311 : ZMod 4621) ^ (c.d j - 1) ≠ 0)).card = m1 →
        (m1 % 2 = 1 ∨ ∀ j1 j2, 1 - (2311 : ZMod 4621) ^ (c.d j1 - 1) ≠ 0 →
          1 - (2311 : ZMod 4621) ^ (c.d j2 - 1) ≠ 0 → exp j1 % 4 ≠ (exp j2 + 2) % 4) →
        ¬ ((4621 : ℤ) ∣ c.denom)) ∧
      ((3 : ZMod 4621) * (2311 : ZMod 4621) ^ 463 = (4469 : ZMod 4621) ∧
       (5 : ZMod 4621) * (2311 : ZMod 4621) ^ 199 = (152 : ZMod 4621) ∧
       (7 : ZMod 4621) * (2311 : ZMod 4621) ^ 1461 = (4469 : ZMod 4621))) ∧
    -- 3. p = 1009, |H| = 4: kills ALL m1 in [2..32] (3x±1, 5x±1, 7x±1)
    ((∀ {q m m1 : ℕ}, 2 ≤ m1 → m1 ≤ 32 → ∀ (c : GeneralQCircuitZ2W57 q m) (γ : ZMod 1009),
        ¬ ((1009 : ℤ) ∣ c.w) → ∀ (exp : Fin m → ℕ),
        (∀ j, 1 - (505 : ZMod 1009) ^ (c.d j - 1) ≠ 0 → (505 : ZMod 1009) ^ (c.d j - 1) = γ) →
        (∀ j, 1 - (505 : ZMod 1009) ^ (c.d j - 1) ≠ 0 →
          ∏ i ∈ Finset.Ico (j.val + 1) m, stepMultUnequalW57 c (505 : ZMod 1009) (modFinW57 c.hm i) = (469 : ZMod 1009) ^ (exp j)) →
        (Finset.univ.filter (fun j : Fin m => 1 - (505 : ZMod 1009) ^ (c.d j - 1) ≠ 0)).card = m1 →
        (m1 % 2 = 1 ∨ ∀ j1 j2, 1 - (505 : ZMod 1009) ^ (c.d j1 - 1) ≠ 0 →
          1 - (505 : ZMod 1009) ^ (c.d j2 - 1) ≠ 0 → exp j1 % 4 ≠ (exp j2 + 2) % 4) →
        ¬ ((1009 : ℤ) ∣ c.denom)) ∧
      ((3 : ZMod 1009) * (505 : ZMod 1009) ^ 183 = (469 : ZMod 1009) ∧
       (5 : ZMod 1009) * (505 : ZMod 1009) ^ 79 = (469 : ZMod 1009) ∧
       (7 : ZMod 1009) * (505 : ZMod 1009) ^ 8 = (540 : ZMod 1009))) ∧
    -- 4. p = 10037, |H| = 4: kills ALL m1 in [2..101] (simultaneous 3x±1, 5x±1, 7x±1)
    ((∀ {q m m1 : ℕ}, 2 ≤ m1 → m1 ≤ 101 → ∀ (c : GeneralQCircuitZ2W57 q m) (γ : ZMod 10037),
        ¬ ((10037 : ℤ) ∣ c.w) → ∀ (exp : Fin m → ℕ),
        (∀ j, 1 - (5019 : ZMod 10037) ^ (c.d j - 1) ≠ 0 → (5019 : ZMod 10037) ^ (c.d j - 1) = γ) →
        (∀ j, 1 - (5019 : ZMod 10037) ^ (c.d j - 1) ≠ 0 →
          ∏ i ∈ Finset.Ico (j.val + 1) m, stepMultUnequalW57 c (5019 : ZMod 10037) (modFinW57 c.hm i) = (6766 : ZMod 10037) ^ (exp j)) →
        (Finset.univ.filter (fun j : Fin m => 1 - (5019 : ZMod 10037) ^ (c.d j - 1) ≠ 0)).card = m1 →
        (m1 % 2 = 1 ∨ ∀ j1 j2, 1 - (5019 : ZMod 10037) ^ (c.d j1 - 1) ≠ 0 →
          1 - (5019 : ZMod 10037) ^ (c.d j2 - 1) ≠ 0 → exp j1 % 4 ≠ (exp j2 + 2) % 4) →
        ¬ ((10037 : ℤ) ∣ c.denom)) ∧
      ((3 : ZMod 10037) * (5019 : ZMod 10037) ^ 572 = (6766 : ZMod 10037) ∧
       (5 : ZMod 10037) * (5019 : ZMod 10037) ^ 2352 = (6766 : ZMod 10037) ∧
       (7 : ZMod 10037) * (5019 : ZMod 10037) ^ 3076 = (6766 : ZMod 10037))) ∧
    -- 5. p = 100109, |H| = 4: kills ALL m1 in [2..317] (simultaneous 3x±1, 5x±1, 7x±1)
    ((∀ {q m m1 : ℕ}, 2 ≤ m1 → m1 ≤ 317 → ∀ (c : GeneralQCircuitZ2W57 q m) (γ : ZMod 100109),
        ¬ ((100109 : ℤ) ∣ c.w) → ∀ (exp : Fin m → ℕ),
        (∀ j, 1 - (50055 : ZMod 100109) ^ (c.d j - 1) ≠ 0 → (50055 : ZMod 100109) ^ (c.d j - 1) = γ) →
        (∀ j, 1 - (50055 : ZMod 100109) ^ (c.d j - 1) ≠ 0 →
          ∏ i ∈ Finset.Ico (j.val + 1) m, stepMultUnequalW57 c (50055 : ZMod 100109) (modFinW57 c.hm i) = (98527 : ZMod 100109) ^ (exp j)) →
        (Finset.univ.filter (fun j : Fin m => 1 - (50055 : ZMod 100109) ^ (c.d j - 1) ≠ 0)).card = m1 →
        (m1 % 2 = 1 ∨ ∀ j1 j2, 1 - (50055 : ZMod 100109) ^ (c.d j1 - 1) ≠ 0 →
          1 - (50055 : ZMod 100109) ^ (c.d j2 - 1) ≠ 0 → exp j1 % 4 ≠ (exp j2 + 2) % 4) →
        ¬ ((100109 : ℤ) ∣ c.denom)) ∧
      ((3 : ZMod 100109) * (50055 : ZMod 100109) ^ 41894 = (98527 : ZMod 100109) ∧
       (5 : ZMod 100109) * (50055 : ZMod 100109) ^ 34799 = (98527 : ZMod 100109) ∧
       (7 : ZMod 100109) * (50055 : ZMod 100109) ^ 17135 = (98527 : ZMod 100109))) ∧
    -- 6. p = 132001 (|H|=8, m1<=20) & p = 5770553 (|H|=8, m1<=50), simultaneous 3x±1, 5x±1, 7x±1
    (((∀ {q m m1 : ℕ}, 2 ≤ m1 → m1 ≤ 20 → ∀ (c : GeneralQCircuitZ2W57 q m) (γ : ZMod 132001),
        ¬ ((132001 : ℤ) ∣ c.w) → ∀ (exp : Fin m → ℕ),
        (∀ j, 1 - (66001 : ZMod 132001) ^ (c.d j - 1) ≠ 0 → (66001 : ZMod 132001) ^ (c.d j - 1) = γ) →
        (∀ j, 1 - (66001 : ZMod 132001) ^ (c.d j - 1) ≠ 0 →
          ∏ i ∈ Finset.Ico (j.val + 1) m, stepMultUnequalW57 c (66001 : ZMod 132001) (modFinW57 c.hm i) = (77138 : ZMod 132001) ^ (exp j)) →
        (Finset.univ.filter (fun j : Fin m => 1 - (66001 : ZMod 132001) ^ (c.d j - 1) ≠ 0)).card = m1 →
        (m1 % 2 = 1 ∨ ∀ j1 j2, 1 - (66001 : ZMod 132001) ^ (c.d j1 - 1) ≠ 0 →
          1 - (66001 : ZMod 132001) ^ (c.d j2 - 1) ≠ 0 → exp j1 % 8 ≠ (exp j2 + 4) % 8) →
        ¬ ((132001 : ℤ) ∣ c.denom)) ∧
       ((3 : ZMod 132001) * (66001 : ZMod 132001) ^ 1817 = (77138 : ZMod 132001) ∧
        (5 : ZMod 132001) * (66001 : ZMod 132001) ^ 1320 = (77138 : ZMod 132001) ∧
        (7 : ZMod 132001) * (66001 : ZMod 132001) ^ 4541 = (9766 : ZMod 132001))) ∧
     ((∀ {q m m1 : ℕ}, 2 ≤ m1 → m1 ≤ 50 → ∀ (c : GeneralQCircuitZ2W57 q m) (γ : ZMod 5770553),
        ¬ ((5770553 : ℤ) ∣ c.w) → ∀ (exp : Fin m → ℕ),
        (∀ j, 1 - (2885277 : ZMod 5770553) ^ (c.d j - 1) ≠ 0 → (2885277 : ZMod 5770553) ^ (c.d j - 1) = γ) →
        (∀ j, 1 - (2885277 : ZMod 5770553) ^ (c.d j - 1) ≠ 0 →
          ∏ i ∈ Finset.Ico (j.val + 1) m, stepMultUnequalW57 c (2885277 : ZMod 5770553) (modFinW57 c.hm i) = (3135053 : ZMod 5770553) ^ (exp j)) →
        (Finset.univ.filter (fun j : Fin m => 1 - (2885277 : ZMod 5770553) ^ (c.d j - 1) ≠ 0)).card = m1 →
        (m1 % 2 = 1 ∨ ∀ j1 j2, 1 - (2885277 : ZMod 5770553) ^ (c.d j1 - 1) ≠ 0 →
          1 - (2885277 : ZMod 5770553) ^ (c.d j2 - 1) ≠ 0 → exp j1 % 8 ≠ (exp j2 + 4) % 8) →
        ¬ ((5770553 : ℤ) ∣ c.denom)) ∧
       ((3 : ZMod 5770553) * (2885277 : ZMod 5770553) ^ 333846 = (3135053 : ZMod 5770553) ∧
        (5 : ZMod 5770553) * (2885277 : ZMod 5770553) ^ 624476 = (2635500 : ZMod 5770553) ∧
        (7 : ZMod 5770553) * (2885277 : ZMod 5770553) ^ 464300 = (3135053 : ZMod 5770553)))) := by
  refine ⟨⟨?_, ⟨zmod_mul_pow_eq_of_bin_w57 (by decide) (by decide),
                 zmod_mul_pow_eq_of_bin_w57 (by decide) (by decide)⟩⟩,
          ⟨?_, ⟨zmod_mul_pow_eq_of_bin_w57 (by decide) (by decide),
                 zmod_mul_pow_eq_of_bin_w57 (by decide) (by decide),
                 zmod_mul_pow_eq_of_bin_w57 (by decide) (by decide)⟩⟩,
          ⟨?_, ⟨zmod_mul_pow_eq_of_bin_w57 (by decide) (by decide),
                 zmod_mul_pow_eq_of_bin_w57 (by decide) (by decide),
                 zmod_mul_pow_eq_of_bin_w57 (by decide) (by decide)⟩⟩,
          ⟨?_, ⟨zmod_mul_pow_eq_of_bin_w57 (by decide) (by decide),
                 zmod_mul_pow_eq_of_bin_w57 (by decide) (by decide),
                 zmod_mul_pow_eq_of_bin_w57 (by decide) (by decide)⟩⟩,
          ⟨?_, ⟨zmod_mul_pow_eq_of_bin_w57 (by decide) (by decide),
                 zmod_mul_pow_eq_of_bin_w57 (by decide) (by decide),
                 zmod_mul_pow_eq_of_bin_w57 (by decide) (by decide)⟩⟩,
          ⟨⟨?_, ⟨zmod_mul_pow_eq_of_bin_w57 (by decide) (by decide),
                  zmod_mul_pow_eq_of_bin_w57 (by decide) (by decide),
                  zmod_mul_pow_eq_of_bin_w57 (by decide) (by decide)⟩⟩,
           ⟨?_, ⟨zmod_mul_pow_eq_of_bin_w57 (by decide) (by decide),
                  zmod_mul_pow_eq_of_bin_w57 (by decide) (by decide),
                  zmod_mul_pow_eq_of_bin_w57 (by decide) (by decide)⟩⟩⟩⟩
  · intro q m m1 hm1_lo hm1_hi c γ hw exp hact hsuff hcard hnc
    have hlo : (2 : ℤ) ≤ (m1 : ℤ) := by exact_mod_cast hm1_lo
    have hhi : (m1 : ℤ) ≤ 75 := by exact_mod_cast hm1_hi
    exact universal_order_four_quadratic_dominance_half_parseval_annihilation_w57 hm1_lo prime_5521_w57 (by omega)
      c (2761 : ZMod 5521) (4756 : ZMod 5521) γ (by decide)
      (zmod_pow_eq_neg_one_of_bin_w57 (by decide) (by decide) (by decide))
      hw exp hact hsuff hcard hnc (by norm_num; nlinarith)
  · intro q m m1 hm1_lo hm1_hi c γ hw exp hact hsuff hcard hnc
    have hlo : (2 : ℤ) ≤ (m1 : ℤ) := by exact_mod_cast hm1_lo
    have hhi : (m1 : ℤ) ≤ 68 := by exact_mod_cast hm1_hi
    exact universal_order_four_quadratic_dominance_half_parseval_annihilation_w57 hm1_lo prime_4621_w57 (by omega)
      c (2311 : ZMod 4621) (4469 : ZMod 4621) γ (by decide)
      (zmod_pow_eq_neg_one_of_bin_w57 (by decide) (by decide) (by decide))
      hw exp hact hsuff hcard hnc (by norm_num; nlinarith)
  · intro q m m1 hm1_lo hm1_hi c γ hw exp hact hsuff hcard hnc
    have hlo : (2 : ℤ) ≤ (m1 : ℤ) := by exact_mod_cast hm1_lo
    have hhi : (m1 : ℤ) ≤ 32 := by exact_mod_cast hm1_hi
    exact universal_order_four_quadratic_dominance_half_parseval_annihilation_w57 hm1_lo prime_1009_w57 (by omega)
      c (505 : ZMod 1009) (469 : ZMod 1009) γ (by decide)
      (zmod_pow_eq_neg_one_of_bin_w57 (by decide) (by decide) (by decide))
      hw exp hact hsuff hcard hnc (by norm_num; nlinarith)
  · intro q m m1 hm1_lo hm1_hi c γ hw exp hact hsuff hcard hnc
    have hlo : (2 : ℤ) ≤ (m1 : ℤ) := by exact_mod_cast hm1_lo
    have hhi : (m1 : ℤ) ≤ 101 := by exact_mod_cast hm1_hi
    exact universal_order_four_quadratic_dominance_half_parseval_annihilation_w57 hm1_lo prime_10037_w57 (by omega)
      c (5019 : ZMod 10037) (6766 : ZMod 10037) γ (by decide)
      (zmod_pow_eq_neg_one_of_bin_w57 (by decide) (by decide) (by decide))
      hw exp hact hsuff hcard hnc (by norm_num; nlinarith)
  · intro q m m1 hm1_lo hm1_hi c γ hw exp hact hsuff hcard hnc
    have hlo : (2 : ℤ) ≤ (m1 : ℤ) := by exact_mod_cast hm1_lo
    have hhi : (m1 : ℤ) ≤ 317 := by exact_mod_cast hm1_hi
    exact universal_order_four_quadratic_dominance_half_parseval_annihilation_w57 hm1_lo prime_100109_w57 (by omega)
      c (50055 : ZMod 100109) (98527 : ZMod 100109) γ (by decide)
      (zmod_pow_eq_neg_one_of_bin_w57 (by decide) (by decide) (by decide))
      hw exp hact hsuff hcard hnc (by norm_num; nlinarith)
  · intro q m m1 hm1_lo hm1_hi c γ hw exp hact hsuff hcard hnc
    have hlo : (2 : ℤ) ≤ (m1 : ℤ) := by exact_mod_cast hm1_lo
    have hhi : (m1 : ℤ) ≤ 20 := by exact_mod_cast hm1_hi
    refine universal_order_eight_octic_norm_half_parseval_annihilation_w57 hm1_lo prime_132001_w57 (by omega)
      c (66001 : ZMod 132001) (77138 : ZMod 132001) γ (by decide)
      (zmod_pow_eq_neg_one_of_bin_w57 (by decide) (by decide) (by decide))
      hw exp hact hsuff hcard hnc ?_
    have hle : ((m1 : ℤ) - 1) ^ 2 + 1 ≤ 362 := by nlinarith
    have hnn : 0 ≤ ((m1 : ℤ) - 1) ^ 2 + 1 := by positivity
    norm_num; nlinarith
  · intro q m m1 hm1_lo hm1_hi c γ hw exp hact hsuff hcard hnc
    have hlo : (2 : ℤ) ≤ (m1 : ℤ) := by exact_mod_cast hm1_lo
    have hhi : (m1 : ℤ) ≤ 50 := by exact_mod_cast hm1_hi
    refine universal_order_eight_octic_norm_half_parseval_annihilation_w57 hm1_lo prime_5770553_w57 (by omega)
      c (2885277 : ZMod 5770553) (3135053 : ZMod 5770553) γ (by decide)
      (zmod_pow_eq_neg_one_of_bin_w57 (by decide) (by decide) (by decide))
      hw exp hact hsuff hcard hnc ?_
    have hle : ((m1 : ℤ) - 1) ^ 2 + 1 ≤ 2402 := by nlinarith
    have hnn : 0 ≤ ((m1 : ℤ) - 1) ^ 2 + 1 := by positivity
    norm_num; nlinarith

/-- **Theorem 4.4 (Mandatory Sharp `|H| = 4` Small-Prime Threshold Boundaries, Negative Coset IFF
Witness, Even Antipodal Cancellation, & Real-Cycle Epistemic Non-Divisibility Controls)**:
1. **`p = 5, |H| = 4`**: exact equality `(3 - 1)^2 + 1 = 5 = p` FAILS `< p`: `2^2 = -1` and
   `2^0 + 2^0 + 2^3 = 0 (mod 5)` (`m_1 = 3` vanishing sum!);
2. **`p = 13, |H| = 4`**: `m_1 = 4` killed (`10 < 13`) vs `m_1 = 5` falsified (`17 > 13`):
   `5^2 = -1` and `3 · 5^0 + 2 · 5^1 = 0 (mod 13)`;
3. **`p = 17, |H| = 4`**: `m_1 = 4` killed (`10 < 17`) vs exact equality `(5 - 1)^2 + 1 = 17 = p`:
   `4^2 = -1` and `4^0 + 4 · 4^1 = 0 (mod 17)`;
4. **`p = 29, |H| = 4`**: `m_1 = 6` killed (`26 < 29`) vs `m_1 = 7` falsified (`37 > 29`):
   `12^2 = -1` and `5 · 12^0 + 2 · 12^1 = 0 (mod 29)`;
5. **Negative Coset Existence IFF Witness & Even Antipodal Cancellation**:
   - At `p = 4621`, `¬ (8 ∣ 4620)` ⇒ NO `d : ℕ` exists with `orderOf ((3 : ZMod 4621) * 2311^d) = 8`!;
   - At `p = 5521, |H| = 4`, `4756^0 + 4756^2 = 0 (mod 5521)` (sharp even-`m_1` antipodal cancellation!);
6. **Real-Cycle Epistemic Non-Divisibility Controls**: ALL 7 Regime-2 primes (`1009, 4621, 5521,
   10037, 100109, 132001, 5770553`) do NOT divide the known real-cycle denominators `2^2 - 3`,
   `2^3 - 3^2`, `2^5 - 5^2`, `2^7 - 5^3`, `2^{11} - 3^7`! -/
theorem wave57_sharp_small_prime_barrier_and_real_cycle_falsifications_w57 :
    -- 1. p = 5, |H| = 4 exact equality m1 = 3
    (((3 - 1) ^ 2 + 1 = 5) ∧ (2 : ZMod 5) ^ 2 = -1 ∧
      (2 : ZMod 5) ^ 0 + (2 : ZMod 5) ^ 0 + (2 : ZMod 5) ^ 3 = 0) ∧
    -- 2. p = 13, |H| = 4: m1 = 4 killed vs m1 = 5 falsified
    (((4 - 1) ^ 2 + 1 < 13) ∧ (5 : ZMod 13) ^ 2 = -1 ∧
      (5 : ZMod 13) ^ 0 + (5 : ZMod 13) ^ 0 + (5 : ZMod 13) ^ 0 + (5 : ZMod 13) ^ 1 + (5 : ZMod 13) ^ 1 = 0) ∧
    -- 3. p = 17, |H| = 4: m1 = 4 killed vs exact equality m1 = 5
    (((5 - 1) ^ 2 + 1 = 17) ∧ (4 : ZMod 17) ^ 2 = -1 ∧
      (4 : ZMod 17) ^ 0 + (4 : ZMod 17) ^ 1 + (4 : ZMod 17) ^ 1 + (4 : ZMod 17) ^ 1 + (4 : ZMod 17) ^ 1 = 0) ∧
    -- 4. p = 29, |H| = 4: m1 = 6 killed vs m1 = 7 falsified
    (((6 - 1) ^ 2 + 1 < 29) ∧ (12 : ZMod 29) ^ 2 = -1 ∧
      (5 : ZMod 29) * (12 : ZMod 29) ^ 0 + (2 : ZMod 29) * (12 : ZMod 29) ^ 1 = 0) ∧
    -- 5. Negative Coset IFF witness (p = 4621, |H| = 8) & even antipodal cancellation (p = 5521, |H| = 4)
    ((¬ ∃ d : ℕ, orderOf ((3 : ZMod 4621) * (2311 : ZMod 4621) ^ d) = 8) ∧
     ((4756 : ZMod 5521) ^ 0 + (4756 : ZMod 5521) ^ 2 = 0)) ∧
    -- 6. Real-cycle epistemic non-divisibility controls for all 7 Regime-2 primes
    (∀ p ∈ ({1009, 4621, 5521, 10037, 100109, 132001, 5770553} : Finset ℕ),
      ¬ ((p : ℤ) ∣ ((2 : ℤ) ^ 2 - 3 ^ 1)) ∧
      ¬ ((p : ℤ) ∣ ((2 : ℤ) ^ 3 - 3 ^ 2)) ∧
      ¬ ((p : ℤ) ∣ ((2 : ℤ) ^ 5 - 5 ^ 2)) ∧
      ¬ ((p : ℤ) ∣ ((2 : ℤ) ^ 7 - 5 ^ 3)) ∧
      ¬ ((p : ℤ) ∣ ((2 : ℤ) ^ 11 - 3 ^ 7))) := by
  refine ⟨⟨by decide, by decide, by decide⟩,
          ⟨by decide, by decide, by decide⟩,
          ⟨by decide, by decide, by decide⟩,
          ⟨by decide, by decide, by decide⟩,
          ⟨?_, ?_⟩,
          by decide⟩
  · intro hex
    have hiff := (exact_coset_existence_iff_w57 prime_4621_w57 (by decide) (by decide)
      (by decide : 1 ≤ 8) (2311 : ZMod 4621) (by decide)).1 hex
    have h8 : ¬ (8 ∣ 4621 - 1) := by decide
    exact h8 hiff.1
  · have h2 : (4756 : ZMod 5521) ^ 2 = -1 := zmod_pow_eq_neg_one_of_bin_w57 (by decide) (by decide) (by decide)
    rw [pow_zero, h2, add_neg_cancel]

/-- **Theorem 4.5 (Wave 57 Grand Master Capstone — Complete Structural Classification of Cyclotomic
Parseval & Half-Parseval Yield)**:
Bundles all four sections into one verified zero-census pure-`ℕ / ℤ / ℚ` capstone (`0` `Collatz/`
deps, `0` real or complex numbers). -/
theorem wave57_cyclotomic_parseval_yield_classification_master_w57 :
    -- 1. Universal composite Bezout S = 1 barrier + prime-power r | g(1) escape
    (∀ {n r1 r2 : ℕ}, 1 ≤ n → 2 ≤ r1 → 2 ≤ r2 → r1 ∣ n → r2 ∣ n → Nat.Coprime r1 r2 →
      ∃ g : Polynomial ℤ, Polynomial.cyclotomic n ℤ ∣ g ∧ g.eval 1 = 1 ∧ g.natDegree < n) ∧
    (∀ {r t : ℕ}, Nat.Prime r → 1 ≤ t → ∀ g : Polynomial ℤ,
      Polynomial.cyclotomic (r ^ t) ℤ ∣ g → (r : ℤ) ∣ g.eval 1) ∧
    -- 2. Exact Full-Parseval extremum n Q - S^2 <= n ((m1 - 1)^2 + 1) - (m1 - 2)^2
    (∀ {n m1 : ℕ}, 2 ≤ n → 2 ≤ m1 → ∀ v : Fin n → ℤ, (∑ a : Fin n, |v a|) ≤ (m1 : ℤ) →
      (∃ a1 a2 : Fin n, a1 ≠ a2 ∧ v a1 ≠ 0 ∧ v a2 ≠ 0) →
      (n : ℤ) * (∑ a : Fin n, (v a) ^ 2) - (∑ a : Fin n, v a) ^ 2 ≤
        (n : ℤ) * (((m1 : ℤ) - 1) ^ 2 + 1) - ((m1 : ℤ) - 2) ^ 2) ∧
    -- 3. Exact Coset Existence IFF
    (∀ {p q n : ℕ}, Nat.Prime p → p ≠ 2 → ¬ (p ∣ q) → 1 ≤ n → ∀ inv2 : ZMod p,
      (2 : ZMod p) * inv2 = 1 →
      ((∃ d : ℕ, orderOf ((q : ZMod p) * inv2 ^ d) = n) ↔
        (n ∣ (p - 1) ∧ orderOf ((q : ZMod p) ^ orderOf (2 : ZMod p)) = n / Nat.gcd n (orderOf (2 : ZMod p))))) ∧
    -- 4. Unconditional Regime-1 m1 <= 2 ceiling barrier (all power-of-2 & all prime-scaled orders)
    ((∀ {e p m1 : ℕ}, 1 ≤ e → 3 ≤ m1 → Nat.Prime p → p ∣ (2 ^ (2 * 2 ^ e) - 1) →
        ¬ ((((m1 : ℤ) - 1) ^ 2 + 1) * ((2 ^ e : ℕ) : ℤ)) ^ Nat.totient (2 * 2 ^ e) <
            (p : ℤ) ^ 2 * (Nat.totient (2 * 2 ^ e) : ℤ) ^ Nat.totient (2 * 2 ^ e)) ∧
     (∀ {e r p m1 : ℕ}, Nat.Prime r → 5 ≤ r → 3 ≤ m1 → Nat.Prime p →
        p ∣ (2 ^ (2 * (2 ^ e * r)) - 1) →
        ¬ ((((m1 : ℤ) - 1) ^ 2 + 1) * ((2 ^ e * r : ℕ) : ℤ)) ^ Nat.totient (2 * (2 ^ e * r)) <
            (p : ℤ) ^ 2 * (Nat.totient (2 * (2 ^ e * r)) : ℤ) ^ Nat.totient (2 * (2 ^ e * r)))) ∧
    -- 5. Non-power-of-2 structural cap + Regime-2 |H| = 4 quadratic dominance (p = 100109 => m1 <= 317)
    ((∀ {e r : ℕ}, Nat.Prime r → r % 2 = 1 →
        Polynomial.cyclotomic (2 * (2 ^ e * r)) ℤ ∣ ∑ t : Fin r, (Polynomial.X ^ (2 * 2 ^ e * t.val) : Polynomial ℤ)) ∧
     (∀ {q m m1 : ℕ}, 2 ≤ m1 → m1 ≤ 317 → ∀ (c : GeneralQCircuitZ2W57 q m) (γ : ZMod 100109),
        ¬ ((100109 : ℤ) ∣ c.w) → ∀ (exp : Fin m → ℕ),
        (∀ j, 1 - (50055 : ZMod 100109) ^ (c.d j - 1) ≠ 0 → (50055 : ZMod 100109) ^ (c.d j - 1) = γ) →
        (∀ j, 1 - (50055 : ZMod 100109) ^ (c.d j - 1) ≠ 0 →
          ∏ i ∈ Finset.Ico (j.val + 1) m, stepMultUnequalW57 c (50055 : ZMod 100109) (modFinW57 c.hm i) = (98527 : ZMod 100109) ^ (exp j)) →
        (Finset.univ.filter (fun j : Fin m => 1 - (50055 : ZMod 100109) ^ (c.d j - 1) ≠ 0)).card = m1 →
        (m1 % 2 = 1 ∨ ∀ j1 j2, 1 - (50055 : ZMod 100109) ^ (c.d j1 - 1) ≠ 0 →
          1 - (50055 : ZMod 100109) ^ (c.d j2 - 1) ≠ 0 → exp j1 % 4 ≠ (exp j2 + 2) % 4) →
        ¬ ((100109 : ℤ) ∣ c.denom))) := by
  have h1 := universal_odd_composite_bezout_unit_sum_vanishing_barrier_and_prime_power_escape_w57.{0}
  have h4 := wave57_regime2_quadratic_and_octic_dominance_concrete_kills_w57
  refine ⟨?_, ?_, exact_odd_order_full_parseval_extremum_w57.1,
          fun hp hp2 hpq hn inv2 hinv2 => exact_coset_existence_iff_w57 hp hp2 hpq hn inv2 hinv2,
          universal_regime1_m1_le_two_cyclotomic_ceiling_barrier_w57,
          ⟨fun hr hrodd => (universal_non_power_of_two_r_minus_one_structural_cap_w57 hr hrodd).2.2.2.1,
           h4.2.2.2.2.1.1⟩⟩
  · intro n r1 r2 hn hr1 hr2 h1n h2n hcop
    have hb := h1.1 hn hr1 hr2 h1n h2n hcop
    exact ⟨_, hb.1, hb.2.1, hb.2.2.2.1⟩
  · intro r t hr ht g hg
    exact (h1.2.1 hr ht).2.1 g hg

end Collatz.CyclotomicParsevalYieldClassificationBezoutBarrierCosetIFFAndQuadraticDominanceZeroPNT

end
